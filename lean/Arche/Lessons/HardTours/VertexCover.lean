import Arche.Lessons.HardTours.CoverMatching

/-!
# The problem of small vertex covers

Part (c) of `comb.approx.vertex-cover`: it is NP-complete to decide whether a graph has a vertex
cover with at most `k` elements. CLIQUE is reduced to it by going to the complement. At the end
stands the theorem with all three parts.
-/

namespace Arche.Lessons.HardTours.VertexCover

open Function Polynomial TauCeti.Computability TauCeti.BitString
open Arche.Lessons.Complexity
open Arche.Lessons.Complexity.Loops (Word)
open Computability (encodeNat)
open GraphsCode CoverMatching
open GraphsClique (mem_clique clique_complete graphWord_inj pair_encodeNat_inj)
open TourHardness (Poly.wordLength range_graph)

/-! ### Step 3 -/

/-- The words that consist of a number `k` in binary form and a graph that has a vertex cover with
at most `k` elements. -/
def vertexCover : Language Bool :=
  {x | ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (k : ℕ), x = pair (encodeNat k) (graphWord G) ∧
    ∃ C : Finset (Fin N), IsCover G C ∧ C.card ≤ k}

lemma mem_vertexCover {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) :
    pair (encodeNat k) (graphWord G) ∈ vertexCover ↔
      ∃ C : Finset (Fin N), IsCover G C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨M, H, l, e, h⟩
    obtain ⟨rfl, e'⟩ := pair_encodeNat_inj e
    exact graphWord_inj (fun N G => ∃ C : Finset (Fin N), IsCover G C ∧ C.card ≤ k) e' h
  · exact fun h => ⟨N, G, k, rfl, h⟩

/-- The number and the matrix of an input. -/
def number (x : Word) : ℕ := value (cut x).1
def graphOf (x : Word) : List Word := readList (cut x).2

/-- A word is a number with a graph. -/
def isInput (x : Word) : Bool :=
  decide (pair (encodeNat (number x)) (rewrite (graphOf x)) = x)

lemma number_pair (k : ℕ) (w : Word) : number (pair (encodeNat k) w) = k := by
  rw [number, cut_pair, value_encodeNat]
lemma graphOf_pair {N : ℕ} (w : Word) (G : SimpleGraph (Fin N)) :
    graphOf (pair w (graphWord G)) = matrix G := by rw [graphOf, cut_pair, readList_graphWord]

lemma isInput_iff {x : Word} : isInput x = true ↔
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (k : ℕ), x = pair (encodeNat k) (graphWord G) := by
  constructor
  · intro h
    exact ⟨_, readGraph (graphOf x), number x, by
      rw [graphWord_readGraph]; exact (of_decide_eq_true h).symm⟩
  · rintro ⟨N, G, k, rfl⟩
    rw [isInput, number_pair, graphOf_pair, rewrite_matrix]; simp

lemma poly_number : Poly number := Poly.value (Poly.cut .id).fst'
lemma poly_graphOf : Poly graphOf := Poly.readList (Poly.cut .id).snd'
lemma poly_isInput : Poly isInput :=
  Poly.eq (Poly.pair poly_number.digits (Poly.rewrite poly_graphOf)) .id

/-- `k` is smaller than the number of entries of `l` if it is the number of a place. -/
lemma lt_length_iff {β : Type} (l : List β) (k : ℕ) :
    ((range (l.map fun _ => ([] : Word))).any fun u => decide (u.length = k)) = true ↔
      k < l.length := by
  simp only [List.any_eq_true, decide_eq_true_eq, Shared.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    have := i.2
    simpa using this
  · exact fun h => ⟨_, ⟨⟨k, by simpa using h⟩, rfl⟩, by simp⟩

/-- The vertices that are marked in `w`. -/
def marked (M : List Word) (w : Word) : List Word :=
  (range M).filter fun u => w[u.length]? == some true

/-- A cover is a certificate that can be checked quickly. -/
theorem vertexCover_inNP : InNP vertexCover := by
  let d (q : Word × Word) : Bool := isInput q.1 &&
    (!((range ((marked (graphOf q.1) q.2).map fun _ => ([] : Word))).any fun u =>
        decide (u.length = number q.1)) &&
      (range (graphOf q.1)).all fun u => (range (graphOf q.1)).all fun v =>
        !joined (graphOf q.1) u v || (q.2[u.length]? == some true || q.2[v.length]? == some true))
  have hM : Poly fun q : Word × Word => graphOf q.1 := poly_graphOf.comp (by fun_prop)
  have hbit {α : Type} [Coded α] {w u : α → Word} (hw : Poly w) (hu : Poly u) :
      Poly fun a => (w a)[(u a).length]? == some true :=
    (Poly.ofFin (· == some true)).comp (Poly.getBit hw hu)
  have hd : Poly d := by
    refine (poly_isInput.comp (by fun_prop)).and (Poly.and ?_ (Poly.allPairs (Poly.range hM)
      (f := fun q u v => !joined (graphOf q.1) u v ||
        (q.2[u.length]? == some true || q.2[v.length]? == some true)) ?_))
    · have hm : Poly fun q : Word × Word => marked (graphOf q.1) q.2 :=
        Poly.filter (Poly.range hM) (f := fun q u => q.2[u.length]? == some true)
          (hbit (by fun_prop) (by fun_prop))
      exact (Poly.any (Poly.range (Poly.map hm (f := fun _ _ => ([] : Word)) (.const _)))
        (f := fun q u => decide (u.length = number q.1)) (Poly.eq (Poly.wordLength (by fun_prop))
          (poly_number.comp (by fun_prop)))).not
    · exact (Poly.joined (hM.comp (by fun_prop)) (by fun_prop) (by fun_prop)).not.or
        ((hbit (by fun_prop) (by fun_prop)).or (hbit (by fun_prop) (by fun_prop)))
  -- what the test says for the code of a graph
  have key {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) (w : Word) :
      d (pair (encodeNat k) (graphWord G), w) = true ↔
        IsCover G (Finset.univ.filter fun i : Fin N => (w[i.val]? == some true) = true) ∧
        (Finset.univ.filter fun i : Fin N => (w[i.val]? == some true) = true).card ≤ k := by
    have hc : (marked (matrix G) w).length =
        (Finset.univ.filter fun i : Fin N => (w[i.val]? == some true) = true).card := by
      rw [marked, range_graph, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    simp only [d, number_pair, graphOf_pair, Bool.and_eq_true, isInput_iff.mpr ⟨N, G, k, rfl⟩,
      true_and, Bool.not_eq_true', ← Bool.not_eq_true, lt_length_iff, hc, not_lt]
    rw [and_comm]
    refine and_congr_left fun _ => ?_
    simp only [range_graph, List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, joined_matrix, length_ones, IsCover, Finset.mem_filter,
      Finset.mem_univ, ← imp_iff_not_or]
  refine inNP_iff_poly.mpr ⟨d, hd, X, fun x => ?_⟩
  constructor
  · classical
    rintro ⟨N, G, k, rfl, C, hC, hk⟩
    have hN := length_matrix_le G
    refine ⟨List.ofFn fun i => decide (i ∈ C), by simp [pair_def]; omega, (key G k _).mpr ?_⟩
    have : (Finset.univ.filter fun i : Fin N =>
        ((List.ofFn fun i => decide (i ∈ C))[i.val]? == some true) = true) = C := by ext i; simp
    rw [this]; exact ⟨hC, hk⟩
  · rintro ⟨w, -, h⟩
    have hx : isInput x = true := by simp only [d, Bool.and_eq_true] at h; exact h.1
    obtain ⟨N, G, k, rfl⟩ := isInput_iff.mp hx
    exact ⟨N, G, k, rfl, _, (key G k w).mp h⟩

/-- For `k ≤ n`: `k` vertices are joined to each other in `G` exactly if the complement has a
vertex cover with at most `n - k` elements. -/
theorem clique_iff_cover {N : ℕ} (G : SimpleGraph (Fin N)) {k : ℕ} (hk : k ≤ N) :
    (∃ s : Finset (Fin N), s.card = k ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Adj i j) ↔
      ∃ C : Finset (Fin N), IsCover Gᶜ C ∧ C.card ≤ N - k := by
  classical
  -- `K` is joined to each other in `G` exactly if `V \ K` is a cover of the complement
  have compl (K : Finset (Fin N)) :
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → G.Adj i j) ↔ IsCover Gᶜ Kᶜ := by
    simp only [IsCover, SimpleGraph.compl_adj, Finset.mem_compl]
    constructor
    · intro h i j ⟨hne, hn⟩
      by_contra hno
      push Not at hno
      exact hn (h i hno.1 j hno.2 hne)
    · intro h i hi j hj hne
      by_contra hn
      exact (h i j ⟨hne, hn⟩).elim (· hi) (· hj)
  constructor
  · rintro ⟨s, rfl, h⟩
    exact ⟨sᶜ, (compl s).mp h, by simp [Finset.card_compl]⟩
  · rintro ⟨C, hC, hc⟩
    -- enlarge `C` to exactly `n - k` elements
    obtain ⟨D, hCD, -, hD⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C) hc
      (by simp)
    refine ⟨Dᶜ, by rw [Finset.card_compl, hD, Fintype.card_fin]; omega, (compl _).mpr ?_⟩
    rw [compl_compl]
    exact fun u v e => (hC u v e).imp (hCD ·) (hCD ·)

/-- Two different places that are not joined. -/
def apart (M : List Word) (u v : Word) : Bool := !decide (u = v) && !joined M u v

lemma table_apart {N : ℕ} (G : SimpleGraph (Fin N)) :
    listWord (table (range (matrix G)) (apart (matrix G))) = graphWord Gᶜ := by
  classical
  rw [graphWord]
  congr 1
  rw [table, range_matrix, List.map_ofFn]
  congr 1; funext i
  simp only [comp_apply, List.map_ofFn]
  congr 1; funext j
  have := joined_matrix G i j
  rw [Bool.eq_iff_iff, comp_apply, apart, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    ← Bool.not_eq_true, ← Bool.not_eq_true, this]
  simp [Fin.ext_iff]

/-- The number `n - k`: the number of places `u ≥ k`. -/
def rest (M : List Word) (k : ℕ) : List Word :=
  (range M).filter fun u => (range M).any fun v =>
    decide (v.length = k) && decide (v.length ≤ u.length)

lemma length_rest {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) :
    (rest (matrix G) k).length = N - k := by
  rw [rest, range_graph, List.filter_map, List.length_map]
  have e : ((fun u : Word => ((List.finRange N).map fun i : Fin N => ones i.val).any fun v =>
      decide (v.length = k) && decide (v.length ≤ u.length)) ∘ fun i : Fin N => ones i.val) =
      fun i => decide (k ≤ i.val) := by
    funext i
    rw [Bool.eq_iff_iff]
    simp only [comp_apply, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq, length_ones]
    constructor
    · rintro ⟨j, rfl, h⟩; exact h
    · exact fun h => ⟨⟨k, by have := i.2; omega⟩, rfl, h⟩
  rw [e, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have : ((List.finRange N).filter fun i => decide (k ≤ i.val)).toFinset =
      Finset.univ.filter fun i : Fin N => k ≤ i.val := by ext i; simp
  rw [this, ← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun i : Fin N => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k N := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, h, rfl⟩; exact ⟨h, i.2⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨a, h'⟩, h, rfl⟩
  rw [this, Nat.card_Ico]

/-- A fixed input with the answer no: one edge and the number `0`. -/
noncomputable def no : Word := pair (encodeNat 0) (graphWord (⊤ : SimpleGraph (Fin 2)))

lemma no_not_mem : no ∉ vertexCover := by
  rw [no, mem_vertexCover]
  rintro ⟨C, hC, h⟩
  have : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
  subst this
  simpa using hC 0 1 (by simp)

/-- The pair `(complement of G, n - k)`, or the fixed input if `k > n`. -/
noncomputable def reduction (x : Word) : Word :=
  if isInput x && ((range (((([] : Word) :: graphOf x)).map fun _ => ([] : Word))).any fun u =>
      decide (u.length = number x)) then
    pair (encodeNat (rest (graphOf x) (number x)).length)
      (listWord (table (range (graphOf x)) (apart (graphOf x))))
  else no

theorem reduction_iff (x : Word) : x ∈ clique ↔ reduction x ∈ vertexCover := by
  by_cases hx : isInput x = true
  · obtain ⟨N, G, k, rfl⟩ := isInput_iff.mp hx
    have hlen : (matrix G).length = N := by simp [matrix]
    rw [mem_clique, reduction, hx, Bool.true_and]
    split
    · next h =>
      rw [lt_length_iff, number_pair, graphOf_pair, List.length_cons, hlen] at h
      rw [number_pair, graphOf_pair, length_rest, table_apart, mem_vertexCover,
        clique_iff_cover G (by omega)]
    · next h =>
      rw [lt_length_iff, number_pair, graphOf_pair, List.length_cons, hlen] at h
      refine iff_of_false ?_ no_not_mem
      rintro ⟨s, hs, -⟩
      have := s.card_le_univ
      rw [Fintype.card_fin] at this
      omega
  · refine iff_of_false ?_ (by simpa [reduction, hx] using no_not_mem)
    rintro ⟨N, G, k, rfl, -⟩
    exact hx (isInput_iff.mpr ⟨N, G, k, rfl⟩)

lemma poly_reduction : Poly reduction := by
  have hr : Poly fun x => range (graphOf x) := Poly.range poly_graphOf
  refine Poly.ite (poly_isInput.and (Poly.any (Poly.range (Poly.map
    ((Poly.const ([] : Word)).listCons poly_graphOf) (f := fun _ _ => ([] : Word)) (.const _)))
    (f := fun x u => decide (u.length = number x))
    (Poly.eq (Poly.wordLength (by fun_prop)) (poly_number.comp (by fun_prop))))) ?_ (.const _)
  refine Poly.pair (Poly.digits (Poly.length (Poly.filter hr (f := fun x u =>
    (range (graphOf x)).any fun v => decide (v.length = number x) &&
      decide (v.length ≤ u.length)) ?_)))
    (Poly.listWord (Poly.table hr (r := fun x => apart (graphOf x)) ?_))
  · exact Poly.any (α := Word × Word) (l := fun p => range (graphOf p.1)) (hr.comp (by fun_prop))
      (f := fun p v => decide (v.length = number p.1) && decide (v.length ≤ p.2.length))
      ((Poly.eq (Poly.wordLength (by fun_prop)) (poly_number.comp (by fun_prop))).and
        (Poly.lengthLE (by fun_prop) (by fun_prop)))
  · exact (Poly.eq (by fun_prop) (by fun_prop)).not.and
      (Poly.joined (poly_graphOf.comp (by fun_prop)) (by fun_prop) (by fun_prop)).not

/-- Part (c). -/
theorem vertexCover_complete : NPComplete vertexCover :=
  NpFacts.complete_of_reducible clique_complete vertexCover_inNP
    (reducible_iff_poly.mpr ⟨reduction, poly_reduction, reduction_iff⟩)

/-- comb.approx.vertex-cover.proof. (a) The inequalities for a matching to which no edge can be
added, and the 2-approximation in polynomial time. (b) The factor is attained for each `r ≥ 1`.
(c) The problem of vertex covers with at most `k` elements is NP-complete. -/
theorem vertex_cover :
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)),
        IsMaximal G M → IsCover G (ends M) ∧ M.card ≤ tau G ∧ tau G ≤ (ends M).card ∧
          (ends M).card = 2 * M.card ∧ 2 * M.card ≤ 2 * tau G) ∧
      ∃ A : Word → Word, IsPolyTime A ∧
        ∀ (N : ℕ) (G : SimpleGraph (Fin N)), ∃ (M : Finset (Sym2 (Fin N))) (l : List (Fin N)),
          A (graphWord G) = listWord (l.map fun i => encodeNat i.val) ∧ l.Nodup ∧
            IsMaximal G M ∧ l.toFinset = ends M ∧ IsCover G l.toFinset ∧
              l.length ≤ 2 * tau G) ∧
    (∀ r, 1 ≤ r → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      tau G = r ∧ ∀ M, IsMaximal G M → (ends M).card = 2 * r) ∧
    NPComplete vertexCover :=
  ⟨⟨fun _ _ _ _ _ => factor_two, two_approximation⟩,
    fun r hr => ⟨_, inferInstance, inferInstance, _, factor_attained r hr⟩, vertexCover_complete⟩

end Arche.Lessons.HardTours.VertexCover
