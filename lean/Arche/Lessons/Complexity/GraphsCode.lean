import Arche.Lessons.Complexity.GraphsTools
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# CLIQUE and 3-COL are in NP

A graph with the vertices `0, …, N - 1` is written as its adjacency matrix, the list of its `N`
rows. The two problems about graphs are defined as sets of words, and it is shown that a set of
vertices and a colouring are certificates that a machine checks in polynomial time.
-/

namespace Arche.Lessons.Complexity.GraphsCode

open Function Polynomial TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Computability (encodeNat)

open Classical in
/-- A graph as a word: the rows of its adjacency matrix, one after the other. -/
noncomputable def graphWord {N : ℕ} (G : SimpleGraph (Fin N)) : Word :=
  listWord (List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j))

/-- CLIQUE: the words that consist of a number `k` in binary form and a graph with `k` vertices of
which any two are joined. -/
def clique : Language Bool :=
  {x | ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (k : ℕ), x = pair (encodeNat k) (graphWord G) ∧
    ∃ s : Finset (Fin N), s.card = k ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Adj i j}

/-- 3-COL: the words of the graphs whose vertices can be coloured with three colours such that
joined vertices have different colours. -/
def threeCol : Language Bool :=
  {x | ∃ (N : ℕ) (G : SimpleGraph (Fin N)), x = graphWord G ∧
    ∃ c : Fin N → Fin 3, ∀ i j, G.Adj i j → c i ≠ c j}

/-! ### Graphs given by a list and a relation -/

variable {β : Type}

/-- The vertices are the places of the list `V`. They are joined if their entries are related. -/
def listGraph (V : List β) (r : β → β → Bool) (sym : ∀ x y, r x y = r y x)
    (irr : ∀ x, r x x = false) : SimpleGraph (Fin V.length) where
  Adj i j := r V[i] V[j] = true
  symm := ⟨fun i j h => by rw [sym]; exact h⟩
  loopless := ⟨fun i h => by rw [irr] at h; simp at h⟩

lemma table_eq (V : List β) (r : β → β → Bool) :
    table V r = List.ofFn fun i : Fin V.length => List.ofFn fun j : Fin V.length => r V[i] V[j] := by
  refine List.ext_getElem (by simp [table]) fun i h₁ h₂ => ?_
  refine List.ext_getElem (by simp [table]) fun j h₃ h₄ => by simp [table]

/-- The word of such a graph is the table of the relation. -/
lemma graphWord_listGraph (V : List β) (r : β → β → Bool) (sym irr) :
    graphWord (listGraph V r sym irr) = listWord (table V r) := by
  classical
  rw [graphWord, table_eq]
  congr 1; congr 1; funext i; congr 1; funext j
  rw [Bool.eq_iff_iff]; exact decide_eq_true_iff

lemma colour_iff (V : List β) (r : β → β → Bool) (sym irr) :
    (∃ c : Fin V.length → Fin 3, ∀ i j, (listGraph V r sym irr).Adj i j → c i ≠ c j) ↔
      ∃ κ : β → Fin 3, ∀ x ∈ V, ∀ y ∈ V, r x y = true → κ x ≠ κ y := by
  classical
  constructor
  · rintro ⟨c, h⟩
    refine ⟨fun x => if hx : x ∈ V then c ⟨V.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩ else 0,
      fun x hx y hy hr => ?_⟩
    simp only [hx, hy, dite_true]
    exact h _ _ (by simpa [listGraph] using hr)
  · rintro ⟨κ, h⟩
    exact ⟨fun i => κ V[i], fun i j e => h _ (by simp) _ (by simp) e⟩

lemma clique_iff [DecidableEq β] (V : List β) (r : β → β → Bool) (sym irr) (k : ℕ) :
    (∃ s : Finset (Fin V.length), s.card = k ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (listGraph V r sym irr).Adj i j) ↔
      ∃ t : Finset β, t.card = k ∧ (∀ x ∈ t, x ∈ V) ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r x y = true := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s.image fun i => V[i], ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, hs]
      intro i hi j hj e
      by_contra hne
      have := h i hi j hj hne
      change r V[i] V[j] = true at this
      rw [show V[i] = V[j] from e, irr] at this
      simp at this
    · simp only [Finset.mem_image]
      rintro _ ⟨i, -, rfl⟩
      simp
    · simp only [Finset.mem_image]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
      exact h i hi j hj fun e => hne (by rw [e])
  · rintro ⟨t, ht, hV, h⟩
    let f (x : t) : Fin V.length := ⟨V.idxOf x.1, List.idxOf_lt_length_iff.mpr (hV _ x.2)⟩
    have hf (x : t) : V[f x] = x.1 := by simp [f]
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ fun x y e => Subtype.ext (by rw [← hf, ← hf, e])]
      simpa using ht
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      change r V[f x] V[f y] = true
      rw [hf, hf]
      exact h _ x.2 _ y.2 fun e => hne (congrArg f (Subtype.ext e))

/-! ### Reading a graph -/

/-- The entry of a matrix; the places are given in ones. -/
def entry (M : List Word) (u v : Word) : Bool := (M[u.length]?.getD [])[v.length]? == some true

/-- Two places are joined. -/
def joined (M : List Word) (u v : Word) : Bool := !decide (u = v) && (entry M u v || entry M v u)

lemma joined_symm (M : List Word) (u v : Word) : joined M u v = joined M v u := by
  simp only [joined, Bool.or_comm, eq_comm]

lemma joined_irrefl (M : List Word) (u : Word) : joined M u u = false := by simp [joined]

/-- The graph that is read from a matrix. -/
def readGraph (M : List Word) : SimpleGraph (Fin (range M).length) :=
  listGraph (range M) (joined M) (joined_symm M) (joined_irrefl M)

/-- The matrix written again. -/
def rewrite (M : List Word) : Word := listWord (table (range M) (joined M))

lemma graphWord_readGraph (M : List Word) : graphWord (readGraph M) = rewrite M :=
  graphWord_listGraph _ _ _ _

section
variable {N : ℕ} (G : SimpleGraph (Fin N))

open Classical in
/-- The matrix of a graph. -/
noncomputable def matrix : List Word := List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)

lemma joined_matrix (i j : Fin N) : joined (matrix G) (ones i) (ones j) = true ↔ G.Adj i j := by
  have h (i j : Fin N) : entry (matrix G) (ones i) (ones j) = true ↔ G.Adj i j := by
    simp [entry, matrix]
  simp only [joined, Bool.and_eq_true, Bool.or_eq_true, h, Bool.not_eq_true', decide_eq_false_iff_not,
    ones_eq]
  exact ⟨fun ⟨_, h⟩ => h.elim id fun h => h.symm, fun h => ⟨fun e => h.ne (Fin.ext e), .inl h⟩⟩

lemma range_matrix : range (matrix G) = List.ofFn fun i : Fin N => ones i := by
  refine List.ext_getElem (by simp [range_eq, matrix]) fun i h₁ h₂ => by simp [range_eq]

lemma readList_graphWord : readList (graphWord G) = matrix G := by
  rw [graphWord, readList_listWord]; rfl

lemma rewrite_matrix : rewrite (matrix G) = graphWord G := by
  classical
  rw [rewrite, graphWord]
  congr 1
  rw [table, range_matrix, List.map_ofFn]
  congr 1; funext i
  simp only [comp_apply, List.map_ofFn]
  congr 1; funext j
  rw [Bool.eq_iff_iff, comp_apply, joined_matrix]; simp
end

section
variable {α : Type} [Coded α]

lemma Poly.entry {M : α → List Word} {u v : α → Word} (hM : Poly M) (hu : Poly u) (hv : Poly v) :
    Poly fun a => entry (M a) (u a) (v a) := by
  have h₁ : Poly fun a => (M a)[(u a).length]?.getD [] := by
    have := (Poly.get hM hu).optElim (.const []) (s := fun _ (w : Word) => w) (by fun_prop)
    convert this using 2 with a
    cases (M a)[(u a).length]? <;> rfl
  exact (Poly.ofFin (· == some true)).comp (Poly.getBit h₁ hv)

@[fun_prop] lemma Poly.joined {M : α → List Word} {u v : α → Word} (hM : Poly M) (hu : Poly u)
    (hv : Poly v) : Poly fun a => joined (M a) (u a) (v a) :=
  (Poly.eq hu hv).not.and ((Poly.entry hM hu hv).or (Poly.entry hM hv hu))

lemma Poly.rewrite {M : α → List Word} (hM : Poly M) : Poly fun a => rewrite (M a) :=
  Poly.listWord (Poly.table (Poly.range hM) (r := fun a => GraphsCode.joined (M a))
    (Poly.joined (hM.comp (by fun_prop)) (by fun_prop) (by fun_prop)))

/-- A test for all pairs of entries. -/
lemma Poly.allPairs {β : Type} [Coded β] {l : α → List β} (hl : Poly l) {f : α → β → β → Bool}
    (hf : Poly fun p : α × β × β => f p.1 p.2.1 p.2.2) :
    Poly fun a => (l a).all fun u => (l a).all fun v => f a u v :=
  Poly.all hl (f := fun a u => (l a).all fun v => f a u v)
    (Poly.all (α := α × β) (l := fun p => l p.1) (hl.comp (by fun_prop)) (f := fun p v => f p.1 p.2 v)
      (hf.comp (f := fun p : (α × β) × β => (p.1.1, p.1.2, p.2)) (by fun_prop)))
end

lemma length_matrix_le {N : ℕ} (G : SimpleGraph (Fin N)) : N ≤ (graphWord G).length := by
  have := length_le_listWord (matrix G)
  have e : (matrix G).length = N := by simp [matrix]
  rw [e] at this
  exact (Nat.le_add_right _ _).trans this

/-! ### Certificates -/

/-- The colour of a place: two words mark the vertices of the first two colours. -/
def colourAt (w : Word) (u : Word) : Fin 3 :=
  if (cut w).1[u.length]? == some true then 0 else if (cut w).2[u.length]? == some true then 1 else 2

instance : FinCoded (Fin 3) := .ofFintype _

/-- 3-COL is in NP: a colouring is a certificate. -/
theorem threeCol_inNP : InNP threeCol := by
  let d (q : Word × Word) : Bool := decide (rewrite (readList q.1) = q.1) &&
    (range (readList q.1)).all fun u => (range (readList q.1)).all fun v =>
      !joined (readList q.1) u v || !decide (colourAt q.2 u = colourAt q.2 v)
  have hd : Poly d := by
    have hc {α : Type} [Coded α] {w u : α → Word} (hw : Poly w) (hu : Poly u) :
        Poly fun a => colourAt (w a) (u a) :=
      Poly.ite ((Poly.ofFin (· == some true)).comp (Poly.getBit hw.cut.fst' hu)) (.const _)
        (Poly.ite ((Poly.ofFin (· == some true)).comp (Poly.getBit hw.cut.snd' hu)) (.const _)
          (.const _))
    have hM : Poly fun q : Word × Word => readList q.1 := by fun_prop
    have h₁ : Poly fun q : Word × Word => decide (rewrite (readList q.1) = q.1) :=
      Poly.eq (Poly.rewrite hM) (by fun_prop)
    have h₂ : Poly fun p : (Word × Word) × Word × Word =>
        !decide (colourAt p.1.2 p.2.1 = colourAt p.1.2 p.2.2) :=
      (Poly.eq (hc (w := fun p : (Word × Word) × Word × Word => p.1.2) (by fun_prop) (by fun_prop))
        (hc (w := fun p : (Word × Word) × Word × Word => p.1.2) (by fun_prop) (by fun_prop))).not
    have h₃ : Poly fun p : (Word × Word) × Word × Word => !joined (readList p.1.1) p.2.1 p.2.2 :=
      (Poly.joined (by fun_prop) (by fun_prop) (by fun_prop)).not
    exact h₁.and (Poly.allPairs (Poly.range hM) (h₃.or h₂))
  refine inNP_iff_poly.mpr ⟨d, hd, 3 * X + 1, fun x => ?_⟩
  constructor
  · rintro ⟨N, G, rfl, c, hc⟩
    have hN := length_matrix_le G
    refine ⟨pair (List.ofFn fun i => decide (c i = 0)) (List.ofFn fun i => decide (c i = 1)), ?_, ?_⟩
    · simp [pair_def, length_delim]; omega
    · have hκ (i : Fin N) : colourAt (pair (List.ofFn fun i => decide (c i = 0))
          (List.ofFn fun i => decide (c i = 1))) (ones i) = c i := by
        simp only [colourAt, cut_pair, length_ones, List.getElem?_ofFn, i.2, dite_true]
        generalize c i = e
        fin_cases e <;> rfl
      simp only [d, readList_graphWord, rewrite_matrix, range_matrix, decide_true, Bool.true_and,
        List.all_eq_true, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [hκ, hκ]
      by_cases h : G.Adj i j
      · simp [hc i j h]
      · simp [mt (joined_matrix G i j).mp h]
  · rintro ⟨w, -, h⟩
    simp only [d, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨_, readGraph (readList x), by rw [graphWord_readGraph, h.1],
      fun i => colourAt w (range (readList x))[i], fun i j e => ?_⟩
    have := h.2 _ (List.getElem_mem i.2) _ (List.getElem_mem j.2)
    change joined _ _ _ = true at e
    simp only [Fin.getElem_fin] at e ⊢
    simpa [e] using this

lemma card_places (l : List β) (p : β → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card = (l.filter p).length := by
  have h : l = (List.finRange l.length).map fun i => l[i] :=
    List.ext_getElem (by simp) (by simp)
  conv_rhs => rw [h, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext i; simp

/-- CLIQUE is in NP: a set of vertices is a certificate. -/
theorem clique_inNP : InNP clique := by
  let M (x : Word) := readList (cut x).2
  let k (x : Word) := value (cut x).1
  let S (q : Word × Word) : List Word :=
    (range (M q.1)).filter fun u => q.2[u.length]? == some true
  let d (q : Word × Word) : Bool := decide (pair (encodeNat (k q.1)) (rewrite (M q.1)) = q.1) &&
    (decide ((S q).length = k q.1) &&
      (S q).all fun u => (S q).all fun v => decide (u = v) || joined (M q.1) u v)
  have hM : Poly fun q : Word × Word => M q.1 := by simp only [M]; fun_prop
  have hk : Poly fun q : Word × Word => k q.1 := Poly.value (Poly.cut (by fun_prop)).fst'
  have hS : Poly S := Poly.filter (Poly.range hM) (f := fun q u => q.2[u.length]? == some true)
    ((Poly.ofFin (· == some true)).comp (Poly.getBit (by fun_prop) (by fun_prop)))
  have hd : Poly d := by
    refine (Poly.eq (Poly.pair hk.digits (Poly.rewrite hM)) (by fun_prop)).and
      ((Poly.eq (Poly.length hS) hk).and (Poly.allPairs hS
        (f := fun q u v => decide (u = v) || joined (M q.1) u v) ?_))
    exact (Poly.eq (by fun_prop) (by fun_prop)).or
      (Poly.joined (hM.comp (by fun_prop)) (by fun_prop) (by fun_prop))
  refine inNP_iff_poly.mpr ⟨d, hd, X, fun x => ?_⟩
  constructor
  · classical
    rintro ⟨N, G, _, rfl, s, rfl, hs⟩
    have hN := length_matrix_le G
    have e₁ : M (pair (encodeNat s.card) (graphWord G)) = matrix G := by
      simp only [M, cut_pair, readList_graphWord]
    have e₂ : k (pair (encodeNat s.card) (graphWord G)) = s.card := by
      simp only [k, cut_pair, value_encodeNat]
    let w : Word := List.ofFn fun i => decide (i ∈ s)
    have hw (i : Fin N) : (w[(ones i).length]? == some true) = decide (i ∈ s) := by
      simp [w]
    have hS : S (pair (encodeNat s.card) (graphWord G), w) =
        ((List.finRange N).filter fun i => decide (i ∈ s)).map fun i : Fin N => ones i := by
      simp only [S, e₁, range_matrix, List.ofFn_eq_map, List.filter_map]
      congr 2
      funext i; exact hw i
    refine ⟨w, by simp [w, pair_def]; omega, ?_⟩
    simp only [d, hS, e₁, e₂, rewrite_matrix, decide_true, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.length_map, List.all_eq_true, List.mem_map, List.mem_filter]
    constructor
    · rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    · rintro _ ⟨i, ⟨-, hi⟩, rfl⟩ _ ⟨j, ⟨-, hj⟩, rfl⟩
      by_cases h : i = j
      · simp [h]
      · simp [(joined_matrix G i j).mpr (hs i hi j hj h)]
  · rintro ⟨w, -, h⟩
    simp only [d, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨_, readGraph (M x), k x, by rw [graphWord_readGraph, h.1],
      Finset.univ.filter fun i => (w[(range (M x))[i].length]? == some true) = true, ?_, ?_⟩
    · rw [← h.2.1]; exact card_places (range (M x)) fun u => w[u.length]? == some true
    · intro i hi j hj hne
      have mem (i : Fin (range (M x)).length)
          (hi : i ∈ Finset.univ.filter fun i => (w[(range (M x))[i].length]? == some true) = true) :
          (range (M x))[i] ∈ S (x, w) :=
        List.mem_filter.mpr ⟨List.getElem_mem i.2, (Finset.mem_filter.mp hi).2⟩
      have := h.2.2 _ (mem i hi) _ (mem j hj)
      rw [Bool.or_eq_true, decide_eq_true_eq] at this
      refine this.resolve_left fun e => hne ?_
      simpa [range_eq, Fin.ext_iff] using e

end Arche.Lessons.Complexity.GraphsCode
