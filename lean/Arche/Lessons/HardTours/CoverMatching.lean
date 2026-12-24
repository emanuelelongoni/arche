import Arche.Lessons.HardTours.TourHardness
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Sym.Card

/-!
# Vertex covers from matchings

Parts (a) and (b) of `comb.approx.vertex-cover`: the ends of a matching that cannot be enlarged are
a cover with at most twice the least number of elements, a machine finds one in polynomial time, and
the factor two is attained. Part (c) and the whole theorem are in `VertexCover`.
-/

namespace Arche.Lessons.HardTours.CoverMatching

open Function Polynomial TauCeti.Computability TauCeti.BitString
open Arche.Lessons.Complexity
open Arche.Lessons.Complexity.Loops (Word)
open Computability (encodeNat)
open GraphsCode
open TourHardness (Poly.wordLength range_graph)

section
variable {V : Type} (G : SimpleGraph V)

/-- Every edge has at least one end in `C`. -/
def IsCover (C : Finset V) : Prop := ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

/-- The least number of elements of a vertex cover. -/
noncomputable def tau : ℕ := sInf {c | ∃ C, IsCover G C ∧ C.card = c}

/-- A set of edges of which no two have a common end. -/
def IsMatching (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

variable [DecidableEq V]

/-- A matching to which no edge can be added. -/
def IsMaximal (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ ∀ e ∈ G.edgeSet, IsMatching G (insert e M) → e ∈ M

/-- The set of the ends of the edges of `M`. -/
def ends (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

variable {G}

lemma mem_ends {M : Finset (Sym2 V)} {v : V} : v ∈ ends M ↔ ∃ e ∈ M, v ∈ e := by simp [ends]

omit [DecidableEq V] in
lemma tau_le {C : Finset V} (h : IsCover G C) : tau G ≤ C.card := Nat.sInf_le ⟨C, h, rfl⟩

omit [DecidableEq V] in
lemma exists_tau [Fintype V] (G : SimpleGraph V) : ∃ C, IsCover G C ∧ C.card = tau G :=
  Nat.sInf_mem (s := {c | ∃ C, IsCover G C ∧ C.card = c})
    ⟨_, Finset.univ, fun _ _ _ => .inl (Finset.mem_univ _), rfl⟩

/-! ### Step 1 -/

/-- An edge without an end in `C` could be added. -/
lemma cover_of_maximal {M : Finset (Sym2 V)} (h : IsMaximal G M) : IsCover G (ends M) := by
  intro u v e
  by_contra hno
  rw [not_or, mem_ends, mem_ends] at hno
  have apart (f) (hf : f ∈ M) (w) (h₁ : w ∈ s(u, v)) (h₂ : w ∈ f) : False := by
    rcases Sym2.mem_iff.mp h₁ with rfl | rfl
    exacts [hno.1 ⟨f, hf, h₂⟩, hno.2 ⟨f, hf, h₂⟩]
  refine hno.1 ⟨s(u, v), h.2 _ e ⟨?_, ?_⟩, Sym2.mem_mk_left _ _⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    exacts [e, h.1.1 f hf]
  · intro f hf g hg w hw hw'
    rcases Finset.mem_insert.mp hf with rfl | hf <;> rcases Finset.mem_insert.mp hg with rfl | hg
    exacts [rfl, (apart g hg w hw hw').elim, (apart f hf w hw' hw).elim, h.1.2 f hf g hg w hw hw']

/-- The edges have no common ends, so there are `2 |M|` ends. -/
lemma card_ends {M : Finset (Sym2 V)} (h : IsMatching G M) : (ends M).card = 2 * M.card := by
  rw [ends, Finset.card_biUnion, Finset.sum_congr rfl fun e he =>
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (h.1 e he))]
  · simp [mul_comm]
  · intro e he f hf hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hne (h.2 e he f hf v (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hv'))

omit [DecidableEq V] in
/-- Every cover contains an end of each edge of a matching, and these ends are different. -/
lemma card_le_cover {M : Finset (Sym2 V)} (h : IsMatching G M) {C : Finset V} (hC : IsCover G C) :
    M.card ≤ C.card := by
  have (e : M) : ∃ v ∈ C, v ∈ e.1 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      rcases hC u v (h.1 _ he) with hu | hv
      exacts [⟨u, hu, Sym2.mem_mk_left _ _⟩, ⟨v, hv, Sym2.mem_mk_right _ _⟩]
  choose f hf hfe using this
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn f (fun e _ => hf e) fun e _ e' _ he => Subtype.ext ?_
  exact h.2 _ e.2 _ e'.2 (f e) (hfe e) (he ▸ hfe e')

/-- Part (a), the inequalities. -/
theorem factor_two [Fintype V] {M : Finset (Sym2 V)} (h : IsMaximal G M) :
    IsCover G (ends M) ∧ M.card ≤ tau G ∧ tau G ≤ (ends M).card ∧
      (ends M).card = 2 * M.card ∧ 2 * M.card ≤ 2 * tau G := by
  obtain ⟨C, hC, e⟩ := exists_tau G
  have := card_le_cover h.1 hC
  exact ⟨cover_of_maximal h, e ▸ this, tau_le (cover_of_maximal h), card_ends h.1, by omega⟩

/-! ### Going through the edges once -/

/-- The two pairs have a common end. -/
def meet (p q : V × V) : Bool :=
  (decide (p.1 = q.1) || decide (p.1 = q.2)) || (decide (p.2 = q.1) || decide (p.2 = q.2))

/-- Add an edge if it has no common end with those already chosen. -/
def choose (N : List (V × V)) (p : V × V) : List (V × V) := if N.any (meet p) then N else p :: N

/-- Begin with the empty set and go through all edges. -/
def greedy (E : List (V × V)) : List (V × V) := E.foldl choose []

lemma greedy_append (E : List (V × V)) (p : V × V) :
    greedy (E ++ [p]) = choose (greedy E) p := by simp [greedy]

lemma meet_iff {p q : V × V} : meet p q = true ↔ ∃ v, v ∈ s(p.1, p.2) ∧ v ∈ s(q.1, q.2) := by
  simp only [meet, Bool.or_eq_true, decide_eq_true_eq, Sym2.mem_iff]
  constructor
  · rintro ((h | h) | h | h)
    exacts [⟨_, .inl rfl, .inl h⟩, ⟨_, .inl rfl, .inr h⟩, ⟨_, .inr rfl, .inl h⟩,
      ⟨_, .inr rfl, .inr h⟩]
  · rintro ⟨v, rfl | rfl, h | h⟩ <;> simp [h]

lemma meet_symm {p q : V × V} (h : meet p q = true) : meet q p = true := by
  rw [meet_iff] at h ⊢
  obtain ⟨v, h₁, h₂⟩ := h
  exact ⟨v, h₂, h₁⟩

/-- An edge that was refused has a common end with a chosen edge, and this remains so. -/
lemma greedy_spec (E : List (V × V)) : (greedy E).reverse.Sublist E ∧
    (greedy E).Pairwise (fun p q => ¬ meet p q = true) ∧
    ∀ p ∈ E, ∃ q ∈ greedy E, meet p q = true := by
  induction E using List.reverseRecOn with
  | nil => simp [greedy]
  | append_singleton E p ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [greedy_append, choose]
    split
    · next h =>
      refine ⟨h₁.trans (List.sublist_append_left _ _), h₂, fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h₃ q hq
      · rw [List.mem_singleton.mp hq]; simpa using h
    · next h =>
      refine ⟨by simpa using h₁.append (List.Sublist.refl [p]), List.pairwise_cons.mpr
        ⟨fun q hq e => h (List.any_eq_true.mpr ⟨q, hq, e⟩), h₂⟩, fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨r, hr, e⟩ := h₃ q hq
        exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
      · rw [List.mem_singleton.mp hq]
        exact ⟨p, List.mem_cons_self, by simp [meet]⟩

/-- The chosen edges as a set, and the list of their ends. -/
def chosen (E : List (V × V)) : Finset (Sym2 V) := ((greedy E).map fun p => s(p.1, p.2)).toFinset
def endList (E : List (V × V)) : List V := (greedy E).flatMap fun p => [p.1, p.2]

/-- The chosen edges are a matching to which no edge can be added. -/
theorem greedy_maximal {E : List (V × V)} (hE : ∀ p, p ∈ E ↔ G.Adj p.1 p.2) :
    IsMaximal G (chosen E) ∧ (endList E).Nodup ∧ (endList E).toFinset = ends (chosen E) := by
  obtain ⟨h₁, h₂, h₃⟩ := greedy_spec E
  have adj (p) (hp : p ∈ greedy E) : G.Adj p.1 p.2 :=
    (hE p).mp (h₁.subset (List.mem_reverse.mpr hp))
  have mem (e) : e ∈ chosen E ↔ ∃ p ∈ greedy E, s(p.1, p.2) = e := by simp [chosen]
  have same (p) (hp : p ∈ greedy E) (q) (hq : q ∈ greedy E) (h : meet p q = true) : p = q := by
    by_contra hne
    have : Std.Symm fun p q : V × V => ¬ meet p q = true := ⟨fun _ _ h h' => h (meet_symm h')⟩
    exact h₂.forall hp hq hne h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := (mem e).mp he
    exact adj p hp
  · intro e he f hf v hv hv'
    obtain ⟨p, hp, rfl⟩ := (mem e).mp he
    obtain ⟨q, hq, rfl⟩ := (mem f).mp hf
    rw [same p hp q hq (meet_iff.mpr ⟨v, hv, hv'⟩)]
  · intro e he hins
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨q, hq, h⟩ := h₃ (u, w) ((hE _).mpr he)
      obtain ⟨v, hv, hv'⟩ := meet_iff.mp h
      have hq' := (mem _).mpr ⟨q, hq, rfl⟩
      rw [hins.2 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hq') v hv hv']
      exact hq'
  · refine List.nodup_flatMap.mpr ⟨fun p hp => by simpa using (adj p hp).ne, h₂.imp ?_⟩
    intro p q h v hv hv'
    exact h (meet_iff.mpr ⟨v, by simpa using hv, by simpa using hv'⟩)
  · ext v
    simp [endList, mem_ends, mem]
end

/-! ### The greedy choice on a machine -/

lemma greedy_map {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Injective f)
    (E : List (A × A)) : greedy (E.map (Prod.map f f)) = (greedy E).map (Prod.map f f) := by
  induction E using List.reverseRecOn with
  | nil => rfl
  | append_singleton E p ih =>
    have e : ((greedy E).map (Prod.map f f)).any (meet (Prod.map f f p)) =
        (greedy E).any (meet p) := by
      simp only [List.any_map, Function.comp_def, meet, Prod.map, hf.eq_iff]
      rfl
    rw [List.map_append, List.map_singleton, greedy_append, greedy_append, ih, choose, choose, e]
    split <;> simp

/-- The edges that are read from a matrix, each in both directions. -/
def edgeList (M : List Word) : List (Word × Word) :=
  (range M).flatMap fun u => ((range M).filter (joined M u)).map fun v => (u, v)

open Classical in
/-- The edges of a graph, each in both directions. -/
noncomputable def edgesOf {N : ℕ} (G : SimpleGraph (Fin N)) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i => ((List.finRange N).filter fun j => G.Adj i j).map fun j => (i, j)

lemma mem_edgesOf {N : ℕ} (G : SimpleGraph (Fin N)) (p : Fin N × Fin N) :
    p ∈ edgesOf G ↔ G.Adj p.1 p.2 := by
  obtain ⟨i, j⟩ := p
  simp [edgesOf]

lemma edgeList_matrix {N : ℕ} (G : SimpleGraph (Fin N)) :
    edgeList (matrix G) = (edgesOf G).map (Prod.map (fun i => ones i.val) fun i => ones i.val) := by
  classical
  rw [edgeList, range_graph, edgesOf, List.flatMap_map, List.map_flatMap]
  congr 1; funext i
  rw [List.filter_map, List.map_map, List.map_map]
  have : (joined (matrix G) (ones i.val) ∘ fun j : Fin N => ones j.val) =
      fun j => decide (G.Adj i j) := by
    funext j
    rw [Bool.eq_iff_iff, comp_apply, joined_matrix]; simp
  rw [this]; rfl

/-- The cover that the machine finds, as the list of the numbers of its vertices in binary form. -/
def coverWord (x : Word) : Word :=
  listWord ((greedy (edgeList (readList x))).flatMap fun p =>
    [encodeNat p.1.length, encodeNat p.2.length])

lemma poly_coverWord : Poly coverWord := by
  have hE : Poly edgeList := by
    refine Poly.flatMap (Poly.range .id)
      (f := fun M u => ((range M).filter (joined M u)).map fun v => (u, v)) ?_
    refine Poly.map (α := List Word × Word) (l := fun p => (range p.1).filter (joined p.1 p.2)) ?_
      (f := fun p v => (p.2, v)) (by fun_prop)
    exact Poly.filter (α := List Word × Word) (l := fun p => range p.1)
      ((Poly.range .id).comp (by fun_prop)) (f := fun p v => joined p.1 p.2 v)
      (Poly.joined (by fun_prop) (by fun_prop) (by fun_prop))
  have hg : Poly fun E : List (Word × Word) => greedy E := by
    refine Poly.foldl .id (init := fun _ => ([] : List (Word × Word))) (.const _)
      (step := fun _ => choose) ?_ ⟨X, fun E pre hp => ?_⟩
    · have : Poly fun p : (List (Word × Word) × List (Word × Word)) × Word × Word =>
          p.1.2.any (meet p.2) :=
        Poly.any (α := (List (Word × Word) × List (Word × Word)) × Word × Word)
          (l := fun p => p.1.2) (by fun_prop) (f := fun p => meet p.2) (by unfold meet; fun_prop)
      exact this.ite (by fun_prop) (by fun_prop)
    · have h := sz_sublist ((greedy_spec pre).1.trans hp.sublist)
      rw [sz_perm (List.reverse_perm _)] at h
      simpa [greedy] using h
  refine Poly.listWord (Poly.flatMap (hg.comp (hE.comp (by fun_prop)))
    (f := fun _ (p : Word × Word) => [encodeNat p.1.length, encodeNat p.2.length]) ?_)
  have h₁ : Poly fun p : Word × Word × Word => encodeNat p.2.1.length :=
    Poly.digits (Poly.wordLength (by fun_prop))
  have h₂ : Poly fun p : Word × Word × Word => encodeNat p.2.2.length :=
    Poly.digits (Poly.wordLength (by fun_prop))
  exact h₁.listCons (h₂.listCons (.const _))

/-- Part (a), the algorithm: a machine finds in polynomial time the ends of a matching to which no
edge can be added. So it is a 2-approximation for the smallest vertex cover. -/
theorem two_approximation : ∃ A : Word → Word, IsPolyTime A ∧
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)), ∃ (M : Finset (Sym2 (Fin N))) (l : List (Fin N)),
      A (graphWord G) = listWord (l.map fun i => encodeNat i.val) ∧ l.Nodup ∧
        IsMaximal G M ∧ l.toFinset = ends M ∧ IsCover G l.toFinset ∧ l.length ≤ 2 * tau G := by
  refine ⟨coverWord, poly_coverWord.isPolyTime, fun N G => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := greedy_maximal (mem_edgesOf G)
  obtain ⟨h₄, -, -, h₅, h₆⟩ := factor_two h₁
  refine ⟨chosen (edgesOf G), endList (edgesOf G), ?_, h₂, h₁, h₃, h₃ ▸ h₄, ?_⟩
  · have hinj : Injective fun i : Fin N => ones i.val := fun i j h => Fin.ext (ones_inj h)
    rw [coverWord, readList_graphWord, edgeList_matrix, greedy_map hinj, endList, List.flatMap_map,
      List.map_flatMap]
    simp
  · rw [← List.toFinset_card_of_nodup h₂, h₃, h₅]; exact h₆

/-! ### Step 2 -/

/-- Part (b): in the graph with the vertices `a i`, `b j` and all edges `a i b j` every matching
that cannot be enlarged has `r` edges. -/
theorem factor_attained (r : ℕ) (_ : 1 ≤ r) : let G := completeBipartiteGraph (Fin r) (Fin r)
    tau G = r ∧ ∀ M, IsMaximal G M → (ends M).card = 2 * r := by
  classical
  intro G
  -- the vertices `a i` form a cover
  have hA : IsCover G (Finset.univ.image Sum.inl) := by
    rintro (i | i) (j | j) h <;> simp_all [G]
  have hle : tau G ≤ r := (tau_le hA).trans (Finset.card_image_le.trans (by simp))
  have key (M) (hM : IsMaximal G M) : r ≤ M.card := by
    by_contra hlt
    -- `M` misses some `a i` and some `b j`
    have miss (s : Fin r → Fin r ⊕ Fin r) (hs : ∀ i j v, v ∈ G.edgeSet → s i ∈ v → s j ∈ v → i = j) :
        ∃ i, s i ∉ ends M := by
      by_contra hall
      push Not at hall
      choose f hf hfe using fun i => mem_ends.mp (hall i)
      have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := M) f (fun i _ => hf i)
        fun i _ j _ e => hs i j (f i) (hM.1.1 _ (hf i)) (hfe i) (e ▸ hfe j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact hlt this
    obtain ⟨i, hi⟩ := miss Sum.inl fun i j v => by
      induction v using Sym2.ind with
      | _ u w => rcases u with u | u <;> rcases w with w | w <;> simp [G] <;> rintro rfl rfl <;> rfl
    obtain ⟨j, hj⟩ := miss Sum.inr fun i j v => by
      induction v using Sym2.ind with
      | _ u w => rcases u with u | u <;> rcases w with w | w <;> simp [G] <;> rintro rfl rfl <;> rfl
    -- so `a i b j` can be added
    rcases cover_of_maximal hM (.inl i) (.inr j) (by simp [G]) with h | h
    exacts [hi h, hj h]
  obtain ⟨E, hE⟩ : ∃ M, IsMaximal G M := by
    refine ⟨_, (greedy_maximal (G := G) (E := Finset.univ.toList.filter fun p => G.Adj p.1 p.2)
      fun p => by simp).1⟩
  have h₁ := key E hE
  have h₂ := (factor_two hE).2.1
  refine ⟨by omega, fun M hM => ?_⟩
  obtain ⟨-, h₃, -, h₄, -⟩ := factor_two hM
  have := key M hM
  omega

end Arche.Lessons.HardTours.CoverMatching
