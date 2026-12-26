import Mathlib.Tactic
import Arche.Lessons.Matchings.ErdosKoRado
import Arche.Lessons.DiscreteGeometry.KneserSigns

/-! Groups of ninety among two hundred: a graph in which all vertices look alike, and which needs far
more colours than the size of its largest set without edges suggests. -/

namespace Arche.Lessons.Next.N7Colours.Crowding
open Finset
open DiscreteGeometry.KneserGraph Matchings.ErdosKoRado

/-- A group of `90` among `200` people. -/
abbrev Group := {A : Finset (Fin 200) // #A = 90}

/-- Two groups are joined if they have nobody in common. -/
abbrev G : SimpleGraph Group := kneser 200 90

/-- A set of vertices without edges. -/
def Free {V : Type*} (H : SimpleGraph V) (s : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ s, ¬H.Adj x y

/-- Every permutation of the people gives a symmetry of the graph. -/
def symmetry (σ : Equiv.Perm (Fin 200)) : G ≃g G where
  toEquiv := (Equiv.finsetCongr σ).subtypeEquiv fun A => by simp
  map_rel_iff' := by
    intro A B
    simp [kneser, Subtype.ext_iff]

/-- Any group can be carried to any other. -/
lemma alike (A B : Group) : ∃ φ : G ≃g G, φ A = B := by
  classical
  let e : {x // x ∈ A.1} ≃ {x // x ∈ B.1} := Fintype.equivOfCardEq (by simp [A.2, B.2])
  refine ⟨symmetry e.extendSubtype, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 (show x ∈ A.1.map e.extendSubtype.toEmbedding from hx)
    exact e.extendSubtype_mem y hy
  · rw [B.2, (symmetry e.extendSubtype A).2]

lemma groups : Fintype.card Group = Nat.choose 200 90 := by simp

/-- Counting vertices of the graph is the same as counting sets with `k` elements. -/
lemma count_vertices {n k : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    #(univ.filter fun A : {A : Finset (Fin n) // #A = k} => P A.1) =
      #((univ.powersetCard k).filter P) := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext A
  simp [and_comm]

/-- The theorem of Erdős, Ko and Rado bounds a set without edges, and the groups with one given
person reach the bound. -/
lemma largest : IsGreatest {m | ∃ s : Finset Group, #s = m ∧ Free G s} (Nat.choose 199 89) := by
  classical
  constructor
  · obtain ⟨h, -, size⟩ := sharpStar (n := 200) (k := 90) 0 (by norm_num)
    refine ⟨univ.filter fun A : Group => (0 : Fin 200) ∈ A.1, ?_, ?_⟩
    · rw [← size]
      unfold Matchings.ErdosKoRado.star
      convert count_vertices (n := 200) (k := 90) (fun A => (0 : Fin 200) ∈ A)
    · intro A hA B hB adj
      exact disjoint_left.1 adj.2 (mem_filter.1 hA).2 (mem_filter.1 hB).2
  · rintro m ⟨s, rfl, hs⟩
    have meet : Meet (s.map (Function.Embedding.subtype _)) := by
      intro A hA B hB
      obtain ⟨A, hA', rfl⟩ := mem_map.1 hA
      obtain ⟨B, hB', rfl⟩ := mem_map.1 hB
      by_contra! h
      exact hs A hA' B hB' (adj_of_disjoint (by norm_num) (disjoint_left.2 h))
    have := (katona (n := 200) (k := 90) (by norm_num) (by norm_num) _ (fun A hA => by
      obtain ⟨A, -, rfl⟩ := mem_map.1 hA
      exact A.2) meet).1
    rwa [card_map] at this

/-- The share of the largest set is `90 / 200`. -/
lemma share : 200 * Nat.choose 199 89 = 90 * Nat.choose 200 90 := by
  have := Nat.add_one_mul_choose_eq 199 89
  linarith

lemma quotient : ⌈(Nat.choose 200 90 : ℚ) / Nat.choose 199 89⌉₊ = 3 := by
  have pos : (0 : ℚ) < Nat.choose 199 89 := by exact_mod_cast Nat.choose_pos (by norm_num)
  have h : (200 : ℚ) * Nat.choose 199 89 = 90 * Nat.choose 200 90 := by exact_mod_cast share
  have e : (Nat.choose 200 90 : ℚ) / Nat.choose 199 89 = 20 / 9 := by
    rw [div_eq_div_iff pos.ne' (by norm_num)]
    linarith
  rw [e, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- By the theorem of Lovász `200 - 180 + 2 = 22` colours are needed. -/
lemma colours : G.chromaticNumber = (22 : ℕ) :=
  DiscreteGeometry.KneserSigns.kneser_signs 200 90 (by norm_num) (by norm_num)

/-- The groups that are left when one takes away those with person `0`, those with person `1`, and
so on, `j` times. -/
def left (j : ℕ) : Set Group := {A | ∀ x ∈ A.1, j ≤ x.val}

/-- What is left still needs at least `22 - j` colours, because each step costs one colour. -/
lemma left_needs (j q : ℕ) (h : (G.induce (left j)).Colorable q) : 22 ≤ j + q := by
  classical
  obtain ⟨c⟩ := h
  have key : ∀ A : Group, A ∉ left j → ∃ x ∈ A.1, x.val < j := by
    intro A hA
    by_contra! h
    exact hA h
  choose f hf hj using key
  have col : G.Colorable (j + q) := by
    refine ⟨SimpleGraph.Coloring.mk (fun A => if h : A ∈ left j then ⟨j + c ⟨A, h⟩, by
      have := (c ⟨A, h⟩).2; omega⟩ else ⟨f A h, by have := hj A h; omega⟩) ?_⟩
    intro A B adj e
    by_cases h : A ∈ left j <;> by_cases h' : B ∈ left j <;>
      simp only [h, h', dite_true, dite_false, Fin.mk.injEq] at e
    · exact c.valid (show (G.induce (left j)).Adj ⟨A, h⟩ ⟨B, h'⟩ from adj) (Fin.ext (by omega))
    · have := hj B h'; omega
    · have := hj A h; omega
    · have hB := hf B h'
      rw [← Fin.ext e] at hB
      exact disjoint_left.1 adj.2 (hf A h) hB
  have := SimpleGraph.chromaticNumber_le_iff_colorable.2 col
  rw [colours] at this
  exact_mod_cast this

/-- After `j` steps the sets among the other people are left. -/
lemma count_left {n k : ℕ} (j : ℕ) :
    {A : {A : Finset (Fin n) // #A = k} | ∀ x ∈ A.1, j ≤ x.val}.ncard = Nat.choose (n - j) k := by
  classical
  have size : #(univ.filter fun x : Fin n => j ≤ x.val) = n - j := by
    rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨fun ⟨a, h, e⟩ => e ▸ ⟨h, a.2⟩, fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩
  rw [← size, ← card_powersetCard, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext A
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_coe, mem_powersetCard]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨fun x hx => mem_filter.2 ⟨mem_univ _, hB x hx⟩, B.2⟩
  · rintro ⟨h, hA⟩
    exact ⟨⟨A, hA⟩, fun x hx => (mem_filter.1 (h hx)).2, rfl⟩

/-- After ten steps `C(190, 90)` groups are left. -/
lemma left_card : (left 10).ncard = Nat.choose 190 90 := count_left (n := 200) (k := 90) 10

lemma left_small : 400 * Nat.choose 190 90 < Nat.choose 200 90 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num),
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

/-- The refuted claim: in a finite graph with `n ≥ 1` vertices that all look alike, in which `a` is
the largest number of vertices without an edge between them, `⌈n / a⌉` colours are enough. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (a : ℕ), 1 ≤ Fintype.card V →
    (∀ x y, ∃ φ : H ≃g H, φ x = y) → IsGreatest {m | ∃ s : Finset V, #s = m ∧ Free H s} a →
    H.Colorable ⌈(Fintype.card V : ℚ) / a⌉₊

/-- `comb.colours.false-crowding.witness`. The graph of the groups of `90` among `200` people refutes
the claim: all vertices look alike, the largest number of groups without an edge is
`C(199, 89) = 90 / 200 * C(200, 90)`, the quotient gives `3`, and `22` colours are needed. When the
groups with one of ten persons are taken away, less than one group in `400` is left, but at least
`12` colours are needed for these. -/
theorem ninety :
    (∀ A B : Group, ∃ φ : G ≃g G, φ A = B) ∧
    Fintype.card Group = Nat.choose 200 90 ∧
    IsGreatest {m | ∃ s : Finset Group, #s = m ∧ Free G s} (Nat.choose 199 89) ∧
    (Nat.choose 199 89 : ℚ) = 90 / 200 * Nat.choose 200 90 ∧
    ⌈(Fintype.card Group : ℚ) / Nat.choose 199 89⌉₊ = 3 ∧
    G.chromaticNumber = (22 : ℕ) ∧
    (400 * (left 10).ncard < Fintype.card Group ∧
      ∀ q, (G.induce (left 10)).Colorable q → 12 ≤ q) ∧
    ¬Claim := by
  have three : ⌈(Fintype.card Group : ℚ) / Nat.choose 199 89⌉₊ = 3 := by rw [groups, quotient]
  refine ⟨alike, groups, largest, ?_, three, colours, ⟨?_, fun q h => ?_⟩, fun claim => ?_⟩
  · have : (200 : ℚ) * Nat.choose 199 89 = 90 * Nat.choose 200 90 := by exact_mod_cast share
    linarith
  · rw [left_card, groups]
    exact left_small
  · have := left_needs 10 q h
    omega
  · have h := claim Group G _ (by rw [groups]; exact Nat.choose_pos (by norm_num)) alike largest
    rw [three] at h
    have := SimpleGraph.chromaticNumber_le_iff_colorable.2 h
    rw [colours] at this
    exact absurd this (by norm_cast)

end Arche.Lessons.Next.N7Colours.Crowding
