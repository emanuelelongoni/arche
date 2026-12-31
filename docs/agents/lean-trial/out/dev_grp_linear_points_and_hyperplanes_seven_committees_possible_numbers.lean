import Mathlib

namespace Trial

open Matrix

abbrev V := Fin 3 → ZMod 2

/-- The seven nonzero vectors, the points of `PG(2,𝔽₂)`. -/
def points : Finset V := (Finset.univ : Finset V).erase 0

lemma card_points : points.card = 7 := by simp [points]

lemma mem_points {v : V} : v ∈ points ↔ v ≠ 0 := by simp [points]

/-- Points kept by a linear renaming `A`. -/
def kept (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Finset V :=
  points.filter (fun v => A *ᵥ v = v)

/-- Fixed vectors of `A`, including the origin: a linear subspace. -/
def fixed (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Submodule (ZMod 2) V :=
  LinearMap.ker (mulVecLin (A - 1))

lemma mem_fixed (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (v : V) :
    v ∈ fixed A ↔ A *ᵥ v = v := by
  simp [fixed, sub_eq_zero]

lemma finrank_V : Module.finrank (ZMod 2) V = 3 := by
  unfold V
  exact Module.finrank_pi (ZMod 2)

lemma natCard_submodule (W : Submodule (ZMod 2) V) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)]
  simp [Nat.card_eq_fintype_card, ZMod.card]

lemma finrank_le_three (W : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) W ≤ 3 := by
  have := Submodule.finrank_le W
  rwa [finrank_V] at this

lemma natCard_mem (W : Submodule (ZMod 2) V) :
    Nat.card W = 1 ∨ Nat.card W = 2 ∨ Nat.card W = 4 ∨ Nat.card W = 8 := by
  have hpow := natCard_submodule W
  have hle := finrank_le_three W
  have : Module.finrank (ZMod 2) W = 0 ∨ Module.finrank (ZMod 2) W = 1 ∨
      Module.finrank (ZMod 2) W = 2 ∨ Module.finrank (ZMod 2) W = 3 := by omega
  rcases this with h | h | h | h <;> simp [hpow, h]

lemma add_eq_zero_iff_eq {v w : V} : v + w = 0 ↔ v = w := by
  constructor
  · intro h
    have : v = -w := add_eq_zero_iff_eq_neg.mp h
    simpa [CharTwo.neg_eq] using this
  · intro h
    simp [h, CharTwo.add_self_eq_zero]

lemma kept_card_add_one (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    (kept A).card + 1 = Nat.card (fixed A) := by
  classical
  have h0 : (0 : V) ∈ fixed A := by simp
  have himg : (fixed A : Set V) = insert 0 (kept A) := by
    ext v
    by_cases hv : v = 0
    · subst hv
      simp [h0, kept, points]
    · simp [kept, mem_points, mem_fixed, hv]
  have hne : (0 : V) ∉ kept A := by simp [kept, points]
  have hfin : Fintype (fixed A) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have : (fixed A : Set V).toFinset = insert 0 (kept A) := by
    ext v
    simp [himg]
  have hcard : (fixed A : Set V).toFinset.card = (kept A).card + 1 := by
    rw [this, Finset.card_insert_of_notMem hne]
  simpa [Set.toFinset_card] using hcard.symm

/-- The points that stay, together with `0`, form a subspace. So there are
`0`, `1`, `3` or `7` of them. -/
lemma kept_card_mem (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    (kept A).card = 0 ∨ (kept A).card = 1 ∨ (kept A).card = 3 ∨ (kept A).card = 7 := by
  have h := kept_card_add_one A
  have hc := natCard_mem (fixed A)
  rcases hc with h1 | h1 | h1 | h1
  · have : (kept A).card = 0 := by omega
    exact Or.inl this
  · have : (kept A).card = 1 := by omega
    exact Or.inr (Or.inl this)
  · have : (kept A).card = 3 := by omega
    exact Or.inr (Or.inr (Or.inl this))
  · have : (kept A).card = 7 := by omega
    exact Or.inr (Or.inr (Or.inr this))

lemma not_two (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : (kept A).card ≠ 2 := by
  rcases kept_card_mem A with h | h | h | h <;> omega

lemma not_five (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : (kept A).card ≠ 5 := by
  rcases kept_card_mem A with h | h | h | h <;> omega

/-- If two distinct nonzero points are kept, their sum (the third point of
their line) is kept too. -/
lemma third_on_the_line (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) {v w : V}
    (hv : v ∈ kept A) (hw : w ∈ kept A) (hvw : v ≠ w) :
    v + w ∈ kept A := by
  have hv' : v ≠ 0 ∧ A *ᵥ v = v := by simpa [kept, mem_points] using hv
  have hw' : w ≠ 0 ∧ A *ᵥ w = w := by simpa [kept, mem_points] using hw
  refine (Finset.mem_filter.mpr ⟨?_, ?_⟩)
  · simp [mem_points, add_eq_zero_iff_eq, hvw]
  · rw [mulVec_add, hv'.2, hw'.2]

/-- Five kept points plus the origin would be six vectors; no subspace of
`𝔽₂³` has six elements. -/
lemma six_not_subspace : ¬ ∃ W : Submodule (ZMod 2) V, Nat.card W = 6 := by
  intro ⟨W, hW⟩
  rcases natCard_mem W with h | h | h | h <;> omega

/-- Singer cycle: `1 → 2 → 4 → 3 → 6 → 7 → 5 → 1`. Keeps no point. -/
def A_cycle : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 1;
     1, 0, 1;
     0, 1, 0]

lemma det_cycle : A_cycle.det ≠ 0 := by decide

/-- Cycle of a basis `1 → 2 → 4 → 1`, keeping only `7`. -/
def A_three : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 1;
     1, 0, 0;
     0, 1, 0]

lemma det_three : A_three.det ≠ 0 := by decide

/-- Exchange `4` with `5` and `6` with `7`, keeping the line `{1,2,3}`. -/
def A_swap : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 1;
     0, 1, 0;
     0, 0, 1]

lemma det_swap : A_swap.det ≠ 0 := by decide

lemma kept_cycle : (kept A_cycle).card = 0 := by decide
lemma kept_three : (kept A_three).card = 1 := by decide
lemma kept_swap : (kept A_swap).card = 3 := by decide

theorem main :
    (∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (kept A).card = 0 ∨ (kept A).card = 1 ∨ (kept A).card = 3 ∨ (kept A).card = 7) ∧
    (∀ A, (kept A).card ≠ 2) ∧
    (∀ A, (kept A).card ≠ 5) ∧
    (¬ ∃ W : Submodule (ZMod 2) V, Nat.card W = 6) ∧
    A_cycle.det ≠ 0 ∧ (kept A_cycle).card = 0 ∧
    A_three.det ≠ 0 ∧ (kept A_three).card = 1 ∧
    A_swap.det ≠ 0 ∧ (kept A_swap).card = 3 ∧
    (∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2),
      ∀ {v w : V}, v ∈ kept A → w ∈ kept A → v ≠ w → v + w ∈ kept A) :=
  ⟨kept_card_mem, not_two, not_five, six_not_subspace,
    det_cycle, kept_cycle, det_three, kept_three, det_swap, kept_swap,
    fun A _ _ => third_on_the_line A⟩

end Trial
