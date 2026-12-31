import Mathlib

namespace Trial

open Matrix

abbrev V := Fin 3 → ZMod 2

/-- The seven nonzero vectors, the points of `PG(2,𝔽₂)`. -/
def points : Finset V := (Finset.univ : Finset V).erase 0

lemma card_points : points.card = 7 := by
  simp [points]

lemma mem_points {v : V} : v ∈ points ↔ v ≠ 0 := by
  simp [points]

/-- Points kept by a linear renaming `A`. -/
def kept (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Finset V :=
  points.filter (fun v => A.mulVec v = v)

lemma mulVec_sub (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (v : V) :
    (A - 1).mulVec v = A.mulVec v - v := by
  simp [sub_mulVec]

lemma mulVec_eq_iff (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (v : V) :
    A.mulVec v = v ↔ (A - 1).mulVec v = 0 := by
  constructor
  · intro h
    simp [mulVec_sub, h]
  · intro h
    have := mulVec_sub A v
    rw [h] at this
    exact sub_eq_zero.mp this.symm

lemma finrank_V : Module.finrank (ZMod 2) V = 3 := by
  simp [V, Module.finrank_pi]

lemma card_ker (f : V →ₗ[ZMod 2] V) :
    Fintype.card (LinearMap.ker f) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker f) := by
  rw [Module.card_eq_pow_finrank, ZMod.card]

lemma finrank_ker_le (f : V →ₗ[ZMod 2] V) :
    Module.finrank (ZMod 2) (LinearMap.ker f) ≤ 3 := by
  have := Submodule.finrank_le (LinearMap.ker f)
  rwa [finrank_V] at this

/-- The fixed vectors of `A`, together with `0`, form a subspace, so there are
`1, 2, 4` or `8` of them, and the kept points number `0, 1, 3` or `7`. -/
lemma kept_card_mem (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    (kept A).card = 0 ∨ (kept A).card = 1 ∨ (kept A).card = 3 ∨ (kept A).card = 7 := by
  let f := toLin' (A - 1)
  have hker : (kept A : Set V) = (LinearMap.ker f : Set V) \ {0} := by
    ext v
    simp [kept, mem_points, f, toLin'_apply, mulVec_eq_iff]
  have h0 : (0 : V) ∈ LinearMap.ker f := by simp [f]
  have hcard : (kept A).card + 1 = Fintype.card (LinearMap.ker f) := by
    have : (LinearMap.ker f).toFinset = insert 0 (kept A) := by
      ext v
      by_cases hv : v = 0
      · subst hv
        simp [h0, kept, points]
      · constructor
        · intro hvker
          simp [kept, mem_points, hv, hker] at hvker ⊢
          exact hvker
        · intro hvkept
          simp [kept, mem_points, hv, hker] at hvkept ⊢
          exact hvkept
    have hne : (0 : V) ∉ kept A := by simp [kept, points]
    rw [this, Finset.card_insert_of_notMem hne, Fintype.card_coe]
    simp
  have hpow := card_ker f
  have hle := finrank_ker_le f
  have : Module.finrank (ZMod 2) (LinearMap.ker f) = 0 ∨
      Module.finrank (ZMod 2) (LinearMap.ker f) = 1 ∨
      Module.finrank (ZMod 2) (LinearMap.ker f) = 2 ∨
      Module.finrank (ZMod 2) (LinearMap.ker f) = 3 := by omega
  rcases this with h | h | h | h
  · rw [hpow, h] at hcard; simp at hcard; simp [hcard]
  · rw [hpow, h] at hcard; simp at hcard; simp [hcard]
  · rw [hpow, h] at hcard; simp at hcard; simp [hcard]
  · rw [hpow, h] at hcard; simp at hcard; simp [hcard]

lemma not_two (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : (kept A).card ≠ 2 := by
  rcases kept_card_mem A with h | h | h | h <;> omega

lemma not_five (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : (kept A).card ≠ 5 := by
  rcases kept_card_mem A with h | h | h | h <;> omega

/-- If two distinct nonzero points are kept, their sum (the third point of
their line) is kept too. -/
lemma third_on_the_line (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) {v w : V}
    (hv : v ∈ kept A) (hw : w ∈ kept A) (hvw : v ≠ w) :
    v + w ∈ kept A := by
  simp [kept, mem_points] at hv hw ⊢
  have hv0 : v ≠ 0 := hv.1
  have hw0 : w ≠ 0 := hw.1
  refine ⟨?_, ?_⟩
  · intro h
    have : v = w := by
      have := congrArg (fun x => x + w) h
      simpa [add_assoc, add_left_neg, add_zero] using this.symm
    -- char 2: v+w=0 → v=w
    exact hvw (by
      have : v + w = 0 := h
      simpa [add_eq_zero_iff_eq] using this)
  · rw [mulVec_add, hv.2, hw.2]

lemma two_implies_three (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    {v w : V} (hv : v ∈ kept A) (hw : w ∈ kept A) (hvw : v ≠ w) :
    2 < (kept A).card := by
  have hsum := third_on_the_line A hv hw hvw
  have hv0 : v ≠ 0 := by simp [kept, mem_points] at hv; exact hv.1
  have hw0 : w ≠ 0 := by simp [kept, mem_points] at hw; exact hw.1
  have hvw' : v + w ≠ v := by
    intro h
    have : w = 0 := by
      have := congrArg (fun x => x + v) h
      simpa [add_assoc, add_left_neg, add_zero] using this.symm
    exact hw0 this
  have hvw'' : v + w ≠ w := by
    intro h
    have : v = 0 := by
      have := congrArg (fun x => x + w) h
      simpa [add_left_comm, add_left_neg, add_zero] using this
    exact hv0 this
  have : ({v, w, v + w} : Finset V) ⊆ kept A := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({v, w, v + w} : Finset V).card = 3 := by
    simp [Finset.card_insert_of_notMem, hvw, hvw', hvw'']
    intro h
    simp [hvw, hvw'', hvw'] at h
  have := Finset.card_mono this
  omega

/-- Five kept points plus the origin would be six vectors; no subspace of
`𝔽₂³` has six elements. -/
lemma six_not_subspace :
    ¬ ∃ W : Submodule (ZMod 2) V, Fintype.card W = 6 := by
  intro ⟨W, hW⟩
  have hpow : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank, ZMod.card]
  have hle : Module.finrank (ZMod 2) W ≤ 3 := by
    have := Submodule.finrank_le W
    rwa [finrank_V] at this
  have : Module.finrank (ZMod 2) W = 0 ∨ Module.finrank (ZMod 2) W = 1 ∨
      Module.finrank (ZMod 2) W = 2 ∨ Module.finrank (ZMod 2) W = 3 := by omega
  rcases this with h | h | h | h <;> (rw [hpow, h] at hW; exact by cases hW)

/-- Singer cycle: `1 → 2 → 4 → 3 → 6 → 7 → 5 → 1`. Keeps no point. -/
def A_cycle : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 1;
     1, 0, 1;
     0, 1, 0]

lemma det_cycle : A_cycle.det ≠ 0 := by decide

/-- Cycle of a basis `1 → 2 → 4 → 1`, keeping only `7 = (1,1,1)`. -/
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

def pt (n : ℕ) : V := fun i =>
  if n.testBit i.val then 1 else 0

lemma kept_cycle : (kept A_cycle).card = 0 := by decide
lemma kept_three : (kept A_three).card = 1 := by decide
lemma kept_swap : (kept A_swap).card = 3 := by decide

lemma cycle_keeps_none : kept A_cycle = ∅ := by decide
lemma three_keeps_seven : kept A_three = {pt 7} := by decide
lemma swap_keeps_line : kept A_swap = {pt 1, pt 2, pt 3} := by decide

theorem main :
    (∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (kept A).card = 0 ∨ (kept A).card = 1 ∨ (kept A).card = 3 ∨ (kept A).card = 7) ∧
    (∀ A, (kept A).card ≠ 2) ∧
    (∀ A, (kept A).card ≠ 5) ∧
    (¬ ∃ W : Submodule (ZMod 2) V, Fintype.card W = 6) ∧
    A_cycle.det ≠ 0 ∧ (kept A_cycle).card = 0 ∧
    A_three.det ≠ 0 ∧ (kept A_three).card = 1 ∧
    A_swap.det ≠ 0 ∧ (kept A_swap).card = 3 ∧
    (∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2),
      ∀ {v w : V}, v ∈ kept A → w ∈ kept A → v ≠ w → v + w ∈ kept A) := by
  exact ⟨kept_card_mem, not_two, not_five, six_not_subspace,
    det_cycle, kept_cycle, det_three, kept_three, det_swap, kept_swap,
    fun A v w => third_on_the_line A⟩

end Trial
