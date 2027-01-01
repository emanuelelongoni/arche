import Arche.Developments.SixPromises.Basic
import Mathlib.Data.Rat.Cast.CharZero

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim12

/-!
Certificate for the claim `m12` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Only one": the order cannot be cheated.
-/

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- In an ordered field that keeps the promise *Border* every positive element is a square: the root
is the least upper bound of the elements whose square is at most `x`. -/
theorem root (h : Border K) {x : K} (hx : 0 < x) : ∃ z, x = z ^ 2 := by
  obtain ⟨s, up, least⟩ := h {t | 0 ≤ t ∧ t ^ 2 ≤ x} ⟨0, le_rfl, by simpa using hx.le⟩
    ⟨x + 1, fun t ⟨_, ht⟩ => by by_contra! c; nlinarith⟩
  have s0 : 0 ≤ s := up ⟨le_rfl, by simpa using hx.le⟩
  refine ⟨s, le_antisymm ?_ ?_⟩
  · by_contra! lt
    have p : 0 < 2 * s + 1 := by linarith
    let e := min 1 ((x - s ^ 2) / (2 * s + 1))
    have e0 : 0 < e := lt_min one_pos (div_pos (sub_pos.2 lt) p)
    have e1 : e ≤ 1 := min_le_left _ _
    have e2 : e * (2 * s + 1) ≤ x - s ^ 2 := (le_div_iff₀ p).1 (min_le_right _ _)
    have : s + e ≤ s := up ⟨by linarith, by nlinarith⟩
    linarith
  · by_contra! lt
    have sp : 0 < s := lt_of_le_of_ne s0 (by rintro rfl; simp at lt; linarith)
    have e0 : 0 < (s ^ 2 - x) / (2 * s) := div_pos (sub_pos.2 lt) (by linarith)
    have e1 : (s ^ 2 - x) / (2 * s) * (2 * s) = s ^ 2 - x := div_mul_cancel₀ _ (by linarith)
    set e := (s ^ 2 - x) / (2 * s)
    have e2 : e ≤ s := by by_contra! c; nlinarith
    have : s ≤ s - e := least fun t ⟨_, ht⟩ => by by_contra! c; nlinarith
    linarith

/-- The claim `m12`. -/
theorem certificate :
    -- `x ≠ 0` is positive exactly if it is a square
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K], Border K →
      ∀ x : K, x ≠ 0 → (0 < x ↔ ∃ z, x = z ^ 2)) ∧
    -- a bijection that respects sums and products respects the order and fixes the fractions
    (∀ (K L : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [Field L] [LinearOrder L] [IsStrictOrderedRing L], Border K → Border L →
      ∀ f : K → L, Function.Bijective f → (∀ x y, f (x + y) = f x + f y) →
        (∀ x y, f (x * y) = f x * f y) →
        (∀ x y, x < y ↔ f x < f y) ∧ ∀ r : ℚ, f r = r) := by
  refine ⟨fun K _ _ _ h x ne => ⟨root h, ?_⟩, fun K L _ _ _ _ _ _ hK _ f bij add mul => ?_⟩
  · rintro ⟨z, rfl⟩
    exact lt_of_le_of_ne (sq_nonneg z) ne.symm
  · have zero : f 0 = 0 := by simpa using add 0 0
    have one : f 1 = 1 := by
      have ne : f 1 ≠ 0 := fun h => one_ne_zero (bij.1 (h.trans zero.symm))
      have := mul 1 1
      rw [mul_one] at this
      exact (mul_eq_left₀ ne).1 this.symm
    let φ : K →+* L :=
      { toFun := f, map_one' := one, map_mul' := mul, map_zero' := zero, map_add' := add }
    have mono : StrictMono f := by
      intro x y lt
      obtain ⟨z, hz⟩ := root hK (sub_pos.2 lt)
      have z0 : z ≠ 0 := by
        rintro rfl
        exact (sub_pos.2 lt).ne' (by simpa using hz)
      have fz : f z ≠ 0 := fun h => z0 (bij.1 (h.trans zero.symm))
      have e : f y = f x + f z ^ 2 := by
        rw [sq, ← mul, ← add, ← sq, ← hz, add_sub_cancel]
      rw [e]
      exact lt_add_of_pos_right _ (by positivity)
    exact ⟨fun x y => mono.lt_iff_lt.symm, fun r => map_ratCast φ r⟩

end Arche.Developments.SixPromises.Claim12
