import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.NumberTheory.Ostrowski

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim3

open Filter Topology

/-!
Certificate for the claim `m3` of `dev.nt.places.approximation.who-pays`, stated in the section
"Are there other sizes?".

An absolute value on the fractions is an `AbsoluteValue ℚ ℝ`: it is never negative, it is 0 exactly
at 0, it respects products, and it satisfies the triangle inequality. The size at the prime `p` is
`Rat.AbsoluteValue.padic p`.
-/

/-- A power with a positive exponent of an absolute value is an absolute value, as soon as it
satisfies the triangle inequality. -/
noncomputable def power (f : AbsoluteValue ℚ ℝ) (s : ℝ) (hs : 0 < s)
    (h : ∀ x y, f (x + y) ^ s ≤ f x ^ s + f y ^ s) : AbsoluteValue ℚ ℝ where
  toFun x := f x ^ s
  map_mul' x y := by rw [map_mul, Real.mul_rpow (f.nonneg x) (f.nonneg y)]
  nonneg' x := Real.rpow_nonneg (f.nonneg x) s
  eq_zero' x := by rw [Real.rpow_eq_zero (f.nonneg x) hs.ne', f.eq_zero]
  add_le' := h

/-- For `0 < s ≤ 1` the power satisfies the triangle inequality. -/
theorem triangle (f : AbsoluteValue ℚ ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x y : ℚ) :
    f (x + y) ^ s ≤ f x ^ s + f y ^ s :=
  (Real.rpow_le_rpow (f.nonneg _) (f.add_le x y) hs.le).trans
    (Real.rpow_add_le_add_rpow (f.nonneg x) (f.nonneg y) hs.le hs1)

/-- At a prime every power with a positive exponent satisfies the triangle inequality. -/
theorem triangle_padic (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 0 < s) (x y : ℚ) :
    Rat.AbsoluteValue.padic p (x + y) ^ s ≤
      Rat.AbsoluteValue.padic p x ^ s + Rat.AbsoluteValue.padic p y ^ s := by
  have h : Rat.AbsoluteValue.padic p (x + y) ≤
      max (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) := by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  have hx := Real.rpow_nonneg ((Rat.AbsoluteValue.padic p).nonneg x) s
  have hy := Real.rpow_nonneg ((Rat.AbsoluteValue.padic p).nonneg y) s
  rcases le_max_iff.1 h with h | h
  · exact (Real.rpow_le_rpow (AbsoluteValue.nonneg _ _) h hs.le).trans (le_add_of_nonneg_right hy)
  · exact (Real.rpow_le_rpow (AbsoluteValue.nonneg _ _) h hs.le).trans (le_add_of_nonneg_left hx)

/-- Numbers that are not negative tend to 0 exactly if their powers with the exponent `s > 0` do. -/
theorem tendsto_rpow_iff {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {s : ℝ} (hs : 0 < s) :
    Tendsto u atTop (𝓝 0) ↔ Tendsto (fun n => u n ^ s) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa [Real.zero_rpow hs.ne'] using h.rpow_const (p := s) (Or.inr hs.le)
  · intro h
    have h' := h.rpow_const (p := s⁻¹) (Or.inr (inv_nonneg.2 hs.le))
    rw [Real.zero_rpow (inv_ne_zero hs.ne')] at h'
    exact h'.congr fun n => Real.rpow_rpow_inv (hu n) hs.ne'

/-- The claim `m3`. -/
theorem certificate :
    -- powers with exponents up to 1
    (∀ (f : AbsoluteValue ℚ ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      ∃ g : AbsoluteValue ℚ ℝ, ∀ x, g x = f x ^ s) ∧
    -- powers of the size at a prime
    (∀ (p : ℕ) [Fact p.Prime] (s : ℝ), 0 < s →
      ∃ g : AbsoluteValue ℚ ℝ, ∀ x : ℚ, g x = (padicNorm p x : ℝ) ^ s) ∧
    -- the same sequences converge, to the same limits
    (∀ (f : AbsoluteValue ℚ ℝ) (s : ℝ), 0 < s → ∀ (x : ℕ → ℚ) (a : ℚ),
      Tendsto (fun n => f (x n - a)) atTop (𝓝 0) ↔
        Tendsto (fun n => f (x n - a) ^ s) atTop (𝓝 0)) :=
  ⟨fun f s hs hs1 => ⟨power f s hs (triangle f hs hs1), fun _ => rfl⟩,
    fun p _ s hs => ⟨power (Rat.AbsoluteValue.padic p) s hs (triangle_padic p hs), fun _ => rfl⟩,
    fun f _ hs _ _ => tendsto_rpow_iff (fun _ => f.nonneg _) hs⟩

end Arche.Developments.WhoPays.Claim3
