import Arche.Lessons.PadicAnalysis.LogarithmTerms

/-! Two lemmas for several proofs of the folder. -/

namespace Arche.Lessons.PadicAnalysis.Integers
open LogarithmTerms

/-- Two continuous functions with values in `ℤ_p` that agree at the natural numbers are equal. -/
lemma ext_nat {p : ℕ} [Fact p.Prime] {f g : ℤ_[p] → ℤ_[p]} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ m : ℕ, f m = g m) : f = g :=
  PadicInt.denseRange_natCast.equalizer hf hg (funext h)

/-- `1/p < ρ` for `p ≥ 3`. -/
lemma inv_lt_rho {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) : (p:ℝ)⁻¹ < rho p := by
  have two : (2:ℝ) < p := by exact_mod_cast hp.out.two_le.lt_of_ne odd.symm
  rw [rho, ← Real.rpow_neg_one]
  refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

end Arche.Lessons.PadicAnalysis.Integers
