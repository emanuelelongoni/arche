import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Fractions
noncomputable section
theorem certificate :
    (∀ f : ℚ →+ ℚ, ∃ c : ℚ, ∀ q, f q = c * q) ∧
    (∀ f : ℚ →+ ℤ, f = 0) ∧
    (∀ f : ℚ →+ ℚ, Function.Commute (fun x : ℚ => x / 2) f) ∧
    ¬ ∃ z : ℤ, ∀ q : ℚ, q / 2 = z • q := by
  have H (f : ℚ →+ ℚ) (x : ℚ) : f x = f 1 * x := by
    simpa only [smul_eq_mul,mul_one,one_mul,mul_comm x] using map_rat_smul f x (1 : ℚ)
  refine ⟨fun f => ⟨_,H f⟩, ?_, ?_, ?_⟩
  · intro f
    ext q
    change f q = 0
    let n := (f q).natAbs + 1
    have hn : (n : ℚ) ≠ 0 := by positivity
    have hd : n ∣ (f q).natAbs := by
      have eq : f q = ↑n * f (q / n) := by
        rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul,mul_div_cancel₀ _ hn]
      exact ⟨_, (congrArg Int.natAbs eq).trans (by rw [Int.natAbs_mul,Int.natAbs_natCast])⟩
    by_contra h
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)
  · intro f q
    change f q / 2 = f (q / 2)
    rw [H f q,H f (q/2),mul_div_assoc]
  · rintro ⟨z,h⟩
    specialize h 1
    rw [zsmul_eq_mul,mul_one,div_eq_iff (by norm_num : (2:ℚ) ≠ 0)] at h
    have : (1:ℤ) = z * 2 := by exact_mod_cast h
    omega
end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Fractions
