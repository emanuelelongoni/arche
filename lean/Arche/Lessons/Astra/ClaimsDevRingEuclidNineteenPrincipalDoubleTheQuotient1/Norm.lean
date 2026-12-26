import Arche.Lessons.Rings.NineteenNorm

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Norm
noncomputable section

open Arche.Minus19

def root : ℂ := (1 + (Real.sqrt 19 : ℂ) * Complex.I) / 2

lemma root_sq : root ^ 2 = root - 5 := by
  have hs : (Real.sqrt 19 : ℂ) ^ 2 = 19 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19)
  unfold root
  linear_combination Complex.I ^ 2 / 4 * hs + 19 / 4 * Complex.I_sq

def emb : R →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨root, by
    norm_num [zsmul_eq_mul, ← pow_two, root_sq]
    ring⟩

lemma emb_apply (z : R) : emb z = z.re + z.im * root := by
  change z.re • (1 : ℂ) + z.im • root = _
  simp [zsmul_eq_mul]

lemma emb_theta : emb θ = root := by simp [emb_apply, θ]

lemma norm_sq (z : R) : ‖emb z‖ ^ 2 = (N z : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, emb_apply]
  norm_num [root, Complex.div_re, Complex.div_im, Complex.normSq_apply, N]
  linear_combination (z.im : ℝ) ^ 2 / 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19)

lemma emb_injective : Function.Injective emb := by
  intro z w h
  have e := norm_sq (z - w)
  rw [map_sub, h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at e
  exact sub_eq_zero.mp ((nz _).mp (by exact_mod_cast e.symm))

/-- The opening identities and the obstruction for every possible quotient. -/
theorem opening :
    root ^ 2 = root - 5 ∧ (1 - root) * root - 4 = 1 ∧
    ∀ q : R, 2 < ‖root - 2 * emb q‖ := by
  refine ⟨root_sq, by linear_combination -root_sq, fun q => ?_⟩
  have hn : 4 < N (θ - 2 * q) := by
    by_contra! h
    have H := small _ h
    norm_num [θ, two_mul] at H
    omega
  have h : (4 : ℝ) < ‖emb (θ - 2 * q)‖ ^ 2 := by rw [norm_sq]; exact_mod_cast hn
  rw [map_sub, emb_theta, map_mul, map_ofNat] at h
  nlinarith [norm_nonneg (root - 2 * emb q)]

/-- The norm on the embedded ring and the exact list of values below five. -/
theorem norms :
    Function.Injective emb ∧
    (∀ a b : ℤ, emb ⟨a, b⟩ = a + b * root ∧
      N ⟨a, b⟩ = a ^ 2 + a * b + 5 * b ^ 2) ∧
    (∀ z : R, ‖emb z‖ ^ 2 = (N z : ℝ)) ∧
    (∀ z w : R, N (z * w) = N z * N w) ∧
    (∀ n : ℤ, (n < 5 ∧ ∃ z : R, N z = n) ↔ n = 0 ∨ n = 1 ∨ n = 4) ∧
    (∀ z : R, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    Irreducible (2 : R) ∧ Irreducible (3 : R) := by
  refine ⟨emb_injective, fun a b => ⟨emb_apply _, rfl⟩, norm_sq, mult, ?_,
    units, arithmetic.2.2⟩
  intro n
  constructor
  · rintro ⟨h, z, rfl⟩
    by_cases hz : N z < 4
    · rcases low z hz with rfl | rfl | rfl <;> decide
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 0, by decide⟩
    · exact ⟨by decide, 1, by decide⟩
    · exact ⟨by decide, 2, by decide⟩

end
end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Norm
