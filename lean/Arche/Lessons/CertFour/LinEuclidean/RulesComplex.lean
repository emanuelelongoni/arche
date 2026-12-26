import Arche.Lessons.CertFour.LinEuclidean.Shared

namespace Arche.Lessons.CertFour.LinEuclidean.RulesComplex
open Shared Complex ComplexConjugate

/-- The point `(x₁, x₂)` as the complex number `x₁ + i x₂`. -/
def z (x : Plane) : ℂ := ⟨x 0, x 1⟩

lemma z_injective : Function.Injective z := fun _ _ h =>
  plane_ext (congrArg Complex.re h) (congrArg Complex.im h)

/-- A rotation is multiplication by `e^{iθ}`. -/
lemma z_rot (θ : ℝ) (x : Plane) : z (act (Rot θ) x) = exp (θ * I) * z x := by
  apply Complex.ext
  · rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    simp only [z, act_zero_coord]; simp [Rot]; ring
  · rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    simp only [z, act_one_coord]; simp [Rot]; ring

/-- A reflection is conjugation followed by multiplication by `e^{2iφ}`. -/
lemma z_ref (φ : ℝ) (x : Plane) : z (act (Ref φ) x) = exp ((2 * φ : ℝ) * I) * conj (z x) := by
  apply Complex.ext
  · rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    simp only [z, act_zero_coord, conj_re, conj_im]; simp [Ref]
  · rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    simp only [z, act_one_coord, conj_re, conj_im]; simp [Ref]; ring

lemma conj_exp (t : ℝ) : conj (exp (t * I)) = exp ((-t : ℝ) * I) := by
  rw [← exp_conj]; simp

lemma exp_mul (a b : ℝ) : exp (a * I) * exp (b * I) = exp ((a + b : ℝ) * I) := by
  rw [← exp_add]; push_cast; ring_nf

/-- grp.linear.rotation-reflection-rules.proof-work-in-the-complex-numbers -/
theorem complexRules : CompositionRules := by
  refine ⟨fun a b => ?_, fun p q => ?_, fun p t => ?_⟩ <;> funext x <;> apply z_injective
  · rw [Function.comp, z_rot, z_rot, z_rot, ← mul_assoc, exp_mul]
  · rw [Function.comp, z_ref, z_ref, z_rot, map_mul, conj_conj, conj_exp, ← mul_assoc, exp_mul]
    congr 4; ring
  · rw [Function.comp, Function.comp, z_ref, z_rot, z_ref, z_rot, map_mul, map_mul, conj_conj,
      conj_exp, conj_exp, ← mul_assoc, ← mul_assoc, exp_mul, exp_mul]
    congr 4; ring

end Arche.Lessons.CertFour.LinEuclidean.RulesComplex
