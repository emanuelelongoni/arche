import Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.ComplexLog
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Multiplicity

open NormedSpace
open scoped Matrix.Norms.Operator
open Arche.Lessons.Operator.Diagonal (Diag)
section
variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M] [NormedAlgebra ℚ M]

lemma finite_commute {B C : M} (h : exp C = exp B)
    (hf : {D : M | exp D = exp B}.Finite) : Commute B C := by
  let f (t : ℝ) := exp (t • B) * C * exp (t • (-B))
  have sub : Set.range f ⊆ {D : M | exp D = exp B} := by
    rintro _ ⟨t,rfl⟩
    let u : Mˣ := ⟨exp (t • B),exp (t • (-B)),
      by rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero],
      by rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]⟩
    change exp (↑u * C * ↑u⁻¹) = exp B
    have hc : Commute (u : M) (exp B) := ((Commute.refl B).smul_left t).exp
    rw [exp_units_conj,h,hc.eq,mul_assoc,Units.mul_inv,mul_one]
  have cont : Continuous f :=
    ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_continuous.comp (continuous_id.smul continuous_const))
  have single := (isPreconnected_range cont).isDiscrete_iff_subsingleton.mp (hf.subset sub).isDiscrete
  have ec : f = fun _ => f 0 := funext fun t => single ⟨t,rfl⟩ ⟨0,rfl⟩
  have der : HasDerivAt f (B*C-C*B) 0 := by
    simpa [f,sub_eq_add_neg] using (((hasDerivAt_exp_smul_const B (0:ℝ)).mul_const C).fun_mul
      (hasDerivAt_exp_smul_const (-B) (0:ℝ)))
  rw [ec] at der
  exact sub_eq_zero.mp (der.unique (hasDerivAt_const _ _))

lemma infinitely_many {B C : M} (h : exp C = exp B) (hne : C ≠ B) :
    {D : M | exp D = exp B}.Infinite := by
  intro hf
  have hc := finite_commute h hf
  have he : exp (C-B) = 1 := by
    rw [sub_eq_add_neg, exp_add_of_commute hc.symm.neg_right,h,
      ← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  let g (n : ℕ) := B + n • (C-B)
  have hg : Function.Injective g := by
    intro i j e
    have hh : i • (C-B) = j • (C-B) := add_left_cancel e
    have hcast : (i:ℝ) • (C-B) = (j:ℝ) • (C-B) := by simpa only [Nat.cast_smul_eq_nsmul] using hh
    exact_mod_cast smul_left_injective ℝ (sub_ne_zero.mpr hne) hcast
  apply Set.infinite_range_of_injective hg
  refine hf.subset ?_
  rintro _ ⟨n,rfl⟩
  change exp (B+n • (C-B)) = exp B
  rw [exp_add_of_commute ((hc.sub_right (Commute.refl _)).smul_right n),exp_nsmul,he,one_pow,mul_one]

theorem trichotomy (A : M) :
    (¬ ∃ B : M, exp B = A) ∨ (∃! B : M, exp B = A) ∨ {B : M | exp B = A}.Infinite := by
  by_cases e : ∃ B : M, exp B = A
  · obtain ⟨B,rfl⟩ := e
    by_cases h : ∃ C : M, exp C = exp B ∧ C ≠ B
    · obtain ⟨C,hc,hn⟩ := h
      exact Or.inr (Or.inr (infinitely_many hc hn))
    · exact Or.inr (Or.inl ⟨B,rfl,fun C hc => Classical.byContradiction fun hn => h ⟨C,hc,hn⟩⟩)
  · exact Or.inl e

end
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
theorem certificate :
    (∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ),
      exp B = 1 ↔ Diag (Matrix.toLin' B) ∧
        ∀ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = z • v) →
          ∃ k : ℤ, z = (k : ℂ) * (2 * Real.pi * Complex.I)) ∧
    (∀ A : M, (¬ ∃ B : M, exp B = A) ∨ (∃! B : M, exp B = A) ∨ {B : M | exp B = A}.Infinite) :=
  ⟨fun {_} => ComplexLog.certificate,trichotomy⟩
end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Multiplicity
