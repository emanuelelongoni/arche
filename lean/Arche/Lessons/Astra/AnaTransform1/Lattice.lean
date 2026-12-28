import Arche.Lessons.Astra.AnaTransform1.Dual
import Arche.Lessons.Astra.AnaTransform1.Period
import Arche.Lessons.Astra.AnaTransform1.Decay

namespace Arche.Lessons.Astra.AnaTransform1.Lattice
open MeasureTheory Matrix Complex UnitAddTorus Set
open Arche.Lessons.ModularForms Arche.Lessons.ModularForms.Poisson
open Arche.Lessons.Astra.AnaTransform1.Period Arche.Lessons.Astra.AnaTransform1.Dual
open scoped Real
noncomputable section

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {f : V n → ℂ} {C : ℝ}

/-- The coordinates use the ordinary product volume and Euclidean length. -/
def decay (C : ℝ) (f : V n → ℂ) : Prop :=
  ∀ x, ‖f x‖ ≤ C / (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖) ^ (n+1)

lemma dom (hA : A.det ≠ 0) (h : decay C f) : Dominated fun s => f (A *ᵥ s) := by
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  apply Decay.majorant hA (C := C)
  intro x
  have hn : ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le _ i
  exact (h x).trans (div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_left₀ (by positivity) (by gcongr) _))

lemma phase (hA : A.det ≠ 0) (k : Z n) (s : V n) :
    mFourier k (proj s) = cexp (2*π*I * ↑(y A k ⬝ᵥ (A *ᵥ s))) := by
  have h := char (-k) s
  rw [neg_neg] at h
  rw [h, ← pair hA]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

theorem certificate (hA : A.det ≠ 0) (hc : Continuous f)
    (hf : decay C f) (ht : decay C (ft f)) :
    (∀ u : V n, (∀ m : Z n, ∃ a : ℤ, u ⬝ᵥ (A *ᵥ r m) = a) ↔ ∃ k, u = y A k) ∧
    Integrable f ∧ ∀ v : V n,
    Summable (fun m : Z n => ‖f (A *ᵥ r m + v)‖) ∧
    Summable (fun k : Z n => ‖ft f (y A k) * cexp (2*π*I * ↑(y A k ⬝ᵥ v))‖) ∧
    (∑' m : Z n, f (A *ᵥ r m + v)) =
      (↑|A.det| : ℂ)⁻¹ * ∑' k : Z n, ft f (y A k) * cexp (2*π*I * ↑(y A k ⬝ᵥ v)) := by
  have hB : ((Aᵀ)⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, det_transpose, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  have hi : Dominated f := by
    simpa using dom (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) hf
  refine ⟨dual hA, (integrate hc hi).1, fun v => ?_⟩
  let g := fun s => f (A *ᵥ s)
  have cg : Continuous g := by unfold g; fun_prop
  have dg : Dominated g := dom hA hf
  let s := A⁻¹ *ᵥ v
  have hs : A *ᵥ s = v := by
    rw [show s = A⁻¹ *ᵥ v from rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have left (m : Z n) : g (s + r m) = f (A *ᵥ r m + v) := by
    rw [show g (s + r m) = f (A *ᵥ (s + r m)) from rfl, mulVec_add, hs, add_comm]
  have sc : Summable fun k : Z n => ‖ft f (y A k)‖ := by
    simpa only [y, zero_add] using absSum (dom hB ht) 0
  refine ⟨(absSum dg s).congr fun m => congrArg norm (left m), ?_, ?_⟩
  · refine sc.congr fun k => ?_
    rw [norm_mul, ← hs, ← phase hA]
    have h := char (-k) s
    rw [neg_neg] at h
    rw [h, char_norm, mul_one]
  · let u : C(UnitAddTorus (Fin n), ℂ) := ⟨periodize g, cont cg dg⟩
    have eq (k : Z n) : mFourierCoeff u k = (↑|A.det| : ℂ)⁻¹ * ft f (y A k) :=
      (coeff cg dg k).trans (changeVars hA f k)
    have summ : Summable (mFourierCoeff u) :=
      ((Summable.of_norm sc).mul_left _).congr fun k => (eq k).symm
    have e := (Torus.series u summ (proj s)).tsum_eq
    have hu : u (proj s) = ∑' m : Z n, f (A *ᵥ r m + v) :=
      (liftTotal g s).trans (tsum_congr left)
    rw [← hu, ← e, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [eq, phase hA, hs, mul_assoc]

end
end Arche.Lessons.Astra.AnaTransform1.Lattice

