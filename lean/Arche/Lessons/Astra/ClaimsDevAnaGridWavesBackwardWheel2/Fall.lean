import Mathlib
import Arche.Lessons.Next.CxWaves.SmoothConverse

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Fall

open Arche.Lessons.Next.CxWaves
open Localisation (coeff)
open Real Set Filter
open Complex (I)

noncomputable section

/-- Write x = 2πt, so the usual normalized coefficients are integrals on [0,1]. -/
def Falls (f : ℝ → ℂ) : Prop :=
  ∃ q M : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < M ∧
    ∀ j : ℤ, ‖coeff (fun t => f (2*π*t)) j‖ ≤ M * q^j.natAbs

private def shift (x y : ℝ) : ℂ := x + y*I

/-- Compactness gives a single closed rectangle around the real segment. -/
private lemma tube {G : ℂ → ℂ} {s : Set ℂ} (op : IsOpen s)
    (seg : ∀ x : ℝ, (x:ℂ) ∈ s) (hol : ∀ z ∈ s, DifferentiableAt ℂ G z) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y : ℝ, |y| ≤ a →
      DifferentiableAt ℂ G (shift x y) ∧ ‖G (shift x y)‖ ≤ M := by
  let L : ℝ × ℝ → ℂ := fun z => shift z.1 z.2
  have hc : Continuous L := by unfold L shift; fun_prop
  have sub : Icc (0:ℝ) 1 ×ˢ {(0:ℝ)} ⊆ L ⁻¹' s := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    simpa [L,shift,hy] using seg x
  obtain ⟨u,v,_,ov,hu,hv,sub'⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (op.preimage hc) sub
  obtain ⟨a,ha,ball⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (hv rfl))
  have ok : MapsTo L (Icc (0:ℝ) 1 ×ˢ Icc (-(a/2)) (a/2)) s := by
    intro z hz
    refine sub' ⟨hu hz.1, ball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hz.2).trans_lt (by linarith)
  have cont : ContinuousOn (G ∘ L) (Icc (0:ℝ) 1 ×ˢ Icc (-(a/2)) (a/2)) :=
    (show ContinuousOn G s from fun z hz => (hol z hz).continuousAt.continuousWithinAt).comp
      hc.continuousOn ok
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cont
  refine ⟨a/2,max 1 M, by positivity,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx y hy => ?_⟩
  have hz : (x,y) ∈ Icc (0:ℝ) 1 ×ˢ Icc (-(a/2)) (a/2) := ⟨hx, abs_le.mp hy⟩
  exact ⟨hol _ (ok hz), (hM _ hz).trans (le_max_right _ _)⟩

private def wave (j : ℤ) (z : ℂ) := Complex.exp (2*π*I*(-j)*z)

private lemma wave_period (j : ℤ) (z : ℂ) : wave j (z+1) = wave j z := by
  unfold wave
  rw [mul_add,mul_one,Complex.exp_add,mul_comm _ (-(j:ℂ)), ← Int.cast_neg,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma shift_integral (G : ℂ → ℂ) (per : ∀ z, G (z+1) = G z)
    (a M : ℝ) (ha : 0 < a)
    (ctrl : ∀ x ∈ Icc (0:ℝ) 1, ∀ y : ℝ, |y| ≤ a →
      DifferentiableAt ℂ G (shift x y) ∧ ‖G (shift x y)‖ ≤ M)
    (j : ℤ) (b : ℝ) (hb : |b| ≤ a) :
    ‖coeff (fun t => G t) j‖ ≤ M * exp (2*π*j*b) := by
  let H (z : ℂ) := G z * wave j z
  have hol : DifferentiableOn ℂ H (Complex.reProdIm (uIcc 0 1) (uIcc 0 b)) := by
    intro z hz
    rw [Complex.mem_reProdIm, uIcc_of_le zero_le_one] at hz
    have le : |z.im| ≤ a := by
      exact uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-a) a by constructor <;> linarith)
        (abs_le.mp hb) hz.2 |> abs_le.mpr
    have h := (ctrl z.re hz.1 z.im le).1
    rw [shift, Complex.re_add_im] at h
    exact (h.mul (show DifferentiableAt ℂ (wave j) z by unfold wave; fun_prop)).differentiableWithinAt
  have eq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    (⟨0,0⟩ : ℂ) ⟨1,b⟩ hol
  have sides (y : ℝ) : H (1+y*I) = H (y*I) := by
    unfold H
    rw [add_comm,per,wave_period]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, zero_add, sides,
    add_sub_cancel_right, sub_eq_zero] at eq
  have c : coeff (fun t => G t) j = ∫ x in (0:ℝ)..1, H (x+b*I) := by
    rw [← eq]
    simp [coeff, H, wave, Shift.wave]
  rw [c]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * exp (2*π*j*b)) ?_) (by simp)
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  change ‖G (shift x b) * wave j (shift x b)‖ ≤ _
  rw [norm_mul, wave, Complex.norm_exp]
  have e : (2*(π:ℂ)*I*(-j)*shift x b).re = 2*π*j*b := by
    simp [shift, Complex.mul_re, Complex.mul_im]
  rw [e]
  exact mul_le_mul_of_nonneg_right (ctrl _ ⟨hx.1.le,hx.2⟩ _ hb).2 (exp_pos _).le

/-- Shift down for nonnegative frequencies and up for negative frequencies.
Periodicity cancels the two vertical sides. -/
theorem fast {f : ℝ → ℂ} (G : ℂ → ℂ) (agree : ∀ t : ℝ, f (2*π*t) = G t)
    (per : ∀ z, G (z+1) = G z) (s : Set ℂ) (op : IsOpen s)
    (seg : ∀ x : ℝ, (x:ℂ) ∈ s) (hol : ∀ z ∈ s, DifferentiableAt ℂ G z) :
    Falls f := by
  obtain ⟨a,M,ha,hM,ctrl⟩ := tube op seg hol
  refine ⟨exp (-(2*π*a)),M,(exp_pos _).le,exp_lt_one_iff.mpr (by simp; positivity),hM,fun j => ?_⟩
  simp_rw [agree, ← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs]
  rcases le_total (0:ℝ) j with h|h
  · rw [abs_of_nonneg h, show (j:ℝ) * -(2*π*a) = 2*π*j*(-a) by ring]
    exact shift_integral G per a M ha ctrl j (-a) (by simp [abs_of_pos ha])
  · rw [abs_of_nonpos h, show -(j:ℝ) * -(2*π*a) = 2*π*j*a by ring]
    exact shift_integral G per a M ha ctrl j a (abs_of_pos ha).le

private lemma exp_cos : Falls (fun x => (exp (cos x) : ℂ)) := by
  apply fast (fun z => Complex.exp (Complex.cos (2*π*z))) _ _ univ isOpen_univ
  · simp
  · intro z _; fun_prop
  · intro t; simp
  · intro z; rw [mul_add,mul_one,Complex.cos_add_two_pi]

private lemma reciprocal : Falls (fun x => ((1 / (2 + sin x) : ℝ) : ℂ)) := by
  refine fast (fun z => 1 / (2 + Complex.sin (2*π*z))) ?_ ?_
    {z : ℂ | 2 + Complex.sin (2*π*z) ≠ 0} (isOpen_ne_fun (by fun_prop) continuous_const) ?_ ?_
  · intro t; simp
  · intro z; rw [mul_add,mul_one,Complex.sin_add_two_pi]
  · intro x
    have ne : (2:ℝ) + sin (2*π*x) ≠ 0 := by linarith [neg_one_le_sin (2*π*x)]
    change (2:ℂ) + Complex.sin (2*π*x) ≠ 0
    exact_mod_cast ne
  · intro z hz
    change (2:ℂ) + Complex.sin (2*π*z) ≠ 0 at hz
    fun_prop (disch := assumption)

private lemma cube : Falls (fun x => ((sin x ^ 3 : ℝ) : ℂ)) := by
  refine fast (fun z => Complex.sin (2*π*z) ^ 3) ?_ ?_ univ isOpen_univ (by simp) ?_
  · intro t; simp
  · intro z; rw [mul_add,mul_one,Complex.sin_add_two_pi]
  · intro z _; fun_prop

/-- Geometric decay forces summability even after one differentiation. -/
private lemma corner : ¬ Falls (fun x => ((|sin x| : ℝ) : ℂ)) := by
  rintro ⟨q,M,hq,hq',_,bound⟩
  let s (t : ℝ) := sin (2*π*t)
  let g (t : ℝ) : ℂ := (|s t| : ℝ)
  have hg : Continuous g := by unfold g s; fun_prop
  have per (x : ℝ) : g (x+1) = g x := by unfold g s; rw [mul_add,mul_one,sin_add_two_pi]
  have major : Summable (fun j : ℤ => |(j:ℝ)| * (M*q^j.natAbs)) := by
    have geo := (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq])).mul_left M
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [mul_left_comm M] using geo
  have summ : Summable (fun j : ℤ => |(j:ℝ)| ^ 1 * ‖coeff g j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) major
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left (bound j) (abs_nonneg _)
  have dg : DifferentiableAt ℝ g 0 :=
    (SmoothConverse.part_a hg per 1 summ).1.differentiable (by norm_num) 0
  have dabs : DifferentiableAt ℝ (fun t => |s t|) 0 := by
    simpa [g,Function.comp_def] using Complex.reCLM.differentiableAt.comp 0 dg
  have ds : HasDerivAt s (2*π) 0 := by
    simpa [s] using ((hasDerivAt_id' (0:ℝ)).const_mul (2*π)).sin
  have pos : IsLocalMin (fun t => |s t| + s t) 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
    intro t _
    have z : s 0 = 0 := by simp [s]
    simp only [z,abs_zero]
    simp only [Set.mem_ofPred_eq]
    linarith [neg_le_abs (s t)]
  have neg : IsLocalMin (fun t => |s t| - s t) 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
    intro t _
    have z : s 0 = 0 := by simp [s]
    simp only [z,abs_zero]
    simp only [Set.mem_ofPred_eq]
    linarith [le_abs_self (s t)]
  linarith [pos.hasDerivAt_eq_zero (dabs.hasDerivAt.add ds),
    neg.hasDerivAt_eq_zero (dabs.hasDerivAt.sub ds),Real.pi_pos]

/-- which-pay. The four choices, in order. -/
theorem certificate :
    Falls (fun x => (exp (cos x) : ℂ)) ∧
    ¬ Falls (fun x => ((|sin x| : ℝ) : ℂ)) ∧
    Falls (fun x => ((1 / (2 + sin x) : ℝ) : ℂ)) ∧
    Falls (fun x => ((sin x ^ 3 : ℝ) : ℂ)) :=
  ⟨exp_cos,corner,reciprocal,cube⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Fall
