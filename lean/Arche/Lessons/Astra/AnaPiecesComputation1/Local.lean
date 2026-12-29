import Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
import Arche.Lessons.Astra.AnaPiecesComputation1.Reference
import Arche.Lessons.Astra.AnaPiecesComputation1.Smooth
import Arche.Lessons.Astra.AnaPiecesComputation1.WeakLimit

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Local
open MeasureTheory Set Filter Arche.Lessons.Astra.AnaPiecesComputation1.Shared
open scoped RealInnerProductSpace Topology ContDiff NNReal
noncomputable section

open Arche.Lessons.Astra.AnaPiecesComputation1.Geometry Arche.Lessons.SobolevSpaces.Basic InnerProductGeometry

variable {h σ : ℝ} {Ω : Set P} {ι : Type} [Fintype ι]

lemma plane (a b x : P) (hs : 0 < σ) (ha : σ ≤ Real.sin (angle a b)) :
    (σ^2 * ‖a‖^2 * ‖b‖^2) * ‖x‖^2 ≤
      (2*‖b‖^2)*⟪x,a⟫^2 + (2*‖a‖^2)*⟪x,b⟫^2 := by
  have d := mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  rw [det] at d
  have e := pow_le_pow_left₀ (by positivity) d 2
  rw [sq_abs,mul_pow,mul_pow,← mul_assoc] at e
  apply (mul_le_mul_of_nonneg_right e (sq_nonneg ‖x‖)).trans
  rw [norm2,norm2,norm2,dot,dot]
  unfold cross
  linear_combination
    sq_nonneg ((x 0*a 0+x 1*a 1)*b 0 + (x 0*b 0+x 1*b 1)*a 0) +
    sq_nonneg ((x 0*a 0+x 1*a 1)*b 1 + (x 0*b 0+x 1*b 1)*a 1)

lemma restrict_grad {U : Set P} (s : U ⊆ Ω) {u : P → ℝ} {g : P → P}
    (hu : HasGrad Ω 2 u g) : HasGrad U 2 u g := by
  refine ⟨hu.fun_mem.mono_measure (Measure.restrict_mono s le_rfl),
    hu.grad_mem.mono_measure (Measure.restrict_mono s le_rfl),?_⟩
  intro i φ hφ
  have e := hu.weak i φ (hφ.mono s)
  rw [((hφ.mono s).pderiv i).setIntegral,(hφ.mono s).setIntegral] at e
  rw [(hφ.pderiv i).setIntegral,hφ.setIntegral]
  exact e

lemma sqint {T : Set P} {g : P → P} (hg : MemLp g 2 (volume.restrict T)) :
    IntegrableOn (fun x => ‖g x‖ ^ 2) T :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

lemma combine (t : Cell h σ) (hs : 0 < σ) (g : P → P) (hg : MemLp g 2 (volume.restrict t.T))
    (D : ℝ) (hd : 0 ≤ D)
    (qa : (∫ x in t.T, ⟪g x,t.q-t.p⟫^2) ≤ 40*h^2*‖t.q-t.p‖^2*D)
    (ra : (∫ x in t.T, ⟪g x,t.r-t.p⟫^2) ≤ 40*h^2*‖t.r-t.p‖^2*D) :
    (∫ x in t.T, ‖g x‖^2) ≤ (13*h/σ)^2 * D := by
  let a := t.q - t.p
  let b := t.r - t.p
  have na : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr t.qa)
  have nb : 0 < ‖b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr t.ra)
  have ia := ((hg.inner_const a).integrable_sq).const_mul (2*‖b‖^2)
  have ib := ((hg.inner_const b).integrable_sq).const_mul (2*‖a‖^2)
  have l := integral_mono ((sqint hg).const_mul (σ^2*‖a‖^2*‖b‖^2)) (ia.add ib)
    (fun x => plane a b (g x) hs t.sine)
  simp only [Pi.add_apply] at l
  rw [integral_add ia ib, integral_const_mul, integral_const_mul, integral_const_mul] at l
  apply le_of_mul_le_mul_left _ (show 0 < σ^2*‖a‖^2*‖b‖^2 by positivity)
  refine (l.trans (add_le_add (mul_le_mul_of_nonneg_left qa (by positivity))
    (mul_le_mul_of_nonneg_left ra (by positivity)))).trans ?_
  change 2*‖b‖^2*(40*h^2*‖a‖^2*D) + 2*‖a‖^2*(40*h^2*‖b‖^2*D) ≤ _
  field_simp
  nlinarith [mul_nonneg (sq_nonneg h) hd]

lemma smooth_estimate : SmoothBound := Smooth.smooth Reference.bound


structure Regular (Ω : Set P) (u : P → ℝ) (g : P → P) (H : Fin 2 → P → P) : Prop where
  cont : ContinuousOn u (closure Ω)
  zero : ∀ x ∈ frontier Ω, u x = 0
  grad : HasGrad Ω 2 u g
  second : ∀ i, HasGrad Ω 2 (fun x => g x i) (H i)

variable (M : Mesh ι Ω h σ) {u w : P → ℝ} {g : P → P} {H : Fin 2 → P → P}

lemma cell_bound (hu : Regular Ω u g H) (hw : V M w) (i : ι)
    (hit : EqOn w u (M.cell i).corners)
    (hg : MemLp (g-gradient w) 2 (volume.restrict Ω)) :
    (∫ x in (M.cell i).T, ‖g x - gradient w x‖^2) ≤
    (13*h/σ)^2 * mass (M.cell i).T H := by
  let t := M.cell i
  have s : t.T ⊆ closure Ω := by rw [M.cover]; exact subset_iUnion (fun j => (M.cell j).T) i
  have cu := hu.cont.mono s
  have gu := restrict_grad (M.inside i) hu.grad
  have gg := fun j => restrict_grad (M.inside i) (hu.second j)
  have swap : tri t.p t.r t.q = t.T := by
    unfold Cell.T tri; congr 1; ext; simp [or_comm]
  have a := WeakLimit.bound smooth_estimate t.p t.q t.r h t.full t.short₁ t.short₂ u g H cu gu gg
  have b := WeakLimit.bound smooth_estimate t.p t.r t.q h (by rw [swap]; exact t.full)
    t.short₂ t.short₁ u g H (by rw [swap]; exact cu) (by rw [swap]; exact gu) (by rw [swap]; exact gg)
  rw [swap] at b
  obtain ⟨c,v,e⟩ := hw.2 i
  have eq (y : P) (hy : y ∈ t.corners) : line c v y = u y :=
    (e (subset_convexHull ℝ t.corners hy)).symm.trans (hit hy)
  have side_eq (y : P) (hy : y ∈ t.corners) :
      (∫ x in t.T, ⟪(g-gradient w) x,y-t.p⟫^2) = side t.T g u t.p y := by
    unfold side
    rw [setIntegral_congr_set t.ae,setIntegral_congr_set t.ae]
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro x hx
    simp only [Pi.sub_apply]
    rw [grad_line M e hx,inner_sub_left,← eq y hy,← eq t.p (by simp [Cell.corners]),
      line,line,add_sub_add_left_eq_sub,inner_sub_right v]
  have gm : MemLp (g-gradient w) 2 (volume.restrict t.T) := by
    rw [Measure.restrict_congr_set t.ae]
    exact hg.mono_measure (Measure.restrict_mono (M.inside i) le_rfl)
  apply combine t M.pos (g-gradient w) gm _ (WeakLimit.mass_nn _ _)
  · rw [side_eq t.q (by simp [Cell.corners])]; exact a
  · rw [side_eq t.r (by simp [Cell.corners])]; exact b

lemma approximation (hu : Regular Ω u g H) :
    ∃ w, V M w ∧ (∫ x in Ω, ‖g x - gradient w x‖^2) ≤ (13*h/σ)^2 * mass Ω H := by
  obtain ⟨w,hw,hit⟩ := interpolate M u hu.zero
  obtain ⟨W,_,_,we⟩ := conform M hw
  have hg := hu.grad.grad_mem.sub ((Lp.memLp W.2).ae_eq we)
  refine ⟨w,hw,?_⟩
  have md : mass Ω H = ∑ i, mass (M.cell i).T H := by
    unfold mass
    rw [Finset.sum_comm (s := Finset.univ (α := ι))]
    exact Finset.sum_congr rfl fun j _ => split_integral M (sqint (hu.second j).grad_mem)
  change (∫ x in Ω, ‖(g-gradient w) x‖^2) ≤ _
  rw [split_integral M (sqint hg),md,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => cell_bound M hu hw i (hit i) hg

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Local
