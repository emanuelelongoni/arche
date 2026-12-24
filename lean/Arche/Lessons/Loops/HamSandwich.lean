import Mathlib
import Arche.Lessons.Loops.BorsukUlam
noncomputable section
namespace Arche.Lessons.Loops.HamSandwich
open BorsukUlam MeasureTheory Set Filter Bornology
open scoped Topology ENNReal
def level (v : S) (x : ℂ) := v.val.1.re*x.re + v.val.1.im*x.im - v.val.2
def piece (A : Set ℂ) (v : S) := A ∩ {x | 0 < level v x}
def area (A : Set ℂ) (v : S) := volume.real (piece A v)
@[simp] lemma rev (v : S) (x) : level (opp v) x = -level v x := by
  simp [level,opp]; ring
lemma meas {A : Set ℂ} (ha : IsOpen A) (v) : MeasurableSet (piece A v) :=
  ha.measurableSet.inter (isOpen_lt continuous_const
    (show Continuous (level v) by unfold level; fun_prop)).measurableSet

lemma off (v : S) : ∀ᵐ x ∂volume, level v x ≠ 0 := by
  let L : AffineSubspace ℝ ℂ := {
    carrier := {x | level v x = 0}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      simp only [mem_ofPred_eq,level,vsub_eq_sub,vadd_eq_add,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,Complex.sub_im] at *
      linear_combination c*hx - c*hy + hz }
  have ne : L ≠ ⊤ := by
    intro he
    have H (x : ℂ) : level v x = 0 := show x ∈ L by rw [he]; trivial
    have a := H 0
    have b := H 1
    have c := H Complex.I
    simp [level] at a b c
    have h : v.val.1 = 0 := by apply Complex.ext <;> simp <;> linarith
    have e := v.property
    simp [h,a] at e
  apply ae_iff.mpr
  simpa only [not_not] using (show volume {x | level v x = 0} = 0 from
    Measure.addHaar_affineSubspace volume L ne)

lemma cont {A : Set ℂ} (ha : IsOpen A) (ba : IsBounded A) : Continuous (area A) := by
  let f (v) := (piece A v).indicator (1 : ℂ → ℝ)
  have eq : area A = fun v => ∫ x, f v x := by
    funext v
    exact (integral_indicator_one (meas ha v)).symm
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_integral_filter_of_dominated_convergence (F := f) (f := f v)
    (A.indicator (1 : ℂ → ℝ))
  · exact Eventually.of_forall fun w => stronglyMeasurable_one.indicator (meas ha w) |>.aestronglyMeasurable
  · refine Eventually.of_forall fun w => ae_of_all _ fun x => ?_
    simp only [f,piece,indicator,mem_inter_iff,Pi.one_apply]
    split_ifs <;> simp_all
  · exact (integrable_indicator_iff ha.measurableSet).mpr
      (integrableOn_const (ba.measure_lt_top.ne))
  · filter_upwards [off v] with x hx
    obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp ba
    let ε (w : S) := |w.val.1.re-v.val.1.re| * R + |w.val.1.im-v.val.1.im| * R +
      |w.val.2-v.val.2|
    have strip (w : S) (y : ℂ) (hy : y ∈ A) : |level w y - level v y| ≤ ε w := by
      rw [show level w y - level v y =
        (w.val.1.re-v.val.1.re)*y.re + (w.val.1.im-v.val.1.im)*y.im -
        (w.val.2-v.val.2) by unfold level; ring]
      apply (abs_sub _ _).trans
      refine add_le_add ?_ le_rfl
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm y).trans (hR y hy))
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm y).trans (hR y hy))
          (abs_nonneg _))
    have c : Continuous ε := by unfold ε; fun_prop
    apply tendsto_const_nhds.congr'
    by_cases hA : x ∈ A
    swap
    · exact Eventually.of_forall fun w => by
        have e : x ∉ piece A w := fun h => hA h.1
        have d : x ∉ piece A v := fun h => hA h.1
        simp [f,e,d]
    have small : ε v < |level v x| := by simpa [ε] using abs_pos.mpr hx
    filter_upwards [(c.tendsto v).eventually (gt_mem_nhds small)] with w he
    have hw := (strip w x hA).trans_lt he
    have h : 0 < level w x ↔ 0 < level v x := by
      rcases lt_or_gt_of_ne hx with h|h
      · rw [abs_of_neg h,abs_lt] at hw
        constructor <;> intro <;> linarith
      · rw [abs_of_pos h,abs_lt] at hw
        constructor <;> intro <;> linarith
    have e : x ∈ piece A w ↔ x ∈ piece A v := by simp [piece,h]
    unfold f indicator
    split_ifs <;> tauto

def halves (A : Set ℂ) (v : S) := area A v = volume.real A / 2 ∧
  area A (opp v) = volume.real A / 2

lemma half {A : Set ℂ} (ha : IsOpen A) (ba : IsBounded A) (v : S)
    (h : area A v = area A (opp v)) : halves A v := by
  have eq : piece A v ∪ piece A (opp v) =ᵐ[volume] A := by
    filter_upwards [off v] with x hx
    simp only [Set.mem_union,piece,mem_inter_iff,mem_ofPred_eq,rev]
    rw [neg_pos]
    rcases lt_or_gt_of_ne hx with a|a <;> simp [a,not_lt.mpr a.le]
  have dis : Disjoint (piece A v) (piece A (opp v)) := by
    rw [Set.disjoint_left]
    intro x h₁ h₂
    simp [piece] at h₁ h₂
    linarith
  have sum := measureReal_congr eq
  have fin (w) : volume (piece A w) ≠ ∞ :=
    (ba.subset (inter_subset_left (s := A))).measure_lt_top.ne
  rw [measureReal_union dis (meas ha _) (fin _) (fin _)] at sum
  unfold halves area at *
  constructor <;> linarith

/-- top.loops.ham-sandwich.proof -/
theorem bisect (A B : Set ℂ) (ha : IsOpen A) (hb : IsOpen B)
    (ba : IsBounded A) (bb : IsBounded B) (na : A.Nonempty) (_nb : B.Nonempty) :
    ∃ v : S, v.val.1 ≠ 0 ∧ halves A v ∧ halves B v := by
  have ca := cont ha ba
  have cb := cont hb bb
  obtain ⟨v,h⟩ := antipodes (fun w => ⟨area A w,area B w⟩)
    (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
  have a := half ha ba v (congrArg Complex.re h)
  have b := half hb bb v (congrArg Complex.im h)
  refine ⟨v,?_,a,b⟩
  intro he
  have pos : 0 < volume.real A :=
    ENNReal.toReal_pos (ha.measure_pos volume na).ne' ba.measure_lt_top.ne
  rcases le_total 0 v.val.2 with l|l
  · have e : piece A v = ∅ := by ext; simp [piece,level,he,l]
    have := a.1
    rw [area,e,measureReal_empty] at this
    linarith
  · have e : piece A (opp v) = ∅ := by ext; simp [piece,rev]; simp [level,he,l]
    have := a.2
    rw [area,e,measureReal_empty] at this
    linarith
end Arche.Lessons.Loops.HamSandwich
