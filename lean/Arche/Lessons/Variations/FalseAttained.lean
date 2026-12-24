import Mathlib
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace Arche.Lessons.Variations.FalseAttained

open Real
noncomputable section
def L (t v : ℝ) := t^2*v^2
def J (v : ℝ → ℝ) := ∫ t in (-1 : ℝ)..1, L t (v t)
def Admissible (x v : ℝ → ℝ) :=
  ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn v (Icc (-1) 1) ∧
  (∀ t ∈ Ioo (-1) 1, HasDerivAt x (v t) t) ∧ x (-1) = -1 ∧ x 1 = 1

lemma positive {x v} (h : Admissible x v) : 0 < J v := by
  obtain ⟨cx,cv,d,l,r⟩ := h
  have ab : (-1 : ℝ) < 1 := by norm_num
  have c : ContinuousOn (fun t => L t (v t)) (Icc (-1) 1) := by unfold L; fun_prop
  apply integral_pos ab c (fun t _ => by unfold L; positivity)
  by_contra! hz
  have away (t : ℝ) (ht : t ∈ Icc (-1) 1) (ne : t ≠ 0) : v t = 0 := by
    by_contra hn
    exact (hz t ht).not_gt (mul_pos (sq_pos_of_ne_zero ne) (sq_pos_of_ne_zero hn))
  have eq := integral_eq_sub_of_hasDerivAt_of_le ab.le cx d
    (cv.intervalIntegrable_of_Icc ab.le)
  have z : (∫ t in (-1 : ℝ)..1, v t) = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from ae_iff.mpr (by simp)] with t ht ht'
    rw [uIoc_of_le ab.le] at ht'
    exact away t (Ioc_subset_Icc_self ht') ht
  rw [z,l,r] at eq
  norm_num at eq

def A (e : ℝ) := arctan (1/e)
def X (e t : ℝ) := arctan (t/e) / A e
def V (e t : ℝ) := e / (t^2+e^2) / A e

lemma trial {e : ℝ} (he : 0 < e) :
    Admissible (X e) (V e) ∧ J (V e) ≤ 2*e/A e := by
  have ha : 0 < A e := arctan_pos.mpr (by positivity)
  have d (t : ℝ) : HasDerivAt (X e) (V e t) t := by
    have H := ((hasDerivAt_arctan (t/e)).comp t
      ((hasDerivAt_id' t).div_const e)).div_const (A e)
    convert H using 1 <;> try rfl
    unfold V
    field_simp
    ring
  have cv : Continuous (V e) := by
    unfold V
    have p : Continuous (fun t : ℝ => t^2 + e^2) := by fun_prop
    exact (continuous_const.div p (fun t => by positivity)).div_const _
  have l : X e (-1) = -1 := by unfold X; rw [neg_div,arctan_neg,neg_div,show arctan (1/e) = A e from rfl,div_self ha.ne']
  have r : X e 1 = 1 := div_self ha.ne'
  refine ⟨⟨(continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn,
    cv.continuousOn,fun t _ => d t,l,r⟩,?_⟩
  let g := fun t => (t^2+e^2)*(V e t)^2
  have cg : Continuous g := by unfold g; fun_prop
  have bound : J (V e) ≤ ∫ t in (-1 : ℝ)..1, g t := by
    have c : Continuous (fun t => L t (V e t)) := by unfold L; fun_prop
    exact integral_mono_on (by norm_num) (c.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _) fun t _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have cancel : g = fun t => (e/A e)*V e t := by
    ext t
    unfold g V
    have hp : 0 < t^2+e^2 := by positivity
    field_simp
  have ft := integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun t _ => d t) (cv.intervalIntegrable _ _)
  apply bound.trans
  rw [cancel,intervalIntegral.integral_const_mul,ft,l,r]
  exact le_of_eq (by ring)

/-- ana.variations.false-attained.witness. The nonnegative convex polynomial t²v²
admits arbitrarily small trial values but no minimizing curve. -/
theorem counterexample :
    (∃ p : MvPolynomial Bool ℝ, ∀ t v : ℝ,
      MvPolynomial.eval (fun i => if i then t else v) p = L t v) ∧
    (∀ t v, 0 ≤ L t v) ∧ (∀ t, ConvexOn ℝ univ (L t)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ x v, Admissible x v ∧ J v < δ) ∧
    ¬ ∃ x v, Admissible x v ∧ ∀ y w, Admissible y w → J v ≤ J w := by
  have lim : Tendsto A (𝓝[>] 0) (𝓝 (π/2)) := by
    unfold A
    simpa [Function.comp_def] using
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) _ _)
  have small (δ : ℝ) (hd : 0 < δ) : ∃ x v, Admissible x v ∧ J v < δ := by
    have tend : Tendsto (fun e => 2*e/A e) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0)))).div lim
          (by positivity)
    obtain ⟨e,he,hb⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and (tend.eventually (gt_mem_nhds hd))).exists
    exact ⟨_,_,(trial he).1,(trial he).2.trans_lt hb⟩
  refine ⟨⟨MvPolynomial.X true ^ 2 * MvPolynomial.X false ^ 2,?_⟩,
    fun t v => by unfold L; positivity,fun t => ?_,small,?_⟩
  · intro t v
    simp [L]
  · exact (even_two.convexOn_pow (𝕜 := ℝ)).smul (sq_nonneg t)
  · rintro ⟨x,v,h,minimal⟩
    obtain ⟨y,w,hw,lt⟩ := small _ (positive h)
    exact lt.not_ge (minimal y w hw)

end
end Arche.Lessons.Variations.FalseAttained
