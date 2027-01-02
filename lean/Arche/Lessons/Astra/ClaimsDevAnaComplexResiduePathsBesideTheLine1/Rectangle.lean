import Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Beta
import Arche.Lessons.Elliptic.ParallelogramResidue

open Complex Filter Topology Set MeasureTheory Asymptotics Bornology
open Arche.Lessons.Elliptic.ParallelogramResidue Arche.Lessons.Elliptic.LocalResidue
open scoped Real Polynomial
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Rectangle

variable {f : ℂ → ℂ} {C M : ℝ}

lemma smallSide (_hC : 0 < C) (bound : ∀ z : ℂ, M ≤ ‖z‖ → ‖z‖^2 * ‖f z‖ ≤ C)
    (a w : ℝ → ℂ) (hw : ∀ R > 0, ‖w R‖ ≤ 2*R)
    (far : ∀ R > 0, ∀ t : ℝ, R ≤ ‖a R + t*w R‖) :
    Tendsto (fun R => side f (a R) (w R)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a := 2*C) tendsto_id)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop M] with R hR hM
  have h (t : ℝ) : ‖f (a R + t*w R) * w R‖ ≤ 2*C/R := by
    let z := a R + t*w R
    have hz : R ≤ ‖z‖ := far R hR t
    have hb : R^2 * ‖f z‖ ≤ C :=
      le_trans (by gcongr) (bound z (hM.trans hz))
    rw [norm_mul]
    calc
      _ ≤ ‖f z‖ * (2*R) := mul_le_mul_of_nonneg_left (hw R hR) (norm_nonneg _)
      _ ≤ _ := by rw [le_div_iff₀ hR]; nlinarith
  simpa [side] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun t _ => h t)

lemma bottom (R : ℝ) : side f (-R) (2*R) = ∫ x in -R..R, f x := by
  have h := intervalIntegral.smul_integral_comp_add_mul (fun x : ℝ => f x)
    (a := 0) (b := 1) (2*R) (-R)
  rw [mul_zero,add_zero,mul_one,show -R + 2*R = R by ring] at h
  rw [← h, ← intervalIntegral.integral_smul, side]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [Complex.real_smul]
  push_cast
  ring_nf

lemma limit (hC : 0 < C) (bound : ∀ z : ℂ, M ≤ ‖z‖ → ‖z‖^2 * ‖f z‖ ≤ C)
    (hc : Continuous fun x : ℝ => f x) :
    Tendsto (fun R : ℝ => boundary f (-R) (2*R) (R*I)) atTop (𝓝 (∫ x : ℝ, f x)) := by
  have hi : Integrable (fun x : ℝ => f x) := by
    refine hc.locallyIntegrable.integrable_of_isBigO_cocompact ?_
      (integrable_inv_one_add_sq.integrableAtFilter _)
    rw [← Metric.cobounded_eq_cocompact, isBigO_iff]
    refine ⟨2*C, ?_⟩
    filter_upwards [eventually_cobounded_le_norm M, eventually_cobounded_le_norm 1] with x hx h1
    have h := bound x (by rwa [Complex.norm_real])
    rw [Complex.norm_real, Real.norm_eq_abs,sq_abs] at h
    rw [Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hh : 1 ≤ x^2 := by nlinarith [sq_abs x]
    nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (f x))]
  have v (R : ℝ) (h : 0 < R) : ‖(R : ℂ)*I‖ ≤ 2*R := by
    simp [abs_of_pos h]; linarith
  have right := smallSide hC bound (fun R => -R+2*(R:ℂ)) (fun R => R*I) v
    (fun R h t => by apply le_trans _ (re_le_norm _); simp; linarith)
  have left := smallSide hC bound (fun R => -(R:ℂ)) (fun R => R*I) v
    (fun R h t => by apply le_trans _ (abs_re_le_norm _); simp [abs_of_pos h])
  have top := smallSide hC bound (fun R => -R+R*I) (fun R => 2*(R:ℂ))
    (fun R h => by simp [abs_of_pos h])
    (fun R h t => by apply le_trans _ (im_le_norm _); simp)
  have low := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  simp only [boundary, bottom]
  simpa only [add_zero,sub_zero,id_eq] using (((low.add right).sub top).sub left)

open Polynomial
lemma decay (p q : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree + 2 ≤ q.natDegree) :
    ∃ C > 0, ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → ‖z‖^2 * ‖p.eval z / q.eval z‖ ≤ C := by
  have hq : q ≠ 0 := by intro e; simp [e] at hd
  have deg : (X^2*p).degree ≤ q.degree := by
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp),
      degree_eq_natDegree hq,natDegree_mul (pow_ne_zero _ X_ne_zero) hp,natDegree_X_pow,add_comm]
    exact_mod_cast hd
  obtain ⟨C,hC,h⟩ := isBigO_iff'.mp (isBigO_cobounded_of_degree_le deg)
  obtain ⟨M,_,hM⟩ := hasBasis_cobounded_norm.eventually_iff.mp h
  refine ⟨C,hC,M,fun z hz => ?_⟩
  have he := hM hz
  simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow] at he
  by_cases h0 : q.eval z = 0
  · simp [h0,hC.le]
  rw [norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr h0)]
  exact he

def upper (q : ℂ[X]) := q.roots.toFinset.filter fun b => 0 < b.im

lemma inside {R : ℝ} (h : 0 < R) (b : ℂ) (hb : 0 < b.im) (hbR : ‖b‖ < R) :
    b ∈ openPar (-(R:ℂ)) (2*R) (R*I) := by
  have hr := abs_lt.mp ((abs_re_le_norm b).trans_lt hbR)
  have hi := (im_le_norm b).trans_lt hbR
  refine ⟨(b.re+R)/(2*R),⟨by apply div_pos <;> linarith, (div_lt_one (by positivity)).mpr (by linarith)⟩,
    b.im/R,⟨div_pos hb h,(div_lt_one h).mpr hi⟩,?_⟩
  push_cast
  have nz : (R : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  conv_lhs => rw [← Complex.re_add_im b]
  field_simp
  ring

theorem rational (p q : ℂ[X]) (hp : p ≠ 0) (hn : ∀ x : ℝ, q.eval (x : ℂ) ≠ 0)
    (hd : p.natDegree + 2 ≤ q.natDegree) :
    (∫ x : ℝ, p.eval (x : ℂ) / q.eval (x : ℂ)) =
      2*π*I * ∑ b ∈ upper q, res (fun z => p.eval z / q.eval z) b := by
  have hq : q ≠ 0 := by intro e; simpa [e] using hn 0
  let g := fun z : ℂ => p.eval z / q.eval z
  obtain ⟨C,hC,M,hM⟩ := decay p q hp hd
  have hc : Continuous fun x : ℝ => g x :=
    (p.continuous.comp continuous_ofReal).div (q.continuous.comp continuous_ofReal) hn
  refine tendsto_nhds_unique (limit (f := g) hC hM hc) (tendsto_const_nhds.congr' ?_)
  have gap : ∀ᶠ r in 𝓝[<] (0:ℝ), ∀ b ∈ q.roots.toFinset, r < b.im → 0 < b.im := by
    rw [eventually_all_finset]
    intro b hb
    by_cases h : 0 < b.im
    · exact .of_forall fun _ _ => h
    have hi : b.im < 0 := lt_of_le_of_ne (not_lt.mp h) fun he => hn b.re (by
      rw [show (b.re : ℂ) = b by apply Complex.ext <;> simp [he]]
      exact (mem_roots hq).mp (Multiset.mem_toFinset.mp hb))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hi)] with r hr
    exact fun hr' => (not_lt.mpr (le_of_lt hr) hr').elim
  obtain ⟨r,hr,hgap⟩ := ((eventually_mem_nhdsWithin).and gap).exists
  change r < 0 at hr
  have large : ∀ᶠ R : ℝ in atTop, ∀ b ∈ upper q, ‖b‖ < R :=
    (eventually_all_finset _).mpr fun b _ => eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop 0,large] with R hR hbig
  symm
  refine residues ?_ (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt r) ?_ (upper q) ?_ ?_ ?_
  · apply left_im
    simp
    positivity
  · rintro z ⟨s,hs,t,ht,rfl⟩
    change r < (-(R:ℂ) + s*(2*R) + t*(R*I)).im
    simp
    exact hr.trans_le (mul_nonneg ht.1 hR.le)
  · exact fun b hb => inside hR b ((Finset.mem_filter.mp (show b ∈ upper q from hb)).2) (hbig b hb)
  · intro z hz ho
    have ne : q.eval z ≠ 0 := by
      intro h
      have hm := Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (show q.IsRoot z from h))
      exact ho (Finset.mem_filter.mpr ⟨hm,hgap z hm hz⟩)
    exact p.differentiableAt.div q.differentiableAt ne
  · intro z _
    exact (p.differentiable.analyticAt z).meromorphicAt.div
      (q.differentiable.analyticAt z).meromorphicAt

theorem certificate : (type_of% Beta.quartic) ∧ (type_of% rational) := ⟨Beta.quartic,rational⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Rectangle
