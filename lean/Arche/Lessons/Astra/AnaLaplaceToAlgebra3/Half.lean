import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Rules
import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Unique
import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Power

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Half
open Shared Power MeasureTheory Set Filter
open scoped Topology
noncomputable section

def J (a : ℝ) (f : Signal) := conv (K a) f

lemma raise {f : Signal} {c d : ℝ} (hf : Moderate c f) (h : c < d) : Moderate d f := by
  obtain ⟨hc,cont,hi,C,hC,H⟩ := hf
  refine ⟨hc.trans h.le,cont,hi,C,hC,fun t ht => (H t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h.le (by linarith))) hC

lemma reg {f : Signal} {a c d : ℝ} (hf : Moderate c f) (ha : 0 < a) (h : c < d) :
    Moderate d (J a f) := by
  obtain ⟨r,hr,hd⟩ := exists_between h
  exact (Rules.certificate (moderate ha (hf.1.trans_lt hr)) (raise hf hr)).2.2.2.2.2.1 d hd

lemma price {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    lap (K a) p = ↑(p ^ (-a)) := by
  have h := Rules.powers ha hp
  have hg := Real.Gamma_pos_of_pos ha
  unfold lap K
  simp_rw [Complex.ofReal_div,← mul_div_assoc]
  rw [integral_div, show (∫ t in Ioi (0:ℝ), weight p t * ↑(t^(a-1))) = _ from h,
    Real.rpow_neg hp.le, ← Complex.ofReal_div]
  congr 1
  field_simp

lemma priceJ {f : Signal} {a c p : ℝ} (hf : Moderate c f) (ha : 0 < a) (hp : c < p) :
    lap (J a f) p = ↑(p ^ (-a)) * lap f p := by
  obtain ⟨r,hr,hd⟩ := exists_between hp
  rw [J,(Rules.product (moderate ha (hf.1.trans_lt hr)) (raise hf hr) (p := p) hd).2,
    price ha (hf.1.trans_lt hp)]

lemma identify {c : ℝ} {f g : Signal} (hf : Moderate c f) (hg : Moderate c g)
    (h : ∀ p : ℝ, c < p → lap f p = lap g p) : EqOn f g (Ioi 0) := by
  apply Unique.certificate.2.1 c (c+1) 1 f g hf hg (by linarith) one_pos
  intro n
  apply h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma compose {f : Signal} {a b c : ℝ} (hf : Moderate c f) (ha : 0 < a) (hb : 0 < b) :
    EqOn (J a (J b f)) (J (a+b) f) (Ioi 0) := by
  have hi := reg hf hb (show c < c+1 by linarith)
  apply identify (reg hi ha (show c+1 < c+2 by linarith))
    (reg hf (add_pos ha hb) (by linarith))
  intro p hp
  have h : c < p := by linarith
  rw [priceJ hi ha (by linarith : c+1 < p),priceJ hf hb h,priceJ hf (add_pos ha hb) h,
    neg_add,Real.rpow_add (hf.1.trans_lt h),Complex.ofReal_mul,mul_assoc]

lemma unit (f : Signal) (t : ℝ) : J 1 f t = ∫ s in Ioo 0 t, f s := by
  simp [J,conv,K,Real.Gamma_one]

lemma kernel_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    EqOn (J a (K b)) (K (a+b)) (Ioi 0) := by
  have hi := moderate hb zero_lt_one
  apply identify (reg hi ha (show (1:ℝ) < 2 by norm_num)) (moderate (add_pos ha hb) (by norm_num))
  intro p hp
  have h : 0 < p := by linarith
  rw [priceJ hi ha (by linarith : 1 < p),price hb h,price (add_pos ha hb) h,neg_add,
    Real.rpow_add h,Complex.ofReal_mul]

lemma beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in Ioo 0 1, x^b * (1-x)^(a-1)) =
      Real.Gamma a * Real.Gamma (b+1) / Real.Gamma (a+b+1) := by
  have e := kernel_add ha (add_pos hb one_pos) (show (1:ℝ) ∈ Ioi 0 by simp)
  have h : (∫ s : ℝ in Ioo 0 1, (1-s)^(a-1) / Real.Gamma a * (s^b / Real.Gamma (b+1))) =
      1 / Real.Gamma (a+b+1) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simpa only [J,conv,K,add_sub_cancel_right,Real.one_rpow,← add_assoc,
      Complex.ofReal_mul] using e
  simp_rw [div_mul_div_comm, mul_comm (((1:ℝ)-_)^(a-1))] at h
  rw [integral_div] at h
  have hg := Real.Gamma_pos_of_pos ha
  have hg' := Real.Gamma_pos_of_pos (add_pos hb one_pos)
  rw [div_eq_iff (by positivity)] at h
  rw [h]
  ring

lemma complexPrice {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : 0 < p.re) :
    lap (K a) p = p ^ (-(a:ℂ)) := by
  let U := {q : ℂ | 0 < q.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (lap (K a)) U := by
    intro z hz
    obtain ⟨r,hr,h⟩ := exists_between (show 0 < z.re from hz)
    exact (Rules.holo (moderate ha hr) (p := z) h).differentiableWithinAt
  have he : DifferentiableOn ℂ (fun z : ℂ => z ^ (-(a:ℂ))) U := by
    intro z hz
    exact ((differentiableAt_id (x := z)).cpow_const (Or.inl hz)).differentiableWithinAt
  refine (hd.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq
    (he.analyticOnNhd op) (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ U by simp [U]) ?_ hp
  change ∃ᶠ z in 𝓝[≠] (1:ℂ), z ∈ {w : ℂ | lap (K a) w = w ^ (-(a:ℂ))}
  apply mem_closure_ne_iff_frequently_within.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r := 1 + ε/2
  have hr : 0 < r := by unfold r; linarith
  refine ⟨(r:ℂ),⟨?_,?_⟩,?_⟩
  · change lap (K a) r = (r:ℂ) ^ (-(a:ℂ))
    rw [price ha hr,Complex.ofReal_cpow hr.le,Complex.ofReal_neg]
  · simp [r,hε.ne']
  · rw [dist_comm,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (show 0 < r-1 by unfold r; linarith)]
    unfold r
    linarith

theorem certificate {a b c : ℝ} {f : Signal} (ha : 0 < a) (hb : 0 < b) (hf : Moderate c f) :
    (∀ t > 0, J 1 f t = ∫ s in Ioo 0 t, f s) ∧
    (∀ p : ℂ, c < p.re → IntegrableOn (Rules.weightedFn p (J a f)) (Ioi 0) ∧
      lap (J a f) p = p ^ (-(a:ℂ)) * lap f p) ∧
    EqOn (J a (J b f)) (J (a+b) f) (Ioi 0) ∧
    (∀ t > 0, J (1/2) (J (1/2) f) t = ∫ s in Ioo 0 t, f s) ∧
    (∀ t > 0, J b (fun _ => 1) t = ↑(t^b / Real.Gamma (b+1))) ∧
    (∫ x : ℝ in Ioo 0 1, x^b * (1-x)^(a-1)) =
      Real.Gamma a * Real.Gamma (b+1) / Real.Gamma (a+b+1) := by
  refine ⟨fun t _ => unit f t,?_,compose hf ha hb,?_,?_,beta ha hb⟩
  · intro p hp
    obtain ⟨r,hr,hd⟩ := exists_between hp
    rw [← complexPrice ha (hf.1.trans_lt hp)]
    exact Rules.product (moderate ha (hf.1.trans_lt hr)) (raise hf hr) hd
  · intro t ht
    rw [compose hf (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
      (show t ∈ Ioi (0:ℝ) from ht),show (1:ℝ)/2+1/2=1 by norm_num,unit]
  · intro t ht
    have h : K 1 = fun _ => 1 := by funext; simp [K,Real.Gamma_one]
    rw [← h,kernel_add hb one_pos (show t ∈ Ioi (0:ℝ) from ht),K,add_sub_cancel_right]

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Half
