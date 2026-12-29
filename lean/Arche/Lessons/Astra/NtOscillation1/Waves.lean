import Arche.Lessons.ExplicitFormula.Zeros

namespace Arche.Lessons.Astra.NtOscillation1.Waves

open Arche.Lessons.ExplicitFormula.Zeros Arche.Lessons.ExplicitFormula.Symmetry
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

def term (s z : ℂ) := (ord z : ℂ) * (s / (z * (s-z)))

def coeff (T : ℝ) (z : ℂ) := (↑(1 - |z.im|/T) : ℂ) * ((ord z : ℂ)/z)
def part (T v : ℝ) (z : ℂ) := coeff T z * exp (z.im * I * v)

def W (T v : ℝ) : ℂ := ∑ z ∈ box T, part T v z

lemma real (T v : ℝ) : (W T v).im = 0 := by
  have closed (z : ℂ) (hz : z ∈ box T) : conj z ∈ box T := by
    obtain ⟨⟨hz,h0,h1⟩,ht⟩ := memBox.mp hz
    have hn : z ≠ 1 := by rintro rfl; simp at h1
    exact memBox.mpr ⟨⟨by apply (starRingEnd ℂ).injective; rw [conjugate hn,hz,map_zero],h0,h1⟩,by simpa⟩
  have eq : conj (W T v) = W T v := by
    rw [W,map_sum]
    refine Finset.sum_bij' (fun z _ => conj z) (fun z _ => conj z) closed closed
      (fun _ _ => conj_conj _) (fun _ _ => conj_conj _) ?_
    intro z hz
    have hn : z ≠ 1 := by
      have h1 := (memBox.mp hz).1.2.2
      rintro rfl; simp at h1
    simp [part,coeff,ord,analyticOrderNatAt,orderConj hn,← exp_conj]
  have := congrArg Complex.im eq
  rw [conj_im] at this
  linarith

private lemma weight {T : ℝ} (ht : 0 < T) {z : ℂ} (hz : z ∈ box T) :
    0 ≤ 1 - |z.im|/T ∧ 1 - |z.im|/T ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one ht).mpr (memBox.mp hz).2),sub_le_self _ (by positivity)⟩

private lemma pair {T : ℝ} (ht : 0 < T) (v : ℝ) {z : ℂ} (hz : z ∈ box T)
    (hr : z.re = 1/2) :
    (part T v z).re + (part T (-v) z).re ≤ (ord z : ℝ) / ‖z‖^2 := by
  let w := exp (z.im * I * v)
  have e : exp (z.im * I * ↑(-v)) = conj w := by
    simp [w,← exp_conj]
  have hw : w.re ≤ 1 := (re_le_norm w).trans (by simp [w,norm_exp])
  have hh := weight ht hz
  calc
    _ = (1 - |z.im|/T) * w.re * ((ord z : ℝ) / ‖z‖^2) := by
      unfold part coeff
      rw [e]
      change (_ * w).re + _ = _
      simp only [mul_re, conj_re, conj_im, div_re, natCast_re, natCast_im, ofReal_re,
        ofReal_im, hr, normSq_eq_norm_sq]
      ring
    _ ≤ 1 * ((ord z : ℝ) / ‖z‖^2) :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hh.1 hw).trans hh.2) (by positivity)
    _ = _ := one_mul _

private lemma bound (h : ∀ z ∈ strip, z.re = 1/2)
    (hw : Summable (fun z : strip => (ord z : ℝ)/‖z.val‖^2)) {T : ℝ} (ht : 0 < T) (v : ℝ) :
    (W T v).re + (W T (-v)).re ≤ ∑' z : strip, (ord z : ℝ)/‖z.val‖^2 := by
  classical
  rw [W,W,re_sum,re_sum,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun z hz => pair ht v hz (h z (memBox.mp hz).1))).trans ?_
  refine le_trans ?_ (hw.sum_le_tsum ((box T).subtype (· ∈ strip)) (fun i _ => by positivity))
  exact le_of_eq (Finset.sum_subtype_of_mem (fun z : ℂ => (ord z : ℝ)/‖z‖^2)
    (p := (· ∈ strip)) (fun z hz => (memBox.mp hz).1)).symm

private def avg (x T : ℝ) := ∑ z ∈ box T, (↑(1 - |z.im|/T) : ℂ) * term x z

private lemma limit {x : ℝ} (hs : Summable (fun z : strip => term (x:ℂ) z)) :
    Tendsto (avg x) atTop (𝓝 (∑' z : strip, term (x:ℂ) z)) := by
  classical
  let F (T : ℝ) (z : strip) := if z.val ∈ box T then
    (↑(1 - |z.val.im|/T) : ℂ) * term x z else 0
  have lim : Tendsto (fun T => ∑' z, F T z) atTop (𝓝 (∑' z : strip, term (x:ℂ) z)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm (fun z => ?_) ?_
    · have l := (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_const_nhds (x := |z.val.im|) |>.div_atTop tendsto_id)
      have ll := ((continuous_ofReal.tendsto _).comp l).mul_const (term x z)
      simp only [sub_zero, ofReal_one, one_mul,Function.comp_def] at ll
      refine ll.congr' ?_
      filter_upwards [eventually_ge_atTop |z.val.im|] with T ht
      simp only [F,id, ite_eq_left (memBox.mpr ⟨z.property,ht⟩)]
    · filter_upwards [eventually_gt_atTop 0] with T ht z
      unfold F
      split_ifs with hz
      · obtain ⟨ha,hb⟩ := weight ht hz
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
        exact mul_le_of_le_one_left (norm_nonneg _) hb
      · rw [norm_zero]; exact norm_nonneg _
  apply lim.congr
  intro T
  rw [tsum_eq_sum (s := (box T).subtype (· ∈ strip)) (fun z hz => by
    simp [F,mt Finset.mem_subtype.mpr hz])]
  refine (Finset.sum_congr rfl (fun z hz => ite_eq_left (Finset.mem_subtype.mp hz))).trans ?_
  exact Finset.sum_subtype_of_mem (fun z : ℂ => (↑(1 - |z.im|/T) : ℂ) * term x z)
    (p := (· ∈ strip)) (fun z hz => (memBox.mp hz).1)

private lemma upper (h : ∀ z ∈ strip, z.re = 1/2) {B : ℝ}
    (hb : ∀ T v : ℝ, 0 < T → 0 < v → (W T v).re ≤ B)
    {x : ℝ} (hx : 2 ≤ x) {T : ℝ} (ht : 0 < T) : (avg x T).re ≤ 2*|B| := by
  let b := x - 1/2
  have bp : 0 < b := by unfold b; linarith
  have xp : 0 < x := by linarith
  let F (z : ℂ) (v : ℝ) := (x:ℂ) * coeff T z * exp ((z.im * I - b) * v)
  have neg (z : ℂ) : (z.im * I - b).re < 0 := by simp [bp]
  have hi (z : ℂ) (_ : z ∈ box T) : IntegrableOn (F z) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (neg z) 0).const_mul _
  have he : (∫ v in Ioi (0:ℝ), ∑ z ∈ box T, F z v) = avg x T := by
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hr := h z (memBox.mp hz).1
    have eq : z.im * I - b = -(x - z) := by
      apply Complex.ext <;> simp [b,hr]
    unfold F coeff term
    rw [integral_const_mul,integral_exp_mul_complex_Ioi (neg z),ofReal_zero,
      mul_zero,exp_zero,eq,neg_div_neg_eq, div_mul_eq_div_div]
    ring
  rw [← he]
  change RCLike.re (∫ v in Ioi (0:ℝ), ∑ z ∈ box T, F z v) ≤ _
  have fi := integrable_finsetSum _ hi
  rw [← integral_re fi]
  refine (integral_mono_ae fi.re
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos bp) 0).const_mul (x*|B|)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have eq : (∑ z ∈ box T, F z v) = ↑(x * Real.exp (-b*v)) * W T v := by
      rw [W,Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold F part
      rw [sub_mul, sub_eq_add_neg, exp_add,ofReal_mul,ofReal_exp,ofReal_mul,ofReal_neg,neg_mul]
      ring
    rw [eq]
    change ((↑(x * Real.exp (-b*v)) : ℂ) * W T v).re ≤ _
    rw [re_ofReal_mul, mul_right_comm x]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hb T v ht hv).trans (le_abs_self _)) xp.le) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos bp),mul_zero,Real.exp_zero,
      neg_div_neg_eq, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ bp).mpr
    unfold b
    nlinarith [abs_nonneg B]

theorem waves (h : ∀ z ∈ strip, z.re = 1/2)
    (hw : Summable (fun z : strip => (ord z : ℝ)/‖z.val‖^2))
    (hs : ∀ x : ℝ, 2 ≤ x → Summable (fun z : strip => term (x:ℂ) z))
    (hg : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖(∑' z : strip, term (x:ℂ) z) - (Real.log x : ℂ)/2‖ ≤ C) :
    (∀ T v : ℝ, (W T v).im = 0) ∧ ∀ B : ℝ, ∃ T v : ℝ,
      0 < T ∧ 0 < v ∧ B < (W T v).re ∧ (W T (-v)).re < -B := by
  refine ⟨real, fun B => ?_⟩
  let M := ∑' z : strip, (ord z : ℝ)/‖z.val‖^2
  let A := B + |M|
  suffices ∃ T v : ℝ, 0 < T ∧ 0 < v ∧ A < (W T v).re by
    obtain ⟨T,v,ht,hv,hval⟩ := this
    have hsum : (W T v).re + (W T (-v)).re ≤ M := bound h hw ht v
    unfold A at hval
    exact ⟨T,v,ht,hv,by linarith [abs_nonneg M],by linarith [le_abs_self M]⟩
  by_contra! hb
  obtain ⟨C,hC⟩ := hg
  obtain ⟨x,hx,hl⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2*(2*|A|+C))))).exists
  have hupper : (∑' z : strip, term (x:ℂ) z).re ≤ 2*|A| := by
    refine le_of_tendsto (continuous_re.continuousAt.tendsto.comp (limit (hs x hx))) ?_
    filter_upwards [eventually_gt_atTop 0] with T ht
    exact upper h hb hx ht
  have hlower := (abs_re_le_norm _).trans (hC x hx)
  rw [sub_re,div_ofNat_re,ofReal_re] at hlower
  linarith [(abs_le.mp hlower).1]

end
end Arche.Lessons.Astra.NtOscillation1.Waves
