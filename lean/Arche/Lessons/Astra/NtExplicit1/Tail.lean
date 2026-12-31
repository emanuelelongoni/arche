import Arche.Lessons.Astra.NtExplicit1.ZeroWave
import Arche.Lessons.Astra.NtExplicit1.Weighted
import Arche.Lessons.Astra.NtExplicit1.Domination
import Arche.Lessons.Astra.NtExplicit1.LogTail
import Arche.Lessons.Astra.NtExplicit1.ZetaPV

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Tail
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Zeros
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000
open scoped Classical ArithmeticFunction.vonMangoldt Chebyshev
open Nonreal
open FormulaSum (psi0)

open ZeroWave
variable {x y : ℝ} {a : ℂ}

def power (a : ℂ) (u : ℝ) : ℂ := (u : ℂ)^a / a
def ker (y u : ℝ) := (u : ℂ)^(-(y:ℂ)-1)
def transform (x y : ℝ) (f : ℝ → ℂ) :=
  (y:ℂ) * (∫ u in Ioi x, f u * ker y u) - f x * (x:ℂ)^(-(y:ℂ))

lemma exponent (hx : 2 ≤ x) (ha : a.re < y) (hn : a ≠ 0) :
    IntegrableOn (fun u => power a u * ker y u) (Ioi x) ∧
    transform x y (power a) = -((x:ℂ)^(a-y)/(a-y)) := by
  have h : (a-(y:ℂ)-1).re < -1 := by simp; linarith
  have p : 0 < x := by linarith
  have q : ∀ u : ℝ, x ≤ u → power a u * ker y u = (u:ℂ)^(a-y-1)/a := by
    intro u hu
    have hu' := Complex.ofReal_ne_zero.mpr (p.trans_le hu).ne'
    rw [power,ker,div_mul_eq_mul_div,← cpow_add _ _ hu', show a+(-(y:ℂ)-1) = a-y-1 by ring]
  refine ⟨IntegrableOn.congr_fun ((integrableOn_Ioi_cpow_of_lt h p).div_const a)
    (fun u hu => (q u (mem_Ioi.mp hu).le).symm) measurableSet_Ioi,?_⟩
  have ne : a - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at ha)
  rw [transform,setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (fun u => power a u * ker y u) (fun u : ℝ => (u:ℂ)^(a-y-1)/a) (Ioi x) from fun u hu => q u (mem_Ioi.mp hu).le),
    integral_div,integral_Ioi_cpow_of_lt h p, sub_add_cancel,power,
    div_mul_eq_mul_div,← cpow_add _ _ (ofReal_ne_zero.mpr p.ne'),← sub_eq_add_neg]
  field_simp
  ring

lemma const (hx : 2 ≤ x) (hy : 1 < y) (c : ℂ) :
    IntegrableOn (fun u => c * ker y u) (Ioi x) ∧ transform x y (fun _ => c) = 0 := by
  have h : (-(y:ℂ)-1).re < -1 := by simp; linarith
  have p : 0 < x := by linarith
  have yn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  refine ⟨(integrableOn_Ioi_cpow_of_lt h p).const_mul c,?_⟩
  unfold transform ker
  rw [integral_const_mul,integral_Ioi_cpow_of_lt h p, sub_add_cancel]
  field_simp
  ring

def piece (x y : ℝ) (f : ℝ → ℂ) (z : ℂ) :=
  IntegrableOn (fun u => f u * ker y u) (Ioi x) ∧ transform x y f = z

lemma sub {f g : ℝ → ℂ} {v w : ℂ} (hf : piece x y f v) (hg : piece x y g w) :
    piece x y (fun u => f u - g u) (v-w) := by
  refine ⟨?_,?_⟩
  · simp only [sub_mul]
    exact hf.1.sub hg.1
  rw [← hf.2,← hg.2]
  simp only [transform,sub_mul,integral_sub hf.1 hg.1]
  ring

lemma zeros (hx : 2 ≤ x) (hy : 1 < y) (T : ℝ) :
    piece x y (fun u => ∑ ρ ∈ box T, (ord ρ : ℂ)*power ρ u) (-truncSum x T y) := by
  have hp (ρ : ℂ) (hρ : ρ ∈ box T) := exponent hx ((memBox.mp hρ).1.2.2.trans hy)
    (show ρ ≠ 0 from fun e => nonreal (memBox.mp hρ).1 (by rw [e];simp))
  have hi (ρ : ℂ) (hρ : ρ ∈ box T) :
      IntegrableOn (fun u => (ord ρ : ℂ)*power ρ u * ker y u) (Ioi x) := by
    simp only [mul_assoc]
    exact (hp ρ hρ).1.const_mul _
  refine ⟨?_,?_⟩
  · simp only [Finset.sum_mul]
    exact integrable_finsetSum _ hi
  unfold transform truncSum
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hi,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have h := (hp ρ hρ).2
  unfold transform at h
  simp only [mul_assoc,integral_const_mul]
  linear_combination (ord ρ : ℂ) * h

lemma finite (hx : 2 ≤ x) (hy : 1 < y) (T : ℝ) :
    transform x y (fun u => Formula.side u T) =
      -((x:ℂ)^(1-(y:ℂ))/(1-y)) + truncSum x T y - Trivial.J x y := by
  have l : piece x y LogTail.L (Trivial.J x y) :=
    ⟨LogTail.int hx hy,sub_eq_iff_eq_add'.mpr (LogTail.eq hx hy)⟩
  have p := exponent hx (a := 1) (by simpa) one_ne_zero
  have c := const hx hy (Real.log (2*π))
  have h := (sub (sub (sub p (zeros hx hy T)) c) l).2
  simpa only [power,cpow_one,div_one,sub_neg_eq_add,sub_zero,Formula.side,LogTail.L] using h

lemma right (hx : 2 ≤ x) (hy : 1 < y) :
    Weighted.A x y = (x:ℂ)^(1-(y:ℂ))/(1-y) - full x y + Trivial.J x y + ZetaPV.D y := by
  obtain ⟨η,hη,hg⟩ := Squares.gap
  have v := limit hx hg (s := y) (by simpa)
  have th := ((Domination.weighted hx hy).const_mul (y:ℂ)).sub
    ((Domination.pointwise hx).mul_const ((x:ℂ)^(-(y:ℂ))))
  have tr := (v.const_add (-((x:ℂ)^(1-(y:ℂ))/(1-y)))).sub_const (Trivial.J x y)
  have eq := tendsto_nhds_unique (th.congr (finite hx hy)) tr
  rw [← Weighted.cutoff hx hy] at eq
  unfold ZetaPV.D
  linear_combination -eq

/-- Clear the pole first, then continue across 1 in the zero-free band. -/
def checkFn (x : ℝ) (s : ℂ) : ℂ :=
  ((Weighted.A x s + full x s - Trivial.J x s)*(s-1) + (x:ℂ)^(1-s) - 1) * riemannZeta₁ s +
  (s-1) * deriv riemannZeta₁ s

lemma clearPole (x : ℝ) (hy : 0 < y) (hn : y ≠ 1) :
    checkFn x y = 0 ↔
      Weighted.A x y = (x:ℂ)^(1-(y:ℂ))/(1-y) - full x y + Trivial.J x y + ZetaPV.D y := by
  have n : (y:ℂ) ≠ 1 := by exact_mod_cast hn
  have e : riemannZeta₁ =ᶠ[𝓝 (y:ℂ)] fun z => (z-1)*ζ z := by
    filter_upwards [isOpen_ne.mem_nhds n] with z hz
    rw [riemannZeta_eq_inv_sub_mul hz]
    have := sub_ne_zero.mpr hz
    field_simp
  have d : deriv riemannZeta₁ y = ζ y + ((y:ℂ)-1)*deriv ζ y := by
    rw [e.deriv_eq]
    simpa [Pi.mul_def] using (((hasDerivAt_id' (y:ℂ)).sub_const 1).mul (differentiableAt_riemannZeta n).hasDerivAt).deriv
  have z := ZetaPV.notzero hy.le
  have h := sub_ne_zero.mpr n
  have k := sub_ne_zero.mpr n.symm
  rw [checkFn,e.eq_of_nhds,d,ZetaPV.D]
  constructor
  · intro eq
    field_simp
    apply mul_left_cancel₀ h
    linear_combination -eq
  · intro eq
    rw [eq]
    field_simp
    ring

lemma weighted (hx : 2 ≤ x) (y : ℝ) (hy : 0 < y) (hn : y ≠ 1) :
    Weighted.A x y = ((x^(1-y)/(1-y) : ℝ) : ℂ) - full x y + Trivial.J x y + ZetaPV.D y := by
  obtain ⟨η,hη,hg⟩ := Squares.gap
  have cv : Convex ℝ (band η) := by
    simpa only [band,abs_lt,Set.inter_def,Set.mem_ofPred_eq] using
      (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt (-η)).inter (convex_halfSpace_im_lt η))
  have an : AnalyticOnNhd ℂ (checkFn x) (band η) := by
    intro s hs
    have xa := Weighted.analytic x s
    have fa := ZeroWave.analytic hx hg s hs
    have ja := Trivial.analytic hx s hs.1
    have wa := differentiable_riemannZeta₁.analyticAt s
    have p : AnalyticAt ℂ (fun z : ℂ => (x:ℂ)^(1-z)) s := by
      have xp := ofReal_ne_zero.mpr (by linarith : x ≠ 0)
      apply DifferentiableOn.analyticAt (s := univ) _ (univ_mem)
      exact (differentiableOn_const _ |>.sub differentiableOn_id).const_cpow (Or.inl xp)
    exact (((((xa.add fa).sub ja).mul (analyticAt_id.sub analyticAt_const)).add p).sub
      analyticAt_const |>.mul wa).add ((analyticAt_id.sub analyticAt_const).mul wa.deriv)
  have f : ∃ᶠ s in 𝓝[≠] (1:ℂ), checkFn x s = 0 := by
    have t : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa using (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact show (u:ℂ) ≠ 1 by exact_mod_cast (mem_Ioi.mp hu).ne'
    intro hf
    obtain ⟨u,hu,ne⟩ := ((show ∀ᶠ u in 𝓝[>] (1:ℝ), 1 < u from self_mem_nhdsWithin).and (t.eventually hf)).exists
    exact ne ((clearPole x (zero_lt_one.trans hu) hu.ne').mpr (right hx hu))
  have eq := an.eqOn_zero_of_preconnected_of_frequently_eq_zero cv.isPreconnected
    (by simp [band,hη] : (1:ℂ) ∈ band η) f
  rw [ofReal_div, ofReal_cpow (by linarith : 0 ≤ x),ofReal_sub,ofReal_one]
  exact (clearPole x hy hn).mp (eq (by simp [band,hy,hη] : (y:ℂ) ∈ band η))


end
end Arche.Lessons.Astra.NtExplicit1.Tail
