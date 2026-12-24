import Mathlib
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.Univalent.Defs

/- Step functions on an interval and expansions of order three at the origin, used by
Approximation, ThirdCoefficient and Equation. -/
open Set MeasureTheory Filter Metric Topology
noncomputable section
namespace Arche.Lessons.Univalent.SharedB

/-- `κ` has finitely many steps on `[a,b]`: there are points `a = s 0 ≤ s 1 ≤ ⋯ ≤ s N = b`
such that `κ` is constant on each half-open interval `(s n, s (n+1)]`. -/
def Steps (κ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ (N : ℕ) (s : ℕ → ℝ), s 0 = a ∧ s N = b ∧ (∀ n < N, s n ≤ s (n+1)) ∧
    ∀ n < N, ∃ c : ℂ, ∀ x ∈ Ioc (s n) (s (n+1)), κ x = c

/-- A continuous expression in the variable and a step function is integrable. -/
lemma Steps.integrable {κ : ℝ → ℂ} {a b : ℝ} (h : Steps κ a b) {E : Type*}
    [NormedAddCommGroup E] {G : ℝ → ℂ → E} (hG : ∀ c, Continuous fun x => G x c) :
    IntervalIntegrable (fun x => G x (κ x)) volume a b := by
  obtain ⟨N,s,rfl,rfl,mono,const⟩ := h
  apply IntervalIntegrable.trans_iterate
  intro n hn
  obtain ⟨c,hc⟩ := const n hn
  apply ((hG c).intervalIntegrable (s n) (s (n+1))).congr
  intro x hx
  rw [uIoc_of_le (mono n hn)] at hx
  simp only [hc x hx]

open Defs

variable {f : ℂ → ℂ}

/-- The expansion of order three with a holomorphic remainder. -/
lemma expand3 (d : DifferentiableOn ℂ f D) (f0 : f 0 = 0) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R D ∧
      ∀ z, f z = coeff f 1 * z + coeff f 2 * z^2 + coeff f 3 * z^3 + z^4 * R z := by
  obtain ⟨p,dp,ep,-,cp⟩ := quotient d
  obtain ⟨q,dq,eq,-,cq⟩ := quotient dp
  obtain ⟨r,dr,er,-,cr⟩ := quotient dq
  obtain ⟨R,dR,eR,-,-⟩ := quotient dr
  refine ⟨R,dR,fun z => ?_⟩
  rw [ep z,eq z,er z,eR z,f0,← coeff_zero p,← coeff_zero q,← coeff_zero r,cr,cq,cq,cp,cp,cp]
  ring

/-- Division by `z` in an expansion that holds near the origin. -/
lemma peel (d : DifferentiableOn ℂ f D) {q : ℂ → ℂ} {a : ℂ} (cq : ContinuousAt q 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), f z = a + z * q z) :
    coeff f 0 = a ∧ ∃ p, DifferentiableOn ℂ p D ∧ (∀ᶠ z in 𝓝 (0:ℂ), p z = q z) ∧
      ∀ n, coeff p n = coeff f (n+1) := by
  have f0 : f 0 = a := by simpa using h.self_of_nhds
  obtain ⟨p,dp,ep,-,cp⟩ := quotient d
  have np : ∀ᶠ z in 𝓝[≠] (0:ℂ), p z = q z := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz nz
    apply mul_left_cancel₀ (show z ≠ 0 from nz)
    rw [ep z,f0] at hz
    linear_combination hz
  have cont := (dp.differentiableAt (nhds_D zero_mem)).continuousAt
  have e0 : p 0 = q 0 := tendsto_nhds_unique (cont.tendsto.mono_left nhdsWithin_le_nhds)
    ((cq.tendsto.mono_left nhdsWithin_le_nhds).congr' (np.mono fun _ h => h.symm))
  refine ⟨(coeff_zero f).trans f0,p,dp,?_,cp⟩
  filter_upwards [eventually_nhdsWithin_iff.mp np] with z hz
  rcases eq_or_ne z 0 with rfl | nz
  · exact e0
  · exact hz nz

/-- An expansion of order three determines the first coefficients. -/
lemma coeffs_of (d : DifferentiableOn ℂ f D) {R : ℂ → ℂ} {a b c : ℂ} (cR : ContinuousAt R 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), f z = a * z + b * z^2 + c * z^3 + z^4 * R z) :
    coeff f 1 = a ∧ coeff f 2 = b ∧ coeff f 3 = c := by
  have c3 : ContinuousAt (fun z => c + z * R z) 0 := by fun_prop
  have c2 : ContinuousAt (fun z => b + z * (c + z * R z)) 0 := by fun_prop
  have c1 : ContinuousAt (fun z => a + z * (b + z * (c + z * R z))) 0 := by fun_prop
  obtain ⟨-,p,dp,ep,cp⟩ := peel d (a := 0) c1 (h.mono fun z hz => by rw [hz]; ring)
  obtain ⟨ha,q,dq,eq,cq⟩ := peel dp c2 ep
  obtain ⟨hb,r,dr,er,cr⟩ := peel dq c3 eq
  obtain ⟨hc,-⟩ := peel dr cR er
  exact ⟨by rw [← cp,ha],by rw [← cp,← cq,hb],by rw [← cp,← cq,← cr,hc]⟩

/-- The same with an error bound of order four. -/
lemma coeffs_bound (d : DifferentiableOn ℂ f D) {a b c : ℂ} {M : ℝ}
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ‖f z - (a * z + b * z^2 + c * z^3)‖ ≤ M * ‖z‖^4) :
    coeff f 1 = a ∧ coeff f 2 = b ∧ coeff f 3 = c := by
  classical
  let q := fun z : ℂ => if z = 0 then c else (f z - a*z - b*z^2) / z^3
  have cq : ContinuousAt q 0 := by
    have t : Tendsto (fun z : ℂ => M * ‖z‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun z : ℂ => M * ‖z‖ := by fun_prop
      simpa using this.tendsto 0
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [h] with z hz
    rcases eq_or_ne z 0 with rfl | nz
    · simp [q]
    · have p := norm_pos_iff.mpr nz
      have e : q z - q 0 = (f z - (a * z + b * z^2 + c * z^3)) / z^3 := by
        simp only [q,nz,ite_false,ite_true]; field_simp; ring
      rw [e,norm_div,norm_pow,div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hz
        _ = _ := by ring
  have c2 : ContinuousAt (fun z => b + z * q z) 0 := by fun_prop
  have c1 : ContinuousAt (fun z => a + z * (b + z * q z)) 0 := by fun_prop
  have f0 : f 0 = 0 := by simpa using h.self_of_nhds
  obtain ⟨-,p,dp,ep,cp⟩ := peel d (a := 0) c1 (Eventually.of_forall fun z => by
    rcases eq_or_ne z 0 with rfl | nz
    · simp [f0]
    · simp only [q,nz,ite_false]; field_simp; ring)
  obtain ⟨ha,s,ds,es,cs⟩ := peel dp c2 ep
  obtain ⟨hb,r,dr,er,cr⟩ := peel ds cq es
  refine ⟨by rw [← cp,ha],by rw [← cp,← cs,hb],?_⟩
  rw [← cp,← cs,← cr,coeff_zero,er.self_of_nhds]
  simp [q]

/-! ### The Koebe function on the real axis -/

open scoped ComplexConjugate

/-- The Koebe function of a real variable. -/
def kr (x : ℝ) : ℝ := x / (1-x)^2

lemma koebe_ofReal (x : ℝ) : koebe x = kr x := by simp [koebe,kr]

lemma kr_lt {x y : ℝ} (hx : -1 ≤ x) (h : x < y) (hy : y < 1) : kr x < kr y := by
  unfold kr
  rw [div_lt_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
  have : 0 < (y-x)*(1-x*y) := mul_pos (by linarith) (by nlinarith)
  nlinarith

lemma koebe_conj (z : ℂ) : koebe (conj z) = conj (koebe z) := by simp [koebe]

/-- The Koebe function has real values only at real points. -/
lemma koebe_real {z : ℂ} (hz : z ∈ D) (h : (koebe z).im = 0) : ((z.re : ℝ) : ℂ) = z := by
  have hz' : conj z ∈ D := by simpa using hz
  refine Complex.conj_eq_iff_re.mp (koebe_mem.inj hz' hz ?_)
  rw [koebe_conj,Complex.conj_eq_iff_im,h]

lemma koebe_deriv {z : ℂ} (hz : z ∈ D) : HasDerivAt koebe ((1 + z)/(1 - z)^3) z := by
  have n : 1 - z ≠ 0 := by simpa using den_ne (c := 1) (by simp) hz
  refine ((hasDerivAt_id' z).fun_div (((hasDerivAt_id' z).const_sub 1).fun_pow 2)
    (pow_ne_zero 2 n)).congr_deriv ?_
  field_simp
  push_cast
  ring

/-! ### Inverse functions -/

open Arche.Lessons.Conformal

/-- The derivative of the inverse function at the origin. -/
lemma inverse_deriv {h : ℂ → ℂ} (d : DifferentiableOn ℂ h D) (inj : InjOn h D) (h0 : h 0 = 0) :
    Function.invFunOn h D 0 = 0 ∧ deriv (Function.invFunOn h D) 0 * deriv h 0 = 1 := by
  obtain ⟨-,o,di⟩ := Injective.injective open_D d inj
  have li (z) (hz : z ∈ D) : Function.invFunOn h D (h z) = z := inj.leftInvOn_invFunOn hz
  have z0 : (0:ℂ) ∈ h '' D := ⟨0,zero_mem,h0⟩
  have dg := (di.differentiableAt (o.mem_nhds z0)).hasDerivAt
  have dh := (d.differentiableAt (nhds_D zero_mem)).hasDerivAt
  refine ⟨by simpa [h0] using li 0 zero_mem,?_⟩
  have c : HasDerivAt (Function.invFunOn h D ∘ h) (deriv (Function.invFunOn h D) 0 * deriv h 0) 0 :=
    HasDerivAt.comp 0 (by rw [h0]; exact dg) dh
  have ev : Function.invFunOn h D ∘ h =ᶠ[𝓝 0] id := by
    filter_upwards [nhds_D zero_mem] with z hz using li z hz
  exact c.unique ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq ev)

/-- Schwarz for `w ↦ h⁻¹(rw)`. -/
lemma schwarz_inverse {h : ℂ → ℂ} {r : ℝ} (d : DifferentiableOn ℂ h D) (inj : InjOn h D)
    (h0 : h 0 = 0) (r0 : 0 < r) (sub : ball (0:ℂ) r ⊆ h '' D) : r ≤ ‖deriv h 0‖ := by
  obtain ⟨-,o,di⟩ := Injective.injective open_D d inj
  obtain ⟨g0,one⟩ := inverse_deriv d inj h0
  let g := Function.invFunOn h D
  have mul (w) (hw : w ∈ D) : (r:ℂ)*w ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg r0.le]
    nlinarith [mem_D.mp hw]
  have dg := (di.differentiableAt (o.mem_nhds ⟨0,zero_mem,h0⟩)).hasDerivAt
  have b := (Arche.Lessons.ComplexAnalysis.Schwarz.schwarz (f := fun w => g (r*w))
    (di.comp (by fun_prop) fun w hw => sub (mul w hw))
    (fun w hw => Function.invFunOn_mem (sub (mul w hw))) (by simp [g,g0])).2.1
  have db : HasDerivAt (fun w : ℂ => g (r*w)) (deriv g 0 * r) 0 := by
    have m : HasDerivAt (fun w : ℂ => (r:ℂ)*w) r 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (r:ℂ)
    exact HasDerivAt.comp (0:ℂ) (by rw [mul_zero]; exact dg) m
  rw [db.deriv,norm_mul,Complex.norm_real,Real.norm_of_nonneg r0.le] at b
  have n1 : ‖deriv g 0‖ * ‖deriv h 0‖ = 1 := by rw [← norm_mul,one,norm_one]
  have := norm_nonneg (deriv h 0)
  nlinarith

end Arche.Lessons.Univalent.SharedB
