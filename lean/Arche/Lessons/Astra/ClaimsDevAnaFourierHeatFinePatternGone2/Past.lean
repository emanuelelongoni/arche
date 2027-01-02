import Arche.Lessons.FourierSeries.Heat

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Past
open Arche.Lessons.FourierSeries.Bessel Arche.Lessons.FourierSeries.Heat
open Real Set Filter Topology ComplexConjugate
noncomputable section

/-- A classical real-valued heat solution on the ring with continuous initial data. -/
def Reachable (f : ℝ → ℝ) :=
  ∃ u : ℝ → ℝ → ℝ, Sol u ∧ ∃ t > 0, ∀ x, u x t = f x

def PastShares (c : ℤ → ℂ) :=
  ∃ g : F, a g = c ∧ ∃ u : ℝ → ℝ → ℝ, Sol u ∧ ∃ t > 0, ∀ x : ℝ, (u x t : ℂ) = g x

lemma no_corner {f : ℝ → ℝ} (hf : ∀ x : ℝ, |x| ≤ 1/2 → f x = |x|) : ¬Reachable f := by
  rintro ⟨u,hu,t,ht,h⟩
  obtain ⟨d,hd⟩ := hu.2.2 t ht
  have he : (abs : ℝ → ℝ) =ᶠ[𝓝 0] (fun x => u x t) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact (h x |>.trans (hf x hx.le)).symm
  exact not_differentiableAt_abs_zero (((hd 0).1.congr_of_eventuallyEq he).differentiableAt)

lemma cosine : Reachable (fun x => 3 + cos (2*π*x)) := by
  let r := 2*π
  let u := fun x t : ℝ => 3 + exp (r^2*(1-t))*cos (r*x)
  refine ⟨u, ⟨by unfold u; fun_prop, ?_, ?_⟩, 1, one_pos, fun x => by simp [u,r]⟩
  · intro t _ x
    simp [u,r,mul_add,cos_add_two_pi]
  intro t _
  let d := fun x => exp (r^2*(1-t))*(-sin (r*x)*r)
  have dy (x) : HasDerivAt (fun y => r*y) r x := by simpa using (hasDerivAt_id' x).const_mul r
  refine ⟨d,fun x => ⟨(((dy x).cos.const_mul _).const_add _),
    -r^2 * exp (r^2*(1-t))*cos (r*x), ?_, ?_⟩⟩
  · refine ((((dy x).sin.neg.mul_const r).const_mul (exp (r^2*(1-t))))).congr_deriv ?_
    ring
  · refine (((((hasDerivAt_id' t).const_sub 1).const_mul (r^2)).exp.mul_const
      (cos (r*x))).const_add 3).congr_deriv ?_
    ring

lemma constant (r : ℝ) : Reachable (fun _ => r) := by
  refine ⟨fun _ _ => r,⟨by fun_prop,fun _ _ _ => rfl,?_⟩,1,one_pos,fun _ => rfl⟩
  exact fun t _ => ⟨fun _ => 0,fun x =>
    ⟨hasDerivAt_const _ _,0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩⟩

lemma slice {u : ℝ → ℝ → ℝ} (hu : Sol u) {t : ℝ} (ht : 0 ≤ t) :
    ∃ f : F, (∀ y, conj (f y) = f y) ∧ (∀ x : ℝ, (u x t : ℂ) = f x) := by
  let f := fun x => (u x t : ℂ)
  have cf : Continuous f := by
    have hc : Continuous (fun x => u x t) := hu.1.comp_continuous
      (f := fun x => (x,t)) (by fun_prop) (fun x => ⟨trivial,mem_Ici.mpr ht⟩)
    exact Complex.continuous_ofReal.comp hc
  have p : Function.Periodic f 1 := fun x => congrArg Complex.ofReal (hu.2.1 t ht x)
  have hh : Continuous (AddCircle.liftIco 1 0 f) :=
    AddCircle.liftIco_zero_continuous (by simpa using (p 0).symm) cf.continuousOn
  rw [AddCircle.liftIco_eq_periodicLift p 0] at hh
  refine ⟨⟨p.lift,hh⟩,?_,fun x => (p.lift_coe x).symm⟩
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ y => exact Complex.conj_ofReal _

lemma shares {f g : F} (hf : ∀ y, conj (f y) = f y)
    {t : ℝ} (ht : 0 < t) (h : ∀ x : ℝ, (U f x t : ℂ) = g x) :
    a g = fun n => a f n * (exp (-rate n*t) : ℂ) := by
  apply AddCircle.fourierCoeff_eq_of_hasSum
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    change HasSum _ (g (x : T))
    rw [← h x,(heat f hf).2.1 x t ht]
    simpa only [smul_eq_mul,D,e,wave,pow_zero,mul_one,mul_comm (AddCircle.fourier _ _)]
      using (series (coeff f) 0 x ht).hasSum

lemma required {c : ℤ → ℂ} (h : PastShares c) :
    ∃ t > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖c n‖ * exp (rate n*t) ≤ M := by
  obtain ⟨g,rfl,u,hu,t,ht,hg⟩ := h
  obtain ⟨f,hf,h0⟩ := slice hu (t := 0) le_rfl
  have he (x : ℝ) : (U f x t : ℂ) = g x := by
    rw [← (heat f hf).2.2.2.2.2 u hu h0 x t ht.le, hg]
  refine ⟨t,ht,‖f‖,norm_nonneg _,fun n => ?_⟩
  rw [shares hf ht he]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rw [mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]
  exact coeff f n

def geometric (n : ℤ) : ℂ := (2:ℂ)⁻¹ ^ n.natAbs

lemma no_geometric : ¬PastShares geometric := by
  intro h
  obtain ⟨t,ht,M,hM,hb⟩ := required h
  obtain ⟨n,hn⟩ := exists_nat_gt ((log 2 + M)/(4*π^2*t))
  rw [div_lt_iff₀ (by positivity)] at hn
  have hp : 0 < n := by
    by_contra! h
    have := log_pos (by norm_num : (1:ℝ) < 2)
    rw [show n = 0 by omega, Nat.cast_zero] at hn
    linarith
  have he : ‖geometric n‖ = exp (-(n*log 2)) := by
    simp [geometric,exp_neg,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  have h' := hb n
  rw [he,← exp_add,rate,Int.cast_natCast] at h'
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hm : M < -(n*log 2) + 4*π^2*(n:ℝ)^2*t := by
    nlinarith [mul_lt_mul_of_pos_left hn (show (0:ℝ) < n by linarith)]
  exact h'.not_gt (hm.trans_le (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)))

/-- Absolutely summable conjugate-symmetric coefficients give a real continuous start. -/
lemma synthesis (c : ℤ → ℂ) (hs : Summable fun n => ‖c n‖) (hc : ∀ n, conj (c n) = c (-n)) :
    ∃ f : F, a f = c ∧ ∀ y, conj (f y) = f y := by
  have h : Summable (fun n => c n • e n) := by
    apply Summable.of_norm
    simpa [e,norm_smul,AddCircle.fourier_norm] using hs
  obtain ⟨f,hf⟩ := h
  have he (x : T) : HasSum (fun n => e n x • c n) (f x) := by
    simpa only [smul_apply,smul_eq_mul,mul_comm] using hasSum_apply hf x
  refine ⟨f,AddCircle.fourierCoeff_eq_of_hasSum he,fun x => ?_⟩
  rw [← (he x).tsum_eq,Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun n => e n x • c n))
  exact tsum_congr fun n => by simp [e,smul_eq_mul,hc]

lemma gaussian : PastShares (fun n => (exp (-(n:ℝ)^2) : ℂ)) := by
  let t := 1/(8*π^2)
  have ht : 0 < t := by unfold t; positivity
  let c := fun n : ℤ => (exp (-(n:ℝ)^2/2) : ℂ)
  have eq (n : ℤ) : -rate n*t = -(n:ℝ)^2/2 := by
    unfold rate t
    field_simp
    ring
  have hs : Summable (fun n => ‖c n‖) := by
    have h := (series (c := fun _ => (1:ℂ)) (M := 1) (by simp) 0 0 ht).norm
    simpa [c,wave,eq] using h
  obtain ⟨f,hf,hr⟩ := synthesis c hs (by intro n; simp only [c, Complex.conj_ofReal, Int.cast_neg, neg_sq])
  have sol := (heat f hr).2.2.2.1
  obtain ⟨g,_,hg⟩ := slice sol ht.le
  refine ⟨g,?_,U f,sol,t,ht,hg⟩
  rw [shares hr ht hg,hf]
  funext n
  rw [eq]
  unfold c
  rw [← Complex.ofReal_mul,← exp_add]
  congr 2
  ring

lemma geometric_exists : ∃ f : F, a f = geometric ∧ ∀ y, conj (f y) = f y := by
  apply synthesis
  · rw [summable_int_iff_summable_nat_and_neg]
    have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    constructor <;> simpa [geometric] using h
  · intro n
    simp [geometric, map_ofNat]

theorem certificate :
    (∀ f : ℝ → ℝ, (∀ x : ℝ, |x| ≤ 1/2 → f x = |x|) → ¬ Reachable f) ∧
    Reachable (fun x => 3 + cos (2*π*x)) ∧
    (∀ c : ℝ, Reachable (fun _ => c)) ∧
    (∃ f : F, a f = geometric ∧ ∀ y, conj (f y) = f y) ∧
    ¬ PastShares geometric ∧
    PastShares (fun n => (exp (-(n:ℝ)^2) : ℂ)) :=
  ⟨fun _ => no_corner, cosine, constant, geometric_exists, no_geometric, gaussian⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Past
