import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.LargePowers
noncomputable section
open Finset
variable {s : Finset ℕ} {c : ℕ → ℝ}

def P (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ i ∈ s, c i * x^i
def gap (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ s, (1 - (i:ℝ)) * c i * x^i

lemma derivP (x : ℝ) : deriv (P s c) x =
    ∑ i ∈ s, c i * (i * x^(i-1) * 1) :=
  (HasDerivAt.fun_sum (u := s) (fun i _ =>
    ((hasDerivAt_id' x).fun_pow i).const_mul (c i))).deriv

lemma gap_eq (x : ℝ) : gap s c x = P s c x - x * deriv (P s c) x := by
  rw [gap, derivP, P, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring

/-- ana.asymptotics.large-powers.proof, step 1. -/
theorem radius (hz : 0 ∈ s) (h0 : 0 < c 0) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hh : ∃ j ∈ s, 2 ≤ j ∧ 0 < c j) :
    ∃! r : ℝ, 0 < r ∧ r * deriv (P s c) r = P s c r := by
  obtain ⟨j,hj,h2,hp⟩ := hh
  have hn : j ≠ 0 := by omega
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast h2
  have hjn : (1-(j:ℝ)) * c j < 0 := mul_neg_of_neg_of_pos (by linarith) hp
  have neg (i : ℕ) (hi : i ∈ s) (h : i ≠ 0) : (1-(i:ℝ))*c i ≤ 0 := by
    have H : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hc i hi)
  have strict : StrictAntiOn (gap s c) (Ici 0) := by
    intro x hx y _ hxy
    apply sum_lt_sum
    · intro i hi
      by_cases h : i = 0
      · simp [h]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy.le _) (neg i hi h)
    · exact ⟨j,hj,mul_lt_mul_of_neg_left (pow_lt_pow_left₀ hxy hx hn) hjn⟩
  have start : gap s c 0 = c 0 := by
    rw [gap, sum_eq_single_of_mem 0 hz]
    · simp
    · intro i _ h; simp [zero_pow h]
  let R := 1 + c 0 / c j
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 ≤ R := by linarith
  have finish : gap s c R ≤ 0 := by
    let u := fun i : ℕ => (1-(i:ℝ))*c i*R^i
    change ∑ i ∈ s, u i ≤ 0
    rw [← sum_erase_add _ _ hz, ← sum_erase_add _ _ (mem_erase.mpr ⟨hn,hj⟩)]
    have rest : ∑ i ∈ (s.erase 0).erase j, u i ≤ 0 := by
      apply sum_nonpos
      intro i hi
      obtain ⟨h,hi'⟩ := mem_erase.mp (mem_erase.mp hi).2
      exact mul_nonpos_of_nonpos_of_nonneg (neg i hi' h) (pow_nonneg hr0 _)
    have term : u j ≤ -c 0 := calc
      _ ≤ (1-(j:ℝ))*c j*R := mul_le_mul_of_nonpos_left
        (by simpa using pow_le_pow_right₀ hr (show 1 ≤ j by omega)) hjn.le
      _ ≤ -c j * R := mul_le_mul_of_nonneg_right (by nlinarith) hr0
      _ ≤ -c 0 := by unfold R; field_simp; nlinarith
    have uz : u 0 = c 0 := by simp [u]
    linarith
  have cont : Continuous (gap s c) := by unfold gap; fun_prop
  obtain ⟨r,hr',he⟩ := intermediate_value_Icc' hr0 cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (gap s c R) (gap s c 0) from ⟨finish,by rw [start]; exact h0.le⟩)
  have pos : 0 < r := hr'.1.lt_of_ne (by intro h; rw [← h,start] at he; linarith)
  refine ⟨r,⟨pos, (sub_eq_zero.mp ((gap_eq r).symm.trans he)).symm⟩, ?_⟩
  intro t ht
  apply strict.injOn ht.1.le pos.le
  rw [he,gap_eq,ht.2,sub_self]

def weight (s : Finset ℕ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  c i * r^i / P s c r

/-- ana.asymptotics.large-powers.proof, step 2, the weight identities at the unique radius. -/
theorem weights (hz : 0 ∈ s) (h0 : 0 < c 0) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hh : ∃ j ∈ s, 2 ≤ j ∧ 0 < c j) :
    ∃ r : ℝ, 0 < r ∧ r * deriv (P s c) r = P s c r ∧
      (∑ i ∈ s, weight s c r i) = 1 ∧
      (∑ i ∈ s, weight s c r i * ((i:ℝ)-1)) = 0 ∧
      0 < ∑ i ∈ s, weight s c r i * ((i:ℝ)-1)^2 := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := radius hz h0 hc hh
  have hp : 0 < P s c r := sum_pos' (fun i hi => mul_nonneg (hc i hi) (by positivity))
    ⟨0,hz,by simpa⟩
  refine ⟨r,hr,he,?_,?_,?_⟩
  · unfold weight
    rw [← sum_div]
    exact div_self hp.ne'
  · have H : gap s c r = 0 := by rw [gap_eq,he,sub_self]
    calc
      _ = ∑ i ∈ s, -((1-(i:ℝ))*c i*r^i) / P s c r := by
        apply sum_congr rfl
        intro i _
        unfold weight
        ring
      _ = 0 := by rw [← sum_div, sum_neg_distrib]; change -gap s c r / _ = 0; rw [H]; simp
  · apply sum_pos'
    · intro i hi
      have := hc i hi
      unfold weight
      positivity
    · exact ⟨0,hz,by simp [weight]; positivity⟩

/-- ana.asymptotics.large-powers.proof, step 2, strict decay away from the origin. -/
theorem offAxis (hz : 0 ∈ s) (h0 : 0 < c 0) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hg : (s.filter fun i => 0 < c i).gcd id = 1)
    {r θ : ℝ} (hr : 0 < r) (ht : 0 < |θ|) (ht' : |θ| ≤ π) :
    ‖(∑ i ∈ s, weight s c r i • Complex.exp (θ * Complex.I)^i) *
        Complex.exp ((-θ : ℝ) * Complex.I)‖ < 1 := by
  let z := Complex.exp (θ * Complex.I)
  have hn : z ≠ 1 := by
    have H := strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      ⟨ht.le,ht'⟩ ht
    rw [cos_abs, cos_zero] at H
    intro he
    have eq := congrArg Complex.re he
    rw [show z = _ from rfl, Complex.exp_ofReal_mul_I_re, Complex.one_re] at eq
    exact H.ne eq
  have ex : ∃ i ∈ s, 0 < c i ∧ z^i ≠ 1 := by
    by_contra! h
    have H : orderOf z ∣ (s.filter fun i => 0 < c i).gcd id :=
      dvd_gcd (fun i hi => orderOf_dvd_of_pow_eq_one
        (h i (mem_filter.mp hi).1 (mem_filter.mp hi).2))
    rw [hg] at H
    exact hn (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one H))
  obtain ⟨i,hi,hp,hne⟩ := ex
  have hP : 0 < P s c r := sum_pos' (fun j hj => mul_nonneg (hc j hj) (by positivity))
    ⟨0,hz,by simpa⟩
  have hw : ∀ j ∈ s, 0 ≤ weight s c r j := by
    intro j hj
    have := hc j hj
    unfold weight
    positivity
  have total : ∑ j ∈ s, weight s c r j = 1 := by
    unfold weight
    rw [← sum_div]
    exact div_self hP.ne'
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  apply norm_sum_lt_of_strictConvexSpace hw total hi hz
  · simpa using hne
  · unfold weight; positivity
  · unfold weight; positivity
  · intro j _
    simp [norm_pow]

def e2 (a t : ℝ) : ℂ :=
  if t = 0 then ((-(a^2/2) : ℝ) : ℂ) else
  (Complex.exp (↑a * t * Complex.I) - 1 - ↑a * t * Complex.I) / (t:ℂ)^2

lemma e2eq (a t : ℝ) :
    Complex.exp (↑a * t * Complex.I) = 1 + ↑a * t * Complex.I + t^2 * e2 a t := by
  by_cases h : t = 0
  · simp [h]
  have ht : (t:ℂ) ≠ 0 := by exact_mod_cast h
  rw [e2, ite_eq_right h]
  field_simp
  ring

lemma e2cont (a : ℝ) : ContinuousAt (e2 a) 0 := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H : Tendsto (fun t : ℝ => |t| * (|a|^3 * (4 * (6 * 3 : ℝ)⁻¹))) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.mul_const (|a|^3 * (4 * (6*3:ℝ)⁻¹))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ H
  have he : ContinuousAt (fun t : ℝ => ‖(a:ℂ) * t * Complex.I‖) 0 := by fun_prop
  filter_upwards [he.eventually (gt_mem_nhds (show ‖(a:ℂ) * (↑(0:ℝ)) * Complex.I‖ < 1 by simp))]
    with t ht
  by_cases h : t = 0
  · simp [h]
  have hb := Complex.exp_bound (x := (a:ℂ)*t*Complex.I) (le_of_lt ht) (n := 3) (by decide)
  have heq : e2 a t - e2 a 0 =
      (Complex.exp ((a:ℂ)*t*Complex.I) - ∑ i ∈ range 3,
        ((a:ℂ)*t*Complex.I)^i / i.factorial) / (t:ℂ)^2 := by
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast h
    rw [e2,e2,ite_eq_right h,ite_eq_left rfl]
    norm_num [sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    field_simp
    ring
  rw [heq, norm_div, norm_pow, Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans
  norm_num [norm_mul, Nat.factorial, Real.norm_eq_abs]
  rw [← sq_abs t]
  field_simp
  ring_nf
  exact le_rfl

lemma envelope {χ B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hc : Continuous χ)
    (ht : ContinuousAt B 0) (hb : B 0 = ↑(-a))
    (he : ∀ t : ℝ, χ t = 1 + (t:ℂ)^2 * B t)
    (ho : ∀ t : ℝ, 0 < |t| → |t| ≤ π → ‖χ t‖ < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t : ℝ, |t| ≤ π → ‖χ t‖ ≤ exp (-γ*t^2) := by
  have h1 : ContinuousAt (fun t : ℝ => 1 - a*t^2) 0 := by fun_prop
  have h2 : ContinuousAt (fun t => ‖B t - B 0‖) 0 := (ht.sub continuousAt_const).norm
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp
    ((h1.eventually (lt_mem_nhds (show (0:ℝ) < 1 - a*0^2 by simp))).and
      (h2.eventually (gt_mem_nhds (show ‖B 0 - B 0‖ < a/2 by simpa))))
  let S := Set.Icc (-π) π ∩ {t : ℝ | min d π ≤ |t|}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨z,hz,hmax⟩ := hs.exists_isMaxOn
    ⟨π,⟨⟨by linarith [pi_pos],le_rfl⟩,by simp [abs_of_pos pi_pos]⟩⟩ hc.norm.continuousOn
  have hz' := ho z ((lt_min hd pi_pos).trans_le hz.2) (abs_le.mpr hz.1)
  let γ := min (a/2) ((1-‖χ z‖)/π^2)
  have hg : 0 < γ := lt_min (by positivity) (by have := pi_pos; exact div_pos (by linarith) (by positivity))
  refine ⟨γ,hg,fun t ht' => ?_⟩
  apply le_trans _ (add_one_le_exp _)
  by_cases h : |t| < d
  · obtain ⟨p,q⟩ := H (y := t) (by simpa [Real.dist_eq] using h)
    rw [show χ t = ((1-a*t^2:ℝ):ℂ) + (t:ℂ)^2 * (B t - B 0) by rw [he,hb]; push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg p.le,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    have hγ : γ ≤ a/2 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left (q.le.trans (show a/2 ≤ a-γ by linarith)) (sq_nonneg t)]
  · have Ht : ‖χ t‖ ≤ ‖χ z‖ := hmax ⟨abs_le.mp ht', (min_le_left _ _).trans (le_of_not_gt h)⟩
    have Hγ := (le_div_iff₀ (sq_pos_of_pos pi_pos)).mp
      (show γ ≤ (1-‖χ z‖)/π^2 from min_le_right _ _)
    have hsq : t^2 ≤ π^2 := by nlinarith [sq_abs t,abs_nonneg t]
    nlinarith [mul_le_mul_of_nonneg_left hsq hg.le]

lemma circleLimit {χ B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hc : Continuous χ)
    (ht : ContinuousAt B 0) (hb : B 0 = ↑(-a))
    (he : ∀ t : ℝ, χ t = 1 + (t:ℂ)^2 * B t)
    (ho : ∀ t : ℝ, 0 < |t| → |t| ≤ π → ‖χ t‖ < 1) :
    Tendsto (fun n : ℕ => (↑(√n):ℂ) * ∫ t in Set.Icc (-π) π, χ t ^ n)
      atTop (𝓝 (↑(√(π/a)):ℂ)) := by
  obtain ⟨γ,hg,h⟩ := envelope ha hc ht hb he ho
  let S := Set.Icc (-π) π
  let F := fun (n : ℕ) (u : ℝ) => S.indicator (fun t => χ t ^ n) (u/√n)
  have changeVar (n : ℕ) : (∫ u, F n u) = (↑(√n):ℂ) * ∫ t in S, χ t ^ n := by
    have H := Measure.integral_comp_mul_left (S.indicator (fun t => χ t ^ n)) (√n)⁻¹
    simp only [inv_inv, abs_of_nonneg (sqrt_nonneg _), Complex.real_smul, inv_mul_eq_div] at H
    rw [integral_indicator measurableSet_Icc] at H
    exact H
  change Tendsto (fun n : ℕ => (↑(√n):ℂ) * ∫ t in S, χ t ^ n) _ _
  simp_rw [← changeVar]
  rw [← integral_gaussian a, ← integral_complex_ofReal]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => exp (-γ*u^2))
  · filter_upwards with n
    exact (((hc.pow n).measurable.indicator measurableSet_Icc).comp
      (by fun_prop : Measurable (fun u : ℝ => u/√n))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply Eventually.of_forall
    intro u
    by_cases H : u/√n ∈ S
    · simp only [F, indicator_of_mem H, norm_pow]
      apply (pow_le_pow_left₀ (norm_nonneg _) (h _ (abs_le.mpr H)) n).trans
      rw [← exp_natCast_mul, div_pow, sq_sqrt (by positivity)]
      exact le_of_eq (by congr 1; field_simp)
    · simp [F, H, (exp_pos _).le]
  · exact integrable_exp_neg_mul_sq hg
  · apply Eventually.of_forall
    intro u
    have hu : Tendsto (fun n : ℕ => u/√n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hv := (ht.tendsto.comp hu).const_mul ((u:ℂ)^2)
    rw [hb] at hv
    have H : Tendsto (fun n : ℕ => (n:ℂ)*(χ (u/√n) - 1)) atTop (𝓝 (↑(-a*u^2 : ℝ) : ℂ)) := by
      convert hv.congr' _ using 2
      · push_cast; ring
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Function.comp_def,he,add_sub_cancel_left,Complex.ofReal_div, div_pow,
        ← Complex.ofReal_pow, sq_sqrt (Nat.cast_nonneg n),Complex.ofReal_natCast]
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [Complex.ofReal_exp]
    apply (Complex.tendsto_one_add_pow_exp_of_tendsto H).congr'
    filter_upwards [hu.eventually (Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with n hn
    simp [F,S,hn]
def phase (t : ℝ) := Complex.exp (↑t * Complex.I)
lemma orth (i n : ℕ) :
    (∫ t in Set.Icc (-π) π, phase t ^ i * phase (-t)^n) =
    if i = n then 2*(π:ℂ) else 0 := by
  let k := (i:ℤ) - n
  have eq (t : ℝ) : phase t ^ i * phase (-t)^n = Complex.exp ((k:ℂ)*Complex.I*t) := by
    unfold phase k
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [eq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  by_cases h : i = n
  · subst i; simp [k,intervalIntegral.integral_const,Complex.real_smul]; ring
  · have hk : k ≠ 0 := by unfold k; omega
    rw [ite_eq_right h, integral_exp_mul_complex (by exact mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero)]
    have he := Complex.exp_int_mul_two_pi_mul_I k
    rw [show (k:ℂ)*Complex.I*π = (k:ℂ)*(2*π*Complex.I) + (k:ℂ)*Complex.I*↑(-π:ℝ) by
      push_cast; ring,Complex.exp_add,he]
    ring

lemma fourier (p : Polynomial ℂ) (r : ℝ) (n : ℕ) :
    (∫ t in Set.Icc (-π) π, p.eval (r * phase t) * phase (-t)^n) =
    2 * (π:ℂ) * p.coeff n * (r:ℂ)^n := by
  have cont (q : Polynomial ℂ) : IntegrableOn
      (fun t => q.eval (r*phase t) * phase (-t)^n) (Set.Icc (-π) π) := by
    apply ContinuousOn.integrableOn_Icc
    unfold phase
    fun_prop
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, add_mul]
    rw [integral_add (cont p) (cont q),hp,hq,Polynomial.coeff_add]
    ring
  | monomial i b =>
    simp_rw [Polynomial.eval_monomial, mul_pow, ← mul_assoc b, mul_assoc (b * (r:ℂ)^i)]
    rw [integral_const_mul, orth, Polynomial.coeff_monomial]
    split_ifs with h
    · subst i; simp; ring
    · simp [Ne.symm h]

lemma variance {r : ℝ} (_hr : 0 < r)
    (he : ∑ i ∈ s, weight s c r i * ((i:ℝ)-1) = 0) :
    (∑ i ∈ s, weight s c r i * ((i:ℝ)-1)^2) =
      r^2 * deriv (deriv (P s c)) r / P s c r := by
  have hd : deriv (deriv (P s c)) r =
      ∑ i ∈ s, c i * (i * (↑(i-1:ℕ) * r^(i-1-1) * 1) * 1) := by
    rw [show deriv (P s c) = _ from funext (derivP (s := s) (c := c))]
    exact (HasDerivAt.fun_sum (u := s) (fun i _ =>
      ((((hasDerivAt_id' r).fun_pow (i-1)).const_mul (i:ℝ)).mul_const 1).const_mul (c i))).deriv
  rw [hd, mul_sum, Finset.sum_div]
  nth_rw 1 [← add_zero (∑ i ∈ s, weight s c r i * ((i:ℝ)-1)^2), ← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold weight
  cases i with
  | zero => norm_num
  | succ i =>
    cases i with
    | zero => norm_num
    | succ i =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring

def poly (s : Finset ℕ) (c : ℕ → ℝ) : Polynomial ℂ :=
  ∑ i ∈ s, Polynomial.monomial i (c i : ℂ)

def chi (s : Finset ℕ) (c : ℕ → ℝ) (r t : ℝ) :=
  (∑ i ∈ s, weight s c r i • phase t ^ i) * phase (-t)

lemma phaseEq (t : ℝ) (i : ℕ) : phase t ^ i * phase (-t) =
    Complex.exp (↑((i:ℝ)-1) * t * Complex.I) := by
  unfold phase
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring
lemma chiLimit {r : ℝ} (hz : 0 ∈ s) (h0 : 0 < c 0) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hg : (s.filter fun i => 0 < c i).gcd id = 1) (hr : 0 < r)
    (hw : ∑ i ∈ s, weight s c r i = 1)
    (he : ∑ i ∈ s, weight s c r i * ((i:ℝ)-1) = 0)
    (hv : 0 < ∑ i ∈ s, weight s c r i * ((i:ℝ)-1)^2) :
    Tendsto (fun n : ℕ => (↑(√n):ℂ) * ∫ t in Set.Icc (-π) π, chi s c r t ^ n)
      atTop (𝓝 (↑(√(π/((∑ i ∈ s, weight s c r i * ((i:ℝ)-1)^2)/2))):ℂ)) := by
  let B := fun t => ∑ i ∈ s, (weight s c r i : ℂ) * e2 ((i:ℝ)-1) t
  apply circleLimit (B := B) (by positivity)
  · unfold chi phase; fun_prop
  · unfold ContinuousAt B
    apply tendsto_finsetSum
    intro i _
    exact (e2cont _).tendsto.const_mul _
  · unfold B
    simp only [e2]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  · intro t
    have H1 : ∑ i ∈ s, (weight s c r i : ℂ) = 1 := by exact_mod_cast hw
    have H2 : ∑ i ∈ s, (weight s c r i : ℂ) * ((i:ℂ)-1) = 0 := by exact_mod_cast he
    unfold chi B
    rw [sum_mul]
    calc
      _ = ∑ i ∈ s, ((weight s c r i : ℂ) + weight s c r i * ((i:ℂ)-1) * (t * Complex.I)
          + (t:ℂ)^2 * (weight s c r i * e2 ((i:ℝ)-1) t)) := by
        apply sum_congr rfl
        intro i _
        rw [Complex.real_smul, mul_assoc, phaseEq, e2eq]
        push_cast
        ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,H1,H2]; ring
  · intro t ht ht'
    exact offAxis hz h0 hc hg hr ht ht'

lemma circleCoeff {r : ℝ} (hp : 0 < P s c r) (n : ℕ) :
    (P s c r : ℂ)^n * (∫ t in Set.Icc (-π) π, chi s c r t ^ n) =
      2 * (π:ℂ) * ((poly s c)^n).coeff n * (r:ℂ)^n := by
  rw [← fourier, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [← mul_pow, Polynomial.eval_pow]
  congr 1
  unfold chi
  rw [← mul_assoc]
  congr 1
  rw [mul_sum,poly,Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial,Complex.real_smul,weight,mul_pow]
  push_cast
  have hn : (P s c r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

def V (s : Finset ℕ) (c : ℕ → ℝ) (r : ℝ) :=
  r^2 * deriv (deriv (P s c)) r / P s c r

/-- ana.asymptotics.large-powers.proof, unique saddle radius and coefficient equivalent. -/
theorem largePowers (hz : 0 ∈ s) (h0 : 0 < c 0) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hh : ∃ j ∈ s, 2 ≤ j ∧ 0 < c j) (hg : (s.filter fun i => 0 < c i).gcd id = 1) :
    ∃! r : ℝ, (0 < r ∧ r * deriv (P s c) r = P s c r) ∧
      0 < V s c r ∧ Tendsto (fun n : ℕ => ((poly s c)^n).coeff n /
        (↑((1/√(2*π*V s c r*n)) * (P s c r/r)^n : ℝ) : ℂ)) atTop (𝓝 1) := by
  obtain ⟨r,hr,he,hw,hm,hv⟩ := weights hz h0 hc hh
  have hp : 0 < P s c r := sum_pos' (fun i hi => mul_nonneg (hc i hi) (by positivity))
    ⟨0,hz,by simpa⟩
  have H := chiLimit hz h0 hc hg hr hw hm hv
  have eq : (∑ i ∈ s, weight s c r i * ((i:ℝ)-1)^2) = V s c r := variance hr hm
  rw [eq] at hv H
  refine ⟨r,⟨⟨hr,he⟩,hv,?_⟩,fun t h => (radius hz h0 hc hh).unique h.1 ⟨hr,he⟩⟩
  let v := V s c r
  have hv' : 0 < v := hv
  have norm : √(π/(v/2)) * √(2*π*v) = 2*π := by
    rw [← sqrt_mul (by positivity),show π/(v/2)*(2*π*v) = (2*π)^2 by field_simp,
      sqrt_sq (by positivity)]
  have h := (H.mul_const (↑(√(2*π*v)):ℂ)).div_const (2*(π:ℂ))
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  rw [← Complex.ofReal_mul, norm, Complex.ofReal_mul, Complex.ofReal_ofNat,
    div_self (mul_ne_zero (by norm_num) hpi)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc' := circleCoeff hp n
  have hP : (P s c r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hR : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn' : (↑(√n):ℂ) ≠ 0 := by exact_mod_cast (show √(n:ℝ) ≠ 0 by positivity)
  have hv'' : (↑(√(2*π*V s c r)):ℂ) ≠ 0 := by exact_mod_cast (show √(2*π*V s c r) ≠ 0 by positivity)
  unfold v
  rw [sqrt_mul (show 0 ≤ 2*π*V s c r by positivity)]
  push_cast
  rw [mul_comm, ← eq_div_iff (pow_ne_zero n hP)] at hc'
  rw [hc', div_pow (P s c r : ℂ) (r:ℂ)]
  field_simp
end
end Arche.Lessons.Asymptotics.LargePowers
