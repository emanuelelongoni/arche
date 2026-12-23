import Mathlib
import Arche.Lessons.LimitTheorems.Weak

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.CltReplacement

open scoped Real NNReal
open Finset
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def rest (n : ℕ) (x : ℝ) := min (x^2) (|x|^3 / √n)
lemma rest_bounds (n : ℕ) (x : ℝ) : 0 ≤ rest n x ∧ rest n x ≤ x^2 :=
  ⟨le_min (by positivity) (by positivity), min_le_left _ _⟩

omit [IsProbabilityMeasure P] in
lemma vanish {X : Ω → ℝ} (m : Measurable X) (i : Integrable (fun ω => X ω ^ 2) P) :
    Tendsto (fun n => ∫ ω, rest n (X ω) ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := P)]
  apply tendsto_integral_of_dominated_convergence (fun ω => X ω ^ 2)
  · intro n; unfold rest; fun_prop
  · exact i
  · exact fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (rest_bounds _ _).1]; exact (rest_bounds _ _).2
  · exact Eventually.of_forall fun ω => squeeze_zero (fun _ => (rest_bounds _ _).1)
      (fun _ => min_le_right _ _) (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

lemma taylor {g : ℝ → ℝ} (h : ContDiff ℝ 3 g) {c : ℝ}
    (h2 : ∀ x, ‖iteratedDeriv 2 g x‖ ≤ c) (h3 : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ c)
    (u v : ℝ) :
    |g (u+v) - (g u + deriv g u * v + iteratedDeriv 2 g u * v^2/2)| ≤
      c * min (v^2) (|v|^3) := by
  by_cases z : v = 0
  · simp [z]
  have ne : u ≠ u+v := by exact fun e => z (by linarith)
  have cp := (norm_nonneg _).trans (h2 u)
  have D (k : ℕ) (hk : k ≤ 3) : iteratedDerivWithin k g (uIcc u (u+v)) u =
      iteratedDeriv k g u := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne)
        (h.contDiffAt.of_le (by exact_mod_cast hk)) left_mem_uIcc
  obtain ⟨x,_,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ne
    (h.of_le (by norm_num : (1:WithTop ℕ∞)+1 ≤ 3)).contDiffOn
  obtain ⟨y,_,f⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) ne
    (h.of_le (by norm_num : (2:WithTop ℕ∞)+1 ≤ 3)).contDiffOn
  norm_num [taylorWithinEval_succ,taylor_within_zero_eval,D 1 (by decide),D 2 (by decide),
    Nat.factorial,smul_eq_mul] at e f
  rw [mul_min_of_nonneg _ _ cp]
  apply le_min
  · rw [show g (u+v) - (g u + deriv g u * v + iteratedDeriv 2 g u * v^2/2) =
        (iteratedDeriv 2 g x - iteratedDeriv 2 g u)*v^2/2 by linarith,
      abs_div,abs_mul,abs_pow,sq_abs]
    have b := (abs_sub _ _).trans (add_le_add (h2 x) (h2 u))
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg v)]
  · rw [show g (u+v) - (g u + deriv g u * v + iteratedDeriv 2 g u * v^2/2) =
        iteratedDeriv 3 g y * v^3/6 by linarith,abs_div,abs_mul,abs_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (show |iteratedDeriv 3 g y| ≤ c from h3 y)
      (pow_nonneg (abs_nonneg v) 3),mul_nonneg cp (pow_nonneg (abs_nonneg v) 3)]

lemma scaled {n : ℕ} (hn : 0 < n) (x : ℝ) :
    min ((x/√n)^2) (|x/√n|^3) = rest n x / n := by
  unfold rest
  rw [← min_div_div_right (by positivity : (0:ℝ) ≤ n),div_pow,Real.sq_sqrt (by positivity),
    abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,pow_succ (√n) 2,
    Real.sq_sqrt (by positivity),div_div, mul_comm (n:ℝ) (√n)]

lemma exchange {g : ℝ → ℝ} (hg : Weak.Smooth g) {c : ℝ}
    (h2 : ∀ x, ‖iteratedDeriv 2 g x‖ ≤ c) (h3 : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ c)
    {U X : Ω → ℝ} (mu : Measurable U) (mx : Measurable X) (ind : IndepFun U X P)
    (zero : P[X] = 0) (one : P[X^2] = 1) {n : ℕ} (hn : 0 < n) :
    |(∫ ω, g (U ω + X ω / √n) ∂P) -
      ((∫ ω, g (U ω) ∂P) + (∫ ω, iteratedDeriv 2 g (U ω) ∂P)/(2*n))| ≤
      c * (∫ ω, rest n (X ω) ∂P) / n := by
  obtain ⟨B,hB⟩ := hg.2 0 (by decide)
  obtain ⟨A,hA⟩ := hg.2 1 (by decide)
  simp only [iteratedDeriv_zero] at hB
  simp only [iteratedDeriv_one] at hA
  have mg := hg.1.continuous
  have md := hg.1.continuous_iteratedDeriv 1 (by norm_num)
  simp only [iteratedDeriv_one] at md
  have me := hg.1.continuous_iteratedDeriv 2 (by norm_num)
  have ix2 : Integrable (fun ω => X ω ^ 2) P := by
    by_contra h
    exact one_ne_zero (one.symm.trans (integral_undef h))
  have ix := memLp_one_iff_integrable.mp (((memLp_two_iff_integrable_sq
    mx.aestronglyMeasurable).mpr ix2).mono_exponent (by simp))
  have i0 : Integrable (fun ω => g (U ω)) P :=
    Integrable.of_bound (by fun_prop) B (Eventually.of_forall fun _ => hB _)
  have ig : Integrable (fun ω => g (U ω + X ω / √n)) P :=
    Integrable.of_bound (by fun_prop) B (Eventually.of_forall fun _ => hB _)
  have i1 : Integrable (fun ω => deriv g (U ω) * X ω) P :=
    ix.bdd_mul (by fun_prop) (Eventually.of_forall fun _ => hA _)
  have i2 : Integrable (fun ω => iteratedDeriv 2 g (U ω) * X ω ^ 2) P :=
    ix2.bdd_mul (by fun_prop) (Eventually.of_forall fun _ => h2 _)
  have first : (∫ ω, deriv g (U ω)*X ω ∂P) = 0 := by
    have e := (ind.comp md.measurable measurable_id).integral_fun_mul_eq_mul_integral
      (by fun_prop) (by fun_prop)
    simpa [Function.comp_def,zero] using e
  have second : (∫ ω, iteratedDeriv 2 g (U ω)*X ω^2 ∂P) =
      ∫ ω, iteratedDeriv 2 g (U ω) ∂P := by
    have e := (ind.comp me.measurable (show Measurable (fun x : ℝ => x^2) by fun_prop)
      ).integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
    simpa [Function.comp_def,show (∫ ω, X ω^2 ∂P) = 1 from one] using e
  let T (ω : Ω) := g (U ω) + deriv g (U ω)*X ω/√n + iteratedDeriv 2 g (U ω)*X ω^2/(2*n)
  have it : Integrable T P := (i0.add (i1.div_const _)).add (i2.div_const _)
  have et : (∫ ω, T ω ∂P) = (∫ ω, g (U ω) ∂P) +
      (∫ ω, iteratedDeriv 2 g (U ω) ∂P)/(2*n) := by
    unfold T
    erw [integral_add (i0.add (i1.div_const _)) (i2.div_const _),
      integral_add i0 (i1.div_const _),integral_div,integral_div,first,second]
    simp
  have ir : Integrable (fun ω => rest n (X ω)) P := by
    apply ix2.mono' (by unfold rest; fun_prop)
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (rest_bounds _ _).1]
    exact (rest_bounds _ _).2
  rw [← et,← integral_sub ig it,← Real.norm_eq_abs,← integral_const_mul,← integral_div]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (ig.sub it).norm
    ((ir.const_mul c).div_const _) ?_)
  intro ω
  change ‖g (U ω + X ω / √n) - T ω‖ ≤ _
  rw [Real.norm_eq_abs]
  have h := taylor hg.1 h2 h3 (U ω) (X ω / √n)
  rw [scaled hn,div_pow,Real.sq_sqrt (by positivity)] at h
  unfold T
  convert h using 1 <;> ring_nf

def avg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := (∑ i ∈ range n, X i ω)/√n

omit [IsProbabilityMeasure P] in
lemma normalSum {Z : ℕ → Ω → ℝ} (m : ∀ i, Measurable (Z i))
    (h : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (ind : iIndepFun Z P)
    {n : ℕ} (hn : 0 < n) : HasLaw (avg Z n) (gaussianReal 0 1) P := by
  have law (k : ℕ) : HasLaw (∑ i ∈ range (k+1), Z i) (gaussianReal 0 (k+1)) P := by
    induction k with
    | zero => simpa using h 0
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ]
      refine ⟨by fun_prop,?_⟩
      simpa using gaussianReal_add_gaussianReal_of_indepFun
        (ind.indepFun_finsetSum_of_notMem m (by simp)) ih (h (k+1))
  have base : HasLaw (∑ i ∈ range n, Z i) (gaussianReal 0 n) P := by
    cases n with
    | zero => omega
    | succ k => simpa using law k
  have e : (NNReal.mk ((√n)^2) (sq_nonneg _)) = n := by
    ext; simp [Real.sq_sqrt]
  unfold avg
  simpa [Finset.sum_apply,e,div_self (by positivity : (n:ℝ≥0) ≠ 0)] using
    gaussianReal_div_const base (√n)

lemma compare {X Z : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (mixed : ∀ k : ℕ, iIndepFun (fun i => if i < k then X i else Z i) P)
    (zero : P[X 0] = 0) (one : P[X 0 ^ 2] = 1)
    (g : ℝ → ℝ) (hg : Weak.Smooth g) :
    Tendsto (fun n => ∫ ω, g (avg X n ω) ∂P) atTop (𝓝 (∫ x, g x ∂gaussianReal 0 1)) := by
  obtain ⟨a,ha⟩ := hg.2 2 (by decide)
  obtain ⟨b,hb⟩ := hg.2 3 (by decide)
  let c := max a b
  have h2 (x) : ‖iteratedDeriv 2 g x‖ ≤ c := (ha x).trans (le_max_left _ _)
  have h3 (x) : ‖iteratedDeriv 3 g x‖ ≤ c := (hb x).trans (le_max_right _ _)
  have z0 (i) : P[Z i] = 0 := (hz i).integral_eq.trans integral_id_gaussianReal
  have z1 (i) : P[Z i ^ 2] = 1 := by
    have e := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at e
    simp only [id_eq,integral_id_gaussianReal] at e
    simp only [Pi.pow_apply]
    simpa [Function.comp_def] using ((hz i).integral_comp (f := fun x => x^2) (by fun_prop)).trans (show (∫ x, x^2 ∂gaussianReal 0 1) = 1 by simpa using e)
  have v (Y : Ω → ℝ) (m : Measurable Y) (o : P[Y^2] = 1) :=
    vanish (P := P) m (by by_contra h; exact one_ne_zero (o.symm.trans (integral_undef h)))
  have l := ((v _ (mx 0) one).add (v _ (mz 0) (z1 0))).const_mul c
  rw [zero_add,mul_zero] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [eventually_gt_atTop 0] with n hn
  let Y (k i : ℕ) := if i < k then X i else Z i
  have my (k i) : Measurable (Y k i) := by unfold Y; split <;> first | apply mx | apply mz
  let W (k) := ∫ ω, g (avg (Y k) n ω) ∂P
  let r (F : Ω → ℝ) := ∫ ω, rest n (F ω) ∂P
  let e := c * (r (X 0) + r (Z 0))
  have step (k : ℕ) (hk : k < n) : |W (k+1) - W k| ≤ e/n := by
    let s := (range n).erase k
    let U (ω : Ω) := (∑ i ∈ s, Y k i ω)/√n
    have mu : Measurable U := by unfold U; fun_prop
    let A := (∫ ω, g (U ω) ∂P) + (∫ ω, iteratedDeriv 2 g (U ω) ∂P)/(2*n)
    have aux (j : ℕ) (hj : j = k ∨ j = k+1) (zero' : P[Y j k] = 0)
        (one' : P[Y j k ^ 2] = 1) : |W j - A| ≤ c * r (Y j k)/n := by
      have eq : U = (fun x : ℝ => x / √n) ∘ (∑ i ∈ s, Y j i) := by
        funext ω
        simp only [U,Function.comp_apply,Finset.sum_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have ne := (mem_erase.mp hi).1
        unfold Y; split_ifs <;> first | rfl | omega
      have indep : IndepFun U (Y j k) P := by
        rw [eq]
        exact ((mixed j).indepFun_finsetSum_of_notMem (my j) (s := s)
          (by simp [s])).comp (by fun_prop) measurable_id
      have sum (ω) : avg (Y j) n ω = U ω + Y j k ω / √n := by
        rw [eq]
        simp only [avg,Function.comp_apply,Finset.sum_apply,← add_div,s]
        rw [sum_erase_add _ _ (mem_range.mpr hk)]
      unfold W
      simp_rw [sum]
      exact exchange hg h2 h3 mu (my j k) indep zero' one' hn
    have x1 : P[X k ^ 2] = 1 := by
      simpa [Function.comp_def,Pi.pow_apply] using ((same k).comp (u := fun x => x^2) (by fun_prop)).integral_eq.trans (show (∫ ω, X 0 ω ^ 2 ∂P) = 1 from one)
    have ex : Y (k+1) k = X k := by simp [Y]
    have ez : Y k k = Z k := by simp [Y]
    have p := aux (k+1) (.inr rfl) (by rw [ex,(same k).integral_eq,zero]) (by rw [ex,x1])
    have q := aux k (.inl rfl) (by rw [ez,z0]) (by rw [ez,z1])
    have er (F G : Ω → ℝ) (h : IdentDistrib F G P P) : r F = r G :=
      (h.comp (u := rest n) (by unfold rest; fun_prop)).integral_eq
    rw [ex,er _ _ (same k)] at p
    rw [ez,er _ _ ((hz k).identDistrib (hz 0))] at q
    unfold e
    rw [mul_add,add_div]
    exact (abs_sub_le _ A _).trans (add_le_add p (by rw [abs_sub_comm]; exact q))
  have total (k : ℕ) (hk : k ≤ n) : |W k - W 0| ≤ k*(e/n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*_)]
      exact (abs_sub_le _ (W k) _).trans (add_le_add (step k hk) (ih (by omega)))
  have endX : avg (Y n) n = avg X n := by
    funext ω; unfold avg; congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [Y,mem_range.mp hi]
  have endZ : Y 0 = Z := by funext i; simp [Y]
  have nz := normalSum mz hz (by simpa [Y] using mixed 0) hn
  have goal := total n le_rfl
  unfold W at goal
  rw [endX,endZ,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)] at goal
  rw [Real.norm_eq_abs,← nz.integral_comp hg.1.continuous.aestronglyMeasurable]
  exact goal

lemma limitTests {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    (zero : P[X 0] = 0) (one : P[X 0 ^ 2] = 1) :
    Weak.Tests (fun n => P.map (avg X n)) (gaussianReal 0 1) Weak.Smooth := by
  let ρ := P.map (X 0)
  have pr : IsProbabilityMeasure ρ := ⟨by unfold ρ; rw [Measure.map_apply (m 0) MeasurableSet.univ]; simp⟩
  obtain ⟨D,d,Q,V,mv,hv,iv,pq⟩ := exists_iid ℕ (ρ.prod (gaussianReal 0 1))
  let Y (i : ℕ) (ω : D) := (V i ω).1
  let Z (i : ℕ) (ω : D) := (V i ω).2
  have my (i) : Measurable (Y i) := (mv i).fst
  have mz (i) : Measurable (Z i) := (mv i).snd
  have hy (i) : HasLaw (Y i) ρ Q := measurePreserving_fst.hasLaw.comp (hv i)
  have hz (i) : HasLaw (Z i) (gaussianReal 0 1) Q := measurePreserving_snd.hasLaw.comp (hv i)
  have mix (k : ℕ) : iIndepFun (fun i => if i < k then Y i else Z i) Q := by
    let f (i : ℕ) := if i < k then Prod.fst (α := ℝ) (β := ℝ) else Prod.snd
    have e : (fun i => if i < k then Y i else Z i) = (fun i => f i ∘ V i) := by
      funext i; unfold f; split <;> rfl
    rw [e]
    exact iv.comp f (by intro i; unfold f; split <;> fun_prop)
  have id0 := (hy 0).identDistrib (hasLaw_map (P := P) (m 0).aemeasurable)
  have idY (i) := (hy i).identDistrib (hy 0)
  have joint := IdentDistrib.pi (E := fun _ : ℕ => ℝ)
    (fun i => ((idY i).trans id0).trans (same i).symm)
    (show iIndepFun Y Q from iv.comp (fun _ => Prod.fst) (by fun_prop)) ind
  have sq : Q[Y 0 ^ 2] = 1 := by
    simpa [Pi.pow_apply,Function.comp_def] using
      (id0.comp (u := fun x => x^2) (by fun_prop)).integral_eq.trans
        (show (∫ ω, X 0 ω ^ 2 ∂P) = 1 from one)
  intro g hg _
  have mg := hg.1.continuous
  apply (compare my mz idY hz mix (id0.integral_eq.trans zero) sq g hg).congr'
  filter_upwards with n
  rw [integral_map (by unfold avg; fun_prop) mg.aestronglyMeasurable]
  exact (joint.comp (u := fun f => g ((∑ i ∈ range n, f i)/√n)) (by fun_prop)).integral_eq

lemma normalContinuous (t : ℝ) : ContinuousAt (cdf (gaussianReal 0 1)) t := by
  let G := gaussianReal 0 1
  have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have e : ⇑(cdf G) = fun a => ∫ x, (Set.Iic a).indicator (1 : ℝ → ℝ) x ∂G := by
    funext a
    rw [cdf_eq_real,integral_indicator_one measurableSet_Iic]
  change ContinuousAt (cdf G) t
  rw [e]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ => ((integrable_const (1:ℝ)).indicator
      measurableSet_Iic).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simp only [indicator]; split <;> simp
  · exact integrable_const _
  · filter_upwards [show ∀ᵐ x ∂G, x ≠ t by simp [ae_iff]] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [lt_mem_nhds h] with y hy; simp [h.le,hy.le]
    · filter_upwards [gt_mem_nhds h] with y hy; simp [not_le.mpr h,not_le.mpr hy]

def S (X : ℕ → Ω → ℝ) (m s : ℝ) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range n, X i ω - n*m) / (s*√n)

/-- prob.limits.clt.proof-by-replacement. Exchange terms and use smooth tests. -/
theorem clt {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2) :
    Weak.CdfConv (fun n => P.map (S X m s n)) (gaussianReal 0 1) ∧
    ∀ a b : ℝ, a < b → Tendsto (fun n => P.real {ω | a < S X m s n ω ∧ S X m s n ω ≤ b})
      atTop (𝓝 (∫ x in Ioc a b, gaussianPDFReal 0 1 x)) := by
  let Y (i : ℕ) (ω : Ω) := (X i ω - m)/s
  have my (i : ℕ) : Measurable (Y i) := by unfold Y; fun_prop
  have iv : Integrable (fun ω => (X 0 ω - m)^2) P := by
    by_contra hn
    rw [integral_undef hn] at variance
    exact (sq_pos_of_pos hs).ne variance
  have ix : Integrable (X 0) P := by
    have i := (memLp_two_iff_integrable_sq (f := fun ω => X 0 ω - m)
      (by fun_prop)).mpr iv
    have j : Integrable (fun ω => X 0 ω - m + m) P := (memLp_one_iff_integrable.mp (i.mono_exponent (by simp))).add
      (integrable_const m)
    simpa using j
  have zero : P[Y 0] = 0 := by
    unfold Y
    rw [integral_div,integral_sub ix (integrable_const _),mean]; simp
  have one : P[Y 0 ^ 2] = 1 := by
    simp only [Y,Pi.pow_apply,div_pow]
    rw [integral_div,variance,div_self (by positivity)]
  have tests := limitTests my
    (ind.comp (fun _ x => (x-m)/s) (by fun_prop))
    (fun i => (same i).comp (u := fun x => (x-m)/s) (by fun_prop)) zero one
  have eq : avg Y = S X m s := by
    funext n ω
    unfold avg Y S
    rw [← Finset.sum_div,Finset.sum_sub_distrib]
    simp [div_eq_mul_inv]; ring
  rw [eq] at tests
  have ms (n) : Measurable (S X m s n) := by unfold S; fun_prop
  have pr : ∀ n, IsProbabilityMeasure (P.map (S X m s n)) :=
    fun n => ⟨by rw [Measure.map_apply (ms n) MeasurableSet.univ]; simp⟩
  have limit := (Weak.weak (fun n => P.map (S X m s n)) (gaussianReal 0 1)).2.2 tests
  refine ⟨limit,fun a b hab => ?_⟩
  have l := (limit b (normalContinuous b)).sub (limit a (normalContinuous a))
  rw [← Weak.mass _ hab.le,Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))] at l
  apply l.congr'
  filter_upwards with n
  rw [← Weak.mass _ hab.le,Measure.real,Measure.map_apply (ms n) measurableSet_Ioc]
  rfl

end Arche.Lessons.LimitTheorems.CltReplacement
