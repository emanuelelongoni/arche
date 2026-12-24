import Mathlib
import Arche.Lessons.Ergodic.Birkhoff

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.BirkhoffBlocks
open Arche.Lessons.Ergodic.Birkhoff

variable {X : Type*}

def bad (T : X → X) (f h : X → ℝ) (ε : ℝ) (N : ℕ) : Set X :=
  {x | ∀ k : ℕ, 0 < k → k ≤ N → birkhoffSum T f k x < k * (h x - ε)}

open Classical in
def repair (T : X → X) (f h : X → ℝ) (ε M : ℝ) (N : ℕ) (x : X) :=
  if x ∈ bad T f h ε N then max (f x) M else f x

/-- ana.ergodic.birkhoff.proof-by-blocks, step 1. Finite cutting estimate. -/
theorem cutting (T : X → X) (f h : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ε M : ℝ) (he : 0 < ε) (hm : 0 < M) (hh : ∀ x, h x ≤ M)
    (hi : h ∘ T = h) (N : ℕ) (hn : 0 < N) (L : ℕ) (x : X) :
    L * (h x - ε) - N * M ≤ birkhoffSum T (repair T f h ε M N) L x := by
  let g := repair T f h ε M N
  have fg (y : X) : f y ≤ g y := by unfold g repair; split <;> simp
  have block (y : X) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
      k * (h y - ε) ≤ birkhoffSum T g k y := by
    by_cases b : y ∈ bad T f h ε N
    · refine ⟨1, by decide, hn, ?_⟩
      simp only [Nat.cast_one, one_mul, birkhoffSum_one_apply, g, repair, ite_eq_left b]
      exact le_max_of_le_right (by linarith [hh y])
    · unfold bad at b
      simp only [mem_ofPred_eq] at b
      push Not at b
      classical
      -- Use the first successful length, as in the least stopping time.
      let k := Nat.find b
      obtain ⟨hk, hN, hb⟩ := Nat.find_spec b
      exact ⟨k, hk, hN, hb.trans (Finset.sum_le_sum fun i _ => fg _)⟩
  change _ ≤ birkhoffSum T g L x
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    by_cases small : L < N
    · have hL : (L : ℝ) ≤ N := by exact_mod_cast small.le
      have hz : 0 ≤ birkhoffSum T g L x :=
        Finset.sum_nonneg fun i _ => (hf _).trans (fg _)
      nlinarith [mul_le_mul_of_nonneg_left (hh x) (Nat.cast_nonneg (α := ℝ) L)]
    obtain ⟨k, hk, hN, hb⟩ := block x
    have inv (i : ℕ) : h (T^[i] x) = h x := by
      induction i with
      | zero => rfl
      | succ i e => rw [iterate_succ_apply']; exact (congrFun hi _).trans e
    have tail := ih (L-k) (by omega) (T^[k] x)
    rw [inv k,
      Nat.cast_sub (show k ≤ L by omega)] at tail
    rw [show L = k + (L-k) by omega, birkhoffSum_add_right_apply, Nat.cast_add,
      Nat.cast_sub (show k ≤ L by omega)]
    linarith

open Arche.Lessons.Ergodic.Birkhoff

variable {T : X → X} {f : X → ℝ}

def seq (T : X → X) (f : X → ℝ) (x : X) (n : ℕ) := ENNReal.ofReal (A T f n x)
def upper (T : X → X) (f : X → ℝ) (x : X) := limsup (seq T f x) atTop
def lower (T : X → X) (f : X → ℝ) (x : X) := liminf (seq T f x) atTop

lemma nn (T : X → X) (hf : ∀ x, 0 ≤ f x) (n x) : 0 ≤ A T f n x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity)

lemma invariant (T : X → X) (hf : ∀ x, 0 ≤ f x) (x : X) :
    upper T f (T x) = upper T f x := by
  let v (n : ℕ) := ENNReal.ofReal (1 + 1/(n:ℝ))
  let u (n : ℕ) := seq T f x (n+1)
  let w (n : ℕ) := ENNReal.ofReal (f x / n)
  have tv : Tendsto v atTop (𝓝 1) := by
    have e := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
    simpa only [add_zero, ENNReal.ofReal_one] using e
  have tw : Tendsto w atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (f x))
  have e : w + seq T f (T x) =ᶠ[atTop] u * v := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.add_apply, Pi.mul_apply, u, v, w, seq]
    rw [← ENNReal.ofReal_add (div_nonneg (hf _) (by positivity)) (nn _ hf _ _),
      ← ENNReal.ofReal_mul (nn _ hf _ _)]
    congr 1
    unfold A mean
    rw [birkhoffSum_succ_apply', Nat.cast_add, Nat.cast_one]
    field_simp
  have l := ENNReal.le_limsup_mul (u := u) (v := v) (f := atTop)
  have r := ENNReal.limsup_mul_le' (u := u) (v := v) (f := atTop)
    (.inr (by rw [tv.limsup_eq]; simp)) (.inr (by rw [tv.limsup_eq]; simp))
  rw [tv.liminf_eq, mul_one] at l
  rw [tv.limsup_eq, mul_one] at r
  unfold upper
  rw [← ENNReal.limsup_add_of_left_tendsto_zero tw, limsup_congr e, le_antisymm r l]
  exact limsup_nat_add _ _

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma estimate (ht : MeasurePreserving T μ μ) (fi : Integrable f μ)
    (fm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (h : X → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (M : ℝ) (mp : 0 < M) (bh : ∀ x, h x ≤ M) (inv : h ∘ T = h)
    (le : ∀ x, ENNReal.ofReal (h x) ≤ upper T f x) :
    ∫ x, h x ∂μ ≤ ∫ x, f x ∂μ := by
  classical
  apply le_of_forall_pos_le_add
  intro δ hd
  let ε := δ / 2
  have he : 0 < ε := by unfold ε; positivity
  let B := bad T f h ε
  have mb (N) : MeasurableSet (B N) := by
    unfold B bad
    simp only [ofPred_forall]
    have := ht.measurable
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (by unfold birkhoffSum; fun_prop) (by fun_prop)
  let g := repair T f h ε M
  have eq (N) : g N = (B N).piecewise (fun x => max (f x) M) f := by
    rfl
  have ig (N) : Integrable (g N) μ := by
    rw [eq]
    exact Integrable.piecewise (mb N).nullMeasurableSet (fi.sup (integrable_const M)).integrableOn fi.integrableOn
  have eventuallyGood (x) : ∀ᶠ N in atTop, x ∉ B N := by
    suffices ∃ k : ℕ, 0 < k ∧ k * (h x - ε) ≤ birkhoffSum T f k x by
      obtain ⟨k, hk, ek⟩ := this
      filter_upwards [eventually_ge_atTop k] with n hn
      have nb : x ∉ B n := fun b => (b k hk hn).not_ge ek
      exact nb
    by_cases p : h x - ε ≤ 0
    · exact ⟨1, by decide, by simpa using p.trans (hf x)⟩
    have lt : ENNReal.ofReal (h x - ε) < upper T f x :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < h x)).mpr
        (by linarith)) (le x)
    obtain ⟨k,hk,hp⟩ := ((frequently_lt_of_lt_limsup (u := seq T f x) (h := lt)).and_eventually
      (eventually_gt_atTop 0)).exists
    have hk' : h x - ε < birkhoffSum T f k x / k := lt_of_not_ge (fun h => hk.not_ge (ENNReal.ofReal_le_ofReal h))
    exact ⟨k, hp, by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp hk').le⟩
  let cost (n) := (B n).indicator (fun _ => M)
  have ic (n) : Integrable (cost n) μ := (integrable_const M).indicator (mb n)
  have t := tendsto_integral_of_dominated_convergence (μ := μ) (F := cost) (f := fun _ => 0)
    (fun _ => M) (fun n => (ic n).aestronglyMeasurable) (integrable_const M)
    (fun n => ae_of_all _ fun x => by
      by_cases h : x ∈ B n <;> simp [cost,h,abs_of_pos mp,mp.le])
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventuallyGood x] with n hn
      simp [cost,hn]))
  rw [integral_zero] at t
  obtain ⟨N, small, hn⟩ := ((t.eventually (gt_mem_nhds he)).and (eventually_gt_atTop 0)).exists
  have cmp := integral_mono (ig N) (fi.add (ic N)) (fun x => by
    simp only [Pi.add_apply, eq, cost]
    have := hf x
    by_cases h : x ∈ B N <;> simp [h]; grind)
  rw [integral_add' fi (ic N)] at cmp
  suffices (∫ x, h x ∂μ) - ε ≤ ∫ x, g N x ∂μ from by unfold ε at *; linarith
  have z := tendsto_const_div_atTop_nhds_zero_nat ((N:ℝ)*M)
  have lim := (tendsto_const_nhds (x := (∫ x, h x ∂μ) - ε)).sub z
  rw [sub_zero] at lim
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with L hl
  have ip := (ih.sub (integrable_const ε)).const_mul (L:ℝ)
  have est := integral_mono (ip.sub (integrable_const ((N:ℝ)*M)))
    (intA ht (ig N) L |>.const_mul (L:ℝ)) (fun x => by
      change (L:ℝ)*(h x-ε)-N*M ≤ (L:ℝ)*(birkhoffSum T (g N) L x / L)
      rw [mul_div_cancel₀ _ (by positivity)]
      exact cutting T f h hf ε M he mp bh inv N hn L x)
  rw [integral_sub' ip (integrable_const _), integral_const_mul (L:ℝ), integral_const_mul (L:ℝ),
    mass ht (ig N) hl, integral_sub' ih (integrable_const ε)] at est
  simp only [integral_const, probReal_univ, one_smul] at est
  rw [sub_le_comm, le_div_iff₀ (by positivity : (0:ℝ) < L)]
  nlinarith

omit [IsProbabilityMeasure μ] in
lemma cutIntegral (u : X → ℝ≥0∞) (m : Measurable u) (b : ℝ≥0∞)
    (test : ∀ M : ℝ, 0 < M → (∫⁻ x, min (u x) (ENNReal.ofReal M) ∂μ) ≤ b) :
    ∫⁻ x, u x ∂μ ≤ b := by
  let v (n : ℕ) (x : X) := min (u x) (n:ℝ≥0∞)
  have e (x) : (⨆ n, v n x) = u x := by
    change (⨆ n : ℕ, u x ⊓ (n:ℝ≥0∞)) = u x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  conv_lhs => arg 2; ext x; rw [← e x]
  rw [lintegral_iSup (f := v) (fun _ => m.min measurable_const)
    (fun i j h x => min_le_min le_rfl (by exact_mod_cast h))]
  apply iSup_le
  intro n
  cases n with
  | zero => simp [v]
  | succ n => simpa only [v, ENNReal.ofReal_natCast] using test (n.succ : ℝ) (by positivity)

omit [IsProbabilityMeasure μ] in
lemma ms (ht : MeasurePreserving T μ μ) (fm : Measurable f) (n : ℕ) :
    Measurable fun x => seq T f x n := by
  have := ht.measurable
  unfold seq A mean birkhoffSum
  fun_prop

/-- ana.ergodic.birkhoff.proof-by-blocks, step 1. The upper integral inequality. -/
theorem upperBound (ht : MeasurePreserving T μ μ) (fi : Integrable f μ)
    (fm : Measurable f) (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, upper T f x ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have mu : Measurable (upper T f) := Measurable.limsup (ms ht fm)
  apply cutIntegral _ mu
  intro M hp
  let h (x) := (min (upper T f x) (ENNReal.ofReal M)).toReal
  have mh : Measurable h := (mu.min measurable_const).ennreal_toReal
  have bh (x) : h x ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
      (ENNReal.toReal_ofReal hp.le)
  have ih : Integrable h μ := (integrable_const M).mono' mh.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact bh x)
  have inv : h ∘ T = h := by funext x; simp only [comp_apply, h, invariant T hf]
  have e (x) : ENNReal.ofReal (h x) = min (upper T f x) (ENNReal.ofReal M) :=
    ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have t := estimate ht fi fm hf h mh ih M hp bh inv (fun x => (e x).le.trans (min_le_left _ _))
  have a := ENNReal.ofReal_le_ofReal t
  rw [ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ hf)] at a
  simpa only [e] using a

/-- ana.ergodic.birkhoff.proof-by-blocks, step 2. Bound the lower limit
by applying the upper estimate to the complement of each truncation. -/
theorem lowerBound (ht : MeasurePreserving T μ μ) (fi : Integrable f μ)
    (fm : Measurable f) (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, lower T f x ∂μ := by
  apply cutIntegral _ fm.ennreal_ofReal
  intro M hp
  let v (x) := min (f x) M
  have vi : Integrable v μ := fi.inf (integrable_const M)
  have vm : Measurable v := fm.min measurable_const
  have vn (x) : 0 ≤ v x := le_min (hf x) hp.le
  let g (x) := M - v x
  have t := upperBound ht ((integrable_const M).sub vi) (measurable_const.sub vm)
    (fun x => sub_nonneg.mpr (min_le_right (f x) M))
  have eq (x) : upper T g x = ENNReal.ofReal M - lower T v x := by
    unfold upper lower
    rw [← ENNReal.limsup_const_sub atTop _ ENNReal.ofReal_ne_top]
    apply limsup_congr
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [seq, ← ENNReal.ofReal_sub _ (nn T vn n x)]
    congr 1
    change birkhoffSum T ((fun _ : X => M) - v) n x / (n:ℝ) = M - birkhoffSum T v n x / n
    rw [birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ (by positivity)]
  have l := lintegral_sub_le (μ := μ) (lower T v) (fun _ => ENNReal.ofReal M)
    (Measurable.liminf (ms ht vm))
  simp_rw [← eq] at l
  have r := l.trans t
  have fin : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal vi (ae_of_all _ vn)]
    exact ENNReal.ofReal_ne_top
  change _ ≤ ∫⁻ x, ENNReal.ofReal (M - v x) ∂μ at r
  simp_rw [ENNReal.ofReal_sub M (vn _)] at r
  rw [lintegral_sub vm.ennreal_ofReal fin (ae_of_all _ fun _ =>
    ENNReal.ofReal_le_ofReal (min_le_right _ _)), lintegral_const, measure_univ, mul_one] at r
  have b : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤ ENNReal.ofReal M := by
    simpa using (lintegral_mono (μ := μ) (f := fun x => ENNReal.ofReal (v x))
      (g := fun _ => ENNReal.ofReal M) fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have p := tsub_le_tsub_left r (ENNReal.ofReal M)
  rw [ENNReal.sub_sub_cancel ENNReal.ofReal_ne_top b] at p
  simp_rw [← ENNReal.ofReal_min]
  refine p.trans (tsub_tsub_le.trans (lintegral_mono fun x => ?_))
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => min_le_left (f (T^[i] x)) M) (by positivity))

lemma nonnegative (ht : MeasurePreserving T μ μ) (fi : Integrable f μ)
    (fm : Measurable f) (hf : ∀ x, 0 ≤ f x) :
    ∃ g : X → ℝ, Integrable g μ ∧ (∫ x, g x ∂μ) = (∫ x, f x ∂μ) ∧ ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x)) := by
  have a := upperBound ht fi fm hf
  have b := lowerBound ht fi fm hf
  have ord : lower T f ≤ᵐ[μ] upper T f := ae_of_all _ fun _ => liminf_le_limsup
  have m : Measurable (upper T f) := Measurable.limsup (ms ht fm)
  have fin := a.trans_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).mp fi.hasFiniteIntegral)
  have eq := ae_eq_of_ae_le_of_lintegral_le ord
    ((lintegral_mono_ae ord).trans_lt fin).ne m.aemeasurable (a.trans b)
  have lt := ae_lt_top m fin.ne
  let g (x) := (upper T f x).toReal
  have ig : Integrable g μ := by
    refine ⟨m.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact lt_of_eq_of_lt (lintegral_congr_ae (lt.mono fun _ h => ENNReal.ofReal_toReal h.ne)) fin
  have massEq : (∫ x, g x ∂μ) = ∫ x, f x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => ENNReal.toReal_nonneg)
      ig.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) fi.aestronglyMeasurable]
    rw [lintegral_congr_ae (f := fun x => ENNReal.ofReal (g x)) (g := upper T f)
      (lt.mono fun _ h => ENNReal.ofReal_toReal h.ne), le_antisymm a (b.trans (lintegral_mono_ae ord))]
  refine ⟨g, ig, massEq, ?_⟩
  filter_upwards [eq,lt] with x hx fx
  have c : Tendsto (seq T f x) atTop (𝓝 (upper T f x)) :=
    tendsto_of_liminf_eq_limsup hx rfl
  apply ((ENNReal.tendsto_toReal fx.ne).comp c).congr
  exact fun n => ENNReal.toReal_ofReal (nn T hf n x)

lemma signedLimit (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∃ g : X → ℝ, Integrable g μ ∧ (∫ x, g x ∂μ) = (∫ x, f x ∂μ) ∧ ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x)) := by
  let u := hf.aestronglyMeasurable.mk f
  have eu : f =ᵐ[μ] u := hf.aestronglyMeasurable.ae_eq_mk
  have mu : Measurable u := hf.aestronglyMeasurable.measurable_mk
  have iu := hf.congr eu
  let p (x) := max (u x) 0
  let q (x) := max (-u x) 0
  have e : u = p-q := by funext x; simp only [p,q,Pi.sub_apply]; grind
  obtain ⟨a,ia,ea,ca⟩ := nonnegative ht (f := p) (iu.sup (integrable_const 0))
    (mu.max measurable_const) (fun _ => le_max_right _ _)
  obtain ⟨b,ib,eb,cb⟩ := nonnegative ht (f := q) (iu.neg.sup (integrable_const 0))
    (mu.neg.max measurable_const) (fun _ => le_max_right _ _)
  refine ⟨a-b, ia.sub ib, ?_, ?_⟩
  · rw [integral_sub' ia ib, ea, eb, integral_congr_ae eu, e]
    exact (integral_sub' (f := p) (g := q) (iu.sup (integrable_const 0)) (iu.neg.sup (integrable_const 0))).symm
  have eq := ae_all_iff.mpr (ht.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq eu)
  filter_upwards [ca, cb, eq] with x ha hb hx
  apply (ha.sub hb).congr
  intro n
  unfold mean
  rw [hx n, e, birkhoffSum_sub_apply, sub_div]


set_option maxHeartbeats 450000 in
lemma blockMean (ht : MeasurePreserving T μ μ) (hf : Integrable f μ)
    {g : X → ℝ} (ig : Integrable g μ)
    (conv : ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, ‖A T f n x - g x‖ ∂μ) atTop (𝓝 0) := by
  let H (m : ℕ) := {x | ‖f x‖ ≤ (m : ℝ)}.indicator f
  have ih (m) : Integrable (H m) μ :=
    hf.indicator₀ (nullMeasurableSet_le hf.norm.aemeasurable aemeasurable_const)
  have tail : Tendsto (fun m => ∫ x, ‖f x - H m x‖ ∂μ) atTop (𝓝 0) := by
    have d := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun m x => ‖f x - H m x‖) (f := fun _ => 0) (fun x => ‖f x‖)
      (fun m => (hf.sub (ih m)).norm.aestronglyMeasurable) hf.norm
      (fun m => ae_of_all _ fun x => by
        by_cases h : ‖f x‖ ≤ (m:ℝ) <;> simp [H, -Real.norm_eq_abs, h]) (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop ‖f x‖)] with m hm
        simp [H, -Real.norm_eq_abs, hm])
    simpa using d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m, hm⟩ := (tail.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).exists
  obtain ⟨k, ik, _, ck⟩ := signedLimit ht (ih m)
  have b (x) : ‖H m x‖ ≤ (m:ℝ) := by
    by_cases h : ‖f x‖ ≤ (m:ℝ) <;> simp [H, -Real.norm_eq_abs, h]
  have ba (n x) : ‖A T (H m) n x‖ ≤ (m:ℝ) := by
    refine (pointBound _ _ _ _).trans ?_
    unfold A mean birkhoffSum
    by_cases z : n = 0
    · simp [z]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => b (T^[i] x))
  have bk : ∀ᵐ x ∂μ, ‖k x‖ ≤ (m:ℝ) :=
    ck.mono fun x hx => le_of_tendsto' hx.norm fun n => ba n x
  have dk := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖A T (H m) n x - k x‖) (f := fun _ => 0) (fun _ => (m:ℝ) + m)
    (fun n => ((intA ht (ih m) n).sub ik).norm.aestronglyMeasurable) (integrable_const _)
    (fun n => bk.mono fun x hx => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (ba n x) hx))
    (ck.mono fun x hx => by simpa [A] using (hx.sub_const (k x)).norm)
  rw [integral_zero] at dk
  have dif (n x) : A T (f - H m) n x = A T f n x - A T (H m) n x := by
    unfold A mean
    rw [birkhoffSum_sub_apply, sub_div]
  have lim : ∫ x, ‖g x - k x‖ ∂μ ≤ ∫ x, ‖f x - H m x‖ ∂μ := by
    change (∫ x, ‖(g-k) x‖ ∂μ) ≤ ∫ x, ‖(f-H m) x‖ ∂μ
    obtain ⟨w, iw, ew, cw⟩ := signedLimit ht (hf.sub (ih m)).norm
    rw [← ew]
    apply integral_mono_ae (ig.sub ik).norm iw
    filter_upwards [conv, ck, cw] with x hx hy hw
    apply le_of_tendsto_of_tendsto' (hx.sub hy).norm hw
    intro n
    have d := pointBound T (f - H m) n x
    rw [dif] at d
    exact d
  filter_upwards [dk.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)),
    eventually_gt_atTop 0] with n hn np
  have first := contract ht (hf.sub (ih m)) np
  have p := (intA ht (hf.sub (ih m)) n).norm
  have q := ((intA ht (ih m) n).sub ik).norm
  have r := (ig.sub ik).norm
  have est := integral_mono ((intA ht hf n).sub ig).norm ((p.add q).add r)
    (fun x => by
      simp only [Pi.add_apply, Pi.sub_apply, dif, Real.norm_eq_abs]
      rw [abs_sub_comm (g x) (k x)]
      exact (abs_sub_le _ (k x) _).trans (add_le_add_left (abs_sub_le _ (A T (H m) n x) _) _))
  rw [integral_add' (p.add q) r, integral_add' p q] at est
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [Pi.sub_apply] at est first
  linarith

/-- ana.ergodic.birkhoff.proof-by-blocks. Real integrable functions on any probability space.
Use repaired blocks, complementary truncations and bounded approximation. -/
theorem byBlocks (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∃ g : X → ℝ, (∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x))) ∧
      Integrable g μ ∧ g ∘ T =ᵐ[μ] g ∧ (∫ x, g x ∂μ) = ∫ x, f x ∂μ ∧
      Tendsto (fun n => ∫ x, |A T f n x - g x| ∂μ) atTop (𝓝 0) ∧
      ((∀ U : Set X, MeasurableSet U → T ⁻¹' U = U → μ U = 0 ∨ μ U = 1) →
        ∀ᵐ x ∂μ, g x = ∫ y, f y ∂μ) := by
  obtain ⟨g, ig, eq, conv⟩ := signedLimit ht hf
  have inv : g ∘ T =ᵐ[μ] g := by
    filter_upwards [conv, ht.quasiMeasurePreserving.ae conv] with x hx hy
    have r := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    have t := (r.mul (hx.comp (tendsto_add_atTop_nat 1))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (f x))
    rw [add_zero, one_mul, sub_zero] at t
    apply tendsto_nhds_unique hy
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [comp_apply, mean, birkhoffSum_succ_apply', Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have l := blockMean ht hf ig conv
  refine ⟨g, conv, ig, inv, eq, by simpa only [Real.norm_eq_abs] using l, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := constantLimit ht h ig inv
  rw [← eq, integral_congr_ae hc]
  simp [Function.const]
  exact hc
end Arche.Lessons.Ergodic.BirkhoffBlocks
