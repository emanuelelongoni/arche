import Mathlib

open Set Filter MeasureTheory AddCircle Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
namespace Arche.Lessons.Approximation.Equidistribution
local notation "S" => AddCircle (1 : ℝ)
local notation "W" => C(S, ℂ)

private def avg (x : ℝ) (g : W) (N : ℕ) :=
  (∑ i ∈ Finset.range N, g (↑(((i:ℝ)+1)*x) : S)) / (N:ℂ)

private def mean (g : W) := ∫ t : ℝ in 0..1, g (t : S)

private lemma integrable (g : W) :
    IntervalIntegrable (fun t : ℝ => g (t : S)) volume 0 1 :=
  (g.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable ..

private lemma wave {x : ℝ} (hx : Irrational x) (k : ℤ) :
    Tendsto (avg x (AddCircle.fourier k)) atTop (𝓝 (mean (AddCircle.fourier k))) := by
  have hm := congrFun (AddCircle.fourierCoeff_fourier (T := 1) k) 0
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0] at hm
  simp only [one_div, inv_one, one_smul, zero_add, neg_zero, AddCircle.fourier_zero] at hm
  unfold mean
  rw [hm]
  by_cases hk : k = 0
  · subst k
    simp only [Pi.single_eq_same]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [avg, div_self (Nat.cast_ne_zero.mpr hN.ne' : (N:ℂ) ≠ 0)]
  rw [Pi.single_eq_of_ne (Ne.symm hk)]
  let z : ℂ := AddCircle.fourier k (x : S)
  have hz : z ≠ 1 := by
    intro he
    have hz0 : k • (x : S) = 0 := by
      apply injective_toCircle one_ne_zero
      apply Subtype.ext
      exact he.trans AddCircle.fourier_zero'.symm
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hz0
    obtain ⟨m,hm'⟩ := hz0
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hm'
    apply hx.ne_rat ((m:ℚ)/k)
    push_cast
    exact (eq_div_iff (by exact_mod_cast hk : (k:ℝ) ≠ 0)).mpr (by linarith)
  have hnorm : ‖z‖ = 1 := Circle.norm_coe _
  have hs (i : ℕ) : AddCircle.fourier k (↑(((i:ℝ)+1)*x) : S) = z * z^i := by
    rw [add_mul, one_mul, add_comm, AddCircle.coe_add, ← nsmul_eq_mul,
      AddCircle.coe_nsmul, AddCircle.fourier_apply, smul_add, smul_comm k i, toCircle_add,
      toCircle_nsmul, Circle.coe_mul, Circle.coe_pow]
    rfl
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z-1‖))
  filter_upwards with N
  simp only [avg, hs, ← Finset.mul_sum, geom_sum_eq hz, norm_div, norm_mul, hnorm,
    one_mul, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (by simp [norm_pow, hnorm]; norm_num)) (norm_nonneg _)) (by positivity)

private lemma polynomialLimit {x : ℝ} (hx : Irrational x) {g : W}
    (hg : g ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier 1))) :
    Tendsto (avg x g) atTop (𝓝 (mean g)) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,rfl⟩ := hg
    exact wave hx k
  | zero => unfold avg; simp [mean]
  | add g h _ _ ig ih =>
    unfold avg
    simpa only [avg, mean, ContinuousMap.add_apply, Finset.sum_add_distrib, add_div,
      intervalIntegral.integral_add (integrable g) (integrable h), Pi.add_def] using ig.add ih
  | smul a g _ ig =>
    unfold avg
    simpa only [avg, mean, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      mul_div_assoc, intervalIntegral.integral_const_mul] using ig.const_mul a



private lemma continuousLimit {x : ℝ} (hx : Irrational x) (g : W) :
    Tendsto (avg x g) atTop (𝓝 (mean g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : g ∈ closure (↑(Submodule.span ℂ (Set.range (@AddCircle.fourier 1))) : Set W) := by
    change g ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier 1))).topologicalClosure
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨h,hh,he⟩ := Metric.mem_closure_iff.mp hd (ε/3) (by positivity)
  have he' (t : S) : ‖g t - h t‖ ≤ ε/3 :=
    ((g-h).norm_coe_le_norm t).trans (by rw [dist_eq_norm] at he; exact he.le)
  have hm : dist (mean h) (mean g) ≤ ε/3 := by
    rw [dist_comm, dist_eq_norm, mean, mean, ← intervalIntegral.integral_sub
      (integrable g) (integrable h)]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := fun t : ℝ => g (t:S) - h (t:S)) (fun t _ => he' _)
  filter_upwards [Metric.tendsto_nhds.mp (polynomialLimit hx hh) (ε/3) (by positivity),
    eventually_gt_atTop 0] with N hN hn
  have ha : dist (avg x g N) (avg x h N) ≤ ε/3 := by
    rw [dist_eq_norm, avg, avg, ← sub_div, ← Finset.sum_sub_distrib,
      norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => he' _)).trans
    simp [mul_comm]
  exact (dist_triangle4 (avg x g N) (avg x h N) (mean h) (mean g)).trans_lt (by linarith)


private def hits (x a b : ℝ) (N : ℕ) :=
  ((Finset.range N).filter fun i : ℕ => Int.fract (((i:ℝ)+1)*x) ∈ Ico a b).card

private def freq (x a b : ℝ) (N : ℕ) := (hits x a b N : ℝ) / N

private lemma lower {x : ℝ} (hx : Irrational x) {a b δ : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hd : 0 < δ) :
    ∀ᶠ N in atTop, b-a-3*δ ≤ freq x a b N := by
  let f := fun t : ℝ => max 0 (min 1 (min ((t-a)/δ) ((b-t)/δ)))
  have fc : Continuous f := by unfold f; fun_prop
  have fn (t) : 0 ≤ f t := le_max_left ..
  have fz (t) (h : t ≤ a ∨ b ≤ t) : f t = 0 := by
    apply le_antisymm _ (fn t)
    apply max_le le_rfl
    apply min_le_of_right_le
    rcases h with h | h
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have he : f 0 = f 1 := (fz _ (.inl ha)).trans (fz _ (.inr hb)).symm
  let g : W := ⟨liftIco 1 0 (fun t => (f t : ℂ)),
    liftIco_zero_continuous (congrArg Complex.ofReal he) (Complex.continuous_ofReal.comp fc).continuousOn⟩
  have ge {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : g (t:S) = (f t : ℂ) :=
    liftIco_zero_coe_apply (f := fun t => (f t : ℂ)) ht
  have gm : mean g = Complex.ofReal (∫ t in (0:ℝ)..1, f t) := by
    rw [mean, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · subst t
      change g (↑(1:ℝ) : S) = (f 1 : ℂ)
      rw [AddCircle.coe_period (1:ℝ), ← he]
      simpa using ge (t := 0) ⟨le_rfl,zero_lt_one⟩
    exact ge ⟨ht.1,h⟩
  have area : b-a-2*δ ≤ ∫ t in (0:ℝ)..1, f t := by
    by_cases h : a+δ ≤ b-δ
    · have hsub := intervalIntegral.integral_mono_interval (μ := volume)
        (show 0 ≤ a+δ by linarith) h (show b-δ ≤ 1 by linarith)
        (ae_of_all _ fn) (fc.intervalIntegrable _ _)
      refine le_trans ?_ hsub
      have hh := intervalIntegral.integral_mono_on (μ := volume) h
        (intervalIntegrable_const (c := (1:ℝ))) (fc.intervalIntegrable _ _)
        (fun t ht => le_max_of_le_right (le_min le_rfl (le_min
          ((le_div_iff₀ hd).mpr (by linarith [ht.1])) ((le_div_iff₀ hd).mpr (by linarith [ht.2])))))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hh
      linarith
    · exact le_trans (by linarith) (intervalIntegral.integral_nonneg zero_le_one (fun t _ => fn t))

  have hl := continuousLimit hx g
  rw [gm] at hl
  have hl' : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, f (Int.fract (((i:ℝ)+1)*x))) / (N:ℝ)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
    apply Filter.tendsto_ofReal_iff.mp
    apply hl.congr'
    filter_upwards with N
    unfold avg
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simpa using ge (t := Int.fract (((i:ℝ)+1)*x))
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  filter_upwards [hl'.eventually (lt_mem_nhds (show b-a-3*δ < ∫ t in (0:ℝ)..1, f t by
    linarith))] with N hN
  refine le_trans (le_of_lt hN) (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold hits
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact max_le zero_le_one (min_le_left ..)
  · rw [fz _ (by simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at h; exact h.imp_left LT.lt.le)]

private lemma partition (x : ℝ) {a b : ℝ} (hab : a ≤ b) (N : ℕ) (hn : 0 < N) :
    freq x 0 a N + freq x a b N + freq x b 1 N = 1 := by
  unfold freq hits
  rw [← add_div, ← add_div, div_eq_iff (by positivity : (N:ℝ) ≠ 0), one_mul]
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [show (N:ℝ) = ∑ _i ∈ Finset.range N, (1:ℝ) by simp]
  apply Finset.sum_congr rfl
  intro i _
  have h0 := Int.fract_nonneg (((i:ℝ)+1)*x)
  have h1 := Int.fract_lt_one (((i:ℝ)+1)*x)
  simp only [Set.mem_Ico]
  split_ifs <;> first | norm_num; done | grind

/-- nt.approx.equidistribution.proof. Index i in range N represents n = i+1. -/
theorem equidistribution {x a b : ℝ} (hx : Irrational x)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun i : ℕ => Int.fract (((i:ℝ)+1)*x) ∈ Ico a b).card : ℝ) / N)
      atTop (𝓝 (b-a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε/10 := by positivity
  filter_upwards [lower hx ha hb hd, lower hx (le_refl 0) (hab.le.trans hb) hd,
    lower hx (ha.trans hab.le) (le_refl 1) hd, eventually_gt_atTop 0] with N h l r hn
  change dist (freq x a b N) (b-a) < ε
  rw [Real.dist_eq, abs_lt]
  have := partition x hab.le N hn
  constructor <;> linarith
end Arche.Lessons.Approximation.Equidistribution




