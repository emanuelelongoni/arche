import Mathlib

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceKernel

open MeasureTheory Set Filter Topology Finset

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {w : X → ℝ} {u : ℕ → X → ℝ} {Λ : ℕ → ℝ} {G : X → X → ℝ}

noncomputable def coeff (μ : Measure X) (w f g : X → ℝ) : ℝ := ∫ s, f s * w s * g s ∂μ

noncomputable def op (μ : Measure X) (w : X → ℝ) (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  coeff μ w (K x) f

structure Data (μ : Measure X) (w : X → ℝ) (u : ℕ → X → ℝ) (Λ : ℕ → ℝ)
    (G : X → X → ℝ) : Prop where
  cw : Continuous w
  pw : ∀ x, 0 < w x
  cu : ∀ i, Continuous (u i)
  cg : Continuous G.uncurry
  divg : Tendsto Λ atTop atTop
  orth : ∀ i j, coeff μ w (u i) (u j) = if i = j then 1 else 0
  parseval : ∀ f g, Continuous f → Continuous g →
    HasSum (fun i => coeff μ w f (u i) * coeff μ w g (u i)) (coeff μ w f g)
  eig : ∀ x i, coeff μ w (G x) (u i) = u i x / Λ i
  lag : ∀ f, Continuous f → ∀ i, coeff μ w (op μ w G f) (u i) = coeff μ w f (u i) / Λ i

omit [μ.IsOpenPosMeasure] in
lemma integr {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [μ.IsOpenPosMeasure] in
lemma cont_op {f : X → ℝ} (hg : Continuous G.uncurry) (hw : Continuous w)
    (hf : Continuous f) : Continuous (op μ w G f) := by
  have c : Continuous (Function.uncurry fun x s => G x s * w s * f s) :=
    (hg.mul (hw.comp continuous_snd)).mul (hf.comp continuous_snd)
  simpa only [Measure.restrict_univ] using! continuous_parametric_integral_of_continuous (μ := μ) c isCompact_univ

lemma negative {g : X → ℝ} {x : X} (c : Continuous g) (nn : ∀ y, g y ≤ 0)
    (h : g x < 0) : (∫ y, g y ∂μ) < 0 := by
  have pos := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) c.neg (integr c.neg)
    (show 0 ≤ -g from fun y => neg_nonneg.mpr (nn y))
    (x := x) (neg_pos.mpr h).ne'
  simpa [integral_neg] using pos

/-- A small continuous tent detects a negative point of the diagonal. -/
lemma diagonal_nonneg (hg : Continuous G.uncurry) (hw : Continuous w) (pw : ∀ x, 0 < w x)
    (h : ∀ f, Continuous f → 0 ≤ coeff μ w (op μ w G f) f) (x : X) : 0 ≤ G x x := by
  by_contra! hx
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt (Iio_mem_nhds (show G.uncurry (x,x) < 0 from hx)))
  let f (y : X) := max (r - dist y x) 0
  have cf : Continuous f := by unfold f; fun_prop
  have fn (y) : 0 ≤ f y := le_max_right _ _
  have fx : 0 < f x := by simp [f,hr]
  have neg (y z) (hy : 0 < f y) (hz : 0 < f z) : G y z < 0 := by
    apply sub (a := (y,z))
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp [f] at hy hz
    exact ⟨hy,hz⟩
  have le (y) (hy : 0 < f y) (z) : G y z * w z * f z ≤ 0 := by
    rcases (fn z).eq_or_lt with hz|hz
    · simp [← hz]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg y z hy hz).le (pw z).le) hz.le
  apply (h f cf).not_gt
  apply negative (x := x) (((cont_op hg hw cf).mul hw).mul cf)
  · intro y
    rcases (fn y).eq_or_lt with hy|hy
    · simp [← hy]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (integral_nonpos (le y hy)) (pw y).le) hy.le
  · have cx : Continuous (G x) := hg.comp (continuous_const.prodMk continuous_id)
    have gx : op μ w G f x < 0 := negative (x := x) ((cx.mul hw).mul cf)
      (le x fx) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx (pw x)) fx)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos gx (pw x)) fx

noncomputable def term (u : ℕ → X → ℝ) (Λ : ℕ → ℝ) (i : ℕ) (x s : X) := u i x * u i s / Λ i
noncomputable def part (u : ℕ → X → ℝ) (Λ : ℕ → ℝ) (n : ℕ) (x s : X) :=
  ∑ i ∈ range n, term u Λ i x s

variable (D : Data μ w u Λ G)
include D

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
lemma cont_part (n : ℕ) : Continuous (part u Λ n).uncurry := by
  have hu := D.cu
  unfold Function.uncurry part term
  fun_prop

omit [μ.IsOpenPosMeasure] in
lemma part_coeff (n : ℕ) (x : X) {f : X → ℝ} (hf : Continuous f) :
    coeff μ w (part u Λ n x) f =
    ∑ i ∈ range n, (u i x / Λ i) * coeff μ w (u i) f := by
  unfold coeff part term
  simp_rw [Finset.sum_mul]
  have hu := D.cu
  have hw := D.cw
  rw [integral_finsetSum _ (fun i _ => integr (by fun_prop))]
  apply sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

omit D [μ.IsOpenPosMeasure] in
lemma coeff_sub {f g v : X → ℝ} (hw : Continuous w)
    (hf : Continuous f) (hg : Continuous g) (hv : Continuous v) :
    coeff μ w (fun s => f s - g s) v = coeff μ w f v - coeff μ w g v := by
  unfold coeff
  simp_rw [sub_mul]
  exact integral_sub (integr ((hf.mul hw).mul hv)) (integr ((hg.mul hw).mul hv))

omit D [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
lemma coeff_comm (f g : X → ℝ) : coeff μ w f g = coeff μ w g f := by
  apply integral_congr_ae
  filter_upwards with s
  ring

omit [μ.IsOpenPosMeasure] in
lemma energy (n : ℕ) {f : X → ℝ} (hf : Continuous f) :
    coeff μ w (op μ w (fun x y => G x y - part u Λ n x y) f) f =
    coeff μ w (op μ w G f) f -
      ∑ i ∈ range n, (coeff μ w f (u i) / Λ i) * coeff μ w f (u i) := by
  have sub : op μ w (fun x y => G x y - part u Λ n x y) f =
      fun x => op μ w G f x - op μ w (part u Λ n) f x := by
    funext x
    exact coeff_sub D.cw (D.cg.comp (continuous_const.prodMk continuous_id))
      ((cont_part D n).comp (continuous_const.prodMk continuous_id)) hf
  rw [sub, coeff_sub D.cw (cont_op D.cg D.cw hf) (cont_op (cont_part D n) D.cw hf) hf]
  congr 1
  conv_lhs =>
    unfold coeff
    enter [2, x]
    rw [op, part_coeff D n x hf, Finset.sum_mul, Finset.sum_mul]
  have hu := D.cu
  have hw := D.cw
  rw [integral_finsetSum _ (fun i _ => integr (by fun_prop))]
  apply sum_congr rfl
  intro i _
  rw [coeff_comm f (u i)]
  conv_rhs =>
    arg 2
    unfold coeff
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma diag_le (n : ℕ) (hn : ∀ i ≥ n, 0 < Λ i) (x : X) :
    part u Λ n x x ≤ G x x := by
  apply sub_nonneg.mp
  refine diagonal_nonneg (G := fun x y => G x y - part u Λ n x y) (μ := μ)
    (D.cg.sub (cont_part D n)) D.cw D.pw ?_ x
  intro f hf
  rw [energy D n hf, sub_nonneg]
  have hs := D.parseval _ _ (cont_op (μ := μ) D.cg D.cw hf) hf
  simp_rw [D.lag f hf] at hs
  rw [← hs.tsum_eq]
  apply hs.summable.sum_le_tsum
  intro i hi
  rw [div_mul_eq_mul_div]
  exact div_nonneg (mul_self_nonneg _) (hn i (not_lt.mp (mt mem_range.mpr hi))).le

omit D [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
lemma cs {n : ℕ} (hn : ∀ i ≥ n, 0 < Λ i) (x y : X) (m : ℕ) :
    (∑ j ∈ range m, |term u Λ (j+n) x y|)^2 ≤
    (∑ j ∈ range m, term u Λ (j+n) x x) * ∑ j ∈ range m, term u Λ (j+n) y y := by
  let v (z : X) (j : ℕ) := |u (j+n) z| / Real.sqrt (Λ (j+n))
  have e (z s : X) (j : ℕ) : v z j * v s j = |term u Λ (j+n) z s| := by
    have h := (hn (j+n) (by omega)).le
    simp [v, term, abs_div, abs_mul, abs_of_nonneg h, div_mul_div_comm, Real.mul_self_sqrt h]
  have q (z : X) (j : ℕ) : v z j ^ 2 = term u Λ (j+n) z z := by
    rw [sq, e, abs_of_nonneg]
    exact div_nonneg (mul_self_nonneg _) (hn (j+n) (by omega)).le
  simpa only [q, e] using sum_mul_sq_le_sq_mul_sq (range m) (v x) (v y)

lemma diagonal_bound (n : ℕ) (hn : ∀ i ≥ n, 0 < Λ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x m, (∑ j ∈ range m, term u Λ (j+n) x x) ≤ C := by
  have hc : Continuous (fun x => G x x - part u Λ n x x) :=
    (D.cg.sub (cont_part D n)).comp (continuous_id.prodMk continuous_id)
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x m => ?_⟩
  refine le_trans ?_ (le_trans (hC (mem_image_of_mem _ (Set.mem_univ x))) (le_max_left _ _))
  change _ ≤ G x x - part u Λ n x x
  have h := diag_le D (n+m) (fun i hi => hn i (by omega)) x
  unfold part at *
  rw [sum_range_add] at h
  simp_rw [add_comm _ n]
  exact le_sub_iff_add_le'.mpr h

lemma expansion (x : X) :
    (∀ y, Summable (fun i => |term u Λ i x y|)) ∧
    TendstoUniformly (fun n => part u Λ n x)
      (fun y => ∑' i, term u Λ i x y) atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (D.divg.eventually (eventually_gt_atTop 0))
  obtain ⟨C,hC,b⟩ := diagonal_bound D N hN
  have bound (y : X) (n m : ℕ) (hn : N ≤ n) :
      (∑ j ∈ range m, term u Λ (j+n) y y) ≤ C := by
    have sub := b y ((n-N)+m)
    rw [sum_range_add] at sub
    have l : 0 ≤ ∑ j ∈ range (n-N), term u Λ (j+N) y y :=
      sum_nonneg fun j _ => div_nonneg (mul_self_nonneg _) (hN _ (by omega)).le
    have e (i : ℕ) : n - N + i + N = i + n := by omega
    simp_rw [e] at sub
    linarith
  have est (y : X) (n m : ℕ) (hn : N ≤ n) :
      (∑ j ∈ range m, |term u Λ (j+n) x y|)^2 ≤
      (∑ j ∈ range m, term u Λ (j+n) x x) * C :=
    (cs (u := u) (fun i hi => hN i (by omega : N ≤ i)) x y m (n := n)).trans
      (mul_le_mul_of_nonneg_left (bound y n m hn)
        (sum_nonneg fun j _ => div_nonneg (mul_self_nonneg _) (hN _ (by omega)).le))
  have absum (y) : Summable fun i => |term u Λ i x y| := by
    apply (summable_nat_add_iff N).mp
    refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := C) ?_
    intro m
    have a := (est y N m le_rfl).trans (mul_le_mul_of_nonneg_right (b x m) hC)
    exact le_of_sq_le_sq (by simpa only [sq] using a) hC
  have sm (y) : Summable fun i => term u Λ i x y := (absum y).of_abs
  refine ⟨absum, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  have t := (tendsto_sum_nat_add (fun i => term u Λ i x x)).mul_const C
  rw [zero_mul] at t
  filter_upwards [eventually_ge_atTop N, t.eventually (gt_mem_nhds (sq_pos_of_pos he))]
    with n hn hε y
  have st (z) := (summable_nat_add_iff n).mpr (sm z)
  have atail := (summable_nat_add_iff n).mpr (absum y)
  have limit := le_of_tendsto_of_tendsto'
    (atail.hasSum.tendsto_sum_nat.pow 2)
    ((st x).hasSum.tendsto_sum_nat.mul_const C) (fun m => est y n m hn)
  have cl := lt_of_le_of_lt limit hε
  have ss := ((sm y).sum_add_tsum_nat_add n)
  rw [Real.dist_eq, ← ss, part, add_sub_cancel_left]
  have l : |∑' i, term u Λ (i+n) x y| ≤ ∑' i, |term u Λ (i+n) x y| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (st y).norm
  exact l.trans_lt (lt_of_not_ge fun ge => cl.not_ge (pow_le_pow_left₀ he.le ge 2))

lemma identify {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ i, coeff μ w f (u i) = coeff μ w g (u i)) : f = g := by
  let v (x : X) := f x - g x
  have cv : Continuous v := hf.sub hg
  have zero (i) : coeff μ w v (u i) = 0 := by
    rw [coeff_sub D.cw hf hg (D.cu i), he, sub_self]
  have h := D.parseval v v cv cv
  simp_rw [zero, mul_zero] at h
  have eq : coeff μ w v v = 0 := h.unique hasSum_zero
  funext x
  by_contra neq
  have pos (z) : v z * w z * v z = (v z)^2 * w z := by ring
  apply eq.not_gt
  apply integral_pos_of_integrable_nonneg_ne_zero (x := x)
    ((cv.mul D.cw).mul cv) (integr ((cv.mul D.cw).mul cv))
  · intro y
    change 0 ≤ v y * w y * v y
    exact (pos y).symm ▸ (mul_nonneg (sq_nonneg (v y)) (D.pw y).le)
  · change v x * w x * v x ≠ 0
    exact (pos x).symm ▸ (mul_pos (sq_pos_of_ne_zero (show v x ≠ 0 from sub_ne_zero.mpr neq))
      (D.pw x)).ne'

lemma series (x y : X) : HasSum (fun i => term u Λ i x y) (G x y) ∧
    Summable (fun i => |term u Λ i x y|) := by
  obtain ⟨sm,un⟩ := expansion D x
  let F (s) := ∑' i, term u Λ i x s
  have pc (n) : Continuous (part u Λ n x) :=
    (cont_part D n).comp (continuous_const.prodMk continuous_id)
  have fc : Continuous F := un.continuous (Eventually.of_forall pc).frequently
  suffices eq : F = G x by
    rw [← eq]
    exact ⟨(sm y).of_abs.hasSum, sm y⟩
  apply identify (g := G x) D fc (D.cg.comp (continuous_const.prodMk continuous_id))
  intro i
  rw [D.eig]
  have tc : Tendsto (fun n => coeff μ w (part u Λ n x) (u i)) atTop (𝓝 (coeff μ w F (u i))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => (‖F s‖ + 1) * ‖w s‖ * ‖u i s‖)
      (Eventually.of_forall fun n => (((pc n).mul D.cw).mul (D.cu i)).aestronglyMeasurable)
      ?_ (integr (((fc.norm.add continuous_const).mul D.cw.norm).mul (D.cu i).norm)) ?_
    · filter_upwards [Metric.tendstoUniformly_iff.mp un 1 one_pos] with n hn
      filter_upwards with s
      simp only [norm_mul]
      have est := norm_le_norm_add_norm_sub (F s) (part u Λ n x s)
      have h : ‖F s - part u Λ n x s‖ < 1 := by rw [← dist_eq_norm]; exact hn s
      gcongr
      linarith
    · filter_upwards with s
      exact ((un.tendsto_at s).mul_const _).mul_const _
  refine tendsto_nhds_unique tc (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [part_coeff D n x (D.cu i)]
  simp [D.orth, hn]

omit [μ.IsOpenPosMeasure] in
lemma part_integral (n : ℕ) :
    (∫ x, part u Λ n x x * w x ∂μ) = ∑ i ∈ range n, 1 / Λ i := by
  have hw := D.cw
  have hu := D.cu
  unfold part term
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integr (by fun_prop))]
  apply sum_congr rfl
  intro i _
  have o : coeff μ w (u i) (u i) = 1 := by simp [D.orth]
  rw [← o, coeff, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma trace : HasSum (fun i => 1 / Λ i) (∫ x, G x x * w x ∂μ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (D.divg.eventually (eventually_gt_atTop 0))
  let F (n : ℕ) (x : X) := part u Λ (n+N) x x * w x
  have hc (n) : Continuous (F n) :=
    ((cont_part D _).comp (continuous_id.prodMk continuous_id)).mul D.cw
  have mono (x) : Monotone fun n => F n x := by
    apply monotone_nat_of_le_succ
    intro n
    unfold F part
    rw [Nat.succ_add, sum_range_succ]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg (mul_self_nonneg _) (hN _ (by omega)).le)) (D.pw x).le
  have c : Continuous (fun x => G x x * w x) :=
    (D.cg.comp (continuous_id.prodMk continuous_id)).mul D.cw
  have t := integral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n => integr (hc n)) (integr c) (Eventually.of_forall mono)
    (Eventually.of_forall fun x =>
      (((series D x x).1.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)).mul_const (w x)))
  unfold F at t
  simp_rw [part_integral D] at t
  let a (i) := 1 / Λ i
  have hs : HasSum (fun j => a (j+N)) ((∫ x, G x x * w x ∂μ) - ∑ i ∈ range N, a i) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => one_div_nonneg.mpr (hN _ (by omega)).le)]
    refine (t.sub_const (∑ i ∈ range N, a i)).congr' (Eventually.of_forall fun n => ?_)
    change (∑ i ∈ range (n+N), a i) - _ = _
    rw [add_comm n N, sum_range_add, add_sub_cancel_left]
    simp_rw [add_comm N]
    rfl
  simpa only [sub_add_cancel] using (hasSum_nat_add_iff (f := a) N).mp hs

end Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceKernel
