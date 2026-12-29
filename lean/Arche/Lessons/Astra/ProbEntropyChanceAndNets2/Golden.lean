import Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Shared

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Golden
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Shared
open Real

def X (s : ℝ) := exp (-s)
def G (s : ℝ) := binEntropy (X s) / X s

lemma X_pos (s : ℝ) : 0 < X s := exp_pos _

lemma X_lt {s : ℝ} (hs : 0 < s) : X s < 1 :=
  exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)

lemma decreasing : StrictAnti X := fun _ _ h => exp_lt_exp.mpr (neg_lt_neg h)

lemma X_double (s : ℝ) : X (2 * s) = X s ^ 2 := by
  rw [X, show -(2 * s) = -s + -s by ring, exp_add, sq]; rfl

lemma continuous_G : Continuous G :=
  (binEntropy_continuous.comp (show Continuous X by unfold X; fun_prop)).div
    (by unfold X; fun_prop) fun s => (X_pos s).ne'

@[simp] lemma G_zero : G 0 = 0 := by simp [G, X]

lemma dG {s : ℝ} (hs : 0 < s) : HasDerivAt G (-log (1 - X s) / X s) s := by
  have hx : HasDerivAt X (-X s) s := by
    unfold X
    simpa using (hasDerivAt_id' s).neg.exp
  have hp := (X_pos s).ne'
  have hb := hasDerivAt_binEntropy hp (X_lt hs).ne
  unfold G
  convert (hb.comp s hx).div hx hp using 1
  · rfl
  simp only [binEntropy, log_inv, Function.comp_apply]
  field_simp
  ring

/- Step 1. Rescale the mean on [0,x] to [0,1] so the comparison of
   integrands is pointwise on the same interval. -/
def integrand (x t : ℝ) := 1 / (1 - x * t)

lemma gap {x t : ℝ} (hx : x < 1) (hx0 : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - x * t :=
  sub_pos.mpr ((mul_le_of_le_one_right hx0.le ht.2).trans_lt hx)

lemma integrable {x : ℝ} (hx : x < 1) (hx0 : 0 < x) :
    IntervalIntegrable (integrand x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold integrand
  exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    fun t ht => (gap hx hx0 ht).ne'

lemma mean {x : ℝ} (hx : x < 1) (hx0 : 0 < x) :
    -log (1 - x) / x = ∫ t in (0 : ℝ)..1, integrand x t := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => -log (1 - x * z) / x) (integrand x t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have H := (gap hx hx0 ht).ne'
    convert ((((hasDerivAt_id' t).const_mul x).const_sub 1).log H).neg.div_const x using 1
    unfold integrand
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integrable hx hx0)]
  simp

lemma concavity : ConcaveOn ℝ (Ici 0) G := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) continuous_G.continuousOn
  · rw [interior_Ici]
    exact fun _ hs => (dG hs).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro s hs t ht hst
  rw [(dG hs).deriv, (dG ht).deriv, mean (X_lt hs) (X_pos s), mean (X_lt ht) (X_pos t)]
  apply intervalIntegral.integral_mono_on zero_le_one (integrable (X_lt ht) (X_pos t))
    (integrable (X_lt hs) (X_pos s))
  intro z hz
  exact one_div_le_one_div_of_le (gap (X_lt hs) (X_pos s) hz)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (decreasing.antitone hst) hz.1) 1)

/- Step 2. -/
lemma bounds {s : ℝ} (hs : 0 ≤ s) : s ≤ G s ∧ G s ≤ s + 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hx := X_pos s
  have ha := sub_pos.mpr (X_lt hs)
  have he : G s = s + (1 - X s) * -log (1 - X s) / X s := by
    simp only [G, binEntropy, log_inv, show log (X s) = -s from log_exp _]
    field_simp
  rw [he]
  have hl := log_nonpos ha.le (sub_le_self 1 hx.le)
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg ha.le (neg_nonneg.mpr hl)) hx.le),
    add_le_add_right ?_ s⟩
  apply (div_le_iff₀ hx).mpr
  have H := log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at H
  apply (mul_le_mul_of_nonneg_left H ha.le).trans
  rw [mul_sub, mul_inv_cancel₀ ha.ne']
  linarith
/- Step 3. Zeros at 0 are separate from the three putative interior zeros. -/
def E (x : ℝ) := -2 * log (1 + x) - (2 - goldenRatio * x) * log (1 - x)
def E₁ (x : ℝ) := -2 / (1 + x) + goldenRatio * log (1 - x) + (2 - goldenRatio * x) / (1 - x)
def Q (x : ℝ) := (4 - 2 * goldenRatio) - 3 * goldenRatio * x + 4 * x ^ 2 + goldenRatio * x ^ 3
def Q₁ (x : ℝ) := -3 * goldenRatio + 8 * x + 3 * goldenRatio * x ^ 2
def E₂ (x : ℝ) := Q x / (1 - x ^ 2) ^ 2

lemma E_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    E x = -2 * log (1 - x ^ 2) + goldenRatio * x * log (1 - x) := by
  have hp := hx.1
  rw [E, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
    log_mul (by positivity) (sub_pos.mpr hx.2).ne']
  ring

lemma deriv_E {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : HasDerivAt E (E₁ x) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm := sub_pos.mpr hx.2
  have h := hasDerivAt_id' x
  refine ((((h.const_add 1).log hp.ne').const_mul (-2)).sub
    (((h.const_mul goldenRatio).const_sub 2).mul ((h.const_sub 1).log hm.ne'))).congr_deriv ?_
  unfold E₁
  ring

lemma deriv_E₁ {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : HasDerivAt E₁ (E₂ x) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm := sub_pos.mpr hx.2
  have h := hasDerivAt_id' x
  refine ((((hasDerivAt_const x (-2 : ℝ)).div (h.const_add 1) hp.ne').add
    (((h.const_sub 1).log hm.ne').const_mul goldenRatio)).add
    (((h.const_mul goldenRatio).const_sub 2).div (h.const_sub 1) hm.ne')).congr_deriv ?_
  rw [E₂, Q, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
  field_simp
  ring

lemma deriv_Q (x : ℝ) : HasDerivAt Q (Q₁ x) x := by
  have h := hasDerivAt_id' x
  refine (((((h.const_mul (3 * goldenRatio)).const_sub (4 - 2 * goldenRatio))).add
    ((h.pow 2).const_mul 4)).add ((h.pow 3).const_mul goldenRatio)).congr_deriv ?_
  unfold Q₁
  ring

lemma deriv_Q₁ (x : ℝ) : HasDerivAt Q₁ (8 + 6 * goldenRatio * x) x := by
  have h := hasDerivAt_id' x
  refine (((h.const_mul 8).const_add (-3 * goldenRatio)).add
    ((h.pow 2).const_mul (3 * goldenRatio))).congr_deriv ?_
  ring

lemma Q₁_strict : StrictMonoOn Q₁ (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold Q₁; fun_prop)
  rw [interior_Ici]
  intro x hx
  rw [(deriv_Q₁ x).deriv]
  have : 0 < x := hx
  have := goldenRatio_pos
  positivity

def NoThree (f : ℝ → ℝ) : Prop :=
  ∀ ⦃a b c : ℝ⦄, 0 < a → a < b → b < c → c < 1 → f a = 0 → f b = 0 → f c = 0 → False

lemma Q_few : NoThree Q := by
  intro a b c ha hab hbc _ ea eb ec
  have hc : Continuous Q := by unfold Q; fun_prop
  obtain ⟨s, hs, es⟩ := exists_hasDerivAt_eq_zero hab hc.continuousOn (ea.trans eb.symm)
    (fun z _ => deriv_Q z)
  obtain ⟨t, ht, et⟩ := exists_hasDerivAt_eq_zero hbc hc.continuousOn (eb.trans ec.symm)
    (fun z _ => deriv_Q z)
  exact (Q₁_strict (show s ∈ Ici (0 : ℝ) from (ha.trans hs.1).le)
    (show t ∈ Ici (0 : ℝ) from ((ha.trans hab).trans ht.1).le)
    (hs.2.trans ht.1)).ne (es.trans et.symm)

lemma missing_zero {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → HasDerivAt f (g x) x)
    (hg : NoThree g) : NoThree f := by
  have turn : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < 1 → f s = 0 → f t = 0 →
      ∃ z ∈ Ioo s t, g z = 0 := by
    intro s t hs hst ht es et
    apply exists_hasDerivAt_eq_zero hst _ (es.trans et.symm)
    · exact fun _ hz => hd ⟨hs.trans hz.1.le, hz.2.trans ht⟩
    · exact fun _ hz => (hd ⟨hs.trans hz.1, hz.2.trans_lt ht⟩).continuousAt.continuousWithinAt
  intro a b c ha hab hbc hc ea eb ec
  obtain ⟨x, hx, ex⟩ := turn le_rfl ha (hab.trans (hbc.trans hc)) h0 ea
  obtain ⟨y, hy, ey⟩ := turn ha.le hab (hbc.trans hc) ea eb
  obtain ⟨z, hz, ez⟩ := turn (ha.trans hab).le hbc hc eb ec
  exact hg hx.1 (hx.2.trans hy.1) (hy.2.trans hz.1) (hz.2.trans hc) ex ey ez

lemma E_few : NoThree E := by
  apply missing_zero (g := E₁) (by simp [E]) deriv_E
  apply missing_zero (g := E₂) (by norm_num [E₁]) deriv_E₁
  have clear_den : ∀ {x : ℝ}, 0 < x → x < 1 → E₂ x = 0 → Q x = 0 := by
    intro x h h' e
    have H := sub_pos.mpr (pow_lt_one₀ h.le h' (by decide : (2 : ℕ) ≠ 0))
    exact (div_eq_zero_iff.mp e).resolve_right (pow_ne_zero _ H.ne')
  intro a b c ha hab hbc hc ea eb ec
  exact Q_few ha hab hbc hc (clear_den ha (hab.trans (hbc.trans hc)) ea)
    (clear_den (ha.trans hab) (hbc.trans hc) eb) (clear_den ((ha.trans hab).trans hbc) hc ec)

/- Step 4. The two stationary points of D. -/
def D (u : ℝ) := G (2 * u) - goldenRatio * G u
def d (u : ℝ) := E (X u) / (X u) ^ 2
def u₀ := log goldenRatio

lemma cont_D : Continuous D :=
  (continuous_G.comp (continuous_const.mul continuous_id')).sub (continuous_const.mul continuous_G)

@[simp] lemma D_zero : D 0 = 0 := by simp [D]

lemma deriv_D {u : ℝ} (hu : 0 < u) : HasDerivAt D (d u) u := by
  have hx := X_pos u
  refine (((dG (mul_pos two_pos hu)).comp u ((hasDerivAt_id' u).const_mul 2)).sub
    ((dG hu).const_mul goldenRatio)).congr_deriv ?_
  rw [d, E_eq ⟨hx.le, X_lt hu⟩, X_double]
  field_simp
  ring

lemma d_few {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (ea : d a = 0) (eb : d b = 0) (ec : d c = 0) : False := by
  have clear_den : ∀ {u : ℝ}, d u = 0 → E (X u) = 0 :=
    fun {u} e => (div_eq_zero_iff.mp e).resolve_right (pow_ne_zero _ (X_pos u).ne')
  exact E_few (X_pos c) (decreasing hbc) (decreasing hab) (X_lt ha)
    (clear_den ec) (clear_den eb) (clear_den ea)

lemma u₀_pos : 0 < u₀ := log_pos one_lt_goldenRatio
lemma at_ratio : X u₀ = phi := by rw [X, u₀, exp_neg, exp_log goldenRatio_pos, inv_ratio]

lemma ratio_entropy : binEntropy (phi ^ 2) = binEntropy phi := by
  rw [square, binEntropy_one_sub]

lemma D_ratio : D u₀ = 0 := by
  simp only [D, G, X_double, at_ratio, ratio_entropy]
  rw [ratio]
  ring

lemma d_ratio : d u₀ = 0 := by
  rw [d, at_ratio, E_eq ⟨phi_pos.le, phi_lt⟩,
    show 1 - phi ^ 2 = phi by linarith [square], ← square, ratio_mul, log_pow]
  norm_num

lemma left_limit : Tendsto (fun u => E (X u)) (𝓝[>] 0) atTop := by
  have ht : Tendsto X (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous X := by unfold X; fun_prop
    simpa [X] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have h1 : Tendsto (fun u => 1 - X u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    · exact eventually_mem_nhdsWithin.mono fun _ hu => sub_pos.mpr (X_lt hu)
  have h2 : Tendsto (fun u => -log (1 - X u)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h1)
  have h3 := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := goldenRatio)).mul ht)
  have h4 := (tendsto_const_nhds (x := (-2 : ℝ))).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).add ht).log (by norm_num))
  simpa only [E, sub_eq_add_neg, mul_neg] using
    h4.add_atTop (h3.pos_mul_atTop (by linarith [goldenRatio_lt_two]) h2)

lemma right_limit : Tendsto D atTop atTop := by
  have hl : Tendsto (fun u : ℝ => u * (2 - goldenRatio) + -goldenRatio) atTop atTop :=
    (tendsto_id.atTop_mul_const (sub_pos.mpr goldenRatio_lt_two)).atTop_add tendsto_const_nhds
  apply tendsto_atTop_mono' atTop _ hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  unfold D
  linarith [(bounds (mul_nonneg two_pos.le hu)).1,
    mul_le_mul_of_nonneg_left (bounds hu).2 goldenRatio_pos.le]

lemma peak : ∃ v ∈ Ioo (0 : ℝ) u₀, 0 < D v ∧ d v = 0 := by
  obtain ⟨b, hb, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (left_limit.eventually (eventually_gt_atTop 0))
  obtain ⟨a, ha, hab⟩ := exists_between (lt_min (show 0 < b from hb) u₀_pos)
  obtain ⟨s, hs, slope⟩ := exists_hasDerivAt_eq_slope D d ha cont_D.continuousOn
    (fun _ hz => deriv_D hz.1)
  have hval : 0 < d s :=
    div_pos (hpos (show s ∈ Ioo (0 : ℝ) b from ⟨hs.1, hs.2.trans (lt_min_iff.mp hab).1⟩))
      (pow_pos (X_pos s) _)
  rw [slope, D_zero, sub_zero, sub_zero] at hval
  have good := (lt_div_iff₀ ha).mp hval
  rw [zero_mul] at good
  obtain ⟨v, hv, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr u₀_pos.le)
    cont_D.continuousOn
  have hvp : 0 < D v := good.trans_le (high (show a ∈ Icc (0 : ℝ) u₀ from
    ⟨ha.le, (lt_min_iff.mp hab).2.le⟩))
  have hv0 := hv.1.lt_of_ne (by rintro rfl; simp at hvp)
  have hv1 := hv.2.lt_of_ne (by rintro rfl; simp [D_ratio] at hvp)
  exact ⟨v, ⟨hv0, hv1⟩, hvp,
    (high.isLocalMax (Icc_mem_nhds hv0 hv1)).hasDerivAt_eq_zero (deriv_D hv0)⟩

/-- Between successive stationary points Rolle gives injectivity. Hence continuity
    makes D monotone and the smaller endpoint is a lower bound. -/
lemma between_zeros {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (la : 0 ≤ D a) (lb : 0 ≤ D b)
    (h : ∀ t ∈ Ioo a b, d t ≠ 0) {u : ℝ} (hu : u ∈ Icc a b) : 0 ≤ D u := by
  have sep : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → D x ≠ D y := by
    intro x hx y hy hxy e
    obtain ⟨z, hz, ez⟩ := exists_hasDerivAt_eq_zero hxy cont_D.continuousOn e
      (f' := d) (fun _ hw => deriv_D ((ha.trans hx.1).trans_lt hw.1))
    exact h z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩ ez
  have inj : InjOn D (Icc a b) := by
    intro x hx y hy e
    exact le_antisymm (le_of_not_gt fun hxy => sep y hy x hx hxy e.symm)
      (le_of_not_gt fun hxy => sep x hx y hy hxy e)
  rcases cont_D.continuousOn.strictMonoOn_of_injOn_Icc' hab inj with hi | hd
  · exact la.trans (hi.monotoneOn (left_mem_Icc.mpr hab) hu hu.1)
  · exact lb.trans (hd.antitoneOn hu (right_mem_Icc.mpr hab) hu.2)

lemma diagonal {u : ℝ} (hu : 0 ≤ u) : goldenRatio * G u ≤ G (2 * u) := by
  suffices 0 ≤ D u from sub_nonneg.mp this
  obtain ⟨v, hv, pv, ev⟩ := peak
  rcases le_total u v with h | h
  · exact between_zeros le_rfl hv.1.le D_zero.ge pv.le
      (fun _ hz ez => d_few hz.1 hz.2 hv.2 ez ev d_ratio) ⟨hu, h⟩
  rcases le_total u u₀ with h' | h'
  · exact between_zeros hv.1.le hv.2.le pv.le D_ratio.ge
      (fun _ hz ez => d_few hv.1 hz.1 hz.2 ev ez d_ratio) ⟨h, h'⟩
  obtain ⟨b, hb, pb⟩ := ((eventually_ge_atTop u).and
    (right_limit.eventually (eventually_ge_atTop 0))).exists
  exact between_zeros u₀_pos.le (h'.trans hb) D_ratio.ge pb
    (fun _ hz ez => d_few hv.1 hv.2 hz.1 ev d_ratio ez) ⟨h', hb⟩

/- Step 5. -/
lemma two_inputs {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    goldenRatio / 2 * (G s + G t) ≤ G (s + t) := by
  have hm := concavity.2 (show s ∈ Ici (0 : ℝ) from hs) (show t ∈ Ici (0 : ℝ) from ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show 1 / 2 * s + 1 / 2 * t = (s + t) / 2 by ring] at hm
  have h := diagonal (show 0 ≤ (s + t) / 2 by positivity)
  rw [show 2 * ((s + t) / 2) = s + t by ring] at h
  apply le_trans _ h
  convert mul_le_mul_of_nonneg_left hm goldenRatio_pos.le using 1
  ring

lemma product {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x * bits y + y * bits x) / (2 * phi) ≤ bits (x * y) := by
  rcases hx.1.eq_or_lt with rfl | xp
  · simp
  rcases hy.1.eq_or_lt with rfl | yp
  · simp
  have h := two_inputs (neg_nonneg.mpr (log_nonpos hx.1 hx.2))
    (neg_nonneg.mpr (log_nonpos hy.1 hy.2))
  rw [← neg_add, ← log_mul xp.ne' yp.ne'] at h
  simp only [G, X, neg_neg, exp_log xp, exp_log yp, exp_log (mul_pos xp yp), ratio] at h
  have ht := log_pos (by norm_num : (1 : ℝ) < 2)
  have := phi_pos
  unfold bits
  field_simp at h ⊢
  linarith

/- Step 6. -/
lemma equality :
    bits (phi * phi) = (phi * bits phi + phi * bits phi) / (2 * phi) := by
  rw [← sq, square, bits_flip]
  have := phi_pos
  field_simp
  ring

lemma sharp {c : ℝ} (hc : 1 / (2 * phi) < c) :
    bits (phi * phi) < c * (phi * bits phi + phi * bits phi) := by
  rw [equality, div_eq_inv_mul, ← one_div]
  have := phi_pos
  have := bits_pos phi_pos phi_lt
  exact mul_lt_mul_of_pos_right hc (by positivity)

theorem certificate :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      bits (x * y) ≥ (x * bits y + y * bits x) / (2 * phi)) ∧
    bits (phi * phi) = (phi * bits phi + phi * bits phi) / (2 * phi) ∧
    (∀ c : ℝ, 1 / (2 * phi) < c →
      bits (phi * phi) < c * (phi * bits phi + phi * bits phi)) :=
  ⟨fun _ hx _ hy => product hx hy, equality, fun _ hc => sharp hc⟩

end
end Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Golden
