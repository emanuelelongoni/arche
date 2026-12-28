import Mathlib

open Set MeasureTheory Filter
open scoped Topology NNReal Interval

noncomputable section
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
set_option autoImplicit false

abbrev I := Icc (0:ℝ) 1

structure Rope (p w : ℝ → ℝ) : Prop where
  cp : ContinuousOn p I
  cw : ContinuousOn w I
  pp : ∀ x ∈ I, 0 < p x
  pw : ∀ x ∈ I, 0 < w x

def mass (w f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, w x * f x * g x

def energy (p f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, p x * deriv f x * deriv g x

/-- All Lipschitz shapes, including continuous piecewise C¹ shapes. -/
structure Shape (f : ℝ → ℝ) : Prop where
  left : f 0 = 0
  right : f 1 = 0
  lip : ∃ K : ℝ≥0, LipschitzOnWith K f I

structure Mode (p w : ℝ → ℝ) (L : ℝ) (u du : ℝ → ℝ) : Prop where
  left : u 0 = 0
  right : u 1 = 0
  diff : ∀ x ∈ I, HasDerivWithinAt u (du x) I x
  ode : ∀ x ∈ I, HasDerivWithinAt (fun t => p t * du t) (-L * w x * u x) I x

/-- Index zero denotes the first tone. For the bounds it suffices to cover
the interior zero set by at most n positions. -/
structure Tones (p w : ℝ → ℝ) (L : ℕ → ℝ) (u du : ℕ → ℝ → ℝ) : Prop where
  mode : ∀ n, Mode p w (L n) (u n) (du n)
  norm : ∀ n, mass w (u n) (u n) = 1
  pos : ∀ n, 0 < L n
  strict : StrictMono L
  zeros : ∀ n, ∃ z : Fin n → ℝ, ∀ x ∈ Ioo (0:ℝ) 1, u n x = 0 ↔ ∃ k, z k = x

def mix (u : ℕ → ℝ → ℝ) {n : ℕ} (a : Fin n → ℝ) : ℝ → ℝ :=
  fun x => ∑ i : Fin n, a i * u i x

def residual (w : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  f - mix u (fun i : Fin n => mass w f (u i))

variable {p w u du f g : ℝ → ℝ} {L : ℝ}

lemma unit : uIcc (0:ℝ) 1 = I := uIcc_of_le zero_le_one

lemma Shape.cont (h : Shape f) : ContinuousOn f I := h.lip.choose_spec.continuousOn

lemma Shape.ac (h : Shape f) : AbsolutelyContinuousOnInterval f 0 1 :=
  (show LipschitzOnWith _ f (uIcc 0 1) by rw [unit]; exact h.lip.choose_spec).absolutelyContinuousOnInterval

lemma Mode.cont (h : Mode p w L u du) : ContinuousOn u I :=
  fun x hx => (h.diff x hx).continuousWithinAt

lemma Mode.flux (h : Mode p w L u du) : ContinuousOn (fun t => p t * du t) I :=
  fun x hx => (h.ode x hx).continuousWithinAt

lemma Mode.slope (h : Mode p w L u du) (r : Rope p w) : ContinuousOn du I :=
  (h.flux.div r.cp (fun x hx => (r.pp x hx).ne')).congr fun x hx =>
    (mul_div_cancel_left₀ (du x) (r.pp x hx).ne').symm

lemma smooth_of_slope (d : ∀ x ∈ I, HasDerivWithinAt f (g x) I x)
    (c : ContinuousOn g I) : ContDiffOn ℝ 1 f I := by
  have H : ContDiffOn ℝ (0+1) f (Icc 0 1) := by
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun x hx => (d x hx).differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (c.congr fun x hx =>
      (d x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx))
  simpa using H

lemma Mode.shape (h : Mode p w L u du) (r : Rope p w) : Shape u :=
  ⟨h.left, h.right, (smooth_of_slope h.diff (h.slope r)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc⟩

lemma Mode.flux_ac (h : Mode p w L u du) (r : Rope p w) :
    AbsolutelyContinuousOnInterval (fun t => p t * du t) 0 1 := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [unit]
  exact smooth_of_slope h.ode ((continuousOn_const.mul r.cw).mul h.cont)


lemma Shape.ae_diff (h : Shape g) : ∀ᵐ x, x ∈ I → DifferentiableAt ℝ g x :=
  by simpa only [unit] using h.ac.ae_differentiableAt

lemma mass_int (r : Rope p w) (hf : Shape f) (hg : Shape g) :
    IntervalIntegrable (fun x => w x * f x * g x) volume 0 1 :=
  ((r.cw.mul hf.cont).mul hg.cont).intervalIntegrable_of_Icc zero_le_one

lemma energy_int (r : Rope p w) (hf : Shape f) (hg : Shape g) :
    IntervalIntegrable (fun x => p x * deriv f x * deriv g x) volume 0 1 := by
  obtain ⟨K,hK⟩ := hg.lip
  refine ((hf.ac.intervalIntegrable_deriv.continuousOn_mul
    (show ContinuousOn p (uIcc 0 1) by rw [unit]; exact r.cp)).mul_const (K:ℝ)).mono_fun ?_ ?_
  · exact ((hf.ac.intervalIntegrable_deriv.continuousOn_mul
      (show ContinuousOn p (uIcc 0 1) by rw [unit]; exact r.cp)).aestronglyMeasurable.mul
      (measurable_deriv g).aestronglyMeasurable)
  · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖p x * deriv f x * deriv g x‖ ≤ ‖p x * deriv f x * (K:ℝ)‖
    rw [norm_mul, norm_mul (p x * deriv f x) (K:ℝ), Real.norm_of_nonneg K.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitzOn
      (Icc_mem_nhds hx.1 hx.2) hK) (norm_nonneg _)

lemma Mode.green_ac (h : Mode p w L u du) (r : Rope p w)
    (hg : AbsolutelyContinuousOnInterval g 0 1) (g0 : g 0 = 0) (g1 : g 1 = 0) :
    (∫ x in (0:ℝ)..1, p x * du x * deriv g x) = L * mass w u g := by
  rw [(h.flux_ac r).integral_mul_deriv_eq_deriv_mul hg, g0, g1, mul_zero, mul_zero,
    sub_zero, zero_sub, mass, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  intro x hx
  dsimp
  rw [((h.ode x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  ring

lemma Mode.green (h : Mode p w L u du) (r : Rope p w) (hg : Shape g) :
    energy p u g = L * mass w u g := by
  rw [← h.green_ac r hg.ac hg.left hg.right]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  intro x hx
  dsimp
  rw [((h.diff x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]

def signed (u g : ℝ → ℝ) (x : ℝ) := if 0 ≤ u x then g x else -g x

lemma sign_ac (cu : ContinuousOn u I) (hg : Shape g)
    (zero : ∀ x ∈ I, u x = 0 → g x = 0) :
    AbsolutelyContinuousOnInterval (signed u g) 0 1 := by
  obtain ⟨K,hK⟩ := hg.lip
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rw [unit]
  apply LipschitzOnWith.of_dist_le_mul
  suffices ∀ x ∈ I, ∀ y ∈ I, x ≤ y →
      dist (signed u g x) (signed u g y) ≤ K * dist x y by
    intro x hx y hy
    rcases le_total x y with h|h
    · exact this x hx y hy h
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx h
  intro x hx y hy h
  have sub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  have corner (ex : ∃ t ∈ Icc x y, u t = 0) :
      dist (signed u g x) (signed u g y) ≤ K * dist x y := by
    obtain ⟨t,ht,hu⟩ := ex
    have hz := zero t (sub ht) hu
    have hl := hK.dist_le_mul x hx t (sub ht)
    have hr := hK.dist_le_mul t (sub ht) y hy
    rw [hz] at hl hr
    have norm (s : ℝ) : dist (signed u g s) 0 = dist (g s) 0 := by
      unfold signed
      split <;> simp
    refine (dist_triangle _ 0 _).trans ?_
    rw [norm, dist_comm 0, norm, dist_comm (g y) 0]
    refine (add_le_add hl hr).trans ?_
    rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_of_eq (by ring)
  by_cases a : 0 ≤ u x
  · by_cases b : 0 ≤ u y
    · simpa [signed,a,b] using hK.dist_le_mul x hx y hy
    · exact corner (intermediate_value_Icc' h (cu.mono sub) ⟨(not_le.mp b).le,a⟩)
  · by_cases b : 0 ≤ u y
    · exact corner (intermediate_value_Icc h (cu.mono sub) ⟨(not_le.mp a).le,b⟩)
    · simpa [signed,a,b] using hK.dist_le_mul x hx y hy



def invE (e x : ℝ) := (|x|+e)⁻¹

lemma inv_lip {e : ℝ} (he : 0 < e) :
    LipschitzWith ⟨1/e^2,by positivity⟩ (invE e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  have hx : 0 < |x|+e := by positivity
  have hy : 0 < |y|+e := by positivity
  have id : invE e x - invE e y = (|y|-|x|)/((|x|+e)*(|y|+e)) := by
    unfold invE; field_simp; ring
  rw [id, abs_div, abs_of_pos (mul_pos hx hy), abs_sub_comm |y|]
  change _ ≤ 1 / e ^ 2 * |x-y|
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) (by positivity)
    (by rw [sq]; gcongr <;> simp)

def q (e : ℝ) (u g : ℝ → ℝ) (x : ℝ) := signed u g x * invE e (u x)

lemma q_deriv {e x : ℝ} (he : 0 < e) (hu : HasDerivAt u (du x) x)
    (hg : DifferentiableAt ℝ g x) (hq : DifferentiableAt ℝ (q e u g) x)
    (zero : u x = 0 → g x = 0) :
    deriv (g * q e u g) x = 2*deriv g x*q e u g x - du x * (q e u g x)^2 := by
  have calcD (a : ℝ) (ha : u x + a ≠ 0)
      (hs : q e u g =ᶠ[𝓝 x] fun y => g y / (u y + a)) :
      deriv (g * q e u g) x = 2*deriv g x*q e u g x - du x * (q e u g x)^2 := by
    erw [deriv_mul hg hq, hs.deriv_eq, hs.eq_of_nhds,
      (hg.hasDerivAt.div (hu.add_const a) ha).deriv]
    field_simp
    ring
  rcases lt_trichotomy 0 (u x) with h|h|h
  · apply calcD e (by positivity)
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [q,signed,invE,abs_of_pos hy,hy.le,div_eq_mul_inv]
  · simp [deriv_mul hg hq,q,signed,zero h.symm]
  · apply calcD (-e) (by linarith)
    filter_upwards [hu.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [q,signed,ite_eq_right (not_le.mpr hy),invE,abs_of_neg hy,show -u y + e = -(u y + -e) by ring,inv_neg,neg_mul_neg,div_eq_mul_inv]


lemma reg_bound (r : Rope p w) (h : Mode p w L u du) (hg : Shape g)
    (zero : ∀ x ∈ I, u x = 0 → g x = 0) {e : ℝ} (he : 0 < e) :
    L * mass w u (g * q e u g) ≤ energy p g g := by
  have hq : AbsolutelyContinuousOnInterval (q e u g) 0 1 :=
    (sign_ac h.cont hg zero).mul ((inv_lip he).comp_absolutelyContinuousOnInterval (h.shape r).ac)
  have hc := hg.ac.mul hq
  rw [← h.green_ac r hc (by simp [hg.left]) (by simp [hg.right])]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one
    (hc.intervalIntegrable_deriv.continuousOn_mul (by rw [unit]; exact h.flux)) (energy_int r hg hg)
  rw [← restrict_Ioo_eq_restrict_Icc]; apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hg.ae_diff,hq.ae_differentiableAt] with x dg dq hx
  have hx' := Ioo_subset_Icc_self hx
  rw [unit] at dq
  change p x * du x * deriv (g * q e u g) x ≤ p x * deriv g x * deriv g x
  rw [q_deriv he ((h.diff x hx').hasDerivAt (Icc_mem_nhds hx.1 hx.2)) (dg hx') (dq hx') (zero x hx')]
  nlinarith only [mul_nonneg (r.pp x hx').le (sq_nonneg (deriv g x - du x*q e u g x))]

lemma reg_eq (e x : ℝ) :
    w x * u x * (g * q e u g) x = w x * g x * g x * (|u x| / (|u x|+e)) := by
  rw [Pi.mul_apply,q,signed,invE]
  split
  · next hx => rw [abs_of_nonneg hx]; ring
  · next hx => rw [abs_of_neg (not_le.mp hx)]; ring


/-- Jacobi's inequality. Use a signed regularization of g²/u to avoid boundary
quotients and allow even a non-discrete zero set. -/
theorem between (r : Rope p w) (h : Mode p w L u du) (hg : Shape g)
    (zero : ∀ x ∈ I, u x = 0 → g x = 0) : L * mass w g g ≤ energy p g g := by
  have lim : Tendsto (fun e => mass w u (g * q e u g)) (𝓝[>] 0) (𝓝 (mass w g g)) := by
    unfold mass
    simp_rw [reg_eq]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖w x * g x * g x‖) ?_ ?_ (mass_int r hg hg).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
      exact (((r.cw.mul hg.cont).mul hg.cont).mul (h.cont.abs.div
        (h.cont.abs.add (continuousOn_const (c := e))) (fun x _ => by exact (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne'))).intervalIntegrable_of_Icc
          zero_le_one |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
      filter_upwards with x _
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ |u x| / (|u x| + e) by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
    · filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      by_cases hz : u x = 0
      · simp [zero x (Ioc_subset_Icc_self hx) hz]
      · have d : ContinuousAt (fun e => w x*g x*g x*(|u x|/(|u x| + e))) 0 :=
          continuousAt_const.mul (continuousAt_const.div
            (continuousAt_const.add continuousAt_id) (by change |u x| + 0 ≠ 0; simp [hz]))
        simpa [div_self (abs_ne_zero.mpr hz)] using d.continuousWithinAt (s := Ioi 0) |>.tendsto
  exact le_of_tendsto (lim.const_mul L) (eventually_mem_nhdsWithin.mono
    fun _ he => reg_bound r h hg zero he)

end Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
