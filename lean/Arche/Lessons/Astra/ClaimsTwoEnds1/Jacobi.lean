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

namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
set_option autoImplicit false

variable {p w f g k : ℝ → ℝ} {B : (ℝ → ℝ) → (ℝ → ℝ) → ℝ}

lemma Shape.add (hf : Shape f) (hg : Shape g) : Shape (f + g) := by
  refine ⟨by simp [hf.left,hg.left], by simp [hf.right,hg.right], ?_⟩
  obtain ⟨C,hC⟩ := hf.lip
  obtain ⟨D,hD⟩ := hg.lip
  refine ⟨C+D, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [NNReal.coe_add,add_mul]
  exact (dist_add_add_le _ _ _ _).trans
    (add_le_add (hC.dist_le_mul x hx y hy) (hD.dist_le_mul x hx y hy))

lemma Shape.smul (hf : Shape f) (c : ℝ) : Shape (c • f) := by
  refine ⟨by simp [hf.left],by simp [hf.right],?_⟩
  obtain ⟨C,hC⟩ := hf.lip
  refine ⟨‖c‖₊*C,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,dist_smul₀,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x hx y hy) (norm_nonneg _)

lemma Shape.sub (hf : Shape f) (hg : Shape g) : Shape (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma Shape.zero : Shape 0 := by
  exact ⟨rfl,rfl,0,LipschitzOnWith.of_dist_le_mul (by simp)⟩

structure Form (B : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) : Prop where
  comm : ∀ f g, B f g = B g f
  add : ∀ {f g k}, Shape f → Shape g → Shape k → B (f+g) k = B f k + B g k
  smul : ∀ c : ℝ, ∀ {f k}, Shape f → Shape k → B (c • f) k = c * B f k

lemma mass_comm (w f g : ℝ → ℝ) : mass w f g = mass w g f := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp; ring

lemma energy_comm (p f g : ℝ → ℝ) : energy p f g = energy p g f := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp; ring

lemma Rope.mass_form (r : Rope p w) : Form (mass w) := by
  refine ⟨mass_comm w, ?_, ?_⟩
  · intro f g k hf hg hk
    unfold mass
    rw [← intervalIntegral.integral_add (mass_int r hf hk) (mass_int r hg hk)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Pi.add_apply,mul_add,add_mul]
  · intro c f k hf hk
    unfold mass
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Pi.smul_apply,smul_eq_mul]; ring

lemma Rope.energy_form (r : Rope p w) : Form (energy p) := by
  refine ⟨energy_comm p, ?_, ?_⟩
  · intro f g k hf hg hk
    unfold energy
    rw [← intervalIntegral.integral_add (energy_int r hf hk) (energy_int r hg hk)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_diff,hg.ae_diff] with x df dg hx
    rw [uIoc_of_le zero_le_one] at hx
    have h := Ioc_subset_Icc_self hx
    rw [deriv_add (df h) (dg h),mul_add,add_mul]
  · intro c f k hf hk
    unfold energy
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_diff] with x df hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [deriv_const_smul c (df (Ioc_subset_Icc_self hx)),smul_eq_mul]
    ring

lemma Form.sub (b : Form B) (hf : Shape f) (hg : Shape g) (hk : Shape k) :
    B (f-g) k = B f k - B g k := by
  simpa [sub_eq_add_neg, b.smul (-1) hg hk] using
    (b.add hf (hg.smul (-1)) hk).trans (congrArg (B f k + ·) (b.smul (-1) hg hk))


lemma Form.pythagoras (b : Form B) (hf : Shape f) (hg : Shape g) (ho : B f g = 0) :
    B (f+g) (f+g) = B f f + B g g := by
  rw [b.add hf hg (hf.add hg),b.comm f (f+g),b.comm g (f+g),b.add hf hg hf,
    b.add hf hg hg,b.comm g f,ho,zero_add,add_zero]

variable {L : ℕ → ℝ} {u du : ℕ → ℝ → ℝ} {n : ℕ}

lemma mix_expand {ι : Type} (b : Form B) (hg : Shape g) (v : ι → ℝ → ℝ)
    (hv : ∀ i, Shape (v i)) (s : Finset ι) :
    Shape (∑ i ∈ s, v i) ∧ B (∑ i ∈ s, v i) g = ∑ i ∈ s, B (v i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨Shape.zero, ?_⟩
    simpa using b.smul 0 Shape.zero hg
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,b.add (hv i) ih.1 hg,ih.2]
    exact ⟨(hv i).add ih.1,rfl⟩

lemma mix_eq (u : ℕ → ℝ → ℝ) (a : Fin n → ℝ) :
    mix u a = ∑ i, a i • u i := by
  ext x
  simp [mix,Finset.sum_apply]

lemma Tones.shape (t : Tones p w L u du) (r : Rope p w) (i : ℕ) :
    Shape (u i) := (t.mode i).shape r

lemma Tones.mix_shape (t : Tones p w L u du) (r : Rope p w) (a : Fin n → ℝ) :
    Shape (mix u a) := by
  rw [mix_eq]
  exact (mix_expand r.mass_form Shape.zero (fun i => a i • u i)
    (fun i => (t.shape r i).smul (a i)) Finset.univ).1

lemma Form.mix_left (b : Form B) (r : Rope p w) (t : Tones p w L u du) (a : Fin n → ℝ)
    (hg : Shape g) : B (mix u a) g = ∑ i, a i * B (u i) g := by
  rw [mix_eq,(mix_expand b hg (fun i => a i • u i)
    (fun i => (t.shape r i).smul (a i)) Finset.univ).2]
  exact Finset.sum_congr rfl fun i _ => b.smul _ (t.shape r i) hg

lemma Tones.orth (t : Tones p w L u du) (r : Rope p w) {i j : ℕ} (h : i ≠ j) :
    mass w (u i) (u j) = 0 ∧ energy p (u i) (u j) = 0 := by
  have H := energy_comm p (u i) (u j)
  rw [(t.mode i).green r (t.shape r j),(t.mode j).green r (t.shape r i),
    mass_comm w (u j) (u i)] at H
  have hz := (mul_eq_zero.mp (show (L i - L j)*mass w (u i) (u j) = 0 by
    rw [sub_mul,H,sub_self])).resolve_left (sub_ne_zero.mpr (t.strict.injective.ne h))
  exact ⟨hz,by rw [(t.mode i).green r (t.shape r j),hz,mul_zero]⟩

lemma Tones.project (t : Tones p w L u du) (r : Rope p w) (a : Fin n → ℝ) (i : Fin n) :
    mass w (mix u a) (u i) = a i := by
  rw [r.mass_form.mix_left r t a (t.shape r i),Finset.sum_eq_single i]
  · rw [t.norm,mul_one]
  · exact fun j _ h => by rw [(t.orth r (Fin.val_ne_of_ne h)).1,mul_zero]
  · simp

lemma Tones.mass_mix (t : Tones p w L u du) (r : Rope p w) (a : Fin n → ℝ) :
    mass w (mix u a) (mix u a) = ∑ i, a i ^ 2 := by
  rw [r.mass_form.mix_left r t a (t.mix_shape r a)]
  apply Finset.sum_congr rfl
  intro i _
  rw [mass_comm,t.project r a i,sq]

lemma Tones.energy_mix (t : Tones p w L u du) (r : Rope p w) (a : Fin n → ℝ) :
    energy p (mix u a) (mix u a) = ∑ i : Fin n, L i * a i ^ 2 := by
  rw [r.energy_form.mix_left r t a (t.mix_shape r a)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(t.mode i).green r (t.mix_shape r a),mass_comm,t.project r a i]
  ring


lemma residual_shape (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (n : ℕ) :
    Shape (residual w u f n) := hf.sub (t.mix_shape r _)

lemma residual_mode (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (i : Fin n) :
    mass w (residual w u f n) (u i) = 0 ∧ energy p (residual w u f n) (u i) = 0 := by
  have H : mass w (residual w u f n) (u i) = 0 := by
    rw [residual,r.mass_form.sub hf (t.mix_shape r _) (t.shape r i),t.project r _ i,sub_self]
  exact ⟨H, by rw [energy_comm,(t.mode i).green r (residual_shape r t hf n),mass_comm,H,mul_zero]⟩

lemma residual_mix (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (a : Fin n → ℝ) :
    mass w (residual w u f n) (mix u a) = 0 ∧ energy p (residual w u f n) (mix u a) = 0 := by
  constructor
  · rw [mass_comm,r.mass_form.mix_left r t a (residual_shape r t hf n)]
    exact Finset.sum_eq_zero fun i _ => by rw [mass_comm,(residual_mode r t hf i).1,mul_zero]
  · rw [energy_comm,r.energy_form.mix_left r t a (residual_shape r t hf n)]
    exact Finset.sum_eq_zero fun i _ => by rw [energy_comm,(residual_mode r t hf i).2,mul_zero]

lemma residual_orth (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (n : ℕ) :
    energy p f (residual w u f n) = energy p (residual w u f n) (residual w u f n) := by
  let a := fun i : Fin n => mass w f (u i)
  have H := r.energy_form.sub hf (t.mix_shape r a) (residual_shape r t hf n)
  rw [energy_comm p (mix u a), (residual_mix r t hf a).2,sub_zero] at H
  exact H.symm

lemma energy_residual (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (n : ℕ) :
    energy p (residual w u f n) (residual w u f n) =
      energy p f f - ∑ i : Fin n, L i * mass w f (u i) ^ 2 := by
  let a := fun i : Fin n => mass w f (u i)
  have H := r.energy_form.pythagoras (residual_shape r t hf n) (t.mix_shape r a)
    (residual_mix r t hf a).2
  rw [show residual w u f n + mix u a = f from sub_add_cancel _ _,t.energy_mix r a] at H
  exact eq_sub_of_add_eq H.symm

lemma residual_le (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (n : ℕ) :
    energy p (residual w u f n) (residual w u f n) ≤ energy p f f := by
  rw [energy_residual r t hf]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (t.pos i).le (sq_nonneg _))

lemma Tones.low (t : Tones p w L u du) (r : Rope p w) (a : Fin n → ℝ) :
    energy p (mix u a) (mix u a) ≤ L n * mass w (mix u a) (mix u a) := by
  rw [t.energy_mix r a,t.mass_mix r a,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (t.strict i.isLt).le (sq_nonneg _)

lemma Tones.low_strict (t : Tones p w L u du) (r : Rope p w) (a : Fin n → ℝ) (ha : a ≠ 0) :
    energy p (mix u a) (mix u a) < L n * mass w (mix u a) (mix u a) := by
  rw [t.energy_mix r a,t.mass_mix r a,Finset.mul_sum]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  exact Finset.sum_lt_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (t.strict i.isLt).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right (t.strict j.isLt) (sq_pos_of_ne_zero hj)⟩


def evaluate (u : ℕ → ℝ → ℝ) (z : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun a k => mix u a (z k)
  map_add' := by
    intro a b
    ext k
    simp [mix,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    ext k
    simp [mix,mul_assoc,Finset.mul_sum]

lemma zero_extend (hg : Shape g) (v : ℝ → ℝ) (z : Fin n → ℝ)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, v x = 0 ↔ ∃ k, z k = x) (h : ∀ k, g (z k) = 0) :
    ∀ x ∈ I, v x = 0 → g x = 0 := by
  intro x hx hv
  rcases hx.1.eq_or_lt with he|hl
  · rw [← he,hg.left]
  rcases hx.2.eq_or_lt with he|hr
  · rw [he,hg.right]
  obtain ⟨k,rfl⟩ := (hz x ⟨hl,hr⟩).mp hv
  exact h k

/-- Interpolation at the next tone's nodes is a square system. A nonzero
kernel vector would give conflicting strict and weak energy bounds. -/
lemma fit (r : Rope p w) (t : Tones p w L u du) (z : Fin n → ℝ)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, u n x = 0 ↔ ∃ k, z k = x) :
    Function.Surjective (evaluate u z) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hm := t.mix_shape r a
  have hb := between r (t.mode n) hm (zero_extend hm _ z hz (fun k => congrFun ha k))
  exact by_contra fun h => (t.low_strict r a h).not_ge hb

theorem every_shape (r : Rope p w) (t : Tones p w L u du) (hf : Shape f) (n : ℕ) :
    let y := residual w u f n
    L n * mass w y y ≤ energy p y y ∧ mass w y y ≤ energy p f f / L n := by
  intro y
  have hy : Shape y := residual_shape r t hf n
  obtain ⟨z,hz⟩ := t.zeros n
  obtain ⟨a,ha⟩ := fit r t z hz (fun k => -y (z k))
  have hm := t.mix_shape r a
  have hs := hy.add hm
  have hb := between r (t.mode n) hs (zero_extend hs _ z hz (by
    intro k
    have H : mix u a (z k) = -y (z k) := congrFun ha k
    rw [Pi.add_apply,H,add_neg_cancel]))
  obtain ⟨h1,h2⟩ := residual_mix r t hf a
  rw [r.mass_form.pythagoras hy hm h1,r.energy_form.pythagoras hy hm h2,mul_add] at hb
  have he : L n * mass w y y ≤ energy p y y := by linarith only [hb,t.low r a]
  refine ⟨he,(le_div_iff₀ (t.pos n)).mpr ?_⟩
  rw [mul_comm]
  exact he.trans (residual_le r t hf n)

end Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi



namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
set_option autoImplicit false

/-- Uniform pointwise control with an adjustable balance of mass and energy. -/
lemma point_bound {p w : ℝ → ℝ} (r : Rope p w) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℝ), Shape f → ∀ s ∈ I, ∀ δ : ℝ, 0 < δ →
      f s ^ 2 ≤ K * (δ * energy p f f + mass w f f / δ) := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn (fun x => min (p x) (w x)) I from fun x hx => (r.cp x hx).min (r.cw x hx))
  let m := min (p z) (w z)
  have hm : 0 < m := lt_min (r.pp z hz) (r.pw z hz)
  refine ⟨m⁻¹, inv_pos.mpr hm, ?_⟩
  intro f hf s hs δ hδ
  have sub : uIcc 0 s ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hs.1,unit]
    exact Icc_subset_Icc le_rfl hs.2
  have hac := (hf.ac.mul hf.ac).mono sub
  let F := fun x => δ * (p x * deriv f x * deriv f x) + (w x * f x * f x) / δ
  have hE := (energy_int r hf hf).const_mul δ
  have hM := (mass_int r hf hf).div_const δ
  have hF : IntervalIntegrable F volume 0 1 := hE.add hM
  rw [le_inv_mul_iff₀ hm]
  calc
    m * f s ^ 2 = ∫ x in (0:ℝ)..s, m * deriv (f * f) x := by
      rw [intervalIntegral.integral_const_mul, hac.integral_deriv_eq_sub]
      simp [hf.left,sq]
    _ ≤ ∫ x in (0:ℝ)..s, F x := by
      apply intervalIntegral.integral_mono_ae_restrict hs.1
        (hac.intervalIntegrable_deriv.const_mul m) (hF.mono_set sub)
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hf.ae_diff] with x hd hx
      have hx' : x ∈ I := ⟨hx.1,hx.2.trans hs.2⟩
      have h : m ≤ min (p x) (w x) := hmin hx'
      obtain ⟨hp,hw⟩ := le_min_iff.mp h
      change m * deriv (f * f) x ≤ F x
      rw [deriv_mul (hd hx') (hd hx')]
      unfold F
      rw [add_comm (δ * _), ← sub_le_iff_le_add,le_div_iff₀ hδ]
      nlinarith only [mul_nonneg hm.le (sq_nonneg (δ * deriv f x - f x)),
        mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (δ * deriv f x)),
        mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (f x))]
    _ ≤ ∫ x in (0:ℝ)..1, F x := by
      apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 _ hF
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' := Ioc_subset_Icc_self hx
      change 0 ≤ F x
      unfold F
      rw [mul_assoc (p x),mul_assoc (w x),← sq,← sq]
      have hp := r.pp x hx'
      have hw := r.pw x hx'
      positivity
    _ = _ := by
      unfold F
      rw [intervalIntegral.integral_add hE hM,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div]
      rfl

end Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi

