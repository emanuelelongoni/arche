import Mathlib
open Set Real Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Bounded

abbrev D := Ioc (0 : ℝ) 1

/-- p is the flux x u'(x), with derivatives from within the interval. -/
def Sol (u p : ℝ → ℂ) :=
  ∀ x ∈ D, HasDerivWithinAt u (p x / x) D x ∧ HasDerivWithinAt p (-5 * u x) D x

def Bdd (u : ℝ → ℂ) := ∃ b B : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 ≤ B ∧ ∀ x ∈ Ioc 0 b, ‖u x‖ ≤ B

variable {u p v q : ℝ → ℂ}

/-- Subtraction of the logarithm with the flux frozen at x leaves a
uniformly bounded derivative on [x,b]. -/
lemma vanish (s : Sol u p) (bnd : Bdd u) : Tendsto p (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,B,hb,bb,hB,bound⟩ := bnd
  have inD : Ioc 0 b ⊆ D := fun _ hx => ⟨hx.1,hx.2.trans bb⟩
  have L (x : ℝ) (hx : x ∈ Ioc 0 b) :
      ‖p x‖ * (log b - log x) ≤ 5*B*b + (B+B) := by
    have sub : Icc x b ⊆ Ioc 0 b := fun t ht => ⟨hx.1.trans_le ht.1,ht.2⟩
    have lip (t : ℝ) (ht : t ∈ Icc x b) : ‖p t - p x‖ ≤ 5*B * t := by
      have e := (convex_Ioc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun z => -5 * u z) (C := 5*B)
        (fun z hz => (s z (inD hz)).2.mono inD)
        (fun z hz => by
          rw [norm_mul,norm_neg]
          norm_num
          exact bound z hz) hx (sub ht)
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at e
      exact e.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hx.1.le) (by positivity))
    let w := fun t : ℝ => u t - p x * (log t : ℂ)
    have dw (t : ℝ) (ht : t ∈ Icc x b) :
        HasDerivWithinAt w ((p t - p x) / t) (Icc x b) t := by
      have d := (Real.hasDerivAt_log (sub ht).1.ne').ofReal_comp.const_mul (p x)
      convert ((s t (inD (sub ht))).1.mono (sub.trans inD)).sub d.hasDerivWithinAt using 1
      push_cast; ring
    have e := (convex_Icc x b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => (p t - p x) / t) (C := 5*B) dw
      (fun t ht => by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub ht).1]
        exact (div_le_iff₀ (sub ht).1).mpr (lip t ht))
      (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.2)] at e
    have aux := norm_sub_le (u b - u x) (w b - w x)
    rw [show u b - u x - (w b - w x) = p x * ((log b - log x : ℝ) : ℂ) by
      unfold w; push_cast; ring,norm_mul,Complex.norm_real,Real.norm_eq_abs] at aux
    have e' := (norm_sub_le (u b) (u x)).trans (add_le_add (bound b ⟨hb,le_rfl⟩) (bound x hx))
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (log b-log x)) (norm_nonneg (p x)),hx.1]
  have top : Tendsto (fun x => log b - log x) (𝓝[>] 0) atTop :=
    by rw [tendsto_atTop]; intro k; filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (log b-k))] with x hx; linarith
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop top (a := 5*B*b + (B+B)))
  filter_upwards [Ioc_mem_nhdsGT hb,top.eventually (eventually_gt_atTop 0)] with x hx h
  exact (le_div_iff₀ h).mpr (L x hx)

lemma product (h : Bdd u) (e : Tendsto p (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => u x * p x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,B,hb,_,_,bound⟩ := h
  apply squeeze_zero_norm' (a := fun x => B * ‖p x‖)
  · filter_upwards [Ioc_mem_nhdsGT hb] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg _)
  · simpa using e.norm.const_mul B

lemma wronskian (s : Sol u p) (t : Sol v q) (bu : Bdd u) (bv : Bdd v) :
    ∀ x ∈ D, u x * q x = v x * p x := by
  let w := fun x => u x * q x - v x * p x
  have dw (x) (hx : x ∈ D) : HasDerivWithinAt w 0 D x := by
    convert (((s x hx).1.mul (t x hx).2).sub ((t x hx).1.mul (s x hx).2)) using 1
    ring
  have lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    simpa [w] using (product bu (vanish t bv)).sub (product bv (vanish s bu))
  intro x hx
  apply sub_eq_zero.mp
  have lim' : Tendsto w (𝓝[>] 0) (𝓝 (w x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with y hy
    have e := (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0:ℂ)) (C := 0) dw (fun _ _ => by simp) hy hx
    simpa [sub_eq_zero] using e
  exact tendsto_nhds_unique lim' lim

lemma unique (s : Sol u p) (t : Sol v q) (a : u 1 = v 1) (b : p 1 = q 1) :
    EqOn u v D := by
  intro x hx
  let F := fun (t : ℝ) (z : ℂ × ℂ) => (z.2 / (t:ℂ), -5 * z.1)
  have xp := hx.1
  let K : NNReal := ⟨max x⁻¹ 5, by positivity⟩
  have lip (y) (hy : y ∈ Ioc x 1) : LipschitzOnWith K (F y) univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z _ w _
    have yp := xp.trans hy.1
    rw [Prod.dist_eq, Prod.dist_eq]
    change max (dist (z.2 / (y:ℂ)) (w.2 / (y:ℂ))) (dist (-5 * z.1) (-5 * w.1)) ≤
      max x⁻¹ 5 * max (dist z.1 w.1) (dist z.2 w.2)
    apply max_le
    · rw [dist_eq_norm, ← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp,
          div_eq_inv_mul, ← dist_eq_norm]
      exact mul_le_mul ((show y⁻¹ ≤ x⁻¹ by simpa using one_div_le_one_div_of_le xp hy.1.le).trans
        (le_max_left _ _)) (le_max_right _ _) dist_nonneg (by positivity)
    · rw [dist_eq_norm, ← mul_sub,norm_mul,norm_neg,← dist_eq_norm]
      exact mul_le_mul (by norm_num) (le_max_left _ _) dist_nonneg (by positivity)
  have d {u p : ℝ → ℂ} (s : Sol u p) (y) (hy : y ∈ D) :
      HasDerivWithinAt (fun y => (u y,p y)) (F y (u y,p y)) D y :=
    (s y hy).1.prodMk (s y hy).2
  have sub : Icc x 1 ⊆ D := fun y hy => ⟨xp.trans_le hy.1,hy.2⟩
  have nh (y) (hy : y ∈ Ioc x 1) : D ∈ 𝓝[≤] y :=
    Filter.mem_of_superset (Ioc_mem_nhdsLE (xp.trans hy.1)) (fun _ hz => ⟨hz.1,hz.2.trans hy.2⟩)
  have eq := ODE_solution_unique_of_mem_Icc_left (v := F) (s := fun _ => univ)
    (f := fun y => (u y,p y)) (g := fun y => (v y,q y)) lip
    (fun y hy => ((d s y (sub hy)).mono sub).continuousWithinAt)
    (fun y hy => (d s y (sub (Ioc_subset_Icc_self hy))).mono_of_mem_nhdsWithin (nh y hy))
    (fun _ _ => mem_univ _)
    (fun y hy => ((d t y (sub hy)).mono sub).continuousWithinAt)
    (fun y hy => (d t y (sub (Ioc_subset_Icc_self hy))).mono_of_mem_nhdsWithin (nh y hy))
    (fun _ _ => mem_univ _) (by simp [a,b])
  exact congrArg Prod.fst (eq (left_mem_Icc.mpr hx.2))

lemma scale (t : Sol v q) (c : ℂ) : Sol (fun x => c * v x) (fun x => c * q x) := by
  intro x hx
  constructor
  · convert (t x hx).1.const_mul c using 1; ring
  · convert (t x hx).2.const_mul c using 1; ring

theorem certificate (u du v dv : ℝ → ℂ)
    (su : ∀ x ∈ D, HasDerivWithinAt u (du x) D x ∧
      HasDerivWithinAt (fun y : ℝ => (y:ℂ) * du y) (-5 * u x) D x)
    (sv : ∀ x ∈ D, HasDerivWithinAt v (dv x) D x ∧
      HasDerivWithinAt (fun y : ℝ => (y:ℂ) * dv y) (-5 * v x) D x)
    (bu : Bdd u) (bv : Bdd v) :
    (∀ x ∈ D, (x:ℂ) * (u x * dv x - du x * v x) = 0) ∧
    ((∃ c : ℂ, ∀ x ∈ D, u x = c * v x) ∨ (∃ c : ℂ, ∀ x ∈ D, v x = c * u x)) := by
  let p := fun x : ℝ => (x:ℂ) * du x
  let q := fun x : ℝ => (x:ℂ) * dv x
  have s : Sol u p := by
    intro x hx
    rw [show p x / x = du x by unfold p; have := hx.1; field_simp]
    exact su x hx
  have t : Sol v q := by
    intro x hx
    rw [show q x / x = dv x by unfold q; have := hx.1; field_simp]
    exact sv x hx
  have w := wronskian s t bu bv
  constructor
  · intro x hx
    have e := w x hx
    unfold p q at e
    linear_combination e
  have e := w 1 ⟨zero_lt_one,le_rfl⟩
  by_cases h : v 1 ≠ 0
  · left
    refine ⟨u 1 / v 1, unique s (scale t _) (by field_simp) ?_⟩
    dsimp only
    field_simp
    linear_combination -e
  by_cases j : q 1 ≠ 0
  · left
    refine ⟨p 1 / q 1, unique s (scale t _) ?_ (by field_simp)⟩
    dsimp only
    field_simp
    linear_combination e
  · right
    exact ⟨0,unique t (scale s 0) (by simp [not_ne_iff.mp h]) (by simp [not_ne_iff.mp j])⟩

end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Bounded
