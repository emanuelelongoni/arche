import Arche.Lessons.Duality.PeanoSchauder

noncomputable section
open Set Filter MeasureTheory intervalIntegral Metric Topology
namespace Arche.Lessons.Duality.BoundaryValues

/-- The kernel `G(t,s) = min(t,s) (1 - max(t,s))`. -/
def G (t s : ℝ) : ℝ := min t s * (1 - max t s)

/-- `v(t) = -∫₀¹ G(t,s) g(s) ds`. -/
def solve (g : ℝ → ℝ) (t : ℝ) : ℝ := -∫ s in (0:ℝ)..1, G t s * g s

/-- The derivative of `solve g`. -/
def slope (g : ℝ → ℝ) (t : ℝ) : ℝ := (∫ s in (0:ℝ)..t, s * g s) - ∫ s in t..1, (1-s) * g s

lemma continuous_G (t : ℝ) : Continuous (G t) := by unfold G; fun_prop

variable {g : ℝ → ℝ}

/-- The integral is divided at `t`. -/
lemma split (hg : Continuous g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    solve g t = -(1-t) * (∫ s in (0:ℝ)..t, s * g s) - t * ∫ s in t..1, (1-s) * g s := by
  have i (a b : ℝ) : IntervalIntegrable (fun s => G t s * g s) volume a b :=
    ((continuous_G t).mul hg).intervalIntegrable a b
  have left : ∫ s in (0:ℝ)..t, G t s * g s = (1-t) * ∫ s in (0:ℝ)..t, s * g s := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [G, min_eq_right hs.2, max_eq_left hs.2]
    ring
  have right : ∫ s in t..1, G t s * g s = t * ∫ s in t..1, (1-s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht.2] at hs
    simp only [G, min_eq_left hs.1, max_eq_right hs.1]
    ring
  rw [solve, ← integral_add_adjacent_intervals (i 0 t) (i t 1), left, right]
  ring

/-- Step 1. `v'' = g` and `v(0) = v(1) = 0`. -/
lemma linear (hg : Continuous g) :
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (solve g) (slope g t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (slope g) (g t) (Icc 0 1) t) ∧
    solve g 0 = 0 ∧ solve g 1 = 0 := by
  have dA (t : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, s * g s) (t * g t) t :=
    (continuous_id.mul hg).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have cB : Continuous fun s => (1-s) * g s := by fun_prop
  have dB (t : ℝ) : HasDerivAt (fun t => ∫ s in t..1, (1-s) * g s) (-((1-t) * g t)) t :=
    integral_hasDerivAt_left (cB.intervalIntegrable _ _) (cB.stronglyMeasurableAtFilter _ _)
      cB.continuousAt
  refine ⟨fun t ht => ?_, fun t _ => ?_, ?_, ?_⟩
  · have d := (((hasDerivAt_id t).const_sub 1).neg.mul (dA t)).sub ((hasDerivAt_id t).mul (dB t))
    -- the terms from the limits of integration cancel
    refine (d.hasDerivWithinAt.congr_deriv ?_).congr (fun s hs => split hg hs) (split hg ht)
    simp only [slope, id, Pi.neg_apply]
    ring
  · refine ((dA t).sub (dB t)).hasDerivWithinAt.congr_deriv ?_
    ring
  · rw [split hg (by simp)]
    simp
  · rw [split hg (by simp)]
    simp

lemma slope_bound {M : ℝ} (bd : ∀ s, |g s| ≤ M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖slope g t‖ ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (bd 0)
  have one : ‖∫ s in (0:ℝ)..t, s * g s‖ ≤ M * |t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs.2.trans ht.2)).trans (bd s)
  have two : ‖∫ s in t..1, (1-s) * g s‖ ≤ M * |1-t| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.2]
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1.trans_lt hs.1])).trans (bd s)
  rw [abs_of_nonneg (by linarith [ht.1])] at one
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at two
  exact (norm_sub_le _ _).trans ((add_le_add one two).trans_eq (by ring))

lemma G_bound {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) : |G t s| ≤ 1 := by
  have a : 0 ≤ min t s := le_min ht.1 hs.1
  have b : min t s ≤ 1 := (min_le_left _ _).trans ht.2
  have c : 0 ≤ 1 - max t s := sub_nonneg.mpr (max_le ht.2 hs.2)
  have d : 1 - max t s ≤ 1 := by linarith [ht.1.trans (le_max_left t s)]
  rw [G, abs_of_nonneg (mul_nonneg a c)]
  exact (mul_le_mul b d c zero_le_one).trans_eq (one_mul 1)

abbrev I := Icc (0:ℝ) 1

/-- The set `K` of the second step. -/
def curves (M : ℝ) : Set C(I,ℝ) :=
  {u | (u 0 = 0 ∧ u 1 = 0) ∧ ∀ s t, dist (u s) (u t) ≤ M * dist s t}

lemma curves_bound {M : ℝ} (hM : 0 ≤ M) {u : C(I,ℝ)} (hu : u ∈ curves M) (t : I) :
    dist (u t) 0 ≤ M := by
  have h := hu.2 t 0
  rw [hu.1.1] at h
  refine h.trans (mul_le_of_le_one_right hM ?_)
  change |t.1 - 0| ≤ 1
  rw [sub_zero, abs_of_nonneg t.2.1]
  exact t.2.2

lemma curves_props {M : ℝ} (hM : 0 ≤ M) :
    (curves M).Nonempty ∧ IsCompact (curves M) ∧ Convex ℝ (curves M) := by
  have ev (t : I) : Continuous fun u : C(I,ℝ) => u t := continuous_eval_const t
  refine ⟨⟨0, ⟨rfl,rfl⟩, fun s t => by simpa using mul_nonneg hM dist_nonneg⟩, ?_, ?_⟩
  · refine PeanoSchauder.compact_of_lipschitz (o := (0:ℝ)) (r := M) (M := M) ?_ hM
      (fun u hu => curves_bound hM hu) (fun u hu => hu.2)
    simp only [curves, ofPred_and, ofPred_forall]
    exact ((isClosed_eq (ev _) continuous_const).inter (isClosed_eq (ev _) continuous_const)).inter
      (isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((ev s).dist (ev t)) continuous_const)
  · intro u hu v hv α β hα hβ sum
    refine ⟨⟨by simp [hu.1.1, hv.1.1], by simp [hu.1.2, hv.1.2]⟩, fun s t => ?_⟩
    have a := hu.2 s t
    have b := hv.2 s t
    rw [Real.dist_eq] at a b ⊢
    have e : (α • u + β • v) s - (α • u + β • v) t = α * (u s - u t) + β * (v s - v t) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    calc _ ≤ α * (M * dist s t) + β * (M * dist s t) := by gcongr
      _ = _ := by rw [← add_mul, sum, one_mul]

/-- The right side `s ↦ f(s,u(s))`, continued by constants outside `[0,1]`. -/
def rhs (f : ℝ → ℝ → ℝ) (u : C(I,ℝ)) (s : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one s : I) (u (projIcc 0 1 zero_le_one s))

variable {f : ℝ → ℝ → ℝ} {M : ℝ}

lemma rhs_continuous (cf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (I ×ˢ univ)) (u : C(I,ℝ)) :
    Continuous (rhs f u) :=
  cf.comp_continuous
    (f := fun s => ((projIcc 0 1 zero_le_one s : I).1, u (projIcc 0 1 zero_le_one s))) ((continuous_subtypeVal.comp continuous_projIcc).prodMk
    (u.continuous.comp continuous_projIcc)) fun s => ⟨(projIcc 0 1 zero_le_one s).2, trivial⟩

/-- Step 2, first half. `T` maps `K` into `K`. -/
lemma operator_maps (cf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (I ×ˢ univ))
    (bd : ∀ t ∈ I, ∀ y, |f t y| ≤ M) (u : C(I,ℝ)) :
    ∃ v : curves M, ∀ t : I, v.1 t = solve (rhs f u) t := by
  obtain ⟨d,_,z,o⟩ := linear (rhs_continuous cf u)
  have b (s) : |rhs f u s| ≤ M := bd _ (projIcc 0 1 zero_le_one s).2 _
  have lip (s t : I) : dist (solve (rhs f u) s) (solve (rhs f u) t) ≤ M * dist s t := by
    rw [dist_eq_norm]
    exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le d
      (fun x hx => slope_bound b hx) t.2 s.2
  exact ⟨⟨⟨fun t => solve (rhs f u) t, continuousOn_iff_continuous_domRestrict.mp
    fun t ht => (d t ht).continuousWithinAt⟩, ⟨z,o⟩, lip⟩, fun _ => rfl⟩

/-- Step 2, second half. Uniformly near functions have uniformly near images. -/
lemma operator_near (hM : 0 ≤ M) (cf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (I ×ˢ univ))
    {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ u ∈ curves M, ∀ v ∈ curves M, dist u v < δ →
      ∀ t ∈ I, dist (solve (rhs f u) t) (solve (rhs f v) t) ≤ ε := by
  have uc := (isCompact_Icc.prod (isCompact_closedBall (0:ℝ) M)).uniformContinuousOn_of_continuous
    (cf.mono (Set.prod_mono (Subset.refl I) (subset_univ _)))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  refine ⟨δ, hδ, fun u hu v hv huv t ht => ?_⟩
  have i (w : C(I,ℝ)) : IntervalIntegrable (fun s => G t s * rhs f w s) volume 0 1 :=
    ((continuous_G t).mul (rhs_continuous cf w)).intervalIntegrable _ _
  unfold solve
  rw [dist_neg_neg, dist_eq_norm, ← intervalIntegral.integral_sub (i u) (i v)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one]
  intro s hs
  rw [← mul_sub, norm_mul]
  have near : ‖rhs f u s - rhs f v s‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply (h (_,_) ⟨Subtype.property _, curves_bound hM hu _⟩ (_,_)
      ⟨Subtype.property _, curves_bound hM hv _⟩ _).le
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ ((ContinuousMap.dist_apply_le_dist _).trans_lt huv)
  exact (mul_le_of_le_one_left (norm_nonneg _) (G_bound ht ⟨hs.1.le,hs.2⟩)).trans near

/-- x.ana.duality.boundary-values.solution. A fixed point of the integral operator with the
kernel `G` solves `u'' = f(t,u)`, `u(0) = u(1) = 0`; `w` is the derivative of `u`. -/
theorem boundary_values (f : ℝ → ℝ → ℝ)
    (cf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Icc 0 1 ×ˢ univ))
    (bd : ∃ M, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |f t y| ≤ M) :
    ∃ u w : ℝ → ℝ, (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (w t) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt w (f t (u t)) (Icc 0 1) t) ∧ u 0 = 0 ∧ u 1 = 0 := by
  obtain ⟨M,bd⟩ := bd
  have hM : 0 ≤ M := (abs_nonneg _).trans (bd 0 (by simp) 0)
  obtain ⟨ne,cpt,cvx⟩ := curves_props hM
  choose T hT using fun u : curves M => operator_maps cf bd u.1
  have cT : Continuous T := by
    apply Metric.continuous_iff.mpr
    intro u ε he
    obtain ⟨δ,hδ,h⟩ := operator_near hM cf (half_pos he)
    refine ⟨δ, hδ, fun v hv => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    apply (ContinuousMap.dist_le (half_pos he).le).mpr
    intro t
    rw [hT, hT]
    exact h _ v.2 _ u.2 hv t t.2
  obtain ⟨u,fix⟩ := Schauder.schauder ne cpt cvx T cT
  obtain ⟨d,d',z,o⟩ := linear (rhs_continuous cf u.1)
  refine ⟨_, _, d, fun t ht => (d' t ht).congr_deriv ?_, z, o⟩
  have h := hT u ⟨t,ht⟩
  rw [fix] at h
  rw [rhs, projIcc_of_mem zero_le_one ht, h]

end Arche.Lessons.Duality.BoundaryValues
