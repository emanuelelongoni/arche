import Mathlib

open Set Real Filter Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Flow
noncomputable section

/-- The state determines the rate on the visited values, even at interval endpoints. -/
theorem one_film (I : Set ℝ) (hI : Convex ℝ I) (x v : ℝ → ℝ)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t) (pos : ∀ t ∈ I, 0 < v t) :
    ∃! f : (x '' I) → ℝ, ∀ t (ht : t ∈ I), v t = f ⟨x t,mem_image_of_mem x ht⟩ := by
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (f' := v) hI
    (fun t ht => (dx t ht).continuousWithinAt)
    (fun t ht => (dx t (interior_subset ht)).mono interior_subset)
    (fun t ht => pos t (interior_subset ht))
  choose time inside val using fun y : x '' I => show ∃ t ∈ I, x t = y.val from y.property
  refine ⟨fun y => v (time y), ?_, ?_⟩
  · intro t ht
    let y : x '' I := ⟨x t, mem_image_of_mem x ht⟩
    exact congrArg v (hm.injOn ht (inside y) (val y).symm)
  · intro g hg
    funext y
    have e : (⟨x (time y),mem_image_of_mem x (inside y)⟩ : x '' I) = y :=
      Subtype.ext (val y)
    exact (congrArg g e).symm.trans (hg (time y) (inside y)).symm

def height (k h t : ℝ) := (max (√h - k/2*t) 0)^2
def duration (k h : ℝ) := (2/k)*√h

/-- The positive part squared is differentiable at the join too. -/
lemma positive_square (u : ℝ) :
    HasDerivAt (fun z : ℝ => (max z 0)^2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const u ((0:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    rw [max_eq_right (le_of_lt hz)]
  · rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun z : ℝ => max z 0) := by fun_prop
    have H := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [max_self,mul_zero]
    apply H.congr'
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    rcases hz.lt_or_gt with h|h
    · simp [slope_def_field,max_eq_right h.le]
    · simp [slope_def_field,max_eq_left h.le,sq,h.ne']
  · rw [max_eq_left h.le]
    have d : HasDerivAt (fun z : ℝ => z^2) (2*u) u := by
      simpa using (hasDerivAt_id' u).fun_pow 2
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    rw [max_eq_left (le_of_lt hz)]

lemma drain (k h t : ℝ) :
    HasDerivAt (height k h) (-k * √(height k h t)) t := by
  have dx : HasDerivAt (fun s : ℝ => √h - k/2*s) (-(k/2)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (k/2)).const_sub (√h)
  unfold height
  rw [Real.sqrt_sq (le_max_right _ _)]
  convert (positive_square _).comp t dx using 1
  ring

def Motion (k h : ℝ) (x : ℝ → ℝ) :=
  x 0 = h ∧ ∀ t ∈ Ici (0:ℝ), 0 ≤ x t ∧ HasDerivWithinAt x (-k * √(x t)) (Ici 0) t

lemma exists_motion {k h : ℝ} (hh : 0 ≤ h) : Motion k h (height k h) := by
  refine ⟨?_,fun t _ => ⟨sq_nonneg _, (drain k h t).hasDerivWithinAt⟩⟩
  simp [height, max_eq_left (sqrt_nonneg h),sq_sqrt hh]

/-- Two forward solutions cannot separate because the speed is antitone. -/
lemma unique {x y : ℝ → ℝ} {k h : ℝ} (hk : 0 < k)
    (hx : Motion k h x) (hy : Motion k h y) : EqOn x y (Ici 0) := by
  let f (t : ℝ) := (x t - y t)^2
  let v (t : ℝ) := 2*(x t - y t)*(-k*√(x t) - -k*√(y t))
  have d (t) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt f (v t) (Ici 0) t := by
    simpa [f,v] using (((hx.2 t ht).2.sub (hy.2 t ht).2).fun_pow 2)
  have nonpos (t : ℝ) : v t ≤ 0 := by
    unfold v
    rcases le_total (x t) (y t) with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (sub_nonneg.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt h) (by linarith)))
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (sub_nonpos.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt h) (by linarith)))
  have anti := antitoneOn_of_hasDerivWithinAt_nonpos (f' := v) (convex_Ici (0:ℝ))
    (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).mono interior_subset)
    (fun t _ => nonpos t)
  intro t ht
  have le := anti self_mem_Ici ht ht
  simp only [f,hx.1,hy.1,sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)] at le
  nlinarith [sq_nonneg (x t - y t)]

def First (x : ℝ → ℝ) (a t : ℝ) := IsLeast {s | 0 ≤ s ∧ x s = a} t

lemma first {k h a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hh : a ≤ h)
    {x : ℝ → ℝ} (hx : Motion k h x) : First x a ((2/k)*(√h - √a)) := by
  have eq := unique hk hx (exists_motion (ha.trans hh))
  have hn : 0 ≤ (2/k)*(√h - √a) := mul_nonneg (by positivity)
    (sub_nonneg.mpr (sqrt_le_sqrt hh))
  constructor
  · refine ⟨hn, ?_⟩
    rw [eq hn, height, show √h - k/2*((2/k)*(√h - √a)) = √a by field_simp; ring,
      max_eq_left (sqrt_nonneg a),sq_sqrt ha]
  · rintro s ⟨hs,he⟩
    rw [eq hs,height] at he
    have e := congrArg Real.sqrt he
    rw [Real.sqrt_sq (le_max_right _ _)] at e
    have le := (le_max_left (√h - k/2*s) 0).trans_eq e
    field_simp
    linarith

theorem certificate :
    (∀ (I : Set ℝ), Convex ℝ I → ∀ x v : ℝ → ℝ,
      (∀ t ∈ I, HasDerivWithinAt x (v t) I t) → (∀ t ∈ I, 0 < v t) →
      ∃! f : (x '' I) → ℝ, ∀ t (ht : t ∈ I), v t = f ⟨x t,mem_image_of_mem x ht⟩) ∧
    ∀ k h : ℝ, 0 < k → 0 ≤ h →
      (∃ x, Motion k h x) ∧ (∃ y, Motion k (4*h) y) ∧
      (∀ x, Motion k h x → First x 0 (duration k h)) ∧
      (∀ y, Motion k (4*h) y → First y h (duration k h)) := by
  refine ⟨one_film, ?_⟩
  intro k h hk hh
  refine ⟨⟨_,exists_motion hh⟩,⟨_,exists_motion (by positivity)⟩,?_,?_⟩
  · intro x hx
    simpa [duration] using first hk le_rfl hh hx
  · intro y hy
    have e := first hk hh (by linarith : h ≤ 4*h) hy
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by norm_num,
      show 2*√h - √h = √h by ring] at e
    exact e

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Flow
