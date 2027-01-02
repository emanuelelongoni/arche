import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
The triangle inequality and convexity of the unit ball, and four ways to measure a step in the plane.
-/

namespace Arche.Lessons.First.W5Near.UnitBall

open NormMetric Filter Topology

section Ball
variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- `B` contains with any two of its points `v, w` all points `(1-s)v + sw` with `0 ≤ s ≤ 1`. The
weights are real numbers, read as scalars in `𝕜`. -/
def IsConvex (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] (B : Set V) : Prop :=
  ∀ v ∈ B, ∀ w ∈ B, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ((1 - s : ℝ) : 𝕜) • v + (s : 𝕜) • w ∈ B

/-- The vectors of length at most one. -/
def ball (N : V → ℝ) : Set V := {v | N v ≤ 1}

theorem smul_nonneg {N : V → ℝ} (hs : ∀ (t : 𝕜) v, N (t • v) = ‖t‖ * N v) {r : ℝ} (hr : 0 ≤ r)
    (v : V) : N ((r : 𝕜) • v) = r * N v := by
  rw [hs, RCLike.norm_of_nonneg hr]

/-- Step 1. If `N` is a norm, then `B` is convex. -/
theorem convex_of_norm {N : V → ℝ} (h : IsNorm 𝕜 N) : IsConvex 𝕜 (ball N) := by
  intro v hv w hw s h0 h1
  have h1' : 0 ≤ 1 - s := by linarith
  calc N (((1 - s : ℝ) : 𝕜) • v + (s : 𝕜) • w)
      ≤ (1 - s) * N v + s * N w := by
        rw [← smul_nonneg h.smul h1', ← smul_nonneg h.smul h0]; exact h.add_le _ _
    _ ≤ (1 - s) * 1 + s * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hv h1') (mul_le_mul_of_nonneg_left hw h0)
    _ = 1 := by ring

/-- Step 2. If `B` is convex, then `N` obeys the triangle inequality. -/
theorem triangle_of_convex {N : V → ℝ} (hn : ∀ v, 0 ≤ N v) (h0 : ∀ v, N v = 0 → v = 0)
    (hs : ∀ (t : 𝕜) v, N (t • v) = ‖t‖ * N v) (hB : IsConvex 𝕜 (ball N)) (v w : V) :
    N (v + w) ≤ N v + N w := by
  by_cases hv : v = 0
  · subst hv; simpa using hn 0
  by_cases hw : w = 0
  · subst hw; simpa using hn 0
  have ha : 0 < N v := lt_of_le_of_ne (hn v) fun h => hv (h0 v h.symm)
  have hb : 0 < N w := lt_of_le_of_ne (hn w) fun h => hw (h0 w h.symm)
  set a := N v with hadef
  set b := N w with hbdef
  have hab : 0 < a + b := by positivity
  -- The vectors `v/a` and `w/b` lie in `B`.
  have ma : (((a⁻¹ : ℝ) : 𝕜) • v) ∈ ball N :=
    (by rw [smul_nonneg hs (by positivity), ← hadef, inv_mul_cancel₀ ha.ne'] : N _ = 1).le
  have mb : (((b⁻¹ : ℝ) : 𝕜) • w) ∈ ball N :=
    (by rw [smul_nonneg hs (by positivity), ← hbdef, inv_mul_cancel₀ hb.ne'] : N _ = 1).le
  -- The average of the two with the weights `a/(a+b)` and `b/(a+b)`.
  have avg : (((a + b)⁻¹ : ℝ) : 𝕜) • (v + w) =
      ((1 - b / (a + b) : ℝ) : 𝕜) • (((a⁻¹ : ℝ) : 𝕜) • v) +
        ((b / (a + b) : ℝ) : 𝕜) • (((b⁻¹ : ℝ) : 𝕜) • w) := by
    rw [smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, smul_add]
    congr 3
    · field_simp; ring
    · field_simp
  have m : N ((((a + b)⁻¹ : ℝ) : 𝕜) • (v + w)) ≤ 1 := by
    rw [avg]
    exact hB _ ma _ mb _ (by positivity) ((div_le_one hab).mpr (by linarith))
  rwa [smul_nonneg hs (by positivity), inv_mul_eq_div, div_le_one hab] at m

/-- Step 3, first sentence: for `r > 0` we have `v/r ∈ B` if and only if `r ≥ N v`. -/
theorem mem_ball_iff {N : V → ℝ} (hs : ∀ (t : 𝕜) v, N (t • v) = ‖t‖ * N v) {r : ℝ} (hr : 0 < r)
    (v : V) : ((r⁻¹ : ℝ) : 𝕜) • v ∈ ball N ↔ N v ≤ r := by
  change N _ ≤ 1 ↔ _
  rw [smul_nonneg hs (by positivity), inv_mul_eq_div, div_le_one hr]

/-- Certifies `ana.near.unit-ball.proof`, parts (a) and (b). -/
theorem unitBall (N : V → ℝ) (hn : ∀ v, 0 ≤ N v) (h0 : ∀ v, N v = 0 → v = 0)
    (hs : ∀ (t : 𝕜) v, N (t • v) = ‖t‖ * N v) :
    (IsNorm 𝕜 N ↔ IsConvex 𝕜 (ball N)) ∧
      ∀ v, IsGLB {r : ℝ | 0 < r ∧ ((r⁻¹ : ℝ) : 𝕜) • v ∈ ball N} (N v) := by
  refine ⟨⟨convex_of_norm, fun hB => ⟨hn, h0, hs, triangle_of_convex hn h0 hs hB⟩⟩, fun v => ?_⟩
  have e : {r : ℝ | 0 < r ∧ ((r⁻¹ : ℝ) : 𝕜) • v ∈ ball N} = {r | 0 < r ∧ N v ≤ r} := by
    ext r
    exact and_congr_right fun hr => mem_ball_iff hs hr v
  rw [e]
  refine ⟨fun r hr => hr.2, fun m hm => le_of_forall_pos_le_add fun ε hε => ?_⟩
  exact hm ⟨by linarith [hn v], by linarith⟩

end Ball

/-! ### Four ways to measure a step in the plane -/

section Plane

noncomputable def one (v : ℝ × ℝ) : ℝ := |v.1| + |v.2|
noncomputable def two (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)
noncomputable def sup (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|
noncomputable def star (v : ℝ × ℝ) : ℝ := (√|v.1| + √|v.2|) ^ 2

theorem one_isNorm : IsNorm ℝ one := by
  refine ⟨fun v => by unfold one; positivity, fun v h => ?_, fun t v => ?_, fun v w => ?_⟩
  · unfold one at h
    exact Prod.ext (abs_eq_zero.mp (by linarith [abs_nonneg v.1, abs_nonneg v.2]))
      (abs_eq_zero.mp (by linarith [abs_nonneg v.1, abs_nonneg v.2]))
  · simp [one, abs_mul, mul_add]
  · simp only [one, Prod.fst_add, Prod.snd_add]
    linarith [abs_add_le v.1 w.1, abs_add_le v.2 w.2]

theorem two_isNorm : IsNorm ℝ two := by
  refine ⟨fun v => Real.sqrt_nonneg _, fun v h => ?_, fun t v => ?_, fun v w => ?_⟩
  · rw [two, Real.sqrt_eq_zero (by positivity)] at h
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
      (pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
  · simp only [two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t)]
    congr 1; ring
  · -- the inequality of Cauchy and Schwarz
    have cs : v.1 * w.1 + v.2 * w.2 ≤ two v * two w := by
      rw [two, two, ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (v.1 * w.2 - v.2 * w.1)])
    have hv : two v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hw : two w ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    nlinarith

theorem sup_isNorm : IsNorm ℝ sup := by
  refine ⟨fun v => (abs_nonneg _).trans (le_max_left _ _), fun v h => ?_, fun t v => ?_,
    fun v w => ?_⟩
  · have h1 : |v.1| ≤ 0 := h ▸ le_max_left |v.1| |v.2|
    have h2 : |v.2| ≤ 0 := h ▸ le_max_right |v.1| |v.2|
    exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
  · simp [sup, abs_mul, mul_max_of_nonneg]
  · refine max_le ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_)
    · exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- The fourth formula is `0` only for `v = 0`, and it grows in proportion. -/
theorem star_laws : (∀ v, 0 ≤ star v) ∧ (∀ v, star v = 0 → v = 0) ∧
    ∀ (t : ℝ) v, star (t • v) = ‖t‖ * star v := by
  refine ⟨fun v => sq_nonneg _, fun v h => ?_, fun t v => ?_⟩
  · have h' : √|v.1| + √|v.2| = 0 := pow_eq_zero_iff two_ne_zero |>.mp h
    have h1 : √|v.1| = 0 := by linarith [Real.sqrt_nonneg |v.1|, Real.sqrt_nonneg |v.2|]
    have h2 : √|v.2| = 0 := by linarith [Real.sqrt_nonneg |v.1|, Real.sqrt_nonneg |v.2|]
    rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · simp only [star, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      Real.sqrt_mul (abs_nonneg t), Real.norm_eq_abs]
    rw [← mul_add, mul_pow, Real.sq_sqrt (abs_nonneg t)]

/-- `‖v‖_∞ ≤ ‖v‖₂ ≤ ‖v‖₁ ≤ 2 ‖v‖_∞`. -/
theorem chain (v : ℝ × ℝ) : sup v ≤ two v ∧ two v ≤ one v ∧ one v ≤ 2 * sup v := by
  refine ⟨max_le ?_ ?_, ?_, ?_⟩
  · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg v.2])
  · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg v.1])
  · refine Real.sqrt_le_iff.mpr ⟨by unfold one; positivity, ?_⟩
    unfold one
    nlinarith [sq_abs v.1, sq_abs v.2, mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]
  · unfold one sup
    linarith [le_max_left |v.1| |v.2|, le_max_right |v.1| |v.2|]

theorem comb_mem {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (h0 : (0 : ℝ × ℝ) ∈ S) {P Q : ℝ × ℝ}
    (hP : P ∈ S) (hQ : Q ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • P + b • Q ∈ S := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ![a, b, 1 - a - b] i := by
    intro i _; fin_cases i <;> simp <;> linarith
  have := hS.sum_mem (t := Finset.univ) (w := ![a, b, 1 - a - b]) (z := ![P, Q, 0]) h
    (by simp [Fin.sum_univ_three]) (by intro i _; fin_cases i <;> simp [hP, hQ, h0])
  simpa [Fin.sum_univ_three] using this

theorem norm_ball_convex {N : ℝ × ℝ → ℝ} (h : IsNorm ℝ N) : Convex ℝ (ball N) := by
  rw [convex_iff_forall_pos]
  intro v hv w hw a b ha hb hab
  have := convex_of_norm h v hv w hw b hb.le (by linarith)
  rwa [show 1 - b = a by linarith] at this

/-- The unit ball of the sum of the absolute values is the square with the corners `(±1,0), (0,±1)`. -/
theorem ball_one : ball one = convexHull ℝ {((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1), (0, -1)} := by
  apply subset_antisymm
  · rintro ⟨x, y⟩ (h : |x| + |y| ≤ 1)
    set S := convexHull ℝ {((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1), (0, -1)}
    have hS : Convex ℝ S := convex_convexHull ℝ _
    have m1 : ((1 : ℝ), (0 : ℝ)) ∈ S := subset_convexHull ℝ _ (by simp)
    have m2 : ((-1 : ℝ), (0 : ℝ)) ∈ S := subset_convexHull ℝ _ (by simp)
    have m3 : ((0 : ℝ), (1 : ℝ)) ∈ S := subset_convexHull ℝ _ (by simp)
    have m4 : ((0 : ℝ), (-1 : ℝ)) ∈ S := subset_convexHull ℝ _ (by simp)
    have m0 : (0 : ℝ × ℝ) ∈ S := by
      have := hS m1 m2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext <;> norm_num
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
      convert comb_mem hS m0 m1 m3 hx hy h using 1; ext <;> simp
    · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
      convert comb_mem hS m0 m1 m4 hx (neg_nonneg.mpr hy) h using 1; ext <;> simp
    · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
      convert comb_mem hS m0 m2 m3 (neg_nonneg.mpr hx) hy h using 1; ext <;> simp
    · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
      convert comb_mem hS m0 m2 m4 (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) h using 1
      ext <;> simp
  · refine convexHull_min ?_ (norm_ball_convex one_isNorm)
    rintro v (rfl | rfl | rfl | rfl) <;> simp [ball, one]

/-- The unit ball of the larger absolute value is the square with the corners `(±1,±1)`. -/
theorem ball_sup : ball sup = convexHull ℝ {((1 : ℝ), (1 : ℝ)), (1, -1), (-1, 1), (-1, -1)} := by
  apply subset_antisymm
  · rintro ⟨x, y⟩ (h : max |x| |y| ≤ 1)
    obtain ⟨⟨x0, x1⟩, y0, y1⟩ := (max_le_iff.mp h).imp abs_le.mp abs_le.mp
    set S := convexHull ℝ {((1 : ℝ), (1 : ℝ)), (1, -1), (-1, 1), (-1, -1)}
    have hS : Convex ℝ S := convex_convexHull ℝ _
    have m : ∀ s : ℝ, s = 1 ∨ s = -1 → (s, y) ∈ S := by
      intro s hs
      have p : (s, (1 : ℝ)) ∈ S := subset_convexHull ℝ _ (by rcases hs with rfl | rfl <;> simp)
      have q : (s, (-1 : ℝ)) ∈ S := subset_convexHull ℝ _ (by rcases hs with rfl | rfl <;> simp)
      convert hS p q (by linarith : 0 ≤ (1 + y) / 2) (by linarith : 0 ≤ (1 - y) / 2) (by ring)
        using 1
      ext <;> simp <;> ring
    convert hS (m 1 (.inl rfl)) (m (-1) (.inr rfl)) (by linarith : 0 ≤ (1 + x) / 2)
      (by linarith : 0 ≤ (1 - x) / 2) (by ring) using 1
    ext <;> simp <;> ring
  · refine convexHull_min ?_ (norm_ball_convex sup_isNorm)
    rintro v (rfl | rfl | rfl | rfl) <;> simp [ball, sup]

/-- The unit ball of the root of the sum of the squares is the round disc. -/
theorem ball_two : ball two = {v | v.1 ^ 2 + v.2 ^ 2 ≤ 1} := by
  ext v
  exact Real.sqrt_le_one

/-- The sides of the star bend inwards. Between two different points of the side in the first
quadrant every point has a value above `1`, so it lies outside the star. -/
theorem side_bends {v w : ℝ × ℝ} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2)
    (h1 : star v = 1) (h2 : star w = 1) (hne : v ≠ w) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) :
    1 < star ((1 - s) • v + s • w) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨x', y'⟩ := w
  simp only at hv hw
  have root : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → star (a, b) = 1 → √a + √b = 1 := by
    intro a b ha hb h
    rw [star, abs_of_nonneg ha, abs_of_nonneg hb] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp h
  have r1 := root hv.1 hv.2 h1
  have r2 := root hw.1 hw.2 h2
  -- The square is strictly convex, so the root of an average exceeds the average of the roots.
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → √a ≠ √b →
      (1 - s) * √a + s * √b < √((1 - s) * a + s * b) := by
    intro a b ha hb hab
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < s * (1 - s) * (√a - √b) ^ 2 :=
      mul_pos (mul_pos s0 (by linarith)) (by have := sub_ne_zero.mpr hab; positivity)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hx : √x ≠ √x' := by
    intro e
    refine hne (Prod.ext ((Real.sqrt_inj hv.1 hw.1).mp e) ((Real.sqrt_inj hv.2 hw.2).mp ?_))
    linarith
  have hy : √y ≠ √y' := fun e => hx (by linarith)
  have kx := key hv.1 hw.1 hx
  have ky := key hv.2 hw.2 hy
  have t0 : 0 ≤ 1 - s := by linarith
  have gx : 0 ≤ (1 - s) * x + s * x' := by have := hv.1; have := hw.1; positivity
  have gy : 0 ≤ (1 - s) * y + s * y' := by have := hv.2; have := hw.2; positivity
  simp only [star, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, abs_of_nonneg gx, abs_of_nonneg gy]
  have : 1 < √((1 - s) * x + s * x') + √((1 - s) * y + s * y') := by
    have e : (1 - s) * (√x + √y) + s * (√x' + √y') = 1 := by rw [r1, r2]; ring
    linarith
  exact one_lt_pow₀ this two_ne_zero

theorem star_values : star (1, 0) = 1 ∧ star (0, 1) = 1 ∧ star (1, 1) = 4 ∧
    star (1 / 2, 1 / 2) = 2 := by
  refine ⟨by simp [star], by simp [star], by norm_num [star], ?_⟩
  have : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  simp only [star, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith

/-- Certifies `ana.near.eg-three-lengths`. -/
theorem fourLengths :
    -- three norms, with the values at `(3,4)`
    (IsNorm ℝ one ∧ IsNorm ℝ two ∧ IsNorm ℝ sup) ∧
    (one (3, 4) = 7 ∧ two (3, 4) = 5 ∧ sup (3, 4) = 4) ∧
    -- their unit balls, each inside the next
    (ball one = convexHull ℝ {((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1), (0, -1)} ∧
      ball two = {v | v.1 ^ 2 + v.2 ^ 2 ≤ 1} ∧
      ball sup = convexHull ℝ {((1 : ℝ), (1 : ℝ)), (1, -1), (-1, 1), (-1, -1)}) ∧
    (ball one ⊆ ball two ∧ ball two ⊆ ball sup) ∧
    (∀ v, sup v ≤ two v ∧ two v ≤ one v ∧ one v ≤ 2 * sup v) ∧
    -- they are equivalent, and have the same convergent sequences
    (Equivalent sup two ∧ Equivalent sup one ∧ Equivalent two one) ∧
    (∀ x v, (ConvergesTo sup x v ↔ ConvergesTo two x v) ∧
      (ConvergesTo sup x v ↔ ConvergesTo one x v)) ∧
    -- the fourth formula has the first two laws, and is no norm
    ((∀ v, 0 ≤ star v) ∧ (∀ v, star v = 0 → v = 0) ∧ ∀ (t : ℝ) v, star (t • v) = ‖t‖ * star v) ∧
    (star (1, 0) = 1 ∧ star (0, 1) = 1 ∧ star (1, 1) = 4 ∧ star (1 / 2, 1 / 2) = 2) ∧
    ¬ IsNorm ℝ star ∧ ((1 / 2, 1 / 2) : ℝ × ℝ) ∉ ball star ∧ ¬ IsConvex ℝ (ball star) ∧
    -- the sides of the star bend inwards: the first quadrant, and the reflections in the axes
    (∀ v w : ℝ × ℝ, 0 ≤ v.1 ∧ 0 ≤ v.2 → 0 ≤ w.1 ∧ 0 ≤ w.2 → star v = 1 → star w = 1 → v ≠ w →
      ∀ s : ℝ, 0 < s → s < 1 → 1 < star ((1 - s) • v + s • w)) ∧
    ∀ x y : ℝ, star (-x, y) = star (x, y) ∧ star (x, -y) = star (x, y) := by
  have e1 : Equivalent sup two := ⟨1, 2, one_pos, two_pos, fun v => by
    obtain ⟨a, b, c⟩ := chain v; constructor <;> linarith⟩
  have e2 : Equivalent sup one := ⟨1, 2, one_pos, two_pos, fun v => by
    obtain ⟨a, b, c⟩ := chain v; constructor <;> linarith⟩
  have e3 : Equivalent two one := ⟨1, 2, one_pos, two_pos, fun v => by
    obtain ⟨a, b, c⟩ := chain v; constructor <;> linarith⟩
  obtain ⟨s1, s2, s3, s4⟩ := star_values
  have hno : ¬ IsNorm ℝ star := fun h => by
    have := h.add_le (1, 0) (0, 1)
    rw [Prod.mk_add_mk, add_zero, zero_add, s1, s2, s3] at this
    norm_num at this
  refine ⟨⟨one_isNorm, two_isNorm, sup_isNorm⟩, ⟨by norm_num [one], ?_, by norm_num [sup]⟩,
    ⟨ball_one, ball_two, ball_sup⟩,
    ⟨fun v hv => (chain v).2.1.trans hv, fun v hv => (chain v).1.trans hv⟩, chain, ⟨e1, e2, e3⟩,
    fun x v => ⟨e1.convergesTo_iff sup_isNorm.nonneg two_isNorm.nonneg x v,
      e2.convergesTo_iff sup_isNorm.nonneg one_isNorm.nonneg x v⟩,
    star_laws, ⟨s1, s2, s3, s4⟩, hno, ?_, fun hc => ?_,
    fun v w hv hw h1 h2 hne s s0 s1 => side_bends hv hw h1 h2 hne s0 s1,
    fun x y => by simp [star]⟩
  · rw [two, show ((3 : ℝ), (4 : ℝ)).1 ^ 2 + ((3 : ℝ), (4 : ℝ)).2 ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · change ¬ star _ ≤ 1
    rw [s4]; norm_num
  · have hl := star_laws
    exact hno ((unitBall star hl.1 hl.2.1 hl.2.2).1.mpr hc)

end Plane

end Arche.Lessons.First.W5Near.UnitBall
