import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme

set_option autoImplicit false

/-!
A hexagon as a unit ball: the norm `h(x,y) = max(|x|, |y|, |x-y|)` on the plane, its unit ball, its
comparison with the larger absolute value, and walks with six steps.
-/

namespace Arche.Lessons.First.W5Near.Hexagon

open NormMetric

noncomputable def h (v : ℝ × ℝ) : ℝ := max (max |v.1| |v.2|) |v.1 - v.2|
noncomputable def sup (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

theorem h_le {v : ℝ × ℝ} {r : ℝ} : h v ≤ r ↔ |v.1| ≤ r ∧ |v.2| ≤ r ∧ |v.1 - v.2| ≤ r := by
  rw [h, max_le_iff, max_le_iff, and_assoc]

/-- Part (a). Each of the three numbers obeys the triangle inequality, and so does the largest. -/
theorem h_isNorm : IsNorm ℝ h := by
  have b : ∀ v, |v.1| ≤ h v ∧ |v.2| ≤ h v ∧ |v.1 - v.2| ≤ h v := fun v => h_le.mp le_rfl
  refine ⟨fun v => (abs_nonneg _).trans (b v).1, fun v h0 => ?_, fun t v => ?_, fun v w => ?_⟩
  · have := b v
    rw [h0] at this
    exact Prod.ext (abs_nonpos_iff.mp this.1) (abs_nonpos_iff.mp this.2.1)
  · simp only [h, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub, abs_mul, Real.norm_eq_abs,
      mul_max_of_nonneg _ _ (abs_nonneg t)]
  · obtain ⟨v1, v2, v3⟩ := b v
    obtain ⟨w1, w2, w3⟩ := b w
    refine h_le.mpr ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith), ?_⟩
    calc |(v + w).1 - (v + w).2| = |(v.1 - v.2) + (w.1 - w.2)| := by
          rw [Prod.fst_add, Prod.snd_add]; ring_nf
      _ ≤ |v.1 - v.2| + |w.1 - w.2| := abs_add_le _ _
      _ ≤ h v + h w := by linarith

/-! ### Part (b) -/

/-- The six corners. -/
def corners : Set (ℝ × ℝ) := {(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)}

/-- The unit ball is the intersection of three strips. -/
theorem three_strips : {v | h v ≤ 1} = {v | |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ |v.1 - v.2| ≤ 1} :=
  Set.ext fun _ => h_le

/-- The third strip cuts off the corners `(1,-1)` and `(-1,1)` of the square. The line `x - y = 1`
meets the square in the segment from `(0,-1)` to `(1,0)`, the line `x - y = -1` in the segment from
`(-1,0)` to `(0,1)`. -/
theorem cuts :
    {v : ℝ × ℝ | |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ v.1 - v.2 = 1} = segment ℝ (0, -1) (1, 0) ∧
    {v : ℝ × ℝ | |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ v.1 - v.2 = -1} = segment ℝ (-1, 0) (0, 1) := by
  constructor <;> ext ⟨x, y⟩ <;> simp only [Set.mem_ofPred_eq, segment, abs_le] <;> constructor
  · rintro ⟨⟨-, h1⟩, ⟨h2, -⟩, h3⟩
    exact ⟨1 - x, x, by linarith, by linarith, by ring, by ext <;> simp; linarith⟩
  · rintro ⟨a, b, ha, hb, hab, e⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, -⟩, ⟨-, h2⟩, h3⟩
    exact ⟨1 - y, y, by linarith, by linarith, by ring, by ext <;> simp; linarith⟩
  · rintro ⟨a, b, ha, hb, hab, e⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem ball_convex : Convex ℝ {v | h v ≤ 1} := by
  intro v hv w hw a b ha hb hab
  calc h (a • v + b • w) ≤ h (a • v) + h (b • w) := h_isNorm.add_le _ _
    _ = a * h v + b * h w := by
        rw [h_isNorm.smul, h_isNorm.smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
    _ = 1 := by linarith

theorem corner_mem {v : ℝ × ℝ} (hv : v ∈ corners) : h v ≤ 1 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [h]

/-- What remains of the square is the convex hull of the six corners. A point lies in one of six
triangles, each with two neighbouring corners and the point `0`. -/
theorem ball_eq : {v | h v ≤ 1} = convexHull ℝ corners := by
  apply subset_antisymm
  · rintro ⟨x, y⟩ hv
    obtain ⟨h1, h2, h3⟩ := h_le.mp hv
    simp only [abs_le] at h1 h2 h3
    have hS : Convex ℝ (convexHull ℝ corners) := convex_convexHull ℝ _
    have m : ∀ c ∈ corners, c ∈ convexHull ℝ corners := fun c hc => subset_convexHull ℝ _ hc
    have m0 : (0 : ℝ × ℝ) ∈ convexHull ℝ corners := by
      have := hS (m (1, 0) (by simp [corners])) (m (-1, 0) (by simp [corners]))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext <;> norm_num
    have tri : ∀ P ∈ corners, ∀ Q ∈ corners, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
        a • P + b • Q ∈ convexHull ℝ corners := by
      intro P hP Q hQ a b ha hb hab
      rcases eq_or_lt_of_le (add_nonneg ha hb) with e | e
      · have ea : a = 0 := by linarith
        have eb : b = 0 := by linarith
        simpa [ea, eb] using m0
      · have hd := hS (m P hP) (m Q hQ) (div_nonneg ha e.le) (div_nonneg hb e.le)
          (by field_simp)
        have := hS hd m0 e.le (by linarith : 0 ≤ 1 - (a + b)) (by ring)
        convert this using 1
        rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ e.ne',
          mul_div_cancel₀ _ e.ne']
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rcases le_total x y with hxy | hxy
      · convert tri (1, 1) (by simp [corners]) (0, 1) (by simp [corners]) x (y - x) hx
          (by linarith) (by linarith) using 1
        ext <;> simp
      · convert tri (1, 1) (by simp [corners]) (1, 0) (by simp [corners]) y (x - y) hy
          (by linarith) (by linarith) using 1
        ext <;> simp
    · convert tri (1, 0) (by simp [corners]) (0, -1) (by simp [corners]) x (-y) hx
        (by linarith) (by linarith) using 1
      ext <;> simp
    · convert tri (-1, 0) (by simp [corners]) (0, 1) (by simp [corners]) (-x) y (by linarith)
        hy (by linarith) using 1
      ext <;> simp
    · rcases le_total x y with hxy | hxy
      · convert tri (-1, -1) (by simp [corners]) (-1, 0) (by simp [corners]) (-y) (y - x)
          (by linarith) (by linarith) (by linarith) using 1
        ext <;> simp
      · convert tri (-1, -1) (by simp [corners]) (0, -1) (by simp [corners]) (-x) (x - y)
          (by linarith) (by linarith) (by linarith) using 1
        ext <;> simp
  · exact convexHull_min (fun _ => corner_mem) ball_convex

/-- The six points are the corners: exactly the points of the ball that lie on no open segment
between two points of the ball. -/
theorem corners_eq : Set.extremePoints ℝ {v | h v ≤ 1} = corners := by
  apply subset_antisymm
  · rw [ball_eq]; exact extremePoints_convexHull_subset
  · intro c hc
    refine mem_extremePoints.mpr ⟨corner_mem hc, ?_⟩
    rintro ⟨x, y⟩ hv ⟨x', y'⟩ hw ⟨a, b, ha, hb, hab, e⟩
    obtain ⟨h1, h2, h3⟩ := h_le.mp hv
    obtain ⟨k1, k2, k3⟩ := h_le.mp hw
    simp only [abs_le] at h1 h2 h3 k1 k2 k3
    obtain rfl : a = 1 - b := by linarith
    -- An average of two numbers `≤ 1` with positive weights is `1` only if both are `1`.
    have top : ∀ {p q : ℝ}, p ≤ 1 → q ≤ 1 → (1 - b) * p + b * q = 1 → p = 1 ∧ q = 1 := by
      intro p q hp hq hpq
      constructor
      · refine le_antisymm hp (not_lt.mp fun hlt => ?_)
        nlinarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hq)]
      · refine le_antisymm hq (not_lt.mp fun hlt => ?_)
        nlinarith [mul_pos hb (sub_pos.mpr hlt), mul_nonneg ha.le (sub_nonneg.mpr hp)]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e1, e2⟩ := e
    · have p := top h1.2 k1.2 e1
      have q := top h3.2 k3.2 (by linarith)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [p.1, p.2, q.1, q.2]
    · have p := top h1.2 k1.2 e1
      have q := top h2.2 k2.2 e2
      exact ⟨⟨p.1, q.1⟩, p.2, q.2⟩
    · have p := top h2.2 k2.2 e2
      have q := top (p := y - x) (q := y' - x') (by linarith) (by linarith) (by linarith)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [p.1, p.2, q.1, q.2]
    · have p := top (p := -x) (q := -x') (by linarith) (by linarith) (by linarith)
      have q := top (p := y - x) (q := y' - x') (by linarith) (by linarith) (by linarith)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [p.1, p.2, q.1, q.2]
    · have p := top (p := -x) (q := -x') (by linarith) (by linarith) (by linarith)
      have q := top (p := -y) (q := -y') (by linarith) (by linarith) (by linarith)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [p.1, p.2, q.1, q.2]
    · have p := top (p := -y) (q := -y') (by linarith) (by linarith) (by linarith)
      have q := top h3.2 k3.2 (by linarith)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [p.1, p.2, q.1, q.2]

/-! ### Part (c) -/

theorem best_constants : IsLeast {C : ℝ | ∀ v, h v ≤ C * sup v} 2 ∧
    IsGreatest {c : ℝ | ∀ v, c * sup v ≤ h v} 1 := by
  refine ⟨⟨fun v => ?_, fun C hC => ?_⟩, fun v => ?_, fun c hc => ?_⟩
  · have a : |v.1| ≤ sup v := le_max_left _ _
    have b : |v.2| ≤ sup v := le_max_right _ _
    have := abs_nonneg v.1
    exact h_le.mpr ⟨by linarith, by linarith, (abs_sub _ _).trans (by linarith)⟩
  · have := hC (1, -1)
    norm_num [h, sup] at this
    exact this
  · rw [one_mul]; exact le_max_left _ _
  · have := hc (1, 0)
    norm_num [h, sup] at this
    exact this

/-! ### Part (d) -/

/-- The six steps. -/
def Step (s : ℤ × ℤ) : Prop :=
  s = (1, 0) ∨ s = (-1, 0) ∨ s = (0, 1) ∨ s = (0, -1) ∨ s = (1, 1) ∨ s = (-1, -1)

/-- One can walk from `(0,0)` to `p` with `k` steps. -/
def Walk (k : ℕ) (p : ℤ × ℤ) : Prop :=
  ∃ l : List (ℤ × ℤ), l.length = k ∧ (∀ s ∈ l, Step s) ∧ l.sum = p

/-- The same formula for integers. -/
def hInt (p : ℤ × ℤ) : ℤ := max (max |p.1| |p.2|) |p.1 - p.2|

/-- A point of the plane with integer coordinates. -/
def toPlane (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

theorem h_toPlane (p : ℤ × ℤ) : h (toPlane p) = hInt p := by
  simp only [h, hInt, toPlane]
  push_cast
  rfl

/-- Each step has the length `1`. So after `k` steps one is at a point of length at most `k`. -/
theorem walk_le {k : ℕ} {p : ℤ × ℤ} (w : Walk k p) : h (toPlane p) ≤ k := by
  obtain ⟨l, rfl, hl, rfl⟩ := w
  induction l with
  | nil => simp [h, toPlane]
  | cons s l ih =>
    have hs : h (toPlane s) = 1 := by
      rcases hl s (by simp) with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [h, toPlane]
    have e : toPlane (s :: l).sum = toPlane s + toPlane l.sum := by
      simp [toPlane, List.sum_cons]
    have := ih fun t ht => hl t (by simp [ht])
    rw [e, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [h_isNorm.add_le (toPlane s) (toPlane l.sum)]

/-- From every point other than `(0,0)` one step lowers `h` by one, with the cases of the prose. -/
theorem one_step {p : ℤ × ℤ} (hp : p ≠ 0) : ∃ s, Step s ∧ hInt (p - s) = hInt p - 1 := by
  obtain ⟨x, y⟩ := p
  have hp' : ¬ (x = 0 ∧ y = 0) := fun e => hp (by rw [e.1, e.2]; rfl)
  simp only [hInt, Prod.mk_sub_mk, Prod.exists, Step, Prod.mk.injEq, abs_eq_max_neg]
  by_cases h1 : 0 < x ∧ 0 < y
  · exact ⟨1, 1, by simp, by omega⟩
  by_cases h2 : x < 0 ∧ y < 0
  · exact ⟨-1, -1, by simp, by omega⟩
  by_cases h3 : 0 < x ∧ y ≤ 0
  · exact ⟨1, 0, by simp, by omega⟩
  by_cases h4 : x ≤ 0 ∧ 0 < y
  · exact ⟨0, 1, by simp, by omega⟩
  by_cases h5 : x < 0 ∧ y = 0
  · exact ⟨-1, 0, by simp, by omega⟩
  · exact ⟨0, -1, by simp, by omega⟩

/-- `h(x,y)` steps are enough. -/
theorem walk_exists (k : ℕ) : ∀ p, hInt p = k → Walk k p := by
  induction k with
  | zero =>
    rintro ⟨x, y⟩ hp
    simp only [hInt, abs_eq_max_neg] at hp
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    exact ⟨[], rfl, by simp, by rw [hx, hy]; rfl⟩
  | succ k ih =>
    intro p hp
    have p0 : p ≠ 0 := by rintro rfl; simp [hInt] at hp; omega
    obtain ⟨s, hs, e⟩ := one_step p0
    obtain ⟨l, hl, hst, hsum⟩ := ih (p - s) (by rw [e, hp]; push_cast; ring)
    refine ⟨s :: l, by simp [hl], ?_, by rw [List.sum_cons, hsum, add_sub_cancel]⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    exacts [hs, hst t ht]

/-- Certifies `x.ana.near.hexagon.solution`, parts (a) to (d). -/
theorem hexagon :
    IsNorm ℝ h ∧
    ({v | h v ≤ 1} = convexHull ℝ corners ∧ Set.extremePoints ℝ {v | h v ≤ 1} = corners) ∧
    (IsLeast {C : ℝ | ∀ v, h v ≤ C * sup v} 2 ∧ IsGreatest {c : ℝ | ∀ v, c * sup v ≤ h v} 1) ∧
    ∀ x y : ℤ, IsLeast {r : ℝ | ∃ k : ℕ, (k : ℝ) = r ∧ Walk k (x, y)} (h ((x : ℝ), (y : ℝ))) := by
  refine ⟨h_isNorm, ⟨ball_eq, corners_eq⟩, best_constants, fun x y => ⟨?_, ?_⟩⟩
  · have h0 : 0 ≤ hInt (x, y) := (abs_nonneg _).trans (le_max_right _ _)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
    have e : h (toPlane (x, y)) = k := by rw [h_toPlane, hk]; simp
    exact ⟨k, e.symm, walk_exists k _ hk⟩
  · rintro r ⟨k, rfl, w⟩
    have e : h (toPlane (x, y)) ≤ k := walk_le w
    rwa [toPlane] at e

end Arche.Lessons.First.W5Near.Hexagon
