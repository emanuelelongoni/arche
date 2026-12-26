import Arche.Lessons.Convex.Extreme
import TauCeti.Analysis.Convex.Caratheodory

/-! Certificate for `geo.helly.false-corners-closed.witness`: the convex hull of a circle and of two
points above and below a point of this circle. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N10Helly.FalseCornersClosed
open Metric Set Filter Topology
open Arche.Lessons.Convex.Extreme (corners)

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The circle. -/
def K : Set Space := {v | (v 0 - 1) ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0}

/-- The two tips. -/
def p : Space := !₂[0, 0, 1]
def p' : Space := !₂[0, 0, -1]

def C : Set Space := convexHull ℝ (insert p (insert p' K))

lemma space_ext {v w : Space} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i <;> assumption

lemma compact_K : IsCompact K := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  · refine (isBounded_closedBall (x := (!₂[1, 0, 0] : Space)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs, sq_abs]
    simp [hv.1, hv.2]

/-- By `geo.helly.compact-hull` the set `C` is compact. -/
lemma compact_C : IsCompact C := ((compact_K.insert p').insert p).convexHull

lemma zero_mem : (0 : Space) ∈ K := by simp [K]

/-- The points over the disc `D` with the boundary `π(K)`. -/
def shadow : Set Space := {v | (v 0 - 1) ^ 2 + v 1 ^ 2 ≤ 1}

lemma convex_shadow : Convex ℝ shadow := by
  intro x hx y hy s t hs ht hst
  have hx : (x 0 - 1) ^ 2 + x 1 ^ 2 ≤ 1 := hx
  have hy : (y 0 - 1) ^ 2 + y 1 ^ 2 ≤ 1 := hy
  obtain rfl : t = 1 - s := by linarith
  change ((s • x + (1 - s) • y) 0 - 1) ^ 2 + (s • x + (1 - s) • y) 1 ^ 2 ≤ 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 1 - y 1)), mul_nonneg hs (sub_nonneg.2 hx),
    mul_nonneg ht (sub_nonneg.2 hy)]

/-- The projection carries `C` into `D`, since it carries `K`, `p` and `p'` into it. -/
lemma C_shadow : C ⊆ shadow := by
  refine convexHull_min ?_ convex_shadow
  rintro v (rfl | rfl | hv)
  · simp [shadow, p]
  · simp [shadow, p']
  · exact hv.1.le

/-- Points on the boundary of the disc are extreme. -/
lemma rim {a b x y x' y' : ℝ} (q : (a - 1) ^ 2 + b ^ 2 = 1) (h : (x - 1) ^ 2 + y ^ 2 ≤ 1)
    (h' : (x' - 1) ^ 2 + y' ^ 2 ≤ 1) (e : 2 * a = x + x') (f : 2 * b = y + y') : x = a ∧ y = b := by
  have k : (x - x') ^ 2 + (y - y') ^ 2 ≤ 0 := by
    obtain rfl : a = (x + x') / 2 := by linarith
    obtain rfl : b = (y + y') / 2 := by linarith
    nlinarith
  have k0 : x - x' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')])
  have k1 : y - y' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')])
  constructor <;> linarith

/-- A point of `C` is `λ k + μ p + ν p'` with `k` in the hull of `K`. -/
lemma parts {x : Space} (hx : x ∈ C) : ∃ k ∈ convexHull ℝ K, ∃ l m n : ℝ,
    0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ l + m + n = 1 ∧ x = l • k + m • p + n • p' := by
  rw [C, convexHull_insert (insert_nonempty _ _), convexHull_insert ⟨0, zero_mem⟩, mem_convexJoin] at hx
  obtain ⟨_, rfl, z, hz, a, b, ha, hb, hab, rfl⟩ := hx
  obtain ⟨_, rfl, k, hk, c, d, hc, hd, hcd, rfl⟩ := mem_convexJoin.1 hz
  refine ⟨k, hk, b * d, a, b * c, by positivity, ha, by positivity, ?_, by module⟩
  linear_combination hab + b * hcd

lemma hull_K {k : Space} (hk : k ∈ convexHull ℝ K) : k ∈ shadow ∧ k 2 = 0 := by
  have : k ∈ shadow ∩ {v : Space | v 2 = 0} := by
    refine convexHull_min (t := shadow ∩ {v : Space | v 2 = 0})
      (fun v (hv : v ∈ K) => ⟨hv.1.le, hv.2⟩)
      (convex_shadow.inter ?_) hk
    intro x hx y hy s t _ _ _
    have hx : x 2 = 0 := hx
    have hy : y 2 = 0 := hy
    simp [hx, hy]
  exact this

/-- If a point `x ∈ C` lies over a point `q ≠ 0` of the circle, then `λ = 1`, so `x = q`. -/
lemma over_rim {q x : Space} (hq : q ∈ K) (h0 : q ≠ 0) (hx : x ∈ C) (e0 : x 0 = q 0)
    (e1 : x 1 = q 1) : x = q := by
  obtain ⟨k, hk, l, m, n, hl, hm, hn, sum, rfl⟩ := parts hx
  obtain ⟨hk, k2⟩ := hull_K hk
  have hk : (k 0 - 1) ^ 2 + k 1 ^ 2 ≤ 1 := hk
  have f0 : l * k 0 = q 0 := by simpa [p, p'] using e0
  have f1 : l * k 1 = q 1 := by simpa [p, p'] using e1
  obtain ⟨c, q2⟩ := hq
  have pos : 0 < q 0 := by
    rcases lt_or_ge 0 (q 0) with h | h
    · exact h
    · have a : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have b : q 1 = 0 := by rw [a] at c; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact absurd (space_ext (by simpa using a) (by simpa using b) (by simpa using q2)) h0
  have one : 1 ≤ l := by
    by_contra h
    rw [not_le] at h
    -- `|q|² = 2 q₀` and `|k|² ≤ 2 k₀`
    have b : (l * k 0) ^ 2 + (l * k 1) ^ 2 ≤ l * (2 * q 0) := by
      rw [← f0]; nlinarith [mul_nonneg hl hl]
    have c' : (l * k 0) ^ 2 + (l * k 1) ^ 2 = 2 * q 0 := by rw [f0, f1]; linarith
    nlinarith
  have hm0 : m = 0 := by linarith
  have hn0 : n = 0 := by linarith
  subst hm0 hn0
  exact space_ext e0 e1 (by simp [k2, q2])

/-- Every point `q ≠ 0` of the circle is extreme. -/
lemma rim_corner {q : Space} (hq : q ∈ K) (h0 : q ≠ 0) : q ∈ corners C := by
  refine ⟨subset_convexHull ℝ _ (Or.inr (Or.inr hq)), fun x hx y hy h => ?_⟩
  have e0 : 2 * q 0 = x 0 + y 0 := by simpa using congrArg (fun v : Space => v 0) h
  have e1 : 2 * q 1 = x 1 + y 1 := by simpa using congrArg (fun v : Space => v 1) h
  obtain ⟨a, b⟩ := rim hq.1 (C_shadow hx) (C_shadow hy) e0 e1
  obtain ⟨c, d⟩ := rim hq.1 (C_shadow hy) (C_shadow hx) (e0.trans (add_comm _ _))
    (e1.trans (add_comm _ _))
  exact ⟨over_rim hq h0 hx a b, over_rim hq h0 hy c d⟩

/-- The point `0` is the middle of the tips. -/
lemma zero_not_corner : (0 : Space) ∉ corners C := fun h => by
  have := (h.2 p (subset_convexHull ℝ _ (Or.inl rfl)) p' (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
    (space_ext (by simp [p, p']) (by simp [p, p']) (by simp [p, p']))).1
  simpa [p] using congrArg (fun v : Space => v 2) this

/-- There are points `q ≠ 0` of `K` as close to `0` as one likes. -/
lemma close {r : ℝ} (hr : 0 < r) : ∃ q ∈ K, q ≠ 0 ∧ dist q 0 < r := by
  let g : ℝ → Space := fun t => !₂[1 - Real.cos t, Real.sin t, 0]
  have cg : Continuous g := by fun_prop
  have g0 : g 0 = 0 := space_ext (by simp [g]) (by simp [g]) (by simp [g])
  obtain ⟨d, hd, h⟩ := Metric.continuous_iff.1 cg 0 r hr
  have pos : 0 < min (d / 2) 1 := by positivity
  refine ⟨g (min (d / 2) 1), ⟨?_, by simp [g]⟩, fun k => ?_, ?_⟩
  · simp [g]
  · have : Real.sin (min (d / 2) 1) = 0 := by simpa [g] using congrArg (fun v : Space => v 1) k
    refine (Real.sin_pos_of_pos_of_lt_pi pos ?_).ne' this
    linarith [min_le_right (d / 2) 1, Real.pi_gt_three]
  · rw [← g0]
    refine h _ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos pos]
    linarith [min_le_left (d / 2) 1]

/-- `geo.helly.false-corners-closed.witness`. The convex hull `C` of the circle `K` and the points
`p` and `p'` is compact and convex. The point `0` of the circle is the middle of `p` and `p'` and is
not extreme, all other points of the circle are extreme, and some of them are as close to `0` as one
likes. So the extreme points of `C` are not a closed set, and the claim is false. -/
theorem false_corners_closed :
    IsCompact C ∧ Convex ℝ C ∧
    ((0 : Space) ∈ K ∧ (2 : ℝ) • (0 : Space) = p + p' ∧ (0 : Space) ∉ corners C) ∧
    (∀ q ∈ K, q ≠ 0 → q ∈ corners C) ∧
    (∀ r > 0, ∃ q ∈ K, q ≠ 0 ∧ dist q 0 < r) ∧
    ¬ IsClosed (corners C) ∧
    ¬ ∀ (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))), IsCompact S → Convex ℝ S →
      IsClosed (corners S) := by
  have not_closed : ¬ IsClosed (corners C) := fun h => zero_not_corner <| by
    rw [← h.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨q, hq, h0, hd⟩ := close hr
    exact ⟨q, rim_corner hq h0, by rwa [dist_comm]⟩
  exact ⟨compact_C, convex_convexHull ℝ _,
    ⟨zero_mem, space_ext (by simp [p, p']) (by simp [p, p']) (by simp [p, p']), zero_not_corner⟩,
    fun q => rim_corner, fun r => close, not_closed,
    fun h => not_closed (h 3 C compact_C (convex_convexHull ℝ _))⟩

end Arche.Lessons.Next.N10Helly.FalseCornersClosed
