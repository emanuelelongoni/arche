import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Mathlib.Topology.Instances.Irrational

set_option autoImplicit false

open Topology

namespace Arche.Drills.Items.OpenSetsOnly

/-!
Certificates for the drills of
`library/drills/dev.top.limits.continuity.open-sets-only.yaml`.

Where a drill speaks of several distances on one set, a distance is a function `d` with
`IsDistance d`, and balls, open sets, convergence, Cauchy sequences and continuity are defined from
`d` as in the reading. Where only the usual distance of the real line occurs, Mathlib's `IsOpen` and
`Metric.ball` are used; `openFor_usual` says that the two agree.
-/

section distances
variable {X Y : Type*}

/-- `d` is a distance (a metric) on `X`. -/
structure IsDistance (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

/-- The ball `B(p, r)` for the distance `d`. -/
def ballFor (d : X → X → ℝ) (p : X) (r : ℝ) : Set X := {x | d x p < r}

/-- `U` is open for `d`: it contains a ball around each of its points. -/
def OpenFor (d : X → X → ℝ) (U : Set X) : Prop := ∀ p ∈ U, ∃ r > 0, ballFor d p r ⊆ U

/-- The sequence `x` converges to `p` for `d`. -/
def ConvergesFor (d : X → X → ℝ) (x : ℕ → X) (p : X) : Prop :=
  ∀ r > 0, ∃ N, ∀ n ≥ N, x n ∈ ballFor d p r

/-- The sequence `x` is a Cauchy sequence for `d`. -/
def CauchyFor (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε

/-- `f` is continuous at every point, with `ε` and `δ`, for `d` on `X` and `e` on `Y`. -/
def ContinuousFor (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ p, ∀ ε > 0, ∃ δ > 0, ∀ x, d x p < δ → e (f x) (f p) < ε

theorem IsDistance.self {d : X → X → ℝ} (h : IsDistance d) (p : X) : d p p = 0 :=
  (h.eq_zero_iff p p).2 rfl

theorem openFor_ball {d : X → X → ℝ} (h : IsDistance d) (p : X) (r : ℝ) :
    OpenFor d (ballFor d p r) := by
  intro q hq
  have hq' : d q p < r := hq
  refine ⟨r - d q p, by linarith, fun x hx => ?_⟩
  have hx' : d x q < r - d q p := hx
  show d x p < r
  linarith [h.triangle x p q]

/-- Convergence said with open sets alone. -/
theorem convergesFor_iff {d : X → X → ℝ} (h : IsDistance d) (x : ℕ → X) (p : X) :
    ConvergesFor d x p ↔ ∀ U, OpenFor d U → p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U := by
  constructor
  · intro hx U hU hp
    obtain ⟨r, hr, hs⟩ := hU p hp
    obtain ⟨N, hN⟩ := hx r hr
    exact ⟨N, fun n hn => hs (hN n hn)⟩
  · intro hx r hr
    exact hx _ (openFor_ball h p r) (show d p p < r by rw [h.self]; exact hr)

/-- Continuity said with open sets alone. -/
theorem continuousFor_iff {d : X → X → ℝ} {e : Y → Y → ℝ} (he : IsDistance e) (f : X → Y) :
    ContinuousFor d e f ↔ ∀ V, OpenFor e V → OpenFor d (f ⁻¹' V) := by
  constructor
  · intro hf V hV p hp
    obtain ⟨ε, hε, hs⟩ := hV (f p) hp
    obtain ⟨δ, hδ, h⟩ := hf p ε hε
    exact ⟨δ, hδ, fun x hx => hs (h x hx)⟩
  · intro hf p ε hε
    obtain ⟨δ, hδ, hs⟩ := hf _ (openFor_ball he (f p) ε) p
      (show e (f p) (f p) < ε by rw [he.self]; exact hε)
    exact ⟨δ, hδ, fun x hx => hs hx⟩

end distances

/-! ### The travellers -/

/-- The crow's distance on the plane. -/
noncomputable def crow (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The taxi's distance on the plane. -/
def taxi (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

/-- The clerk writes `1` for every distance of the crow above `1`, and otherwise that distance. -/
noncomputable def clerk (p q : ℝ × ℝ) : ℝ := if 1 < crow p q then 1 else crow p q

/-- One can go from `p` to `q` in `n` moves, each of which is allowed by `Move`. -/
def ReachesIn (Move : ℤ × ℤ → ℤ × ℤ → Prop) (n : ℕ) (p q : ℤ × ℤ) : Prop :=
  ∃ w : ℕ → ℤ × ℤ, w 0 = p ∧ w n = q ∧ ∀ i < n, Move (w i) (w (i + 1))

/-- The king moves to one of the eight neighbouring points. -/
def KingMove (p q : ℤ × ℤ) : Prop := q ≠ p ∧ |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1

/-- The taxi goes one block along a street: to one of the four points beside, above and below. -/
def TaxiMove (p q : ℤ × ℤ) : Prop := |q.1 - p.1| + |q.2 - p.2| = 1

theorem crow_isDistance : IsDistance crow := by
  have e : ∀ p q : ℝ × ℝ, crow p q = dist (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) !₂[q.1, q.2] := by
    intro p q
    rw [EuclideanSpace.dist_eq]
    simp [crow, Real.dist_eq, sq_abs]
  refine ⟨fun x y => Real.sqrt_nonneg _, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold crow
    rw [Real.sqrt_eq_zero (by positivity)]
    constructor
    · intro h
      have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
        (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    · rintro rfl; simp
  · rw [e, e, dist_comm]
  · rw [e, e, e]; exact dist_triangle _ _ _

theorem clerk_isDistance : IsDistance clerk := by
  have h := crow_isDistance
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold clerk; split_ifs
    · exact zero_le_one
    · exact h.nonneg x y
  · rw [← h.eq_zero_iff]; unfold clerk; split_ifs with h1
    · constructor <;> intro h2 <;> linarith
    · rfl
  · unfold clerk; rw [h.symm x y]
  · have a := h.triangle x y z
    have b := h.nonneg x z
    have c := h.nonneg z y
    unfold clerk; split_ifs <;> linarith

/-- Drill `dev.top.limits.continuity.open-sets-only/three-lengths`. From `(1, 2)` to `(6, 14)` it is
`13` for the crow and `17` for the taxi, and `12` is the least number of moves that take the king
there. The same `17` is the least number of blocks along the streets. The coordinates change by `5`
and `12`, the king's number is the larger of the two, and `12 < 13 < 17 < 2 * 12`. -/
theorem three_lengths :
    crow (1, 2) (6, 14) = 13 ∧
    taxi (1, 2) (6, 14) = 17 ∧
    IsLeast {n : ℕ | ReachesIn KingMove n (1, 2) (6, 14)} 12 ∧
    IsLeast {n : ℕ | ReachesIn TaxiMove n (1, 2) (6, 14)} 17 ∧
    (|(6 : ℤ) - 1| = 5 ∧ |(14 : ℤ) - 2| = 12 ∧ √(25 + 144 : ℝ) = 13 ∧ 5 + 12 = 17 ∧
      max 5 12 = 12) ∧
    (12 < crow (1, 2) (6, 14) ∧ crow (1, 2) (6, 14) < taxi (1, 2) (6, 14) ∧
      taxi (1, 2) (6, 14) < 2 * 12) := by
  have r : √(25 + 144 : ℝ) = 13 := by
    rw [show (25 + 144 : ℝ) = 13 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have c : crow (1, 2) (6, 14) = 13 := by
    rw [← r]; unfold crow; norm_num
  have t : taxi (1, 2) (6, 14) = 17 := by unfold taxi; norm_num [abs_of_neg]
  refine ⟨c, t, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by norm_num, by norm_num, r, by norm_num, by norm_num⟩, ?_⟩
  · refine ⟨fun i => (1 + ((min i 5 : ℕ) : ℤ), 2 + (i : ℤ)), by simp, by norm_num, fun i _ => ?_⟩
    refine ⟨fun h => ?_, ?_, ?_⟩
    · have := congrArg Prod.snd h
      simp only at this; push_cast at this; omega
    · simp only [abs_le]; omega
    · simp only [abs_le]; omega
  · rintro n ⟨w, h0, hn, hw⟩
    have key : ∀ i ≤ n, (w i).2 ≤ 2 + i := by
      intro i
      induction i with
      | zero => intro _; simp [h0]
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        have b := (abs_le.1 (hw i (by omega)).2.2).2
        push_cast; omega
    have := key n le_rfl
    rw [hn] at this; simp only at this; omega
  · refine ⟨fun i => (1 + ((min i 5 : ℕ) : ℤ), 2 + ((i - 5 : ℕ) : ℤ)), by simp, by norm_num,
      fun i _ => ?_⟩
    simp only [TaxiMove]
    rcases Nat.lt_or_ge i 5 with h | h
    · rw [show ((min (i + 1) 5 : ℕ) : ℤ) = i + 1 by omega, show ((min i 5 : ℕ) : ℤ) = i by omega,
        show ((i + 1 - 5 : ℕ) : ℤ) = 0 by omega, show ((i - 5 : ℕ) : ℤ) = 0 by omega]
      ring_nf; norm_num
    · rw [show ((min (i + 1) 5 : ℕ) : ℤ) = 5 by omega, show ((min i 5 : ℕ) : ℤ) = 5 by omega,
        show ((i + 1 - 5 : ℕ) : ℤ) = ((i - 5 : ℕ) : ℤ) + 1 by omega]
      ring_nf; norm_num
  · rintro n ⟨w, h0, hn, hw⟩
    have key : ∀ i ≤ n, (w i).1 + (w i).2 ≤ 3 + i := by
      intro i
      induction i with
      | zero => intro _; simp [h0]
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        have b : |(w (i + 1)).1 - (w i).1| + |(w (i + 1)).2 - (w i).2| = 1 := hw i (by omega)
        have b1 := le_abs_self ((w (i + 1)).1 - (w i).1)
        have b2 := le_abs_self ((w (i + 1)).2 - (w i).2)
        push_cast; omega
    have := key n le_rfl
    rw [hn] at this; simp only at this; omega
  · rw [c, t]; norm_num

/-- Drill `dev.top.limits.continuity.open-sets-only/clerk-arrives`. No sequence in the plane converges
for the clerk but not for the crow; indeed the two agree on whether a sequence converges to `p`, for
every `p`. The clerk's numbers are a distance, never above `1`, and one that is below `1` is the
crow's own number. -/
theorem clerk_arrives :
    (¬ ∃ x : ℕ → ℝ × ℝ, (∃ p, ConvergesFor clerk x p) ∧ ¬ ∃ p, ConvergesFor crow x p) ∧
    (∀ (x : ℕ → ℝ × ℝ) (p : ℝ × ℝ), ConvergesFor clerk x p ↔ ConvergesFor crow x p) ∧
    (∀ p q, clerk p q < 1 → clerk p q = crow p q) ∧
    IsDistance clerk ∧ (∀ p q, clerk p q ≤ 1) := by
  have small : ∀ p q, clerk p q < 1 → clerk p q = crow p q := by
    intro p q h
    unfold clerk at h ⊢
    split_ifs at h ⊢ with h1
    · exact absurd h (lt_irrefl _)
    · rfl
  have le : ∀ p q, clerk p q ≤ crow p q := by
    intro p q
    unfold clerk; split_ifs with h
    · exact h.le
    · exact le_rfl
  have key : ∀ (x : ℕ → ℝ × ℝ) (p : ℝ × ℝ), ConvergesFor clerk x p ↔ ConvergesFor crow x p := by
    intro x p
    constructor
    · intro h r hr
      obtain ⟨N, hN⟩ := h (min r 1) (lt_min hr one_pos)
      refine ⟨N, fun n hn => ?_⟩
      have a : clerk (x n) p < min r 1 := hN n hn
      show crow (x n) p < r
      rw [← small _ _ (a.trans_le (min_le_right _ _))]
      exact a.trans_le (min_le_left _ _)
    · intro h r hr
      obtain ⟨N, hN⟩ := h r hr
      exact ⟨N, fun n hn => (le _ _).trans_lt (hN n hn)⟩
  refine ⟨?_, key, small, clerk_isDistance, fun p q => ?_⟩
  · rintro ⟨x, ⟨p, hp⟩, h⟩
    exact h ⟨p, (key x p).1 hp⟩
  · unfold clerk; split_ifs with h
    · exact le_rfl
    · exact not_lt.1 h

/-! ### Open sets of the line -/

theorem not_surrounds_zero (A : Set ℝ) (hA : ∀ x ∈ A, 0 ≤ x) (r : ℝ) (hr : 0 < r) :
    ¬ Metric.ball (0 : ℝ) r ⊆ A := by
  intro h
  have : -(r / 2) ∈ A := h (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  linarith [hA _ this]

theorem not_open_of_zero_mem (A : Set ℝ) (hA : ∀ x ∈ A, 0 ≤ x) (h0 : (0 : ℝ) ∈ A) : ¬ IsOpen A := by
  intro h
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 h 0 h0
  exact not_surrounds_zero A hA r hr hs

/-- Drill `dev.top.limits.continuity.open-sets-only/which-open`. For the usual distance the first and
the last set are open, the second and the third are not. The ball of radius `|x|` around `x ≠ 0`
avoids `0`; in the last set each point has a ball inside its own interval; no ball around `0` lies in
the second set; and every ball around a fraction contains a number that is not a fraction. -/
theorem which_open :
    (IsOpen {x : ℝ | x ≠ 0} ∧
      ¬ IsOpen {x : ℝ | 0 ≤ x ∧ x < 1} ∧
      ¬ IsOpen {x : ℝ | ∃ q : ℚ, (q : ℝ) = x} ∧
      IsOpen {x : ℝ | (0 < x ∧ x < 1) ∨ (5 < x ∧ x < 7)}) ∧
    (∀ x : ℝ, x ≠ 0 → 0 < |x| ∧ (0 : ℝ) ∉ Metric.ball x |x|) ∧
    ((∀ x : ℝ, 0 < x ∧ x < 1 → ∃ r > 0, Metric.ball x r ⊆ {y | 0 < y ∧ y < 1}) ∧
      ∀ x : ℝ, 5 < x ∧ x < 7 → ∃ r > 0, Metric.ball x r ⊆ {y | 5 < y ∧ y < 7}) ∧
    (∀ r > 0, ¬ Metric.ball (0 : ℝ) r ⊆ {x : ℝ | 0 ≤ x ∧ x < 1}) ∧
    (∀ q : ℚ, ∀ r > 0, ∃ y ∈ Metric.ball (q : ℝ) r, ¬ ∃ q' : ℚ, (q' : ℝ) = y) := by
  have hq : ∀ q : ℚ, ∀ r > 0, ∃ y ∈ Metric.ball (q : ℝ) r, ¬ ∃ q' : ℚ, (q' : ℝ) = y := by
    intro q r hr
    obtain ⟨y, hy, hb⟩ := dense_irrational.exists_dist_lt (q : ℝ) hr
    exact ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩
  have h1 : IsOpen {x : ℝ | 0 < x ∧ x < 1} := isOpen_Ioo
  have h5 : IsOpen {x : ℝ | 5 < x ∧ x < 7} := isOpen_Ioo
  refine ⟨⟨isOpen_ne, not_open_of_zero_mem _ (by intro x hx; exact hx.1) ⟨le_rfl, one_pos⟩, fun h => ?_,
    h1.union h5⟩, fun x hx => ⟨abs_pos.2 hx, ?_⟩,
    ⟨fun x hx => Metric.isOpen_iff.1 h1 x hx, fun x hx => Metric.isOpen_iff.1 h5 x hx⟩,
    fun r hr => not_surrounds_zero _ (by intro x hx; exact hx.1) r hr, hq⟩
  · obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 h ((0 : ℚ) : ℝ) ⟨0, rfl⟩
    obtain ⟨y, hy, hn⟩ := hq 0 r hr
    exact hn (hs hy)
  · rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg]; exact lt_irrefl _

/-- Drill `dev.top.limits.continuity.open-sets-only/open-in-what`. In the space `X` of the numbers
from `0` to `2` the set of all `x < 1` is open, and it is the ball of radius `1` around `0`. The same
numbers are not an open set of the real line, and there `0` is the only point where a ball is
missing. -/
theorem open_in_what :
    IsOpen {x : {x : ℝ // 0 ≤ x ∧ x ≤ 2} | (x : ℝ) < 1} ∧
    Metric.ball (⟨0, le_rfl, zero_le_two⟩ : {x : ℝ // 0 ≤ x ∧ x ≤ 2}) 1 =
      {x : {x : ℝ // 0 ≤ x ∧ x ≤ 2} | (x : ℝ) < 1} ∧
    ¬ IsOpen {x : ℝ | (0 ≤ x ∧ x ≤ 2) ∧ x < 1} ∧
    ∀ x ∈ {x : ℝ | (0 ≤ x ∧ x ≤ 2) ∧ x < 1},
      (∃ r > 0, Metric.ball x r ⊆ {x : ℝ | (0 ≤ x ∧ x ≤ 2) ∧ x < 1}) ↔ x ≠ 0 := by
  have e : Metric.ball (⟨0, le_rfl, zero_le_two⟩ : {x : ℝ // 0 ≤ x ∧ x ≤ 2}) 1 =
      {x : {x : ℝ // 0 ≤ x ∧ x ≤ 2} | (x : ℝ) < 1} := by
    ext x
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]; rfl
  refine ⟨e ▸ Metric.isOpen_ball, e,
    not_open_of_zero_mem _ (by intro x hx; exact hx.1.1) ⟨⟨le_rfl, zero_le_two⟩, one_pos⟩, fun x hx => ?_⟩
  constructor
  · rintro ⟨r, hr, hs⟩ rfl
    exact not_surrounds_zero _ (by intro x hx; exact hx.1.1) r hr hs
  · intro h0
    have hx0 : 0 < x := lt_of_le_of_ne hx.1.1 (Ne.symm h0)
    refine ⟨min x (1 - x), lt_min hx0 (by linarith [hx.2]), fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hy
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.2.2]⟩, by linarith [hy.2.2]⟩

/-! ### Forwards and backwards -/

/-- Drill `dev.top.limits.continuity.open-sets-only/pull-back`. For `f x = x²` and `V` the numbers
below `4`, `f⁻¹(V)` is the set of numbers between `-2` and `2`, and none of the other two sets. It
exists (there is exactly one set of all `x` that land in `V`) although `f` is not one to one. Also
`f` sends `-1` into `V` and `-3` outside, and the negative numbers of `V` are not values of `f`. -/
theorem pull_back :
    let f : ℝ → ℝ := fun x => x ^ 2
    let V : Set ℝ := {y | y < 4}
    (f ⁻¹' V = {x | -2 < x ∧ x < 2} ∧
      f ⁻¹' V ≠ {x | 0 ≤ x ∧ x < 2} ∧
      f ⁻¹' V ≠ {x | x < 2} ∧
      ((∃! A : Set ℝ, ∀ x, x ∈ A ↔ f x ∈ V) ∧ ¬ Function.Injective f)) ∧
    (∀ x : ℝ, x ^ 2 < 4 ↔ -2 < x ∧ x < 2) ∧
    (f (-1) ∈ V ∧ f (-3) ∉ V) ∧
    ∀ y < 0, y ∈ V ∧ ∀ x, f x ≠ y := by
  intro f V
  have k : ∀ x : ℝ, x ^ 2 < 4 ↔ -2 < x ∧ x < 2 := by
    intro x
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two, abs_lt]
  have e : f ⁻¹' V = {x | -2 < x ∧ x < 2} := Set.ext k
  have m1 : f (-1) ∈ V := by show (-1 : ℝ) ^ 2 < 4; norm_num
  have m3 : f (-3) ∉ V := by show ¬ (-3 : ℝ) ^ 2 < 4; norm_num
  refine ⟨⟨e, fun h => ?_, fun h => ?_, ⟨f ⁻¹' V, fun x => Iff.rfl, fun A hA => Set.ext hA⟩,
    fun h => ?_⟩, k, ⟨m1, m3⟩, fun y hy => ⟨?_, fun x hx => ?_⟩⟩
  · have : (-1 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x < 2} := h ▸ (show (-1 : ℝ) ∈ f ⁻¹' V from m1)
    have := this.1; norm_num at this
  · have : (-3 : ℝ) ∈ f ⁻¹' V := h ▸ (show (-3 : ℝ) < 2 by norm_num)
    exact m3 this
  · have : (1 : ℝ) = -1 := h (by norm_num [f])
    norm_num at this
  · show y < 4; linarith
  · have : 0 ≤ f x := sq_nonneg x
    linarith

/-- Drill `dev.top.limits.continuity.open-sets-only/push-forward`. Lines 0 and 1 hold for every
continuous `f` and open `U`. Line 2 fails for `f x = x²`, with `U` the numbers between `-1` and `1`
and `p = 0`: the ball of radius `1` lies in `U`, but its image contains no ball around `f 0`; no
smaller radius helps. Line 3 follows from line 2. The claim itself is false, since `f(U)` is
`0 ≤ x < 1`; and continuity gives a ball that goes into a given one. -/
theorem push_forward :
    -- lines 0 and 1
    (∀ (f : ℝ → ℝ) (U : Set ℝ), Continuous f → IsOpen U →
      (∀ q ∈ f '' U, ∃ p ∈ U, q = f p) ∧ ∀ p ∈ U, ∃ r > 0, Metric.ball p r ⊆ U) ∧
    -- line 2 fails
    (let f : ℝ → ℝ := fun x => x ^ 2
     let U : Set ℝ := {x | -1 < x ∧ x < 1}
     Continuous f ∧ IsOpen U ∧ (0 : ℝ) ∈ U ∧ Metric.ball 0 1 ⊆ U ∧
      (∀ r > 0, ¬ ∃ s > 0, Metric.ball (f 0) s ⊆ f '' Metric.ball 0 r) ∧
      f '' U = {x | 0 ≤ x ∧ x < 1} ∧ (¬ ∃ s > 0, Metric.ball 0 s ⊆ f '' U) ∧
      ¬ IsOpen (f '' U)) ∧
    -- line 3 follows from the lines before it
    (∀ (f : ℝ → ℝ) (U : Set ℝ) (p r : ℝ), Metric.ball p r ⊆ U →
      (∃ s > 0, Metric.ball (f p) s ⊆ f '' Metric.ball p r) →
        ∃ s > 0, Metric.ball (f p) s ⊆ f '' U) ∧
    (∀ (f : ℝ → ℝ) (U : Set ℝ), (∀ q ∈ f '' U, ∃ s > 0, Metric.ball q s ⊆ f '' U) →
      IsOpen (f '' U)) ∧
    -- what continuity says
    (∀ f : ℝ → ℝ, Continuous f ↔
      ∀ p, ∀ s > 0, ∃ r > 0, f '' Metric.ball p r ⊆ Metric.ball (f p) s) := by
  refine ⟨fun f U _ hU => ⟨?_, Metric.isOpen_iff.1 hU⟩, ?_, ?_, fun f U h => Metric.isOpen_iff.2 h, ?_⟩
  · rintro q ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · intro f U
    have f0 : f 0 = 0 := by norm_num [f]
    have hnn : ∀ A : Set ℝ, ∀ y ∈ f '' A, 0 ≤ y := by
      rintro A y ⟨x, _, rfl⟩; exact sq_nonneg x
    have im : f '' U = {x | 0 ≤ x ∧ x < 1} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨sq_nonneg x, by show x ^ 2 < 1; nlinarith [hx.1, hx.2]⟩
      · rintro ⟨h0, h1⟩
        refine ⟨√y, ⟨by linarith [Real.sqrt_nonneg y], ?_⟩, Real.sq_sqrt h0⟩
        rw [Real.sqrt_lt' one_pos]; simpa using h1
    refine ⟨continuous_pow 2, isOpen_Ioo, ⟨by norm_num, by norm_num⟩, fun x hx => ?_, ?_, im, ?_,
      not_open_of_zero_mem _ (hnn U) (im ▸ ⟨le_rfl, one_pos⟩)⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx; exact hx
    · rintro r - ⟨s, hs, h⟩
      rw [f0] at h
      exact not_surrounds_zero _ (hnn _) s hs h
    · rintro ⟨s, hs, h⟩
      exact not_surrounds_zero _ (hnn _) s hs h
  · rintro f U p r hU ⟨s, hs, h⟩
    exact ⟨s, hs, h.trans (Set.image_mono hU)⟩
  · intro f
    rw [Metric.continuous_iff]
    refine forall_congr' fun p => forall₂_congr fun s _ => exists_congr fun r =>
      and_congr_right fun _ => ?_
    rw [Set.image_subset_iff]; rfl

/-! ### However many -/

/-- Drill `dev.top.limits.continuity.open-sets-only/smallest-radius`. The set `U_n` for
`n = 1, 2, 3, …` is written `U k` with `n = k + 1`. Lines 0 and 1 hold for all sequences of open sets.
Line 2 fails for the numbers between `-1/n` and `1/n` and `p = 0`: suitable `r_n > 0` exist, all of
them are at most `1/n`, and whichever are taken, no `r > 0` is at most every `r_n`. Line 3 follows from
line 2. The claim itself is false here: the intersection is `{0}`, which is not open. Finitely many
numbers `r_n` do have a smallest one. -/
theorem smallest_radius :
    -- lines 0 and 1
    (∀ U : ℕ → Set ℝ, (∀ k, IsOpen (U k)) → ∀ p ∈ ⋂ k, U k,
      (∀ k, p ∈ U k) ∧ ∃ r : ℕ → ℝ, ∀ k, 0 < r k ∧ Metric.ball p (r k) ⊆ U k) ∧
    -- line 2 fails
    (let U : ℕ → Set ℝ := fun k => {x | -(1 / ((k : ℝ) + 1)) < x ∧ x < 1 / ((k : ℝ) + 1)}
     (∀ k, IsOpen (U k)) ∧ (∀ k, (0 : ℝ) ∈ U k) ∧
      (∃ r : ℕ → ℝ, ∀ k, 0 < r k ∧ Metric.ball 0 (r k) ⊆ U k) ∧
      (∀ r : ℕ → ℝ, (∀ k, 0 < r k ∧ Metric.ball 0 (r k) ⊆ U k) →
        (∀ k, r k ≤ 1 / ((k : ℝ) + 1)) ∧ ¬ ∃ s > 0, ∀ k, s ≤ r k) ∧
      (¬ ∃ s > 0, ∀ k : ℕ, s ≤ 1 / ((k : ℝ) + 1)) ∧
      ⋂ k, U k = {0} ∧ ¬ IsOpen (⋂ k, U k)) ∧
    -- line 3 follows from the lines before it
    (∀ (U : ℕ → Set ℝ) (p : ℝ) (r : ℕ → ℝ) (s : ℝ), (∀ k, Metric.ball p (r k) ⊆ U k) →
      (∀ k, s ≤ r k) → (∀ k, Metric.ball p s ⊆ U k) ∧ Metric.ball p s ⊆ ⋂ k, U k) ∧
    -- finitely many numbers have a smallest one
    (∀ (N : ℕ) (r : ℕ → ℝ), 0 < N → ∃ m < N, ∀ k < N, r m ≤ r k) := by
  refine ⟨fun U hU p hp => ?_, ?_, fun U p r s hb hs => ?_, fun N r hN => ?_⟩
  · have h := Set.mem_iInter.1 hp
    choose r hr hs using fun k => Metric.isOpen_iff.1 (hU k) p (h k)
    exact ⟨h, r, fun k => ⟨hr k, hs k⟩⟩
  · intro U
    have pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
    have mem : ∀ k, (0 : ℝ) ∈ U k := fun k => ⟨by linarith [pos k], pos k⟩
    have small : ¬ ∃ s > 0, ∀ k : ℕ, s ≤ 1 / ((k : ℝ) + 1) := by
      rintro ⟨s, hs, h⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hs
      linarith [h k]
    have le : ∀ r : ℕ → ℝ, (∀ k, 0 < r k ∧ Metric.ball 0 (r k) ⊆ U k) →
        ∀ k, r k ≤ 1 / ((k : ℝ) + 1) := by
      intro r hr k
      by_contra hlt
      push Not at hlt
      have : 1 / ((k : ℝ) + 1) ∈ U k := (hr k).2 (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (pos k)]; exact hlt)
      exact lt_irrefl _ this.2
    have inter : ⋂ k, U k = {0} := by
      ext x
      rw [Set.mem_iInter, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hx
        exact small ⟨|x|, abs_pos.2 hx, fun k => (abs_lt.2 (h k)).le⟩
      · rintro rfl; exact mem
    refine ⟨fun k => isOpen_Ioo, mem, ⟨fun k => 1 / ((k : ℝ) + 1), fun k => ⟨pos k, fun x hx => ?_⟩⟩,
      fun r hr => ⟨le r hr, ?_⟩, small, inter, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact abs_lt.1 hx
    · rintro ⟨s, hs, h⟩
      exact small ⟨s, hs, fun k => (h k).trans (le r hr k)⟩
    · rw [inter]
      exact not_open_of_zero_mem _ (fun x hx => (Set.mem_singleton_iff.1 hx).ge) rfl
  · have h : ∀ k, Metric.ball p s ⊆ U k := fun k => (Metric.ball_subset_ball (hs k)).trans (hb k)
    exact ⟨h, Set.subset_iInter h⟩
  · obtain ⟨m, hm, h⟩ := Finset.exists_min_image (Finset.range N) r ⟨0, Finset.mem_range.2 hN⟩
    exact ⟨m, Finset.mem_range.1 hm, fun k hk => h k (Finset.mem_range.2 hk)⟩

/-! ### Two distances on the line -/

/-- The usual distance on the real line. -/
def usual (x y : ℝ) : ℝ := |x - y|

/-- The map that squeezes the line into the interval from `-1` to `1`. -/
noncomputable def h (x : ℝ) : ℝ := x / (1 + |x|)

/-- Half the distance of the images in the interval. -/
noncomputable def squeezed (x y : ℝ) : ℝ := 1 / 2 * |h x - h y|

theorem usual_isDistance : IsDistance usual :=
  ⟨fun _ _ => abs_nonneg _, fun _ _ => abs_eq_zero.trans sub_eq_zero, abs_sub_comm,
    fun x y z => abs_sub_le x z y⟩

/-- The sets that are open for the usual distance are Mathlib's open sets of the real line. -/
theorem openFor_usual (U : Set ℝ) : OpenFor usual U ↔ IsOpen U := Metric.isOpen_iff.symm

theorem abs_h_lt (x : ℝ) : |h x| < 1 := by
  have : 0 < 1 + |x| := by positivity
  rw [h, abs_div, abs_of_pos this, div_lt_one this]; linarith

theorem h_back (x : ℝ) : h x / (1 - |h x|) = x := by
  have p : 0 < 1 + |x| := by positivity
  rw [h, abs_div, abs_of_pos p]
  have : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp; ring
  rw [this]; field_simp

theorem h_injective : Function.Injective h := fun x y e => by rw [← h_back x, e, h_back]

theorem h_continuous : Continuous h :=
  continuous_id.div (continuous_const.add continuous_abs) fun x =>
    ne_of_gt (show (0 : ℝ) < 1 + |x| by positivity)

theorem squeezed_isDistance : IsDistance squeezed := by
  refine ⟨fun _ _ => by unfold squeezed; positivity, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold squeezed
    rw [mul_eq_zero, abs_eq_zero, sub_eq_zero, h_injective.eq_iff]; norm_num
  · unfold squeezed; rw [abs_sub_comm]
  · unfold squeezed; linarith [abs_sub_le (h x) (h z) (h y)]

theorem openFor_squeezed (U : Set ℝ) : OpenFor squeezed U ↔ OpenFor usual U := by
  constructor
  · intro hU p hp
    obtain ⟨r, hr, hs⟩ := hU p hp
    obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 h_continuous p r hr
    refine ⟨δ, hδ, fun x hx => hs ?_⟩
    have a : |h x - h p| < r := hc x hx
    show 1 / 2 * |h x - h p| < r
    linarith [abs_nonneg (h x - h p)]
  · intro hU p hp
    obtain ⟨r, hr, hs⟩ := hU p hp
    have hg : ContinuousAt (fun y : ℝ => y / (1 - |y|)) (h p) :=
      continuousAt_id.div (continuousAt_const.sub continuous_abs.continuousAt)
        (ne_of_gt (show (0 : ℝ) < 1 - |h p| by linarith [abs_h_lt p]))
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 hg r hr
    refine ⟨δ / 2, by linarith, fun x hx => hs ?_⟩
    have a : 1 / 2 * |h x - h p| < δ / 2 := hx
    have b := @hc (h x) (by rw [Real.dist_eq]; linarith)
    simp only [h_back] at b
    exact b

/-- Drill `dev.top.limits.continuity.open-sets-only/which-survive`. Two distances with the same open
sets agree on which sequences converge to `0` and on which maps are continuous; both can be said with
the open sets alone, on any set. But the usual distance and `½|h(x) - h(y)|` with
`h(x) = x / (1 + |x|)` are two distances with the same open sets, the usual ones, that disagree on
the other two questions: `1, 2, 3, …` is a Cauchy sequence only for the second, and only for the first
are there two points at a distance above `1`; for the second all distances are below `1`. -/
theorem which_survive :
    -- options 0 and 2 can be answered
    (∀ d e : ℝ → ℝ → ℝ, IsDistance d → IsDistance e → (∀ U, OpenFor d U ↔ OpenFor e U) →
      (∀ x : ℕ → ℝ, ConvergesFor d x 0 ↔ ConvergesFor e x 0) ∧
      ∀ f : ℝ → ℝ, ContinuousFor d d f ↔ ContinuousFor e e f) ∧
    -- options 1 and 3 cannot
    ((IsDistance usual ∧ IsDistance squeezed) ∧
      (∀ U, OpenFor usual U ↔ IsOpen U) ∧ (∀ U, OpenFor squeezed U ↔ IsOpen U) ∧
      (¬ CauchyFor usual (fun n => (n : ℝ) + 1) ∧ CauchyFor squeezed (fun n => (n : ℝ) + 1)) ∧
      ((∃ x y, 1 < usual x y) ∧ ¬ ∃ x y, 1 < squeezed x y) ∧
      ∀ x y, squeezed x y < 1) ∧
    -- convergence and continuity said with open sets
    (∀ (X : Type*) (d : X → X → ℝ), IsDistance d → ∀ (x : ℕ → X) (p : X),
      ConvergesFor d x p ↔ ∀ U, OpenFor d U → p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U) ∧
    (∀ (X Y : Type*) (d : X → X → ℝ) (e : Y → Y → ℝ), IsDistance d → IsDistance e → ∀ f : X → Y,
      ContinuousFor d e f ↔ ∀ V, OpenFor e V → OpenFor d (f ⁻¹' V)) := by
  have lt1 : ∀ x y, squeezed x y < 1 := by
    intro x y
    have a := abs_lt.1 (abs_h_lt x)
    have b := abs_lt.1 (abs_h_lt y)
    have : |h x - h y| < 2 := abs_lt.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    unfold squeezed; linarith
  refine ⟨fun d e hd he hU => ⟨fun x => ?_, fun f => ?_⟩,
    ⟨⟨usual_isDistance, squeezed_isDistance⟩, openFor_usual,
      fun U => (openFor_squeezed U).trans (openFor_usual U), ⟨fun hc => ?_, fun ε hε => ?_⟩,
      ⟨⟨2, 0, by norm_num [usual]⟩, fun ⟨x, y, hxy⟩ => (lt1 x y).not_gt hxy⟩, lt1⟩,
    fun X d hd => convergesFor_iff hd, fun X Y d e _ he => continuousFor_iff he⟩
  · rw [convergesFor_iff hd, convergesFor_iff he]; simp only [hU]
  · rw [continuousFor_iff hd, continuousFor_iff he]; simp only [hU]
  · obtain ⟨N, hN⟩ := hc 1 one_pos
    have := hN (N + 1) (by omega) N le_rfl
    simp only [usual] at this; push_cast at this; ring_nf at this; norm_num at this
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hv : ∀ n : ℕ, h ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 2) := by
      intro n
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [h, abs_of_pos this]; field_simp; ring
    have hb : ∀ n ≥ N, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < ε := by
      intro n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨by positivity, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have a := hb m hm
    have b := hb n hn
    have : |h ((m : ℝ) + 1) - h ((n : ℝ) + 1)| < ε := by
      rw [hv, hv, abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    simp only [squeezed]; linarith

/-! ### Two points -/

/-- A subset of `{0, 1}` is one of the four. -/
theorem subsets_two (U : Set (Fin 2)) : U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = Set.univ := by
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

/-- The topology on `{0, 1}` with the open sets `∅`, `{1}` and `{0, 1}`. -/
@[instance_reducible] def S : TopologicalSpace (Fin 2) where
  IsOpen U := U = ∅ ∨ U = {1} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter := by
    rintro U V (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  isOpen_sUnion := by
    intro s hs
    by_cases hu : Set.univ ∈ s
    · exact Or.inr (Or.inr (Set.univ_subset_iff.1 (Set.subset_sUnion_of_mem hu)))
    by_cases h1 : ({1} : Set (Fin 2)) ∈ s
    · refine Or.inr (Or.inl (Set.Subset.antisymm (Set.sUnion_subset fun U hU => ?_)
        (Set.subset_sUnion_of_mem h1)))
      rcases hs U hU with rfl | rfl | rfl
      · exact Set.empty_subset _
      · exact subset_rfl
      · exact absurd hU hu
    · refine Or.inl (Set.sUnion_eq_empty.2 fun U hU => ?_)
      rcases hs U hU with rfl | rfl | rfl
      · rfl
      · exact absurd hU h1
      · exact absurd hU hu

/-- The topology on `{0, 1}` in which `{0}` is open if `a` holds, and `{1}` if `b` holds. -/
@[instance_reducible] def twoTopology (a b : Prop) : TopologicalSpace (Fin 2) where
  IsOpen U := (U = {0} → a) ∧ (U = {1} → b)
  isOpen_univ := by
    constructor <;> intro h
    · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
      simp at this
    · have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_univ _
      simp at this
  isOpen_inter := by
    intro U V hU hV
    have key : ∀ c : Fin 2, U ∩ V = {c} → U = {c} ∨ V = {c} := by
      intro c hc
      have hcU : c ∈ U ∩ V := hc ▸ rfl
      by_contra hn
      push Not at hn
      obtain ⟨x, hx, hxc⟩ : ∃ x ∈ U, x ≠ c := by
        by_contra hh; push Not at hh
        exact hn.1 (Set.eq_singleton_iff_unique_mem.2 ⟨hcU.1, hh⟩)
      obtain ⟨y, hy, hyc⟩ : ∃ y ∈ V, y ≠ c := by
        by_contra hh; push Not at hh
        exact hn.2 (Set.eq_singleton_iff_unique_mem.2 ⟨hcU.2, hh⟩)
      have hxy : x = y := by omega
      have : x ∈ U ∩ V := ⟨hx, hxy ▸ hy⟩
      rw [hc] at this
      exact hxc this
    exact ⟨fun h => (key 0 h).elim hU.1 hV.1, fun h => (key 1 h).elim hU.2 hV.2⟩
  isOpen_sUnion := by
    intro s hs
    have key : ∀ c : Fin 2, ⋃₀ s = {c} → {c} ∈ s := by
      intro c hc
      obtain ⟨U, hU, hcU⟩ : c ∈ ⋃₀ s := hc ▸ rfl
      have : U = {c} := Set.eq_singleton_iff_unique_mem.2 ⟨hcU, fun x hx => by
        have : x ∈ ⋃₀ s := ⟨U, hU, hx⟩
        rw [hc] at this; exact this⟩
      exact this ▸ hU
    exact ⟨fun h => (hs _ (key 0 h)).1 rfl, fun h => (hs _ (key 1 h)).2 rfl⟩

/-- A topology on `{0, 1}` is known when one knows whether `{0}` and `{1}` are open. -/
theorem two_ext {t t' : TopologicalSpace (Fin 2)} (h0 : IsOpen[t] {0} ↔ IsOpen[t'] {0})
    (h1 : IsOpen[t] {1} ↔ IsOpen[t'] {1}) : t = t' := by
  refine TopologicalSpace.ext_iff.2 fun U => ?_
  rcases subsets_two U with rfl | rfl | rfl | rfl
  · exact iff_of_true (@isOpen_empty _ t) (@isOpen_empty _ t')
  · exact h0
  · exact h1
  · exact iff_of_true (@isOpen_univ _ t) (@isOpen_univ _ t')

theorem exists_two (a b : Prop) :
    ∃ t : TopologicalSpace (Fin 2), (IsOpen[t] {0} ↔ a) ∧ (IsOpen[t] {1} ↔ b) := by
  refine ⟨twoTopology a b, ⟨fun h => h.1 rfl, fun ha => ⟨fun _ => ha, fun h => ?_⟩⟩,
    ⟨fun h => h.2 rfl, fun hb => ⟨fun h => ?_, fun _ => hb⟩⟩⟩
  · simp at h
  · simp at h

/-- The topology `t` comes from a distance. -/
def ComesFromDistance {X : Type*} (t : TopologicalSpace X) : Prop :=
  ∃ d : X → X → ℝ, IsDistance d ∧ ∀ U, IsOpen[t] U ↔ OpenFor d U

/-- For a distance on `{0, 1}` every set is open. -/
theorem openFor_two {d : Fin 2 → Fin 2 → ℝ} (hd : IsDistance d) (U : Set (Fin 2)) : OpenFor d U := by
  intro p hp
  have pos : ∀ x, x ≠ p → 0 < d x p := fun x hx =>
    lt_of_le_of_ne (hd.nonneg x p) fun e => hx ((hd.eq_zero_iff x p).1 e.symm)
  refine ⟨d (p + 1) p, pos _ (by omega), fun x hx => ?_⟩
  have hx' : d x p < d (p + 1) p := hx
  by_cases e : x = p
  · exact e ▸ hp
  · have : x = p + 1 := by omega
    rw [this] at hx'; exact absurd hx' (lt_irrefl _)

/-- Drill `dev.top.limits.continuity.open-sets-only/count-two`. On `{0, 1}` there are four topologies,
one of them comes from a distance, and three maps `S → S` are continuous when the open sets are `∅`,
`{1}` and `S`. In every topology `∅` and `S` are open; it is known when one knows which of `{0}` and
`{1}` are open, and all four combinations occur. A distance makes both open. Of the four maps only
the exchange of `0` and `1` is not continuous, and it pulls `{1}` back to `{0}`. -/
theorem count_two :
    (Nat.card (TopologicalSpace (Fin 2)) = 4 ∧
      Nat.card {t : TopologicalSpace (Fin 2) // ComesFromDistance t} = 1 ∧
      ((∀ U, IsOpen[S] U ↔ U = ∅ ∨ U = {1} ∨ U = Set.univ) ∧
        Nat.card {f : Fin 2 → Fin 2 // Continuous[S, S] f} = 3)) ∧
    ((∀ t : TopologicalSpace (Fin 2), IsOpen[t] ∅ ∧ IsOpen[t] Set.univ) ∧
      ∀ a b : Prop, ∃! t : TopologicalSpace (Fin 2), (IsOpen[t] {0} ↔ a) ∧ (IsOpen[t] {1} ↔ b)) ∧
    (∀ t : TopologicalSpace (Fin 2), ComesFromDistance t ↔ IsOpen[t] {0} ∧ IsOpen[t] {1}) ∧
    (Nat.card (Fin 2 → Fin 2) = 4 ∧
      (∀ f : Fin 2 → Fin 2, ¬ Continuous[S, S] f ↔ f = Equiv.swap 0 1) ∧
      (Equiv.swap (0 : Fin 2) 1) ⁻¹' {1} = {0}) := by
  have sw : (Equiv.swap (0 : Fin 2) 1) ⁻¹' {1} = {0} := by
    ext x; fin_cases x <;> simp
  have ex : ∀ a b : Prop,
      ∃! t : TopologicalSpace (Fin 2), (IsOpen[t] {0} ↔ a) ∧ (IsOpen[t] {1} ↔ b) := by
    intro a b
    obtain ⟨t, h0, h1⟩ := exists_two a b
    exact ⟨t, ⟨h0, h1⟩, fun t' h => two_ext (h.1.trans h0.symm) (h.2.trans h1.symm)⟩
  have dis : ∀ t : TopologicalSpace (Fin 2),
      ComesFromDistance t ↔ IsOpen[t] {0} ∧ IsOpen[t] {1} := by
    intro t
    constructor
    · rintro ⟨d, hd, h⟩
      exact ⟨(h _).2 (openFor_two hd _), (h _).2 (openFor_two hd _)⟩
    · rintro ⟨h0, h1⟩
      have hd : IsDistance (fun x y : Fin 2 => if x = y then (0 : ℝ) else 1) := by
        refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
        · split_ifs <;> norm_num
        · simp
        · simp only [eq_comm]
        · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num
      refine ⟨_, hd, fun U => iff_of_true ?_ (openFor_two hd U)⟩
      rcases subsets_two U with rfl | rfl | rfl | rfl
      · exact @isOpen_empty _ t
      · exact h0
      · exact h1
      · exact @isOpen_univ _ t
  have cont : ∀ f : Fin 2 → Fin 2, ¬ Continuous[S, S] f ↔ f = Equiv.swap 0 1 := by
    intro f
    have c1 : Continuous[S, S] f ↔ IsOpen[S] (f ⁻¹' {1}) := by
      rw [@continuous_def _ _ S S]
      refine ⟨fun h => h _ (Or.inr (Or.inl rfl)), ?_⟩
      rintro h U (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact h
      · exact Or.inr (Or.inr rfl)
    rw [c1]
    have c2 : IsOpen[S] (f ⁻¹' {1}) ↔ (f 0 = 1 → f 1 = 1) := by
      constructor
      · rintro (h | h | h) h0
        · have : (0 : Fin 2) ∈ f ⁻¹' {1} := h0
          rw [h] at this; exact this.elim
        · have : (1 : Fin 2) ∈ f ⁻¹' {1} := by rw [h]; exact rfl
          exact this
        · have : (1 : Fin 2) ∈ f ⁻¹' {1} := h ▸ Set.mem_univ _
          exact this
      · intro h
        rcases subsets_two (f ⁻¹' {1}) with e | e | e | e
        · exact Or.inl e
        · have h0 : (0 : Fin 2) ∈ f ⁻¹' {1} := e ▸ rfl
          have h1 : (1 : Fin 2) ∈ f ⁻¹' {1} := h h0
          rw [e] at h1; simp at h1
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
    rw [c2]
    clear c1 c2
    revert f; decide
  refine ⟨⟨?_, ?_, fun U => Iff.rfl, ?_⟩,
    ⟨fun t => ⟨@isOpen_empty _ t, @isOpen_univ _ t⟩, ex⟩, dis, by simp, cont, sw⟩
  · have b : Function.Bijective (fun t : TopologicalSpace (Fin 2) =>
        ((IsOpen[t] {0}, IsOpen[t] {1}) : Prop × Prop)) := by
      constructor
      · intro t t' e
        exact two_ext (iff_of_eq (congrArg Prod.fst e)) (iff_of_eq (congrArg Prod.snd e))
      · rintro ⟨a, b⟩
        obtain ⟨t, h0, h1⟩ := exists_two a b
        exact ⟨t, Prod.ext (propext h0) (propext h1)⟩
    rw [Nat.card_eq_of_bijective _ b, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prop]
  · obtain ⟨t, ht, hu⟩ := ex True True
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨t, (dis t).2 (by simpa using ht)⟩⟩
    rw [hu a (by simpa using (dis _).1 a.2), hu b (by simpa using (dis _).1 b.2)]
  · have e : ∀ f : Fin 2 → Fin 2, Continuous[S, S] f ↔ f ≠ Equiv.swap 0 1 := fun f =>
      not_iff_not.1 ((cont f).trans not_not.symm)
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide

/-- The sequence `x` converges to `p` in the topology `t`, as the reading defines it. -/
def ConvergesIn {X : Type*} (t : TopologicalSpace X) (x : ℕ → X) (p : X) : Prop :=
  ∀ U, IsOpen[t] U → p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U

/-- Drill `dev.top.limits.continuity.open-sets-only/limits-in-s`. In `S` the sequence `0, 0, 0, …`
converges to `0` and not to `1`; so the set of its limits is `{0}`, and not `{1}`, `{0, 1}` or `∅`.
The only open set that contains `0` is `S`; the open set `{1}` contains `1` and no term. The sequence
`1, 1, 1, …` converges to both points. -/
theorem limits_in_s :
    (∀ U, IsOpen[S] U ↔ U = ∅ ∨ U = {1} ∨ U = Set.univ) ∧
    ({p | ConvergesIn S (fun _ => 0) p} = {0} ∧
      {p | ConvergesIn S (fun _ => 0) p} ≠ {1} ∧
      {p | ConvergesIn S (fun _ => 0) p} ≠ {0, 1} ∧
      {p | ConvergesIn S (fun _ => 0) p} ≠ ∅) ∧
    (∀ U, IsOpen[S] U ∧ 0 ∈ U ↔ U = Set.univ) ∧
    (IsOpen[S] {1} ∧ (1 : Fin 2) ∈ ({1} : Set (Fin 2)) ∧ (0 : Fin 2) ∉ ({1} : Set (Fin 2))) ∧
    {p | ConvergesIn S (fun _ => 1) p} = {0, 1} := by
  have only : ∀ U, IsOpen[S] U ∧ 0 ∈ U ↔ U = Set.univ := by
    intro U
    constructor
    · rintro ⟨rfl | rfl | rfl, h0⟩
      · exact h0.elim
      · simp at h0
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Set.mem_univ _⟩
  have o1 : IsOpen[S] {1} := Or.inr (Or.inl rfl)
  have n1 : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by simp
  have to0 : ∀ x : ℕ → Fin 2, ConvergesIn S x 0 := fun x U hU h0 =>
    ⟨0, fun n _ => (only U).1 ⟨hU, h0⟩ ▸ Set.mem_univ _⟩
  have not1 : ¬ ConvergesIn S (fun _ => 0) 1 := fun hc => by
    obtain ⟨N, hN⟩ := hc {1} o1 rfl
    exact n1 (hN N le_rfl)
  have e : {p | ConvergesIn S (fun _ => 0) p} = {0} := by
    ext p; fin_cases p
    · simpa using to0 _
    · simpa using not1
  refine ⟨fun U => Iff.rfl, ⟨e, ?_, ?_, ?_⟩, only, ⟨o1, rfl, n1⟩, ?_⟩
  · rw [e]; simp
  · rw [e]; intro h
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Or.inr rfl
    simp at this
  · rw [e]; exact (Set.singleton_nonempty 0).ne_empty
  · ext p; fin_cases p
    · simpa using to0 _
    · have : ConvergesIn S (fun _ => 1) 1 := fun U _ h => ⟨0, fun _ _ => h⟩
      simpa using this

end Arche.Drills.Items.OpenSetsOnly
