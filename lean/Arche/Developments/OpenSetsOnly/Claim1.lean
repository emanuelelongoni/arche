import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OpenSetsOnly.Claim1

/-!
Certificate for the claim `m1` of `dev.top.limits.continuity.open-sets-only`, stated in
the opening, the section "What arriving asks" and the sentence after the definition of a topology.

The plane is `ℝ × ℝ`, and `x.1`, `x.2` are the coordinates of `x`.
-/

/-- The axioms of a distance: `d x y ≥ 0`, it is 0 exactly when `x = y`, it is symmetric, and the
triangle inequality holds. -/
structure IsMetric {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

/-- The ball `B(p, r)`: all points `x` with `d x p < r`. -/
def ball {X : Type*} (d : X → X → ℝ) (p : X) (r : ℝ) : Set X := {x | d x p < r}

/-- A set is open for `d` if it contains with each of its points a ball around it. -/
def IsOpenFor {X : Type*} (d : X → X → ℝ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ r > 0, ball d p r ⊆ U

/-- `x` converges to `p` for `d`: each ball around `p` contains all terms from some place on. -/
def ConvergesFor {X : Type*} (d : X → X → ℝ) (x : ℕ → X) (p : X) : Prop :=
  ∀ r > 0, ∃ N, ∀ n ≥ N, x n ∈ ball d p r

/-- The usual distance (the crow). -/
noncomputable def d2 (x y : ℝ × ℝ) : ℝ := √((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

/-- The taxi. -/
def d1 (x y : ℝ × ℝ) : ℝ := |x.1 - y.1| + |x.2 - y.2|

/-- The king. -/
def dm (x y : ℝ × ℝ) : ℝ := max |x.1 - y.1| |x.2 - y.2|

/-- The clerk. -/
noncomputable def d' (x y : ℝ × ℝ) : ℝ := min (d2 x y) 1

theorem metric_d2 : IsMetric d2 where
  nonneg x y := Real.sqrt_nonneg _
  eq_zero x y := by
    unfold d2
    rw [Real.sqrt_eq_zero (by positivity), Prod.ext_iff]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  symm x y := by unfold d2; congr 1; ring
  triangle x y z := by
    unfold d2
    have hP := Real.sq_sqrt (show 0 ≤ (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 by positivity)
    have hQ := Real.sq_sqrt (show 0 ≤ (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 by positivity)
    have nP := Real.sqrt_nonneg ((x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2)
    have nQ := Real.sqrt_nonneg ((z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2)
    generalize √((x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) = P at *
    generalize √((z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2) = Q at *
    -- the inequality of Cauchy and Schwarz
    have cs : (x.1 - z.1) * (z.1 - y.1) + (x.2 - z.2) * (z.2 - y.2) ≤ P * Q := by
      refine le_of_sq_le_sq ?_ (mul_nonneg nP nQ)
      rw [mul_pow, hP, hQ]
      nlinarith [sq_nonneg ((x.1 - z.1) * (z.2 - y.2) - (x.2 - z.2) * (z.1 - y.1))]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

theorem metric_d1 : IsMetric d1 where
  nonneg x y := by unfold d1; positivity
  eq_zero x y := by
    unfold d1
    rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero,
      sub_eq_zero, sub_eq_zero, Prod.ext_iff]
  symm x y := by unfold d1; rw [abs_sub_comm x.1, abs_sub_comm x.2]
  triangle x y z := by
    unfold d1
    linarith [abs_sub_le x.1 z.1 y.1, abs_sub_le x.2 z.2 y.2]

theorem metric_dm : IsMetric dm where
  nonneg x y := le_max_of_le_left (abs_nonneg _)
  eq_zero x y := by
    unfold dm
    constructor
    · intro h
      have h1 := h ▸ le_max_left |x.1 - y.1| |x.2 - y.2|
      have h2 := h ▸ le_max_right |x.1 - y.1| |x.2 - y.2|
      exact Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h1)) (sub_eq_zero.1 (abs_nonpos_iff.1 h2))
    · rintro rfl
      simp
  symm x y := by unfold dm; rw [abs_sub_comm x.1, abs_sub_comm x.2]
  triangle x y z := by
    unfold dm
    exact max_le
      ((abs_sub_le x.1 z.1 y.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_sub_le x.2 z.2 y.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem metric_d' : IsMetric d' where
  nonneg x y := le_min (metric_d2.nonneg x y) zero_le_one
  eq_zero x y := by
    rw [← metric_d2.eq_zero x y]
    unfold d'
    constructor
    · intro h
      rcases min_choice (d2 x y) 1 with k | k <;> linarith
    · intro h
      rw [h]
      norm_num
  symm x y := by unfold d'; rw [metric_d2.symm]
  triangle x y z := by
    have t := metric_d2.triangle x y z
    have a := metric_d2.nonneg x z
    have b := metric_d2.nonneg z y
    unfold d'
    rcases min_cases (d2 x z) 1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases (d2 z y) 1 with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [h, k]
    · exact (min_le_left _ _).trans t
    all_goals exact (min_le_right _ _).trans (by linarith)

theorem dm_le_d2 (x y : ℝ × ℝ) : dm x y ≤ d2 x y :=
  max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.2 - y.2)]))
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.1 - y.1)]))

theorem d2_le_d1 (x y : ℝ × ℝ) : d2 x y ≤ d1 x y := by
  refine Real.sqrt_le_iff.2 ⟨metric_d1.nonneg x y, ?_⟩
  unfold d1
  nlinarith [mul_nonneg (abs_nonneg (x.1 - y.1)) (abs_nonneg (x.2 - y.2)),
    sq_abs (x.1 - y.1), sq_abs (x.2 - y.2)]

theorem d1_le_dm (x y : ℝ × ℝ) : d1 x y ≤ 2 * dm x y := by
  unfold d1 dm
  linarith [le_max_left |x.1 - y.1| |x.2 - y.2|, le_max_right |x.1 - y.1| |x.2 - y.2|]

/-- Small for `a` implies small for `b`. -/
def Controls (a b : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ r > 0, ∃ s > 0, ∀ x p, a x p < s → b x p < r

theorem Controls.trans {a b c : ℝ × ℝ → ℝ × ℝ → ℝ} (h : Controls a b) (k : Controls b c) :
    Controls a c := fun r hr =>
  let ⟨s, hs, h1⟩ := k r hr
  let ⟨t, ht, h2⟩ := h s hs
  ⟨t, ht, fun x p hx => h1 x p (h2 x p hx)⟩

theorem Controls.converges {a b : ℝ × ℝ → ℝ × ℝ → ℝ} (h : Controls a b) {x : ℕ → ℝ × ℝ}
    {p : ℝ × ℝ} (hx : ConvergesFor a x p) : ConvergesFor b x p := fun r hr =>
  let ⟨s, hs, h1⟩ := h r hr
  let ⟨N, hN⟩ := hx s hs
  ⟨N, fun n hn => h1 _ _ (hN n hn)⟩

theorem Controls.isOpen {a b : ℝ × ℝ → ℝ × ℝ → ℝ} (h : Controls a b) {U : Set (ℝ × ℝ)}
    (hU : IsOpenFor b U) : IsOpenFor a U := fun p hp =>
  let ⟨r, hr, h1⟩ := hU p hp
  let ⟨s, hs, h2⟩ := h r hr
  ⟨s, hs, fun _ hx => h1 (h2 _ _ hx)⟩

/-- Each of the four controls the usual distance and is controlled by it. -/
theorem controls {a : ℝ × ℝ → ℝ × ℝ → ℝ} (ha : a ∈ ({d2, d1, dm, d'} : Set _)) :
    Controls a d2 ∧ Controls d2 a := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨fun r hr => ⟨r, hr, fun _ _ h => h⟩, fun r hr => ⟨r, hr, fun _ _ h => h⟩⟩
  · exact ⟨fun r hr => ⟨r, hr, fun x p h => (d2_le_d1 x p).trans_lt h⟩,
      fun r hr => ⟨r / 2, by positivity, fun x p h => by
        linarith [d1_le_dm x p, dm_le_d2 x p]⟩⟩
  · exact ⟨fun r hr => ⟨r / 2, by positivity, fun x p h => by
        linarith [d1_le_dm x p, d2_le_d1 x p]⟩,
      fun r hr => ⟨r, hr, fun x p h => (dm_le_d2 x p).trans_lt h⟩⟩
  · refine ⟨fun r hr => ⟨min r 1, by positivity, fun x p h => ?_⟩,
      fun r hr => ⟨r, hr, fun x p h => (min_le_left _ _).trans_lt h⟩⟩
    have h1 : d' x p < 1 := h.trans_le (min_le_right _ _)
    have h2 : d' x p < r := h.trans_le (min_le_left _ _)
    unfold d' at h1 h2
    rcases min_choice (d2 x p) 1 with k | k <;> rw [k] at h1 h2
    · exact h2
    · exact absurd h1 (lt_irrefl _)

/-- The claim `m1`. -/
theorem certificate :
    -- all four are metrics
    (IsMetric d2 ∧ IsMetric d1 ∧ IsMetric dm ∧ IsMetric d') ∧
    -- from (0,0) to (3,4)
    (d2 (0, 0) (3, 4) = 5 ∧ d1 (0, 0) (3, 4) = 7 ∧ dm (0, 0) (3, 4) = 4) ∧
    -- the king's number is at most the crow's, and so on
    (∀ x y, dm x y ≤ d2 x y ∧ d2 x y ≤ d1 x y ∧ d1 x y ≤ 2 * dm x y) ∧
    -- for any two of the four, the same sequences converge to the same points
    (∀ a ∈ ({d2, d1, dm, d'} : Set (ℝ × ℝ → ℝ × ℝ → ℝ)),
      ∀ b ∈ ({d2, d1, dm, d'} : Set (ℝ × ℝ → ℝ × ℝ → ℝ)),
      ∀ (x : ℕ → ℝ × ℝ) (p : ℝ × ℝ), ConvergesFor a x p ↔ ConvergesFor b x p) ∧
    -- and the same sets are open
    (∀ a ∈ ({d2, d1, dm, d'} : Set (ℝ × ℝ → ℝ × ℝ → ℝ)),
      ∀ b ∈ ({d2, d1, dm, d'} : Set (ℝ × ℝ → ℝ × ℝ → ℝ)),
      ∀ U : Set (ℝ × ℝ), IsOpenFor a U ↔ IsOpenFor b U) := by
  refine ⟨⟨metric_d2, metric_d1, metric_dm, metric_d'⟩, ⟨?_, ?_, ?_⟩,
    fun x y => ⟨dm_le_d2 x y, d2_le_d1 x y, d1_le_dm x y⟩, fun a ha b hb x p => ?_,
    fun a ha b hb U => ?_⟩
  · unfold d2
    rw [show ((0 : ℝ) - 3) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · norm_num [d1]
  · norm_num [dm]
  · exact ⟨((controls ha).1.trans (controls hb).2).converges,
      ((controls hb).1.trans (controls ha).2).converges⟩
  · exact ⟨((controls hb).1.trans (controls ha).2).isOpen,
      ((controls ha).1.trans (controls hb).2).isOpen⟩

end Arche.Developments.OpenSetsOnly.Claim1
