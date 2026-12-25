import Arche.Developments.AllAround.Claim1
import Arche.Developments.AllAround.Claim3
import Arche.Developments.AllAround.Claim4
import Arche.Developments.AllAround.Claim5
import Arche.Developments.AllAround.Claim6
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Irrational

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Items.AllAround

/-!
Certificates for the drills of `library/drills/dev.top.nearness.axioms.all-around.yaml`.

Neighbourhoods `IsNbhd`, the rules for them, distances with their balls and topologies, and continuity
at a point `ContAt` are those of the atoms' certificates.
-/

open Arche.Lessons.First.W4Topology.Neighbourhoods
open Arche.Lessons.First.W4Topology.MetricTopology
open Arche.Lessons.First.W4Topology.AtAPoint (ContAt lineDist line line_eq isMetric_lineDist)
open Arche.Developments.AllAround
open Arche.Developments.OpenSetsOnly.Claim1 (d1 dm)

/-! ### All around zero -/

/-- The set contains an open interval in which `0` lies. -/
def AroundZero (N : Set ℝ) : Prop := ∃ a b : ℝ, 0 ∈ Ioo a b ∧ Ioo a b ⊆ N

/-- The fractions, as a set of real numbers. -/
def fractions : Set ℝ := range ((↑) : ℚ → ℝ)

/-- The drill `neighbourhoods-of-zero`. The first, the fourth and the fifth set are neighbourhoods of
`0`, the other two are not. -/
theorem neighbourhoods_of_zero :
    (AroundZero {x | -1 ≤ x ∧ x ≤ 1} ∧
      ¬ AroundZero {x | ∀ n : ℕ, 1 ≤ n → x ≠ 1 / n} ∧
      ¬ AroundZero fractions ∧
      AroundZero {x | x ≠ 1 / 2} ∧
      AroundZero ({x | |x| < 3} ∪ {7})) ∧
    -- this is what "neighbourhood" means on the real line
    (∀ N : Set ℝ, AroundZero N ↔ IsNbhd inferInstance 0 N) ∧
    -- the reasons of the explanation
    Ioo (-1) 1 ⊆ {x : ℝ | -1 ≤ x ∧ x ≤ 1} ∧ {x : ℝ | |x| < 1 / 2} ⊆ {x | x ≠ 1 / 2} ∧
    (∀ a b : ℝ, 0 ∈ Ioo a b → ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) ∈ Ioo a b) ∧
    ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, y ∉ fractions := by
  have small (a b : ℝ) (h : 0 ∈ Ioo a b) : ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) ∈ Ioo a b := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h.2
    refine ⟨n + 1, Nat.le_add_left 1 n, ?_, ?_⟩
    · exact h.1.trans (by positivity)
    · exact_mod_cast hn
  have irr (a b : ℝ) (h : a < b) : ∃ y ∈ Ioo a b, y ∉ fractions := by
    obtain ⟨y, hy, k⟩ := dense_irrational.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
    exact ⟨y, k, hy⟩
  refine ⟨⟨⟨-1, 1, by norm_num, fun x hx => ⟨hx.1.le, hx.2.le⟩⟩, ?_, ?_,
    ⟨-1 / 2, 1 / 2, by norm_num, fun x hx => hx.2.ne⟩,
    ⟨-3, 3, by norm_num, fun x hx => Or.inl (abs_lt.2 hx)⟩⟩, fun N => ?_,
    fun x hx => ⟨hx.1.le, hx.2.le⟩, fun x hx => ((le_abs_self x).trans_lt hx).ne, small, irr⟩
  · rintro ⟨a, b, h, k⟩
    obtain ⟨n, hn, l⟩ := small a b h
    exact k l n hn rfl
  · rintro ⟨a, b, h, k⟩
    obtain ⟨y, hy, l⟩ := irr a b (h.1.trans h.2)
    exact l (k hy)
  · rw [Claim2.isNbhd_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
    rfl

/-! ### The fourth rule -/

/-- On the integers: the sets that contain `x` and `x + 1`. -/
def next (x : ℤ) : Set (Set ℤ) := {N | x ∈ N ∧ x + 1 ∈ N}

/-- On the integers: the sets that contain `x` and all integers greater than `x`. -/
def upward (x : ℤ) : Set (Set ℤ) := {N | x ∈ N ∧ ∀ y, x < y → y ∈ N}

/-- On the real numbers: the sets that contain all `y` with `x ≤ y < x + r`, for some `r > 0`. -/
def rightward (x : ℝ) : Set (Set ℝ) := {N | ∃ r > 0, ∀ y, x ≤ y → y < x + r → y ∈ N}

/-- On the real numbers: the sets that contain `x` and all but finitely many numbers. -/
def almostAll (x : ℝ) : Set (Set ℝ) := {N | x ∈ N ∧ Nᶜ.Finite}

/-- On the real numbers: the sets that contain all `y` with `|y - x| ≤ 1`. -/
def upToOne (x : ℝ) : Set (Set ℝ) := {N | ∀ y, |y - x| ≤ 1 → y ∈ N}

/-- The drill `which-obey-the-fourth`. The rule holds in the second, the third and the fourth case, and
fails in the first and the last. -/
theorem which_obey_the_fourth :
    (¬ FourthRule next ∧ FourthRule upward ∧ FourthRule rightward ∧ FourthRule almostAll ∧
      ¬ FourthRule upToOne) ∧
    -- the reasons in the first and the last case
    (({0, 1} : Set ℤ) ∈ next 0 ∧ (∀ M ∈ next 0, (1 : ℤ) ∈ M) ∧ ({0, 1} : Set ℤ) ∉ next 1) ∧
    ({y : ℝ | |y| ≤ 1} ∈ upToOne 0 ∧ (∀ M ∈ upToOne 0, (1 : ℝ) ∈ M) ∧
      {y : ℝ | |y| ≤ 1} ∉ upToOne 1) ∧
    -- the sets `M` of the explanation in the other cases
    (∀ x, ∀ N ∈ upward x, {y | x ≤ y} ∈ upward x ∧ ∀ y ∈ {y | x ≤ y}, N ∈ upward y) ∧
    (∀ (x r : ℝ) (N : Set ℝ), 0 < r → (∀ y, x ≤ y → y < x + r → y ∈ N) →
      {y | x ≤ y ∧ y < x + r} ∈ rightward x ∧ ∀ y ∈ {y | x ≤ y ∧ y < x + r}, N ∈ rightward y) ∧
    ∀ x, ∀ N ∈ almostAll x, ∀ y ∈ N, N ∈ almostAll y := by
  have h1 : ({0, 1} : Set ℤ) ∈ next 0 ∧ (∀ M ∈ next 0, (1 : ℤ) ∈ M) ∧
      ({0, 1} : Set ℤ) ∉ next 1 :=
    ⟨by simp [next], fun M hM => by simpa using hM.2, fun h => by simpa using h.2⟩
  have h5 : {y : ℝ | |y| ≤ 1} ∈ upToOne 0 ∧ (∀ M ∈ upToOne 0, (1 : ℝ) ∈ M) ∧
      {y : ℝ | |y| ≤ 1} ∉ upToOne 1 := by
    refine ⟨fun y hy => by simpa using hy, fun M hM => hM 1 (by norm_num), fun h => ?_⟩
    have h2 : |(2 : ℝ)| ≤ 1 := h 2 (by norm_num)
    norm_num at h2
  have h2 (x : ℤ) (N : Set ℤ) (hN : N ∈ upward x) :
      {y | x ≤ y} ∈ upward x ∧ ∀ y ∈ {y | x ≤ y}, N ∈ upward y := by
    refine ⟨⟨le_refl x, fun y hy => hy.le⟩, fun y (hy : x ≤ y) => ⟨?_, fun z hz =>
      hN.2 z (hy.trans_lt hz)⟩⟩
    rcases hy.eq_or_lt with rfl | hy
    exacts [hN.1, hN.2 y hy]
  have h3 (x r : ℝ) (N : Set ℝ) (hr : 0 < r) (hN : ∀ y, x ≤ y → y < x + r → y ∈ N) :
      {y | x ≤ y ∧ y < x + r} ∈ rightward x ∧
        ∀ y ∈ {y | x ≤ y ∧ y < x + r}, N ∈ rightward y :=
    ⟨⟨r, hr, fun y h k => ⟨h, k⟩⟩, fun y hy => ⟨x + r - y, sub_pos.2 hy.2, fun z h k =>
      hN z (hy.1.trans h) (by linarith)⟩⟩
  have h4 (x : ℝ) (N : Set ℝ) (hN : N ∈ almostAll x) (y : ℝ) (hy : y ∈ N) : N ∈ almostAll y :=
    ⟨hy, hN.2⟩
  refine ⟨⟨fun h => ?_, fun x N hN => ⟨_, h2 x N hN⟩, ?_, fun x N hN => ⟨N, hN, h4 x N hN⟩,
    fun h => ?_⟩, h1, h5, h2, h3, h4⟩
  · obtain ⟨M, hM, k⟩ := h 0 _ h1.1
    exact h1.2.2 (k 1 (h1.2.1 M hM))
  · rintro x N ⟨r, hr, hN⟩
    exact ⟨_, h3 x r N hr hN⟩
  · obtain ⟨M, hM, k⟩ := h 0 _ h5.1
    exact h5.2.2 (k 1 (h5.2.1 M hM))

/-- One step: the set of all integers around which `N` lies. -/
def shrink (N : Set ℤ) : Set ℤ := {n | n - 1 ∈ N ∧ n ∈ N ∧ n + 1 ∈ N}

theorem shrink_iterate (k : ℕ) : shrink^[k] (Icc 0 10) = Icc (k : ℤ) (10 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n
    simp only [shrink, mem_ofPred_eq, mem_Icc]
    push_cast
    omega

theorem ncard_shrink (k : ℕ) : (shrink^[k] (Icc 0 10)).ncard = 11 - 2 * k := by
  rw [shrink_iterate, ← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  omega

/-- The drill `shrinking-strip`. The numbers are 9, 7 and 6. In a topological space the second step
changes nothing. -/
theorem shrinking_strip :
    ((shrink (Icc 0 10)).ncard = 9 ∧ (shrink (shrink (Icc 0 10))).ncard = 7 ∧
      IsLeast {k : ℕ | shrink^[k] (Icc 0 10) = ∅} 6) ∧
    -- the numbers of elements after 0, 1, 2, ... steps
    ((List.range 7).map fun k => (shrink^[k] (Icc 0 10)).ncard) = [11, 9, 7, 5, 3, 1, 0] ∧
    -- each step takes away one integer at each end
    (∀ a b : ℤ, shrink (Icc a b) = Icc (a + 1) (b - 1)) ∧
    -- in a topological space
    ∀ (X : Type*) (t : TopologicalSpace X) (N : Set X),
      IsOpen[t] {x | IsNbhd t x N} ∧
      {x | IsNbhd t x {y | IsNbhd t y N}} = {x | IsNbhd t x N} := by
  refine ⟨⟨ncard_shrink 1, ncard_shrink 2, ?_, fun k hk => ?_⟩, ?_, fun a b => ?_,
    fun X t N => ?_⟩
  · change shrink^[6] (Icc 0 10) = ∅
    rw [shrink_iterate]
    exact Icc_eq_empty (by norm_num)
  · have h := ncard_shrink k
    rw [show shrink^[k] (Icc 0 10) = ∅ from hk, ncard_empty] at h
    omega
  · simp only [ncard_shrink]
    decide
  · ext n
    simp only [shrink, mem_ofPred_eq, mem_Icc]
    omega
  · have h := ((Claim3.certificate X).2.2 t).2.2 N
    refine ⟨h, subset_antisymm ?_ fun x hx => ⟨_, h, hx, Subset.rfl⟩⟩
    rintro x ⟨U, _, hx, k⟩
    exact k hx

/-! ### Balls in balls -/

/-- In space: the largest of the differences of the coordinates. -/
def spaceMax (x y : ℝ × ℝ × ℝ) : ℝ := max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|)

/-- In space: the sum of the differences of the coordinates. -/
def spaceSum (x y : ℝ × ℝ × ℝ) : ℝ := |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2|

theorem metric_spaceMax : IsMetric spaceMax where
  nonneg x y := le_max_of_le_left (abs_nonneg _)
  eq_zero x y := by
    constructor
    · intro h
      have h1 : |x.1 - y.1| ≤ 0 := h ▸ le_max_left _ _
      have h2 : |x.2.1 - y.2.1| ≤ 0 := h ▸ (le_max_left _ _).trans (le_max_right _ _)
      have h3 : |x.2.2 - y.2.2| ≤ 0 := h ▸ (le_max_right _ _).trans (le_max_right _ _)
      exact Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h1))
        (Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h2)) (sub_eq_zero.1 (abs_nonpos_iff.1 h3)))
    · rintro rfl
      simp [spaceMax]
  symm x y := by unfold spaceMax; rw [abs_sub_comm x.1, abs_sub_comm x.2.1, abs_sub_comm x.2.2]
  triangle x y z := by
    unfold spaceMax
    refine max_le ?_ (max_le ?_ ?_)
    · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (abs_sub_le _ _ _).trans (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (abs_sub_le _ _ _).trans (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

theorem metric_spaceSum : IsMetric spaceSum where
  nonneg x y := by unfold spaceSum; positivity
  eq_zero x y := by
    constructor
    · intro h
      unfold spaceSum at h
      have a := abs_nonneg (x.1 - y.1)
      have b := abs_nonneg (x.2.1 - y.2.1)
      have c := abs_nonneg (x.2.2 - y.2.2)
      exact Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith)))
        (Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith)))
          (sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))))
    · rintro rfl
      simp [spaceSum]
  symm x y := by unfold spaceSum; rw [abs_sub_comm x.1, abs_sub_comm x.2.1, abs_sub_comm x.2.2]
  triangle x y z := by
    unfold spaceSum
    linarith [abs_sub_le x.1 z.1 y.1, abs_sub_le x.2.1 z.2.1 y.2.1, abs_sub_le x.2.2 z.2.2 y.2.2]

/-- The drill `fitting-balls`. The numbers are 3, 2 and 6, and in the plane and in space both distances
have the same open sets. -/
theorem fitting_balls :
    (IsGreatest {s | ball dm 0 s ⊆ ball d1 0 6} 3 ∧
      IsGreatest {s | ball spaceMax 0 s ⊆ ball spaceSum 0 6} 2 ∧
      IsGreatest {s | ball d1 0 s ⊆ ball dm 0 6} 6) ∧
    (∀ x y : ℝ × ℝ, dm x y = max |x.1 - y.1| |x.2 - y.2| ∧ d1 x y = |x.1 - y.1| + |x.2 - y.2|) ∧
    (IsMetric dm ∧ IsMetric d1 ∧ IsMetric spaceMax ∧ IsMetric spaceSum) ∧
    -- the points that do not fit
    (∀ s > 3, ((3, 3) : ℝ × ℝ) ∈ ball dm 0 s ∧ ((3, 3) : ℝ × ℝ) ∉ ball d1 0 6) ∧
    (∀ s > 6, ((6, 0) : ℝ × ℝ) ∈ ball d1 0 s ∧ ((6, 0) : ℝ × ℝ) ∉ ball dm 0 6) ∧
    -- the same open sets
    (∀ U, IsOpen[metricTopology dm] U ↔ IsOpen[metricTopology d1] U) ∧
    ∀ U, IsOpen[metricTopology spaceMax] U ↔ IsOpen[metricTopology spaceSum] U := by
  have plane (x : ℝ × ℝ) (r : ℝ) : ball dm x (r / 2) ⊆ ball d1 x r := fun y hy => by
    change dm y x < r / 2 at hy
    change d1 y x < r
    linarith [Developments.OpenSetsOnly.Claim1.d1_le_dm y x]
  have plane' (x : ℝ × ℝ) (r : ℝ) : ball d1 x r ⊆ ball dm x r := fun y hy =>
    ((Developments.OpenSetsOnly.Claim1.dm_le_d2 y x).trans
      (Developments.OpenSetsOnly.Claim1.d2_le_d1 y x)).trans_lt hy
  have space (x : ℝ × ℝ × ℝ) (r : ℝ) : ball spaceMax x (r / 3) ⊆ ball spaceSum x r :=
    fun y hy => by
      change max _ (max _ _) < r / 3 at hy
      change _ + _ + _ < r
      rw [max_lt_iff, max_lt_iff] at hy
      linarith [hy.1, hy.2.1, hy.2.2]
  have space' (x : ℝ × ℝ × ℝ) (r : ℝ) : ball spaceSum x r ⊆ ball spaceMax x r := fun y hy => by
    change |y.1 - x.1| + |y.2.1 - x.2.1| + |y.2.2 - x.2.2| < r at hy
    have a := abs_nonneg (y.1 - x.1)
    have b := abs_nonneg (y.2.1 - x.2.1)
    have c := abs_nonneg (y.2.2 - x.2.2)
    have h1 : |y.1 - x.1| < r := by linarith
    have h2 : |y.2.1 - x.2.1| < r := by linarith
    have h3 : |y.2.2 - x.2.2| < r := by linarith
    exact max_lt h1 (max_lt h2 h3)
  have p3 (s : ℝ) (hs : s > 3) :
      ((3, 3) : ℝ × ℝ) ∈ ball dm 0 s ∧ ((3, 3) : ℝ × ℝ) ∉ ball d1 0 6 := by
    constructor
    · change dm (3, 3) 0 < s
      norm_num [dm]
      exact hs
    · change ¬ d1 (3, 3) 0 < 6
      norm_num [d1]
  have p6 (s : ℝ) (hs : s > 6) :
      ((6, 0) : ℝ × ℝ) ∈ ball d1 0 s ∧ ((6, 0) : ℝ × ℝ) ∉ ball dm 0 6 := by
    constructor
    · change d1 (6, 0) 0 < s
      norm_num [d1]
      exact hs
    · change ¬ dm (6, 0) 0 < 6
      norm_num [dm]
  have p2 (s : ℝ) (hs : s > 2) : ((2, 2, 2) : ℝ × ℝ × ℝ) ∈ ball spaceMax 0 s ∧
      ((2, 2, 2) : ℝ × ℝ × ℝ) ∉ ball spaceSum 0 6 := by
    constructor
    · change spaceMax (2, 2, 2) 0 < s
      norm_num [spaceMax]
      exact hs
    · change ¬ spaceSum (2, 2, 2) 0 < 6
      norm_num [spaceSum]
  refine ⟨⟨⟨?_, fun s hs => ?_⟩, ⟨?_, fun s hs => ?_⟩, plane' 0 6, fun s hs => ?_⟩,
    fun _ _ => ⟨rfl, rfl⟩, ⟨Claim4.of_metric Developments.OpenSetsOnly.Claim1.metric_dm,
      Claim4.of_metric Developments.OpenSetsOnly.Claim1.metric_d1, metric_spaceMax,
      metric_spaceSum⟩, p3, p6, fun U => ⟨?_, ?_⟩, fun U => ⟨?_, ?_⟩⟩
  · have h := plane 0 6
    norm_num at h
    exact h
  · exact not_lt.1 fun h => (p3 s h).2 (hs (p3 s h).1)
  · have h := space 0 6
    norm_num at h
    exact h
  · exact not_lt.1 fun h => (p2 s h).2 (hs (p2 s h).1)
  · exact not_lt.1 fun h => (p6 s h).2 (hs (p6 s h).1)
  · exact open_of_balls fun x r hr => ⟨r, hr, plane' x r⟩
  · exact open_of_balls fun x r hr => ⟨r / 2, half_pos hr, plane x r⟩
  · exact open_of_balls fun x r hr => ⟨r, hr, space' x r⟩
  · exact open_of_balls fun x r hr => ⟨r / 3, by positivity, space x r⟩

/-- `2|x - y|`. -/
def twice (x y : ℝ) : ℝ := 2 * |x - y|

/-- The smaller one of `|x - y|` and `1`. -/
noncomputable def atMostOne (x y : ℝ) : ℝ := min |x - y| 1

open Classical in
/-- `1` if `x ≠ y`, and `0` if `x = y`. -/
noncomputable def discrete (x y : ℝ) : ℝ := if x = y then 0 else 1

/-- `|x³ - y³|`. -/
def cubes (x y : ℝ) : ℝ := |x ^ 3 - y ^ 3|

open Classical in
/-- `1 + |x - y|` if `x ≠ y`, and `0` if `x = y`. -/
noncomputable def farApart (x y : ℝ) : ℝ := if x = y then 0 else 1 + |x - y|

theorem cube_mono : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow ⟨1, rfl⟩

theorem metric_twice : IsMetric twice where
  nonneg _ _ := by unfold twice; positivity
  eq_zero x y := by
    unfold twice
    rw [mul_eq_zero, or_iff_right two_ne_zero, abs_eq_zero, sub_eq_zero]
  symm x y := by unfold twice; rw [abs_sub_comm]
  triangle x y z := by unfold twice; linarith [abs_sub_le x z y]

theorem metric_discrete : IsMetric discrete where
  nonneg x y := by unfold discrete; split_ifs <;> norm_num
  eq_zero x y := by unfold discrete; split_ifs with h <;> simp [h]
  symm x y := by unfold discrete; simp only [eq_comm]
  triangle x y z := by
    have n (a b : ℝ) : 0 ≤ discrete a b := by unfold discrete; split_ifs <;> norm_num
    by_cases h : x = z
    · subst h
      linarith [n x x]
    · have h1 : discrete x z = 1 := ite_eq_right h
      have h2 : discrete x y ≤ 1 := by unfold discrete; split_ifs <;> norm_num
      linarith [n z y]

theorem metric_cubes : IsMetric cubes where
  nonneg _ _ := abs_nonneg _
  eq_zero _ _ := (abs_eq_zero.trans sub_eq_zero).trans cube_mono.injective.eq_iff
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem metric_farApart : IsMetric farApart where
  nonneg x y := by unfold farApart; split_ifs <;> positivity
  eq_zero x y := by
    unfold farApart
    split_ifs with h
    · simp [h]
    · exact iff_of_false (by positivity) h
  symm x y := by unfold farApart; simp only [eq_comm, abs_sub_comm]
  triangle x y z := by
    have n (a b : ℝ) : 0 ≤ farApart a b := by unfold farApart; split_ifs <;> positivity
    have le (a b : ℝ) : farApart a b ≤ 1 + |a - b| := by
      unfold farApart
      split_ifs
      · positivity
      · exact le_rfl
    by_cases h : x = z
    · subst h
      linarith [n x x]
    by_cases k : z = y
    · subst k
      linarith [n z z]
    have h1 : farApart x z = 1 + |x - z| := ite_eq_right h
    have h2 : farApart z y = 1 + |z - y| := ite_eq_right k
    linarith [le x y, abs_sub_le x z y]

/-- If the ball of radius 1 around each point is this point alone, every set is open. -/
theorem all_open {d : ℝ → ℝ → ℝ} (h : ∀ x, ball d x 1 = {x}) (U : Set ℝ) :
    IsOpen[metricTopology d] U := fun x hx =>
  ⟨1, one_pos, by rw [h x]; exact singleton_subset_iff.2 hx⟩

/-- The drill `same-open-sets`. The first, the second and the fourth distance give the usual open sets,
the third and the fifth do not: for them every set is open. -/
theorem same_open_sets :
    ((∀ U, IsOpen[metricTopology twice] U ↔ IsOpen[metricTopology lineDist] U) ∧
      (∀ U, IsOpen[metricTopology atMostOne] U ↔ IsOpen[metricTopology lineDist] U) ∧
      ¬ (∀ U, IsOpen[metricTopology discrete] U ↔ IsOpen[metricTopology lineDist] U) ∧
      (∀ U, IsOpen[metricTopology cubes] U ↔ IsOpen[metricTopology lineDist] U) ∧
      ¬ ∀ U, IsOpen[metricTopology farApart] U ↔ IsOpen[metricTopology lineDist] U) ∧
    (∀ x y, lineDist x y = |x - y|) ∧
    -- each of them is a distance
    (IsMetric lineDist ∧ IsMetric twice ∧ IsMetric atMostOne ∧ IsMetric discrete ∧
      IsMetric cubes ∧ IsMetric farApart) ∧
    -- the balls of the explanation
    (∀ x r, ball twice x r = ball lineDist x (r / 2)) ∧
    (∀ x, ∀ r ≤ 1, ball atMostOne x r = ball lineDist x r) ∧
    (∀ x, ball discrete x 1 = {x} ∧ ball farApart x 1 = {x}) ∧
    (∀ U, IsOpen[metricTopology discrete] U ∧ IsOpen[metricTopology farApart] U) ∧
    -- `x³` is near `a³` exactly if `x` is near `a`
    ∀ a : ℝ, ∀ r > 0, (∃ s > 0, ∀ x, |x - a| < s → |x ^ 3 - a ^ 3| < r) ∧
      ∃ s > 0, ∀ x, |x ^ 3 - a ^ 3| < s → |x - a| < r := by
  have b1 (x r : ℝ) : ball twice x r = ball lineDist x (r / 2) := by
    ext y
    change 2 * |y - x| < r ↔ |y - x| < r / 2
    constructor <;> intro h <;> linarith
  have b3 (x : ℝ) : ball discrete x 1 = {x} := by
    ext y
    change discrete y x < 1 ↔ y = x
    unfold discrete
    split_ifs with h <;> simp [h]
  have b5 (x : ℝ) : ball farApart x 1 = {x} := by
    ext y
    change farApart y x < 1 ↔ y = x
    unfold farApart
    split_ifs with h <;> simp [h]
  have near (a r : ℝ) (hr : r > 0) : (∃ s > 0, ∀ x, |x - a| < s → |x ^ 3 - a ^ 3| < r) ∧
      ∃ s > 0, ∀ x, |x ^ 3 - a ^ 3| < s → |x - a| < r := by
    constructor
    · exact Metric.continuous_iff.1 (continuous_pow 3 : Continuous fun x : ℝ => x ^ 3) a r hr
    · have l : (a - r) ^ 3 < a ^ 3 := cube_mono (sub_lt_self a hr)
      have u : a ^ 3 < (a + r) ^ 3 := cube_mono (lt_add_of_pos_right a hr)
      refine ⟨min (a ^ 3 - (a - r) ^ 3) ((a + r) ^ 3 - a ^ 3),
        lt_min (sub_pos.2 l) (sub_pos.2 u), fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hx
      have h3 : (a - r) ^ 3 < x ^ 3 := by linarith [(abs_lt.1 h1).1]
      have h4 : x ^ 3 < (a + r) ^ 3 := by linarith [(abs_lt.1 h2).2]
      exact abs_lt.2 ⟨by linarith [cube_mono.lt_iff_lt.1 h3], by linarith [cube_mono.lt_iff_lt.1 h4]⟩
  have point : ¬ IsOpen[metricTopology lineDist] ({0} : Set ℝ) := by
    change ¬ IsOpen[line] _
    rw [line_eq]
    exact not_isOpen_singleton (0 : ℝ)
  refine ⟨⟨fun U => ⟨open_of_balls fun x r hr => ⟨r / 2, half_pos hr, (b1 x r).ge⟩,
      open_of_balls fun x r hr => ⟨r, hr, ?_⟩⟩, fun U => ?_,
      fun h => point ((h _).1 (all_open b3 _)), fun U => ⟨open_of_balls fun x r hr => ?_,
        open_of_balls fun x r hr => ?_⟩, fun h => point ((h _).1 (all_open b5 _))⟩,
    fun _ _ => rfl, ⟨isMetric_lineDist, metric_twice, Claim6.metric_cut isMetric_lineDist,
      metric_discrete, metric_cubes, metric_farApart⟩, b1,
    fun x r hr => Claim6.ball_cut lineDist x hr, fun x => ⟨b3 x, b5 x⟩,
    fun U => ⟨all_open b3 U, all_open b5 U⟩, near⟩
  · rw [b1]
    exact ball_mono _ x (by linarith)
  · change IsOpen[metricTopology (Claim6.cut lineDist)] U ↔ _
    rw [Claim6.topology_cut]
  · exact (near x r hr).1
  · exact (near x r hr).2

/-! ### Continuous where? -/

open Classical in
/-- `x²` if `x` is a fraction, and `c` if `x` is not a fraction. -/
noncomputable def squareOr (c x : ℝ) : ℝ := if Irrational x then c else x ^ 2

theorem squareOr_iff (c a : ℝ) : ContinuousAt (squareOr c) a ↔ a ^ 2 = c := by
  constructor
  · intro h
    -- the values at the other numbers near `a`, and the values at the fractions near `a`
    have h1 : squareOr c a = c := by
      have : (𝓝[{x | Irrational x}] a).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (dense_irrational a)
      refine tendsto_nhds_unique (l := 𝓝[{x | Irrational x}] a) (h.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (ite_eq_left hx).symm
    have h2 : squareOr c a = a ^ 2 := by
      have : (𝓝[range ((↑) : ℚ → ℝ)] a).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (Rat.denseRange_cast (𝕜 := ℝ) a)
      refine tendsto_nhds_unique (l := 𝓝[range ((↑) : ℚ → ℝ)] a)
        (h.mono_left nhdsWithin_le_nhds)
        (((continuous_pow 2).continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (ite_eq_right fun k => k hx).symm
    exact h2.symm.trans h1
  · rintro rfl
    have h0 : squareOr (a ^ 2) a = a ^ 2 := ite_self _
    refine Metric.continuousAt_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1
      (continuous_pow 2 : Continuous fun x : ℝ => x ^ 2) a ε hε
    refine ⟨δ, hδ, fun {x} hx => ?_⟩
    rw [h0]
    unfold squareOr
    split_ifs
    · rwa [dist_self]
    · exact h x hx

/-- The drill `continuous-at-how-many`. The numbers are 2, 1 and 0. -/
theorem continuous_at_how_many :
    ({a | ContAt inferInstance inferInstance (squareOr 1) a}.ncard = 2 ∧
      {a | ContAt inferInstance inferInstance (squareOr 0) a}.ncard = 1 ∧
      {a | ContAt inferInstance inferInstance (squareOr (-1)) a}.ncard = 0) ∧
    -- the function
    (∀ c x, (x ∈ fractions → squareOr c x = x ^ 2) ∧ (x ∉ fractions → squareOr c x = c)) ∧
    -- the reason: it is continuous at `a` exactly if `a² = c`, for every real number `c`
    (∀ c a, ContAt inferInstance inferInstance (squareOr c) a ↔ a ^ 2 = c) ∧
    {a : ℝ | a ^ 2 = 1} = {1, -1} ∧ {a : ℝ | a ^ 2 = 0} = {0} ∧ {a : ℝ | a ^ 2 = -1} = ∅ := by
  have key (c a : ℝ) : ContAt inferInstance inferInstance (squareOr c) a ↔ a ^ 2 = c :=
    (Claim5.contAt_iff_continuousAt _ a).trans (squareOr_iff c a)
  have e1 : {a : ℝ | a ^ 2 = 1} = {1, -1} := by
    ext a
    change a ^ 2 = 1 ↔ a = 1 ∨ a = -1
    rw [← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg, one_pow]
  have e2 : {a : ℝ | a ^ 2 = 0} = {0} := ext fun a => sq_eq_zero_iff
  have e3 : {a : ℝ | a ^ 2 = -1} = ∅ :=
    eq_empty_of_forall_notMem fun a (ha : a ^ 2 = -1) => by linarith [sq_nonneg a]
  refine ⟨⟨?_, ?_, ?_⟩, fun c x => ⟨fun h => ite_eq_right fun k => k h, fun h => ite_eq_left h⟩,
    key, e1, e2, e3⟩
  · simp only [key, e1]
    exact ncard_pair (by norm_num)
  · simp only [key, e2]
    exact ncard_singleton 0
  · simp only [key, e3]
    exact ncard_empty ℝ

open Classical in
/-- `0` for `x ≤ 1` and `5` for `x > 1`. -/
noncomputable def jump (x : ℝ) : ℝ := if x ≤ 1 then 0 else 5

/-- The drill `open-preimage`. The answer is no. -/
theorem open_preimage :
    (¬ ∀ g : ℝ → ℝ, ContAt inferInstance inferInstance g 0 →
      ∀ a b : ℝ, g 0 ∈ Ioo a b → IsOpen {x | g x ∈ Ioo a b}) ∧
    -- it must be a neighbourhood of 0
    (∀ g : ℝ → ℝ, ContAt inferInstance inferInstance g 0 →
      ∀ a b : ℝ, g 0 ∈ Ioo a b → IsNbhd inferInstance 0 {x | g x ∈ Ioo a b}) ∧
    -- the example
    (∀ x, (x ≤ 1 → jump x = 0) ∧ (1 < x → jump x = 5)) ∧
    ContAt inferInstance inferInstance jump 0 ∧ jump 0 ∈ Ioo (-1) 1 ∧
    {x | jump x ∈ Ioo (-1) 1} = {x | x ≤ 1} ∧ ¬ IsOpen {x : ℝ | x ≤ 1} ∧
    IsNbhd inferInstance 0 {x : ℝ | x ≤ 1} := by
  have j0 (x : ℝ) (h : x ≤ 1) : jump x = 0 := ite_eq_left h
  have j5 (x : ℝ) (h : 1 < x) : jump x = 5 := ite_eq_right (not_le.2 h)
  have hc : ContAt inferInstance inferInstance jump 0 := by
    refine (Claim5.contAt_iff_continuousAt _ _).2 ?_
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds (zero_lt_one' ℝ)] with x hx
    exact (j0 x (le_of_lt hx)).symm
  have hm : jump 0 ∈ Ioo (-1) 1 := by
    rw [j0 0 zero_le_one]
    norm_num
  have hp : {x | jump x ∈ Ioo (-1) 1} = {x | x ≤ 1} := by
    ext x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine le_of_not_gt fun (k : 1 < x) => ?_
      have h2 : jump x < 1 := h.2
      rw [j5 x k] at h2
      norm_num at h2
    · change jump x ∈ Ioo (-1) 1
      rw [j0 x h]
      norm_num
  have ho : ¬ IsOpen {x : ℝ | x ≤ 1} := fun h => by
    obtain ⟨y, hy, k⟩ := Claim2.certificate.{0}.2.2.2 _ h (le_refl (1 : ℝ))
    exact absurd hy (not_le.2 k)
  have nb (g : ℝ → ℝ) (hg : ContAt inferInstance inferInstance g 0) (a b : ℝ)
      (h : g 0 ∈ Ioo a b) : IsNbhd inferInstance 0 {x | g x ∈ Ioo a b} :=
    hg _ ⟨Ioo a b, isOpen_Ioo, h, Subset.rfl⟩
  exact ⟨fun h => ho (hp ▸ h jump hc (-1) 1 hm), nb, fun x => ⟨j0 x, j5 x⟩, hc, hm, hp, ho,
    hp ▸ nb jump hc (-1) 1 hm⟩

end Arche.Drills.Items.AllAround
