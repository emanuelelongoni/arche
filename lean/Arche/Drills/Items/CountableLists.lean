import Arche.Developments.CountableLists.Claim2
import Arche.Developments.CountableLists.Claim3
import Arche.Developments.CountableLists.Claim4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Instances.Irrational

set_option autoImplicit false

open Set

namespace Arche.Drills.Items.CountableLists

/-!
Certificates for the drills of `library/drills/dev.top.base.construct.countable-lists.yaml`.

Bases (`IsBase`), local bases (`IsLocalBase`), the real numbers with the distance 1 between any two
different points (`Dust`) and the space in which a set is open if it is empty or contains 0
(`ZeroInAll X`) are defined in the certificates of the claims of the same reading.
-/

open Arche.Developments.CountableLists

/-! ### What must the list reach? -/

/-- It is enough to know a continuous function `ℝ → ℝ` on `D`, in order to know it everywhere. -/
def Enough (D : Set ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ x ∈ D, f x = g x) → f = g

theorem enough_of_dense {D : Set ℝ} (hD : Dense D) : Enough D :=
  fun _ _ hf hg h => Claim1.agree hf hg hD h

/-- The fractions whose denominator is a power of 2. -/
def dyadic : Set ℝ := {x | ∃ (m : ℤ) (k : ℕ), x = m / 2 ^ k}

theorem dyadic_dense : Dense dyadic := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨⌊x * 2 ^ k⌋ / 2 ^ k, ?_, _, k, rfl⟩
  have h1 := Int.floor_le (x * 2 ^ k)
  have h3 := Int.lt_floor_add_one (x * 2 ^ k)
  rw [div_pow, one_pow] at hk
  have a : (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k ≤ x := (div_le_iff₀ h2).2 h1
  have b : x < (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k + 1 / 2 ^ k := by
    rw [← add_div]
    exact (lt_div_iff₀ h2).2 h3
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem nonzero_dense : Dense {x : ℝ | (∃ q : ℚ, (q : ℝ) = x) ∧ x ≠ 0} :=
  (Rat.denseRange_cast (𝕜 := ℝ)).sdiff_singleton 0

/-- The drill `where-enough`. The first, the third and the fourth set are dense, and it is enough to
know a continuous function on them. The integers do not suffice, by `sin (π x)` and the zero
function; the positive numbers do not, by the zero function and the function that is `x` for `x < 0`
and `0` for `x ≥ 0`. -/
theorem where_enough :
    (Dense dyadic ∧ Enough dyadic) ∧
    ¬ Enough {x : ℝ | ∃ n : ℤ, (n : ℝ) = x} ∧
    (Dense {x : ℝ | (∃ q : ℚ, (q : ℝ) = x) ∧ x ≠ 0} ∧
      Enough {x : ℝ | (∃ q : ℚ, (q : ℝ) = x) ∧ x ≠ 0}) ∧
    (Dense {x : ℝ | ¬ ∃ q : ℚ, (q : ℝ) = x} ∧ Enough {x : ℝ | ¬ ∃ q : ℚ, (q : ℝ) = x}) ∧
    ¬ Enough {x : ℝ | 0 < x} ∧
    -- the examples of the explanation
    (Continuous (fun x : ℝ => Real.sin (Real.pi * x)) ∧
      (∀ n : ℤ, Real.sin (Real.pi * n) = 0) ∧ Real.sin (Real.pi * (1 / 2)) ≠ 0) ∧
    (Continuous (fun x : ℝ => if x < 0 then x else 0) ∧
      (∀ x : ℝ, 0 < x → (if x < 0 then x else 0) = 0) ∧
      (if (-1 : ℝ) < 0 then (-1 : ℝ) else 0) ≠ 0) := by
  have s1 : Continuous (fun x : ℝ => Real.sin (Real.pi * x)) := by fun_prop
  have s2 (n : ℤ) : Real.sin (Real.pi * n) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi n
  have s3 : Real.sin (Real.pi * (1 / 2)) ≠ 0 := by
    rw [mul_one_div, Real.sin_pi_div_two]; exact one_ne_zero
  have m1 : Continuous (fun x : ℝ => if x < 0 then x else 0) := by
    have : (fun x : ℝ => if x < 0 then x else 0) = fun x => min x 0 := by
      funext x
      split_ifs with h
      · exact (min_eq_left h.le).symm
      · exact (min_eq_right (not_lt.1 h)).symm
    rw [this]
    fun_prop
  have m2 (x : ℝ) (h : 0 < x) : (if x < 0 then x else 0) = 0 := ite_eq_right h.le.not_gt
  have m3 : (if (-1 : ℝ) < 0 then (-1 : ℝ) else 0) ≠ 0 := by norm_num
  have irr : Dense {x : ℝ | ¬ ∃ q : ℚ, (q : ℝ) = x} := dense_irrational
  refine ⟨⟨dyadic_dense, enough_of_dense dyadic_dense⟩, fun h => ?_,
    ⟨nonzero_dense, enough_of_dense nonzero_dense⟩, ⟨irr, enough_of_dense irr⟩, fun h => ?_,
    ⟨s1, s2, s3⟩, ⟨m1, m2, m3⟩⟩
  · exact s3 (congrFun (h _ (fun _ => 0) s1 continuous_const
      (by rintro _ ⟨n, rfl⟩; exact s2 n)) (1 / 2))
  · exact m3 (congrFun (h _ (fun _ => 0) m1 continuous_const m2) (-1))

/-! ### Dense and more -/

/-- The drill `open-and-dense`: the answer is no. The numbers other than `√2` are an example. And
for each list `e 0, e 1, ...` of all fractions, the union of the open intervals of the length
`1/2^(n+1)` around `e n` is open and contains all fractions, the lengths add up to 1, and the union
does not cover the numbers from 0 to 2. (The text counts from 1, where the length is `1/2^n`.) -/
theorem open_and_dense :
    ¬ (∀ U : Set ℝ, IsOpen U → (∀ q : ℚ, (q : ℝ) ∈ U) → U = univ) ∧
    (IsOpen {x : ℝ | x ≠ √2} ∧ (∀ q : ℚ, (q : ℝ) ∈ {x : ℝ | x ≠ √2}) ∧
      {x : ℝ | x ≠ √2} ≠ univ) ∧
    (∃ e : ℕ → ℚ, Function.Surjective e) ∧
    ∀ e : ℕ → ℚ, Function.Surjective e →
      ∀ U : Set ℝ, U = (⋃ n, Ioo ((e n : ℝ) - (1 / 2 ^ (n + 1)) / 2) (e n + (1 / 2 ^ (n + 1)) / 2)) →
        IsOpen U ∧ (∀ q : ℚ, (q : ℝ) ∈ U) ∧
        HasSum (fun n : ℕ => (1 / 2 ^ (n + 1) : ℝ)) 1 ∧ ¬ Icc (0 : ℝ) 2 ⊆ U := by
  have ex : IsOpen {x : ℝ | x ≠ √2} ∧ (∀ q : ℚ, (q : ℝ) ∈ {x : ℝ | x ≠ √2}) ∧
      {x : ℝ | x ≠ √2} ≠ univ :=
    ⟨isOpen_ne, fun q h => irrational_sqrt_two ⟨q, h⟩, fun h => (h.symm.subset (mem_univ √2)) rfl⟩
  refine ⟨fun h => ex.2.2 (h _ ex.1 ex.2.1), ex, exists_surjective_nat ℚ, ?_⟩
  rintro e he U rfl
  have sum : HasSum (fun n : ℕ => (1 / 2 ^ (n + 1) : ℝ)) 1 := by
    have := hasSum_geometric_two' 1
    refine this.congr_fun fun n => ?_
    rw [pow_succ]
    field_simp
  refine ⟨isOpen_iUnion fun n => isOpen_Ioo, fun q => ?_, sum, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := he q
    have : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    exact mem_iUnion.2 ⟨n, by constructor <;> linarith⟩
  · have h1 := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) h).trans
      (MeasureTheory.measure_iUnion_le _)
    simp only [Real.volume_Icc, Real.volume_Ioo] at h1
    have h2 (n : ℕ) : (e n : ℝ) + (1 / 2 ^ (n + 1)) / 2 - (e n - (1 / 2 ^ (n + 1)) / 2) =
        1 / 2 ^ (n + 1) := by ring
    simp only [h2] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) sum.summable, sum.tsum_eq,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
    norm_num at h1

/-! ### Is it a base? -/

/-- The open intervals with ends `a < b` that satisfy a condition. -/
def intervals (P : ℝ → ℝ → Prop) : Set (Set ℝ) := {V | ∃ a b : ℝ, a < b ∧ P a b ∧ V = Ioo a b}

/-- A family of intervals is a base if it has members inside each interval around each point. -/
theorem intervals_base {P : ℝ → ℝ → Prop}
    (h : ∀ x r : ℝ, 0 < r → ∃ a b, x - r < a ∧ a < x ∧ x < b ∧ b < x + r ∧ P a b) :
    IsBase (intervals P) := by
  refine ⟨fun V ⟨a, b, _, _, h⟩ => h ▸ isOpen_Ioo, fun U hU x hx => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨a, b, h1, h2, h3, h4, hP⟩ := h x r hr
  refine ⟨_, ⟨a, b, h2.trans h3, hP, rfl⟩, ⟨h2, h3⟩, fun y hy => hs ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨h1.trans hy.1, hy.2.trans h4⟩

/-- The drill `which-bases`: the intervals of length less than 1 and the intervals whose ends are not
fractions are bases of the line. The intervals with integers as ends are not, since none of them lies
between 0 and 1/2; the half-lines are not, since none of them lies in a bounded set, for instance
between 0 and 1. -/
theorem which_bases :
    IsBase (intervals fun a b => b - a < 1) ∧
    ¬ IsBase (intervals fun a b => (∃ m : ℤ, (m : ℝ) = a) ∧ ∃ n : ℤ, (n : ℝ) = b) ∧
    IsBase (intervals fun a b => (¬ ∃ q : ℚ, (q : ℝ) = a) ∧ ¬ ∃ q : ℚ, (q : ℝ) = b) ∧
    ¬ IsBase ({V : Set ℝ | ∃ a : ℝ, V = {x | x < a}} ∪ {V | ∃ a : ℝ, V = {x | x > a}}) ∧
    -- the reasons
    (∀ m n : ℤ, Ioo (m : ℝ) n ⊆ Ioo 0 (1 / 2) → Ioo (m : ℝ) n = ∅) ∧
    (∀ a l u : ℝ, ¬ {x | x < a} ⊆ Icc l u ∧ ¬ {x | x > a} ⊆ Icc l u) := by
  have int (m n : ℤ) (h : Ioo (m : ℝ) n ⊆ Ioo 0 (1 / 2)) : Ioo (m : ℝ) n = ∅ := by
    by_contra k
    have hmn : m < n := by exact_mod_cast nonempty_Ioo.1 (ne_empty_iff_nonempty.1 k)
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have h1 := (h (show (m : ℝ) + 1 / 4 ∈ Ioo (m : ℝ) n by constructor <;> linarith)).1
    have h2 := (h (show (m : ℝ) + 3 / 4 ∈ Ioo (m : ℝ) n by constructor <;> linarith)).2
    have h3 : (-1 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 0 := by linarith
    have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
    have h6 : m < 0 := by exact_mod_cast h4
    omega
  have half (a l u : ℝ) : ¬ {x | x < a} ⊆ Icc l u ∧ ¬ {x | x > a} ⊆ Icc l u := by
    constructor
    · intro h
      have h1 : min a l - 1 < a := by linarith [min_le_left a l]
      have h2 : l ≤ min a l - 1 := (h h1).1
      linarith [min_le_right a l]
    · intro h
      have h1 : max a u + 1 > a := by linarith [le_max_left a u]
      have h2 : max a u + 1 ≤ u := (h h1).2
      linarith [le_max_right a u]
  refine ⟨intervals_base fun x r hr => ?_, fun h => ?_, intervals_base fun x r hr => ?_,
    fun h => ?_, int, half⟩
  · have h1 : 0 < min r 1 := lt_min hr one_pos
    have h2 := min_le_left r 1
    have h3 := min_le_right r 1
    exact ⟨x - min r 1 / 4, x + min r 1 / 4, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · obtain ⟨V, ⟨_, _, _, ⟨⟨m, rfl⟩, n, rfl⟩, rfl⟩, hx, hV⟩ :=
      h.2 (Ioo 0 (1 / 2)) isOpen_Ioo (1 / 4) (by norm_num)
    exact (int m n hV).subset hx
  · obtain ⟨a, ha, h1, h2⟩ := dense_irrational.exists_between (show x - r < x by linarith)
    obtain ⟨b, hb, h3, h4⟩ := dense_irrational.exists_between (show x < x + r by linarith)
    exact ⟨a, b, h1, h2, h3, h4, ha, hb⟩
  · obtain ⟨V, hV, _, hs⟩ := h.2 (Ioo 0 1) isOpen_Ioo (1 / 2) (by norm_num)
    rcases hV with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (half a 0 1).1 (hs.trans Ioo_subset_Icc_self)
    · exact (half a 0 1).2 (hs.trans Ioo_subset_Icc_self)

/-! ### Too hasty -/

/-- The drill `hasty-proof`. In every space with a distance the first two lines follow, and
`B(a, ε)` contains `x`, as the last line says. The third line does not follow: on the real line let
`D` be the fractions, `U` the numbers between 0 and 1, `x = 1/2`, `ε = 1/2`, `a = 1/4`; then
`B(a, ε)` contains `-1/8`, which is not in `U`. With `ε/2` for the distance and for the radius
everything is right. -/
theorem hasty_proof :
    (∀ (X : Type*) [MetricSpace X] (D U : Set X) (x : X), Dense D → IsOpen U → x ∈ U →
      (∃ ε > 0, Metric.ball x ε ⊆ U) ∧
      (∀ ε > 0, ∃ a ∈ D, dist a x < ε) ∧
      (∀ ε > 0, ∀ a, dist a x < ε → x ∈ Metric.ball a ε) ∧
      -- the repair
      (∀ ε > 0, Metric.ball x ε ⊆ U → (∃ a ∈ D, dist a x < ε / 2) ∧
        ∀ a, dist a x < ε / 2 → x ∈ Metric.ball a (ε / 2) ∧ Metric.ball a (ε / 2) ⊆ U)) ∧
    -- the third line fails
    (Dense (range ((↑) : ℚ → ℝ)) ∧ IsOpen (Ioo (0 : ℝ) 1) ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      Metric.ball (1 / 2 : ℝ) (1 / 2) ⊆ Ioo 0 1 ∧ (1 / 4 : ℝ) ∈ range ((↑) : ℚ → ℝ) ∧
      dist (1 / 4 : ℝ) (1 / 2) < 1 / 2 ∧
      (-1 / 8 : ℝ) ∈ Metric.ball (1 / 4 : ℝ) (1 / 2) ∧
      ¬ Metric.ball (1 / 4 : ℝ) (1 / 2) ⊆ Ioo 0 1) := by
  constructor
  · intro X _ D U x hD hU hx
    have near (ε : ℝ) (hε : ε > 0) : ∃ a ∈ D, dist a x < ε :=
      let ⟨a, h, ha⟩ := dense_iff_inter_open.1 hD _ Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self hε⟩
      ⟨a, ha, h⟩
    refine ⟨Metric.isOpen_iff.1 hU x hx, near, fun ε _ a h => Metric.mem_ball'.2 h,
      fun ε hε hs => ⟨near _ (half_pos hε), fun a h => ⟨Metric.mem_ball'.2 h, fun y hy => hs ?_⟩⟩⟩
    have h1 := Metric.mem_ball.1 hy
    exact Metric.mem_ball.2 (by linarith [dist_triangle y a x])
  · have m : (-1 / 8 : ℝ) ∈ Metric.ball (1 / 4 : ℝ) (1 / 2) := by
      rw [Real.ball_eq_Ioo]; norm_num
    refine ⟨Rat.denseRange_cast, isOpen_Ioo, by norm_num, ?_, ⟨1 / 4, by norm_num⟩, ?_, m,
      fun h => ?_⟩
    · rw [Real.ball_eq_Ioo]; norm_num
    · rw [Real.dist_eq, abs_lt]; norm_num
    · have := (h m).1
      norm_num at this

/-! ### Count the shortest lists -/

/-- Suppose that each point `x` has a smallest open set `M x` that contains it, and that different
points have different ones. Then every base contains all of them, they are a base, and so the
smallest base has as many members as there are points. -/
theorem smallest_base {X : Type*} [TopologicalSpace X] [Finite X] (M : X → Set X)
    (inj : Function.Injective M) (hM : ∀ x, IsOpen (M x) ∧ x ∈ M x)
    (small : ∀ x U, IsOpen U → x ∈ U → M x ⊆ U) :
    IsBase (range M) ∧ (∀ B, IsBase B → range M ⊆ B) ∧
      IsLeast {n | ∃ B : Set (Set X), IsBase B ∧ B.ncard = n} (Nat.card X) := by
  have base : IsBase (range M) := ⟨by rintro _ ⟨x, rfl⟩; exact (hM x).1,
    fun U hU x hx => ⟨_, ⟨x, rfl⟩, (hM x).2, small x U hU hx⟩⟩
  have sub (B : Set (Set X)) (hB : IsBase B) : range M ⊆ B := by
    rintro _ ⟨x, rfl⟩
    exact hB.mem_of_smallest (hM x).1 (hM x).2 (small x)
  have card : (range M).ncard = Nat.card X := by
    rw [← image_univ, ncard_image_of_injective _ inj, ncard_univ]
  refine ⟨base, sub, ⟨_, base, card⟩, ?_⟩
  rintro n ⟨B, hB, rfl⟩
  exact card ▸ ncard_le_ncard (sub B hB) (toFinite B)

/-- Six points, and a set is open if it is empty or contains 0. -/
abbrev Six : Type := ZeroInAll (Fin 6)

/-- The same six points, and every set is open. -/
def SixAll : Type := Fin 6

instance : TopologicalSpace SixAll := ⊥
instance : DiscreteTopology SixAll := ⟨rfl⟩
instance : Finite SixAll := inferInstanceAs (Finite (Fin 6))
instance : Finite Six := inferInstanceAs (Finite (Fin 6))

/-- The drill `shortest-lists`: the numbers are 1, 6, 6, 6. -/
theorem shortest_lists :
    -- the first space
    (∀ U : Set Six, IsOpen U ↔ U = ∅ ∨ 0 ∈ U) ∧
    IsLeast {n | ∃ D : Set Six, Dense D ∧ D.ncard = n} 1 ∧
    IsLeast {n | ∃ B : Set (Set Six), IsBase B ∧ B.ncard = n} 6 ∧
    -- `{0}` is dense; `{0, x}` is the smallest open set that contains `x`; these sets belong to
    -- every base, and they are a base
    Dense ({0} : Set Six) ∧
    (∀ x : Six, IsLeast {U : Set Six | IsOpen U ∧ x ∈ U} {0, x}) ∧
    (∀ B : Set (Set Six), IsBase B → (range fun x : Six => ({0, x} : Set Six)) ⊆ B) ∧
    IsBase (range fun x : Six => ({0, x} : Set Six)) ∧
    -- the second space
    (∀ U : Set SixAll, IsOpen U) ∧
    IsLeast {n | ∃ D : Set SixAll, Dense D ∧ D.ncard = n} 6 ∧
    IsLeast {n | ∃ B : Set (Set SixAll), IsBase B ∧ B.ncard = n} 6 ∧
    -- a dense set contains every point; the sets `{x}` belong to every base, and they are a base
    (∀ D : Set SixAll, Dense D → D = univ) ∧
    (∀ B : Set (Set SixAll), IsBase B → (range fun x : SixAll => ({x} : Set SixAll)) ⊆ B) ∧
    IsBase (range fun x : SixAll => ({x} : Set SixAll)) := by
  obtain ⟨b1, b2, b3⟩ := smallest_base (fun x : Six => ({0, x} : Set Six)) pair_injective
    (fun x => ⟨pair_open x, .inr rfl⟩) pair_smallest
  obtain ⟨c1, c2, c3⟩ := smallest_base (fun x : SixAll => ({x} : Set SixAll)) singleton_injective
    (fun x => ⟨isOpen_discrete _, rfl⟩) fun x U _ hx => singleton_subset_iff.2 hx
  have six : Nat.card Six = 6 := Nat.card_fin 6
  have six' : Nat.card SixAll = 6 := Nat.card_fin 6
  rw [six] at b3
  rw [six'] at c3
  have all (D : Set SixAll) (hD : Dense D) : D = univ := by
    rw [← hD.closure_eq, closure_discrete]
  refine ⟨zero_open_iff, ⟨⟨_, zero_dense, ncard_singleton _⟩, ?_⟩, b3, zero_dense,
    fun x => ⟨⟨pair_open x, .inr rfl⟩, fun U hU => pair_smallest x U hU.1 hU.2⟩, b2, b1,
    fun U => isOpen_discrete U, ⟨⟨univ, dense_univ, (ncard_univ _).trans six'⟩, ?_⟩, c3,
    all, c2, c1⟩
  · rintro n ⟨D, hD, rfl⟩
    have : Nonempty Six := ⟨0⟩
    exact (ncard_pos (toFinite D)).2 hD.nonempty
  · rintro n ⟨D, hD, rfl⟩
    rw [all D hD, ncard_univ, six']

/-! ### One list or many -/

/-- Every point has a countable local base. -/
def FirstCountable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ L : Set (Set X), L.Countable ∧ IsLocalBase x L

/-- There is a countable base. -/
def SecondCountable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), B.Countable ∧ IsBase B

theorem SecondCountable.first {X : Type*} [TopologicalSpace X] (h : SecondCountable X) :
    FirstCountable X := fun x =>
  let ⟨_, hc, hB⟩ := h
  ⟨_, hc.mono (sep_subset _ _), hB.localBase x⟩

/-- The drill `local-not-global`. In all four spaces every point has a countable local base. The line
and the plane have countable bases. The real numbers with the distance 1 between different points,
and the real numbers in which a set is open if it is empty or contains 0, have none. -/
theorem local_not_global :
    (FirstCountable ℝ ∧ SecondCountable ℝ) ∧
    (FirstCountable Dust ∧ ¬ SecondCountable Dust) ∧
    (FirstCountable (EuclideanSpace ℝ (Fin 2)) ∧ SecondCountable (EuclideanSpace ℝ (Fin 2))) ∧
    (FirstCountable (ZeroInAll ℝ) ∧ ¬ SecondCountable (ZeroInAll ℝ)) ∧
    -- the reasons: `{x}` is open and belongs to every base; `{{0, x}}` is a local base at `x`, and
    -- `{0, x}` belongs to every base
    (∀ x : Dust, IsOpen ({x} : Set Dust) ∧ ∀ B : Set (Set Dust), IsBase B → {x} ∈ B) ∧
    (∀ x : ZeroInAll ℝ, IsLocalBase x {{0, x}} ∧
      ∀ B : Set (Set (ZeroInAll ℝ)), IsBase B → {0, x} ∈ B) := by
  have line : SecondCountable ℝ := ⟨_, Claim2.rational_countable, Claim2.rational_base⟩
  have plane : SecondCountable (EuclideanSpace ℝ (Fin 2)) := by
    obtain ⟨B, hc, _, hB⟩ := TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin 2))
    exact ⟨B, hc, (isBase_iff B).2 hB⟩
  have loc (x : ZeroInAll ℝ) : IsLocalBase x {{0, x}} :=
    ⟨by rintro V rfl; exact ⟨pair_open x, .inr rfl⟩,
      fun U hU hx => ⟨_, rfl, pair_smallest x U hU hx⟩⟩
  exact ⟨⟨line.first, line⟩,
    ⟨fun x => ⟨_, countable_singleton _, dust_localBase x⟩,
      fun ⟨_, hc, hB⟩ => dust_no_countable_base hB hc⟩,
    ⟨plane.first, plane⟩,
    ⟨fun x => ⟨_, countable_singleton _, loc x⟩, fun ⟨_, hc, hB⟩ => real_no_countable_base hB hc⟩,
    fun x => ⟨dust_singleton_open x, fun _ hB => dust_base hB x⟩,
    fun x => ⟨loc x, fun _ hB => pair_mem_base hB x⟩⟩

end Arche.Drills.Items.CountableLists
