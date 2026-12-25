import Arche.Lessons.First.W4Topology.NetsOfNumbers
import Mathlib.Data.PNat.Interval
import Mathlib.Order.Interval.Set.Infinite

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.top.filters.nets-suffice.many-early-stages`, stated in the
opening, in "What a proof takes from the numbers" and in the pause on bounded subnets.

`Stages I` says that the set `I` is not empty and that any two stages have a common later one;
`i ≤ j` means that `j` is later than `i`, and it is reflexive and transitive. `Converges η x` says
that for every open set `U` around `x` there is a stage from which on `η` is in `U`. A subnet
(`Subnet`) is given by a nondecreasing map of the stages that passes every stage.
-/

namespace Arche.Developments.ManyEarlyStages.Claim1

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.Nets (Converges limits_meet)
open Arche.Lessons.First.W4Topology.NetsOfNumbers

universe u w

/-- The stages that are later than `i`. -/
abbrev From {I : Type w} [Preorder I] (i : I) : Type w := {j : I // i ≤ j}

/-- Two of them have a common later stage, and it is later than `i` too. -/
theorem stages_from {I : Type w} [Preorder I] (hI : Stages I) (i : I) : Stages (From i) := by
  refine ⟨⟨⟨i, le_rfl⟩⟩, fun j k => ?_⟩
  obtain ⟨l, hj, hk⟩ := hI.2 j.1 k.1
  exact ⟨⟨l, j.2.trans hj⟩, hj, hk⟩

/-- Cutting off the beginning gives a subnet. -/
theorem subnet_from {I : Type w} [Preorder I] (hI : Stages I) {X : Type u} (η : I → X) (i : I) :
    Subnet η fun j : From i => η j.1 := by
  refine ⟨hI, stages_from hI i, Subtype.val, fun _ _ h => h, fun j => ?_, rfl⟩
  obtain ⟨k, hj, hi⟩ := hI.2 j i
  exact ⟨⟨k, hi⟩, hj⟩

/-- A subnet of a convergent net converges to the same limit. -/
theorem subnet_converges {I : Type w} [Preorder I] {J : Type*} [Preorder J] {X : Type u}
    [TopologicalSpace X] {η : I → X} {ν : J → X} {x : X} (hν : Subnet η ν) (h : Converges η x) :
    Converges ν x := by
  obtain ⟨_, _, φ, mono, cofinal, rfl⟩ := hν
  intro U hU hx
  obtain ⟨i, hi⟩ := h U hU hx
  obtain ⟨j, hj⟩ := cofinal i
  exact ⟨j, fun k hk => hi _ (hj.trans (mono hk))⟩

/-- The sum of two nets with the same stages: from the common later stage on both are near. -/
theorem sum_converges {I : Type w} [Preorder I] (hI : Stages I) {a b : I → ℝ} {s t : ℝ}
    (ha : Converges a s) (hb : Converges b t) : Converges (fun i => a i + b i) (s + t) := by
  refine (converges_iff_eps _ _).2 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (converges_iff_eps a s).1 ha _ (half_pos hε)
  obtain ⟨j, hj⟩ := (converges_iff_eps b t).1 hb _ (half_pos hε)
  obtain ⟨k, hik, hjk⟩ := hI.2 i j
  refine ⟨k, fun l hl => ?_⟩
  have h1 := abs_lt.1 (hi l (hik.trans hl))
  have h2 := abs_lt.1 (hj l (hjk.trans hl))
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The places `1, 2, 3, …` in their usual order. -/
theorem stages_pnat : Stages ℕ+ :=
  ⟨⟨1⟩, fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the numbers `2⁻ⁿ` at all integers: a net that converges to `0`; at the places
    -- `-1, -2, -3, …` stand `2, 4, 8, …`, and the net is not bounded
    (Stages ℤ ∧ Converges (fun n : ℤ => (2 : ℝ) ^ (-n)) 0 ∧
      (∀ k : ℕ, (2 : ℝ) ^ (-(-k : ℤ)) = 2 ^ k) ∧ ¬ ∃ M : ℝ, ∀ n : ℤ, |(2 : ℝ) ^ (-n)| ≤ M) ∧
    -- before each place there are infinitely many others
    (∀ i : ℤ, {j | j < i}.Infinite) ∧
    -- the stages `0, 1, 2, …` give a bounded subnet
    (Subnet (fun n : ℤ => (2 : ℝ) ^ (-n)) (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) ∧
      ∀ n : ℕ, |(2 : ℝ) ^ (-(n : ℤ))| ≤ 1) ∧
    -- the stages later than a given one are a directed set and give a subnet
    (∀ (I : Type w) [Preorder I], Stages I → ∀ i : I, Stages (From i) ∧
      ∀ (X : Type u) (η : I → X), Subnet η fun j : From i => η j.1) ∧
    -- a convergent net of real numbers is bounded from some stage on, and has a bounded subnet
    -- that converges to the same limit
    (∀ (I : Type w) [Preorder I] (η : I → ℝ) (x : ℝ), Stages I → Converges η x →
      (∃ (i : I) (M : ℝ), ∀ j ≥ i, |η j| ≤ M) ∧
      ∃ (J : Type w) (_ : Preorder J) (ν : J → ℝ) (M : ℝ),
        Subnet η ν ∧ Converges ν x ∧ ∀ j, |ν j| ≤ M) ∧
    -- the sum of two convergent nets with the same stages
    (∀ (I : Type w) [Preorder I] (a b : I → ℝ) (s t : ℝ), Stages I → Converges a s →
      Converges b t → Converges (fun i => a i + b i) (s + t)) ∧
    -- a net in a Hausdorff space has at most one limit
    (∀ (I : Type w) [Preorder I] (X : Type u) [TopologicalSpace X] [T2Space X] (η : I → X)
      (x y : X), Stages I → Converges η x → Converges η y → x = y) ∧
    -- a convergent sequence of real numbers is bounded
    ∀ (a : ℕ+ → ℝ) (x : ℝ), Converges a x → ∃ M : ℝ, ∀ n, |a n| ≤ M := by
  have small (n : ℕ) : |(2 : ℝ) ^ (-(n : ℤ))| ≤ 1 := by
    rw [abs_of_pos (by positivity), zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨⟨stages_int, halves_converges, halves_neg, halves_unbounded⟩, Iio_infinite,
    ⟨⟨stages_int, days, fun n => (n : ℤ), fun _ _ h => Int.ofNat_le.2 h,
      fun i => ⟨i.toNat, Int.self_le_toNat i⟩, rfl⟩, small⟩,
    fun I _ hI i => ⟨stages_from hI i, fun X η => subnet_from hI η i⟩,
    fun I _ η x hI hx => ?_, fun I _ a b s t hI => sum_converges hI,
    fun I _ X _ _ η x y hI hx hy => ?_, fun a x h => ?_⟩
  · obtain ⟨i, hi⟩ := bounded_from_some_stage hx
    exact ⟨⟨i, _, fun j hj => (hi j hj).2⟩, From i, inferInstance, fun j => η j.1, |x| + 1,
      subnet_from hI η i, subnet_converges (subnet_from hI η i) hx, fun j => (hi j.1 j.2).2⟩
  · by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    exact (limits_meet hI hx hy hU hV hxU hyV).ne_empty hUV.inter_eq
  · exact bounded_of_finite_rest
      (fun i => (Set.finite_Iio i).subset fun _ hj => not_le.1 hj) h

end Arche.Developments.ManyEarlyStages.Claim1
