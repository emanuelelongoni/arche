import Arche.Lessons.First.W4Topology.MetricTopology
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.AllAround.Claim6

/-!
Certificate for the claim `m6` of `dev.top.nearness.axioms.all-around`: the three problems.
-/

open Arche.Lessons.First.W4Topology.Neighbourhoods
open Arche.Lessons.First.W4Topology.MetricTopology

/-- The set `xS` of all products `x s` with `s ∈ S`. -/
def translate {G : Type*} [Group G] (S : Set G) (x : G) : Set G := {y | ∃ s ∈ S, y = x * s}

/-- The sets that contain `K x`. -/
def containing {X : Type*} (K : X → Set X) (x : X) : Set (Set X) := {N | K x ⊆ N}

/-- The set of all points that `x` sees. -/
def seen {X : Type*} (R : X → X → Prop) (x : X) : Set X := {y | R x y}

theorem self_containing {X : Type*} (K : X → Set X) (x : X) : K x ∈ containing K x :=
  Subset.refl (K x)

theorem threeRules_containing {X : Type*} {K : X → Set X} (h : ∀ x, x ∈ K x) :
    ThreeRules (containing K) where
  nonempty x := ⟨K x, self_containing K x⟩
  mem x _ hN := hN (h x)
  larger _ _ hN _ k := hN.trans k
  inter _ _ hN _ hN' := subset_inter hN hN'

/-- It is enough to try the fourth rule with `N = M = K x`. -/
theorem fourthRule_containing {X : Type*} (K : X → Set X) :
    FourthRule (containing K) ↔ ∀ x, ∀ y ∈ K x, K y ⊆ K x := by
  constructor
  · intro h x y hy
    obtain ⟨M, hM, k⟩ := h x (K x) (self_containing K x)
    exact k y (hM hy)
  · exact fun h x N hN => ⟨K x, self_containing K x, fun y hy => (h x y hy).trans hN⟩

/-- The smaller one of the distance and 1. -/
noncomputable def cut {X : Type*} (d : X → X → ℝ) (x y : X) : ℝ := min (d x y) 1

theorem metric_cut {X : Type*} {d : X → X → ℝ} (hd : IsMetric d) : IsMetric (cut d) where
  nonneg x y := le_min (hd.nonneg x y) zero_le_one
  eq_zero x y := by
    rw [← hd.eq_zero x y]
    unfold cut
    constructor
    · intro h
      rcases min_choice (d x y) 1 with k | k <;> linarith
    · intro h
      rw [h]
      exact min_eq_left zero_le_one
  symm x y := by unfold cut; rw [hd.symm]
  triangle x y z := by
    have t := hd.triangle x y z
    have a := hd.nonneg x z
    have b := hd.nonneg z y
    unfold cut
    rcases min_cases (d x z) 1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases (d z y) 1 with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [h, k]
    · exact (min_le_left _ _).trans t
    all_goals exact (min_le_right _ _).trans (by linarith)

/-- For a radius `r ≤ 1` the balls are the same. -/
theorem ball_cut {X : Type*} (d : X → X → ℝ) (x : X) {r : ℝ} (hr : r ≤ 1) :
    ball (cut d) x r = ball d x r := by
  ext y
  change min (d y x) 1 < r ↔ d y x < r
  rw [min_lt_iff]
  exact or_iff_left (not_lt.2 hr)

theorem topology_cut {X : Type*} (d : X → X → ℝ) : metricTopology (cut d) = metricTopology d := by
  have small {r : ℝ} (hr : r > 0) : min r 1 > 0 := lt_min hr one_pos
  refine TopologicalSpace.ext (funext fun U => propext ⟨open_of_balls fun x r hr =>
    ⟨min r 1, small hr, ?_⟩, open_of_balls fun x r hr => ⟨min r 1, small hr, ?_⟩⟩)
  · rw [← ball_cut d x (min_le_right r 1)]
    exact ball_mono _ x (min_le_left r 1)
  · rw [ball_cut d x (min_le_right r 1)]
    exact ball_mono _ x (min_le_left r 1)

/-- The first problem. -/
theorem steps_in_a_group (G : Type*) [Group G] (S : Set G) (h1 : 1 ∈ S) :
    ThreeRules (containing (translate S)) ∧
    (FourthRule (containing (translate S)) ↔ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) ∧
    (Finite G → FourthRule (containing (translate S)) →
      ∃ H : Subgroup G, (H : Set G) = S ∧
        ∀ U : Set G, (∀ x ∈ U, U ∈ containing (translate S) x) ↔
          ∃ T : Set G, U = ⋃ x ∈ T, translate S x) := by
  have self (x : G) : x ∈ translate S x := ⟨1, h1, (mul_one x).symm⟩
  have key : FourthRule (containing (translate S)) ↔ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S := by
    rw [fourthRule_containing]
    constructor
    · intro h s hs t ht
      obtain ⟨u, hu, k⟩ := h 1 s ⟨s, hs, (one_mul s).symm⟩ ⟨t, ht, rfl⟩
      rwa [k, one_mul]
    · rintro h x _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      exact ⟨s * t, h s hs t ht, mul_assoc x s t⟩
  refine ⟨threeRules_containing self, key, fun _ h4 => ?_⟩
  have mul := key.1 h4
  let M : Submonoid G := ⟨⟨S, fun ha hb => mul _ ha _ hb⟩, h1⟩
  refine ⟨{ M with inv_mem' := fun {x} hx => ?_ }, rfl, fun U => ⟨fun h => ⟨U, ?_⟩, ?_⟩⟩
  · have : x⁻¹ ∈ Submonoid.powers x :=
      (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x))
    exact (Submonoid.powers_le.2 (show x ∈ M from hx)) this
  · exact subset_antisymm (fun x hx => mem_biUnion hx (self x)) (iUnion₂_subset h)
  · rintro ⟨T, rfl⟩ y hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact ((fourthRule_containing _).1 h4 x y hy).trans (subset_biUnion_of_mem hx)

/-- The second problem. -/
theorem who_sees_whom (X : Type*) (R : X → X → Prop) (hR : ∀ x, R x x) :
    ThreeRules (containing (seen R)) ∧
    (FourthRule (containing (seen R)) ↔ ∀ x y z, R x y → R y z → R x z) ∧
    (FourthRule (containing (seen R)) → ∀ x,
      IsLeast {U : Set X | (∀ y ∈ U, U ∈ containing (seen R) y) ∧ x ∈ U} (seen R x)) := by
  refine ⟨threeRules_containing hR, ?_, fun h x => ?_⟩
  · rw [fourthRule_containing]
    exact ⟨fun h x y z hy hz => h x y hy hz, fun h x y hy z hz => h x y z hy hz⟩
  · exact ⟨⟨(fourthRule_containing _).1 h x, hR x⟩, fun U hU => hU.1 x hU.2⟩

/-- The claim `m6`. -/
theorem certificate :
    -- (1) steps in a group; the pixels are the case of the integers
    ((∀ (G : Type*) [Group G] (S : Set G), 1 ∈ S →
      ThreeRules (containing (translate S)) ∧
      (FourthRule (containing (translate S)) ↔ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) ∧
      (Finite G → FourthRule (containing (translate S)) →
        ∃ H : Subgroup G, (H : Set G) = S ∧
          ∀ U : Set G, (∀ x ∈ U, U ∈ containing (translate S) x) ↔
            ∃ T : Set G, U = ⋃ x ∈ T, translate S x)) ∧
      ∀ n : ℤ, steps n = {N | {y | ∃ s ∈ ({-1, 0, 1} : Set ℤ), y = n + s} ⊆ N}) ∧
    -- (2) who sees whom
    (∀ (X : Type*) (R : X → X → Prop), (∀ x, R x x) →
      ThreeRules (containing (seen R)) ∧
      (FourthRule (containing (seen R)) ↔ ∀ x y z, R x y → R y z → R x z) ∧
      (FourthRule (containing (seen R)) → ∀ x,
        IsLeast {U : Set X | (∀ y ∈ U, U ∈ containing (seen R) y) ∧ x ∈ U} (seen R x))) ∧
    -- (3) no distance greater than one
    ∀ (X : Type*) (d : X → X → ℝ), IsMetric d →
      IsMetric (cut d) ∧ (∀ x y, cut d x y ≤ 1) ∧
      (∀ x, ∀ r ≤ 1, ball (cut d) x r = ball d x r) ∧
      ∀ U : Set X, IsOpen[metricTopology (cut d)] U ↔ IsOpen[metricTopology d] U := by
  refine ⟨⟨fun G _ S h => steps_in_a_group G S h, fun n => ?_⟩, who_sees_whom,
    fun X d hd => ⟨metric_cut hd, fun _ _ => min_le_right _ _, fun x r hr => ball_cut d x hr,
      fun U => by rw [topology_cut]⟩⟩
  ext N
  constructor
  · rintro ⟨h1, h2, h3⟩ _ ⟨s, rfl | rfl | rfl, rfl⟩
    · exact h1
    · simpa using h2
    · exact h3
  · intro h
    exact ⟨h ⟨-1, by simp, rfl⟩, h ⟨0, by simp, by simp⟩, h ⟨1, by simp, rfl⟩⟩

end Arche.Developments.AllAround.Claim6
