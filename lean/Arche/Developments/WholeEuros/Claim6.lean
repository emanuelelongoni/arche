import Arche.Lessons.First.W3Universal.Closure
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.WholeEuros.Claim6

open Arche.Lessons.First.W3Universal.Closure

/-!
Certificate for the claim `m6` of `dev.cat.universal.unique.whole-euros`, stated in the section "First
with numbers". `⋂₀ F` is the intersection of all sets of the family `F`.
-/

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane is convex, and so is every intersection of convex sets. -/
theorem convex_closed : ClosedFamily {K : Set Plane | Convex ℝ K} :=
  ⟨convex_univ, fun _ hA _ => convex_sInter hA⟩

/-- The claim `m6`. -/
theorem certificate :
    -- convex means: with two points the set contains the segment between them
    (∀ K : Set Plane, Convex ℝ K ↔
      ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ K) ∧
    -- the intersection of all convex sets that contain `M` is convex, contains `M`, and lies in each
    -- convex set that contains `M`
    (∀ M : Set Plane,
      Convex ℝ (⋂₀ {K | Convex ℝ K ∧ M ⊆ K}) ∧ M ⊆ ⋂₀ {K | Convex ℝ K ∧ M ⊆ K} ∧
      ∀ K, Convex ℝ K → M ⊆ K → ⋂₀ {K | Convex ℝ K ∧ M ⊆ K} ⊆ K) ∧
    -- the intersection of all subgroups that contain `M` is a subgroup, contains `M`, and lies in each
    -- subgroup that contains `M`; it is the subgroup that `M` generates
    (∀ (G : Type*) [Group G] (M : Set G),
      (∃ H : Subgroup G, (H : Set G) = ⋂₀ {L | (∃ H : Subgroup G, (H : Set G) = L) ∧ M ⊆ L}) ∧
      M ⊆ ⋂₀ {L | (∃ H : Subgroup G, (H : Set G) = L) ∧ M ⊆ L} ∧
      (∀ H : Subgroup G, M ⊆ H →
        ⋂₀ {L | (∃ H : Subgroup G, (H : Set G) = L) ∧ M ⊆ L} ⊆ (H : Set G)) ∧
      ⋂₀ {L | (∃ H : Subgroup G, (H : Set G) = L) ∧ M ⊆ L} = Subgroup.closure M) := by
  refine ⟨fun K => ⟨fun h x hx y hy t h0 h1 => ?_, fun h x hx y hy a b ha hb hab => ?_⟩,
    fun M => ?_, fun G _ M => ?_⟩
  · exact h hx hy (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t)
  · obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
    exact h x hx y hy b hb (sub_nonneg.1 ha)
  · have h := smallest_inter convex_closed M
    exact ⟨h.1.1, h.1.2, h.2⟩
  · have h := smallest_inter (subgroups_closed G) M
    exact ⟨h.1.1, h.1.2, fun H hM => h.2 H ⟨H, rfl⟩ hM,
      smallest_unique h ((closure_best.2.2.1 G).2 M)⟩

end Arche.Developments.WholeEuros.Claim6
