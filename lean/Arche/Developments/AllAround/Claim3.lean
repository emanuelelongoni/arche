import Arche.Lessons.First.W4Topology.Neighbourhoods

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.AllAround.Claim3

/-!
Certificate for the claim `m3` of `dev.top.nearness.axioms.all-around`: the four rules.

`𝒩 x` is the family of the sets around `x`. `ThreeRules 𝒩` and `FourthRule 𝒩` are the rules of the
atom `top.nearness.axioms`, and `IsNbhd t x N` says that some set `U`, open for `t`, has `x ∈ U ⊆ N`.
-/

open Arche.Lessons.First.W4Topology.Neighbourhoods

/-- The core of `N`: if `N` is around `x`, the set of all `y` such that `N` is around `y` is around
each of its points, contains `x` and lies in `N`. The third rule is not used. -/
theorem core {X : Type*} {𝒩 : X → Set (Set X)} (mem : ∀ x, ∀ N ∈ 𝒩 x, x ∈ N)
    (larger : ∀ x, ∀ N ∈ 𝒩 x, ∀ N', N ⊆ N' → N' ∈ 𝒩 x) (h4 : FourthRule 𝒩) {x : X} {N : Set X}
    (hN : N ∈ 𝒩 x) :
    (∀ y ∈ {y | N ∈ 𝒩 y}, {y | N ∈ 𝒩 y} ∈ 𝒩 y) ∧ x ∈ {y | N ∈ 𝒩 y} ∧ {y | N ∈ 𝒩 y} ⊆ N :=
  ⟨fun y hy => let ⟨M, hM, k⟩ := h4 y N hy; larger y M hM _ k, hN, fun y hy => mem y N hy⟩

/-- The claim `m3`. -/
theorem certificate (X : Type*) :
    (∀ 𝒩 : X → Set (Set X), ThreeRules 𝒩 →
      -- the first three rules give a topology
      (∃ t : TopologicalSpace X, ∀ U, IsOpen[t] U ↔ ∀ x ∈ U, U ∈ 𝒩 x) ∧
      -- with the fourth rule
      (FourthRule 𝒩 → ∀ t : TopologicalSpace X, (∀ U, IsOpen[t] U ↔ ∀ x ∈ U, U ∈ 𝒩 x) →
        (∀ x, ∀ N ∈ 𝒩 x,
          IsOpen[t] {y | N ∈ 𝒩 y} ∧ x ∈ {y | N ∈ 𝒩 y} ∧ {y | N ∈ 𝒩 y} ⊆ N) ∧
        (∀ x N, IsNbhd t x N ↔ N ∈ 𝒩 x) ∧
        ∀ t' : TopologicalSpace X, (∀ x N, IsNbhd t' x N ↔ N ∈ 𝒩 x) → t' = t)) ∧
    -- the open set `U` of the proof needs only that members contain the point, and rules 2 and 4
    (∀ 𝒩 : X → Set (Set X), (∀ x, ∀ N ∈ 𝒩 x, x ∈ N) →
      (∀ x, ∀ N ∈ 𝒩 x, ∀ N', N ⊆ N' → N' ∈ 𝒩 x) → FourthRule 𝒩 → ∀ x, ∀ N ∈ 𝒩 x,
        ∃ U, (∀ y ∈ U, U ∈ 𝒩 y) ∧ x ∈ U ∧ U ⊆ N) ∧
    -- the converse, in every space
    ∀ t : TopologicalSpace X,
      ThreeRules (fun x => {N | IsNbhd t x N}) ∧ FourthRule (fun x => {N | IsNbhd t x N}) ∧
      ∀ N : Set X, IsOpen[t] {x | IsNbhd t x N} := by
  refine ⟨fun 𝒩 h => ⟨⟨ofRules 𝒩 h, fun U => Iff.rfl⟩, fun h4 t ht => ?_⟩,
    fun 𝒩 mem larger h4 x N hN => ⟨_, core mem larger h4 hN⟩,
    fun t => ⟨threeRules_nbhd t, fourthRule_nbhd t, fun N => ?_⟩⟩
  · have hc (x : X) (N : Set X) (hN : N ∈ 𝒩 x) :
        IsOpen[t] {y | N ∈ 𝒩 y} ∧ x ∈ {y | N ∈ 𝒩 y} ∧ {y | N ∈ 𝒩 y} ⊆ N :=
      let c := core h.mem h.larger h4 hN
      ⟨(ht _).2 c.1, c.2⟩
    refine ⟨hc, fun x N => ⟨?_, fun hN => ⟨_, hc x N hN⟩⟩, fun t' ht' => ?_⟩
    · rintro ⟨U, hU, hx, hUN⟩
      exact h.larger x U ((ht U).1 hU x hx) N hUN
    · refine TopologicalSpace.ext (funext fun U => propext ?_)
      exact (isOpen_iff_of_describes ht' U).trans (ht U).symm
  · refine (isOpen_iff_isNbhd t _).2 fun x hx => ?_
    obtain ⟨U, hU, hxU, hUN⟩ := hx
    exact ⟨U, hU, hxU, fun y hy => ⟨U, hU, hy, hUN⟩⟩

end Arche.Developments.AllAround.Claim3
