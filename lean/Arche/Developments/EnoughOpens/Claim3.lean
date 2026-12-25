import Arche.Developments.EnoughOpens.Claim1

set_option autoImplicit false

open Set

namespace Arche.Developments.EnoughOpens.Claim3

/-!
Certificate for the claim `m3` of `dev.top.separation.compact.enough-opens`, stated in "What disjoint
sets buy".
-/

/-- Two limits would have disjoint open sets around them, and from some place on all terms would lie
in both. -/
theorem one_limit {X : Type*} [TopologicalSpace X] (h : IsHausdorff X) {a : ℕ → X} {p q : X}
    (hp : ConvergesTo a p) (hq : ConvergesTo a q) : p = q := by
  by_contra ne
  obtain ⟨U, V, hU, hV, hpU, hqV, hd⟩ := h p q ne
  obtain ⟨N, hN⟩ := hp U hU hpU
  obtain ⟨M, hM⟩ := hq V hV hqV
  exact (hd ▸ ⟨hN _ (le_max_left N M), hM _ (le_max_right N M)⟩ : a (max N M) ∈ (∅ : Set X))

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → Y}

/-- Different values keep their distance for all points near `x`. -/
theorem room (hf : Continuous f) (hg : Continuous g) {x : X} {U V : Set Y} (hU : IsOpen U)
    (hV : IsOpen V) (hx : f x ∈ U) (hy : g x ∈ V) (hd : U ∩ V = ∅) :
    IsOpen {z | f z ∈ U ∧ g z ∈ V} ∧ x ∈ {z | f z ∈ U ∧ g z ∈ V} ∧
      ∀ z ∈ {z | f z ∈ U ∧ g z ∈ V}, f z ≠ g z :=
  ⟨(hU.preimage hf).inter (hV.preimage hg), ⟨hx, hy⟩, fun z hz e =>
    (hd ▸ ⟨hz.1, e ▸ hz.2⟩ : f z ∈ (∅ : Set Y))⟩

/-- Maps into a Hausdorff space that agree on a dense set are equal. -/
theorem agree (h : IsHausdorff Y) (hf : Continuous f) (hg : Continuous g) {D : Set X}
    (hD : Dense D) (hfg : ∀ d ∈ D, f d = g d) : f = g := by
  by_contra k
  obtain ⟨x, hx⟩ := Function.ne_iff.1 k
  obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ := h _ _ hx
  obtain ⟨ho, hm, hne⟩ := room hf hg hU hV hxU hxV hd
  obtain ⟨d, hd, hdD⟩ := dense_iff_inter_open.1 hD _ ho ⟨x, hm⟩
  exact hne d hd (hfg d hdD)

end

/-- The claim `m3`. -/
theorem certificate :
    -- a sequence in a Hausdorff space converges to at most one point
    (∀ (X : Type*) [TopologicalSpace X], IsHausdorff X → ∀ (a : ℕ → X) (p q : X),
      ConvergesTo a p → ConvergesTo a q → p = q) ∧
    -- continuous maps into a Hausdorff space that agree on a dense set are equal
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y), Continuous f →
      Continuous g → IsHausdorff Y → ∀ D : Set X, Dense D → (∀ d ∈ D, f d = g d) → f = g) ∧
    -- the set in the proof
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y), Continuous f →
      Continuous g → ∀ (x : X) (U V : Set Y), IsOpen U → IsOpen V → f x ∈ U → g x ∈ V →
      U ∩ V = ∅ → IsOpen {z | f z ∈ U ∧ g z ∈ V} ∧ x ∈ {z | f z ∈ U ∧ g z ∈ V} ∧
        ∀ z ∈ {z | f z ∈ U ∧ g z ∈ V}, f z ≠ g z) :=
  ⟨fun _ _ h _ _ _ => one_limit h, fun _ _ _ _ _ _ hf hg h _ => agree h hf hg,
    fun _ _ _ _ _ _ hf hg _ _ _ hU hV => room hf hg hU hV⟩

end Arche.Developments.EnoughOpens.Claim3
