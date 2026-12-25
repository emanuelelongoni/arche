import Arche.Developments.FromOutside.Claim2

set_option autoImplicit false

open Set

namespace Arche.Developments.FromOutside

open Arche.Lessons.First.W4Topology.Touching (IsNeighbourhood)

/-!
Certificate for the claim `m4` of `dev.top.nearness.touching.from-outside`, stated in "Nothing is torn
off". `Touches x A` is defined in the certificate of `m2`, with the neighbourhoods of the text.
-/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map is continuous if for each `x` and each neighbourhood `N` of `f x` the points sent into `N`
form a neighbourhood of `x`. -/
theorem continuous_iff_neighbourhoods (f : X → Y) :
    Continuous f ↔ ∀ x N, IsNeighbourhood N (f x) → IsNeighbourhood (f ⁻¹' N) x := by
  constructor
  · rintro hf x N ⟨U, hU, hx, h⟩
    exact ⟨f ⁻¹' U, hU.preimage hf, hx, preimage_mono h⟩
  · refine fun h => ⟨fun V hV => ?_⟩
    have : inner (f ⁻¹' V) = f ⁻¹' V := Subset.antisymm (fun x ⟨_, _, hU, k⟩ => k hU)
      fun x hx => h x V ⟨V, hV, hx, Subset.rfl⟩
    rw [← this, inner_eq]
    exact isOpen_interior

omit [TopologicalSpace Y] in
/-- The step of the second half: a neighbourhood that shows a failure gives a point and a set that are
torn apart. -/
theorem torn (f : X → Y) (x : X) (N : Set Y) (h : ¬ IsNeighbourhood (f ⁻¹' N) x) :
    Touches x {a | f a ∉ N} ∧ ∀ y ∈ N, y ∉ f '' {a | f a ∉ N} := by
  refine ⟨fun M hM => ?_, ?_⟩
  · by_contra k
    obtain ⟨U, hU, hx, hUM⟩ := hM
    exact h ⟨U, hU, hx, fun y hy => by_contra fun l => k ⟨y, hUM hy, l⟩⟩
  · rintro _ hy ⟨a, ha, rfl⟩
    exact ha hy

theorem Claim4.certificate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    (Continuous f ↔ ∀ (x : X) (A : Set X), Touches x A → Touches (f x) (f '' A)) ∧
    (Continuous f ↔ ∀ x N, IsNeighbourhood N (f x) → IsNeighbourhood (f ⁻¹' N) x) ∧
    -- the set of the proof
    ∀ (x : X) (N : Set Y), IsNeighbourhood N (f x) → ¬ IsNeighbourhood (f ⁻¹' N) x →
      Touches x {a | f a ∉ N} ∧ (∀ y ∈ N, y ∉ f '' {a | f a ∉ N}) ∧
        ¬ Touches (f x) (f '' {a | f a ∉ N}) := by
  have key (x : X) (N : Set Y) (hN : IsNeighbourhood N (f x))
      (h : ¬ IsNeighbourhood (f ⁻¹' N) x) : Touches x {a | f a ∉ N} ∧
      (∀ y ∈ N, y ∉ f '' {a | f a ∉ N}) ∧ ¬ Touches (f x) (f '' {a | f a ∉ N}) := by
    obtain ⟨h1, h2⟩ := torn f x N h
    refine ⟨h1, h2, fun k => ?_⟩
    obtain ⟨y, hy, l⟩ := k N hN
    exact h2 y hy l
  refine ⟨⟨fun hf x A hx N hN => ?_, fun h => ?_⟩, continuous_iff_neighbourhoods f, key⟩
  · obtain ⟨a, ha, hA⟩ := hx _ ((continuous_iff_neighbourhoods f).1 hf x N hN)
    exact ⟨f a, ha, a, hA, rfl⟩
  · refine (continuous_iff_neighbourhoods f).2 fun x N hN => by_contra fun k => ?_
    obtain ⟨h1, -, h3⟩ := key x N hN k
    exact h3 (h x _ h1)

end Arche.Developments.FromOutside
