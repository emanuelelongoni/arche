import Arche.Developments.OneNumber.Claim1

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in the pause "Is a
pairing scheme a product of X and Y among sets?". `IsScheme pr π₁ π₂` says that both rules of the
definition of a pairing scheme hold. `Binary π₁ π₂` is the definition of a product in the margin, here in
the category of sets: for every set `S` with maps `a` and `b` there is exactly one map `u` from `S` with
`π₁ ∘ u = a` and `π₂ ∘ u = b`. `Values powers` is the set of the numbers `2^m 3^n`, and
`encode powers m n` is `2^m 3^n` as an element of it.
-/

open CategoryTheory
open Arche.Lessons.Category.PairingSchemes
open Arche.PairCodes (Binary)

universe u v w t

/-- The first part of `m4`: schemes and products are the same thing, and the map with the components
`a` and `b` is `s ↦ pr(a(s), b(s))`. -/
theorem scheme_iff_product {X Y O : Type u} (π₁ : O ⟶ X) (π₂ : O ⟶ Y) :
    ((∃ pr : X → Y → O, IsScheme pr (fun o => π₁ o) (fun o => π₂ o)) ↔ Binary π₁ π₂) ∧
    (∀ pr : X → Y → O, IsScheme pr (fun o => π₁ o) (fun o => π₂ o) →
      ∀ (S : Type u) (a : S ⟶ X) (b : S ⟶ Y) (u : S ⟶ O),
        (u ≫ π₁ = a ∧ u ≫ π₂ = b) ↔ ∀ s, u s = pr (a s) (b s)) := by
  refine ⟨(schemeTest _ _).1.trans (uniqueCodesBinary π₁ π₂), fun pr h S a b u => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨rfl, rfl⟩ s
    exact (h.code (u s)).symm
  · exact ConcreteCategory.hom_ext _ _ fun s => (congrArg (fun o => π₁ o) (k s)).trans (h.left _ _)
  · exact ConcreteCategory.hom_ext _ _ fun s => (congrArg (fun o => π₂ o) (k s)).trans (h.right _ _)

/-- The second part of `m4`: between two schemes for the same sets exactly one map respects the
projections. It is a bijection, and it takes `pr(x, y)` to `pr'(x, y)`. -/
theorem one_map {X : Type u} {Y : Type v} {O : Type w} {O' : Type t} {pr : X → Y → O} {π₁ : O → X}
    {π₂ : O → Y} {pr' : X → Y → O'} {π₁' : O' → X} {π₂' : O' → Y} (h : IsScheme pr π₁ π₂)
    (h' : IsScheme pr' π₁' π₂') :
    (∃! f : O → O', π₁' ∘ f = π₁ ∧ π₂' ∘ f = π₂) ∧
    ∀ f : O → O', π₁' ∘ f = π₁ ∧ π₂' ∘ f = π₂ →
      Function.Bijective f ∧ ∀ x y, f (pr x y) = pr' x y := by
  obtain ⟨g, rule, _, respects, reads, _⟩ := schemeComparison h h'
  have only (f : O → O') (hf : π₁' ∘ f = π₁ ∧ π₂' ∘ f = π₂) : f = g := by
    funext o
    rw [rule, ← hf.1, ← hf.2]
    exact (h'.code (f o)).symm
  refine ⟨⟨g, ⟨funext fun o => (reads o).1, funext fun o => (reads o).2⟩, only⟩, fun f hf => ?_⟩
  rw [only f hf]
  exact ⟨g.bijective, respects⟩

/-- The claim `m4`. -/
theorem certificate :
    -- schemes and products are the same thing
    (∀ {X Y O : Type u} (π₁ : O ⟶ X) (π₂ : O ⟶ Y),
      (∃ pr : X → Y → O, IsScheme pr (fun o => π₁ o) (fun o => π₂ o)) ↔ Binary π₁ π₂) ∧
    -- between two schemes exactly one map respects the projections, and it is a bijection
    (∀ {X : Type u} {Y : Type v} {O : Type w} {O' : Type t} {pr : X → Y → O} {π₁ : O → X}
      {π₂ : O → Y} {pr' : X → Y → O'} {π₁' : O' → X} {π₂' : O' → Y},
      IsScheme pr π₁ π₂ → IsScheme pr' π₁' π₂' →
        (∃! f : O → O', π₁' ∘ f = π₁ ∧ π₂' ∘ f = π₂) ∧
        ∀ f : O → O', π₁' ∘ f = π₁ ∧ π₂' ∘ f = π₂ → Function.Bijective f) ∧
    -- the diagonals and `2^m 3^n` are schemes, and this map takes 17 to 108
    ((∃ π₁ π₂, IsScheme cantor π₁ π₂) ∧ (∃ ρ₁ ρ₂, IsScheme (encode powers) ρ₁ ρ₂) ∧
      ∀ π₁ π₂ ρ₁ ρ₂, IsScheme cantor π₁ π₂ → IsScheme (encode powers) ρ₁ ρ₂ →
        ∀ f : ℕ → Values powers, ρ₁ ∘ f = π₁ ∧ ρ₂ ∘ f = π₂ → (f 17).val = 108) := by
  refine ⟨fun π₁ π₂ => (scheme_iff_product π₁ π₂).1,
    fun h h' => ⟨(one_map h h').1, fun f hf => ((one_map h h').2 f hf).1⟩, ?_, ?_, ?_⟩
  · obtain ⟨π₁, π₂, h, _⟩ := cantorScheme.2.2.2.1
    exact ⟨π₁, π₂, h⟩
  · obtain ⟨ρ, h, _⟩ := faithful powers powersFaithful
    exact ⟨ρ.1, ρ.2, h⟩
  · intro π₁ π₂ ρ₁ ρ₂ h h' f hf
    exact congrArg Subtype.val (((one_map h h').2 f hf).2 2 3)

end Arche.Developments.OneNumber.Claim4
