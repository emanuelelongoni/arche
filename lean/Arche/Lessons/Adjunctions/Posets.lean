import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Posets

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- cat.adjunction.posets.proof (a): the two thin hom sets. -/
theorem thin {f : P → Q} {g : Q → P} (hf : Monotone f) (hg : Monotone g) :
    Nonempty (hf.functor ⊣ hg.functor) ↔ GaloisConnection f g := by
  constructor
  · rintro ⟨a⟩ x y
    exact ⟨fun h => leOfHom (a.homEquiv x y (homOfLE h)),
      fun h => leOfHom ((a.homEquiv x y).symm (homOfLE h))⟩
  intro adj
  exact ⟨Adjunction.mkOfHomEquiv {
    homEquiv := fun x y => {
      toFun := fun h => homOfLE ((adj x y).mp (leOfHom h))
      invFun := fun h => homOfLE ((adj x y).mpr (leOfHom h))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
    homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }⟩

/-- cat.adjunction.posets.proof (b): the infimum formula for any left adjoint. -/
theorem formula {f : P → Q} {g : Q → P} (hf : Monotone f) (hg : Monotone g)
    (a : hf.functor ⊣ hg.functor) (x : P) :
    IsGLB {y | x ≤ g y} (f x) :=
  ((thin hf hg).mp ⟨a⟩).isGLB_l

/-- cat.adjunction.posets.proof (b): no completeness of P is required. -/
theorem criterion (complete : ∀ S : Set Q, ∃ q, IsGLB S q)
    {g : Q → P} (hg : Monotone g) :
    (∃ (f : P → Q) (hf : Monotone f), Nonempty (hf.functor ⊣ hg.functor)) ↔
      ∀ S q, IsGLB S q → IsGLB (g '' S) (g q) := by
  constructor
  · rintro ⟨f, hf, a⟩ S q hq
    have adj := (thin hf hg).mp a
    refine ⟨hg.mem_lowerBounds_image hq.1, ?_⟩
    intro x hx
    apply (adj x q).mp
    exact hq.2 fun y hy => (adj x y).mpr (hx (Set.mem_image_of_mem g hy))
  intro preserve
  choose inf hi using complete
  let S (x : P) := {y | x ≤ g y}
  let f (x : P) := inf (S x)
  have lower (x : P) : f x ∈ lowerBounds (S x) := (hi _).1
  have adj : GaloisConnection f g := by
    intro x y
    have back : x ≤ g y → f x ≤ y := fun h => lower x h
    have unit : x ≤ g (f x) := by
      apply (preserve (S x) _ (hi _)).2
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    exact ⟨fun h => unit.trans (hg h), back⟩
  have hf : Monotone f := by
    intro x x' h
    exact (hi (S x')).2 fun y hy => lower x (h.trans hy)
  exact ⟨f, hf, (thin hf hg).mpr adj⟩
end Arche.Lessons.Adjunctions.Posets
