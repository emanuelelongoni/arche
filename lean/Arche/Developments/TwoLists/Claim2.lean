import Arche.Lessons.First.W2Closure.Models

set_option autoImplicit false

namespace Arche.Developments.TwoLists.Claim2
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Preserved (holds_sub holds_image holds_prod)
open Arche.Lessons.First.W2Closure.Models (Ident other_variables)

/-!
Certificate for the claim `m2` of `dev.alg.closure.models-laws.two-lists`, the side of the algebras.

`Models (· ∈ K) Z A` says that every identity with variables in `Z` that holds in all members of `K` holds in
`A`. The signature, the class `K` and the sizes are arbitrary; `K`, its members and the families of factors may
be empty.
-/

universe s v w x y

/-- The argument of the page. `F` consists of the terms with one letter for each element of `A`, two terms being
equal if they have the same value in every member of `K` for every choice. It is a part of a product of members
of `K`, and sending each term to its value in `A` is a homomorphism of `F` onto `A`. -/
theorem image_of_part {σ : Signature.{s}} {K : Set (Alg.{s, v} σ)} {A : Alg.{s, w} σ}
    (hA : Models (· ∈ K) A A) :
    ∃ (I : Type (max s w)) (B : I → Alg.{s, v} σ), (∀ i, B i ∈ K) ∧
      ∃ (U : Subalg (prod B)) (f : Hom U.alg A), Function.Surjective f := by
  let f : Hom (F (· ∈ K) A) A := lift hA id
  have hf : Function.Surjective f := fun a => ⟨cls _ (.var a), rfl⟩
  obtain ⟨I, B, hB, U, j, inj, sur⟩ := embeds (· ∈ K) (A : Type w)
  choose g hg using sur
  let g' : Hom U.alg (F (· ∈ K) A) := ⟨g, fun c u => inj (by rw [hg, j.map_op]; simp only [hg])⟩
  refine ⟨I, B, hB, U, f.comp g', fun a => ?_⟩
  obtain ⟨z, rfl⟩ := hf a
  exact ⟨j z, congrArg f (inj (hg (j z)))⟩

/-- The claim `m2`. -/
theorem certificate (σ : Signature.{s}) (K : Set (Alg.{s, v} σ)) :
    -- if every identity, with any variables, that holds in all members of `K` holds in `A`, then `A` is an image
    -- of a subalgebra `U` of the product of a family of members of `K`
    (∀ A : Alg.{s, w} σ, (∀ Z : Type w, Models (· ∈ K) Z A) →
      ∃ (I : Type (max s w)) (B : I → Alg.{s, v} σ), (∀ i, B i ∈ K) ∧
        ∃ (U : Subalg (prod B)) (f : Hom U.alg A), Function.Surjective f) ∧
    -- one letter for each element of `A` is enough
    (∀ A : Alg.{s, w} σ, Models (· ∈ K) A A →
      ∃ (I : Type (max s w)) (B : I → Alg.{s, v} σ), (∀ i, B i ∈ K) ∧
        ∃ (U : Subalg (prod B)) (f : Hom U.alg A), Function.Surjective f) ∧
    -- conversely every image of a subalgebra of a product of members of `K` satisfies all identities of `K`
    (∀ (I : Type x) (B : I → Alg.{s, v} σ), (∀ i, B i ∈ K) → ∀ (U : Subalg (prod B)) (A : Alg.{s, w} σ)
      (f : Hom U.alg A), Function.Surjective f → ∀ Z : Type y, Models (· ∈ K) Z A) ∧
    -- "a small matter remains": the identities over one infinite set `X` of variables decide about those in any
    -- other variables
    ∀ (X : Type x) [Infinite X] (A : Alg.{s, v} σ),
      A ∈ Arche.Lessons.First.W2Closure.Models.Mod (Ident X K) →
      ∀ Z : Type y, Models (· ∈ K) Z A :=
  ⟨fun A h => image_of_part (h A), fun _ => image_of_part,
    fun _ _ hB U _ f hf _ _ _ h => holds_image (holds_sub (holds_prod fun i => h _ (hB i)) U) f hf,
    fun _ _ _ hA Z => other_variables hA Z⟩

end Arche.Developments.TwoLists.Claim2
