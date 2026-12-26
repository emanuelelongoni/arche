import Arche.Lessons.Products.Holomorph

set_option autoImplicit false

/-!
The normaliser of the left translations in `Sym(G)`, through its conjugation action on them.
`holLeftTranslation G g` is `λ(g) : x ↦ g x`, `holRightTranslation G g` is `ρ(g) : x ↦ x g⁻¹`, and
`holConjugationOnTranslations G` is the homomorphism `N → Aut(G)`, `σ ↦ λ⁻¹ γ_σ λ`.
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.NormaliserOfTranslations

open Arche.Lessons.Products.Holomorph
open scoped Pointwise

variable (G : Type*) [Group G]

local notation "lam" => holLeftTranslation G
local notation "rho" => holRightTranslation G
local notation "L" => HolLeftTranslations G
local notation "R" => HolRightTranslations G
local notation "N" => Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))
local notation "perm" => MulAut.toPerm G

/-- `LA ⊆ N`. -/
theorem product_mem (g : G) (a : MulAut G) : lam g * perm a ∈ N :=
  mul_mem (Subgroup.le_normalizer ⟨g, rfl⟩) (holAutNormalizesLeft G a)

/-- `N ⊆ LA`: if `a` is the automorphism with `σ λ(g) σ⁻¹ = λ(a(g))`, then `a⁻¹ σ` centralises `L`,
so it is some `ρ(h)`, and `σ = λ(a(h⁻¹)) a c_h`. -/
theorem exists_product {σ : Equiv.Perm G} (hσ : σ ∈ N) :
    ∃ (g : G) (a : MulAut G), lam g * perm a = σ := by
  let a : MulAut G := holConjugationOnTranslations G ⟨σ, hσ⟩
  have display (g : G) : σ * lam g * σ⁻¹ = lam (a g) :=
    holConjugationOnTranslationsApply G ⟨σ, hσ⟩ g
  have central : (perm a)⁻¹ * σ ∈ Subgroup.centralizer (L : Set (Equiv.Perm G)) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    have same : perm a * lam g * (perm a)⁻¹ = σ * lam g * σ⁻¹ :=
      (holAutConjugatesLeft G a g).trans (display g).symm
    calc lam g * ((perm a)⁻¹ * σ) = (perm a)⁻¹ * (perm a * lam g * (perm a)⁻¹) * σ := by group
      _ = (perm a)⁻¹ * σ * lam g := by rw [same]; group
  rw [holLeftCentraliserByValue] at central
  obtain ⟨h, hh⟩ := central
  refine ⟨a h⁻¹, a * MulAut.conj h, ?_⟩
  calc lam (a h⁻¹) * perm (a * MulAut.conj h)
      = perm a * lam h⁻¹ * (perm a)⁻¹ * (perm a * holInnerPermutation G h) := by
        rw [holAutConjugatesLeft, map_mul]; rfl
    _ = perm a * (lam h⁻¹ * holInnerPermutation G h) := by group
    _ = σ := by rw [← holRightAsLeftInner, hh, mul_inv_cancel_left]

/-- Certifies
`grp.products.holomorph-as-normaliser.proof-conjugation-action-with-kernel-the-centraliser`, for
`N` the normaliser of `L = λ(G)` in `Sym(G)` and `A` the image of `Aut(G)`. In order: conjugation is
a homomorphism `N → Aut(G)` with kernel `R`; `N = LA`; `L` is normal in `N`; `L ∩ A` is trivial; so
`G ⋊ Aut(G)` is isomorphic to `N` through `(g, a) ↦ λ(g) a`; and the elements of `N` that fix `e`
are the automorphisms. -/
theorem normaliser_of_left_translations :
    (∃ γ : N →* MulAut G, (∀ (σ : N) (g : G), σ.1 * lam g * σ.1⁻¹ = lam (γ σ g)) ∧
      γ.ker = (R).subgroupOf N) ∧
    (N : Set (Equiv.Perm G)) = (L : Set (Equiv.Perm G)) * ((perm).range : Set (Equiv.Perm G)) ∧
    (L ≤ N ∧ (perm).range ≤ N ∧ ((L).subgroupOf N).Normal ∧ L ⊓ (perm).range = ⊥) ∧
    (∃ e : G ⋊[MonoidHom.id (MulAut G)] MulAut G ≃* N,
      ∀ u, (e u : Equiv.Perm G) = lam u.left * perm u.right) ∧
    {σ : Equiv.Perm G | σ ∈ N ∧ σ 1 = 1} = Set.range (perm) := by
  have value (g : G) (a : MulAut G) : (lam g * perm a) 1 = g := by
    change g * a 1 = g
    rw [map_one, mul_one]
  have range : (holAffineRepresentation G).range = N := by
    ext σ
    constructor
    · rintro ⟨u, rfl⟩
      exact product_mem G u.left u.right
    · intro hσ
      obtain ⟨g, a, rfl⟩ := exists_product G hσ
      exact ⟨⟨g, a⟩, rfl⟩
  refine ⟨⟨holConjugationOnTranslations G, holConjugationOnTranslationsApply G,
    holConjugationActionKernel G⟩, ?_, ⟨Subgroup.le_normalizer, ?_, Subgroup.normal_in_normalizer,
    ?_⟩, ?_, ?_⟩
  · ext σ
    constructor
    · intro hσ
      obtain ⟨g, a, rfl⟩ := exists_product G hσ
      exact ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
      exact product_mem G g a
  · rintro _ ⟨a, rfl⟩
    exact holAutNormalizesLeft G a
  · rw [Subgroup.eq_bot_iff_forall]
    rintro _ ⟨⟨g, rfl⟩, ⟨a, e⟩⟩
    have fixed : a 1 = g * 1 := Equiv.congr_fun e 1
    rw [map_one, mul_one] at fixed
    rw [← fixed, map_one]
  · exact ⟨(MonoidHom.ofInjective (holAffineRepresentationInjective G)).trans
      (MulEquiv.subgroupCongr range), fun _ => rfl⟩
  · ext σ
    constructor
    · rintro ⟨hσ, fixed⟩
      obtain ⟨g, a, rfl⟩ := exists_product G hσ
      rw [value] at fixed
      exact ⟨a, by rw [fixed, map_one, one_mul]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨holAutNormalizesLeft G a, map_one a⟩

end Arche.Lessons.GroupProofs.ProductsDirect3.NormaliserOfTranslations
