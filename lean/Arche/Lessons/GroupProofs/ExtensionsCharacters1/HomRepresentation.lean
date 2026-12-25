import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.FixedSpace

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.HomRepresentation
open Module Representation Finset
open scoped ComplexConjugate

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- The action `g · T = σ(g) T ρ(g)⁻¹`. -/
def act (g : G) (T : V →ₗ[ℂ] W) : V →ₗ[ℂ] W := σ g ∘ₗ T ∘ₗ ρ g⁻¹

/-- Part 1: the action is a representation; `(gh) · T = g · (h · T)` because
`ρ(gh)⁻¹ = ρ(h)⁻¹ρ(g)⁻¹`. -/
def hom : Representation ℂ G (V →ₗ[ℂ] W) where
  toFun g :=
    { toFun := act ρ σ g
      map_add' := fun S T => by ext v; simp [act]
      map_smul' := fun c T => by ext v; simp [act] }
  map_one' := by ext T v; simp [act]
  map_mul' g h := by ext T v; simp [act]

/-- Part 2: `T` is fixed exactly when it commutes with the action. -/
lemma fixed (T : V →ₗ[ℂ] W) : T ∈ (hom ρ σ).invariants ↔ ∀ g, σ g ∘ₗ T = T ∘ₗ ρ g := by
  refine forall_congr' fun g => ⟨fun h => ?_, fun h => ?_⟩
  · ext v
    have := LinearMap.congr_fun h (ρ g v)
    simpa [hom, act] using this
  · ext v
    have := LinearMap.congr_fun h (ρ g⁻¹ v)
    simpa [hom, act] using this

/-- The fixed vectors are the homomorphisms of representations. -/
def fixedEquiv : (hom ρ σ).invariants ≃ₗ[ℂ] IntertwiningMap ρ σ where
  toFun T := ⟨T.val, fun g => ((fixed ρ σ T.val).mp T.2 g).symm⟩
  invFun T := ⟨T.toLinearMap, (fixed ρ σ _).mpr fun g => (T.isIntertwining' g).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Part 3: in bases of eigenvectors of `g` the maps `E j i` are eigenvectors of `T ↦ g · T`, with
eigenvalue `conj (α i) * β j`. -/
lemma char (g : G) : (hom ρ σ).character g = conj (ρ.character g) * σ.character g := by
  obtain ⟨b, α, hb, ra⟩ := CharacterValues.eigenbasis ρ g
  obtain ⟨c, β, hc, -⟩ := CharacterValues.eigenbasis σ g
  let E := b.linearMap c
  have value (x : Fin (finrank ℂ W) × Fin (finrank ℂ V)) (l) :
      E x (b l) = if l = x.2 then c x.1 else 0 := by
    change b.linearMap c x (b l) = _
    simp [Basis.linearMap_apply_apply, eq_comm]
  have hinv (l) : ρ g⁻¹ (b l) = conj (α l) • b l := by
    have n := (orderOf_pos g).ne'
    have ne : α l ≠ 0 := by
      intro h; have := ra l; rw [h, zero_pow n] at this; exact zero_ne_one this
    rw [← CharacterValues.inv_eq_conj n (ra l), Representation.inv_apply_eq_iff, map_smul, hb,
      smul_smul, inv_mul_cancel₀ ne, one_smul]
  have eig (x) : hom ρ σ g (E x) = (β x.1 * conj (α x.2)) • E x := by
    refine b.ext fun l => ?_
    change σ g (E x (ρ g⁻¹ (b l))) = _
    rw [hinv, map_smul, map_smul, LinearMap.smul_apply, value]
    split_ifs with h
    · rw [hc, h, smul_smul, mul_comm]
    · simp
  rw [character, Shared.trace_diagonal E _ _ eig, character, character, Shared.trace_diagonal b _ _ hb,
    Shared.trace_diagonal c _ _ hc, Fintype.sum_prod_type, map_sum, mul_comm, sum_mul_sum]

/-- The consequence: the inner product is the dimension of the space of homomorphisms. -/
lemma dimension : (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = Shared.ip σ.character ρ.character := by
  rw [← (fixedEquiv ρ σ).finrank_eq, (FixedSpace.fixed_space_dimension (hom ρ σ)).1]
  simp only [char, Shared.ip, mul_comm]

/-- Certifies `grp.extensions.hom-representation.proof-a-basis-of-eigenvectors`. The representation is
`hom ρ σ`, whose formula is the second clause. -/
theorem hom_representation :
    finrank ℂ (V →ₗ[ℂ] W) = finrank ℂ V * finrank ℂ W ∧
    (∀ g T, hom ρ σ g T = σ g ∘ₗ T ∘ₗ ρ g⁻¹ ∧ ρ g⁻¹ ∘ₗ ρ g = LinearMap.id ∧ ρ g ∘ₗ ρ g⁻¹ = LinearMap.id) ∧
    (∀ T : V →ₗ[ℂ] W, T ∈ (hom ρ σ).invariants ↔ ∃ S : IntertwiningMap ρ σ, S.toLinearMap = T) ∧
    (∀ g, (hom ρ σ).character g = conj (ρ.character g) * σ.character g) ∧
    (finrank ℂ (IntertwiningMap ρ σ) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g, σ.character g * conj (ρ.character g) ∧
    (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = Shared.ip σ.character ρ.character := by
  refine ⟨finrank_linearMap .., fun g T => ⟨rfl, ?_, ?_⟩, fun T => ⟨fun h => ?_, ?_⟩, char ρ σ,
    dimension ρ σ, dimension ρ σ⟩
  · ext v; simp
  · ext v; simp
  · exact ⟨fixedEquiv ρ σ ⟨T, h⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ((fixedEquiv ρ σ).symm S).2

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.HomRepresentation
