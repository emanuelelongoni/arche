import Arche.Lessons.GroupProofs.ExtensionsCharacters1.HomRepresentation
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterProperties

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityHom
open Module Representation Finset
open scoped ComplexConjugate

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- No isomorphism: every homomorphism is zero, by part 1 of Schur's lemma. -/
lemma dim_zero [IsIrreducible ρ] [IsIrreducible σ] (h : ¬ Nonempty (ρ.Equiv σ)) :
    finrank ℂ (IntertwiningMap ρ σ) = 0 := by
  have zero (T : IntertwiningMap ρ σ) : T = 0 :=
    (IsIrreducible.bijective_or_eq_zero T).resolve_left fun b => h ⟨T.ofBijective b⟩
  have : Subsingleton (IntertwiningMap ρ σ) := ⟨fun S T => (zero S).trans (zero T).symm⟩
  exact finrank_zero_of_subsingleton

/-- An isomorphism `S`: every homomorphism `T` is a multiple of `S`, by part 2 of Schur's lemma applied to
`S⁻¹T`. -/
lemma dim_one [FiniteDimensional ℂ V] [IsIrreducible ρ] (S : ρ.Equiv σ) :
    finrank ℂ (IntertwiningMap ρ σ) = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have ne : S.toIntertwiningMap ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : S v = 0 := congrArg (fun T : IntertwiningMap ρ σ => T v) h
    exact hv (by rw [← S.symm_apply_apply v, this, map_zero])
  refine finrank_eq_one S.toIntertwiningMap ne fun T => ?_
  obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective
    (S.symm.toIntertwiningMap.comp T)
  refine ⟨c, IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  have h : c • v = S.symm (T v) := congrArg (fun T : IntertwiningMap ρ ρ => T v) hc
  change c • S v = T v
  rw [← map_smul, h, S.apply_symm_apply]

/-- Certifies `grp.extensions.character-orthogonality.proof-dimension-of-the-fixed-space`. The first clause is
the formula for the inner product as a dimension, valid for all representations; the last clause is the
weighted form for the rows of the character table, with `r` a choice of representatives of the classes. -/
theorem orthogonality_by_dimension [Fintype G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    Shared.ip σ.character ρ.character = finrank ℂ (IntertwiningMap ρ σ) ∧
    (IsIrreducible ρ → IsIrreducible σ →
      (Nonempty (ρ.Equiv σ) → Shared.ip σ.character ρ.character = 1) ∧
      (¬ Nonempty (ρ.Equiv σ) → Shared.ip σ.character ρ.character = 0)) ∧
    ∀ [Fintype (ConjClasses G)] (r : ConjClasses G → G), (∀ C, ConjClasses.mk (r C) = C) →
      Shared.ip σ.character ρ.character = (Fintype.card G : ℂ)⁻¹ *
        ∑ C, (Nat.card C.carrier : ℂ) * (σ.character (r C) * conj (ρ.character (r C))) := by
  have dim := (HomRepresentation.dimension ρ σ).symm
  refine ⟨dim, fun _ _ => ⟨fun ⟨S⟩ => ?_, fun h => ?_⟩, fun r hr => Shared.ip_classes _ _
    (CharacterProperties.class_function σ) (CharacterProperties.class_function ρ) r hr⟩
  · rw [dim, dim_one ρ σ S, Nat.cast_one]
  · rw [dim, dim_zero ρ σ h, Nat.cast_zero]

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityHom
