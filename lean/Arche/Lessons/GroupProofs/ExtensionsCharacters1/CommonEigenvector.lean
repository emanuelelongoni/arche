import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.CommonEigenvector
open Module

variable {F : Type*} [Field F]

/-- The induction on the dimension, for an indexed family of commuting maps. -/
lemma induct [IsAlgClosed F] {ι : Type*} (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
      (A : ι → V →ₗ[F] V), (∀ i j v, A i (A j v) = A j (A i v)) → finrank F V = n →
      ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : F, A i v = c • v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ A comm dim
    by_cases scalar : ∀ i, ∃ c : F, ∀ v, A i v = c • v
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun i => (scalar i).imp fun c h => h v⟩
    push Not at scalar
    obtain ⟨a, ha⟩ := scalar
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (A a)
    let E : Submodule F V := LinearMap.ker (A a - c • LinearMap.id)
    have mem (v : V) : v ∈ E ↔ A a v = c • v := by simp [E, sub_eq_zero]
    have nonzero : Nontrivial E := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      exact ⟨⟨v, (mem v).2 hv.apply_eq_smul⟩, 0, fun h => hv.2 (congrArg Subtype.val h)⟩
    have proper : E < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      obtain ⟨v, hv⟩ := ha c
      exact hv ((mem v).1 (h ▸ Submodule.mem_top))
    have stable (i : ι) (v : V) (hv : v ∈ E) : A i v ∈ E := by
      rw [mem, comm, (mem v).1 hv, map_smul]
    obtain ⟨v, hv, h⟩ := ih (finrank F E) (dim ▸ Submodule.finrank_lt proper.ne) E
      (fun i => (A i).restrict (stable i)) (fun i j v => Subtype.ext (comm i j v)) rfl
    refine ⟨v, fun h => hv (Subtype.ext h), fun i => ?_⟩
    obtain ⟨d, hd⟩ := h i
    exact ⟨d, congrArg Subtype.val hd⟩

/-- Certifies `grp.extensions.commuting-maps-common-eigenvector.proof-restrict-to-an-eigenspace`.
The set `S` may be empty or infinite. The second part is the remark on representations: whenever `v ≠ 0`
is a common eigenvector of the operators of a representation, the eigenvalues form a homomorphism to `Fˣ`;
and there is such a `v` if these operators commute. -/
theorem common_eigenvector.{u} [IsAlgClosed F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V] :
    (∀ S : Set (V →ₗ[F] V), (∀ A ∈ S, ∀ B ∈ S, A ∘ₗ B = B ∘ₗ A) →
      ∃ v : V, v ≠ 0 ∧ ∀ A ∈ S, ∃ c : F, A v = c • v) ∧
    (∀ (H : Type u) [Group H] (ρ : Representation F H V),
      (∀ v : V, v ≠ 0 → (∀ h, ∃ c : F, ρ h v = c • v) →
        ∃ χ : H →* Fˣ, ∀ h, ρ h v = (χ h : F) • v) ∧
      ((∀ g h, ρ g ∘ₗ ρ h = ρ h ∘ₗ ρ g) →
        ∃ v : V, v ≠ 0 ∧ ∃ χ : H →* Fˣ, ∀ h, ρ h v = (χ h : F) • v)) := by
  have first : ∀ S : Set (V →ₗ[F] V), (∀ A ∈ S, ∀ B ∈ S, A ∘ₗ B = B ∘ₗ A) →
      ∃ v : V, v ≠ 0 ∧ ∀ A ∈ S, ∃ c : F, A v = c • v := by
    intro S comm
    obtain ⟨v, hv, h⟩ := induct _ V (fun A : S => A.val)
      (fun A B v => LinearMap.congr_fun (comm A A.2 B B.2) v) rfl
    exact ⟨v, hv, fun A hA => h ⟨A, hA⟩⟩
  have second (H : Type u) [Group H] (ρ : Representation F H V) (v : V) (hv : v ≠ 0)
      (h : ∀ h, ∃ c : F, ρ h v = c • v) : ∃ χ : H →* Fˣ, ∀ h, ρ h v = (χ h : F) • v := by
    choose c hc using h
    let χ : H →* F :=
      { toFun := c
        map_one' := smul_left_injective F hv (by simp [← hc])
        map_mul' := fun g h => smul_left_injective F hv (by
          change c (g * h) • v = (c g * c h) • v
          rw [← hc, map_mul, mul_apply_eq_comp, hc h, map_smul, hc g, smul_smul, mul_comm]) }
    exact ⟨χ.toHomUnits, hc⟩
  refine ⟨first, fun H _ ρ => ⟨second H ρ, fun comm => ?_⟩⟩
  obtain ⟨v, hv, h⟩ := first (Set.range ρ) (by rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩; exact comm g h)
  exact ⟨v, hv, second H ρ v hv fun g => h _ ⟨g, rfl⟩⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.CommonEigenvector
