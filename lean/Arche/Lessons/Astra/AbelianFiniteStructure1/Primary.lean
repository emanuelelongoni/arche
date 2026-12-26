import Arche.Lessons.CertFour.AbDual.Types

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Primary
open Arche.Lessons.CertFour.AbDual Shared Types
open scoped DirectSum
open Submodule Module

-- Apply the two component lemmas separately, then flatten the two indices.
-- Adapted from Mathlib Algebra/Module/PID (Pierre-Alexandre Bazin, Apache 2.0).
private theorem assemble (M : Type*) [AddCommGroup M] [Finite M] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, Nat.Prime (p i)) (e : ι → ℕ),
      Nonempty (M ≃+ ⨁ i : ι, ZMod (p i ^ e i)) := by
  classical
  have ht : Module.IsTorsion ℤ M := isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite
  obtain ⟨I, fI, _, p, hp, e, h⟩ := Submodule.exists_isInternal_prime_power_torsion_of_pid ht
  have split : ∀ i, ∃ (d : ℕ) (k : Fin d → ℕ),
      Nonempty (torsionBy ℤ M (p i ^ e i) ≃ₗ[ℤ] ⨁ j, ℤ ⧸ ℤ ∙ p i ^ k j) :=
    fun i => torsion_by_prime_power_decomposition (hp i)
      ((isTorsion'_powers_iff (p i)).mpr fun x => ⟨e i, smul_torsionBy _ _⟩)
  choose d k ek using split
  let J := Σ i, Fin (d i)
  let F : M ≃ₗ[ℤ] ⨁ j : J, ℤ ⧸ ℤ ∙ p j.1 ^ k j.1 j.2 :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) h).symm.trans
      ((DFinsupp.mapRange.linearEquiv fun i => (ek i).some).trans
        (DirectSum.sigmaLcurryEquiv ℤ).symm)
  refine ⟨J, inferInstance, fun j => (p j.1).natAbs, fun j => ?_, fun j => k j.1 j.2,
    ⟨F.toAddEquiv.trans (DFinsupp.mapRange.addEquiv fun j =>
      ((Int.quotientSpanEquivZMod _).trans
        (ZMod.ringEquivCongr ((p j.1).natAbs_pow (k j.1 j.2)))).toAddEquiv)⟩⟩
  rw [← Int.prime_iff_natAbs_prime, ← irreducible_iff_prime]
  exact hp _

-- Convert coordinate inclusions to subgroups as in AbDual.Shared.
theorem existence (G : Type*) [CommGroup G] [Finite G] :
    ∃ (s : ℕ) (Z : Fin s → Subgroup G), IsInternalProduct Z ∧
      ∀ i, IsCyclic (Z i) ∧ IsPrimePow (Nat.card (Z i)) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := assemble (Additive G)
  let f' : (∀ i, Multiplicative (ZMod (p i ^ e i))) ≃* G :=
    (MulEquiv.toAdditive.symm (f.trans ((DirectSum.addEquivProd _).trans
      (MulEquiv.piMultiplicative _).toAdditiveRight))).symm
  have h := isInternalProduct_of_equiv f'
  set A := fun i => (f'.toMonoidHom.comp
    (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (p i ^ e i))) i)).range with hA
  have hcard : ∀ i, Nat.card (A i) = p i ^ e i := fun i => by
    have hinj : Function.Injective (f'.toMonoidHom.comp
        (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (p i ^ e i))) i)) :=
      f'.injective.comp
        (Pi.mulSingle_injective (M := fun i => Multiplicative (ZMod (p i ^ e i))) i)
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Nat.card_zmod _
  have hcyc : ∀ i, IsCyclic (A i) := fun i =>
    isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  let κ := {i // e i ≠ 0}
  let σ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun j => A (σ j), ⟨fun _ => inferInstance,
    h.indep.comp (Subtype.val_injective.comp σ.injective), ?_⟩, fun j => ⟨hcyc _, ?_⟩⟩
  · rw [eq_top_iff, ← h.gen]
    refine iSup_le fun i => ?_
    by_cases hi : e i = 0
    · have : A i = ⊥ := by
        rw [Subgroup.eq_bot_iff_card, hcard, hi, pow_zero]
      exact this.le.trans bot_le
    · have := le_iSup (fun j => A (σ j)) (σ.symm ⟨i, hi⟩)
      simpa using this
  · rw [hcard]
    exact (hp _).isPrimePow.pow (σ j).2

