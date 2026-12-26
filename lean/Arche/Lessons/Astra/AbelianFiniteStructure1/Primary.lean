import Arche.Lessons.Astra.AbelianFiniteStructure1.Shared

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Primary
open Arche.Lessons.CertFour.AbDual
open Arche.Lessons.CertFour.AbDual.Shared Types
open Arche.Lessons.Astra.AbelianFiniteStructure1.Shared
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

variable {G : Type*} [CommGroup G] [Finite G]

private theorem formula {s : ℕ} (Z : Fin s → Subgroup G) (hZ : IsInternalProduct Z)
    (hz : ∀ i, IsCyclic (Z i) ∧ IsPrimePow (Nat.card (Z i)))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
    count (fun i => Nat.card (Z i)) p k =
      Nat.log p (Nat.card (tors G (p^k)) / Nat.card (tors G (p^(k-1)))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [SizeOfKilledSubgroup.card_step hZ (fun i => (hz i).1) (fun _ => inferInstance)
    (fun i => (hz i).2) p hp j, show j.succ - 1 = j from rfl, Nat.mul_div_cancel _ Nat.card_pos,
    Nat.log_pow hp.one_lt]
  rfl

/-- Group the factors by prime for existence. For uniqueness use the atom's final
observation that the killed-subgroup ratio ignores every other prime. -/
theorem certificate (G : Type*) [CommGroup G] [Finite G] :
    (∃ (s : ℕ) (Z : Fin s → Subgroup G), IsInternalProduct Z ∧
      ∀ i, IsCyclic (Z i) ∧ IsPrimePow (Nat.card (Z i))) ∧
    ∀ {s : ℕ} (Z : Fin s → Subgroup G), IsInternalProduct Z →
      (∀ i, IsCyclic (Z i) ∧ IsPrimePow (Nat.card (Z i))) →
      (Nat.card G = ∏ i, Nat.card (Z i)) ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
        count (fun i => Nat.card (Z i)) p k =
          Nat.log p (Nat.card (tors G (p^k)) / Nat.card (tors G (p^(k-1))))) ∧
      ∀ {t : ℕ} (W : Fin t → Subgroup G), IsInternalProduct W →
        (∀ i, IsCyclic (W i) ∧ IsPrimePow (Nat.card (W i))) →
        ∃ σ : Fin s ≃ Fin t, ∀ i, Nat.card (Z i) = Nat.card (W (σ i)) := by
  refine ⟨existence G, ?_⟩
  intro s Z hZ hz
  refine ⟨hZ.card, formula Z hZ hz, ?_⟩
  intro t W hW hw
  have mult (n : ℕ) : Nat.card {i // Nat.card (Z i) = n} =
      Nat.card {i // Nat.card (W i) = n} := by
    by_cases hn : IsPrimePow n
    · obtain ⟨p,k,hp,hk,rfl⟩ := hn
      rw [exactCount _ (fun i => (hz i).2) p hp.nat_prime k hk,
        exactCount _ (fun i => (hw i).2) p hp.nat_prime k hk,
        formula Z hZ hz p hp.nat_prime k hk, formula W hW hw p hp.nat_prime k hk,
        formula Z hZ hz p hp.nat_prime (k+1) (by omega),
        formula W hW hw p hp.nat_prime (k+1) (by omega)]
    · have : IsEmpty {i // Nat.card (Z i) = n} := ⟨fun i => hn (i.2 ▸ (hz i).2)⟩
      have : IsEmpty {i // Nat.card (W i) = n} := ⟨fun i => hn (i.2 ▸ (hw i).2)⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  let e := fun n => Classical.choice (Finite.card_eq.mp (mult n))
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end Arche.Lessons.Astra.AbelianFiniteStructure1.Primary
