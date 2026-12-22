import Mathlib.GroupTheory.Sylow

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check06

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p n m : ℕ} [hp : Fact p.Prime]

lemma independent (S : Sylow p G) : Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  have fix : fixedPoints S.toSubgroup (Sylow p G) = {S} := by
    ext R
    rw [S.isPGroup.sylow_mem_fixedPoints_iff, Set.mem_singleton_iff]
    exact ⟨fun h => Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup h),
      fun e => e.symm ▸ le_rfl⟩
  have hc := S.isPGroup.card_modEq_card_fixedPoints (Sylow p G)
  rw [fix] at hc
  simpa using hc

omit hp [Finite G] in
lemma orbitCount (S : Sylow p G) (trans : ∀ R : Sylow p G, ∃ g : G, R = g • S) :
    Nat.card (Sylow p G) = (normalizer (S : Set G)).index := by
  have allOrbit : orbit G S = Set.univ := by
    ext R
    obtain ⟨g,hg⟩ := trans R
    exact iff_of_true ⟨g,hg.symm⟩ (Set.mem_univ _)
  have st : stabilizer G S = normalizer S := by
    ext g
    exact Sylow.smul_eq_iff_mem_normalizer
  rw [← st, index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G S), allOrbit]
  exact Nat.card_congr (Equiv.Set.univ _).symm

theorem certificate (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) (S : Sylow p G) :
    Nat.card (Sylow p G) = (normalizer (S : Set G)).index ∧
    Nat.card (Sylow p G) ∣ Nat.card G ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
    S.index = Nat.card (Sylow p G) * S.relIndex (normalizer S) ∧ S.index = m ∧
    Nat.card (Sylow p G) ∣ m := by
  -- s1
  have h := orbitCount S (fun R => by
    obtain ⟨g,e⟩ := exists_smul_eq G S R
    exact ⟨g,e.symm⟩)
  have d : Nat.card (Sylow p G) ∣ Nat.card G := by rw [h]; exact index_dvd_card _
  -- s2
  have congr := independent S
  -- s3
  have tower : S.index = Nat.card (Sylow p G) * S.relIndex (normalizer S) := by
    rw [h, mul_comm]
    exact (relIndex_mul_index (le_normalizer (H := S.toSubgroup))).symm
  have full : Nat.card S = p^n := by
    have nz : m ≠ 0 := fun h => hm (h.symm ▸ dvd_zero p)
    rw [S.card_eq_multiplicity, hg, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) nz,
      Finsupp.add_apply, Nat.factorization_pow_self hp.out, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  have ix : S.index = m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := S))
    rw [S.card_mul_index, hg, full]
  exact ⟨h,d,congr,tower,ix, dvd_of_mul_right_eq _ (tower.symm.trans ix)⟩

#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check06
