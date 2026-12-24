import Mathlib.GroupTheory.Sylow

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check04

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p n m : ℕ} [hp : Fact p.Prime]

omit hp in
lemma fullIndex (P : Subgroup G) (hg : Nat.card G = p^n*m)
    (hc : Nat.card P = p^n) : P.index = m := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
  rw [card_mul_index, hc, hg]

lemma fixedContain (T P : Subgroup G) (ht : IsPGroup p T) (nd : ¬ p ∣ P.index) :
    ∃ g : G, T ≤ MulAut.conj g • P := by
  -- Fixed-point congruence and nonvanishing on G/P
  have hc := ht.card_modEq_card_fixedPoints (G ⧸ P)
  have hn : Nat.card (fixedPoints T (G ⧸ P)) ≠ 0 := by
    intro h
    rw [h] at hc
    exact nd (Nat.modEq_zero_iff_dvd.mp hc)
  obtain ⟨q,hq⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).1.some
  induction q using QuotientGroup.induction_on with
  | _ g =>
    refine ⟨g, fun x hx => ?_⟩
    have e : (g : G ⧸ P) = (x*g : G ⧸ P) := (hq ⟨x,hx⟩).symm
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, mul_assoc]
    exact QuotientGroup.eq.mp e

lemma compareFull (P : Subgroup G) (hc : Nat.card P = p^n) (nd : ¬ p ∣ P.index)
    (S : Sylow p G) : ∃ g : G, S.toSubgroup = MulAut.conj g • P := by
  -- s2
  obtain ⟨g,hg⟩ := fixedContain _ P S.isPGroup nd
  -- s3
  have hcard := (Nat.card_congr (equivSMul (MulAut.conj g) P).toEquiv).symm.trans hc
  exact ⟨g, (S.maximal_isPGroup.eq_of_ge (IsPGroup.of_card hcard) hg).symm⟩

theorem certificate (S T : Sylow p G) : ∃ b : G, T = b • S := by
  -- s1
  obtain ⟨k,r,hr,hg⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G)).ne' p hp.out.ne_one
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime p (dvd_of_mul_right_eq r hg.symm)
  have nd : ¬ p ∣ P.index := by rwa [fullIndex P hg hP]
  -- s2 and s3, once for each maximal subgroup
  obtain ⟨g,gs⟩ := compareFull P hP nd S
  obtain ⟨a,at'⟩ := compareFull P hP nd T
  -- s4
  refine ⟨a*g⁻¹, Sylow.ext ?_⟩
  rw [Sylow.coe_subgroup_smul, gs, ← mul_smul, ← map_mul, inv_mul_cancel_right, at']

#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check04
