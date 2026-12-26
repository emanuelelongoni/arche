import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Annihilator

abbrev Families := Π₀ p : Nat.Primes, ZMod p.val

/-- A common annihilator from a finite generating set, with the direct sum of all
prime cyclic groups showing why finite generation matters. -/
theorem m4 :
    (∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
      (P : Ideal R) [P.IsPrime], (∀ x : M, ∃ s : R, s ∉ P ∧ s • x = 0) →
      ∃ f : R, f ∉ P ∧ ∀ x : M, f • x = 0) ∧
    (∀ x : Families, ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) ∧
    (∀ n : ℤ, (∀ x : Families, n • x = 0) ↔ n = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ _ P _ h
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
    choose s outside kill using h
    let f := ∏ x ∈ t, s x
    refine ⟨f, P.primeCompl.prod_mem (fun x _ => outside x), ?_⟩
    intro x
    have mem : x ∈ Submodule.span R (t : Set M) := by rw [ht]; trivial
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s (show y ∈ t from hy)
      change (∏ x ∈ t, s x) • y = 0
      rw [hr, mul_comm, mul_smul, kill, smul_zero]
    | zero => exact smul_zero _
    | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
    | smul a y _ hy => rw [smul_comm f a, hy, smul_zero]
  · intro x
    let n := ∏ p ∈ x.support, (p.val : ℤ)
    refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun p _ => Int.ofNat_ne_zero.mpr p.property.ne_zero), ?_⟩
    apply DFinsupp.ext
    intro p
    rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
    by_cases h : x p = 0
    · rw [h, smul_zero]
    have dvd : (p.val : ℤ) ∣ n :=
      Finset.dvd_prod_of_mem (fun q : Nat.Primes => (q.val : ℤ)) (DFinsupp.mem_support_iff.mpr h)
    rw [zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n p.val).mpr dvd, zero_mul]
  · intro n
    refine ⟨fun h => ?_, by rintro rfl x; exact zero_smul _ _⟩
    by_contra hn
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    let q : Nat.Primes := ⟨p, prime⟩
    have eq := congrArg (fun x : Families => x q) (h (DFinsupp.single q 1))
    change (n • (DFinsupp.single q 1 : Families)) q = (0 : Families) q at eq
    rw [DFinsupp.smul_apply, DFinsupp.single_eq_same, DFinsupp.zero_apply, zsmul_eq_mul, mul_one] at eq
    have dvd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp eq)
    rw [Int.natAbs_natCast] at dvd
    exact (Nat.not_succ_le_self _) (hp.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dvd))

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Annihilator
