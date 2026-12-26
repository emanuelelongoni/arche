import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Kill

abbrev Families := Π₀ p : Nat.Primes, ZMod p.val

def Common (G : Type) [AddCommGroup G] := ∃ n : ℤ, n ≠ 0 ∧ ∀ x : G, n • x = 0

def Pointwise (G : Type) [AddCommGroup G] := ∀ x : G, ∃ n : ℤ, n ≠ 0 ∧ n • x = 0

private theorem families : Pointwise Families ∧ ¬ Common Families := by
  classical
  constructor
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
  · rintro ⟨n, hn, h⟩
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    let q : Nat.Primes := ⟨p, prime⟩
    have eq := congrArg (fun x : Families => x q) (h (DFinsupp.single q 1))
    change (n • (DFinsupp.single q 1 : Families)) q = (0 : Families) q at eq
    rw [DFinsupp.smul_apply, DFinsupp.single_eq_same, DFinsupp.zero_apply, zsmul_eq_mul, mul_one] at eq
    have dvd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp eq)
    rw [Int.natAbs_natCast] at dvd
    exact (Nat.not_succ_le_self _) (hp.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dvd))

private theorem rationals : Pointwise (AddCircle (1 : ℚ)) ∧ ¬ Common (AddCircle (1 : ℚ)) := by
  let : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  constructor
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have ord : addOrderOf (q : AddCircle (1 : ℚ)) = q.den := by
      simpa using AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q)
    refine ⟨q.den, by positivity, addOrderOf_dvd_iff_zsmul_eq_zero.mp ?_⟩
    rw [ord]
  · rintro ⟨n, hn, h⟩
    let d := n.natAbs + 1
    have dvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr (h ((1 / d : ℚ) : AddCircle (1 : ℚ)))
    rw [AddCircle.addOrderOf_period_div (show 0 < d by unfold d; omega)] at dvd
    have le := Int.natAbs_dvd_natAbs.mpr dvd
    rw [Int.natAbs_natCast] at le
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) le)

/-- Options in order, together with the pointwise torsion hypotheses and the
failure of finite generation for the unrestricted sequence group. -/
theorem one_number_kills_all :
    Common (ZMod 100) ∧ ¬ Common Families ∧ Common (ℕ → ZMod 6) ∧
    ¬ Common (AddCircle (1 : ℚ)) ∧ Common (ZMod 4 × ZMod 9) ∧
    Pointwise (ZMod 100) ∧ Pointwise Families ∧ Pointwise (ℕ → ZMod 6) ∧
    Pointwise (AddCircle (1 : ℚ)) ∧ Pointwise (ZMod 4 × ZMod 9) ∧
    ¬ IsAddFG (ℕ → ZMod 6) := by
  have a : Common (ZMod 100) := ⟨100, by decide, fun x => by
    rw [zsmul_eq_mul, show ((100 : ℤ) : ZMod 100) = 0 by decide, zero_mul]⟩
  have six (x : ℕ → ZMod 6) : (6 : ℤ) • x = 0 := by
    funext i
    rw [Pi.smul_apply, zsmul_eq_mul, show ((6 : ℤ) : ZMod 6) = 0 by decide, zero_mul]
    rfl
  have c : Common (ℕ → ZMod 6) := ⟨6, by decide, six⟩
  have e : Common (ZMod 4 × ZMod 9) := ⟨36, by decide, fun x => by
    rw [zsmul_eq_mul, show ((36 : ℤ) : ZMod 4 × ZMod 9) = 0 by decide, zero_mul]⟩
  have weaken (G : Type) [AddCommGroup G] : Common G → Pointwise G := by
    rintro ⟨n, hn, h⟩ x
    exact ⟨n, hn, h x⟩
  refine ⟨a, families.2, c, rationals.2, e, weaken _ a, families.1, weaken _ c,
    rationals.1, weaken _ e, ?_⟩
  intro fg
  have := AddCommGroup.finite_of_fg_isAddTorsion (ℕ → ZMod 6) (fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6, by decide, by exact_mod_cast six x⟩)
  let f : ℕ → ℕ → ZMod 6 := fun n i => if n = i then 1 else 0
  have inj : Function.Injective f := by
    intro n m h
    by_contra ne
    exact (show (1 : ZMod 6) ≠ 0 by decide) (show (1 : ZMod 6) = 0 by simpa [f, Ne.symm ne] using congrFun h n)
  have := Finite.of_injective f inj
  exact not_finite ℕ

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Kill
