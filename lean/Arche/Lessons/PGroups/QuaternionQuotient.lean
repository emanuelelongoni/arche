import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card

/-!
Source: grp.pgroups.generalised-quaternion-properties, part 2 only.
For Q of order 2^n, n ≥ 3, Mathlib's parameter m is 2^(n-2).
The normal forms and quotient calculation work for every m ≥ 2.
-/

namespace Arche.Lessons.PGroups.QuaternionQuotient

open QuaternionGroup Subgroup

variable {m : ℕ}

private def reduce (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) _

private theorem twice_iff [NeZero m] (i : ZMod (2*m)) :
    i + i = 0 ↔ reduce m i = 0 := by
  rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add, map_natCast,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, ← two_mul]
  exact mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)

private theorem reduced_zero (hm : 2 ≤ m) (i : ZMod (2*m)) :
    reduce m i = 0 ↔ i = 0 ∨ i = m := by
  have : NeZero m := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val i, map_natCast, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    have h := i.val_lt
    have : k < 2 := by
      by_contra! h'
      have := Nat.mul_le_mul_left m h'
      omega
    interval_cases k <;> simp [hk]
  · rw [ZMod.natCast_zmod_val]
    rintro (rfl | rfl) <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt (show m < 2*m by omega)]

/-- The central powers are those with twice their exponent zero.
No element in the second coset commutes with the generator when m ≥ 2. -/
theorem memCentre (hm : 2 ≤ m) (g : QuaternionGroup m) :
    g ∈ center (QuaternionGroup m) ↔ g = 1 ∨ g = a m := by
  have : NeZero m := ⟨by omega⟩
  rw [mem_center_iff]
  cases g with
  | a i =>
    have key := (twice_iff i).trans (reduced_zero hm i)
    simp only [one_def, a.injEq, ← key]
    constructor
    · intro h
      have e := h (xa 0)
      simp only [xa_mul_a, a_mul_xa, xa.injEq, zero_add, zero_sub] at e
      exact eq_neg_iff_add_eq_zero.mp e
    · intro h x
      cases x with
      | a j => rw [a_mul_a, a_mul_a, add_comm]
      | xa j => rw [xa_mul_a, a_mul_xa, sub_eq_add_neg, ← eq_neg_iff_add_eq_zero.mpr h]
  | xa i =>
    simp only [one_def, reduceCtorEq, or_self, iff_false]
    intro h
    have e := h (a 1)
    rw [a_mul_xa, xa_mul_a, xa.injEq, sub_eq_add_neg, add_right_inj] at e
    have he : (2 : ZMod (2*m)) = 0 := by
      simpa only [one_add_one_eq_two] using (eq_neg_iff_add_eq_zero.mp e.symm)
    have := (ZMod.natCast_eq_zero_iff 2 (2*m)).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega

abbrev CentralQuotient (m : ℕ) := QuaternionGroup m ⧸ center (QuaternionGroup m)

private theorem quotientCard (hm : 2 ≤ m) : Nat.card (CentralQuotient m) = 2*m := by
  have : NeZero m := ⟨by omega⟩
  have ne : (1 : QuaternionGroup m) ≠ a m := by
    rw [one_def]
    intro h
    have d := (ZMod.natCast_eq_zero_iff m (2*m)).mp (a.inj h.symm)
    have := Nat.le_of_dvd (show 0 < m by omega) d
    omega
  have hc : Nat.card (center (QuaternionGroup m)) = 2 := by
    have he : (center (QuaternionGroup m) : Set (QuaternionGroup m)) = {1, a m} :=
      Set.ext (memCentre hm)
    change Nat.card ↥(center (QuaternionGroup m) : Set (QuaternionGroup m)) = 2
    rw [he]
    exact Set.ncard_pair ne
  have h := card_eq_card_quotient_mul_card_subgroup (center (QuaternionGroup m))
  rw [hc, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
  unfold CentralQuotient
  omega

/-- The order and relations of the two generators in the quotient. -/
theorem quotientPair (hm : 2 ≤ m) :
    let f := QuotientGroup.mk' (center (QuaternionGroup m))
    let x := f (a 1)
    let y := f (xa 0)
    Nat.card (CentralQuotient m) = 2*m ∧ orderOf x = m ∧
    (∀ k : ℕ, y ≠ x^k) ∧ y*x*y⁻¹ = x⁻¹ ∧ orderOf y = 2 := by
  have : NeZero m := ⟨by omega⟩
  let f := QuotientGroup.mk' (center (QuaternionGroup m))
  have pow (k : ℕ) : f (a 1) ^ k = 1 ↔ m ∣ k := by
    rw [← map_pow, a_one_pow]
    change (QuotientGroup.mk (a k) : CentralQuotient m) = 1 ↔ m ∣ k
    rw [QuotientGroup.eq_one_iff, memCentre hm, one_def, a.injEq, a.injEq,
      ← reduced_zero hm, map_natCast, ZMod.natCast_eq_zero_iff]
  have outside (k : ℕ) : f (xa 0) ≠ f (a 1)^k := by
    rw [← map_pow, a_one_pow]
    intro h
    obtain ⟨z,hz,h⟩ := (QuotientGroup.mk'_eq_mk' _).mp h
    rcases (memCentre hm z).mp hz with rfl | rfl
    · rw [mul_one] at h
      contradiction
    · rw [xa_mul_a] at h
      contradiction
  refine ⟨quotientCard hm, ?_, outside, ?_, ?_⟩
  · exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((pow m).mpr dvd_rfl))
      ((pow _).mp (pow_orderOf_eq_one _))
  · change f (xa 0) * f (a 1) * (f (xa 0))⁻¹ = (f (a 1))⁻¹
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← map_mul, ← map_mul,
      xa_mul_a, a_mul_xa, zero_add, sub_self]
  · apply orderOf_eq_prime_iff.mpr
    refine ⟨?_, by simpa only [pow_zero] using outside 0⟩
    change f (xa 0) ^ 2 = 1
    rw [← map_pow, xa_sq]
    exact (QuotientGroup.eq_one_iff _).mpr ((memCentre hm _).mpr (Or.inr rfl))

/-- Match the two normal forms after reducing the rotation exponent modulo m.
The extra m in the product of two outside elements vanishes. -/
private def toDihedral (m : ℕ) : QuaternionGroup m →* DihedralGroup m where
  toFun
    | a i => DihedralGroup.r (reduce m i)
    | xa i => DihedralGroup.sr (reduce m i)
  map_one' := by rw [one_def]; simp
  map_mul' x y := by
    cases x <;> cases y <;> simp [a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa,
      DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_sr]

private theorem onto (m : ℕ) : Function.Surjective (toDihedral m) := by
  have sur : Function.Surjective (reduce m) := ZMod.castHom_surjective _
  rintro (i | i) <;> obtain ⟨j,rfl⟩ := sur i
  · exact ⟨a j, rfl⟩
  · exact ⟨xa j, rfl⟩

private theorem ker (hm : 2 ≤ m) : (toDihedral m).ker = center (QuaternionGroup m) := by
  have : NeZero m := ⟨by omega⟩
  ext x
  rw [MonoidHom.mem_ker, memCentre hm]
  cases x with
  | xa i =>
    rw [DihedralGroup.one_def, one_def]
    simp only [toDihedral, MonoidHom.coe_mk, OneHom.coe_mk, reduceCtorEq, or_self]
  | a i =>
    simp only [toDihedral, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.one_def,
      DihedralGroup.r.injEq, one_def, a.injEq]
    exact reduced_zero hm i

/-- Part 2 of grp.pgroups.generalised-quaternion-properties. -/
noncomputable def quotientEquiv (hm : 2 ≤ m) : CentralQuotient m ≃* DihedralGroup m :=
  (QuotientGroup.quotientMulEquivOfEq (ker hm).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onto m))

/-- A cyclic group cannot contain two different involutions. -/
private theorem notCyclic {G : Type*} [Group G] [Finite G] (x y : G)
    (hx : orderOf x = 2) (hy : orderOf y = 2) (hne : y ≠ x) : ¬ IsCyclic G := by
  classical
  let _ := Fintype.ofFinite G
  intro hc
  have bound : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 :=
    IsCyclic.card_pow_eq_one_le (by decide)
  obtain ⟨px,nx⟩ := orderOf_eq_prime_iff.mp hx
  obtain ⟨py,ny⟩ := orderOf_eq_prime_iff.mp hy
  have sub : ({y,x,1} : Finset G) ⊆ Finset.univ.filter (fun a => a ^ 2 = 1) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> simp [px,py]
  have low := (Finset.card_le_card sub).trans bound
  simp [hne, nx, ny] at low

/-- At quaternion order eight the two generators give different involutions,
so the quotient of order four is not cyclic and must be Klein four. -/
theorem klein : IsKleinFour (CentralQuotient 2) := by
  obtain ⟨hc,hx,hy,_,ho⟩ := quotientPair (m := 2) le_rfl
  refine ⟨hc, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hc).mp ?_⟩
  exact notCyclic _ _ hx ho (by simpa only [pow_one] using hy 1)

theorem kleinEquiv :
    Nonempty (CentralQuotient 2 ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have := klein
  exact IsKleinFour.nonempty_mulEquiv

/-- The centre and both quotient descriptions in part 2, with m = 2^(n−2). -/
theorem centreAndQuotient (hm : 2 ≤ m) :
    (∀ g : QuaternionGroup m, g ∈ center (QuaternionGroup m) ↔ g = 1 ∨ g = a m) ∧
    Nat.card (CentralQuotient m) = 2*m ∧
    Nonempty (CentralQuotient m ≃* DihedralGroup m) ∧
    (m = 2 → Nonempty (CentralQuotient m ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  refine ⟨memCentre hm, quotientCard hm, ⟨quotientEquiv hm⟩, ?_⟩
  rintro rfl
  exact kleinEquiv

end Arche.Lessons.PGroups.QuaternionQuotient
