import Mathlib
import Arche.Lessons.Products.DirectProduct
import Arche.Lessons.Homomorphisms.CharacteristicSubgroups
import Arche.Lessons.Homomorphisms.AutOfCyclic

namespace Arche.Lessons.Products.ChineseRemainder

open scoped BigOperators

section TwoModuli

open AddSubgroup

def residuesFromIntegers (m n : ℕ) : ℤ →+ ZMod m × ZMod n :=
  (Int.castAddHom (ZMod m)).prod (Int.castAddHom (ZMod n))

def twoModulusReduction (m n : ℕ) : ZMod (m * n) →+ ZMod m × ZMod n :=
  (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toAddMonoidHom.prod
    (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toAddMonoidHom

theorem twoModulusReduction_onInt (m n : ℕ) (x : ℤ) :
    twoModulusReduction m n (x : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n)) :=
  Prod.ext (map_intCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)) x)
    (map_intCast (ZMod.castHom (dvd_mul_left n m) (ZMod n)) x)

-- crt.proof-order-of-one-one
theorem crtOrderOfPairOfOnes (m n : ℕ) :
    addOrderOf ((1 : ZMod m), (1 : ZMod n)) = m.lcm n := by
  rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, ZMod.addOrderOf_one]

theorem crtReductionSurjectiveByGenerator {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n) :
    Function.Surjective (twoModulusReduction m n) := by
  have pairOrder : addOrderOf ((1 : ZMod m), (1 : ZMod n)) = m * n :=
    (crtOrderOfPairOfOnes m n).trans co.lcm_eq_mul
  have groupCard : Nat.card (ZMod m × ZMod n) = m * n := by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have span : zmultiples ((1 : ZMod m), (1 : ZMod n)) = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [Nat.card_zmultiples, pairOrder, groupCard]
  intro y
  have mem : y ∈ zmultiples ((1 : ZMod m), (1 : ZMod n)) := span ▸ mem_top _
  obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp mem
  refine ⟨(k : ZMod (m * n)), ?_⟩
  rw [twoModulusReduction_onInt]
  exact (Prod.ext ((zsmul_one (R := ZMod m) k).symm) ((zsmul_one (R := ZMod n) k).symm)).trans hk

theorem crtCyclicForcesCoprimeByKillingAll {m n : ℕ} [NeZero m] [NeZero n]
    (cyclic : IsAddCyclic (ZMod m × ZMod n)) : m.Coprime n := by
  let l := m.lcm n
  have kills (x : ZMod m × ZMod n) : l • x = 0 := by
    apply Prod.ext
    · change l • x.1 = 0
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      have h : addOrderOf x.1 ∣ m := by simpa only [Nat.card_zmod] using addOrderOf_dvd_natCard x.1
      exact h.trans (Nat.dvd_lcm_left _ _)
    · change l • x.2 = 0
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      have h : addOrderOf x.2 ∣ n := by simpa only [Nat.card_zmod] using addOrderOf_dvd_natCard x.2
      exact h.trans (Nat.dvd_lcm_right _ _)
  obtain ⟨x, gen⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cyclic
  have order : addOrderOf x = m * n := by
    rw [← Nat.card_zmultiples x, gen, AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have divides := addOrderOf_dvd_of_nsmul_eq_zero (kills x)
  rw [order] at divides
  have lcmEq : l = m * n := Nat.dvd_antisymm (Nat.lcm_dvd_mul _ _) divides
  have identity := Nat.gcd_mul_lcm m n
  rw [show m.lcm n = l from rfl, lcmEq] at identity
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m))
    (Nat.pos_of_ne_zero (NeZero.ne n))) (identity.trans (one_mul _).symm)

-- crt.proof-kernel-and-counting
theorem crtIntegerReductionKernel (m n : ℕ) :
    (residuesFromIntegers m n).ker = zmultiples (m.lcm n : ℤ) := by
  ext x
  change ((x : ZMod m), (x : ZMod n)) = (0, 0) ↔ _
  rw [Prod.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.mem_zmultiples_iff]
  exact (Int.coe_lcm_dvd_iff (a := (m : ℤ)) (b := (n : ℤ)) (c := x)).symm

noncomputable def crtIntegerImageByFirstIso (m n : ℕ) :
    (residuesFromIntegers m n).range ≃+ ZMod (m.lcm n) :=
  (QuotientAddGroup.quotientKerEquivRange (residuesFromIntegers m n)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (crtIntegerReductionKernel m n)).trans
      (Int.quotientZMultiplesNatEquivZMod _))

theorem crtReductionImageCount (m n : ℕ) :
    Nat.card (twoModulusReduction m n).range = m.lcm n := by
  have images : (twoModulusReduction m n).range = (residuesFromIntegers m n).range := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨k, (twoModulusReduction_onInt m n k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod (m * n)), twoModulusReduction_onInt m n k⟩
  rw [images, Nat.card_congr (crtIntegerImageByFirstIso m n).toEquiv, Nat.card_zmod]

theorem crtReductionSurjectiveIffLcmByImageCount (m n : ℕ) [NeZero m] [NeZero n] :
    Function.Surjective (twoModulusReduction m n) ↔ m.lcm n = m * n := by
  have card : Nat.card (ZMod m × ZMod n) = m * n := by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  rw [← AddMonoidHom.range_eq_top]
  constructor
  · intro equality
    rw [← crtReductionImageCount m n, equality, AddSubgroup.card_top]
    exact card
  · intro equality
    exact AddSubgroup.eq_top_of_card_eq _ ((crtReductionImageCount m n).trans (equality.trans card.symm))

-- crt.proof-bezout-idempotents
def crtBezoutInverse (m n : ℕ) (u v : ℤ) (x : ZMod m × ZMod n) : ZMod (m * n) :=
  ((x.1.val : ℤ) * (v * n) + (x.2.val : ℤ) * (u * m) : ℤ)

theorem crtBezoutInverseOnRepresentatives (m n : ℕ) [NeZero m] [NeZero n] (u v : ℤ)
    (a b : ℤ) : crtBezoutInverse m n u v ((a : ZMod m), (b : ZMod n)) =
      (a * (v * n) + b * (u * m) : ℤ) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  have lm : ((m : ℤ) ∣ a - (((a : ZMod m).val : ℕ) : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have ln : ((n : ℤ) ∣ b - (((b : ZMod n).val : ℕ) : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  obtain ⟨s, hs⟩ := lm
  obtain ⟨t, ht⟩ := ln
  refine ⟨s * v + t * u, ?_⟩
  push_cast
  calc
    _ = (a - (((a : ZMod m).val : ℕ) : ℤ)) * (v * n) +
        (b - (((b : ZMod n).val : ℕ) : ℤ)) * (u * m) := by ring
    _ = _ := by rw [hs, ht]; ring

theorem crtBezoutIdentityChecks (m n : ℕ) (u v : ℤ) (identity : u * m + v * n = 1) :
    ((v * n : ℤ) : ZMod m) = 1 ∧ ((u * m : ℤ) : ZMod m) = 0 ∧
    ((v * n : ℤ) : ZMod n) = 0 ∧ ((u * m : ℤ) : ZMod n) = 1 := by
  have m0 : ((u * m : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_left _ _)
  have n0 : ((v * n : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_left _ _)
  refine ⟨?_, m0, n0, ?_⟩
  · have eq := congrArg (Int.cast : ℤ → ZMod m) identity
    simpa only [Int.cast_add, Int.cast_one, m0, zero_add] using eq
  · have eq := congrArg (Int.cast : ℤ → ZMod n) identity
    simpa only [Int.cast_add, Int.cast_one, n0, add_zero] using eq

def crtByExplicitBezoutInverse (m n : ℕ) [NeZero m] [NeZero n]
    (u v : ℤ) (identity : u * m + v * n = 1) : ZMod (m * n) ≃+ ZMod m × ZMod n where
  toFun := twoModulusReduction m n
  invFun := crtBezoutInverse m n u v
  map_add' := (twoModulusReduction m n).map_add
  left_inv x := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [twoModulusReduction_onInt, crtBezoutInverseOnRepresentatives,
      show a * (v * n) + a * (u * m) = a by
        calc
          _ = a * (u * m + v * n) := by ring
          _ = a := by rw [identity, mul_one]]
  right_inv := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨vone, uzero, vzero, uone⟩ := crtBezoutIdentityChecks m n u v identity
    rw [crtBezoutInverseOnRepresentatives, twoModulusReduction_onInt]
    apply Prod.ext
    · change ((a * (v * n) + b * (u * m) : ℤ) : ZMod m) = (a : ZMod m)
      rw [Int.cast_add, Int.cast_mul a, Int.cast_mul b, vone, uzero, mul_one, mul_zero, add_zero]
    · change ((a * (v * n) + b * (u * m) : ℤ) : ZMod n) = (b : ZMod n)
      rw [Int.cast_add, Int.cast_mul a, Int.cast_mul b, vzero, uone, mul_zero, mul_one, zero_add]

-- crt.proof-count-elements-of-order-p
private def killedBy (A : Type*) [AddGroup A] (p : ℕ) := {x : A // p • x = 0}

theorem primeKilledResiduesByMultiples (m p : ℕ) [NeZero m] (prime : p.Prime) (divides : p ∣ m) :
    Nat.card (killedBy (ZMod m) p) = p := by
  obtain ⟨d, rfl⟩ := divides
  have nPos : 0 < p * d := Nat.pos_of_ne_zero (NeZero.ne _)
  have dPos : 0 < d := Nat.pos_of_mul_pos_left nPos
  let f : Fin p → killedBy (ZMod (p * d)) p := fun i =>
    ⟨(i.val * d : ℕ), by
      change p • ((i.val * d : ℕ) : ZMod (p*d)) = 0
      rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨i.val, by ring⟩⟩
  have small (i : Fin p) : i.val * d < p * d := Nat.mul_lt_mul_of_pos_right i.isLt dPos
  have inj : Function.Injective f := by
    intro x y eq
    have e := congrArg (fun z : killedBy (ZMod (p * d)) p => z.val.val) eq
    change ((x.val * d : ℕ) : ZMod (p * d)).val = ((y.val * d : ℕ) : ZMod (p * d)).val at e
    rw [ZMod.val_natCast_of_lt (small x), ZMod.val_natCast_of_lt (small y)] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right dPos e)
  have onto : Function.Surjective f := by
    rintro ⟨x, hx⟩
    change p • x = 0 at hx
    have cut : p * d ∣ p * x.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hx
    have divides : d ∣ x.val := (Nat.mul_dvd_mul_iff_left prime.pos).mp cut
    obtain ⟨i, hi⟩ := divides
    have iLt : i < p := by
      have := ZMod.val_lt x
      rw [hi, Nat.mul_comm d i] at this
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨⟨i, iLt⟩, Subtype.ext ?_⟩
    change ((i * d : ℕ) : ZMod (p*d)) = x
    rw [Nat.mul_comm i d, ← hi, ZMod.natCast_zmod_val]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩).symm).trans (Nat.card_fin p)

private def killedPairEquiv (m n p : ℕ) :
    killedBy (ZMod m × ZMod n) p ≃ killedBy (ZMod m) p × killedBy (ZMod n) p where
  toFun x := (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val, x.2.val), Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem crtCyclicForcesCoprimeByPrimeOrderCount (m n : ℕ) [NeZero m] [NeZero n]
    (cyclic : IsAddCyclic (ZMod m × ZMod n)) : m.Coprime n := by
  classical
  by_contra failure
  obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd (show m.gcd n ≠ 1 from failure)
  have pm := divides.trans (Nat.gcd_dvd_left m n)
  have pn := divides.trans (Nat.gcd_dvd_right m n)
  let A := ZMod m × ZMod n
  let : IsAddCyclic A := cyclic
  have count : Nat.card (killedBy A p) = p * p := by
    rw [Nat.card_congr (killedPairEquiv m n p), Nat.card_prod,
      primeKilledResiduesByMultiples m p prime pm, primeKilledResiduesByMultiples n p prime pn]
  let S : Finset A := Finset.univ.filter (fun x => p • x = 0)
  have sCount : S.card = p * p := by
    let T : Set A := {x | p • x = 0}
    have hT (x : A) : x ∈ S ↔ x ∈ T := Finset.mem_filter_univ x
    let : Fintype T := Fintype.ofFinset S hT
    exact (Fintype.card_ofFinset S hT).symm.trans
      ((Nat.card_eq_fintype_card (α := T)).symm.trans count)
  let O : Finset A := Finset.univ.filter (fun x => addOrderOf x = p)
  have orderP (x : A) (hx : x ∈ S) (ne : x ≠ 0) : addOrderOf x = p := by
    have kills : p • x = 0 := (Finset.mem_filter.mp hx).2
    exact ((Nat.dvd_prime prime).mp (addOrderOf_dvd_of_nsmul_eq_zero kills)).resolve_left
      (mt AddMonoid.addOrderOf_eq_one_iff.mp ne)
  have eraseEq : S.erase 0 = O := by
    ext x
    rw [Finset.mem_erase, show x ∈ O ↔ addOrderOf x = p from Finset.mem_filter_univ x]
    constructor
    · rintro ⟨ne, hx⟩
      exact orderP x hx ne
    · intro h
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro eq
        exact prime.ne_one (h.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr eq))
      · rw [← h]
        exact addOrderOf_nsmul_eq_zero x
  have zero : 0 ∈ S := by simp [S]
  have cyclicCount : O.card = p - 1 := by
    have size : Fintype.card A = m * n := by simp [A, Fintype.card_prod, ZMod.card]
    exact (IsAddCyclic.card_addOrderOf_eq_totient (α := A)
      (by rw [size]; exact pm.trans (dvd_mul_right _ _))).trans (Nat.totient_prime prime)
  rw [← eraseEq, Finset.card_erase_of_mem zero, sCount] at cyclicCount
  have less : p < p * p := by nlinarith [prime.two_le]
  have left : p * p - 1 + 1 = p * p := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.mul_pos prime.pos prime.pos))
  have right : p - 1 + 1 = p := Nat.sub_add_cancel prime.one_lt.le
  exact (Nat.ne_of_lt less) ((left.symm.trans (congrArg (· + 1) cyclicCount)).trans right).symm


/-- The order-of-(1, 1) argument yields the specified reduction isomorphism. -/
theorem crtReductionBijectiveByGenerator {m n : ℕ} [NeZero m] [NeZero n]
    (co : m.Coprime n) : Function.Bijective (twoModulusReduction m n) := by
  let : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have reach := crtReductionSurjectiveByGenerator co
  let e : ZMod (m * n) ≃ ZMod m × ZMod n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card])
  exact ⟨reach.injective_of_finite e, reach⟩

theorem crtCyclicIffReductionBijective {m n : ℕ} [NeZero m] [NeZero n] :
    IsAddCyclic (ZMod m × ZMod n) ↔ Function.Bijective (twoModulusReduction m n) := by
  constructor
  · intro cyclic
    exact crtReductionBijectiveByGenerator (crtCyclicForcesCoprimeByKillingAll cyclic)
  · intro h
    exact isAddCyclic_of_surjective (twoModulusReduction m n) h.surjective

theorem crtReductionBijectiveIffCoprime {m n : ℕ} [NeZero m] [NeZero n] :
    Function.Bijective (twoModulusReduction m n) ↔ m.Coprime n :=
  ⟨fun h => crtCyclicForcesCoprimeByPrimeOrderCount m n (crtCyclicIffReductionBijective.mpr h),
    crtReductionBijectiveByGenerator⟩

end TwoModuli

section

open Subgroup
open Arche.Lessons.Products.DirectProduct

section

variable {G H : Type*} [Group G] [Group H]

-- aut-of-coprime-product.proof-torsion-parts-are-characteristic
theorem coprimeProductFirstFactorIsPowerRoots (co : (Nat.card G).Coprime (Nat.card H))
    (x : G × H) : x ∈ firstFactor G H ↔ x ^ Nat.card G = 1 := by
  have g : x.1 ^ Nat.card G = 1 := pow_card_eq_one'
  simp only [firstFactor, Subgroup.mem_prod, Subgroup.mem_top, true_and, Subgroup.mem_bot]
  have power : x ^ Nat.card G = (x.1 ^ Nat.card G, x.2 ^ Nat.card G) :=
    naturalPowerByCoordinateInduction x.1 x.2 _
  rw [power]
  change x.2 = 1 ↔ (x.1 ^ Nat.card G, x.2 ^ Nat.card G) = (1, 1)
  simp only [Prod.mk.injEq, g, true_and]
  constructor
  · intro eq
    rw [eq, one_pow]
  · intro kill
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_natCard x.2)
    rw [co.gcd_eq_one] at d
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

theorem coprimeProductSecondFactorIsPowerRoots (co : (Nat.card G).Coprime (Nat.card H))
    (x : G × H) : x ∈ secondFactor G H ↔ x ^ Nat.card H = 1 := by
  have h : x.2 ^ Nat.card H = 1 := pow_card_eq_one'
  simp only [secondFactor, Subgroup.mem_prod, Subgroup.mem_top, and_true, Subgroup.mem_bot]
  have power : x ^ Nat.card H = (x.1 ^ Nat.card H, x.2 ^ Nat.card H) :=
    naturalPowerByCoordinateInduction x.1 x.2 _
  rw [power]
  change x.1 = 1 ↔ (x.1 ^ Nat.card H, x.2 ^ Nat.card H) = (1, 1)
  simp only [Prod.mk.injEq, h, and_true]
  constructor
  · intro eq
    rw [eq, one_pow]
  · intro kill
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_natCard x.1)
    rw [co.symm.gcd_eq_one] at d
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

private theorem factorCharacteristicByPowerRoots {S : Subgroup (G × H)} (n : ℕ)
    (formula : ∀ x, x ∈ S ↔ x ^ n = 1) : S.Characteristic := by
  apply characteristic_iff_map_eq.mpr
  intro e
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (formula _).mpr
    change e y ^ n = 1
    rw [← map_pow, (formula _).mp hy, map_one]
  · intro hx
    refine ⟨e.symm x, (formula _).mpr ?_, e.apply_symm_apply x⟩
    rw [← map_pow, (formula _).mp hx, map_one]

theorem coprimeProductCoordinateFactorsCharacteristic (co : (Nat.card G).Coprime (Nat.card H)) :
    (firstFactor G H).Characteristic ∧ (secondFactor G H).Characteristic :=
  ⟨factorCharacteristicByPowerRoots _ (coprimeProductFirstFactorIsPowerRoots co),
   factorCharacteristicByPowerRoots _ (coprimeProductSecondFactorIsPowerRoots co)⟩

-- Part 2: the two Bezout powers isolate the coordinates inside the original subgroup.
theorem coprimeProductSubgroupSplit (co : (Nat.card G).Coprime (Nat.card H)) (L : Subgroup (G × H)) :
    L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)) := by
  let a := Nat.card G
  let b := Nat.card H
  let u := Int.gcdA (a : ℤ) b
  let v := Int.gcdB (a : ℤ) b
  have bezout : u * (a : ℤ) + v * (b : ℤ) = 1 := by
    have eq := Int.gcd_eq_gcd_ab (a : ℤ) b
    rw [Int.gcd_natCast_natCast, co.gcd_eq_one, Int.natCast_one] at eq
    simpa only [u, v, mul_comm] using eq.symm
  have first (g : G) (h : H) (mem : (g, h) ∈ L) : (g, 1) ∈ L := by
    have killG : g ^ (a : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one'
    have killH : h ^ (b : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one'
    have hpow : h ^ (v * (b : ℤ)) = 1 := by rw [mul_comm v, zpow_mul, killH, one_zpow]
    have gpow : g ^ (v * (b : ℤ)) = g := by
      rw [show v * (b : ℤ) = 1 - u * (a : ℤ) by linarith, zpow_sub, zpow_one,
        mul_comm u, zpow_mul, killG, one_zpow, inv_one, mul_one]
    have member := L.zpow_mem mem (v * (b : ℤ))
    rwa [integerPowerByCoordinateInduction, gpow, hpow] at member
  have second (g : G) (h : H) (mem : (g, h) ∈ L) : (1, h) ∈ L := by
    have killG : g ^ (a : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one'
    have killH : h ^ (b : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one'
    have gpow : g ^ (u * (a : ℤ)) = 1 := by rw [mul_comm u, zpow_mul, killG, one_zpow]
    have hpow : h ^ (u * (a : ℤ)) = h := by
      rw [show u * (a : ℤ) = 1 - v * (b : ℤ) by linarith, zpow_sub, zpow_one,
        mul_comm v, zpow_mul, killH, one_zpow, inv_one, mul_one]
    have member := L.zpow_mem mem (u * (a : ℤ))
    rwa [integerPowerByCoordinateInduction, gpow, hpow] at member
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rcases x with ⟨g, h⟩
    rintro ⟨⟨⟨g', h'⟩, hg, rfl⟩, ⟨⟨g'', h''⟩, hh, rfl⟩⟩
    have cover := L.mul_mem (first g' h' hg) (second g'' h'' hh)
    change (g' * 1, 1 * h'') ∈ L at cover
    rwa [mul_one, one_mul] at cover

-- Part 3: restrict a given automorphism to each characteristic factor.
private def productAutomorphismsMap :
    MulAut G × MulAut H →* MulAut (G × H) where
  toFun p := MulEquiv.prodCongr p.1 p.2
  map_one' := MulEquiv.ext (fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext (fun _ => rfl)

private theorem automorphismOfCharacteristicFactor (L : Subgroup (G × H))
    (characteristic : L.Characteristic) (σ : MulAut (G × H)) :
    Nonempty {e : MulAut L // ∀ x : L, (e x : G × H) = σ x} := by
  let r := (σ.subgroupMap L).trans (MulEquiv.subgroupCongr ((characteristic_iff_map_eq.mp characteristic) σ))
  exact ⟨⟨r, fun _ => rfl⟩⟩

noncomputable def coprimeProductAutomorphismIso (co : (Nat.card G).Coprime (Nat.card H)) :
    MulAut G × MulAut H ≃* MulAut (G × H) := by
  apply MulEquiv.ofBijective productAutomorphismsMap
  constructor
  · intro x y eq
    apply Prod.ext
    · ext g
      exact congrArg Prod.fst (DFunLike.congr_fun eq (g, 1))
    · ext h
      exact congrArg Prod.snd (DFunLike.congr_fun eq (1, h))
  · intro σ
    have chars := coprimeProductCoordinateFactorsCharacteristic co
    obtain ⟨⟨σG, hG⟩⟩ := automorphismOfCharacteristicFactor (firstFactor G H) chars.1 σ
    obtain ⟨⟨σH, hH⟩⟩ := automorphismOfCharacteristicFactor (secondFactor G H) chars.2 σ
    let x := firstFactorIso (G := G) (H := H)
    let y := secondFactorIso (G := G) (H := H)
    let a := (x.trans σG).trans x.symm
    let b := (y.trans σH).trans y.symm
    refine ⟨(a, b), MulEquiv.ext (fun ⟨g, h⟩ => ?_)⟩
    have gx : (x g : G × H) = (g, 1) := rfl
    have hy : (y h : G × H) = (1, h) := rfl
    have first : σ (g, 1) = (a g, 1) := by
      have eq := hG (x g)
      rw [gx] at eq
      rw [← eq, show (a g, (1 : H)) = (x (a g) : G × H) from rfl]
      change (σG (x g) : G × H) = (x (x.symm (σG (x g))) : G × H)
      rw [x.apply_symm_apply]
    have second : σ (1, h) = (1, b h) := by
      have eq := hH (y h)
      rw [hy] at eq
      rw [← eq, show ((1 : G), b h) = (y (b h) : G × H) from rfl]
      change (σH (y h) : G × H) = (y (y.symm (σH (y h))) : G × H)
      rw [y.apply_symm_apply]
    change (a g, b h) = σ (g, h)
    calc
      _ = ((a g, 1) : G × H) * (1, b h) := ((factorsCommuteAndMultiply (a g) (b h)).1).symm
      _ = σ (g, h) := by
        rw [← first, ← second, ← map_mul]
        exact congrArg σ ((factorsCommuteAndMultiply g h).1)

end

end

section

open scoped BigOperators

section

-- crt-general-gcd.proof-count-then-regroup, part 1
def compatibleResidues (m n : ℕ) : AddSubgroup (ZMod m × ZMod n) :=
  ((ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n))).toAddMonoidHom.comp
      (AddMonoidHom.fst _ _) -
    (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n))).toAddMonoidHom.comp
      (AddMonoidHom.snd _ _)).ker

private theorem compatibleResiduesCard (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (compatibleResidues m n) = m.lcm n := by
  let g := m.gcd n
  let left := (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod g)).toAddMonoidHom
  let right := (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g)).toAddMonoidHom
  have rightOnto : Function.Surjective right := by
    intro x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(z : ZMod n), map_intCast (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g)) z⟩
  let pick : ZMod m → ZMod n := fun x => Classical.choose (rightOnto (left x))
  have pickEq (x : ZMod m) : right (pick x) = left x := Classical.choose_spec (rightOnto _)
  let fibre : compatibleResidues m n ≃ ZMod m × right.ker := {
    toFun x := (x.val.1, ⟨x.val.2 - pick x.val.1, by
      have eq : left x.val.1 - right x.val.2 = 0 := x.property
      change right (x.val.2 - pick x.val.1) = 0
      rw [map_sub, pickEq, (sub_eq_zero.mp eq), sub_self]⟩)
    invFun x := ⟨(x.1, x.2.val + pick x.1), by
      change left x.1 - right (x.2.val + pick x.1) = 0
      have kernel : right x.2.val = 0 := x.2.property
      rw [map_add, pickEq, kernel, zero_add, sub_self]⟩
    left_inv x := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
    right_inv x := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _)) }
  have cardQ : Nat.card (ZMod n ⧸ right.ker) = g := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective right rightOnto).toEquiv,
      Nat.card_zmod]
  have countN := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup right.ker
  rw [cardQ, Nat.card_zmod] at countN
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have kernelCard : Nat.card right.ker = n / g := by
    conv_rhs => rw [countN, Nat.mul_comm, Nat.mul_div_cancel _ gPos]
  rw [Nat.card_congr fibre, Nat.card_prod, Nat.card_zmod, kernelCard]
  have lcm := Nat.gcd_mul_lcm m n
  change g * m.lcm n = m * n at lcm
  apply Nat.eq_of_mul_eq_mul_left gPos
  calc
    g * (m * (n / g)) = m * (g * (n / g)) := by ring
    _ = m * n := by rw [Nat.mul_comm g, Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
    _ = _ := lcm.symm

theorem crtNoncoprimeImageExactlyCompatible (m n : ℕ) [NeZero m] [NeZero n] :
    (residuesFromIntegers m n).range = compatibleResidues m n := by
  let L := (residuesFromIntegers m n).range
  let D := compatibleResidues m n
  have contained : L ≤ D := by
    rintro _ ⟨z, rfl⟩
    change (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n))) (z : ZMod m) -
      (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n))) (z : ZMod n) = 0
    rw [map_intCast, map_intCast, sub_self]
  have sameSize : Nat.card L = Nat.card D := by
    rw [Nat.card_congr (crtIntegerImageByFirstIso m n).toEquiv, Nat.card_zmod, compatibleResiduesCard]
  exact le_antisymm contained (by
    by_contra no
    exact (Nat.not_lt_of_ge sameSize.ge) (AddSubgroup.card_lt_of_lt (lt_of_le_not_ge contained no)))

-- Part 2: sort the primes according to which exponent is larger.
private noncomputable def factorizationRestrictedTo (n : ℕ) (s : ℕ → Prop) [DecidablePred s] : ℕ :=
  (n.factorization.filter s).prod (· ^ ·)

private theorem factorizationOfRestricted (n : ℕ) (s : ℕ → Prop) [DecidablePred s] :
    (factorizationRestrictedTo n s).factorization = n.factorization.filter s :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (by
    classical
    intro p
    rw [Finsupp.filter_apply]
    split
    · exact le_rfl
    · exact Nat.zero_le _)

private theorem restrictedFactorNonzero (n : ℕ) (s : ℕ → Prop) [DecidablePred s] :
    factorizationRestrictedTo n s ≠ 0 := by
  classical
  unfold factorizationRestrictedTo Finsupp.prod
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have inOriginal : p ∈ n.factorization.support := by
    rw [Finsupp.mem_support_iff] at hp ⊢
    intro zero
    exact hp (by rw [Finsupp.filter_apply, zero]; split <;> rfl)
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors inOriginal).ne_zero

private theorem restrictedFactorsCoprime (m n : ℕ) (s : ℕ → Prop) [DecidablePred s] :
    (factorizationRestrictedTo m s).Coprime (factorizationRestrictedTo n (fun p => ¬ s p)) := by
  classical
  let a := factorizationRestrictedTo m s
  let b := factorizationRestrictedTo n (fun p => ¬ s p)
  have anz := restrictedFactorNonzero m s
  have bnz := restrictedFactorNonzero n (fun p => ¬ s p)
  change a.gcd b = 1
  apply Nat.factorization_inj (Nat.gcd_ne_zero_left anz) (by decide : (1 : ℕ) ≠ 0)
  rw [Nat.factorization_gcd anz bnz, factorizationOfRestricted m s,
    factorizationOfRestricted n (fun p => ¬ s p), Nat.factorization_one]
  ext p
  simp only [Finsupp.inf_apply, Finsupp.filter_apply, Finsupp.zero_apply]
  by_cases h : s p <;> simp [h]

private theorem restrictedFactorsMultiplyBack (n : ℕ) (s : ℕ → Prop) [DecidablePred s] (nz : n ≠ 0) :
    factorizationRestrictedTo n s * factorizationRestrictedTo n (fun p => ¬ s p) = n := by
  classical
  have a := restrictedFactorNonzero n s
  have b := restrictedFactorNonzero n (fun p => ¬ s p)
  apply Nat.factorization_inj (mul_ne_zero a b) nz
  rw [Nat.factorization_mul a b, factorizationOfRestricted n s, factorizationOfRestricted n (fun p => ¬ s p)]
  ext p
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  by_cases h : s p <;> simp [h]

theorem crtRegroupPrimeFactors (m n : ℕ) (mpos : 0 < m) (npos : 0 < n) :
    ∃ a b c d : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      m = a * b ∧ n = c * d ∧ m.lcm n = a * c ∧ m.gcd n = b * d ∧
      a.Coprime b ∧ c.Coprime d ∧ a.Coprime c ∧ b.Coprime d := by
  classical
  let s := fun p => n.factorization p ≤ m.factorization p
  let a := factorizationRestrictedTo m s
  let b := factorizationRestrictedTo m (fun p => ¬ s p)
  let c := factorizationRestrictedTo n (fun p => ¬ s p)
  let d := factorizationRestrictedTo n s
  have anz := restrictedFactorNonzero m s
  have bnz := restrictedFactorNonzero m (fun p => ¬ s p)
  have cnz := restrictedFactorNonzero n (fun p => ¬ s p)
  have dnz := restrictedFactorNonzero n s
  have mn : m = a * b := (restrictedFactorsMultiplyBack m s mpos.ne').symm
  have nn : n = c * d := by
    rw [mul_comm]
    exact (restrictedFactorsMultiplyBack n s npos.ne').symm
  have lcm : m.lcm n = a * c := by
    apply Nat.factorization_inj (Nat.lcm_ne_zero mpos.ne' npos.ne') (mul_ne_zero anz cnz)
    rw [Nat.factorization_lcm mpos.ne' npos.ne', Nat.factorization_mul anz cnz,
      factorizationOfRestricted m s, factorizationOfRestricted n (fun p => ¬ s p)]
    ext p
    simp only [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases h : s p
    · simp [h, max_eq_left (show n.factorization p ≤ m.factorization p from h)]
    · have lt : m.factorization p ≤ n.factorization p := Nat.le_of_lt (Nat.lt_of_not_ge h)
      simp [h, max_eq_right lt]
  have gcd : m.gcd n = b * d := by
    apply Nat.factorization_inj (Nat.gcd_ne_zero_left mpos.ne') (mul_ne_zero bnz dnz)
    rw [Nat.factorization_gcd mpos.ne' npos.ne', Nat.factorization_mul bnz dnz,
      factorizationOfRestricted m (fun p => ¬ s p), factorizationOfRestricted n s]
    ext p
    simp only [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases h : s p
    · simp [h, min_eq_right (show n.factorization p ≤ m.factorization p from h)]
    · have lt : m.factorization p ≤ n.factorization p := Nat.le_of_lt (Nat.lt_of_not_ge h)
      simp [h, min_eq_left lt]
  exact ⟨a, b, c, d, anz, bnz, cnz, dnz, mn, nn, lcm, gcd,
    restrictedFactorsCoprime m m s, (restrictedFactorsCoprime n n s).symm,
    restrictedFactorsCoprime m n s, (restrictedFactorsCoprime n m s).symm⟩

private def regroupMiddle {A B C D : Type*} [AddGroup A] [AddGroup B] [AddGroup C] [AddGroup D] :
    (A × B) × (C × D) ≃+ (A × C) × (B × D) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem crtGcdLcmProductIso (m n : ℕ) (mpos : 0 < m) (npos : 0 < n) :
    Nonempty (ZMod m × ZMod n ≃+ ZMod (m.lcm n) × ZMod (m.gcd n)) := by
  obtain ⟨a, b, c, d, _, _, _, _, hm, hn, hl, hg, ab, cd, ac, bd⟩ :=
    crtRegroupPrimeFactors m n mpos npos
  rw [hl, hg, hm, hn]
  exact ⟨(AddEquiv.prodCongr (ZMod.chineseRemainder ab).toAddEquiv
    (ZMod.chineseRemainder cd).toAddEquiv).trans
    (regroupMiddle.trans (AddEquiv.prodCongr (ZMod.chineseRemainder ac).toAddEquiv.symm
      (ZMod.chineseRemainder bd).toAddEquiv.symm))⟩

end

end

section

open Subgroup
open scoped BigOperators
open Arche.Lessons.Products.DirectProduct

section

variable {ι : Type*}

-- lcm-equals-product.proof-remove-a-shared-prime
theorem finiteLcmDividesExactlyCommonMultiples (s : Finset ι) (m : ι → ℕ) (k : ℕ) :
    s.lcm m ∣ k ↔ ∀ i ∈ s, m i ∣ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.lcm_insert]
      change (m j).lcm (s.lcm m) ∣ k ↔ _
      rw [Nat.lcm_dvd_iff, ih]
      exact ⟨fun ⟨head, tail⟩ i hi => (Finset.mem_insert.mp hi).elim
        (fun eq => eq ▸ head) (tail i),
        fun all => ⟨all j (Finset.mem_insert_self j s), fun i hi => all i (Finset.mem_insert_of_mem hi)⟩⟩

private theorem finiteLcmEqProductByCoprimeInduction (s : Finset ι) (m : ι → ℕ)
    (pairwise : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) :
    s.lcm m = s.prod m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have contained : (s : Set ι) ⊆ ↑(insert j s : Finset ι) :=
        fun _ h => Finset.mem_insert_of_mem h
      rw [Finset.lcm_insert, Finset.prod_insert hj, ih (pairwise.mono contained)]
      change (m j).lcm (s.prod m) = m j * s.prod m
      apply Nat.Coprime.lcm_eq_mul
      exact Nat.coprime_prod_right_iff.mpr (fun i hi =>
        pairwise (Finset.mem_insert_self j s) (contained hi) (fun eq => hj (eq.symm ▸ hi)))

theorem finiteLcmEqProductIffPairwiseCoprime (s : Finset ι) (m : ι → ℕ)
    (positive : ∀ i ∈ s, 0 < m i) :
    s.lcm m = s.prod m ↔ (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j)) := by
  classical
  constructor
  · intro equality i hi j hj ne
    by_contra failure
    obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd (show (m i).gcd (m j) ≠ 1 from failure)
    have pi := divides.trans (Nat.gcd_dvd_left (m i) (m j))
    have pj := divides.trans (Nat.gcd_dvd_right (m i) (m j))
    let P := s.prod m
    have dP : p ∣ P := pi.trans (Finset.dvd_prod_of_mem m hi)
    have every (k : ι) (hk : k ∈ s) : m k ∣ P / p := by
      have sub : p ∣ (s.erase k).prod m := by
        by_cases eq : i = k
        · exact pj.trans (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨fun h => ne (eq.trans h.symm), hj⟩))
        · exact pi.trans (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨eq, hi⟩))
      apply (Nat.dvd_div_iff_mul_dvd dP).mpr
      change p * m k ∣ s.prod m
      rw [← Finset.prod_erase_mul s m hk]
      exact Nat.mul_dvd_mul sub (dvd_refl _)
    have dle : s.lcm m ∣ P / p := (finiteLcmDividesExactlyCommonMultiples _ _ _).mpr every
    have pPos : 0 < P := Finset.prod_pos positive
    have quotientPos : 0 < P / p := Nat.div_pos (Nat.le_of_dvd pPos dP) prime.pos
    rw [equality] at dle
    have bad : P ≤ P / p := Nat.le_of_dvd quotientPos dle
    exact (not_le_of_gt (Nat.div_lt_self pPos prime.one_lt)) bad
  · exact finiteLcmEqProductByCoprimeInduction s m

-- product-of-cyclics-cyclic-iff.proof-orders-of-elements
theorem finiteCyclicProductByOrders [Fintype ι] (A : ι → Type*) [∀ i, Group (A i)]
    [∀ i, Finite (A i)] :
    IsCyclic (∀ i, A i) ↔ (∀ i, IsCyclic (A i)) ∧ Pairwise
      (fun i j => (Nat.card (A i)).Coprime (Nat.card (A j))) := by
  classical
  let m := fun i => Nat.card (A i)
  have positive : ∀ i ∈ (Finset.univ : Finset ι), 0 < m i := fun _ _ => Nat.card_pos
  have product := finiteLcmEqProductIffPairwiseCoprime (Finset.univ : Finset ι) m positive
  have setToAll : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (fun i j => (m i).Coprime (m j)) ↔
      Pairwise (fun i j => (m i).Coprime (m j)) := by
    constructor
    · exact fun h i j ne => h (Finset.mem_univ i) (Finset.mem_univ j) ne
    · intro h i _ j _ ne
      exact h ne
  have wholeCard : Nat.card (∀ i, A i) = Finset.univ.prod m := Nat.card_pi
  constructor
  · intro cyclic
    let := cyclic
    have factors (i : ι) : IsCyclic (A i) := by
      apply isCyclic_of_injective (MonoidHom.mulSingle (f := A) i)
      intro a b equality
      have at_i := congrFun equality i
      change Pi.mulSingle i a i = Pi.mulSingle i b i at at_i
      simpa only [Pi.mulSingle_eq_same] using at_i
    obtain ⟨x, gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    have xOrder : orderOf x = Nat.card (∀ i, A i) := by
      rw [← Nat.card_zpowers x, gen, Subgroup.card_top]
    have divides : orderOf x ∣ Finset.univ.lcm m := by
      rw [finiteFamilyOrderByKillingEveryCoordinate]
      exact Finset.lcm_dvd (fun i hi => (orderOf_dvd_natCard (x i)).trans (Finset.dvd_lcm hi))
    have equal : Finset.univ.lcm m = Finset.univ.prod m :=
      Nat.dvd_antisymm (Finset.lcm_dvd_prod _ _) ((xOrder.trans wholeCard) ▸ divides)
    exact ⟨factors, setToAll.mp (product.mp equal)⟩
  · rintro ⟨cyclic, pairwise⟩
    have choose (i : ι) : ∃ g : A i, zpowers g = ⊤ := isCyclic_iff_exists_zpowers_eq_top.mp (cyclic i)
    let x := fun i => Classical.choose (choose i)
    have order (i : ι) : orderOf (x i) = m i := by
      rw [← Nat.card_zpowers, show zpowers (x i) = ⊤ from Classical.choose_spec (choose i), Subgroup.card_top]
    have max : orderOf x = Nat.card (∀ i, A i) := by
      rw [finiteFamilyOrderByKillingEveryCoordinate, wholeCard, ← product.mpr (setToAll.mpr pairwise)]
      exact congrArg (Finset.univ.lcm) (funext order)
    have gen : zpowers x = ⊤ := Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers x).trans max)
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, gen⟩

end

end

section

open scoped BigOperators
open Arche.Lessons.Products.DirectProduct

universe uCyclic

section

private def multiplicativeCoordinatePair (m n : ℕ) :
    Multiplicative (ZMod m) × Multiplicative (ZMod n) ≃* Multiplicative (ZMod m × ZMod n) where
  toFun x := Multiplicative.ofAdd (x.1.toAdd, x.2.toAdd)
  invFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem binaryCyclicProductByReduction {G H : Type uCyclic} [Group G] [Group H] [Finite G] [Finite H] :
    IsCyclic (G × H) ↔ IsCyclic G ∧ IsCyclic H ∧ (Nat.card G).Coprime (Nat.card H) := by
  let m := Nat.card G
  let n := Nat.card H
  let : NeZero m := ⟨Nat.card_pos.ne'⟩
  let : NeZero n := ⟨Nat.card_pos.ne'⟩
  have asResidues [IsCyclic G] [IsCyclic H] : Nonempty (G × H ≃* Multiplicative (ZMod m × ZMod n)) := by
    let g : G ≃* Multiplicative (ZMod m) := mulEquivOfCyclicCardEq (Nat.card_zmod m).symm
    let h : H ≃* Multiplicative (ZMod n) := mulEquivOfCyclicCardEq (Nat.card_zmod n).symm
    exact ⟨(MulEquiv.prodCongr g h).trans (multiplicativeCoordinatePair m n)⟩
  constructor
  · intro cyclic
    obtain ⟨cyG, cyH⟩ := cyclicFactorsBySubgroups cyclic
    let := cyG
    let := cyH
    obtain ⟨e⟩ := asResidues
    let := cyclic
    have cyclicResidues : IsCyclic (Multiplicative (ZMod m × ZMod n)) :=
      isCyclic_of_surjective e.toMonoidHom e.surjective
    obtain ⟨g, hg⟩ := cyclicResidues
    have addCyclic : IsAddCyclic (ZMod m × ZMod n) := ⟨g.toAdd, fun x => hg (Multiplicative.ofAdd x)⟩
    exact ⟨cyG, cyH, crtCyclicForcesCoprimeByKillingAll addCyclic⟩
  · rintro ⟨cyG, cyH, co⟩
    let := cyG
    let := cyH
    obtain ⟨e⟩ := asResidues
    have residueCyclic : IsAddCyclic (ZMod m × ZMod n) := isAddCyclic_of_surjective
      (twoModulusReduction m n) (crtReductionSurjectiveByGenerator co)
    let := residueCyclic
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

private def splitLastCyclicFactor {k : ℕ} (A : Fin (k + 1) → Type*) [∀ i, Group (A i)] :
    (∀ i, A i) ≃* (∀ i : Fin k, A i.castSucc) × A (Fin.last k) where
  toFun x := (fun i => x i.castSucc, x (Fin.last k))
  invFun x := Fin.lastCases x.2 x.1
  left_inv x := funext (fun i => Fin.lastCases (by simp) (fun j => by simp) i)
  right_inv x := Prod.ext (funext (fun i => by simp)) (by simp)
  map_mul' _ _ := rfl

-- product-of-cyclics-cyclic-iff.proof-induction-from-two-factors
theorem finiteCyclicProductByLastFactorInduction (k : ℕ) (A : Fin k → Type*)
    [∀ i, Group (A i)] [∀ i, Finite (A i)] :
    IsCyclic (∀ i, A i) ↔ (∀ i, IsCyclic (A i)) ∧ Pairwise
      (fun i j => (Nat.card (A i)).Coprime (Nat.card (A j))) := by
  induction k with
  | zero =>
      refine ⟨fun _ => ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩, fun _ => ?_⟩
      exact ⟨1, fun g => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
      let P := ∀ i : Fin k, A i.castSucc
      let L := A (Fin.last k)
      let e := splitLastCyclicFactor A
      have regroup : IsCyclic (∀ i, A i) ↔ IsCyclic (P × L) := by
        constructor
        · intro hp
          let := hp
          exact isCyclic_of_surjective e.toMonoidHom e.surjective
        · intro hp
          let := hp
          exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
      have prefixCard : Nat.card P = ∏ i : Fin k, Nat.card (A i.castSucc) := Nat.card_pi
      rw [regroup, binaryCyclicProductByReduction, ih (fun i : Fin k => A i.castSucc), prefixCard]
      constructor
      · rintro ⟨⟨cyPrefix, earlier⟩, cyLast, last⟩
        have each : ∀ i : Fin k, (Nat.card (A i.castSucc)).Coprime (Nat.card L) :=
          fun i => (Nat.coprime_fintype_prod_left_iff.mp last) i
        refine ⟨fun i => Fin.lastCases cyLast cyPrefix i, fun {i j} ne => ?_⟩
        refine Fin.lastCases (motive := fun i =>
          i ≠ j → (Nat.card (A i)).Coprime (Nat.card (A j))) ?_ ?_ i ne
        · refine Fin.lastCases (motive := fun j =>
            Fin.last k ≠ j → (Nat.card L).Coprime (Nat.card (A j))) ?_ ?_ j
          · exact fun h => (h rfl).elim
          · exact fun i _ => (each i).symm
        · intro i
          refine Fin.lastCases (motive := fun j => i.castSucc ≠ j →
            (Nat.card (A i.castSucc)).Coprime (Nat.card (A j))) ?_ ?_ j
          · exact fun _ => each i
          · exact fun j h => earlier (fun eq => h (congrArg Fin.castSucc eq))
      · rintro ⟨cyclic, all⟩
        refine ⟨⟨fun i => cyclic i.castSucc, fun {i j} ne => all (fun h => ne (Fin.castSucc_injective k h))⟩,
          cyclic (Fin.last k), Nat.coprime_fintype_prod_left_iff.mpr (fun i => all (Fin.castSucc_ne_last i))⟩

end

end

section

open scoped BigOperators

section

variable {ι : Type*}

def simultaneousResidueClass (s : Finset ι) (m : ι → ℕ) (a : ι → ℤ) (x : ℤ) : Prop :=
  ∀ i ∈ s, (x : ZMod (m i)) = (a i : ZMod (m i))

private theorem twoCongruencesByBezout (m n : ℕ) [NeZero m] [NeZero n] (co : m.Coprime n)
    (a b : ℤ) : ∃ t : ℤ, ∀ x : ℤ,
      ((x : ZMod m) = (a : ZMod m) ∧ (x : ZMod n) = (b : ZMod n)) ↔
        (x : ZMod (m * n)) = (t : ZMod (m * n)) := by
  let u := Int.gcdA (m : ℤ) n
  let v := Int.gcdB (m : ℤ) n
  have identity : u * m + v * n = 1 := by
    have equality := Int.gcd_eq_gcd_ab (m : ℤ) n
    rw [Int.gcd_natCast_natCast, co.gcd_eq_one, Int.natCast_one] at equality
    simpa only [u, v, mul_comm] using equality.symm
  let θ := crtByExplicitBezoutInverse m n u v identity
  obtain ⟨t, h⟩ := ZMod.intCast_surjective (θ.symm ((a : ZMod m), (b : ZMod n)))
  refine ⟨t, fun x => ?_⟩
  have tx : θ (t : ZMod (m * n)) = ((a : ZMod m), (b : ZMod n)) := by rw [h, θ.apply_symm_apply]
  have xval : θ (x : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n)) := twoModulusReduction_onInt _ _ _
  rw [← Prod.mk.injEq, ← tx, ← xval, θ.injective.eq_iff]

-- crt-congruences.proof-induction-on-moduli
theorem finiteCongruencesByModulusInduction (s : Finset ι) (m : ι → ℕ) (a : ι → ℤ)
    (positive : ∀ i ∈ s, 0 < m i) (pairwise : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) :
    ∃ t : ℤ, ∀ x : ℤ, simultaneousResidueClass s m a x ↔
      (x : ZMod (∏ i ∈ s, m i)) = (t : ZMod (∏ i ∈ s, m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, fun x => iff_of_true ?_ ?_⟩
      · intro _ h
        simp at h
      · rw [Finset.prod_empty]
        exact Subsingleton.elim _ _
  | @insert j s hj ih =>
      have sSub : (s : Set ι) ⊆ ↑(insert j s : Finset ι) :=
        fun _ h => Finset.mem_insert_of_mem h
      obtain ⟨t, ht⟩ := ih (fun i h => positive i (sSub h)) (pairwise.mono sSub)
      let M := ∏ i ∈ s, m i
      let : NeZero M := ⟨(Finset.prod_pos (fun i h => positive i (sSub h))).ne'⟩
      let : NeZero (m j) := ⟨(positive j (Finset.mem_insert_self j s)).ne'⟩
      have co : M.Coprime (m j) := Nat.coprime_prod_left_iff.mpr (fun i hi =>
        pairwise (sSub hi) (Finset.mem_insert_self j s) (fun eq => hj (eq ▸ hi)))
      obtain ⟨x₀, hx⟩ := twoCongruencesByBezout M (m j) co t (a j)
      refine ⟨x₀, fun x => ?_⟩
      rw [Finset.prod_insert hj, mul_comm (m j), ← hx x, ← ht x]
      constructor
      · intro all
        exact ⟨fun i hi => all i (sSub hi), all j (Finset.mem_insert_self j s)⟩
      · rintro ⟨earlier, last⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact last
        · exact earlier i hi

def eulerRemainderIdempotent [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (i : ι) : ℕ :=
  (∏ j ∈ s.erase i, m j) ^ (m i).totient

theorem eulerRemainderIdempotent_same [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    (pairwise : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) {i : ι} (hi : i ∈ s) :
    (eulerRemainderIdempotent s m i : ZMod (m i)) = 1 := by
  let z := ∏ j ∈ s.erase i, m j
  have co : z.Coprime (m i) := Nat.coprime_prod_left_iff.mpr (fun j hj =>
    pairwise (Finset.mem_of_mem_erase hj) hi (Finset.ne_of_mem_erase hj))
  have equality := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime z co))
  change ((z ^ (m i).totient : ℕ) : ZMod (m i)) = 1
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, Nat.cast_pow] using equality

theorem eulerRemainderIdempotent_other [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    {i j : ι} (mPos : 0 < m i) (hj : j ∈ s) (ne : j ≠ i) :
    (eulerRemainderIdempotent s m i : ZMod (m j)) = 0 := by
  have d : m j ∣ ∏ t ∈ s.erase i, m t := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne, hj⟩)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [eulerRemainderIdempotent, Nat.cast_pow, zero, zero_pow (Nat.totient_pos.mpr mPos).ne']

-- crt-congruences.proof-euler-idempotents
theorem finiteCongruencesByEulerExplicit [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (a : ι → ℤ)
    (positive : ∀ i ∈ s, 0 < m i) (pairwise : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) :
    simultaneousResidueClass s m a (∑ i ∈ s, a i * (eulerRemainderIdempotent s m i : ℤ)) := by
  intro i hi
  rw [Int.cast_sum]
  have equal := Finset.sum_eq_single i (s := s)
    (f := fun j => ((a j * (eulerRemainderIdempotent s m j : ℤ) : ℤ) : ZMod (m i))) (by
      intro j hj ne
      rw [Int.cast_mul, Int.cast_natCast, eulerRemainderIdempotent_other s m (positive j hj) hi ne.symm,
        mul_zero]) (fun h => (h hi).elim)
  rw [equal, Int.cast_mul, Int.cast_natCast, eulerRemainderIdempotent_same s m pairwise hi, mul_one]

theorem finiteCongruencesCongruentByPairwiseDivisibility (s : Finset ι) (m : ι → ℕ)
    (pairwise : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) (a : ι → ℤ)
    (t : ℤ) (solves : simultaneousResidueClass s m a t) (x : ℤ) :
    simultaneousResidueClass s m a x ↔
      (x : ZMod (∏ i ∈ s, m i)) = (t : ZMod (∏ i ∈ s, m i)) := by
  constructor
  · intro hx
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj ne
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact pairwise hi hj ne)
    · intro i hi
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ((hx i hi).trans (solves i hi).symm)
  · intro eq i hi
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
    have divides : (m i : ℤ) ∣ ((∏ j ∈ s, m j : ℕ) : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem m hi
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (divides.trans d)).trans (solves i hi)

theorem finiteCongruencesByEuler [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (a : ι → ℤ)
    (positive : ∀ i ∈ s, 0 < m i) (pairwise : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) :
    ∀ x : ℤ, simultaneousResidueClass s m a x ↔
      (x : ZMod (∏ i ∈ s, m i)) =
      ((∑ i ∈ s, a i * (eulerRemainderIdempotent s m i : ℤ) : ℤ) : ZMod (∏ i ∈ s, m i)) :=
  finiteCongruencesCongruentByPairwiseDivisibility s m pairwise a _
    (finiteCongruencesByEulerExplicit s m a positive pairwise)

end

end

section

open Subgroup
open scoped BigOperators
open Arche.Lessons.Products.DirectProduct

section Bezout

variable {ι : Type*}

theorem finiteGcdAsIntegerLinearCombination (s : Finset ι) (d : ι → ℕ) :
    ∃ k : ι → ℤ, ((s.gcd d : ℕ) : ℤ) = ∑ i ∈ s, k i * (d i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
      obtain ⟨k, hk⟩ := ih
      let u := Int.gcdA (d j : ℤ) ((s.gcd d : ℕ) : ℤ)
      let v := Int.gcdB (d j : ℤ) ((s.gcd d : ℕ) : ℤ)
      refine ⟨fun i => if i = j then u else v * k i, ?_⟩
      rw [Finset.gcd_insert, Finset.sum_insert hj]
      dsimp only
      rw [ite_eq_left rfl]
      change (((d j).gcd (s.gcd d) : ℕ) : ℤ) = _
      rw [← Int.gcd_natCast_natCast, Int.gcd_eq_gcd_ab]
      have sum : (∑ i ∈ s, (if i = j then u else v * k i) * (d i : ℤ)) =
          v * ∑ i ∈ s, k i * (d i : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have h : i ≠ j := fun eq => hj (eq ▸ hi)
        rw [ite_eq_right h, mul_assoc]
      rw [sum, ← hk]
      dsimp only [u, v]
      ring

def productOtherOrders [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (i : ι) : ℕ :=
  (Finset.univ.erase i).prod d

theorem productOtherOrdersMul [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (i : ι) :
    productOtherOrders d i * d i = ∏ j, d j :=
  Finset.prod_erase_mul _ d (Finset.mem_univ i)

theorem productOtherOrdersCoprime [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) (i : ι) :
    (productOtherOrders d i).Coprime (d i) :=
  Nat.coprime_prod_left_iff.mpr (fun _ hj => pairwise (Finset.ne_of_mem_erase hj))

theorem productOtherOrdersDvd [Fintype ι] [DecidableEq ι] (d : ι → ℕ) {i j : ι} (h : j ≠ i) :
    d j ∣ productOtherOrders d i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)

theorem productOtherOrdersGcdOne [Fintype ι] [DecidableEq ι] [Nonempty ι] (d : ι → ℕ)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) :
    Finset.univ.gcd (productOtherOrders d) = 1 := by
  classical
  by_contra failure
  obtain ⟨p, prime, h⟩ := Nat.exists_prime_and_dvd failure
  have every (i : ι) : p ∣ productOtherOrders d i := h.trans (Finset.gcd_dvd (Finset.mem_univ i))
  obtain ⟨i⟩ := ‹Nonempty ι›
  have divides : p ∣ ∏ j, d j := (every i).trans (productOtherOrdersMul d i ▸ dvd_mul_right _ _)
  have primeFactor (s : Finset ι) (h : p ∣ s.prod d) : ∃ j ∈ s, p ∣ d j := by
    induction s using Finset.induction_on with
    | empty => exact (prime.ne_one (Nat.dvd_one.mp (by simpa using h))).elim
    | @insert j s hj ih =>
        rw [Finset.prod_insert hj] at h
        rcases prime.dvd_mul.mp h with head | tail
        · exact ⟨j, Finset.mem_insert_self _ _, head⟩
        · obtain ⟨k, hk, kd⟩ := ih tail
          exact ⟨k, Finset.mem_insert_of_mem hk, kd⟩
  obtain ⟨j, _, hj⟩ := primeFactor Finset.univ divides
  have both := Nat.dvd_gcd (every j) hj
  rw [(productOtherOrdersCoprime d pairwise j).gcd_eq_one] at both
  exact prime.ne_one (Nat.dvd_one.mp both)

theorem bezoutCoefficientsForOtherOrders [Fintype ι] [DecidableEq ι] [Nonempty ι] (d : ι → ℕ)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) :
    ∃ k : ι → ℤ, ∑ i, k i * (productOtherOrders d i : ℤ) = 1 := by
  obtain ⟨k, hk⟩ := finiteGcdAsIntegerLinearCombination Finset.univ (productOtherOrders d)
  rw [productOtherOrdersGcdOne d pairwise, Int.natCast_one] at hk
  exact ⟨k, hk.symm⟩

end Bezout

section Splitting

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]

def generatorInCyclicSubgroup (a : G) : zpowers a := ⟨a, mem_zpowers a⟩

private theorem internalCyclicGenerator (a : G) (x : zpowers a) :
    x ∈ zpowers (generatorInCyclicSubgroup a) := by
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp x.property
  exact mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩

def cyclicSplitComponent (a : G) (d : ι → ℕ) (i : ι) : zpowers a :=
  generatorInCyclicSubgroup a ^ productOtherOrders d i

theorem cyclicSplitComponentOrder (a : G) (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    (order : orderOf a = ∏ i, d i) (i : ι) : orderOf (cyclicSplitComponent a d i) = d i := by
  have epos : 0 < productOtherOrders d i := Finset.prod_pos (fun j _ => positive j)
  have genOrder : orderOf (generatorInCyclicSubgroup a) = orderOf a :=
    (orderOf_injective (zpowers a).subtype Subtype.val_injective _).symm
  have divides : productOtherOrders d i ∣ orderOf (generatorInCyclicSubgroup a) := by
    rw [genOrder, order, ← productOtherOrdersMul d i]
    exact dvd_mul_right _ _
  rw [cyclicSplitComponent, orderOf_pow_of_dvd epos.ne' divides, genOrder, order,
    ← productOtherOrdersMul d i, Nat.mul_comm, Nat.mul_div_cancel _ epos]

private def integerPowerMonoidHom (b : G) : Multiplicative ℤ →* G :=
  exponentHom b

private def zmodPowerOnQuotient (n : ℕ) (b : G) (kill : b ^ n = 1) :
    (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) →+ Additive G := by
  let f : ℤ →+ Additive G := (integerPowerMonoidHom b).toAdditive
  have vanish : AddSubgroup.zmultiples (n : ℤ) ≤ f.ker := by
    intro x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change b ^ (k • (n : ℤ)) = 1
    rw [zsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast, kill, one_zpow]
  exact QuotientAddGroup.lift _ f vanish

private def zmodPowerHom (n : ℕ) (b : G) (kill : b ^ n = 1) : Multiplicative (ZMod n) →* G :=
  ((zmodPowerOnQuotient n b kill).comp
    (Int.quotientZMultiplesNatEquivZMod n).symm.toAddMonoidHom).toMultiplicative

private theorem zmodPowerHom_apply (n : ℕ) (b : G) (kill : b ^ n = 1) (j : ℤ) :
    zmodPowerHom n b kill (Multiplicative.ofAdd (j : ZMod n)) = b ^ j := by
  change Additive.toMul ((zmodPowerOnQuotient n b kill)
    ((Int.quotientZMultiplesNatEquivZMod n).symm (j : ZMod n))) = b ^ j
  have eq : (Int.quotientZMultiplesNatEquivZMod n).symm (j : ZMod n) = QuotientAddGroup.mk j := by
    apply (Int.quotientZMultiplesNatEquivZMod n).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [eq]
  rfl

private theorem productPowersAddExponents {C : Type*} [CommGroup C] (g : C) (k : ι → ℤ) :
    (∏ i, g ^ k i) = g ^ ∑ i, k i := by
  classical
  have same (s : Finset ι) : (∏ i ∈ s, g ^ k i) = g ^ ∑ i ∈ s, k i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  exact same Finset.univ

-- cyclic-coprime-splitting.proof-bezout-map, with the explicit map and its inverse.
theorem cyclicSplittingByBezoutMap [Nonempty ι] (a : G) (d : ι → ℕ)
    (positive : ∀ i, 0 < d i) (pairwise : Pairwise (fun i j => (d i).Coprime (d j)))
    (order : orderOf a = ∏ i, d i) :
    ∃ (k : ι → ℤ) (e : zpowers a ≃* (∀ i, zpowers (cyclicSplitComponent a d i))),
      (∑ i, k i * (productOtherOrders d i : ℤ)) = 1 ∧
      (∀ j : ℤ, ∀ i, ((e ((generatorInCyclicSubgroup a) ^ j) i : zpowers a) : G) =
        a ^ ((productOtherOrders d i : ℤ) * k i * j)) ∧
      ∀ x, e.symm x = (by
        let : CommGroup (zpowers a) := IsCyclic.commGroup
        exact ∏ i, (x i : zpowers a)) := by
  classical
  let C := zpowers a
  let : CommGroup C := IsCyclic.commGroup
  let g := generatorInCyclicSubgroup a
  let D := ∏ i, d i
  let A := fun i => zpowers (cyclicSplitComponent a d i)
  let a' : ∀ i, A i := fun i => ⟨cyclicSplitComponent a d i, mem_zpowers _⟩
  obtain ⟨k, bezout⟩ := bezoutCoefficientsForOtherOrders d pairwise
  let b : ∀ i, A i := fun i => a' i ^ k i
  have cardA (i : ι) : Nat.card (A i) = d i := by
    exact (Nat.card_zpowers _).trans (cyclicSplitComponentOrder a d positive order i)
  have cardC : Nat.card C = D := (Nat.card_zpowers _).trans order
  have cardQ : Nat.card (∀ i, A i) = D := by rw [Nat.card_pi]; exact Finset.prod_congr rfl fun i _ => cardA i
  have kill : b ^ D = 1 := by
    funext i
    change (a' i ^ k i) ^ D = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have zero : a' i ^ D = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard (a' i)).trans ((cardA i).symm ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
    rw [zero, one_zpow]
  let gen : Multiplicative (ZMod D) ≃* C := zmodMulEquivOfGenerator (internalCyclicGenerator a) cardC
  let φ : C →* (∀ i, A i) := (zmodPowerHom D b kill).comp gen.symm.toMonoidHom
  have φpow (j : ℤ) : φ (g ^ j) = b ^ j := by
    change zmodPowerHom D b kill (gen.symm (g ^ j)) = _
    rw [zmodMulEquivOfGenerator_symm_apply_zpow, zmodPowerHom_apply]
  let μ : (∀ i, A i) →* C := {
    toFun := fun x => ∏ i, (x i : C)
    map_one' := Finset.prod_const_one
    map_mul' := fun x y => Finset.prod_mul_distrib }
  have recovery (j : ℤ) : μ (φ (g ^ j)) = g ^ j := by
    rw [φpow]
    change (∏ i, (((a' i ^ k i) ^ j : A i) : C)) = g ^ j
    have factors : ∀ i, (((a' i ^ k i) ^ j : A i) : C) =
        g ^ (k i * (productOtherOrders d i : ℤ) * j) := by
      intro i
      rw [Subgroup.coe_zpow, Subgroup.coe_zpow]
      change ((g ^ productOtherOrders d i) ^ k i) ^ j = _
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]
      congr 1
      ring
    simp_rw [factors]
    rw [productPowersAddExponents, ← Finset.sum_mul, bezout, one_mul]
  have inverse (x : C) : μ (φ x) = x := by
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (internalCyclicGenerator a x)
    exact recovery j
  have inj := Function.LeftInverse.injective inverse
  have Dpos : 0 < D := Finset.prod_pos (fun i _ => positive i)
  let : Finite C := Nat.finite_of_card_ne_zero (cardC.symm ▸ Dpos.ne')
  let : Finite (∀ i, A i) := Nat.finite_of_card_ne_zero (cardQ.symm ▸ Dpos.ne')
  let : Fintype C := Fintype.ofFinite _
  let : Fintype (∀ i, A i) := Fintype.ofFinite _
  have onto := inj.surjective_of_finite (Fintype.equivOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using cardC.trans cardQ.symm))
  let e := MulEquiv.ofBijective φ ⟨inj, onto⟩
  refine ⟨k, e, bezout, ?_, ?_⟩
  · intro j i
    change ((φ (g ^ j) i : C) : G) = _
    rw [φpow]
    change (((a : G) ^ productOtherOrders d i) ^ k i) ^ j = _
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_assoc]
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact (inverse y).symm

end Splitting

end

section

open scoped BigOperators
open Arche.Lessons.Homomorphisms.AutOfCyclic

section

variable {ι : Type*} [Fintype ι]

def finiteReduction (d : ι → ℕ) : ZMod (∏ i, d i) →+ (∀ i, ZMod (d i)) where
  toFun x i := ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i)) x
  map_zero' := funext (fun _ => map_zero (ZMod.castHom _ _))
  map_add' _ _ := funext (fun _ => map_add (ZMod.castHom _ _) _ _)

theorem finiteReduction_onInt (d : ι → ℕ) (x : ℤ) (i : ι) :
    finiteReduction d (x : ZMod (∏ i, d i)) i = (x : ZMod (d i)) :=
  map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i))) x

theorem finiteReductionBijectiveByCongruenceClasses (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) : Function.Bijective (finiteReduction d) := by
  let D := ∏ i, d i
  have within : ((Finset.univ : Finset ι) : Set ι).Pairwise (fun i j => (d i).Coprime (d j)) :=
    fun _ _ _ _ h => pairwise h
  constructor
  · intro x y eq
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    have same : simultaneousResidueClass Finset.univ d (fun _ => b) a := by
      intro i _
      have h := congrFun eq i
      rwa [finiteReduction_onInt, finiteReduction_onInt] at h
    exact (finiteCongruencesCongruentByPairwiseDivisibility Finset.univ d within (fun _ => b) b
      (fun _ _ => rfl) a).mp same
  · intro y
    have each (i : ι) : ∃ t : ℤ, (t : ZMod (d i)) = y i := ZMod.intCast_surjective (y i)
    let a := fun i => Classical.choose (each i)
    obtain ⟨x, classes⟩ := finiteCongruencesByModulusInduction (Finset.univ : Finset ι) d a
      (fun i _ => positive i) within
    have solution := (classes x).mpr rfl
    refine ⟨(x : ZMod D), funext (fun i => ?_)⟩
    rw [finiteReduction_onInt]
    exact (solution i (Finset.mem_univ i)).trans (Classical.choose_spec (each i))

noncomputable def finiteReductionEquiv (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) :
    ZMod (∏ i, d i) ≃+ (∀ i, ZMod (d i)) :=
  AddEquiv.ofBijective (finiteReduction d) (finiteReductionBijectiveByCongruenceClasses d positive pairwise)

end

section

def twoModulusRingReduction (m n : ℕ) : ZMod (m * n) →+* ZMod m × ZMod n :=
  (ZMod.castHom (dvd_mul_right m n) (ZMod m)).prod (ZMod.castHom (dvd_mul_left n m) (ZMod n))

-- crt-units.proof-ring-isomorphism
noncomputable def crtRingIsoByExplicitCoprimeInverse (m n : ℕ) [NeZero m] [NeZero n] (co : m.Coprime n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n := by
  let u := Int.gcdA (m : ℤ) n
  let v := Int.gcdB (m : ℤ) n
  have identity : u * m + v * n = 1 := by
    have equality := Int.gcd_eq_gcd_ab (m : ℤ) n
    rw [Int.gcd_natCast_natCast, co.gcd_eq_one, Int.natCast_one] at equality
    simpa only [u, v, mul_comm] using equality.symm
  exact RingEquiv.ofBijective (twoModulusRingReduction m n) (crtByExplicitBezoutInverse m n u v identity).bijective

theorem crtInvertibilityExactlyCoordinatewise (m n : ℕ) [NeZero m] [NeZero n] (co : m.Coprime n)
    (x : ZMod (m * n)) :
    IsUnit x ↔ IsUnit ((twoModulusRingReduction m n x).1) ∧ IsUnit ((twoModulusRingReduction m n x).2) := by
  let e := crtRingIsoByExplicitCoprimeInverse m n co
  constructor
  · rintro ⟨unit, rfl⟩
    exact ⟨(unit.map (((RingHom.fst _ _).comp (twoModulusRingReduction m n)).toMonoidHom)).isUnit,
      (unit.map (((RingHom.snd _ _).comp (twoModulusRingReduction m n)).toMonoidHom)).isUnit⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have mul : e x * ((a⁻¹ : (ZMod m)ˣ).val, (b⁻¹ : (ZMod n)ˣ).val) = 1 := by
      change ((twoModulusRingReduction m n x).1, (twoModulusRingReduction m n x).2) * _ = 1
      rw [← ha, ← hb]
      exact Prod.ext (Units.mul_inv a) (Units.mul_inv b)
    let y := e.symm ((a⁻¹ : (ZMod m)ˣ).val, (b⁻¹ : (ZMod n)ˣ).val)
    have xy : x * y = 1 := by
      apply e.injective
      rw [map_mul, map_one, show e y = _ from e.apply_symm_apply _]
      exact mul
    exact ⟨⟨x, y, xy, ((mul_comm y x).trans xy)⟩, rfl⟩

noncomputable def crtUnitsByRingIso (m n : ℕ) [NeZero m] [NeZero n] (co : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (crtRingIsoByExplicitCoprimeInverse m n co).toMulEquiv).trans MulEquiv.prodUnits

theorem crtTotientMultipliesByUnitCount (m n : ℕ) [NeZero m] [NeZero n] (co : m.Coprime n) :
    (m * n).totient = m.totient * n.totient := by
  let : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have count := Nat.card_congr (crtUnitsByRingIso m n co).toEquiv
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient] at count

noncomputable def crtCyclicAutomorphismsByUnits (m n : ℕ) [NeZero m] [NeZero n] (co : m.Coprime n) :
    MulAut (Multiplicative (ZMod (m * n))) ≃*
      MulAut (Multiplicative (ZMod m)) × MulAut (Multiplicative (ZMod n)) := by
  let : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  exact (acLateUnitsToAut (m * n)).symm.trans
    ((crtUnitsByRingIso m n co).trans (MulEquiv.prodCongr (acLateUnitsToAut m) (acLateUnitsToAut n)))

end

end

section

open scoped BigOperators

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem distinctPrimePowersArePairwiseCoprime (p a : ι → ℕ) (primes : ∀ i, (p i).Prime)
    (distinct : Function.Injective p) : Pairwise (fun i j => (p i ^ a i).Coprime (p j ^ a j)) := by
  intro i j ne
  exact ((Nat.coprime_primes (primes i) (primes j)).mpr (fun eq => ne (distinct eq))).pow _ _

private theorem finiteReductionAtErasedProduct (d : ι → ℕ) {i j : ι} (ne : j ≠ i) :
    finiteReduction d (productOtherOrders d i : ZMod (∏ k, d k)) j = 0 := by
  have formula := finiteReduction_onInt d (productOtherOrders d i : ℤ) j
  simp only [Int.cast_natCast] at formula
  rw [formula]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (productOtherOrdersDvd d ne)

private theorem finiteReductionAtOwnProduct (d : ι → ℕ) (i : ι) :
    finiteReduction d (productOtherOrders d i : ZMod (∏ k, d k)) i =
      (productOtherOrders d i : ZMod (d i)) := by
  simpa only [Int.cast_natCast] using finiteReduction_onInt d (productOtherOrders d i : ℤ) i

private theorem ownResidueOfErasedProductGenerates (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) (i : ι) :
    AddSubgroup.zmultiples (productOtherOrders d i : ZMod (d i)) = ⊤ := by
  let : NeZero (d i) := ⟨(positive i).ne'⟩
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne _),
    (productOtherOrdersCoprime d pairwise i).symm.gcd_eq_one, Nat.div_one, Nat.card_zmod]

-- crt-prime-powers.proof-from-r-moduli: the reduction sends the factor to one coordinate.
theorem finiteReductionMapsPowerFactorOntoCoordinate (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) (i : ι) :
    (AddSubgroup.zmultiples (productOtherOrders d i : ZMod (∏ j, d j))).map (finiteReduction d) =
      (AddMonoidHom.single (f := fun j => ZMod (d j)) i).range := by
  rw [AddMonoidHom.map_zmultiples]
  let g : ∀ j, ZMod (d j) := finiteReduction d (productOtherOrders d i : ZMod (∏ j, d j))
  have own := finiteReductionAtOwnProduct d i
  have support : g = Pi.single i (productOtherOrders d i : ZMod (d i)) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact own
    · rw [Pi.single_eq_of_ne h]
      exact finiteReductionAtErasedProduct d h
  have generator := ownResidueOfErasedProductGenerates d positive pairwise i
  have image := congrArg (AddSubgroup.map (AddMonoidHom.single (f := fun j => ZMod (d j)) i)) generator
  rw [AddMonoidHom.map_zmultiples, AddSubgroup.map_top] at image
  change AddSubgroup.zmultiples g = _
  rw [support]
  simpa only [AddMonoidHom.single_apply] using image

private def multiplicativeReductionAt (d : ι → ℕ) (i : ι) :
    Multiplicative (ZMod (∏ j, d j)) →* Multiplicative (ZMod (d i)) :=
  ((ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i))).toAddMonoidHom).toMultiplicative

private theorem multiplicativeReductionAtOnPower (d : ι → ℕ) (i j : ι) (k : ℤ) :
    multiplicativeReductionAt d i ((Multiplicative.ofAdd
      (productOtherOrders d j : ZMod (∏ l, d l))) ^ k) =
        Multiplicative.ofAdd ((k * (productOtherOrders d j : ℤ) : ℤ) : ZMod (d i)) := by
  have h := map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i)))
    (k * (productOtherOrders d j : ℤ))
  change (ZMod.castHom (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (ZMod (d i))) (k • (productOtherOrders d j : ZMod (∏ l, d l))) = _
  rw [← Int.cast_natCast, ← Int.cast_mul_eq_zsmul_cast]
  exact h

private theorem restrictionToOwnPrimePowerInjective (d : ι → ℕ)
    (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) (i : ι) :
    Function.Injective ((multiplicativeReductionAt d i).comp
      (Subgroup.zpowers (Multiplicative.ofAdd (productOtherOrders d i : ZMod (∏ j, d j)))).subtype) := by
  let B := Subgroup.zpowers (Multiplicative.ofAdd (productOtherOrders d i : ZMod (∏ j, d j)))
  let f := (multiplicativeReductionAt d i).comp B.subtype
  apply f.ker_eq_bot_iff.mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  have red := MonoidHom.mem_ker.mp hx
  change multiplicativeReductionAt d i x.val = 1 at red
  rw [← hk, multiplicativeReductionAtOnPower] at red
  have di : (d i : ℤ) ∣ k * (productOtherOrders d i : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp red
  have co : IsCoprime (d i : ℤ) (productOtherOrders d i : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact
      (productOtherOrdersCoprime d pairwise i).symm.gcd_eq_one)
  have kd : (d i : ℤ) ∣ k := co.dvd_of_dvd_mul_right di
  have full : (↑(∏ j, d j) : ℤ) ∣ k * (productOtherOrders d i : ℤ) := by
    rw [← productOtherOrdersMul d i, Nat.cast_mul, mul_comm (productOtherOrders d i : ℤ)]
    exact Int.mul_dvd_mul kd (dvd_refl _)
  apply Subtype.ext
  rw [← hk]
  change k • (productOtherOrders d i : ZMod (∏ j, d j)) = 0
  rw [← Int.cast_natCast, ← Int.cast_mul_eq_zsmul_cast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr full

private theorem reductionKillsOtherFactor (d : ι → ℕ) {i j : ι} (ne : i ≠ j)
    (x : Subgroup.zpowers (Multiplicative.ofAdd (productOtherOrders d j : ZMod (∏ l, d l)))) :
    multiplicativeReductionAt d i x.val = 1 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  rw [← hk, multiplicativeReductionAtOnPower]
  change ((k * (productOtherOrders d j : ℤ) : ℤ) : ZMod (d i)) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact dvd_mul_of_dvd_right (by exact_mod_cast productOtherOrdersDvd d ne) _

-- crt-prime-powers.proof-split-inside, the beta maps and the comparison of projections.
theorem finiteReductionByInternalPowerFactors [Nonempty ι] (d : ι → ℕ)
    (positive : ∀ i, 0 < d i) (pairwise : Pairwise (fun i j => (d i).Coprime (d j))) :
    Function.Bijective (finiteReduction d) := by
  classical
  let D := ∏ j, d j
  let G := Multiplicative (ZMod D)
  let : NeZero D := ⟨(Finset.prod_pos (fun i _ => positive i)).ne'⟩
  let : Finite G := inferInstanceAs (Finite (ZMod D))
  let a : G := Multiplicative.ofAdd 1
  let C := Subgroup.zpowers a
  let A := fun i => Subgroup.zpowers (cyclicSplitComponent a d i)
  let B := fun i => Subgroup.zpowers (Multiplicative.ofAdd (productOtherOrders d i : ZMod D))
  have order : orderOf a = D := ZMod.addOrderOf_one _
  have all : C = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, order, show Nat.card G = Nat.card (ZMod D) from rfl, Nat.card_zmod]
  obtain ⟨k, e, _, _, inverse⟩ := cyclicSplittingByBezoutMap a d positive pairwise order
  let : CommGroup G := inferInstanceAs (CommGroup (Multiplicative (ZMod D)))
  let : CommGroup C := inferInstance
  let ambientIso : C ≃* G := (MulEquiv.subgroupCongr all).trans Subgroup.topEquiv
  have lifted (i : ι) : (A i).map C.subtype = B i := by
    rw [MonoidHom.map_zpowers]
    congr 1
    exact congrArg Multiplicative.ofAdd (nsmul_one (A := ZMod D) (productOtherOrders d i))
  let compat (i : ι) : A i ≃* B i :=
    (MonoidHom.ofInjective (f := C.subtype.comp (A i).subtype)
      (Subtype.val_injective.comp Subtype.val_injective)).trans
      (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp, (A i).range_subtype, lifted]))
  have cardB (i : ι) : Nat.card (B i) = d i :=
    (Nat.card_congr (compat i).symm.toEquiv).trans
      ((Nat.card_zpowers _).trans (cyclicSplitComponentOrder a d positive order i))
  let beta (i : ι) : B i ≃* Multiplicative (ZMod (d i)) := by
    let f := (multiplicativeReductionAt d i).comp (B i).subtype
    have inj : Function.Injective f := restrictionToOwnPrimePowerInjective d pairwise i
    let : NeZero (d i) := ⟨(positive i).ne'⟩
    let : Fintype (B i) := Fintype.ofFinite _
    let : Fintype (Multiplicative (ZMod (d i))) := Fintype.ofFinite _
    have same : Nat.card (B i) = Nat.card (Multiplicative (ZMod (d i))) :=
      (cardB i).trans (Nat.card_zmod (d i)).symm
    exact MulEquiv.ofBijective f ⟨inj,
      inj.surjective_of_finite (Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using same))⟩
  let φ : G ≃* (∀ i, Multiplicative (ZMod (d i))) :=
    (ambientIso.symm.trans e).trans (MulEquiv.piCongrRight (fun i => (compat i).trans (beta i)))
  have exactReduction (x : ZMod D) (i : ι) :
      φ (Multiplicative.ofAdd x) i = Multiplicative.ofAdd (finiteReduction d x i) := by
    let z := ambientIso.symm (Multiplicative.ofAdd x)
    have unpack : (e.symm (e z) : C) = ∏ j, (e z j : C) := inverse (e z)
    rw [e.symm_apply_apply] at unpack
    have eq : (Multiplicative.ofAdd x : G) = ∏ j, ((compat j (e z j) : B j) : G) := by
      have image := congrArg ambientIso unpack
      rw [map_prod, ambientIso.apply_symm_apply] at image
      exact image
    have map := congrArg (multiplicativeReductionAt d i) eq
    rw [map_prod] at map
    have single : (∏ j, multiplicativeReductionAt d i (compat j (e z j) : G)) =
        multiplicativeReductionAt d i (compat i (e z i) : G) :=
      Finset.prod_eq_single i (fun j _ ne => reductionKillsOtherFactor d ne.symm _)
        (fun h => (h (Finset.mem_univ i)).elim)
    rw [single] at map
    exact map.symm
  constructor
  · intro x y eq
    apply Multiplicative.ofAdd.injective
    apply φ.injective
    funext i
    rw [exactReduction, exactReduction, eq]
  · intro x
    obtain ⟨y, eq⟩ := φ.surjective (fun i => Multiplicative.ofAdd (x i))
    refine ⟨y.toAdd, funext (fun i => ?_)⟩
    apply Multiplicative.ofAdd.injective
    exact (exactReduction y.toAdd i).symm.trans (congrFun eq i)

theorem primePowerReductionHasBothConstructions [Nonempty ι] (p a : ι → ℕ)
    (primes : ∀ i, (p i).Prime) (distinct : Function.Injective p) :
    Function.Bijective (finiteReduction (fun i => p i ^ a i)) ∧
      ∀ i, (AddSubgroup.zmultiples (productOtherOrders (fun i => p i ^ a i) i :
        ZMod (∏ j, p j ^ a j))).map (finiteReduction (fun i => p i ^ a i)) =
          (AddMonoidHom.single (f := fun j => ZMod (p j ^ a j)) i).range := by
  have co := distinctPrimePowersArePairwiseCoprime p a primes distinct
  have pos (i : ι) : 0 < p i ^ a i := pow_pos (primes i).pos _
  exact ⟨finiteReductionByInternalPowerFactors _ pos co, fun i => finiteReductionMapsPowerFactorOntoCoordinate _ pos co i⟩

end

end

section

section NamedOpeningAndCongruences

def crtNamedReduction (n a b : ℕ) (ha : a ∣ n) (hb : b ∣ n) :
    ZMod n →+* ZMod a × ZMod b :=
  (ZMod.castHom ha (ZMod a)).prod (ZMod.castHom hb (ZMod b))

abbrev crtOpeningSix := crtNamedReduction 6 2 3 (by decide) (by decide)
abbrev crtOpeningEight := crtNamedReduction 8 2 4 (by decide) (by decide)

theorem crtOpeningSixTable :
    List.ofFn (fun x : Fin 6 => crtOpeningSix (x.val : ZMod 6)) =
      [(0,0),(1,1),(0,2),(1,0),(0,1),(1,2)] := by decide

theorem crtOpeningEightTable :
    List.ofFn (fun x : Fin 8 => crtOpeningEight (x.val : ZMod 8)) =
      [(0,0),(1,1),(0,2),(1,3),(0,0),(1,1),(0,2),(1,3)] := by decide

theorem crtOpeningSixEachPairOnce :
    ∀ p : ZMod 2 × ZMod 3, ∃! x : ZMod 6, crtOpeningSix x = p := by
  have bijective : Function.Bijective crtOpeningSix :=
    ⟨by decide, by decide⟩
  intro p
  obtain ⟨x, hx⟩ := bijective.2 p
  exact ⟨x, hx, fun y hy => bijective.1 (hy.trans hx.symm)⟩

theorem crtOpeningEightPeriodAndImage :
    (∀ x : ZMod 8, crtOpeningEight (x+4) = crtOpeningEight x) ∧
    (∀ x : ZMod 8, crtOpeningEight x = (0,0) ↔ x=0 ∨ x=4) ∧
    (∀ p : ZMod 2 × ZMod 4, (∃ x : ZMod 8, crtOpeningEight x=p) ↔
      p.1.val = p.2.val % 2) ∧
    (∀ p : ZMod 2 × ZMod 4,
      (Finset.univ.filter fun x => crtOpeningEight x=p).card =
        if p.1.val = p.2.val % 2 then 2 else 0) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem crtOpeningSmallestPositivePeriods (x : ℤ) :
    ((2 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ↔ (6 : ℤ) ∣ x) ∧
    ((2 : ℤ) ∣ x ∧ (4 : ℤ) ∣ x ↔ (4 : ℤ) ∣ x) := by
  have six : (Int.lcm 2 3 : ℤ) = 6 := by decide
  have four : (Int.lcm 2 4 : ℤ) = 4 := by decide
  exact ⟨by simpa only [six] using (Int.coe_lcm_dvd_iff :
      (Int.lcm 2 3 : ℤ) ∣ x ↔ (2 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x).symm,
    by simpa only [four] using (Int.coe_lcm_dvd_iff :
      (Int.lcm 2 4 : ℤ) ∣ x ↔ (2 : ℤ) ∣ x ∧ (4 : ℤ) ∣ x).symm⟩

open Int in
private theorem crtCombineThree105 {x y : ℤ} :
    (x ≡ y [ZMOD 3]) ∧ (x ≡ y [ZMOD 5]) ∧ (x ≡ y [ZMOD 7]) ↔
      x ≡ y [ZMOD 105] := by
  have split₁ := Int.modEq_and_modEq_iff_modEq_mul (a := x) (b := y)
    (m := (3 : ℤ)) (n := (5 : ℤ)) (by decide)
  have split₂ := Int.modEq_and_modEq_iff_modEq_mul (a := x) (b := y)
    (m := (15 : ℤ)) (n := (7 : ℤ)) (by decide)
  rw [← and_assoc, split₁]
  exact split₂

theorem crtNamedHandIdempotents :
    [(35 : ℤ)%3, 70%3, 21%5, 15%7] = [2,1,1,1] ∧
    [(70%3, 70%5, 70%7), (21%3,21%5,21%7), (15%3,15%5,15%7)] =
      ([(1,0,0),(0,1,0),(0,0,1)] : List (ℤ × ℤ × ℤ)) ∧
    (2*70+3*21+2*15 : ℤ) = 233 ∧ Int.ModEq 105 233 23 ∧
    (23 : ℤ)=7*3+2 ∧ (23 : ℤ)=4*5+3 ∧ (23 : ℤ)=3*7+2 := by decide

theorem crtNamedHandSolution (x : ℤ) :
    (Int.ModEq 3 x 2 ∧ Int.ModEq 5 x 3 ∧ Int.ModEq 7 x 2) ↔ Int.ModEq 105 x 23 := by
  constructor
  · rintro ⟨h3, h5, h7⟩
    exact crtCombineThree105.mp ⟨h3.trans (by decide), h5.trans (by decide),
      h7.trans (by decide)⟩
  · intro h
    obtain ⟨h3, h5, h7⟩ := crtCombineThree105.mpr h
    exact ⟨h3.trans (by decide), h5.trans (by decide), h7.trans (by decide)⟩

theorem crtNamedEulerIdempotents :
    (Nat.totient 3=2 ∧ Nat.totient 5=4 ∧ Nat.totient 7=6) ∧
    ((35 : ℤ)^2=1225 ∧ Int.ModEq 105 (35^2) 70) ∧
    ((21 : ℤ)^2=441 ∧ Int.ModEq 105 (21^2) 21 ∧ Int.ModEq 105 (21^4) 21) ∧
    ((15 : ℤ)^2=225 ∧ Int.ModEq 105 (15^2) 15 ∧ Int.ModEq 105 (15^6) 15) := by decide

theorem crtNamedIdempotentsAreUnique (x : ℤ) :
    ((Int.ModEq 3 x 1 ∧ Int.ModEq 5 x 0 ∧ Int.ModEq 7 x 0) ↔ Int.ModEq 105 x 70) ∧
    ((Int.ModEq 3 x 0 ∧ Int.ModEq 5 x 1 ∧ Int.ModEq 7 x 0) ↔ Int.ModEq 105 x 21) ∧
    ((Int.ModEq 3 x 0 ∧ Int.ModEq 5 x 0 ∧ Int.ModEq 7 x 1) ↔ Int.ModEq 105 x 15) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    constructor
    · rintro ⟨h3, h5, h7⟩
      exact crtCombineThree105.mp ⟨h3.trans (by decide), h5.trans (by decide),
        h7.trans (by decide)⟩
    · intro h
      obtain ⟨h3, h5, h7⟩ := crtCombineThree105.mpr h
      exact ⟨h3.trans (by decide), h5.trans (by decide), h7.trans (by decide)⟩

theorem crtNamedImpossibleParitySystem :
    ¬ ∃ x : ℤ, Int.ModEq 4 x 1 ∧ Int.ModEq 6 x 2 := by
  rintro ⟨x, h4, h6⟩
  have odd : Int.ModEq 2 x 1 := h4.of_dvd (by decide)
  have even : Int.ModEq 2 x 2 := h6.of_dvd (by decide)
  exact (by decide : ¬ Int.ModEq 2 1 2) (odd.symm.trans even)

theorem crtNamedCompatibleParitySystem (x : ℤ) :
    Int.ModEq 4 x 1 ∧ Int.ModEq 6 x 3 ↔ Int.ModEq 12 x 9 := by
  have lcm : (Int.lcm 4 6 : ℤ) = 12 := by decide
  constructor
  · rintro ⟨h4,h6⟩
    have both := Int.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨h4.trans (by decide : Int.ModEq 4 1 9), h6.trans (by decide : Int.ModEq 6 3 9)⟩
    simpa only [lcm] using both
  · intro h
    have both := Int.modEq_and_modEq_iff_modEq_lcm.mpr
      (show Int.ModEq (Int.lcm 4 6) x 9 by simpa only [lcm] using h)
    exact ⟨both.1.trans (by decide : Int.ModEq 4 9 1),
      both.2.trans (by decide : Int.ModEq 6 9 3)⟩

end NamedOpeningAndCongruences

end

section

section NamedUnitExamples

open Arche.Lessons.Homomorphisms.AutOfCyclic

abbrev CrtNamedC (n : ℕ) := Multiplicative (ZMod n)

private noncomputable def crtNamedCyclicReduction {m n : ℕ} (h : m.Coprime n) :
    CrtNamedC (m*n) ≃* CrtNamedC m × CrtNamedC n :=
  ((ZMod.chineseRemainder h).toAddEquiv.toMultiplicative).trans
    (MulEquiv.prodMultiplicative _ _)

def crtNamedUnitReduction {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private noncomputable def crtNamedUnitRowEquiv {n m g : ℕ} (row : NamedCyclicUnitRow n m g) :
    (ZMod n)ˣ ≃* CrtNamedC m := row.isomorphism.some.symm

private theorem crtNamedUnitRows :
    NamedCyclicUnitRow 1 1 1 ∧ NamedCyclicUnitRow 2 1 1 ∧ NamedCyclicUnitRow 3 2 2 ∧
    NamedCyclicUnitRow 4 2 3 ∧ NamedCyclicUnitRow 5 4 2 ∧ NamedCyclicUnitRow 6 2 5 ∧
    NamedCyclicUnitRow 7 6 3 ∧ NamedCyclicUnitRow 9 6 2 := by
  rcases autOfCyclicNamedUnitsTableCyclic with ⟨c1,c2,c3,c4,c5,c6,c7,c9,_⟩
  exact ⟨c1,c2,c3,c4,c5,c6,c7,c9⟩

private noncomputable def crtUnitsTwo := crtNamedUnitRowEquiv crtNamedUnitRows.2.1
private noncomputable def crtUnitsThree := crtNamedUnitRowEquiv crtNamedUnitRows.2.2.1
private noncomputable def crtUnitsFour := crtNamedUnitRowEquiv crtNamedUnitRows.2.2.2.1
private noncomputable def crtUnitsFive := crtNamedUnitRowEquiv crtNamedUnitRows.2.2.2.2.1
private noncomputable def crtUnitsSeven := crtNamedUnitRowEquiv crtNamedUnitRows.2.2.2.2.2.2.1
private noncomputable def crtUnitsNine := crtNamedUnitRowEquiv crtNamedUnitRows.2.2.2.2.2.2.2

noncomputable def crtNamedUnits15 : (ZMod 15)ˣ ≃* CrtNamedC 2 × CrtNamedC 4 :=
  (crtNamedUnitReduction (m:=3) (n:=5) (by decide)).trans
    (MulEquiv.prodCongr crtUnitsThree crtUnitsFive)

noncomputable def crtNamedUnits21 : (ZMod 21)ˣ ≃* CrtNamedC 2 × CrtNamedC 6 :=
  (crtNamedUnitReduction (m:=3) (n:=7) (by decide)).trans
    (MulEquiv.prodCongr crtUnitsThree crtUnitsSeven)

theorem crtUnitExamplesDisplayedPowers :
    List.ofFn (fun j : Fin 4 => (2 : ZMod 5)^(j.val+1)) = [2,4,3,1] ∧
    List.ofFn (fun j : Fin 6 => (3 : ZMod 7)^(j.val+1)) = [3,2,6,4,5,1] ∧
    List.ofFn (fun j : Fin 6 => (2 : ZMod 9)^(j.val+1)) = [2,4,8,7,5,1] := by decide

private theorem crtNamedOrderCyclicOne (n : ℕ) [NeZero n] :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n :=
  (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one n)

private theorem crtNamedCyclicPower {n k : ℕ} [NeZero n] (h : n ∣ k) (x : CrtNamedC n) :
    x^k = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp <| (orderOf_dvd_natCard x).trans <|
    (show Nat.card (CrtNamedC n) ∣ k from (Nat.card_zmod n).symm ▸ h)

private theorem crtNamedNotCyclicOfSmallExponent {G : Type*} [Group G] {k : ℕ}
    (hk : ∀ x : G, x^k=1) (large : ¬ Nat.card G ∣ k) : ¬ IsCyclic G := by
  intro h
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  exact large ((orderOf_eq_card_of_zpowers_eq_top hg) ▸ orderOf_dvd_iff_pow_eq_one.mpr (hk g))

private theorem crtNamedNotCyclicPair {n m k : ℕ} [NeZero n] [NeZero m]
    (hn : n ∣ k) (hm : m ∣ k) (h : ¬ n*m ∣ k) :
    ¬ IsCyclic (CrtNamedC n × CrtNamedC m) := by
  apply crtNamedNotCyclicOfSmallExponent (k:=k)
  · intro x
    exact Prod.ext (crtNamedCyclicPower hn x.1) (crtNamedCyclicPower hm x.2)
  · rwa [Nat.card_prod, show Nat.card (CrtNamedC n)=n from Nat.card_zmod n,
      show Nat.card (CrtNamedC m)=m from Nat.card_zmod m]

private theorem crtNamedMaxOrder {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m) :
    (∀ x : CrtNamedC n × CrtNamedC m, orderOf x ≤ m) ∧
      ∃ x : CrtNamedC n × CrtNamedC m, orderOf x = m := by
  refine ⟨fun x => Nat.le_of_dvd (NeZero.pos m) (orderOf_dvd_iff_pow_eq_one.mpr
      (Prod.ext (crtNamedCyclicPower hnm x.1) (crtNamedCyclicPower dvd_rfl x.2))), ?_⟩
  let g : CrtNamedC n × CrtNamedC m := (1, Multiplicative.ofAdd 1)
  have hg : orderOf g = m := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_iff_pow_eq_one.mpr
        (Prod.ext (one_pow _) (crtNamedCyclicPower dvd_rfl g.2))
    · have h := orderOf_map_dvd (MonoidHom.snd (CrtNamedC n) (CrtNamedC m)) g
      change orderOf (Multiplicative.ofAdd (1 : ZMod m)) ∣ orderOf g at h
      rwa [crtNamedOrderCyclicOne] at h
  exact ⟨g, hg⟩

theorem crtNamedUnitsMaximaAndNoncyclic :
    (¬ IsCyclic (ZMod 15)ˣ ∧ Nat.card (ZMod 15)ˣ=8 ∧
      (∀ x : (ZMod 15)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 15)ˣ, orderOf x=4) ∧
    (¬ IsCyclic (ZMod 21)ˣ ∧ Nat.card (ZMod 21)ˣ=12 ∧
      (∀ x : (ZMod 21)ˣ, orderOf x ≤ 6) ∧ ∃ x : (ZMod 21)ˣ, orderOf x=6) := by
  have transport {G : Type} [Group G] {n m : ℕ} [NeZero n] [NeZero m]
      (e : G ≃* CrtNamedC n × CrtNamedC m) (h : n ∣ m) (neq : ¬ n*m ∣ m) :
      ¬ IsCyclic G ∧ Nat.card G=n*m ∧
        (∀ x : G, orderOf x ≤ m) ∧ ∃ x : G, orderOf x=m := by
    obtain ⟨upper, g, hg⟩ := crtNamedMaxOrder h
    refine ⟨fun cyc => crtNamedNotCyclicPair h dvd_rfl neq (e.isCyclic.mp cyc),
      (Nat.card_congr e.toEquiv).trans ?_,
      fun x => (e.orderOf_eq x) ▸ upper (e x), e.symm g, (e.symm.orderOf_eq g).trans hg⟩
    exact (Nat.card_prod _ _).trans (congrArg₂ (·*·) (Nat.card_zmod n) (Nat.card_zmod m))
  exact ⟨transport (G:=(ZMod 15)ˣ) (n:=2) (m:=4) crtNamedUnits15 (by decide) (by decide),
    transport (G:=(ZMod 21)ˣ) (n:=2) (m:=6) crtNamedUnits21 (by decide) (by decide)⟩

private def crtNamedTwoUnit25 : (ZMod 25)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

theorem crtNamedUnit25OrderByDivisors :
    (crtNamedTwoUnit25.val=2) ∧ (Nat.card (ZMod 25)ˣ=20) ∧
    ((crtNamedTwoUnit25^4).val=16) ∧ ((crtNamedTwoUnit25^10).val=24) ∧
    orderOf crtNamedTwoUnit25=20 := by
  have card : Nat.card (ZMod 25)ˣ=20 := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  refine ⟨rfl, card, by decide, by decide, ?_⟩
  have d : orderOf crtNamedTwoUnit25 ∣ 20 := card ▸ orderOf_dvd_natCard crtNamedTwoUnit25
  have four : ¬ orderOf crtNamedTwoUnit25 ∣ 4 :=
    fun h => (by decide : crtNamedTwoUnit25^4 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
  have ten : ¬ orderOf crtNamedTwoUnit25 ∣ 10 :=
    fun h => (by decide : crtNamedTwoUnit25^10 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
  have candidates :
      ∀ a : Fin 21, a.val ∣ 20 → ¬ a.val ∣ 4 → ¬ a.val ∣ 10 → a.val=20 := by decide
  exact candidates ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d four ten

private noncomputable def crtUnits25 : (ZMod 25)ˣ ≃* CrtNamedC 20 := by
  obtain ⟨_, card, _, _, order⟩ := crtNamedUnit25OrderByDivisors
  have gen : Subgroup.zpowers crtNamedTwoUnit25=⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, card, order]
  exact (zmodMulEquivOfGenerator (fun x => gen.symm ▸ Subgroup.mem_top x) card).symm

noncomputable def crtExercise13Units21 : (ZMod 21)ˣ ≃* CrtNamedC 2 × CrtNamedC 2 × CrtNamedC 3 :=
  crtNamedUnits21.trans (MulEquiv.prodCongr (MulEquiv.refl _) (crtNamedCyclicReduction (m:=2) (n:=3) (by decide)))

noncomputable def crtExercise13Units35 : (ZMod 35)ˣ ≃* CrtNamedC 2 × CrtNamedC 4 × CrtNamedC 3 :=
  let e := (crtNamedUnitReduction (m:=5) (n:=7) (by decide)).trans
    (MulEquiv.prodCongr crtUnitsFive (crtUnitsSeven.trans (crtNamedCyclicReduction (m:=2) (n:=3) (by decide))))
  e.trans ((MulEquiv.prodAssoc.symm.trans
    ((MulEquiv.prodCongr MulEquiv.prodComm (MulEquiv.refl _)))).trans
    MulEquiv.prodAssoc)

noncomputable def crtExercise13Units45 : (ZMod 45)ˣ ≃* CrtNamedC 2 × CrtNamedC 4 × CrtNamedC 3 :=
  let e := (crtNamedUnitReduction (m:=9) (n:=5) (by decide)).trans
    (MulEquiv.prodCongr (crtUnitsNine.trans (crtNamedCyclicReduction (m:=2) (n:=3) (by decide))) crtUnitsFive)
  e.trans (MulEquiv.prodAssoc.trans
    (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodComm))

private noncomputable def crtExercise13Units50C20 : (ZMod 50)ˣ ≃* CrtNamedC 20 :=
  ((crtNamedUnitReduction (m:=2) (n:=25) (by decide)).trans
    (MulEquiv.prodCongr crtUnitsTwo crtUnits25)).trans MulEquiv.uniqueProd

noncomputable def crtExercise13Units50 : (ZMod 50)ˣ ≃* CrtNamedC 4 × CrtNamedC 5 :=
  crtExercise13Units50C20.trans (crtNamedCyclicReduction (m:=4) (n:=5) (by decide))

noncomputable def crtExercise13Units60 : (ZMod 60)ˣ ≃* CrtNamedC 2 × CrtNamedC 2 × CrtNamedC 4 :=
  ((crtNamedUnitReduction (m:=4) (n:=15) (by decide)).trans
    (MulEquiv.prodCongr crtUnitsFour crtNamedUnits15))

private theorem crtNamedNotCyclicTriple {n m l k : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hn : n ∣ k) (hm : m ∣ k) (hl : l ∣ k) (h : ¬ n*(m*l) ∣ k) :
    ¬ IsCyclic (CrtNamedC n × CrtNamedC m × CrtNamedC l) := by
  apply crtNamedNotCyclicOfSmallExponent (k:=k)
  · intro x
    exact Prod.ext (crtNamedCyclicPower hn x.1)
      (Prod.ext (crtNamedCyclicPower hm x.2.1) (crtNamedCyclicPower hl x.2.2))
  · rwa [Nat.card_prod, Nat.card_prod, show Nat.card (CrtNamedC n)=n from Nat.card_zmod n,
      show Nat.card (CrtNamedC m)=m from Nat.card_zmod m,
      show Nat.card (CrtNamedC l)=l from Nat.card_zmod l]

theorem crtExercise13OnlyUnits50Cyclic :
    ¬ IsCyclic (ZMod 21)ˣ ∧ ¬ IsCyclic (ZMod 35)ˣ ∧ ¬ IsCyclic (ZMod 45)ˣ ∧
      IsCyclic (ZMod 50)ˣ ∧ ¬ IsCyclic (ZMod 60)ˣ := by
  have c21 := crtNamedNotCyclicTriple (n:=2) (m:=2) (l:=3) (k:=6)
    (by decide) (by decide) (by decide) (by decide)
  have c35 := crtNamedNotCyclicTriple (n:=2) (m:=4) (l:=3) (k:=12)
    (by decide) (by decide) (by decide) (by decide)
  have c60 := crtNamedNotCyclicTriple (n:=2) (m:=2) (l:=4) (k:=4)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun h => c21 (crtExercise13Units21.isCyclic.mp h),
    fun h => c35 (crtExercise13Units35.isCyclic.mp h),
    fun h => c35 (crtExercise13Units45.isCyclic.mp h),
    crtExercise13Units50C20.isCyclic.mpr inferInstance,
    fun h => c60 (crtExercise13Units60.isCyclic.mp h)⟩

end NamedUnitExamples

end

section

section NamedProductExamples

open Arche.Lessons.Products.DirectProduct (orderByKillingBoth)

theorem crtFourPairwiseCoprimeGenerator :
    Set.Pairwise ({2,9,13,35} : Set ℕ) Nat.Coprime ∧
    Nat.card (CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 13 × CrtNamedC 35)=8190 ∧
    orderOf ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1,
      Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) :
      CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 13 × CrtNamedC 35)=8190 ∧
    IsCyclic (CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 13 × CrtNamedC 35) := by
  have coprime : Set.Pairwise ({2,9,13,35} : Set ℕ) Nat.Coprime := by
    intro a ha b hb different
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      first | contradiction | decide
  have card : Nat.card (CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 13 × CrtNamedC 35)=8190 := by
    simp only [Nat.card_prod]
    change Nat.card (ZMod 2) * (Nat.card (ZMod 9) * (Nat.card (ZMod 13) * Nat.card (ZMod 35))) = _
    simp only [Nat.card_zmod]
  let g : CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 13 × CrtNamedC 35 :=
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have hg : orderOf g=8190 := by
    dsimp only [g]
    simp only [orderByKillingBoth, crtNamedOrderCyclicOne]
    decide
  exact ⟨coprime,card,hg,isCyclic_of_orderOf_eq_card g (hg.trans card.symm)⟩

theorem crtFourSharedPrimesAndExponent :
    Nat.gcd 2 14=2 ∧ Nat.gcd 14 35=7 ∧
    Nat.card (CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 14 × CrtNamedC 35)=8820 ∧
    (∀ x : CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 14 × CrtNamedC 35, orderOf x ∣ 630) ∧
    ¬ IsCyclic (CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 14 × CrtNamedC 35) := by
  have card : Nat.card (CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 14 × CrtNamedC 35)=8820 := by
    simp only [Nat.card_prod]
    change Nat.card (ZMod 2) * (Nat.card (ZMod 9) * (Nat.card (ZMod 14) * Nat.card (ZMod 35))) = _
    simp only [Nat.card_zmod]
  have killed : ∀ x : CrtNamedC 2 × CrtNamedC 9 × CrtNamedC 14 × CrtNamedC 35, x^630=1 :=
    fun x => Prod.ext (crtNamedCyclicPower (by decide : 2 ∣ 630) x.1)
      (Prod.ext (crtNamedCyclicPower (by decide : 9 ∣ 630) x.2.1)
        (Prod.ext (crtNamedCyclicPower (by decide : 14 ∣ 630) x.2.2.1)
          (crtNamedCyclicPower (by decide : 35 ∣ 630) x.2.2.2)))
  exact ⟨by decide, by decide,card,fun x => orderOf_dvd_iff_pow_eq_one.mpr (killed x),
    crtNamedNotCyclicOfSmallExponent killed (by rw [card]; decide)⟩

private abbrev CrtNamed46 := ZMod 4 × ZMod 6
private def crtNamedU : CrtNamed46 := (0,3)
private def crtNamedV : CrtNamed46 := (1,2)

theorem crtNamedOrdersOfUAndV : addOrderOf crtNamedU=2 ∧ addOrderOf crtNamedV=12 := by
  have vSecond : addOrderOf (2 : ZMod 6)=3 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (n:=3)
    · decide
    · intro p prime dvd
      have ep : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd |>.resolve_left prime.ne_one
      subst p
      decide
  have uSecond : addOrderOf (3 : ZMod 6)=2 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (n:=2)
    · decide
    · intro p prime dvd
      have ep : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dvd |>.resolve_left prime.ne_one
      subst p
      decide
  constructor
  · have eq := orderByKillingBoth (Multiplicative.ofAdd (0 : ZMod 4))
      (Multiplicative.ofAdd (3 : ZMod 6))
    change addOrderOf crtNamedU = Nat.lcm _ _ at eq
    simpa [orderOf_ofAdd_eq_addOrderOf, uSecond] using eq
  · have eq := orderByKillingBoth (Multiplicative.ofAdd (1 : ZMod 4))
      (Multiplicative.ofAdd (2 : ZMod 6))
    change addOrderOf crtNamedV = Nat.lcm _ _ at eq
    simpa [orderOf_ofAdd_eq_addOrderOf, vSecond, ZMod.addOrderOf_one,
      show Nat.lcm 4 3=12 by decide] using eq

private def crtNamedParity46 : CrtNamed46 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)

private theorem crtNamedVParity (x : CrtNamed46) (hx : x ∈ AddSubgroup.zmultiples crtNamedV) :
    crtNamedParity46 x = 0 := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  rw [map_zsmul, show crtNamedParity46 crtNamedV = 0 by decide, zsmul_zero]

private theorem crtNamedUMultiples (x : CrtNamed46) (hx : x ∈ AddSubgroup.zmultiples crtNamedU) :
    x=0 ∨ x=crtNamedU := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have kill : (2 : ℤ) • crtNamedU = 0 := by decide
  have reduce : k • crtNamedU = (k % 2) • crtNamedU := by
    calc
      k • crtNamedU = (k % 2 + 2 * (k / 2)) • crtNamedU :=
        congrArg (· • crtNamedU) ((show k % 2 + 2 * (k / 2) = k by omega)).symm
      _ = (k % 2) • crtNamedU := by
        have multiple : (2 * (k / 2)) • crtNamedU = 0 := by
          rw [mul_zsmul', kill, zsmul_zero]
        rw [add_zsmul, multiple, add_zero]
  rw [reduce]
  have small : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases small with small|small
  · exact Or.inl (small ▸ zero_zsmul _)
  · exact Or.inr (small ▸ one_zsmul _)

theorem crtNamedIntersectionOfUAndV :
    AddSubgroup.zmultiples crtNamedU ⊓ AddSubgroup.zmultiples crtNamedV = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  rcases crtNamedUMultiples x hx.1 with h|h
  · exact AddSubgroup.mem_bot.mpr h
  · have even := crtNamedVParity x hx.2
    exact False.elim ((by decide : crtNamedParity46 crtNamedU ≠ 0) (h ▸ even))

private def crtNamedResidueScalar {A : Type*} [AddCommGroup A] {n : ℕ} [NeZero n]
    (a : A) (kill : n • a=0) : ZMod n →+ A where
  toFun x := x.val • a
  map_zero' := by simp
  map_add' x y := by
    change (x+y).val • a = x.val • a + y.val • a
    rw [ZMod.val_add, ← add_nsmul]
    conv_rhs => rw [← Nat.mod_add_div (x.val+y.val) n]
    rw [add_nsmul, Nat.mul_comm n, mul_nsmul', kill, nsmul_zero, add_zero]

private theorem crtNamedResidueScalarInjective {A : Type*} [AddCommGroup A]
    {n : ℕ} [NeZero n] {a : A} (order : addOrderOf a=n) (x : ZMod n) (h : x.val • a = 0) : x=0 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [order] at dvd
  exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt dvd x.val_lt)

noncomputable def crtNamedFourSixFromGenerators : ZMod 2 × ZMod 12 ≃+ CrtNamed46 := by
  let fu := crtNamedResidueScalar crtNamedU
    (show (2 : ℕ) • crtNamedU=0 by decide)
  let fv := crtNamedResidueScalar crtNamedV
    (show (12 : ℕ) • crtNamedV=0 by decide)
  let f := fu.coprod fv
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p hp
    change p.1.val • crtNamedU + p.2.val • crtNamedV = 0 at hp
    have e : p.1.val • crtNamedU = -(p.2.val • crtNamedV) := eq_neg_of_add_eq_zero_left hp
    have hu : p.1.val • crtNamedU ∈ AddSubgroup.zmultiples crtNamedU :=
      (AddSubgroup.zmultiples crtNamedU).nsmul_mem (AddSubgroup.mem_zmultiples _) _
    have hv : p.2.val • crtNamedV ∈ AddSubgroup.zmultiples crtNamedV :=
      (AddSubgroup.zmultiples crtNamedV).nsmul_mem (AddSubgroup.mem_zmultiples _) _
    have both : p.1.val • crtNamedU ∈
        AddSubgroup.zmultiples crtNamedU ⊓ AddSubgroup.zmultiples crtNamedV :=
      ⟨hu,e.symm ▸ (AddSubgroup.zmultiples crtNamedV).neg_mem hv⟩
    rw [crtNamedIntersectionOfUAndV, AddSubgroup.mem_bot] at both
    have second : p.2.val • crtNamedV = 0 := by simpa only [both, zero_add] using hp
    exact Prod.ext (crtNamedResidueScalarInjective crtNamedOrdersOfUAndV.1 _ both)
      (crtNamedResidueScalarInjective crtNamedOrdersOfUAndV.2 _ second)
  have equal : Nat.card (ZMod 2 × ZMod 12) = Nat.card CrtNamed46 := by
    simp only [Nat.card_prod, Nat.card_zmod, CrtNamed46]
  exact AddEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,equal⟩)

theorem crtNamedFourSixMapFormula (p : ZMod 2 × ZMod 12) :
    crtNamedFourSixFromGenerators p = p.1.val • crtNamedU + p.2.val • crtNamedV := rfl

theorem crtNamedCrtRegroupFourSix :
    Nonempty (ZMod 4 × ZMod 6 ≃+ (ZMod 4 × ZMod 3) × ZMod 2) :=
  ⟨(AddEquiv.prodCongr (AddEquiv.refl _) (ZMod.chineseRemainder (m:=2) (n:=3) (by decide)).toAddEquiv).trans
    ((AddEquiv.prodCongr (AddEquiv.refl _) AddEquiv.prodComm).trans AddEquiv.prodAssoc.symm)⟩

end NamedProductExamples

end

section

section NamedSubgroupsAndCounterexamples

open Arche.Lessons.Homomorphisms.AutOfCyclic
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev CrtNamedKlein := ZMod 2 × ZMod 2

theorem crtNamedSubgroupsOfTwoTimesThree (H : AddSubgroup (ZMod 2 × ZMod 3)) :
    H = (⊥ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 3)) ∨
    H = (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 3)) ∨
    H = (⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 3)) ∨
    H = (⊤ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 3)) := by
  let A := H.map (AddMonoidHom.fst _ _)
  let B := H.map (AddMonoidHom.snd _ _)
  have projectA : ∀ x : ZMod 2 × ZMod 3, 3 • x = (x.1,0) := by decide
  have projectB : ∀ x : ZMod 2 × ZMod 3, 4 • x = (0,x.2) := by decide
  have split : H = A.prod B := by
    ext x
    rw [AddSubgroup.mem_prod, AddSubgroup.mem_map, AddSubgroup.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
    · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
      have h := H.add_mem (H.nsmul_mem ha 3) (H.nsmul_mem hb 4)
      change a.1=x.1 at ea
      change b.2=x.2 at eb
      simpa only [projectA, projectB, ea, eb, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] using h
  let : Fact (Nat.Prime (Nat.card (ZMod 2))) := ⟨by rw [Nat.card_zmod]; decide⟩
  let : Fact (Nat.Prime (Nat.card (ZMod 3))) := ⟨by rw [Nat.card_zmod]; decide⟩
  rcases A.eq_bot_or_eq_top_of_prime_card with a|a <;>
    rcases B.eq_bot_or_eq_top_of_prime_card with b|b <;>
    rw [a,b] at split
  · exact Or.inl split
  · exact Or.inr (Or.inr (Or.inl split))
  · exact Or.inr (Or.inl split)
  · exact Or.inr (Or.inr (Or.inr split))

theorem crtNamedTwoTimesThreeSubgroupSizes :
    Nat.card ((⊥ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 3))) = 1 ∧
    Nat.card ((⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 3))) = 2 ∧
    Nat.card ((⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 3))) = 3 ∧
    Nat.card ((⊤ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 3))) = 6 := by
  have card {A B : Type} [AddGroup A] [AddGroup B] (H : AddSubgroup A) (K : AddSubgroup B) :
      Nat.card (H.prod K) = Nat.card H * Nat.card K :=
    (Nat.card_congr (AddSubgroup.prodEquiv H K).toEquiv).trans (Nat.card_prod _ _)
  simp [card]

def crtNamedKleinLine (a : CrtNamedKlein) : AddSubgroup CrtNamedKlein where
  carrier := {x | x=0 ∨ x=a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    change x=0 ∨ x=a at hx
    change y=0 ∨ y=a at hy
    change x+y=0 ∨ x+y=a
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy]
    · exact Or.inl (zero_add _)
    · exact Or.inr (zero_add _)
    · exact Or.inr (add_zero _)
    · exact Or.inl ((by decide : ∀ x : CrtNamedKlein, x+x=0) a)
  neg_mem' := by
    intro x hx
    change x=0 ∨ x=a at hx
    change -x=0 ∨ -x=a
    rcases hx with hx|hx <;> rw [hx]
    · exact Or.inl neg_zero
    · exact Or.inr ((by decide : ∀ x : CrtNamedKlein, -x=x) a)

private theorem crtNamedKleinList (x : CrtNamedKlein) :
    x=0 ∨ x=(1,0) ∨ x=(0,1) ∨ x=(1,1) :=
  (by decide : ∀ x : CrtNamedKlein, x=0 ∨ x=(1,0) ∨ x=(0,1) ∨ x=(1,1)) x

theorem crtNamedKleinSubgroups (H : AddSubgroup CrtNamedKlein) :
    H=⊥ ∨ H=⊤ ∨ H=crtNamedKleinLine (1,0) ∨ H=crtNamedKleinLine (0,1) ∨
      H=crtNamedKleinLine (1,1) := by
  classical
  by_cases a : (1,0) ∈ H <;> by_cases b : (0,1) ∈ H <;> by_cases c : (1,1) ∈ H
  · right; left
    ext x
    rcases crtNamedKleinList x with rfl|rfl|rfl|rfl <;>
      simp only [AddSubgroup.mem_top, iff_true] <;> first | exact H.zero_mem | assumption
  · exact False.elim (c (H.add_mem a b))
  · exact False.elim (b (H.add_mem a c))
  · right; right; left
    ext x
    change x∈H ↔ x=0 ∨ x=(1,0)
    rcases crtNamedKleinList x with rfl|rfl|rfl|rfl
    · simp [H.zero_mem]
    · simp [a]
    · exact iff_of_false b (by decide)
    · exact iff_of_false c (by decide)
  · exact False.elim (a (H.add_mem b c))
  · right; right; right; left
    ext x
    change x∈H ↔ x=0 ∨ x=(0,1)
    rcases crtNamedKleinList x with rfl|rfl|rfl|rfl
    · simp [H.zero_mem]
    · exact iff_of_false a (by decide)
    · simp [b]
    · exact iff_of_false c (by decide)
  · right; right; right; right
    ext x
    change x∈H ↔ x=0 ∨ x=(1,1)
    rcases crtNamedKleinList x with rfl|rfl|rfl|rfl
    · simp [H.zero_mem]
    · exact iff_of_false a (by decide)
    · exact iff_of_false b (by decide)
    · simp [c]
  · left
    ext x
    rw [AddSubgroup.mem_bot]
    rcases crtNamedKleinList x with rfl|rfl|rfl|rfl
    · simp [H.zero_mem]
    · exact iff_of_false a (by decide)
    · exact iff_of_false b (by decide)
    · exact iff_of_false c (by decide)

theorem crtNamedKleinLineGeneratedAndOrder (a : CrtNamedKlein) (ha : a≠0) :
    crtNamedKleinLine a = AddSubgroup.zmultiples a ∧ Nat.card (crtNamedKleinLine a)=2 := by
  have e : crtNamedKleinLine a = AddSubgroup.zmultiples a := by
    apply le_antisymm
    · intro x hx
      change x=0 ∨ x=a at hx
      rcases hx with hx|hx <;> rw [hx]
      · exact (AddSubgroup.zmultiples a).zero_mem
      · exact AddSubgroup.mem_zmultiples a
    · exact AddSubgroup.zmultiples_le.mpr (Or.inr rfl)
  have order : addOrderOf a=2 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (n:=2)
    · exact (by decide : ∀ b : CrtNamedKlein, 2 • b=0) a
    · intro p prime dvd
      have ep : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dvd |>.resolve_left prime.ne_one
      subst p
      simpa using ha
  exact ⟨e, by rw [e, Nat.card_zmultiples, order]⟩

theorem crtNamedDiagonalFailsProduct :
    (crtNamedKleinLine (1,1)).map (AddMonoidHom.fst _ _) = ⊤ ∧
    (crtNamedKleinLine (1,1)).map (AddMonoidHom.snd _ _) = ⊤ ∧
    ∀ A B : AddSubgroup (ZMod 2), crtNamedKleinLine (1,1) ≠ A.prod B := by
  have cases : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  have mem : (1,1) ∈ crtNamedKleinLine (1,1) := Or.inr rfl
  refine ⟨?_,?_,?_⟩
  · apply top_unique
    intro x _
    rcases cases x with rfl|rfl
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_map.mpr ⟨(1,1),mem,rfl⟩
  · apply top_unique
    intro x _
    rcases cases x with rfl|rfl
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_map.mpr ⟨(1,1),mem,rfl⟩
  · intro A B e
    have left := (AddSubgroup.mem_prod.mp (e ▸ mem)).1
    have fail : (1,0) ∈ crtNamedKleinLine (1,1) :=
      e.symm ▸ AddSubgroup.mem_prod.mpr ⟨left,B.zero_mem⟩
    change ((1,0) : CrtNamedKlein)=0 ∨ ((1,0) : CrtNamedKlein)=(1,1) at fail
    exact (by decide : ¬ (((1,0) : CrtNamedKlein)=0 ∨ ((1,0) : CrtNamedKlein)=(1,1))) fail

theorem crtNamedC4VersusKlein :
    (¬ Nonempty (ZMod 4 ≃+ CrtNamedKlein)) ∧
    ((crtNamedReduction 4 2 2 (by decide) (by decide)) 2 = (0,0)) := by
  refine ⟨?_,by decide⟩
  rintro ⟨e⟩
  have h := (by decide : ∀ x : CrtNamedKlein, 2 • x=0) (e 1)
  rw [← map_nsmul, ← e.map_zero] at h
  exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) (e.injective h)

theorem crtNamedCoprimalityFailureMinimum {a b : ℕ} (apos : 0<a) (bpos : 0<b)
    (notCoprime : ¬ a.Coprime b) : 4 ≤ a*b ∧ (a*b=4 → a=2 ∧ b=2) := by
  have ha : 2≤a := by
    by_contra! h
    have e : a=1 := by omega
    exact notCoprime (e ▸ Nat.coprime_one_left b)
  have hb : 2≤b := by
    by_contra! h
    have e : b=1 := by omega
    exact notCoprime (e ▸ Nat.coprime_one_right a)
  constructor
  · nlinarith
  · intro eq
    constructor
    · by_contra h
      have : 3≤a := by omega
      nlinarith
    · by_contra h
      have : 3≤b := by omega
      nlinarith

theorem crtNamedJointCoprimalityCounterexample :
    Nat.gcd (Nat.gcd 2 2) 3=1 ∧
    Nonempty (CrtNamedC 2 × CrtNamedC 2 × CrtNamedC 3 ≃* CrtNamedC 2 × CrtNamedC 6) ∧
    ¬ IsCyclic (CrtNamedC 2 × CrtNamedC 2 × CrtNamedC 3) := by
  exact ⟨by decide, ⟨MulEquiv.prodCongr (MulEquiv.refl _)
    (crtNamedCyclicReduction (m:=2) (n:=3) (by decide)).symm⟩,
    crtNamedNotCyclicTriple (n:=2) (m:=2) (l:=3) (k:=6)
      (by decide) (by decide) (by decide) (by decide)⟩

private def crtNamedEvenFour : AddSubgroup (ZMod 4) where
  carrier := {x | x.val % 2 = 0}
  zero_mem' := by decide
  add_mem' := (by decide : ∀ x y : ZMod 4, x.val % 2 = 0 → y.val % 2 = 0 →
    (x+y).val % 2 = 0) _ _
  neg_mem' := (by decide : ∀ x : ZMod 4, x.val % 2 = 0 → (-x).val % 2 = 0) _

theorem crtNamedFourEvenSplittingFails :
    AddSubgroup.zmultiples (2 : ZMod 4) = crtNamedEvenFour ∧
    crtNamedEvenFour ≠ ⊤ ∧ (¬ ∃ k l : ℤ, k*2+l*2=1) ∧
    (2 : ZMod 4)+(2 : ZMod 4)=0 := by
  refine ⟨?_,?_,?_,by decide⟩
  · apply le_antisymm (AddSubgroup.zmultiples_le.mpr (by change (2 : ZMod 4).val % 2 = 0; decide))
    intro x hx
    change x.val % 2=0 at hx
    rcases (by decide : ∀ x : ZMod 4, x.val % 2=0 → x=0 ∨ x=2) x hx with rfl|rfl
    · exact (AddSubgroup.zmultiples (2 : ZMod 4)).zero_mem
    · exact AddSubgroup.mem_zmultiples _
  · intro e
    exact (by decide : (1 : ZMod 4).val % 2 ≠ 0)
      (show (1 : ZMod 4) ∈ crtNamedEvenFour from e.symm ▸ AddSubgroup.mem_top 1)
  · rintro ⟨k,l,eq⟩
    omega

private theorem crtNamedMinusOneHasOrderTwo (m : ℕ) [NeZero m] (large : 2 < m) :
    orderOf (-1 : (ZMod m)ˣ)=2 := by
  let : Fact (2 < m) := ⟨large⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (n:=2)
  · norm_num
  · intro p prime dvd
    have ep : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dvd |>.resolve_left prime.ne_one
    subst p
    have notOne : (-1 : (ZMod m)ˣ) ≠ 1 :=
      fun h => ZMod.neg_one_ne_one (congrArg (fun u : (ZMod m)ˣ => u.val) h)
    simpa using notOne

theorem crtNamedInfiniteUnitObstruction (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 2 < m) (hn : 2 < n) (coprime : m.Coprime n) :
    ¬ IsCyclic (ZMod (m*n))ˣ := by
  intro h
  have split := (crtNamedUnitReduction coprime).isCyclic.mp h
  have c := (Group.isCyclic_prod_iff.mp split).2.2
  have dm : 2 ∣ Nat.card ((ZMod m)ˣ) := crtNamedMinusOneHasOrderTwo m hm ▸ orderOf_dvd_natCard _
  have dn : 2 ∣ Nat.card ((ZMod n)ˣ) := crtNamedMinusOneHasOrderTwo n hn ▸ orderOf_dvd_natCard _
  exact (by decide : ¬ 2 ∣ 1) (c ▸ Nat.dvd_gcd dm dn)

theorem crtNamedUnboundedNoncyclicUnits (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ¬ IsCyclic (ZMod n)ˣ := by
  let m := 3*N+4
  have hm : 2 < m := by dsimp [m]; omega
  have hm0 : NeZero m := ⟨by omega⟩
  have hc : Nat.Coprime 3 m :=
    (Nat.coprime_mul_left_add_right 3 4 N).mpr (by decide)
  refine ⟨3*m, ?_, crtNamedInfiniteUnitObstruction 3 m (by decide) hm hc⟩
  dsimp [m]
  omega

theorem crtNamedEightSquareRoots :
    ∀ x : ZMod 8, x^2=1 ↔ x=1 ∨ x=3 ∨ x=5 ∨ x=7 := by decide

theorem crtNamedSmallestNoncyclicUnits :
    ¬ IsCyclic (ZMod 8)ˣ ∧
      (∀ m : ℕ, 1 ≤ m → m < 8 → IsCyclic (ZMod m)ˣ) ∧
      Nonempty ((ZMod 8)ˣ ≃* CrtNamedC 2 × CrtNamedC 2) := by
  obtain ⟨bad,_,small,_,_⟩ := autOfCyclicFirstAndFirstOddNoncyclic
  obtain ⟨e⟩ := autOfCyclicNamedUnitsTableNoncyclic.1.isomorphism
  exact ⟨fun h => bad ((openingAutOfCyclicByMultipliers 8).isCyclic.mp h),
    fun m h1 h8 => (openingAutOfCyclicByMultipliers m).isCyclic.mpr (small m h1 h8),
    ⟨e.symm⟩⟩

theorem crtNamedUnitsNoncoprimeFailure :
    ¬ Nonempty ((ZMod 4)ˣ ≃* (ZMod 2)ˣ × (ZMod 2)ˣ) ∧
    ¬ Function.Injective (namedReductionOfUnits 2 2) :=
  ⟨autOfCyclicNoncoprimeReductionFails.1, autOfCyclicNoncoprimeReductionFails.2.2⟩

end NamedSubgroupsAndCounterexamples

end

section

section NamedAutomorphismExamples

open Arche.Lessons.Homomorphisms.AutOfCyclic
open Arche.Lessons.Homomorphisms.Automorphisms

noncomputable def crtExercise17AutC15 : MulAut (CrtNamedC 15) ≃* CrtNamedC 2 × CrtNamedC 4 :=
  (openingAutOfCyclicByMultipliers 15).symm.trans crtNamedUnits15

noncomputable def crtExercise17AutC4 : MulAut (CrtNamedC 4) ≃* CrtNamedC 2 :=
  (openingAutOfCyclicByMultipliers 4).symm.trans crtUnitsFour

private theorem crtNamedAutTwoCard : Nat.card (MulAut (CrtNamedC 2))=1 :=
  (Nat.card_congr (openingAutOfCyclicByMultipliers 2).symm.toEquiv).trans crtNamedUnitRows.2.1.count

private noncomputable def crtExercise17AutC2C3C5Decompose :
    MulAut (CrtNamedC 2 × CrtNamedC 3 × CrtNamedC 5) ≃*
      MulAut (CrtNamedC 2) × MulAut (CrtNamedC 3) × MulAut (CrtNamedC 5) :=
  let e := coprimeProductAutomorphismIso (G:=CrtNamedC 2) (H:=CrtNamedC 3 × CrtNamedC 5)
    (show (Nat.card (ZMod 2)).Coprime (Nat.card (CrtNamedC 3 × CrtNamedC 5)) by
      rw [Nat.card_prod]; change (Nat.card (ZMod 2)).Coprime (Nat.card (ZMod 3)*Nat.card (ZMod 5))
      simp only [Nat.card_zmod]; decide)
  let f := coprimeProductAutomorphismIso (G:=CrtNamedC 3) (H:=CrtNamedC 5)
    (show (Nat.card (ZMod 3)).Coprime (Nat.card (ZMod 5)) by simp only [Nat.card_zmod]; decide)
  e.symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) f.symm)

noncomputable def crtExercise17AutC2C3C5ByFactors :
    MulAut (CrtNamedC 2 × CrtNamedC 3 × CrtNamedC 5) ≃* CrtNamedC 2 × CrtNamedC 4 :=
  crtExercise17AutC2C3C5Decompose.trans
    ((MulEquiv.prodCongr
      ((openingAutOfCyclicByMultipliers 2).symm.trans crtUnitsTwo)
      (MulEquiv.prodCongr ((openingAutOfCyclicByMultipliers 3).symm.trans crtUnitsThree)
        ((openingAutOfCyclicByMultipliers 5).symm.trans crtUnitsFive))).trans MulEquiv.uniqueProd)

noncomputable def crtExercise17AutC2C3C5ByC30 :
    MulAut (CrtNamedC 2 × CrtNamedC 3 × CrtNamedC 5) ≃* CrtNamedC 2 × CrtNamedC 4 :=
  let e := (crtNamedCyclicReduction (m:=2) (n:=15) (by decide)).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) (crtNamedCyclicReduction (m:=3) (n:=5) (by decide)))
  let f := (crtNamedUnitReduction (m:=2) (n:=15) (by decide)).trans
    (MulEquiv.prodCongr crtUnitsTwo crtNamedUnits15)
  (MulAut.congr e.symm).trans
    ((openingAutOfCyclicByMultipliers 30).symm.trans (f.trans MulEquiv.uniqueProd))

noncomputable def crtExercise17AutKleinByBasisThenPermutations :
    MulAut (CrtNamedC 2 × CrtNamedC 2) ≃* Equiv.Perm (Fin 3) :=
  (MulAut.congr (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm).trans
    automorphismsV4ByLinearCount

theorem crtExercise17AutomorphismOrders :
    Nat.card (MulAut (CrtNamedC 15))=8 ∧
    Nat.card (MulAut (CrtNamedC 2 × CrtNamedC 3 × CrtNamedC 5))=8 ∧
    Nat.card (MulAut (CrtNamedC 4))=2 ∧
    Nat.card (MulAut (CrtNamedC 2 × CrtNamedC 2))=6 := by
  have product : Nat.card (CrtNamedC 2 × CrtNamedC 4)=8 :=
    (Nat.card_prod _ _).trans (congrArg₂ (·*·) (Nat.card_zmod 2) (Nat.card_zmod 4))
  exact ⟨(Nat.card_congr crtExercise17AutC15.toEquiv).trans product,
    (Nat.card_congr crtExercise17AutC2C3C5ByFactors.toEquiv).trans product,
    (Nat.card_congr crtExercise17AutC4.toEquiv).trans (Nat.card_zmod 2),
    (Nat.card_congr crtExercise17AutKleinByBasisThenPermutations.toEquiv).trans
      (Nat.card_eq_fintype_card.trans (by decide))⟩

theorem crtNamedKleinAutomorphismsNotFactorwise :
    (¬ Nonempty (MulAut (CrtNamedC 2 × CrtNamedC 2) ≃* MulAut (CrtNamedC 2) × MulAut (CrtNamedC 2))) ∧
    ∀ a b : MulAut (CrtNamedC 2), MulEquiv.prodComm ≠ MulEquiv.prodCongr a b := by
  refine ⟨?_,?_⟩
  · rintro ⟨e⟩
    have count := Nat.card_congr e.toEquiv
    rw [crtExercise17AutomorphismOrders.2.2.2, Nat.card_prod, crtNamedAutTwoCard, mul_one] at count
    exact (by decide : (6 : ℕ) ≠ 1) count
  · intro a b eq
    let x : CrtNamedC 2 := Multiplicative.ofAdd 1
    have image := congrArg (fun e : MulAut (CrtNamedC 2 × CrtNamedC 2) => (e (x,1)).2) eq
    change x = b 1 at image
    rw [b.map_one] at image
    exact (by decide : x≠1) image

end NamedAutomorphismExamples

end

section

section NamedDetailChecks

open Arche.Lessons.Homomorphisms.AutOfCyclic

theorem crtOpeningExplicitlyMissingPairs :
    ∀ x : ZMod 8, crtOpeningEight x ≠ (0,1) ∧ crtOpeningEight x ≠ (1,0) ∧
      crtOpeningEight x ≠ (0,3) ∧ crtOpeningEight x ≠ (1,2) := by decide

theorem crtNamedKleinSubgroupsAreDistinct :
    ([⊥,⊤,crtNamedKleinLine (1,0),crtNamedKleinLine (0,1),
      crtNamedKleinLine (1,1)] : List (AddSubgroup CrtNamedKlein)).Nodup := by
  let signatures (H : AddSubgroup CrtNamedKlein) : Finset CrtNamedKlein := by
    classical
    exact Finset.univ.filter (· ∈ H)
  have both : signatures ⊥ = {0} := by
    ext x; simp [signatures, AddSubgroup.mem_bot]
  have top : signatures ⊤ = Finset.univ := by
    ext x; simp [signatures]
  have line (a : CrtNamedKlein) : signatures (crtNamedKleinLine a) = {0,a} := by
    ext x
    simp only [signatures, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rfl
  apply List.Nodup.of_map (f:=signatures)
  simp only [List.map_cons, List.map_nil, both, top, line]
  decide

theorem crtNamedFourEvenMultiplicationNotInjective :
    ¬ Function.Injective (fun p : crtNamedEvenFour × crtNamedEvenFour => p.1.val + p.2.val) := by
  intro injective
  let two : crtNamedEvenFour := ⟨2, by change (2 : ZMod 4).val % 2=0; decide⟩
  have equal := injective (a₁ := (two,two)) (a₂ := (0,0))
    (show two.val + two.val = (0 : crtNamedEvenFour).val + (0 : crtNamedEvenFour).val by decide)
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg (fun p : crtNamedEvenFour × crtNamedEvenFour => p.1.val) equal)

theorem crtNamedUnitReductionOneAndThree :
    (namedReductionOfUnits 2 2) 1=(1,1) ∧
    ∃ u : (ZMod 4)ˣ, u.val=3 ∧ (namedReductionOfUnits 2 2) u=(1,1) := by
  let u : (ZMod 4)ˣ := ZMod.unitOfCoprime 3 (by decide)
  exact ⟨(namedReductionOfUnits 2 2).map_one, u, rfl, Prod.ext (Units.ext (by decide)) (Units.ext (by decide))⟩

end NamedDetailChecks

end

section

section NumericExercises

open scoped BigOperators

theorem crtEx01Idempotents :
    ((45 : ZMod 4) = 1 ∧ (45 : ZMod 9) = 0 ∧ (45 : ZMod 5) = 0) ∧
    ((100 : ZMod 4) = 0 ∧ (100 : ZMod 9) = 1 ∧ (100 : ZMod 5) = 0) ∧
    ((36 : ZMod 4) = 0 ∧ (36 : ZMod 9) = 0 ∧ (36 : ZMod 5) = 1) ∧
    (List.map (fun k : ℕ => (20 * k : ℕ) % 9) [1,2,3,4,5] = [2,4,6,8,1]) ∧
    (45^2 = (45 : ZMod 180) ∧ 100^2 = (100 : ZMod 180) ∧ 36^2 = (36 : ZMod 180)) := by decide

theorem crtEx01IdempotentSum : 1*45 + 2*100 + 3*36 = (353 : ℤ) ∧
    (353 : ℤ) ≡ 173 [ZMOD 180] := by decide

theorem crtEx01CoprimeSolution (x : ℤ) :
    (x ≡ 1 [ZMOD 4]) ∧ (x ≡ 2 [ZMOD 9]) ∧ (x ≡ 3 [ZMOD 5]) ↔ x ≡ 173 [ZMOD 180] := by
  have checks : (173 ≡ 1 [ZMOD 4]) ∧ (173 ≡ 2 [ZMOD 9]) ∧ (173 ≡ 3 [ZMOD 5]) := by decide
  constructor
  · rintro ⟨h4,h9,h5⟩
    have d4 := (h4.trans checks.1.symm).dvd
    have d9 := (h9.trans checks.2.1.symm).dvd
    have d5 := (h5.trans checks.2.2.symm).dvd
    apply Int.modEq_of_dvd
    omega
  · intro h
    exact ⟨(h.of_dvd (by decide : (4 : ℤ) ∣ 180)).trans checks.1,
      (h.of_dvd (by decide : (9 : ℤ) ∣ 180)).trans checks.2.1,
      (h.of_dvd (by decide : (5 : ℤ) ∣ 180)).trans checks.2.2⟩

theorem crtEx01SharedPrimeSolution (x : ℤ) :
    (x ≡ 3 [ZMOD 10]) ∧ (x ≡ 8 [ZMOD 15]) ↔ x ≡ 23 [ZMOD 30] := by
  have split2 : (x ≡ 3 [ZMOD 10]) ↔ (x ≡ 1 [ZMOD 2]) ∧ (x ≡ 3 [ZMOD 5]) := by
    constructor
    · intro h
      exact ⟨(h.of_dvd (by decide : (2 : ℤ) ∣ 10)).trans (by decide),
        h.of_dvd (by decide : (5 : ℤ) ∣ 10)⟩
    · simp only [Int.ModEq]
      omega
  have split3 : (x ≡ 8 [ZMOD 15]) ↔ (x ≡ 2 [ZMOD 3]) ∧ (x ≡ 3 [ZMOD 5]) := by
    constructor
    · intro h
      exact ⟨(h.of_dvd (by decide : (3 : ℤ) ∣ 15)).trans (by decide),
        (h.of_dvd (by decide : (5 : ℤ) ∣ 15)).trans (by decide)⟩
    · simp only [Int.ModEq]
      omega
  rw [split2,split3]
  simp only [Int.ModEq]
  omega

theorem crtEx01SharedPrimeIsIncompatible (x : ℤ) :
    ¬ ((x ≡ 3 [ZMOD 10]) ∧ (x ≡ 4 [ZMOD 15])) := by
  rintro ⟨h10,h15⟩
  have a := h10.of_dvd (by decide : (5 : ℤ) ∣ 10)
  have b := h15.of_dvd (by decide : (5 : ℤ) ∣ 15)
  exact (by decide : ¬ (3 ≡ 4 [ZMOD 5])) (a.symm.trans b)

private theorem crtExPairOrdersDivideLcm (m n : ℕ) [NeZero m] [NeZero n] (a : ZMod m × ZMod n) :
    addOrderOf a ∣ m.lcm n := by
  rw [Prod.addOrderOf]
  apply Nat.lcm_dvd
  · exact (addOrderOf_dvd_natCard a.1).trans (by rw [Nat.card_zmod]; exact Nat.dvd_lcm_left _ _)
  · exact (addOrderOf_dvd_natCard a.2).trans (by rw [Nat.card_zmod]; exact Nat.dvd_lcm_right _ _)

private theorem crtExGenerateByCard {A : Type*} [AddGroup A] [Finite A] (a : A)
    (h : addOrderOf a = Nat.card A) : AddSubgroup.zmultiples a = ⊤ := by
  exact (AddSubgroup.card_eq_iff_eq_top _).mp ((Nat.card_zmultiples a).trans h)

theorem crtEx02CoprimeGenerators :
    (AddSubgroup.zmultiples ((1,1) : ZMod 2 × ZMod 9) = ⊤ ∧
      addOrderOf ((1,1) : ZMod 2 × ZMod 9) = 18) ∧
    (AddSubgroup.zmultiples ((1,1) : ZMod 4 × ZMod 15) = ⊤ ∧
      addOrderOf ((1,1) : ZMod 4 × ZMod 15) = 60) ∧
    (AddSubgroup.zmultiples ((1,1,1) : ZMod 2 × ZMod 3 × ZMod 5) = ⊤ ∧
      addOrderOf ((1,1,1) : ZMod 2 × ZMod 3 × ZMod 5) = 30) := by
  have a : addOrderOf ((1,1) : ZMod 2 × ZMod 9) = 18 := by
    rw [Prod.addOrderOf_mk,ZMod.addOrderOf_one,ZMod.addOrderOf_one]
    decide
  have b : addOrderOf ((1,1) : ZMod 4 × ZMod 15) = 60 := by
    rw [Prod.addOrderOf_mk,ZMod.addOrderOf_one,ZMod.addOrderOf_one]
    decide
  have c : addOrderOf ((1,1,1) : ZMod 2 × ZMod 3 × ZMod 5) = 30 := by
    rw [Prod.addOrderOf_mk,Prod.addOrderOf_mk]
    simp only [ZMod.addOrderOf_one]
    decide
  refine ⟨⟨crtExGenerateByCard _ ?_,a⟩,⟨crtExGenerateByCard _ ?_,b⟩,⟨crtExGenerateByCard _ ?_,c⟩⟩ <;>
    simp only [Nat.card_prod,Nat.card_zmod,a,b,c]

theorem crtEx02NoncoprimeOrders :
    (∀ a : ZMod 3 × ZMod 9, addOrderOf a ∣ 9) ∧
    addOrderOf ((1,1) : ZMod 3 × ZMod 9) = 9 ∧
    ¬ IsAddCyclic (ZMod 3 × ZMod 9) ∧
    (∀ a : ZMod 6 × ZMod 10, addOrderOf a ∣ 30) ∧
    addOrderOf ((1,1) : ZMod 6 × ZMod 10) = 30 ∧
    ¬ IsAddCyclic (ZMod 6 × ZMod 10) := by
  have a (x : ZMod 3 × ZMod 9) : addOrderOf x ∣ 9 := crtExPairOrdersDivideLcm 3 9 x
  have b (x : ZMod 6 × ZMod 10) : addOrderOf x ∣ 30 := crtExPairOrdersDivideLcm 6 10 x
  refine ⟨a,?_,?_,b,?_,?_⟩
  · simp only [Prod.addOrderOf_mk,ZMod.addOrderOf_one]
    decide
  · rw [isAddCyclic_iff_exists_addOrderOf_eq_natCard]
    rintro ⟨x,hx⟩
    have div := a x
    rw [hx,Nat.card_prod,Nat.card_zmod,Nat.card_zmod] at div
    exact (by decide : ¬ (3*9 ∣ 9)) div
  · simp only [Prod.addOrderOf_mk,ZMod.addOrderOf_one]
    decide
  · rw [isAddCyclic_iff_exists_addOrderOf_eq_natCard]
    rintro ⟨x,hx⟩
    have div := b x
    rw [hx,Nat.card_prod,Nat.card_zmod,Nat.card_zmod] at div
    exact (by decide : ¬ (6*10 ∣ 30)) div

def crtEx03CyclicClass : ZMod 24 ≃+ ZMod 3 × ZMod 8 :=
  crtByExplicitBezoutInverse 3 8 3 (-1) (by decide)

def crtEx03TwoByTwelveClass : ZMod 6 × ZMod 4 ≃+ ZMod 12 × ZMod 2 :=
  (((crtByExplicitBezoutInverse 2 3 (-1) 1 (by decide)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc).trans
    (((AddEquiv.refl (ZMod 2)).prodCongr
      (crtByExplicitBezoutInverse 3 4 (-1) 1 (by decide)).symm).trans AddEquiv.prodComm)

private abbrev crtExKilledTwo (A : Type*) [AddGroup A] := {x : A // 2 • x = 0}

private def crtExKilledTwoProduct (A B : Type*) [AddGroup A] [AddGroup B] :
    crtExKilledTwo (A × B) ≃ crtExKilledTwo A × crtExKilledTwo B where
  toFun x := ⟨⟨x.val.1, congrArg Prod.fst x.property⟩,⟨x.val.2, congrArg Prod.snd x.property⟩⟩
  invFun x := ⟨⟨x.1.val,x.2.val⟩,Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem crtExKilledTwoCardProd (A B : Type*) [AddGroup A] [AddGroup B] :
    Nat.card (crtExKilledTwo (A × B)) = Nat.card (crtExKilledTwo A) * Nat.card (crtExKilledTwo B) :=
  (Nat.card_congr (crtExKilledTwoProduct A B)).trans (Nat.card_prod _ _)

private theorem crtExKilledTwoCardZMod (m : ℕ) [NeZero m] (even : 2 ∣ m) :
    Nat.card (crtExKilledTwo (ZMod m)) = 2 := primeKilledResiduesByMultiples m 2 (by decide) even

private noncomputable def crtExOrderTwoByRemovingZero (A : Type*) [AddGroup A] :
    {x : crtExKilledTwo A // x ≠ ⟨0,by simp⟩} ≃ {x : A // addOrderOf x = 2} where
  toFun x := ⟨x.val.val,by
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr x.val.property
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h with one|two
    · exact False.elim (x.property (Subtype.ext (AddMonoid.addOrderOf_eq_one_iff.mp one)))
    · exact two⟩
  invFun x := ⟨⟨x.val,addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [x.property])⟩,by
    intro h
    have eq : x.val = 0 := congrArg Subtype.val h
    have o := x.property
    rw [eq,addOrderOf_zero] at o
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem crtExOrderTwoCount (A : Type*) [AddGroup A] [Finite A] :
    Nat.card {x : A // addOrderOf x = 2} = Nat.card (crtExKilledTwo A)-1 := by
  classical
  let : Fintype (crtExKilledTwo A) := Fintype.ofFinite _
  rw [Nat.card_congr (crtExOrderTwoByRemovingZero A).symm,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq,← Nat.card_eq_fintype_card]

theorem crtEx03OrderTwoCounts :
    Nat.card {x : ZMod 24 // addOrderOf x = 2} = 1 ∧
    Nat.card {x : ZMod 2 × ZMod 12 // addOrderOf x = 2} = 3 ∧
    Nat.card {x : ZMod 2 × ZMod 2 × ZMod 6 // addOrderOf x = 2} = 7 := by
  simp only [crtExOrderTwoCount,crtExKilledTwoCardProd,
    crtExKilledTwoCardZMod 24 (by decide),crtExKilledTwoCardZMod 2 (by decide),
    crtExKilledTwoCardZMod 12 (by decide),crtExKilledTwoCardZMod 6 (by decide)]
  decide

private def crtExOrderTwoIso {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    {x : A // addOrderOf x = 2} ≃ {x : B // addOrderOf x = 2} where
  toFun x := ⟨e x.val,(e.addOrderOf_eq x.val).trans x.property⟩
  invFun x := ⟨e.symm x.val,(e.symm.addOrderOf_eq x.val).trans x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

theorem crtEx03ClassesDistinct :
    ¬ Nonempty (ZMod 24 ≃+ ZMod 2 × ZMod 12) ∧
    ¬ Nonempty (ZMod 24 ≃+ ZMod 2 × ZMod 2 × ZMod 6) ∧
    ¬ Nonempty (ZMod 2 × ZMod 12 ≃+ ZMod 2 × ZMod 2 × ZMod 6) := by
  obtain ⟨a,b,c⟩ := crtEx03OrderTwoCounts
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨e⟩ <;>
    have h := Nat.card_congr (crtExOrderTwoIso e) <;> omega

theorem crtEx04NoncoprimeWitnesses :
    (∀ x : ℤ, ¬ ((x ≡ 0 [ZMOD 2]) ∧ (x ≡ 1 [ZMOD 4]))) ∧
    (∀ x : ℤ, (x ≡ 1 [ZMOD 2]) ∧ (x ≡ 1 [ZMOD 4]) ↔
      (x ≡ 1 [ZMOD 8]) ∨ (x ≡ 5 [ZMOD 8])) := by
  constructor
  · intro _ h
    exact (by decide : ¬ (0 ≡ 1 [ZMOD 2]))
      (h.1.symm.trans (h.2.of_dvd (by decide : (2 : ℤ) ∣ 4)))
  · intro x
    simp only [Int.ModEq]
    omega

theorem crtEx10ActualKernel (x : ZMod 8) :
    twoModulusReduction 2 4 x = 0 ↔ x = 0 ∨ x = 4 := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [twoModulusReduction_onInt]
  change ((z : ZMod 2),(z : ZMod 4)) = (0,0) ↔ (z : ZMod 8) = 0 ∨ (z : ZMod 8) = 4
  rw [Prod.mk.injEq]
  change ((z : ZMod 2) = ((0 : ℤ) : ZMod 2) ∧ (z : ZMod 4) = ((0 : ℤ) : ZMod 4)) ↔
    (z : ZMod 8) = ((0 : ℤ) : ZMod 8) ∨ (z : ZMod 8) = ((4 : ℤ) : ZMod 8)
  simp only [ZMod.intCast_eq_intCast_iff']
  omega

theorem crtEx10NoIsomorphism : ¬ Nonempty (ZMod 8 ≃+ ZMod 2 × ZMod 4) := by
  rintro ⟨e⟩
  have div := crtExPairOrdersDivideLcm 2 4 (e 1)
  rw [e.addOrderOf_eq,ZMod.addOrderOf_one] at div
  exact (by decide : ¬ (8 ∣ Nat.lcm 2 4)) div

end NumericExercises

end

section

section FiniteFamilies

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def crtEx04Reduction (m : ι → ℕ) :
    ZMod (∏ i, m i) →+ (∀ i, ZMod (m i)) where
  toFun x i := ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _ x
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun _ => map_add _ x y

theorem crtEx04ReductionOnIntegers (m : ι → ℕ) (z : ℤ) (i : ι) :
    crtEx04Reduction m (z : ZMod (∏ i, m i)) i = (z : ZMod (m i)) :=
  map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))) z

theorem crtEx04ReductionKernel (m : ι → ℕ) (z : ℤ) :
    crtEx04Reduction m (z : ZMod (∏ i, m i)) = 0 ↔
      ∀ i, (m i : ℤ) ∣ z := by
  constructor
  · intro h i
    have hz : crtEx04Reduction m (z : ZMod (∏ i, m i)) i = 0 := congrFun h i
    rw [crtEx04ReductionOnIntegers,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact hz
  · intro h
    funext i
    change crtEx04Reduction m (z : ZMod (∏ i, m i)) i = 0
    rw [crtEx04ReductionOnIntegers,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h i

theorem crtEx04ReductionInjectiveByKernel (m : ι → ℕ)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    Function.Injective (crtEx04Reduction m) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  have div := (crtEx04ReductionKernel m z).mp hx
  apply AddSubgroup.mem_bot.mpr
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ h
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [Int.gcd_natCast_natCast]
    exact cop h
  · exact fun i _ => div i

noncomputable def crtEx04CoprimeReductionByCounting (m : ι → ℕ) (positive : ∀ i, 0 < m i)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    ZMod (∏ i, m i) ≃+ (∀ i, ZMod (m i)) := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(positive i).ne'⟩
  let : NeZero (∏ i, m i) := ⟨(Finset.prod_pos fun i _ => positive i).ne'⟩
  let f := crtEx04Reduction m
  have hinj := crtEx04ReductionInjectiveByKernel m cop
  have counts : Nat.card (ZMod (∏ i, m i)) = Nat.card (∀ i, ZMod (m i)) := by
    rw [Nat.card_zmod,Nat.card_pi]
    simp only [Nat.card_zmod]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at counts
  exact AddEquiv.ofBijective f ⟨hinj,hinj.surjective_of_finite (Fintype.equivOfCardEq counts)⟩

theorem crtEx04CoprimeUniqueSolution (m : ι → ℕ) (positive : ∀ i, 0 < m i)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) (a : ι → ℤ) :
    ∃! x : ZMod (∏ i, m i), ∀ i, crtEx04Reduction m x i = (a i : ZMod (m i)) := by
  let θ := crtEx04CoprimeReductionByCounting m positive cop
  let y (i : ι) : ZMod (m i) := a i
  refine ⟨θ.symm y,fun i => congrFun (θ.apply_symm_apply y) i,?_⟩
  intro x hx
  apply θ.injective
  exact (funext hx).trans (θ.apply_symm_apply y).symm

theorem crtEx04AtMostOneResidueModuloLCM (m : ι → ℕ) (a : ι → ℤ) (x y : ℤ)
    (hx : ∀ i, x ≡ a i [ZMOD (m i : ℤ)]) (hy : ∀ i, y ≡ a i [ZMOD (m i : ℤ)]) :
    x ≡ y [ZMOD Finset.univ.lcm fun i => (m i : ℤ)] := by
  apply Int.modEq_of_dvd
  exact Finset.lcm_dvd fun i _ => ((hx i).trans (hy i).symm).dvd

private theorem crtExOmittedProductFormula [DecidableEq ι] (d : ι → ℕ) (positive : ∀ i, 0 < d i) (i : ι) :
    (∏ j, d j) / d i = ∏ j ∈ Finset.univ.erase i, d j := by
  have eq := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
  rw [← eq, Nat.mul_div_cancel_left _ (positive i)]

private theorem crtExOmittedProductDvd (d : ι → ℕ) (positive : ∀ i, 0 < d i) (i : ι) :
    (∏ j, d j) / d i ∣ ∏ j, d j := by
  classical
  rw [crtExOmittedProductFormula d positive i]
  exact ⟨d i,by rw [mul_comm,Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]⟩

theorem crtEx05GcdOfOmittedProducts (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    [Nonempty ι] :
    (Finset.univ.gcd fun i => (∏ j, d j) / d i) = 1 ↔
      Pairwise (fun i j => (d i).Coprime (d j)) := by
  classical
  constructor
  · intro g i j ne
    by_contra notCoprime
    obtain ⟨p,hp,pdiv⟩ := Nat.exists_prime_and_dvd (show (d i).gcd (d j) ≠ 1 from notCoprime)
    have di : p ∣ d i := pdiv.trans (Nat.gcd_dvd_left _ _)
    have dj : p ∣ d j := pdiv.trans (Nat.gcd_dvd_right _ _)
    have all : p ∣ Finset.univ.gcd (fun k => (∏ t, d t) / d k) := by
      apply Finset.dvd_gcd
      intro k _
      rw [crtExOmittedProductFormula d positive k]
      by_cases ki : k = i
      · subst k
        exact dj.trans (Finset.dvd_prod_of_mem d (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩))
      · exact di.trans (Finset.dvd_prod_of_mem d (Finset.mem_erase.mpr ⟨Ne.symm ki,Finset.mem_univ _⟩))
    rw [g] at all
    exact hp.ne_one (Nat.dvd_one.mp all)
  · intro cop
    by_contra hg
    obtain ⟨p,hp,pdiv⟩ := Nat.exists_prime_and_dvd hg
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have omitted (j : ι) : p ∣ (∏ t, d t) / d j :=
      pdiv.trans (Finset.gcd_dvd (Finset.mem_univ j))
    have dp := (omitted i).trans (crtExOmittedProductDvd d positive i)
    obtain ⟨j,_,hj⟩ := (hp.prime.dvd_finsetProd_iff d).mp dp
    have q := omitted j
    rw [crtExOmittedProductFormula d positive j] at q
    obtain ⟨k,hk,hdiv⟩ := (hp.prime.dvd_finsetProd_iff d).mp q
    have gcdDvd := Nat.dvd_gcd hdiv hj
    rw [(cop (Finset.ne_of_mem_erase hk)).gcd_eq_one] at gcdDvd
    exact hp.ne_one (Nat.dvd_one.mp gcdDvd)

private theorem crtExOrderOfPiIsCoordinateLcm (G : ι → Type*) [∀ i, Group (G i)] (a : ∀ i, G i) :
    orderOf a = Finset.univ.lcm (fun i => orderOf (a i)) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    funext i
    exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Finset.mem_univ i))
  · apply Finset.lcm_dvd
    intro i _
    exact orderOf_dvd_iff_pow_eq_one.mpr (congrFun (pow_orderOf_eq_one a) i)

theorem crtEx07EqualityChains (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (a : ∀ i, G i) :
    let o (i : ι) := orderOf (a i)
    let n (i : ι) := Nat.card (G i)
    Finset.univ.lcm o ≤ Finset.univ.lcm n ∧
      Finset.univ.lcm n ≤ ∏ i, n i ∧
      Finset.univ.lcm o ≤ ∏ i, o i ∧
      (∏ i, o i) ≤ ∏ i, n i := by
  dsimp only
  have hod (i : ι) : orderOf (a i) ∣ Nat.card (G i) := orderOf_dvd_natCard _
  have hop (i : ι) : 0 < orderOf (a i) := orderOf_pos _
  have hl (f : ι → ℕ) (pos : ∀ i, 0 < f i) : 0 < Finset.univ.lcm f :=
    Nat.pos_of_dvd_of_pos (Finset.lcm_dvd_prod Finset.univ f) (Finset.prod_pos fun i _ => pos i)
  refine ⟨Nat.le_of_dvd (hl _ fun _ => Nat.card_pos) (Finset.lcm_dvd fun i _ =>
      (hod i).trans (Finset.dvd_lcm (Finset.mem_univ i))),?_,?_,?_⟩
  · exact Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.card_pos) (Finset.lcm_dvd_prod _ _)
  · exact Nat.le_of_dvd (Finset.prod_pos fun i _ => hop i) (Finset.lcm_dvd_prod _ _)
  · exact Finset.prod_le_prod₀ (fun i _ => (hop i).le) (fun i _ => Nat.le_of_dvd Nat.card_pos (hod i))

end FiniteFamilies

end

section

section InfiniteFactorExercise

private def crtEx06IntPairReduction : ℤ × ℤ →+ ZMod 2 × ZMod 2 :=
  (Int.castRingHom (ZMod 2)).toAddMonoidHom.prodMap
    (Int.castRingHom (ZMod 2)).toAddMonoidHom

private theorem crtEx06ModTwoNoncyclic : ¬ IsAddCyclic (ZMod 2 × ZMod 2) := by
  rw [isAddCyclic_iff_exists_addOrderOf_eq_natCard]
  rintro ⟨x,hx⟩
  have div := crtExPairOrdersDivideLcm 2 2 x
  rw [hx,Nat.card_prod,Nat.card_zmod] at div
  exact (by decide : ¬ (2*2 ∣ Nat.lcm 2 2)) div

theorem crtEx06IntegerPairNoncyclic : ¬ IsAddCyclic (ℤ × ℤ) := by
  intro cyclic
  have onto : Function.Surjective crtEx06IntPairReduction :=
    Prod.map_surjective.mpr ⟨ZMod.intCast_surjective,ZMod.intCast_surjective⟩
  exact crtEx06ModTwoNoncyclic (isAddCyclic_of_surjective crtEx06IntPairReduction onto)

private noncomputable def crtEx06InfiniteCyclicIsoInt (A : Type*) [AddGroup A] [Infinite A]
    (cyclic : IsAddCyclic A) : A ≃+ ℤ := by
  have card : Nat.card A = 0 := Nat.card_eq_zero_of_infinite
  exact (zmodAddCyclicAddEquiv cyclic).symm.trans (ZMod.ringEquivCongr card).toAddEquiv

private def crtEx06ProjectPair {ι : Type*} (A : ι → Type*) [∀ i, AddGroup (A i)] (i j : ι) :
    (∀ k, A k) →+ A i × A j where
  toFun x := (x i,x j)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem crtEx06ProjectPairOnto {ι : Type*} [DecidableEq ι] (A : ι → Type*)
    [∀ i, AddGroup (A i)] {i j : ι} (ne : j ≠ i) :
    Function.Surjective (crtEx06ProjectPair A i j) := by
  rintro ⟨x,y⟩
  refine ⟨Pi.single i x + Pi.single j y,?_⟩
  apply Prod.ext
  · change Pi.single i x i + Pi.single j y i = x
    rw [Pi.single_eq_same,Pi.single_eq_of_ne ne.symm,add_zero]
  · change Pi.single i x j + Pi.single j y j = y
    rw [Pi.single_eq_same,Pi.single_eq_of_ne ne,zero_add]

noncomputable def crtEx06ProjectionIso {ι : Type*} (A : ι → Type*) [∀ i, AddGroup (A i)] (i : ι)
    (trivial : ∀ j, j ≠ i → Subsingleton (A j)) : (∀ k, A k) ≃+ A i := by
  classical
  let f : (∀ k, A k) →+ A i := {toFun := fun x => x i,map_zero' := rfl,map_add' := fun _ _ => rfl}
  apply AddEquiv.ofBijective f
  constructor
  · intro x y he
    funext j
    by_cases h : j=i
    · subst j
      exact he
    · exact (trivial j h).allEq _ _
  · intro x
    exact ⟨Pi.single i x,Pi.single_eq_same i x⟩

theorem crtEx06CyclicIffOtherFactorsTrivial {ι : Type*} (A : ι → Type*)
    [∀ i, AddGroup (A i)] [∀ i, IsAddCyclic (A i)] (i : ι) [Infinite (A i)] :
    IsAddCyclic (∀ k, A k) ↔ ∀ j, j ≠ i → Subsingleton (A j) := by
  classical
  constructor
  · intro cy j ne
    let : IsAddCyclic (∀ k, A k) := cy
    have single_inj (k : ι) : Function.Injective (AddMonoidHom.single A k) := by
      intro x y h
      simpa only [AddMonoidHom.single_apply,Pi.single_eq_same] using congrFun h k
    let : Infinite (∀ k, A k) := Infinite.of_injective (AddMonoidHom.single A i) (single_inj i)
    rcases finite_or_infinite (A j) with finite | infinite
    · let : Finite (A j) := finite
      let e := crtEx06InfiniteCyclicIsoInt (∀ k, A k) cy
      constructor
      intro x y
      have jZero (h : A j) : h = 0 := by
        let embed := e.toAddMonoidHom.comp (AddMonoidHom.single A j)
        have eq : addOrderOf h • embed h = 0 := by
          rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
        have natPos : 0 < addOrderOf h := addOrderOf_pos h
        have intNonzero : ((addOrderOf h : ℕ) : ℤ) ≠ 0 := by exact_mod_cast natPos.ne'
        change ((addOrderOf h : ℕ) : ℤ) * embed h = 0 at eq
        have zero := (mul_eq_zero.mp eq).resolve_left intNonzero
        exact (e.injective.comp (single_inj j)) (zero.trans (map_zero embed).symm)
      exact (jZero x).trans (jZero y).symm
    · let : Infinite (A j) := infinite
      let e := (crtEx06InfiniteCyclicIsoInt (A i) inferInstance).prodCongr
        (crtEx06InfiniteCyclicIsoInt (A j) inferInstance)
      exact False.elim (crtEx06IntegerPairNoncyclic (isAddCyclic_of_surjective
        (e.toAddMonoidHom.comp (crtEx06ProjectPair A i j))
        (e.surjective.comp (crtEx06ProjectPairOnto A ne))))
  · intro trivial
    let e := crtEx06ProjectionIso A i trivial
    exact isAddCyclic_of_surjective e.symm e.symm.surjective

def crtEx06IntegerAndTrivialWitness : (ℤ × ZMod 1) ≃+ ℤ :=
  AddEquiv.prodUnique

end InfiniteFactorExercise

end

section

section TwoCyclicFactorsExercise

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

omit [Finite G] [Finite H] in
private theorem crtEx08KilledByLcm (a : G × H) :
    a ^ (Nat.card G).lcm (Nat.card H) = 1 := by
  apply Prod.ext
  · exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard a.1).trans (Nat.dvd_lcm_left _ _))
  · exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard a.2).trans (Nat.dvd_lcm_right _ _))

theorem crtEx08TwoCyclicIffCoprime (x : G) (y : H) (hx : Subgroup.zpowers x = ⊤)
    (hy : Subgroup.zpowers y = ⊤) :
    IsCyclic (G × H) ↔ (Nat.card G).Coprime (Nat.card H) := by
  constructor
  · intro cy
    obtain ⟨a,ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cy
    have d := orderOf_dvd_iff_pow_eq_one.mpr (crtEx08KilledByLcm a)
    rw [ha,Nat.card_prod] at d
    have hp : 0 < Nat.card G * Nat.card H := Nat.mul_pos Nat.card_pos Nat.card_pos
    have same := Nat.dvd_antisymm d (Nat.lcm_dvd_mul _ _)
    have mulEq := Nat.gcd_mul_lcm (Nat.card G) (Nat.card H)
    rw [← same] at mulEq
    exact (Nat.eq_of_mul_eq_mul_right hp (mulEq.trans (one_mul _).symm))
  · intro co
    apply isCyclic_iff_exists_orderOf_eq_natCard.mpr
    refine ⟨(x,y),?_⟩
    rw [Prod.orderOf_mk,orderOf_eq_card_of_zpowers_eq_top hx,
      orderOf_eq_card_of_zpowers_eq_top hy,co.lcm_eq_mul,Nat.card_prod]

private theorem crtEx08FullProductIffCoordinateFull {a b n m : ℕ} (aLe : a ≤ n)
    (bLe : b ≤ m) (nPos : 0 < n) (mPos : 0 < m) :
    a*b = n*m ↔ a=n ∧ b=m := by
  constructor
  · intro h
    constructor
    · by_contra he
      have ha := lt_of_le_of_ne aLe he
      have less := (Nat.mul_le_mul_left a bLe).trans_lt (Nat.mul_lt_mul_of_pos_right ha mPos)
      exact less.ne h
    · by_contra he
      have hb := lt_of_le_of_ne bLe he
      have less := (Nat.mul_le_mul_right b aLe).trans_lt (Nat.mul_lt_mul_of_pos_left hb nPos)
      exact less.ne h
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem crtEx08GcdDivFull (n t : ℕ) (npos : 0 < n) :
    n / n.gcd t = n ↔ t.Coprime n := by
  constructor
  · intro h
    have he := Nat.div_mul_cancel (Nat.gcd_dvd_left n t)
    rw [h] at he
    have hg : n.gcd t = 1 := Nat.eq_of_mul_eq_mul_left npos (he.trans (mul_one n).symm)
    exact (show n.Coprime t from hg).symm
  · intro h
    rw [h.symm.gcd_eq_one,Nat.div_one]

theorem crtEx08PowerPairGenerator (x : G) (y : H)
    (hx : Subgroup.zpowers x = ⊤) (hy : Subgroup.zpowers y = ⊤)
    (co : (Nat.card G).Coprime (Nat.card H)) (a b : ℤ) :
    orderOf (x^a,y^b) =
      (Nat.card G / (Nat.card G).gcd a.natAbs) * (Nat.card H / (Nat.card H).gcd b.natAbs) ∧
    (Subgroup.zpowers ((x^a,y^b) : G × H) = ⊤ ↔
      a.natAbs.Coprime (Nat.card G) ∧ b.natAbs.Coprime (Nat.card H)) := by
  have sizeA := orderOf_eq_card_of_zpowers_eq_top hx
  have sizeB := orderOf_eq_card_of_zpowers_eq_top hy
  have oA : orderOf (x^a) ∣ Nat.card G := orderOf_dvd_natCard _
  have oB : orderOf (y^b) ∣ Nat.card H := orderOf_dvd_natCard _
  have lcm := (co.coprime_dvd_left oA).coprime_dvd_right oB
  have formula : orderOf (x^a,y^b) =
      (Nat.card G / (Nat.card G).gcd a.natAbs) * (Nat.card H / (Nat.card H).gcd b.natAbs) := by
    rw [Prod.orderOf_mk,lcm.lcm_eq_mul,orderOf_zpow,orderOf_zpow,sizeA,sizeB]
  refine ⟨formula,?_⟩
  rw [← (Subgroup.card_eq_iff_eq_top _),Nat.card_zpowers,Nat.card_prod,formula]
  exact (crtEx08FullProductIffCoordinateFull (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    Nat.card_pos Nat.card_pos).trans
    (and_congr (crtEx08GcdDivFull _ _ Nat.card_pos) (crtEx08GcdDivFull _ _ Nat.card_pos))

private def crtEx08Generators (A : Type*) [Group A] := {a : A // orderOf a = Nat.card A}

private theorem crtEx08CountGenerators (A : Type*) [Group A] [Finite A] [IsCyclic A] :
    Nat.card (crtEx08Generators A) = (Nat.card A).totient := by
  classical
  let : Fintype A := Fintype.ofFinite A
  change Nat.card {a : A // orderOf a = Nat.card A} = _
  rw [Nat.card_eq_fintype_card (α := A),Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl

private def crtEx08GeneratorPairsEquiv (co : (Nat.card G).Coprime (Nat.card H)) :
    crtEx08Generators (G × H) ≃ crtEx08Generators G × crtEx08Generators H := by
  have iff (g : G) (h : H) : orderOf (g,h) = Nat.card (G × H) ↔
      orderOf g = Nat.card G ∧ orderOf h = Nat.card H := by
    have gcd := (co.coprime_dvd_left (orderOf_dvd_natCard g)).coprime_dvd_right (orderOf_dvd_natCard h)
    rw [Prod.orderOf_mk,gcd.lcm_eq_mul,Nat.card_prod]
    exact crtEx08FullProductIffCoordinateFull (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g))
      (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard h)) Nat.card_pos Nat.card_pos
  exact {
    toFun := fun a => ⟨⟨a.val.1,((iff _ _).mp a.property).1⟩,⟨a.val.2,((iff _ _).mp a.property).2⟩⟩
    invFun := fun a => ⟨(a.1.val,a.2.val),(iff _ _).mpr ⟨a.1.property,a.2.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem crtEx08TotientByCountingGeneratorPairs [IsCyclic G] [IsCyclic H]
    (co : (Nat.card G).Coprime (Nat.card H)) :
    (Nat.card G * Nat.card H).totient = (Nat.card G).totient * (Nat.card H).totient := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  obtain ⟨h,hh⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  let : IsCyclic (G × H) := (crtEx08TwoCyclicIffCoprime g h hg hh).mpr co
  have counts := (Nat.card_congr (crtEx08GeneratorPairsEquiv (G:=G) (H:=H) co)).trans (Nat.card_prod _ _)
  rw [crtEx08CountGenerators,crtEx08CountGenerators,crtEx08CountGenerators,Nat.card_prod] at counts
  exact counts

end TwoCyclicFactorsExercise

end

section

section CyclicFamilyExercises

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private theorem crtEx07FiniteLcmCharacterization (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] :
    Finset.univ.lcm (fun i => Nat.card (G i)) = (∏ i, Nat.card (G i)) ↔
      Pairwise (fun i j => (Nat.card (G i)).Coprime (Nat.card (G j))) := by
  rw [finiteLcmEqProductIffPairwiseCoprime Finset.univ _ (fun _ _ => Nat.card_pos)]
  constructor
  · intro h i j ne
    exact h (Finset.mem_univ i) (Finset.mem_univ j) ne
  · intro h i _ j _ ne
    exact h ne

theorem crtEx07EqualityForcesEveryOrderAndCoprime (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] (a : ∀ i, G i) :
    Finset.univ.lcm (fun i => orderOf (a i)) = (∏ i, Nat.card (G i)) ↔
      (∀ i, orderOf (a i) = Nat.card (G i)) ∧
        Pairwise (fun i j => (Nat.card (G i)).Coprime (Nat.card (G j))) := by
  constructor
  · intro equality
    obtain ⟨le₁,le₂,le₃,le₄⟩ := crtEx07EqualityChains G a
    have equalityLcm := le_antisymm le₂ (equality ▸ le₁)
    have equalityProd := le_antisymm le₄ (equality ▸ le₃)
    refine ⟨?_,(crtEx07FiniteLcmCharacterization G).mp equalityLcm⟩
    intro i
    have le (j : ι) : orderOf (a j) ≤ Nat.card (G j) := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)
    by_contra he
    have less := Finset.prod_lt_prod₀ (s:=Finset.univ)
      (fun j _ => orderOf_pos (a j)) (fun j _ => le j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le i) he⟩
    exact less.ne equalityProd
  · rintro ⟨h,co⟩
    simp_rw [h]
    exact (crtEx07FiniteLcmCharacterization G).mpr co

theorem crtEx07GeneratorCriterion (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] (a : ∀ i, G i) :
    Subgroup.zpowers a = ⊤ ↔ (∀ i, Subgroup.zpowers (a i) = ⊤) ∧
      Pairwise (fun i j => (Nat.card (G i)).Coprime (Nat.card (G j))) := by
  constructor
  · intro gen
    have card := orderOf_eq_card_of_zpowers_eq_top gen
    rw [crtExOrderOfPiIsCoordinateLcm,Nat.card_pi] at card
    obtain ⟨orders,cop⟩ := (crtEx07EqualityForcesEveryOrderAndCoprime G a).mp card
    exact ⟨fun i => (Subgroup.card_eq_iff_eq_top _).mp ((Nat.card_zpowers _).trans (orders i)),cop⟩
  · rintro ⟨gen,cop⟩
    have orders (i : ι) := orderOf_eq_card_of_zpowers_eq_top (gen i)
    have eq := (crtEx07EqualityForcesEveryOrderAndCoprime G a).mpr ⟨orders,cop⟩
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers,crtExOrderOfPiIsCoordinateLcm,Nat.card_pi]
    exact eq

private theorem crtEx09PrimeSubgroupOfCyclic (A : Type*) [Group A] [Finite A] [IsCyclic A]
    (p : ℕ) (div : p ∣ Nat.card A) : ∃ K : Subgroup A, Nat.card K = p := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  refine ⟨Subgroup.zpowers (a^(orderOf a / p)),?_⟩
  rw [Nat.card_zpowers]
  exact orderOf_pow_orderOf_div (orderOf_pos a).ne' (ha.symm ▸ div)

omit [Fintype ι] in
private theorem crtEx09SingleInjective [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)] (i : ι) :
    Function.Injective (MonoidHom.mulSingle G i) := by
  intro x y he
  simpa only [MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same] using congrFun he i

omit [Fintype ι] in
private theorem crtEx09TwoCoordinateSubgroupsMeetTrivially [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] {i j : ι} (ne : i ≠ j) (A : Subgroup (G i)) (B : Subgroup (G j)) :
    A.map (MonoidHom.mulSingle G i) ⊓ B.map (MonoidHom.mulSingle G j) = ⊥ := by
  apply le_antisymm ?_ bot_le
  rintro _ ⟨⟨a,_,rfl⟩,⟨b,_,h⟩⟩
  apply Subgroup.mem_bot.mpr
  funext k
  by_cases hk : k = i
  · subst k
    rw [← h]
    exact Pi.mulSingle_eq_of_ne ne b
  · exact Pi.mulSingle_eq_of_ne hk a

theorem crtEx09CyclicFactorsBySubgroupUniqueness (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] :
    IsCyclic (∀ i, G i) ↔
      (∀ i, IsCyclic (G i)) ∧
      Pairwise (fun i j => (Nat.card (G i)).Coprime (Nat.card (G j))) := by
  classical
  constructor
  · intro cyc
    let : IsCyclic (∀ i, G i) := cyc
    have factors (i : ι) : IsCyclic (G i) := by
      let intoImage := MonoidHom.ofInjective (crtEx09SingleInjective G i)
      exact isCyclic_of_surjective intoImage.symm intoImage.symm.surjective
    refine ⟨factors,?_⟩
    intro i j ne
    by_contra nc
    obtain ⟨p,hp,pdiv⟩ := Nat.exists_prime_and_dvd (show (Nat.card (G i)).gcd (Nat.card (G j)) ≠ 1 from nc)
    let : ∀ i, IsCyclic (G i) := factors
    obtain ⟨A,hA⟩ := crtEx09PrimeSubgroupOfCyclic (G i) p (pdiv.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨B,hB⟩ := crtEx09PrimeSubgroupOfCyclic (G j) p (pdiv.trans (Nat.gcd_dvd_right _ _))
    let P := A.map (MonoidHom.mulSingle G i)
    let Q := B.map (MonoidHom.mulSingle G j)
    have cp : Nat.card P = p :=
      (Nat.card_congr (A.equivMapOfInjective _ (crtEx09SingleInjective G i)).toEquiv).symm.trans hA
    have cq : Nat.card Q = p :=
      (Nat.card_congr (B.equivMapOfInjective _ (crtEx09SingleInjective G j)).toEquiv).symm.trans hB
    have same : P = Q := (IsCyclic.subgroup_eq_iff_card_eq (H:=P) (K:=Q)).mpr (cp.trans cq.symm)
    have meet : P ⊓ Q = ⊥ := crtEx09TwoCoordinateSubgroupsMeetTrivially G ne A B
    rw [← same,inf_idem] at meet
    rw [meet,Subgroup.card_bot] at cp
    exact hp.ne_one cp.symm
  · rintro ⟨factors,co⟩
    let m (i : ι) := Nat.card (G i)
    let e := (crtEx04CoprimeReductionByCounting m (fun _ => Nat.card_pos) co).toMultiplicative
    let tags : Multiplicative (∀ i, ZMod (m i)) ≃* (∀ i, Multiplicative (ZMod (m i))) :=
      { toFun := fun x i => Multiplicative.ofAdd (x.toAdd i)
        invFun := fun x => Multiplicative.ofAdd (fun i => (x i).toAdd)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let factorsIso := MulEquiv.piCongrRight (fun i => zmodCyclicMulEquiv (factors i))
    let full := (e.trans tags).trans factorsIso
    exact isCyclic_of_surjective full full.surjective

end CyclicFamilyExercises

end

section

section ConcreteApplications

open scoped BigOperators

private theorem crtEx01ApplyTripletReduction (m : Fin 3 → ℕ)
    (cop : Pairwise fun i j => (m i).Coprime (m j))
    (x y : ℤ) (h : ∀ i, x ≡ y [ZMOD (m i : ℤ)]) :
    x ≡ y [ZMOD ((∏ i, m i : ℕ) : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff x y _).mp
  apply crtEx04ReductionInjectiveByKernel m cop
  funext i
  rw [crtEx04ReductionOnIntegers,crtEx04ReductionOnIntegers]
  exact (ZMod.intCast_eq_intCast_iff x y (m i)).mpr (h i)

theorem crtEx01CoprimeSolutionByCRT (x : ℤ) :
    (x ≡ 1 [ZMOD 4]) ∧ (x ≡ 2 [ZMOD 9]) ∧ (x ≡ 3 [ZMOD 5]) ↔ x ≡ 173 [ZMOD 180] := by
  constructor
  · rintro ⟨h₄,h₉,h₅⟩
    let m : Fin 3 → ℕ := ![4,9,5]
    have cop : Pairwise fun i j => (m i).Coprime (m j) := by
      intro i j ne
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
    have checks (i : Fin 3) : x ≡ 173 [ZMOD (m i : ℤ)] := by
      fin_cases i
      · exact h₄.trans (by decide)
      · exact h₉.trans (by decide)
      · exact h₅.trans (by decide)
    exact crtEx01ApplyTripletReduction m cop x 173 checks
  · intro h
    exact (crtEx01CoprimeSolution x).mpr h

theorem crtEx01SharedPrimeSolutionByCRT (x : ℤ) :
    (x ≡ 3 [ZMOD 10]) ∧ (x ≡ 8 [ZMOD 15]) ↔ x ≡ 23 [ZMOD 30] := by
  constructor
  · rintro ⟨h10,h15⟩
    let m : Fin 3 → ℕ := ![2,3,5]
    have cop : Pairwise fun i j => (m i).Coprime (m j) := by
      intro i j ne
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
    have mod2 := (h10.of_dvd (by decide : (2 : ℤ) ∣ 10)).trans (by decide : 3 ≡ 23 [ZMOD 2])
    have mod3 := (h15.of_dvd (by decide : (3 : ℤ) ∣ 15)).trans (by decide : 8 ≡ 23 [ZMOD 3])
    have same := (h15.of_dvd (by decide : (5 : ℤ) ∣ 15)).trans (by decide : 8 ≡ 3 [ZMOD 5])
    have checks (i : Fin 3) : x ≡ 23 [ZMOD (m i : ℤ)] := by
      fin_cases i
      · exact mod2
      · exact mod3
      · exact same.trans (by decide : 3 ≡ 23 [ZMOD 5])
    exact crtEx01ApplyTripletReduction m cop x 23 checks
  · intro h
    exact (crtEx01SharedPrimeSolution x).mpr h

theorem crtEx01CandidatesBelowThirty :
    (∀ x : Fin 30, x.val % 10 = 3 ↔ x.val = 3 ∨ x.val = 13 ∨ x.val = 23) ∧
      (3 : ℕ) % 3 ≠ 2 ∧ (13 : ℕ) % 3 ≠ 2 ∧ (23 : ℕ) % 3 = 2 := by decide

theorem crtEx03ByGcdLcmRegrouping : Nonempty (ZMod 6 × ZMod 4 ≃+ ZMod 12 × ZMod 2) :=
  crtGcdLcmProductIso 6 4 (by decide) (by decide)

end ConcreteApplications

end

section

section GcdSystemLines

/-- Line A lowers both congruences to the common divisor. -/
theorem exercise11LineA (m n : ℕ) (x a b : ℤ)
    (xa : x ≡ a [ZMOD (m : ℤ)]) (xb : x ≡ b [ZMOD (n : ℤ)]) :
    a ≡ b [ZMOD (m.gcd n : ℤ)] := by
  have hm := xa.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left m n))
  have hn := xb.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right m n))
  exact hm.symm.trans hn

/-- Lines B and C give the specified solution from Bézout's coefficients. -/
theorem exercise11LinesBC (m n : ℕ) (a b : ℤ)
    (compat : a ≡ b [ZMOD (m.gcd n : ℤ)]) :
    ∃ t u v : ℤ, a-b = t*(m.gcd n : ℤ) ∧ u*m+v*n=(m.gcd n : ℤ) ∧
      (a-t*u*m ≡ a [ZMOD (m : ℤ)]) ∧ (a-t*u*m ≡ b [ZMOD (n : ℤ)]) := by
  obtain ⟨t,tEq⟩ := compat.symm.dvd
  let u := Int.gcdA m n
  let v := Int.gcdB m n
  have bezout : (m.gcd n : ℤ) = m*u+n*v := Int.gcd_eq_gcd_ab (m : ℤ) n
  have t' : a-b = t*(m.gcd n : ℤ) := tEq.trans (mul_comm _ _)
  have buv : u*m+v*n=(m.gcd n : ℤ) := by rw [bezout,mul_comm u,mul_comm v]
  refine ⟨t,u,v,t',buv,Int.modEq_of_dvd ⟨t*u,by ring⟩,?_⟩
  apply Int.modEq_of_dvd
  refine ⟨-(t*v),?_⟩
  calc
    b - (a-t*u*m) = -(a-b)+t*(u*m) := by ring
    _ = -t*(v*n) := by rw [t',← buv]; ring
    _ = n * (-(t*v)) := by ring

/-- Line D reduces the conditions at any solution to divisibility of the difference. -/
theorem exercise11LineD (m n : ℕ) (x x₀ a b : ℤ)
    (ha : x₀ ≡ a [ZMOD (m : ℤ)]) (hb : x₀ ≡ b [ZMOD (n : ℤ)]) :
    (x ≡ a [ZMOD (m : ℤ)]) ∧ (x ≡ b [ZMOD (n : ℤ)]) ↔
      (m : ℤ) ∣ x-x₀ ∧ (n : ℤ) ∣ x-x₀ := by
  constructor
  · intro ⟨h,j⟩
    exact ⟨(ha.trans h.symm).dvd,(hb.trans j.symm).dvd⟩
  · intro ⟨h,j⟩
    exact ⟨(Int.modEq_of_dvd h).symm.trans ha,(Int.modEq_of_dvd j).symm.trans hb⟩

private theorem crtIntLcmDvd (m n : ℕ) (z : ℤ) :
    (m.lcm n : ℤ) ∣ z ↔ (m : ℤ) ∣ z ∧ (n : ℤ) ∣ z := by
  rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_natCast,Nat.lcm_dvd_iff]

/-- Lines E and F identify the solutions with one residue class modulo the lcm. -/
theorem exercise11LinesEF (m n : ℕ) (x x₀ a b : ℤ)
    (ha : x₀ ≡ a [ZMOD (m : ℤ)]) (hb : x₀ ≡ b [ZMOD (n : ℤ)]) :
    (x ≡ a [ZMOD (m : ℤ)]) ∧ (x ≡ b [ZMOD (n : ℤ)]) ↔
      x ≡ x₀ [ZMOD (m.lcm n : ℤ)] := by
  rw [exercise11LineD m n x x₀ a b ha hb,← crtIntLcmDvd,Int.modEq_comm,Int.modEq_iff_dvd]

theorem exercise11Compatibility (m n : ℕ) (a b : ℤ) :
    (∃ x : ℤ, (x ≡ a [ZMOD (m : ℤ)]) ∧ (x ≡ b [ZMOD (n : ℤ)])) ↔
      a ≡ b [ZMOD (m.gcd n : ℤ)] := by
  constructor
  · rintro ⟨x,ha,hb⟩
    exact exercise11LineA m n x a b ha hb
  · intro c
    obtain ⟨t,u,v,_,_,ha,hb⟩ := exercise11LinesBC m n a b c
    exact ⟨a-t*u*m,ha,hb⟩

theorem exercise11RejectedLines :
    ((2 : ℤ) ∣ 4 ∧ (4 : ℤ) ∣ 4 ∧ ¬ (8 : ℤ) ∣ 4) ∧
      ¬ ∃ u v : ℤ, u*2+v*4 = 1 := by
  refine ⟨by decide,?_⟩
  rintro ⟨u,v,e⟩
  omega

end GcdSystemLines

end

section

section ThreeHundredSixty

noncomputable def exercise12PrimePowerCRT :
    ZMod 360 ≃+* ZMod 8 × ZMod 9 × ZMod 5 :=
  (ZMod.chineseRemainder (m := 8) (n := 45) (by decide)).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.chineseRemainder (m := 9) (n := 5) (by decide)))

theorem exercise12Reduction (x : ℤ) :
    exercise12PrimePowerCRT (x : ZMod 360) = ((x : ZMod 8),(x : ZMod 9),(x : ZMod 5)) :=
  map_intCast exercise12PrimePowerCRT x

theorem exercise12ThreeCoordinates :
    (45 : ZMod 8) = 5 ∧ ((5:ZMod 8)*5=1) ∧
    (40 : ZMod 9) = 4 ∧ ((4:ZMod 9)*7=1) ∧
    (72 : ZMod 5) = 2 ∧ ((2:ZMod 5)*3=1) ∧
    exercise12PrimePowerCRT 225 = (1,0,0) ∧
    exercise12PrimePowerCRT 280 = (0,1,0) ∧
    exercise12PrimePowerCRT 216 = (0,0,1) ∧
    (225 + 280 + 216 : ZMod 360) = 1 ∧ exercise12PrimePowerCRT 1 = (1,1,1) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
  · have c := exercise12Reduction 225
    exact c.trans (by decide)
  · have c := exercise12Reduction 280
    exact c.trans (by decide)
  · have c := exercise12Reduction 216
    exact c.trans (by decide)
  · have c := exercise12Reduction 1
    exact c.trans (by decide)

private abbrev Crt12Generators (A : Type*) [AddGroup A] := {x : A // addOrderOf x = Nat.card A}

private theorem crt12CoprimeGenerator (n : ℕ) [NeZero n] (a : ZMod n) :
    addOrderOf a = Nat.card (ZMod n) ↔ Nat.Coprime a.val n := by
  rw [Nat.card_zmod]
  have ord : addOrderOf a = n/n.gcd a.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact ZMod.addOrderOf_coe _ (NeZero.ne _)
  rw [ord]
  constructor
  · intro eq
    have d := Nat.div_mul_cancel (Nat.gcd_dvd_left n a.val)
    rw [eq] at d
    have c := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (d.trans (Nat.mul_one n).symm)
    rw [Nat.Coprime,Nat.gcd_comm]
    exact c
  · intro cop
    rw [Nat.gcd_comm,show a.val.gcd n = 1 from cop,Nat.div_one]

private theorem crt12CountGenerators (n : ℕ) [NeZero n] :
    Nat.card (Crt12Generators (ZMod n)) = n.totient := by
  let e := Equiv.subtypeEquivRight (crt12CoprimeGenerator n)
  rw [Nat.card_congr (e.trans ZMod.unitsEquivCoprime.symm),Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

private theorem crt12ProductGenerates (x : ZMod 8 × ZMod 9 × ZMod 5) :
    addOrderOf x = Nat.card (ZMod 8 × ZMod 9 × ZMod 5) ↔
      addOrderOf x.1 = Nat.card (ZMod 8) ∧ addOrderOf x.2.1 = Nat.card (ZMod 9) ∧
        addOrderOf x.2.2 = Nat.card (ZMod 5) := by
  have a : addOrderOf x.1 ∣ 8 := by
    have d := addOrderOf_dvd_natCard x.1
    rwa [Nat.card_zmod] at d
  have b : addOrderOf x.2.1 ∣ 9 := by
    have d := addOrderOf_dvd_natCard x.2.1
    rwa [Nat.card_zmod] at d
  have c : addOrderOf x.2.2 ∣ 5 := by
    have d := addOrderOf_dvd_natCard x.2.2
    rwa [Nat.card_zmod] at d
  rw [Nat.card_prod,Nat.card_prod,Nat.card_zmod,Nat.card_zmod,Nat.card_zmod,Prod.addOrderOf,Prod.addOrderOf]
  have ak := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) a)
  have bk := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 9) b)
  have ck := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 5) c)
  exact (by decide : ∀ a : Fin 9, ∀ b : Fin 10, ∀ c : Fin 6, a.val ∣ 8 → b.val ∣ 9 → c.val ∣ 5 →
    (a.val.lcm (b.val.lcm c.val) = 360 ↔ a.val = 8 ∧ b.val = 9 ∧ c.val = 5))
    ⟨_,ak⟩ ⟨_,bk⟩ ⟨_,ck⟩ a b c

private noncomputable def crt12GeneratorMap :
    Crt12Generators (ZMod 360) ≃ Crt12Generators (ZMod 8 × ZMod 9 × ZMod 5) :=
  exercise12PrimePowerCRT.toEquiv.subtypeEquiv (fun x => by
    change addOrderOf x = Nat.card (ZMod 360) ↔
      addOrderOf (exercise12PrimePowerCRT.toAddMonoidHom x) = Nat.card (ZMod 8 × ZMod 9 × ZMod 5)
    rw [addOrderOf_injective exercise12PrimePowerCRT.toAddMonoidHom exercise12PrimePowerCRT.injective x,
      Nat.card_congr exercise12PrimePowerCRT.toEquiv])

private def crt12ProductGen :
    Crt12Generators (ZMod 8 × ZMod 9 × ZMod 5) ≃
      Crt12Generators (ZMod 8) × Crt12Generators (ZMod 9) × Crt12Generators (ZMod 5) where
  toFun x := let h := (crt12ProductGenerates x.val).mp x.property
    (⟨x.val.1,h.1⟩,⟨x.val.2.1,h.2.1⟩,⟨x.val.2.2,h.2.2⟩)
  invFun x := ⟨(x.1.val,x.2.1.val,x.2.2.val),(crt12ProductGenerates _).mpr
    ⟨x.1.property,x.2.1.property,x.2.2.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

private theorem crt12FactorTotients :
    (8 : ℕ).totient=4 ∧ (9 : ℕ).totient=6 ∧ (5 : ℕ).totient=4 := by
  refine ⟨?_,?_,?_⟩
  · exact (Nat.totient_prime_pow_succ Nat.prime_two 2).trans rfl
  · exact (Nat.totient_prime_pow_succ Nat.prime_three 1).trans rfl
  · exact (Nat.totient_prime (by decide : Nat.Prime 5)).trans rfl

theorem exercise12GeneratorCounts :
    Nat.card (Crt12Generators (ZMod 360)) = 96 ∧
      Nat.card (Crt12Generators (ZMod 360)) = 4*6*4 := by
  obtain ⟨e8,e9,e5⟩ := crt12FactorTotients
  constructor
  · rw [crt12CountGenerators,show (360 : ℕ) = 8*(9*5) by rfl,
      Nat.totient_mul (by decide : Nat.Coprime 8 (9*5)),Nat.totient_mul (by decide : Nat.Coprime 9 5),
      e8,e9,e5]
  · rw [Nat.card_congr (crt12GeneratorMap.trans crt12ProductGen),Nat.card_prod,Nat.card_prod,
      crt12CountGenerators,crt12CountGenerators,crt12CountGenerators,e8,e9,e5]

end ThreeHundredSixty

end

section

section AdditiveHomFromGenerator

/-- The subgroup of possible images of one. -/
def exercise14Killed (m n : ℕ) : AddSubgroup (ZMod n) where
  carrier := {y | m • y=0}
  zero_mem' := nsmul_zero m
  add_mem' := by intro a b ha hb; show m • (a+b)=0; rw [nsmul_add,ha,hb,add_zero]
  neg_mem' := by intro a ha; show m • (-a)=0; rw [smul_neg,ha,neg_zero]

def exercise14LinearHom (m n : ℕ) (y : ZMod n) (kills : m • y = 0) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨zmultiplesHom (ZMod n) y,by
    change (m : ℤ) • y = 0
    rwa [natCast_zsmul]⟩

@[simp] theorem exercise14LinearHom_intCast (m n : ℕ) (y : ZMod n) (kills : m • y=0) (t : ℤ) :
    exercise14LinearHom m n y kills (t : ZMod m) = (t : ZMod n)*y := by
  rw [exercise14LinearHom,ZMod.lift_coe]
  change t • y = _
  rw [zsmul_eq_mul]

theorem exercise14MapDeterminedByOne (m n : ℕ) (f : ZMod m →+ ZMod n) (t : ℤ) :
    f (t : ZMod m) = (t : ZMod n)*f 1 := by
  have v : (t : ZMod m) = t • (1 : ZMod m) := by rw [zsmul_eq_mul,mul_one]
  rw [v,map_zsmul,zsmul_eq_mul]

private theorem crt14ImageKilled (m n : ℕ) (f : ZMod m →+ ZMod n) :
    m • f 1 = 0 := by
  have hz : m • (1 : ZMod m) = 0 := by rw [nsmul_eq_mul,mul_one,ZMod.natCast_self]
  rw [← map_nsmul,hz,map_zero]

/-- Evaluation respects pointwise addition and has the explicit inverse x ↦ xy. -/
def exercise14EvaluateAtOne (m n : ℕ) : (ZMod m →+ ZMod n) ≃+ exercise14Killed m n where
  toFun := fun f => ⟨f 1,crt14ImageKilled m n f⟩
  invFun := fun y => exercise14LinearHom m n y.val y.property
  left_inv := by
    intro f
    ext x
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
    exact (exercise14LinearHom_intCast m n _ _ t).trans (exercise14MapDeterminedByOne m n f t).symm
  right_inv := by
    intro y
    apply Subtype.ext
    have e := exercise14LinearHom_intCast m n y.val y.property 1
    rw [Int.cast_one,Int.cast_one,one_mul] at e
    exact e
  map_add' _ _ := rfl

theorem exercise14KilledAreGcdMultiples (m n : ℕ) (n0 : 0 < n) :
    exercise14Killed m n = AddSubgroup.zmultiples ((n / m.gcd n : ℕ) : ZMod n) := by
  let g := m.gcd n
  let a := m/g
  let b := n/g
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ n0
  have gNZ : (g : ℤ) ≠ 0 := by exact_mod_cast gpos.ne'
  have cp : a.Coprime b := Nat.coprime_div_gcd_div_gcd gpos
  have cpi : IsCoprime (b : ℤ) (a : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr cp.symm
  have mEq : (m : ℤ) = g*a := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have nEq : (n : ℤ) = g*b := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have iff (t : ℤ) : m • (t : ZMod n) = 0 ↔ (b : ℤ) ∣ t := by
    rw [← natCast_zsmul,zsmul_eq_mul,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro d
      rw [mEq,nEq,mul_assoc] at d
      exact cpi.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_left gNZ d)
    · intro d
      rw [mEq,nEq,mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right d _)
  apply le_antisymm
  · intro y hy
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨k,hk⟩ := (iff t).mp hy
    exact ⟨k,by change k • (b : ZMod n) = (t : ZMod n); rw [zsmul_eq_mul,hk,Int.cast_mul,Int.cast_natCast,mul_comm]⟩
  · apply AddSubgroup.zmultiples_le.mpr
    change m • (b : ZMod n) = 0
    rw [← Int.cast_natCast]
    exact (iff b).mpr dvd_rfl

theorem exercise14GroupOfHoms (m n : ℕ) (n0 : 0 < n) :
    Nat.card (ZMod m →+ ZMod n) = m.gcd n ∧ IsAddCyclic (ZMod m →+ ZMod n) ∧
      (Subsingleton (ZMod m →+ ZMod n) ↔ m.Coprime n) ∧
      let g := m.gcd n
      ∃ (h : ZMod m →+ ZMod n), h 1 = (n/g : ℕ) ∧ AddSubgroup.zmultiples h = ⊤ := by
  let E := exercise14EvaluateAtOne m n
  let b := n / m.gcd n
  have bn : b ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m n)
  have ndiv : n/b = m.gcd n := by
    have eq : n = m.gcd n*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
    have pos : 0 < b := Nat.pos_of_dvd_of_pos bn n0
    calc
      n/b = (m.gcd n*b)/b := congrArg (· / b) eq
      _ = _ := Nat.mul_div_cancel _ pos
  have ord : addOrderOf (b : ZMod n) = m.gcd n := by
    rw [ZMod.addOrderOf_coe b n0.ne',Nat.gcd_eq_right bn,ndiv]
  have killed := exercise14KilledAreGcdMultiples m n n0
  have card : Nat.card (ZMod m →+ ZMod n) = m.gcd n := by
    rw [Nat.card_congr E.toEquiv,killed,Nat.card_zmultiples,ord]
  let : NeZero n := ⟨n0.ne'⟩
  have fin : Finite (ZMod m →+ ZMod n) := Finite.of_injective E E.injective
  have bm : (b : ZMod n) ∈ exercise14Killed m n := by rw [killed]; exact AddSubgroup.mem_zmultiples _
  let h := E.symm ⟨b,bm⟩
  have E_h : E h = ⟨b,bm⟩ := E.apply_symm_apply _
  have top : AddSubgroup.zmultiples h = ⊤ := by
    apply eq_top_iff.mpr
    intro f _
    have ef : (E f : ZMod n) ∈ AddSubgroup.zmultiples (b : ZMod n) :=
      Eq.mp (congrArg (fun S : AddSubgroup (ZMod n) => (E f : ZMod n) ∈ S) killed) (E f).property
    obtain ⟨k,hk⟩ := ef
    refine ⟨k,E.injective ?_⟩
    change E (k • h) = E f
    rw [map_zsmul,E_h]
    exact Subtype.ext hk
  refine ⟨card,isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨h,top⟩,?_,⟨h,congrArg Subtype.val E_h,top⟩⟩
  constructor
  · intro sub
    rw [Nat.Coprime,← card]
    exact Nat.card_of_subsingleton (0 : ZMod m →+ ZMod n)
  · intro co
    apply Finite.card_le_one_iff_subsingleton.mp
    rw [card,co]

end AdditiveHomFromGenerator

end

section

section PrimePowerSquareRoots
open Arche.Lessons.Homomorphisms.AutOfCyclic

abbrev CrtSquareRoots (n : ℕ) := {x : ZMod n // x^2 = 1}

private theorem crtIntCastSquare (n : ℕ) (x : ℤ) :
    (x : ZMod n)^2 = 1 ↔ (n : ℤ) ∣ x^2-1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_one,sub_eq_zero]

theorem exercise15OddPrimePowerRoots (p k : ℕ) (prime : p.Prime) (odd : Odd p)
    (x : ZMod (p^k)) : x^2=1 ↔ x=1 ∨ x= -1 := by
  constructor
  · intro hx
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
    have d := (crtIntCastSquare (p^k) t).mp hx
    rw [Nat.cast_pow] at d
    rcases autOfCyclicEx04RootsByDifference p prime odd k t d with e|e
    · left
      apply sub_eq_zero.mp
      rw [← Int.cast_one,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact e
    · right
      apply eq_neg_of_add_eq_zero_left
      rw [← Int.cast_one,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact e
  · rintro (rfl|rfl)
    · exact one_pow _
    · exact neg_one_sq

theorem exercise15OddPrimePowerCount (p k : ℕ) (prime : p.Prime) (odd : Odd p) (pos : 0 < k) :
    Nat.card (CrtSquareRoots (p^k)) = 2 := by
  have large : 2 < p^k := by
    have pp : 2 < p := by
      by_contra! h
      have eq : p=2 := le_antisymm h prime.two_le
      exact (by decide : ¬ Odd (2 : ℕ)) (eq ▸ odd)
    exact pp.trans_le (le_self_pow₀ prime.one_lt.le pos.ne')
  have distinct : (1 : ZMod (p^k)) ≠ -1 := by
    intro e
    have zero : (2 : ZMod (p^k)) = 0 := by
      linear_combination e
    have d : p^k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p^k)).mp zero
    exact large.not_ge (Nat.le_of_dvd (by decide) d)
  let f : Bool → CrtSquareRoots (p^k) := fun b =>
    if b then ⟨1,one_pow _⟩ else ⟨-1,neg_one_sq⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      cases a <;> cases b <;> first | rfl | exact (distinct (congrArg Subtype.val e)).elim |
        exact (distinct (congrArg Subtype.val e).symm).elim
    · rintro ⟨x,hx⟩
      rcases (exercise15OddPrimePowerRoots p k prime odd x).mp hx with e|e
      · exact ⟨true,Subtype.ext e.symm⟩
      · exact ⟨false,Subtype.ext e.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_eq_fintype_card.trans (by decide))

private theorem crt15NotDvdByTwoCoprime (t : ℤ) (notTwo : ¬ (2 : ℤ) ∣ t) (k : ℕ) :
    IsCoprime ((2 : ℤ)^k) t := by
  have cp : IsCoprime (2 : ℤ) t := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.Coprime 2 t.natAbs
    rw [Nat.prime_two.coprime_iff_not_dvd]
    exact fun d => notTwo (Int.ofNat_dvd_left.mpr d)
  exact cp.pow_left

private theorem crt15TwoPowerDividesNeighbor (k : ℕ) (big : 3 ≤ k) (t : ℤ)
    (h : ((2 : ℕ)^k : ℤ) ∣ t^2-1) :
    ((2 : ℕ)^(k-1) : ℤ) ∣ t-1 ∨ ((2 : ℕ)^(k-1) : ℤ) ∣ t+1 := by
  have four : (4 : ℤ) ∣ ((2 : ℕ)^k : ℤ) := by
    exact Int.ofNat_dvd.mpr (show (2 : ℕ)^2 ∣ 2^k from pow_dvd_pow 2 (by omega))
  have small := (crtIntCastSquare 4 t).mpr (four.trans h)
  have cases := (by decide : ∀ x : ZMod 4, x^2=1 → x=1 ∨ x=3) (t : ZMod 4) small
  have mul : ((2 : ℕ)^k : ℤ) ∣ (t-1)*(t+1) := by convert h using 1; ring
  have powEq : ((2 : ℕ)^k : ℤ) = 2 * (2 : ℤ)^(k-1) := by
    change (2 : ℤ)^k = 2*2^(k-1)
    rw [← pow_succ',show k-1+1=k by omega]
  have remove (a b : ℤ) (e : (2 : ℤ) ∣ a) (on : ¬ (4 : ℤ) ∣ a)
      (div : ((2 : ℕ)^k : ℤ) ∣ a*b) : ((2 : ℕ)^(k-1) : ℤ) ∣ b := by
    obtain ⟨u,hu⟩ := e
    have notTwo : ¬ (2 : ℤ) ∣ u := by
      rintro ⟨v,hv⟩
      exact on ⟨v,by rw [hu,hv]; ring⟩
    rw [powEq,hu,mul_assoc] at div
    have reduced := Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) div
    have res := (crt15NotDvdByTwoCoprime u notTwo (k-1)).dvd_of_dvd_mul_left reduced
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using res
  rcases cases with a|a
  · have w : t % 4 = 1 := (ZMod.intCast_eq_intCast_iff' t 1 4).mp a
    left
    apply remove (t+1) (t-1)
    · omega
    · omega
    · rwa [mul_comm]
  · have w : t % 4 = 3 := (ZMod.intCast_eq_intCast_iff' t 3 4).mp a
    right
    apply remove (t-1) (t+1)
    · omega
    · omega
    · exact mul

private theorem crt15TwoLifts (k : ℕ) (big : 3 ≤ k) (t a : ℤ)
    (d : ((2 : ℕ)^(k-1) : ℤ) ∣ t-a) :
    (t : ZMod (2^k)) = (a : ZMod (2^k)) ∨
      (t : ZMod (2^k)) = (a : ZMod (2^k)) + 2^(k-1) := by
  let q := (2 : ℕ)^(k-1)
  have twice : (2 : ℕ)^k = 2*q := by rw [← pow_succ',show k-1+1=k by omega]
  have annihilates : (2 : ZMod (2^k)) * (q : ZMod (2^k)) = 0 := by
    simpa only [twice,Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2^k)
  obtain ⟨u,hu⟩ := d
  change t-a = (q : ℤ)*u at hu
  have e : u = 2*(u/2)+u%2 := by omega
  have h : t = a + (q : ℤ)*(2*(u/2)+u%2) := by rw [← e]; omega
  have z : (t : ZMod (2^k)) = (a : ZMod (2^k)) + (q : ZMod (2^k)) * ((u%2 : ℤ) : ZMod (2^k)) := by
    calc
      _ = ((a + (q : ℤ)*(2*(u/2)+u%2) : ℤ) : ZMod (2^k)) := congrArg (Int.cast : ℤ → ZMod (2^k)) h
      _ = (a : ZMod (2^k)) + (q : ZMod (2^k))*((2 : ZMod (2^k))*((u/2 : ℤ) : ZMod (2^k))) +
          (q : ZMod (2^k))*((u%2 : ℤ) : ZMod (2^k)) := by push_cast; ring
      _ = _ := by
        rw [← mul_assoc, mul_comm (q : ZMod (2^k)) 2,annihilates,zero_mul,add_zero]
  have cases : u%2 = 0 ∨ u%2 = 1 := by omega
  rcases cases with h|h
  · left
    rw [z,h,Int.cast_zero,mul_zero,add_zero]
  · right
    rw [z,h,Int.cast_one,mul_one,Nat.cast_pow,Nat.cast_ofNat]

/-- Divide the even neighbours by two first, then use the two lifts of each sign. -/
theorem exercise15TwoPowerRoots (k : ℕ) (big : 3 ≤ k) (x : ZMod (2^k)) :
    x^2 = 1 ↔ x = 1 ∨ x = -1 ∨ x = 1+2^(k-1) ∨ x = -1+2^(k-1) := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
    rcases crt15TwoPowerDividesNeighbor k big t ((crtIntCastSquare _ t).mp h) with e|e
    · rcases crt15TwoLifts k big t 1 e with h|h
      · exact Or.inl (h.trans Int.cast_one)
      · exact Or.inr (Or.inr (Or.inl (by simpa only [Int.cast_one] using h)))
    · have e' : ((2 : ℕ)^(k-1) : ℤ) ∣ t-(-1) := by simpa only [sub_neg_eq_add] using e
      rcases crt15TwoLifts k big t (-1) e' with h|h
      · exact Or.inr (Or.inl (by simpa only [Int.cast_neg,Int.cast_one] using h))
      · exact Or.inr (Or.inr (Or.inr (by simpa only [Int.cast_neg,Int.cast_one] using h)))
  · intro h
    let q := (2 : ZMod (2^k))^(k-1)
    have twice : 2*q=0 := by
      rw [← pow_succ',show k-1+1=k by omega]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^k)
    have qs : q^2=0 := by
      have e : q=2*(2 : ZMod (2^k))^(k-2) := by
        change (2 : ZMod (2^k))^(k-1)=_
        rw [← pow_succ',show k-2+1=k-1 by omega]
      calc
        q^2 = q*q := pow_two _
        _ = q*(2*(2 : ZMod (2^k))^(k-2)) := congrArg (q*·) e
        _ = (2*q)*(2 : ZMod (2^k))^(k-2) := by rw [← mul_assoc,mul_comm q 2]
        _ = 0 := by rw [twice,zero_mul]
    rcases h with rfl|rfl|rfl|rfl
    · exact one_pow _
    · exact neg_one_sq
    · change (1+q)^2=1
      calc
        _ = 1+2*q+q^2 := by ring
        _ = 1 := by rw [twice,qs,add_zero,add_zero]
    · change (-1+q)^2=1
      calc
        _ = 1-2*q+q^2 := by ring
        _ = 1 := by rw [twice,qs,add_zero,sub_zero]

private theorem crt15ExactFourLifts (k : ℕ) (large : 3 ≤ k) :
    Nat.card (CrtSquareRoots (2^k)) = 4 := by
  let q := (2 : ℕ)^(k-1)
  have size : (2 : ℕ)^k = 2*q := by rw [← pow_succ',show k-1+1=k by omega]
  have low : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k-1 by omega)
  let t : Fin 4 → ℕ := ![1,2*q-1,1+q,q-1]
  have bound (i : Fin 4) : t i < (2 : ℕ)^k := by
    rw [size]
    fin_cases i <;> simp [t] <;> omega
  have inj : Function.Injective t := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [t] at e ⊢ <;> omega
  have neg : ((2*q-1 : ℕ) : ZMod (2^k)) = -1 := by
    rw [Nat.cast_sub (by omega),← size,ZMod.natCast_self,Nat.cast_one,zero_sub]
  have plus : ((1+q : ℕ) : ZMod (2^k)) = 1+2^(k-1) := by
    simp only [Nat.cast_add,Nat.cast_one,q,Nat.cast_pow,Nat.cast_ofNat]
  have negPlus : ((q-1 : ℕ) : ZMod (2^k)) = -1+2^(k-1) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_eq_neg_add]
    simp only [q,Nat.cast_pow,Nat.cast_ofNat]
  have valid (i : Fin 4) : ((t i : ℕ) : ZMod (2^k))^2 = 1 := by
    apply (exercise15TwoPowerRoots k large _).mpr
    fin_cases i
    · exact Or.inl (Nat.cast_one : ((1 : ℕ) : ZMod (2^k)) = 1)
    · exact Or.inr (Or.inl neg)
    · exact Or.inr (Or.inr (Or.inl plus))
    · exact Or.inr (Or.inr (Or.inr negPlus))
  let f : Fin 4 → CrtSquareRoots (2^k) := fun i => ⟨t i,valid i⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      apply inj
      have eq := congrArg (fun z : CrtSquareRoots (2^k) => z.val.val) e
      change ((t i : ZMod (2^k))).val = ((t j : ZMod (2^k))).val at eq
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (bound i),ZMod.val_natCast,Nat.mod_eq_of_lt (bound j)] at eq
      exact eq
    · rintro ⟨x,hx⟩
      rcases (exercise15TwoPowerRoots k large _).mp hx with h|h|h|h
      · exact ⟨0,Subtype.ext ((Nat.cast_one : ((1 : ℕ) : ZMod (2^k)) = 1).trans h.symm)⟩
      · exact ⟨1,Subtype.ext (neg.trans h.symm)⟩
      · exact ⟨2,Subtype.ext (plus.trans h.symm)⟩
      · exact ⟨3,Subtype.ext (negPlus.trans h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_fin]

theorem exercise15TwoPowerCount (k : ℕ) :
    Nat.card (CrtSquareRoots (2^k)) = if k ≤ 1 then 1 else if k = 2 then 2 else 4 := by
  rcases k with _|_|_|k
  · exact Nat.card_eq_fintype_card.trans (by decide)
  · exact Nat.card_eq_fintype_card.trans (by decide)
  · exact Nat.card_eq_fintype_card.trans (by decide)
  · have kbig : 3 ≤ k+1+1+1 := by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact crt15ExactFourLifts _ kbig

end PrimePowerSquareRoots

end

section

section GlobalSquareRootCounts
open Arche.Lessons.Homomorphisms.AutOfCyclic
open scoped BigOperators

private def crt15TwoContribution (a : ℕ) : ℕ := if a ≤ 1 then 1 else if a=2 then 2 else 4

private theorem crt15CoprimeToOddPart (p e : ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (prime : p.Prime) (ps : p ∉ s) (oddPrime : ∀ q ∈ s, q.Prime) :
    (p^e).Coprime (∏ q ∈ s, q^b q) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes _ _ prime (oddPrime q hq) (fun ez => ps (ez ▸ hq))

private theorem crt15OddPartCount (s : Finset ℕ) (b : ℕ → ℕ)
    (primes : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < b p) :
    Nat.card (CrtSquareRoots (∏ p ∈ s,p^b p)) = 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.card_empty,pow_zero,ite_eq_left (by decide : (0 : ℕ) ≤ 1)] using exercise15TwoPowerCount 0
  | @insert p s hp ih =>
    have smaller (q : ℕ) (qmem : q ∈ s) := primes q (Finset.mem_insert_of_mem qmem)
    obtain ⟨prime,odd,pos⟩ := primes p (Finset.mem_insert_self _ _)
    have cp := crt15CoprimeToOddPart p (b p) s b prime hp (fun q hq => (smaller q hq).1)
    rw [Finset.prod_insert hp,Finset.card_insert_of_notMem hp]
    have eq := acExercise18RootsMultiply cp 2
    change Nat.card (CrtSquareRoots (p^b p * ∏ q ∈ s,q^b q)) =
      Nat.card (CrtSquareRoots (p^b p)) * Nat.card (CrtSquareRoots (∏ q ∈ s,q^b q)) at eq
    rw [eq,exercise15OddPrimePowerCount p (b p) prime odd pos,ih smaller,pow_succ']

theorem exercise15CountByPrimeFactors (a : ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (primes : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < b p) :
    let n := 2^a * ∏ p ∈ s,p^b p
    Nat.card (CrtSquareRoots n) = crt15TwoContribution a * 2^s.card ∧
      ∃ k : ℕ, Nat.card (CrtSquareRoots n) = 2^k := by
  intro n
  have twoNot : 2 ∉ s := fun hs => (by decide : ¬ Odd (2 : ℕ)) (primes 2 hs).2.1
  have cp := crt15CoprimeToOddPart 2 a s b Nat.prime_two twoNot (fun p hp => (primes p hp).1)
  have eq := acExercise18RootsMultiply cp 2
  change Nat.card (CrtSquareRoots n) =
    Nat.card (CrtSquareRoots (2^a)) * Nat.card (CrtSquareRoots (∏ p ∈ s,p^b p)) at eq
  rw [exercise15TwoPowerCount,crt15OddPartCount s b primes] at eq
  refine ⟨eq,?_⟩
  rw [eq]
  by_cases le : a≤1
  · rw [ite_eq_left le,one_mul]
    exact ⟨s.card,rfl⟩
  · rw [ite_eq_right le]
    by_cases two : a=2
    · exact ⟨s.card+1,by rw [ite_eq_left two,pow_succ']⟩
    · exact ⟨s.card+2,by rw [ite_eq_right two,pow_add,mul_comm]; rfl⟩

private theorem crt15EvenPowerOccurs (a : ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (primes : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < b p) (e : ℕ)
    (div : 2^e ∣ 2^a * ∏ p ∈ s,p^b p) : e ≤ a := by
  have twoNot : 2 ∉ s := fun hs => (by decide : ¬ Odd (2 : ℕ)) (primes 2 hs).2.1
  have cp := crt15CoprimeToOddPart 2 e s b Nat.prime_two twoNot (fun p hp => (primes p hp).1)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (cp.dvd_of_dvd_mul_right div)

private theorem crt15OddPrimeOccurs (a : ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (primes : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < b p)
    {p : ℕ} (pPrime : p.Prime) (odd : Odd p) (div : p ∣ 2^a * ∏ q ∈ s,q^b q) : p ∈ s := by
  by_contra ps
  have ne : p ≠ 2 := fun e => (by decide : ¬ Odd (2 : ℕ)) (e ▸ odd)
  have c1 : p.Coprime (2^a) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 a pPrime Nat.prime_two ne
  have c2 := crt15CoprimeToOddPart p 1 s b pPrime ps (fun q hq => (primes q hq).1)
  rw [pow_one] at c2
  exact (pPrime.coprime_iff_not_dvd.mp (c1.mul_right c2)) div

theorem exercise15UnitGroupNotCyclic (a : ℕ) (s : Finset ℕ) (b : ℕ → ℕ)
    (primes : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < b p) :
    let n := 2^a * ∏ p ∈ s,p^b p
    (8 ∣ n ∨ (∃ p q, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) ∨
      (4 ∣ n ∧ ∃ p, p.Prime ∧ Odd p ∧ p ∣ n)) → ¬ IsCyclic (ZMod n)ˣ := by
  intro n h cy
  have positive : 0 < n := by
    apply Nat.mul_pos (by positivity)
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (primes p hp).1.pos _
  have small := (acExercise18AtMostTwoIffCyclic n positive).mpr cy
  change Nat.card (CrtSquareRoots n) ≤ 2 at small
  rw [(exercise15CountByPrimeFactors a s b primes).1] at small
  have positive2 : 1 ≤ crt15TwoContribution a := by unfold crt15TwoContribution; split_ifs <;> decide
  have high : 4 ≤ crt15TwoContribution a * 2^s.card := by
    rcases h with eight|two|four
    · have ge := crt15EvenPowerOccurs a s b primes 3 eight
      have c : crt15TwoContribution a = 4 := by unfold crt15TwoContribution; split_ifs <;> omega
      rw [c]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    · obtain ⟨p,q,hp,hq,op,oq,ne,dp,dq⟩ := two
      have mp := crt15OddPrimeOccurs a s b primes hp op dp
      have mq := crt15OddPrimeOccurs a s b primes hq oq dq
      have ss : ({p,q} : Finset ℕ) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact mp
        · exact mq
      have bound := Finset.card_le_card ss
      rw [Finset.card_pair ne] at bound
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) bound).trans
        (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt positive2))
    · obtain ⟨d,p,hp,op,dp⟩ := four
      have ge := crt15EvenPowerOccurs a s b primes 2 d
      have c : 2 ≤ crt15TwoContribution a := by unfold crt15TwoContribution; split_ifs <;> omega
      have one : 1 ≤ s.card := Finset.card_pos.mpr ⟨p,crt15OddPrimeOccurs a s b primes hp op dp⟩
      exact Nat.mul_le_mul c (Nat.pow_le_pow_right (by decide : 0 < 2) one)
  omega

private theorem crt15UseFactorization (n : ℕ) (n0 : 0 < n) :
    let a := n.factorization 2
    let s := n.primeFactors.erase 2
    n = 2^a * ∏ p ∈ s,p^(n.factorization p) ∧
      ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
  intro a s
  have full := Nat.prod_primeFactors_pow_factorization n0.ne'
  refine ⟨?_,?_⟩
  · by_cases two : 2 ∈ n.primeFactors
    · exact full.trans (Finset.mul_prod_erase _ _ two).symm
    · have unused : n.factorization 2 = 0 := by
        by_contra e
        exact two (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
      have er : s = n.primeFactors := Finset.erase_eq_of_notMem two
      change n = 2^(n.factorization 2) * ∏ p ∈ s,p^(n.factorization p)
      rw [er,unused,pow_zero,one_mul]
      exact full
  · intro p hp
    have mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have prime := Nat.prime_of_mem_primeFactors mem
    have ne := Finset.ne_of_mem_erase hp
    have nz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (show p ∈ n.factorization.support from Nat.support_factorization n ▸ mem)
    exact ⟨prime,prime.odd_of_ne_two ne,Nat.pos_of_ne_zero nz⟩

theorem exercise15SquareRootsCount (n : ℕ) (n0 : 0 < n) :
    Nat.card (CrtSquareRoots n) =
      crt15TwoContribution (n.factorization 2) * 2^(n.primeFactors.erase 2).card ∧
      ∃ k : ℕ, Nat.card (CrtSquareRoots n) = 2^k := by
  obtain ⟨factor,primes⟩ := crt15UseFactorization n n0
  obtain ⟨cnt,pow⟩ := exercise15CountByPrimeFactors (n.factorization 2) (n.primeFactors.erase 2)
    n.factorization primes
  have e := congrArg (fun m => Nat.card (CrtSquareRoots m)) factor
  exact ⟨e.trans cnt, pow.imp (fun _ h => e.trans h)⟩

theorem exercise15UnitsNoncyclicByDivisibility (n : ℕ) (n0 : 0 < n)
    (test : 8 ∣ n ∨ (∃ p q, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) ∨
      (4 ∣ n ∧ ∃ p, p.Prime ∧ Odd p ∧ p ∣ n)) : ¬ IsCyclic (ZMod n)ˣ := by
  obtain ⟨factor,primes⟩ := crt15UseFactorization n n0
  have := exercise15UnitGroupNotCyclic (n.factorization 2) (n.primeFactors.erase 2) n.factorization primes
  have p := this (Eq.mp (congrArg (fun m =>
    8 ∣ m ∨ (∃ p q, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) ∨
      (4 ∣ m ∧ ∃ p, p.Prime ∧ Odd p ∧ p ∣ m)) factor) test)
  exact factor.symm ▸ p

end GlobalSquareRootCounts

end

section

section SubgroupProductCounts
open Subgroup

private noncomputable def crt16SubgroupProducts {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (cp : (Nat.card G).Coprime (Nat.card H)) :
    Subgroup G × Subgroup H ≃ Subgroup (G × H) := by
  let f : Subgroup G × Subgroup H → Subgroup (G × H) := fun x => x.1.prod x.2
  have a (A : Subgroup G) (B : Subgroup H) : (A.prod B).map (MonoidHom.fst G H) = A := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy.1,fun hx => ⟨(x,1),⟨hx,B.one_mem⟩,rfl⟩⟩
  have b (A : Subgroup G) (B : Subgroup H) : (A.prod B).map (MonoidHom.snd G H) = B := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy.2,fun hx => ⟨(1,x),⟨A.one_mem,hx⟩,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨A,B⟩ ⟨C,D⟩ e
    have e₁ := congrArg (fun S : Subgroup (G × H) => S.map (MonoidHom.fst G H)) e
    have e₂ := congrArg (fun S : Subgroup (G × H) => S.map (MonoidHom.snd G H)) e
    change (A.prod B).map _ = (C.prod D).map _ at e₁ e₂
    exact Prod.ext ((a A B).symm.trans (e₁.trans (a C D))) ((b A B).symm.trans (e₂.trans (b C D)))
  · intro S
    exact ⟨(S.map (MonoidHom.fst G H),S.map (MonoidHom.snd G H)),(coprimeProductSubgroupSplit cp S).symm⟩

private abbrev Crt16C (n : ℕ) := Multiplicative (ZMod n)

private noncomputable def crt16CyclicSubgroups (n : ℕ) [NeZero n] :
    Subgroup (Crt16C n) ≃ {d : ℕ // d ∈ n.divisors} := by
  let f : Subgroup (Crt16C n) → {d : ℕ // d ∈ n.divisors} := fun S =>
    ⟨Nat.card S,Nat.mem_divisors.mpr ⟨by
      have d := S.card_subgroup_dvd_card
      change Nat.card S ∣ Nat.card (ZMod n) at d
      rwa [Nat.card_zmod] at d,NeZero.ne _⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro S T eq
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (congrArg Subtype.val eq)
  · rintro ⟨d,hd⟩
    have dn := (Nat.mem_divisors.mp hd).1
    have nd : n/d ∣ n := Nat.div_dvd_of_dvd dn
    let x : Crt16C n := Multiplicative.ofAdd ((n/d : ℕ) : ZMod n)
    refine ⟨zpowers x,Subtype.ext ?_⟩
    change Nat.card (zpowers x)=d
    rw [Nat.card_zpowers]
    change addOrderOf ((n/d : ℕ) : ZMod n)=d
    rw [ZMod.addOrderOf_coe _ (NeZero.ne n),Nat.gcd_eq_right nd]
    have eq : n = d*(n/d) := (Nat.mul_div_cancel' dn).symm
    have divpos := Nat.pos_of_dvd_of_pos nd (NeZero.pos n)
    exact (congrArg (· / (n/d)) eq).trans (Nat.mul_div_cancel _ divpos)

private theorem crt16CyclicSubgroupCount (n : ℕ) [NeZero n] :
    Nat.card (Subgroup (Crt16C n)) = n.divisors.card := by
  rw [Nat.card_congr (crt16CyclicSubgroups n),← Finset.coe_sort_coe, Nat.card_coe_set_eq,Set.ncard_coe_finset]

private abbrev Crt16S3 := Equiv.Perm (Fin 3)
private def crt16Cycle : Crt16S3 := Equiv.swap 0 1 * Equiv.swap 1 2
private def crt16S3SubgroupTable (i : Fin 6) : Finset Crt16S3 :=
  ![{1},{1,Equiv.swap 0 1},{1,Equiv.swap 0 2},{1,Equiv.swap 1 2},
    {1,crt16Cycle,crt16Cycle⁻¹},Finset.univ] i

private def crt16S3Subgroup (i : Fin 6) : Subgroup Crt16S3 where
  carrier := crt16S3SubgroupTable i
  one_mem' := (by decide : ∀ i, 1 ∈ crt16S3SubgroupTable i) i
  mul_mem' := fun {a b} => (by decide : ∀ i a b, a ∈ crt16S3SubgroupTable i →
    b ∈ crt16S3SubgroupTable i → a*b ∈ crt16S3SubgroupTable i) i a b
  inv_mem' := fun {a} => (by decide : ∀ i a, a ∈ crt16S3SubgroupTable i →
    a⁻¹ ∈ crt16S3SubgroupTable i) i a

set_option maxHeartbeats 900000 in
private theorem crt16S3Count : Nat.card (Subgroup Crt16S3) = 6 := by
  have covers : ∀ S ∈ (Finset.univ : Finset Crt16S3).powerset, 1 ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) → ∃ i : Fin 6, S = crt16S3SubgroupTable i := by decide
  classical
  have different : ∀ i j, crt16S3SubgroupTable i = crt16S3SubgroupTable j → i=j := by decide
  have bij : Function.Bijective crt16S3Subgroup := by
    constructor
    · intro i j e
      exact different i j (Finset.coe_injective (congrArg (fun H : Subgroup Crt16S3 => (H : Set Crt16S3)) e))
    · intro H
      let S := (H : Set Crt16S3).toFinset
      obtain ⟨i,e⟩ := covers S (Finset.mem_powerset.mpr (Finset.subset_univ _))
        (Set.mem_toFinset.mpr H.one_mem)
        (fun a ha b hb => Set.mem_toFinset.mpr (H.div_mem (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)))
      refine ⟨i,SetLike.coe_injective ?_⟩
      change (crt16S3SubgroupTable i : Set Crt16S3) = H
      rw [← e,Set.coe_toFinset]
  rw [← Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_fin]

private theorem crt16GroupSize (n : ℕ) : Nat.card (Crt16C n) = n := Nat.card_zmod n

theorem exercise16ProductSubgroupCounts :
    (Nat.card (Subgroup (Crt16C 4 × Crt16C 9)) = 9 ∧
      ∀ S : Subgroup (Crt16C 4 × Crt16C 9), ∃ A B, S = Subgroup.prod A B) ∧
    (Nat.card (Subgroup (Crt16S3 × Crt16C 5)) = 12 ∧
      ∀ S : Subgroup (Crt16S3 × Crt16C 5), ∃ A B, S = Subgroup.prod A B) ∧
    Nat.card (Subgroup (Crt16C 36)) = 9 := by
  have s3 : Nat.card Crt16S3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  have first : (Nat.card (Crt16C 4)).Coprime (Nat.card (Crt16C 9)) := by
    rw [crt16GroupSize,crt16GroupSize]
    decide
  have second : (Nat.card Crt16S3).Coprime (Nat.card (Crt16C 5)) := by
    rw [s3,crt16GroupSize]
    decide
  refine ⟨⟨?_,fun S => ⟨_,_,coprimeProductSubgroupSplit first S⟩⟩,
    ⟨?_,fun S => ⟨_,_,coprimeProductSubgroupSplit second S⟩⟩,?_⟩
  · rw [← Nat.card_congr (crt16SubgroupProducts first),Nat.card_prod,
      crt16CyclicSubgroupCount,crt16CyclicSubgroupCount]
    decide
  · rw [← Nat.card_congr (crt16SubgroupProducts second),Nat.card_prod,
      crt16S3Count,crt16CyclicSubgroupCount]
    decide
  · rw [crt16CyclicSubgroupCount]
    decide

end SubgroupProductCounts

end

section

section CyclicQuotientsOfProducts

private def crt18MapThirtySix : ZMod 12 × ZMod 18 →+ ZMod 36 :=
  (exercise14LinearHom 12 36 3 (by decide)).coprod (exercise14LinearHom 18 36 2 (by decide))

theorem exercise18MapThirtySixByRepresentatives (a b : ℤ) :
    crt18MapThirtySix ((a : ZMod 12),(b : ZMod 18)) = ((3*a+2*b : ℤ) : ZMod 36) := by
  change exercise14LinearHom 12 36 3 (by decide) (a : ZMod 12) +
    exercise14LinearHom 18 36 2 (by decide) (b : ZMod 18) = _
  rw [exercise14LinearHom_intCast,exercise14LinearHom_intCast]
  push_cast
  ring

theorem exercise18MapHitsOne : crt18MapThirtySix (1,17) = 1 :=
  (exercise18MapThirtySixByRepresentatives 1 17).trans (by decide)

theorem exercise18SurjectionThirtySix : Function.Surjective crt18MapThirtySix := by
  intro x
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
  refine ⟨t • (1,17),?_⟩
  rw [map_zsmul,exercise18MapHitsOne,zsmul_eq_mul,mul_one]

theorem exercise18OrderDivisibility {m n k : ℕ} (f : ZMod m × ZMod n →+ ZMod k)
    (onto : Function.Surjective f) : k ∣ m.lcm n := by
  obtain ⟨x,hx⟩ := onto 1
  have fm : k ∣ addOrderOf x := by
    have d := addOrderOf_map_dvd f x
    rwa [hx,ZMod.addOrderOf_one] at d
  have each (r : ℕ) (u : ZMod r) : addOrderOf u ∣ r :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
  have order : addOrderOf x ∣ m.lcm n := by
    rw [Prod.addOrderOf]
    exact Nat.lcm_dvd ((each m x.1).trans (Nat.dvd_lcm_left _ _))
      ((each n x.2).trans (Nat.dvd_lcm_right _ _))
  exact fm.trans order

theorem exercise18NoSurjectionTwentyFour :
    ¬ ∃ (f : ZMod 12 × ZMod 18 →+ ZMod 24), Function.Surjective f := by
  rintro ⟨f,s⟩
  exact (by decide : ¬ (24 : ℕ) ∣ Nat.lcm 12 18) (exercise18OrderDivisibility f s)

theorem exercise18CyclicQuotientsByProjection (m n k : ℕ) (mpos : 0 < m) (npos : 0 < n) :
    (∃ (f : ZMod m × ZMod n →+ ZMod k), Function.Surjective f) ↔ k ∣ m.lcm n := by
  constructor
  · rintro ⟨f,onto⟩
    exact exercise18OrderDivisibility f onto
  · intro d
    obtain ⟨straight⟩ := crtGcdLcmProductIso m n mpos npos
    let e := straight.trans AddEquiv.prodComm
    let proj := AddMonoidHom.snd (ZMod (m.gcd n)) (ZMod (m.lcm n))
    let reduce := ZMod.castHom d (ZMod k)
    have surj : Function.Surjective reduce := by
      intro x
      obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
      exact ⟨t,map_intCast reduce t⟩
    exact ⟨reduce.toAddMonoidHom.comp (proj.comp e.toAddMonoidHom),
      surj.comp (Prod.snd_surjective.comp e.surjective)⟩

end CyclicQuotientsOfProducts

end

section

section DiagonalObstruction
open Subgroup

/-- Two elements of the same prime order span a subgroup too small to be a product. -/
theorem exercise19PrimeDiagonalNotProduct {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {p : ℕ} (prime : p.Prime) (g : G) (h : H) (gord : orderOf g = p) (hord : orderOf h = p) :
    ¬ ∃ (A : Subgroup G) (B : Subgroup H), zpowers (g,h) = A.prod B := by
  rintro ⟨A,B,e⟩
  have pair : (g,h) ∈ A.prod B := e ▸ mem_zpowers (g,h)
  have a : p ≤ Nat.card A := by
    have d := Nat.card_le_card_of_injective (Subgroup.inclusion (zpowers_le.mpr pair.1))
      (Subgroup.inclusion_injective _)
    rwa [Nat.card_zpowers,gord] at d
  have b : p ≤ Nat.card B := by
    have d := Nat.card_le_card_of_injective (Subgroup.inclusion (zpowers_le.mpr pair.2))
      (Subgroup.inclusion_injective _)
    rwa [Nat.card_zpowers,hord] at d
  have order : Nat.card (zpowers (g,h)) = p := by
    rw [Nat.card_zpowers,Prod.orderOf_mk,gord,hord,Nat.lcm_self]
  have prod : Nat.card (A.prod B : Subgroup (G × H)) = Nat.card A*Nat.card B := by
    exact (Nat.card_congr (Subgroup.prodEquiv A B).toEquiv).trans (Nat.card_prod _ _)
  rw [e,prod] at order
  have bound : p*p ≤ Nat.card A*Nat.card B := Nat.mul_le_mul a b
  rw [order] at bound
  exact (not_le_of_gt (by nlinarith [prime.one_lt] : p < p*p)) bound

theorem exercise19ProductsForceCoprime {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (all : ∀ L : Subgroup (G × H), ∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) :
    (Nat.card G).Coprime (Nat.card H) := by
  by_contra ng
  have ne : (Nat.card G).gcd (Nat.card H) ≠ 1 := ng
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ne
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,gord⟩ := exists_prime_orderOf_dvd_card' p (pd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨h,hord⟩ := exists_prime_orderOf_dvd_card' p (pd.trans (Nat.gcd_dvd_right _ _))
  exact exercise19PrimeDiagonalNotProduct hp g h gord hord (all _)

theorem exercise19KleinDiagonal :
    ¬ ∃ (A B : Subgroup (Multiplicative (ZMod 2))),
      zpowers ((Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)),
        (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))) = A.prod B :=
  exercise19PrimeDiagonalNotProduct Nat.prime_two _ _ (ZMod.addOrderOf_one 2) (ZMod.addOrderOf_one 2)

end DiagonalObstruction

end

section

section ProductModulusFibres
open AddSubgroup

/-- Coordinate reduction from the product modulus, before making a coprimality assumption. -/
def exercise20Theta (m n : ℕ) : ZMod (m*n) →+ ZMod m × ZMod n :=
  (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toAddMonoidHom.prod
    (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toAddMonoidHom

theorem exercise20ThetaCast (m n : ℕ) (t : ℤ) :
    exercise20Theta m n (t : ZMod (m*n)) = ((t : ZMod m),(t : ZMod n)) := by
  apply Prod.ext
  · exact map_intCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)) t
  · exact map_intCast (ZMod.castHom (dvd_mul_left n m) (ZMod n)) t

private def crt20Difference (m n : ℕ) : ZMod m × ZMod n →+ ZMod (m.gcd n) :=
  (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n))).toAddMonoidHom.coprod
    (-(ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n))).toAddMonoidHom)

private theorem crt20DifferenceCast (m n : ℕ) (a b : ℤ) :
    crt20Difference m n ((a : ZMod m),(b : ZMod n)) = ((a-b : ℤ) : ZMod (m.gcd n)) := by
  change (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n))) (a : ZMod m) +
    -(ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n))) (b : ZMod n) = _
  rw [map_intCast,map_intCast,Int.cast_sub,sub_eq_add_neg]

private theorem crt20Compatibility (m n : ℕ) (a b : ℤ) :
    ((a : ZMod m),(b : ZMod n)) ∈ (exercise20Theta m n).range ↔
      a ≡ b [ZMOD (m.gcd n : ℤ)] := by
  rw [← exercise11Compatibility m n a b]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective y
    rw [exercise20ThetaCast] at e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    refine ⟨t,Int.modEq_of_dvd ?_,Int.modEq_of_dvd ?_⟩
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a-t) m).mp
      rw [Int.cast_sub,sub_eq_zero]
      exact e₁.symm
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b-t) n).mp
      rw [Int.cast_sub,sub_eq_zero]
      exact e₂.symm
  · rintro ⟨t,tm,tn⟩
    refine ⟨t,?_⟩
    rw [exercise20ThetaCast]
    apply Prod.ext
    · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-t) m).mpr tm.dvd
      rwa [Int.cast_sub,sub_eq_zero,eq_comm] at h
    · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (b-t) n).mpr tn.dvd
      rwa [Int.cast_sub,sub_eq_zero,eq_comm] at h

theorem exercise20ImageIffCompatible (m n : ℕ) (a b : ℤ) :
    ((a : ZMod m),(b : ZMod n)) ∈ (exercise20Theta m n).range ↔
      a ≡ b [ZMOD (m.gcd n : ℤ)] := crt20Compatibility m n a b

private theorem crt20Kernel (m n : ℕ) :
    (exercise20Theta m n).ker = zmultiples ((m.lcm n : ℕ) : ZMod (m*n)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
    change exercise20Theta m n (t : ZMod (m*n)) = 0 at hx
    rw [exercise20ThetaCast] at hx
    have hm : (m : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.fst hx)
    have hn : (n : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.snd hx)
    obtain ⟨k,e⟩ := (crtIntLcmDvd m n t).mpr ⟨hm,hn⟩
    refine ⟨k,?_⟩
    change k • ((m.lcm n : ℕ) : ZMod (m*n)) = (t : ZMod (m*n))
    rw [zsmul_eq_mul,e,Int.cast_mul,Int.cast_natCast]
    exact mul_comm _ _
  · apply zmultiples_le.mpr
    change exercise20Theta m n ((m.lcm n : ℕ) : ZMod (m*n)) = 0
    rw [← Int.cast_natCast,exercise20ThetaCast]
    exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left _ _)))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right _ _)))

private theorem crt20KernelCard (m n : ℕ) (m0 : 0 < m) (n0 : 0 < n) :
    Nat.card (exercise20Theta m n).ker = m.gcd n := by
  have pos := Nat.lcm_pos m0 n0
  have d : m.lcm n ∣ m*n := Nat.lcm_dvd (dvd_mul_right m n) (dvd_mul_left n m)
  rw [crt20Kernel,Nat.card_zmultiples,ZMod.addOrderOf_coe _ (Nat.mul_pos m0 n0).ne',
    Nat.gcd_eq_right d,← Nat.gcd_mul_lcm m n,Nat.mul_div_cancel _ pos]

theorem exercise20ImageCard (m n : ℕ) (m0 : 0 < m) (n0 : 0 < n) :
    Nat.card (exercise20Theta m n).range = m.lcm n := by
  have count := AddSubgroup.card_ker_mul_card_range (exercise20Theta m n)
  rw [crt20KernelCard m n m0 n0,Nat.card_zmod] at count
  exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ m0) (count.trans (Nat.gcd_mul_lcm m n).symm)

/-- The bijection translates a fibre by minus its chosen representative. -/
def exercise20FibreIsKernel (m n : ℕ) (x₀ : ZMod (m*n)) :
    {x : ZMod (m*n) // exercise20Theta m n x = exercise20Theta m n x₀} ≃ (exercise20Theta m n).ker where
  toFun x := ⟨x.val-x₀,by change exercise20Theta m n (x.val-x₀)=0; rw [map_sub,x.property,sub_self]⟩
  invFun x := ⟨x.val+x₀,by
    have hz : exercise20Theta m n x.val=0 := x.property
    rw [map_add,hz,zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

theorem exercise20FibreCount (m n : ℕ) (m0 : 0 < m) (n0 : 0 < n)
    (y : ZMod m × ZMod n) (hit : y ∈ (exercise20Theta m n).range) :
    Nat.card {x : ZMod (m*n) // exercise20Theta m n x = y} = m.gcd n := by
  obtain ⟨x,rfl⟩ := hit
  exact (Nat.card_congr (exercise20FibreIsKernel m n x)).trans (crt20KernelCard m n m0 n0)

theorem exercise20Cokernel (m n : ℕ) :
    Nonempty (((ZMod m × ZMod n) ⧸ (exercise20Theta m n).range) ≃+ ZMod (m.gcd n)) := by
  have ker : (crt20Difference m n).ker = (exercise20Theta m n).range := by
    ext x
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective x.1
    obtain ⟨b,hb⟩ := ZMod.intCast_surjective x.2
    have e : ((a : ZMod m),(b : ZMod n)) = x := Prod.ext ha hb
    rw [← e,crt20Compatibility]
    change crt20Difference m n ((a : ZMod m),(b : ZMod n)) = 0 ↔ _
    rw [crt20DifferenceCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.modEq_comm,Int.modEq_iff_dvd]
  have onto : Function.Surjective (crt20Difference m n) := by
    intro x
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨((a : ZMod m),(0 : ZMod n)),by
      simpa only [Int.cast_zero,sub_zero] using crt20DifferenceCast m n a 0⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (crt20Difference m n) onto)⟩

private theorem crt20Row (m n : ℕ) (m0 : 0 < m) (n0 : 0 < n) :
    Nat.card (exercise20Theta m n).range = m.lcm n ∧ Nat.card (ZMod m × ZMod n) = m*n ∧
      (∀ y ∈ (exercise20Theta m n).range, Nat.card {x : ZMod (m*n) // exercise20Theta m n x = y}
        = m.gcd n) :=
  ⟨exercise20ImageCard m n m0 n0,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod],
    exercise20FibreCount m n m0 n0⟩

theorem exercise20Table :
    (Nat.card (exercise20Theta 2 4).range = 4 ∧ Nat.card (ZMod 2 × ZMod 4) = 8 ∧
      ∀ y ∈ (exercise20Theta 2 4).range, Nat.card {x : ZMod 8 // exercise20Theta 2 4 x = y} = 2) ∧
    (Nat.card (exercise20Theta 4 6).range = 12 ∧ Nat.card (ZMod 4 × ZMod 6) = 24 ∧
      ∀ y ∈ (exercise20Theta 4 6).range, Nat.card {x : ZMod 24 // exercise20Theta 4 6 x = y} = 2) ∧
    (Nat.card (exercise20Theta 6 9).range = 18 ∧ Nat.card (ZMod 6 × ZMod 9) = 54 ∧
      ∀ y ∈ (exercise20Theta 6 9).range, Nat.card {x : ZMod 54 // exercise20Theta 6 9 x = y} = 3) ∧
    (Nat.card (exercise20Theta 4 4).range = 4 ∧ Nat.card (ZMod 4 × ZMod 4) = 16 ∧
      ∀ y ∈ (exercise20Theta 4 4).range, Nat.card {x : ZMod 16 // exercise20Theta 4 4 x = y} = 4) :=
  ⟨crt20Row 2 4 (by decide) (by decide),crt20Row 4 6 (by decide) (by decide),
   crt20Row 6 9 (by decide) (by decide),crt20Row 4 4 (by decide) (by decide)⟩

end ProductModulusFibres

end

end Arche.Lessons.Products.ChineseRemainder
