import Mathlib
import Arche.Lessons.Foundations.MixedSheet
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.Lagrange
import Arche.Lessons.Cosets.Conjugation

namespace Arche.Lessons.Cosets.QuotientByCentre

open Subgroup

variable {G : Type*} [Group G]

-- A central element is fixed by conjugation, so every subgroup of the
-- centre is normal. This also supplies the normality used in the quotient.
theorem subgroupOfCentreNormalByConjugation (N : Subgroup G) (central : N ≤ center G) :
    N.Normal where
  conj_mem z hz g := by
    rw [mem_center_iff.mp (central hz) g, mul_inv_cancel_right]
    exact hz

private theorem elementIsGeneratorPowerTimesKernel (N : Subgroup G) [N.Normal]
    (g : G) (generate : zpowers (g : G ⧸ N) = ⊤) (x : G) :
    ∃ i : ℤ, ∃ z ∈ N, x = g ^ i * z := by
  have xPow : (x : G ⧸ N) ∈ zpowers (g : G ⧸ N) := generate.symm ▸ mem_top _
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp xPow
  rw [← QuotientGroup.mk_zpow] at hi
  have hz : (g ^ i)⁻¹ * x ∈ N := QuotientGroup.eq.mp hi
  exact ⟨i, (g ^ i)⁻¹ * x, hz, (mul_inv_cancel_left _ _).symm⟩

-- grp.cosets.cyclic-over-central.proof-power-times-central
theorem cyclicOverCentralByPowerProducts (N : Subgroup G) [N.Normal]
    (central : N ≤ center G) (g : G) (generate : zpowers (g : G ⧸ N) = ⊤) :
    ∀ x y : G, x * y = y * x := by
  intro x y
  obtain ⟨i, z, hz, rfl⟩ := elementIsGeneratorPowerTimesKernel N g generate x
  obtain ⟨j, w, hw, rfl⟩ := elementIsGeneratorPowerTimesKernel N g generate y
  have normalForm (i j : ℤ) (a b : G) (ha : a ∈ N) :
      (g ^ i * a) * (g ^ j * b) = g ^ (i + j) * (a * b) := by
    have move := mem_center_iff.mp (central ha) (g ^ j)
    calc
      _ = g ^ i * (a * g ^ j) * b := by simp only [mul_assoc]
      _ = g ^ i * (g ^ j * a) * b := by rw [← move]
      _ = _ := by rw [zpow_add]; simp only [mul_assoc]
  rw [normalForm i j z w hz, normalForm j i w z hw, add_comm j i,
    mem_center_iff.mp (central hz) w]

private theorem commutativeCentreIsWhole (comm : ∀ a b : G, a * b = b * a) :
    center G = ⊤ :=
  top_unique fun _ _ => mem_center_iff.mpr fun _ => comm _ _

-- grp.cosets.quotient-by-centre-cyclic.proof-power-times-central
theorem cyclicQuotientByCentreByPowerProducts (cyclic : IsCyclic (G ⧸ center G)) :
    (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G) := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G) q
  have comm := cyclicOverCentralByPowerProducts (center G) le_rfl g hq
  have whole := commutativeCentreIsWhole comm
  refine ⟨comm, whole, ?_⟩
  rw [whole]
  exact QuotientGroup.subsingleton_quotient_top

-- grp.cosets.quotient-by-centre-cyclic.proof-centraliser-is-everything
theorem cyclicQuotientByCentreByGeneratorCentraliser (cyclic : IsCyclic (G ⧸ center G)) :
    (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G) := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G) q
  have generated : closure ((center G : Set G) ∪ {g}) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, z, hz, rfl⟩ := elementIsGeneratorPowerTimesKernel (center G) g hq x
    exact (Subgroup.closure _).mul_mem
      ((Subgroup.closure _).zpow_mem (subset_closure (Or.inr rfl)) _) (subset_closure (Or.inl hz))
  have Cwhole : centralizer ({g} : Set G) = ⊤ := by
    apply top_unique
    rw [← generated]
    apply (closure_le _).mpr
    intro x hx
    rcases hx with central | single
    · exact center_le_centralizer _ central
    · rw [Set.mem_singleton_iff] at single
      subst x
      exact mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have gCentral : g ∈ center G := mem_center_iff.mpr fun x =>
    (mem_centralizer_singleton_iff.mp (Cwhole.symm ▸ mem_top x)).eq
  have gone : (g : G ⧸ center G) = 1 := (QuotientGroup.eq_one_iff _).mpr gCentral
  have trivial : (⊥ : Subgroup (G ⧸ center G)) = ⊤ := by
    change zpowers (g : G ⧸ center G) = ⊤ at hq
    simpa only [gone, zpowers_one_eq_bot] using hq
  have allCentral : center G = ⊤ := by
    apply top_unique
    intro x _
    apply (QuotientGroup.eq_one_iff _).mp
    exact Subgroup.mem_bot.mp (trivial.symm ▸ mem_top (x : G ⧸ center G))
  refine ⟨fun x y => mem_center_iff.mp (allCentral.symm ▸ mem_top y) x, allCentral, ?_⟩
  rw [allCentral]
  exact QuotientGroup.subsingleton_quotient_top

-- Products of powers of g and central elements can be rearranged with the
-- central factors on the right, and these normal forms are a subgroup.
private def powersTimesCentre (g : G) : Subgroup G where
  carrier := {x | ∃ i : ℤ, ∃ z ∈ center G, x = g ^ i * z}
  one_mem' := ⟨0, 1, (center G).one_mem, by simp⟩
  mul_mem' {x y} := by
    rintro ⟨i, z, hz, rfl⟩ ⟨j, w, hw, rfl⟩
    refine ⟨i+j, z*w, (center G).mul_mem hz hw, ?_⟩
    have move := mem_center_iff.mp hz (g ^ j)
    calc
      _ = g ^ i * (z * g ^ j) * w := by simp only [mul_assoc]
      _ = g ^ i * (g ^ j * z) * w := by rw [← move]
      _ = _ := by rw [zpow_add]; simp only [mul_assoc]
  inv_mem' {x} := by
    rintro ⟨i, z, hz, rfl⟩
    have hinv := (center G).inv_mem hz
    refine ⟨-i, z⁻¹, hinv, ?_⟩
    rw [mul_inv_rev, zpow_neg, mem_center_iff.mp hinv (g ^ i)⁻¹]

-- Passing to the quotient moves every central generator to the identity.
theorem quotientOfCentreGeneratedByOneElement (g : G) :
    closure ((center G : Set G) ∪ {g}) = ⊤ ↔ zpowers (g : G ⧸ center G) = ⊤ := by
  constructor
  · intro hyp
    have inc : (center G : Set G) ∪ {g} ⊆ powersTimesCentre g := by
      intro x hx
      rcases hx with hz | rfl
      · exact ⟨0, x, hz, by simp⟩
      · exact ⟨1, 1, (center G).one_mem, by simp⟩
    have all := (closure_le _).mpr inc
    rw [hyp] at all
    apply top_unique
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center G) q
    obtain ⟨i, z, hz, eq⟩ := all (mem_top x)
    refine mem_zpowers_iff.mpr ⟨i, ?_⟩
    change (g : G ⧸ center G) ^ i = (x : G ⧸ center G)
    have one : (z : G ⧸ center G) = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    rw [eq, QuotientGroup.mk_mul, one, mul_one, QuotientGroup.mk_zpow]
  · intro generate
    apply top_unique
    intro x _
    obtain ⟨i, z, hz, rfl⟩ := elementIsGeneratorPowerTimesKernel (center G) g generate x
    exact (Subgroup.closure _).mul_mem
      ((Subgroup.closure _).zpow_mem (subset_closure (Or.inr rfl)) _) (subset_closure (Or.inl hz))

section

open Subgroup

variable {G : Type*} [Group G]

def centreCommutator (x y : G) : G := x * y * x⁻¹ * y⁻¹

-- grp.cosets.commutator-powers.proof-conjugate-a-power
theorem centreCommutatorBasicIdentities (x y : G) :
    (centreCommutator x y = 1 ↔ x * y = y * x) ∧
    (centreCommutator x y)⁻¹ = centreCommutator y x ∧
    x * y * x⁻¹ = centreCommutator x y * y := by
  have asProduct : centreCommutator x y = (x*y) * (y*x)⁻¹ := by
    unfold centreCommutator
    group
  refine ⟨?_, ?_, ?_⟩
  · rw [asProduct, mul_inv_eq_one]
  · unfold centreCommutator
    group
  · unfold centreCommutator
    group

theorem centreCommutatorSecondPower (x y : G) (comm : Commute (centreCommutator x y) y)
    (k : ℤ) : centreCommutator x (y ^ k) = (centreCommutator x y) ^ k := by
  let c := centreCommutator x y
  have conj := map_zpow (MulAut.conj x) y k
  change x * y ^ k * x⁻¹ = (x * y * x⁻¹) ^ k at conj
  have z := (centreCommutatorBasicIdentities x y).2.2
  rw [z, comm.mul_zpow] at conj
  change (x * y ^ k * x⁻¹) * (y ^ k)⁻¹ = c ^ k
  rw [conj, mul_inv_cancel_right]

theorem centreCommutatorFirstPower (x y : G) (comm : Commute (centreCommutator x y) x)
    (k : ℤ) : centreCommutator (x ^ k) y = (centreCommutator x y) ^ k := by
  have swap := (centreCommutatorBasicIdentities x y).2.1
  have commuteSwapped : Commute (centreCommutator y x) x := swap ▸ comm.inv_left
  calc
    centreCommutator (x ^ k) y = (centreCommutator y (x ^ k))⁻¹ :=
      (centreCommutatorBasicIdentities y (x ^ k)).2.1.symm
    _ = ((centreCommutator y x) ^ k)⁻¹ := by rw [centreCommutatorSecondPower y x commuteSwapped]
    _ = _ := by rw [← swap, inv_zpow, inv_inv]

-- grp.cosets.periodic-outside-centre.proof-split-through-an-outside-element
theorem centreElementSplitsThroughOutsideFactors (z y : G) (central : z ∈ center G)
    (outside : y ∉ center G) :
    z * y ∉ center G ∧ y⁻¹ ∉ center G ∧
      Commute (z * y) y⁻¹ ∧ z = (z * y) * y⁻¹ := by
  have zyOutside : z*y ∉ center G := by
    intro h
    exact outside (by simpa only [inv_mul_cancel_left] using (center G).mul_mem ((center G).inv_mem central) h)
  have inverseOutside : y⁻¹ ∉ center G := fun h =>
    outside (by simpa only [inv_inv] using (center G).inv_mem h)
  have zyComm : Commute (z*y) y⁻¹ := by
    have move := mem_center_iff.mp central y⁻¹
    change (z*y)*y⁻¹ = y⁻¹*(z*y)
    calc
      _ = z := mul_inv_cancel_right z y
      _ = z * (y⁻¹ * y) := by simp
      _ = (z * y⁻¹) * y := (mul_assoc _ _ _).symm
      _ = (y⁻¹ * z) * y := by rw [move]
      _ = _ := mul_assoc _ _ _
  exact ⟨zyOutside, inverseOutside, zyComm, (mul_inv_cancel_right z y).symm⟩

theorem centreElementOrderDividesLCM (z y : G) (central : z ∈ center G)
    (outside : y ∉ center G) :
    orderOf z ∣ Nat.lcm (orderOf (z*y)) (orderOf y) := by
  let L := Nat.lcm (orderOf (z*y)) (orderOf y)
  obtain ⟨_, _, co, eq⟩ := centreElementSplitsThroughOutsideFactors z y central outside
  have a : (z * y) ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
  have b : y⁻¹ ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_inv]; exact Nat.dvd_lcm_right _ _)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  calc
    z ^ L = ((z * y) * y⁻¹) ^ L := congrArg (· ^ L) eq
    _ = 1 := by rw [co.mul_pow, a, b, mul_one]

theorem allOrdersFiniteFromOutsideCentre (proper : center G ≠ ⊤)
    (every : ∀ x : G, x ∉ center G → IsOfFinOrder x) (x : G) : IsOfFinOrder x := by
  by_cases hx : x ∈ center G
  · obtain ⟨y, _, outside⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp proper)
    have zy := (centreElementSplitsThroughOutsideFactors x y hx outside).1
    have dvd := centreElementOrderDividesLCM x y hx outside
    have positive : 0 < Nat.lcm (orderOf (x*y)) (orderOf y) :=
      Nat.lcm_pos (orderOf_pos_iff.mpr (every _ zy)) (orderOf_pos_iff.mpr (every _ outside))
    exact orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos dvd positive)
  · exact every x hx

theorem exponentFromOutsideCentre (proper : center G ≠ ⊤) (m : ℕ)
    (every : ∀ x : G, x ∉ center G → x ^ m = 1) (x : G) : x ^ m = 1 := by
  by_cases hx : x ∈ center G
  · obtain ⟨y, _, outside⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp proper)
    obtain ⟨zy, yInv, co, eq⟩ := centreElementSplitsThroughOutsideFactors x y hx outside
    rw [eq, co.mul_pow, every _ zy, every _ yInv, mul_one]
  · exact every x hx

end

section

open Subgroup

variable {G : Type*} [Group G]

-- grp.cosets.central-quotient-not-prime.proof-prime-order-is-cyclic
theorem centreIndexNotPrimeByCyclicQuotient : ¬ Nat.Prime (center G).index := by
  intro prime
  let V := G ⧸ center G
  let : Fact (Nat.Prime (center G).index) := ⟨prime⟩
  have vCyclic : IsCyclic V := isCyclic_of_prime_card (p := (center G).index) rfl
  have trivial := (cyclicQuotientByCentreByPowerProducts vCyclic).2.2
  let : Subsingleton V := trivial
  exact prime.ne_one (Nat.card_of_subsingleton (1 : V))

theorem noncommutativeCentreIndexAtLeastFourWhenFinite [(center G).FiniteIndex]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) : 4 ≤ (center G).index := by
  have one : (center G).index ≠ 1 := by
    intro eq
    apply nonabelian
    intro a b
    exact mem_center_iff.mp ((index_eq_one.mp eq).symm ▸ mem_top b) a
  have two : (center G).index ≠ 2 :=
    fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_two)
  have three : (center G).index ≠ 3 :=
    fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_three)
  have pos := (center G).index_pos
  omega

theorem centreIndexFourGivesKleinFour (four : (center G).index = 4) :
    IsKleinFour (G ⧸ center G) := by
  let V := G ⧸ center G
  have size : Nat.card V = 4 := four
  let : Finite V := Nat.finite_of_card_ne_zero (size.trans_ne (by decide))
  have nontrivial : ∃ q : V, q ≠ 1 := by
    by_contra! h
    let : Subsingleton V := ⟨fun a b => (h a).trans (h b).symm⟩
    have one := Nat.card_of_subsingleton (1 : V)
    omega
  have sq (x : V) (ne : x ≠ 1) : orderOf x = 2 := by
    have orderDvd : orderOf x ∣ 4 := size ▸ _root_.orderOf_dvd_natCard x
    have h := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf x ∣ 2^2 from orderDvd)
    obtain ⟨i, hi, e⟩ := h
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact (ne (orderOf_eq_one_iff.mp (by simpa using e))).elim
    · simpa using e
    · have cyclic : IsCyclic V := isCyclic_of_orderOf_eq_card x (e.trans size.symm)
      have := (cyclicQuotientByCentreByPowerProducts cyclic).2.1
      exact (by decide : (4 : ℕ) ≠ 1) (four.symm.trans (index_eq_one.mpr this)) |>.elim
  have power : ∀ x : V, x ^ 2 = 1 := by
    intro x
    by_cases h : x = 1
    · simp [h]
    · exact orderOf_dvd_iff_pow_eq_one.mp (sq x h ▸ dvd_rfl)
  obtain ⟨x, nx⟩ := nontrivial
  have lhs := Monoid.exponent_dvd_of_forall_pow_eq_one power
  have rhs := Monoid.order_dvd_exponent x
  rw [sq x nx] at rhs
  exact ⟨size, Nat.dvd_antisymm lhs rhs⟩

theorem primeProductCentreTrivialByDivisorCases [Finite G] {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (size : Nat.card G = p*q)
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) : center G = ⊥ := by
  let Z := center G
  let z := Nat.card Z
  let i := Z.index
  have pEq : z * i = p * q := Z.card_mul_index.trans size
  have cannotHavePrimeIndex (k : ℕ) (prime : Nat.Prime k) (eq : i = k) : False :=
    centreIndexNotPrimeByCyclicQuotient (eq.symm ▸ prime)
  have cannotHaveIndexOne (eq : i = 1) : False := by
    have full : Z = ⊤ := index_eq_one.mp eq
    exact nonabelian (fun a b => mem_center_iff.mp (show b ∈ Z from full.symm ▸ mem_top b) a)
  have pdiv : p ∣ z * i := pEq.symm ▸ dvd_mul_right p q
  rcases hp.dvd_or_dvd pdiv with ⟨a, ha⟩ | ⟨a, ha⟩
  · have eq : a * i = q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [ha, Nat.mul_assoc] using pEq)
    rcases hq.eq_one_or_self_of_dvd a ⟨i, eq.symm⟩ with e | e
    · exact (cannotHavePrimeIndex q hq (by simpa [e] using eq)).elim
    · have one : i = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [e] using eq)
      exact (cannotHaveIndexOne one).elim
  · have eq : z * a = q := Nat.eq_of_mul_eq_mul_left hp.pos (by
      calc
        p * (z * a) = z * (p * a) := by ac_rfl
        _ = p * q := ha ▸ pEq)
    rcases hq.eq_one_or_self_of_dvd z ⟨a, eq.symm⟩ with e | e
    · exact card_eq_one.mp e
    · have a1 : a = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [e] using eq)
      exact (cannotHavePrimeIndex p hp (by simpa [a1] using ha)).elim

end

section

open Subgroup
open scoped BigOperators Classical

variable {G : Type*} [Group G]

-- grp.cosets.central-quotient-not-prime.proof-factor-through-a-centraliser
theorem centreIndexNotPrimeByCentraliser : ¬ Nat.Prime (center G).index :=
  CentreAndCentralisers.centreExercise14IndexNotPrime

private abbrev CommutingPairs (G : Type*) [Group G] := {p : G × G // p.1 * p.2 = p.2 * p.1}

theorem centrePairsByFirstCoordinate [Fintype G] :
    Nat.card (CommutingPairs G) =
      ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
  let e : CommutingPairs G ≃ Σ x : G, centralizer ({x} : Set G) :=
    { toFun := fun p => ⟨p.val.1, p.val.2, mem_centralizer_singleton_iff.mpr p.property.symm⟩
      invFun := fun p => ⟨(p.1, p.2.val), (mem_centralizer_singleton_iff.mp p.2.property).eq.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_sigma

private theorem indexTwoOfNoncentralCentraliserWhenCentreIndexFour [Finite G] (x : G)
    (out : x ∉ center G) (four : (center G).index = 4) :
    (centralizer ({x} : Set G)).index = 2 := by
  let C := centralizer ({x} : Set G)
  have ⟨lo, hi⟩ : center G < C ∧ C < ⊤ :=
    CentreAndCentralisers.centraliserStrictlyBetweenForNoncentralPoint x out
  have tower := relIndex_mul_index lo.le
  change (center G).relIndex C * C.index = (center G).index at tower
  rw [four] at tower
  have first : 2 ≤ (center G).relIndex C := by
    have pos : 0 < (center G).relIndex C := Nat.card_pos
    have ne : (center G).relIndex C ≠ 1 :=
      fun h => lo.ne (le_antisymm lo.le (relIndex_eq_one.mp h))
    omega
  have other : 2 ≤ C.index := C.one_lt_index_of_ne_top hi.ne
  have bound := Nat.mul_le_mul_right C.index first
  rw [tower] at bound
  change C.index = 2
  omega

private theorem twiceCentraliserCardPointwise [Fintype G] (x : G) :
    2 * Nat.card (centralizer ({x} : Set G)) ≤
      Nat.card G + if x ∈ center G then Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · have eq := (CentreAndCentralisers.centraliserWholeExactlyForCentralPoint x).mpr central
    rw [eq, Subgroup.card_top]
    simp [central, two_mul]
  · have proper : centralizer ({x} : Set G) ≠ ⊤ :=
      fun h => central ((CentreAndCentralisers.centraliserWholeExactlyForCentralPoint x).mp h)
    let C := centralizer ({x} : Set G)
    have two : 2 ≤ C.index := C.one_lt_index_of_ne_top proper
    have le := Nat.mul_le_mul_right (Nat.card C) two
    rw [C.index_mul_card] at le
    simpa [central, C] using le

private theorem twiceCentraliserCardPointwiseSharp [Fintype G] (x : G)
    (four : (center G).index = 4) :
    2 * Nat.card (centralizer ({x} : Set G)) =
      Nat.card G + if x ∈ center G then Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · have eq := (CentreAndCentralisers.centraliserWholeExactlyForCentralPoint x).mpr central
    rw [eq, Subgroup.card_top]
    simp [central, two_mul]
  · let C := centralizer ({x} : Set G)
    have idx := indexTwoOfNoncentralCentraliserWhenCentreIndexFour x central four
    exact (by simp [central] : Nat.card G = Nat.card G + if x ∈ center G then Nat.card G else 0) ▸
      (idx ▸ C.index_mul_card)

private theorem centreSumOfPointwiseBounds [Fintype G] :
    (∑ x : G, (Nat.card G + if x ∈ center G then Nat.card G else 0)) =
      Nat.card G * (Nat.card G + Nat.card (center G)) := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have zcard : (Finset.univ.filter fun x : G => x ∈ center G).card = Nat.card (center G) := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    have eq : {x : G | x ∈ Finset.univ ∧ x ∈ center G} = (center G : Set G) := by
      ext x
      simp
    rw [eq, ← Nat.card_coe_set_eq]
    rfl
  rw [zcard]
  ring

-- grp.cosets.commuting-probability.proof-bound-centralisers-and-centre
theorem centreCommutingPairsBoundAndEquality [Finite G]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    let n := Nat.card G
    let z := Nat.card (center G)
    let p := Nat.card (CommutingPairs G)
    (2*p ≤ n*(n+z) ∧ 4*(n*(n+z)) ≤ 5*n^2 ∧ 8*p ≤ 5*n^2) ∧
      (8*p = 5*n^2 ↔ (center G).index = 4) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  intro n z p
  have zproduct : (center G).index * z = n := (center G).index_mul_card
  have zBound : 4*z ≤ n := by
    rw [← zproduct]
    exact Nat.mul_le_mul_right _ (noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian)
  have first : 2*p ≤ n*(n+z) := by
    rw [show p = _ from centrePairsByFirstCoordinate, Finset.mul_sum, ← centreSumOfPointwiseBounds (G := G)]
    exact Finset.sum_le_sum (fun x _ => twiceCentraliserCardPointwise x)
  have npos : 0 < n := Nat.card_pos
  have second : 4*(n*(n+z)) ≤ 5*n^2 := by
    calc
      _ = 4*n^2 + n*(4*z) := by ring
      _ ≤ 4*n^2 + n*n := Nat.add_le_add_left (Nat.mul_le_mul_left n zBound) _
      _ = _ := by ring
  have first4 : 8*p ≤ 4*(n*(n+z)) := by calc
    _ = 4*(2*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 first
  refine ⟨⟨first, second, first4.trans second⟩, ?_⟩
  constructor
  · intro equality
    have exact2 : 4*(n*(n+z)) = 5*n^2 := le_antisymm second (equality ▸ first4)
    have eq1 : 4*n^2 + n*(4*z) = 4*n^2 + n*n := by
      calc
        _ = 4*(n*(n+z)) := by ring
        _ = 5*n^2 := exact2
        _ = _ := by ring
    have exactZ : 4*z = n := Nat.eq_of_mul_eq_mul_left npos (Nat.add_left_cancel eq1)
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := center G)) (zproduct.trans exactZ.symm)
  · intro four
    have eq : 2*p = n*(n+z) := by
      rw [show p = _ from centrePairsByFirstCoordinate, Finset.mul_sum, ← centreSumOfPointwiseBounds (G := G)]
      exact Finset.sum_congr rfl fun x _ => twiceCentraliserCardPointwiseSharp x four
    have exactZ : 4*z = n := four ▸ zproduct
    calc
      8*p = 4*(2*p) := by ring
      _ = 4*(n*(n+z)) := congrArg (4 * ·) eq
      _ = 4*n^2 + n*(4*z) := by ring
      _ = _ := by rw [exactZ]; ring

theorem centreConjugacyClassBoundAndEquality [Finite G]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    8 * Nat.card (ConjClasses G) ≤ 5 * Nat.card G ∧
      (8 * Nat.card (ConjClasses G) = 5 * Nat.card G ↔ (center G).index = 4) := by
  have eq := CentreAndCentralisers.centreExercise17CommutingPairsByClasses (G := G)
  obtain ⟨⟨_, _, bound⟩, sharp⟩ := centreCommutingPairsBoundAndEquality nonabelian
  change 8 * Nat.card (CommutingPairs G) ≤ _ at bound
  change (8 * Nat.card (CommutingPairs G) = _ ↔ _) at sharp
  rw [eq] at bound sharp
  have left : 8 * (Nat.card (ConjClasses G) * Nat.card G) =
      (8 * Nat.card (ConjClasses G)) * Nat.card G := by ring
  have right : 5 * Nat.card G ^ 2 = (5 * Nat.card G) * Nat.card G := by ring
  rw [left, right] at bound sharp
  exact ⟨Nat.le_of_mul_le_mul_right bound (Nat.card_pos (α := G)),
    ⟨fun h => sharp.mp (congrArg (· * Nat.card G) h),
      fun h => Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) (sharp.mpr h)⟩⟩

end

section

open Subgroup Finset

private abbrev QBCD4 := DihedralGroup 4
private abbrev QBCQ8 := QuaternionGroup 2
private abbrev QBCS3 := Equiv.Perm (Fin 3)
private def qbRot : QBCD4 := DihedralGroup.r 1
private def qbRef : QBCD4 := DihedralGroup.sr 0
private def qbZQ : QBCQ8 := QuaternionGroup.a 2
private def qbI : QBCQ8 := QuaternionGroup.a 1
private def qbJ : QBCQ8 := QuaternionGroup.xa 0
private def qbK : QBCQ8 := qbI * qbJ
private def qbT : QBCS3 := Equiv.swap 0 1
private def qbU : QBCS3 := Equiv.swap 1 2
private def qbP : QBCS3 := qbT * qbU

private def qbD4CentreSet : Finset QBCD4 := {1, qbRot ^ 2}
private def qbQ8CentreSet : Finset QBCQ8 := {1, qbZQ}

private theorem qbCentreOfFiniteTable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (eq : ∀ a : G, (∀ b : G, b * a = a * b) ↔ a ∈ S) :
    (center G : Set G) = S := by
  ext a
  exact Subgroup.mem_center_iff.trans (eq a)

private theorem qbD4CentreCarrier : (center QBCD4 : Set QBCD4) = qbD4CentreSet :=
  qbCentreOfFiniteTable _ (by decide)

private theorem qbQ8CentreCarrier : (center QBCQ8 : Set QBCQ8) = qbQ8CentreSet :=
  qbCentreOfFiniteTable _ (by decide)

private theorem qbS3CentreCarrier : (center QBCS3 : Set QBCS3) = (({1} : Finset QBCS3) : Set QBCS3) :=
  qbCentreOfFiniteTable _ (by decide)

private def qbC {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  univ.filter (fun y => y * x = x * y)

private theorem qbCActual {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    (centralizer ({x} : Set G) : Set G) = qbC x := by
  ext g
  simp [qbC, Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]

private def qbL {G : Type*} [Group G] [DecidableEq G] (Z : Finset G) (x : G) : Finset G :=
  Z.image (x * ·)

private theorem qbSpanCentreAndRep {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Z H : Finset G) (z : (center G : Set G) = Z) (g : G) (centralizerTable : qbC g = H)
    (reps : ∀ x ∈ H, ∃ k : Fin 4, ∃ a ∈ Z, x = g ^ k.val * a) :
    (closure ((center G : Set G) ∪ {g}) : Set G) = H ∧
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) := by
  let L := closure ((center G : Set G) ∪ {g})
  have gL : g ∈ L := subset_closure (Set.mem_union_right _ rfl)
  have zL : ∀ a ∈ Z, a ∈ L := fun a ha =>
    subset_closure (Set.mem_union_left _ (z.symm ▸ (show a ∈ (Z : Set G) from ha)))
  have lto : L ≤ centralizer ({g} : Set G) := by
    apply (closure_le _).mpr
    intro x hx
    rcases hx with xc | same
    · exact center_le_centralizer _ xc
    · obtain rfl : x = g := same
      exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have bridge : (centralizer ({g} : Set G) : Set G) = H := (qbCActual g).trans (congrArg (fun S : Finset G => (S : Set G)) centralizerTable)
  refine ⟨?_, ?_⟩
  · ext a
    constructor
    · intro ml
      rw [← bridge]
      exact lto ml
    · intro ma
      obtain ⟨k, b, cb, rfl⟩ := reps a ma
      exact L.mul_mem (L.pow_mem gL _) (zL b cb)
  · intro x hx y hy
    obtain ⟨j, a, ha, rfl⟩ := reps x hx
    obtain ⟨k, b, hb, rfl⟩ := reps y hy
    have ac : a ∈ (center G : Set G) := z.symm ▸ (show a ∈ (Z : Set G) from ha)
    have bc : b ∈ (center G : Set G) := z.symm ▸ (show b ∈ (Z : Set G) from hb)
    have u : Commute (g ^ j.val) (g ^ k.val) := (Commute.refl g).pow_pow _ _
    have v (x : G) : Commute x a := Subgroup.mem_center_iff.mp ac x
    have w (x : G) : Commute x b := Subgroup.mem_center_iff.mp bc x
    exact ((u.mul_right (w _)).mul_left ((v _).symm.mul_right (w _))).eq

private def qbDR : Finset QBCD4 := {1, qbRot, qbRot ^ 2, qbRot ^ 3}
private def qbDS : Finset QBCD4 := {1, qbRot ^ 2, qbRef, qbRot ^ 2 * qbRef}
private def qbDT : Finset QBCD4 := {1, qbRot ^ 2, qbRot * qbRef, qbRot ^ 3 * qbRef}
private def qbQSpan (x : QBCQ8) : Finset QBCQ8 := {1, qbZQ, x, qbZQ * x}

theorem quotientByCentreD4OpeningCosets :
    (univ : Finset QBCD4).image (qbL qbD4CentreSet) =
      {qbD4CentreSet, {qbRot, qbRot ^ 3}, {qbRef, qbRot ^ 2 * qbRef},
        {qbRot * qbRef, qbRot ^ 3 * qbRef}} ∧
    qbL qbD4CentreSet qbRot = {qbRot, qbRot ^ 3} ∧
    qbL qbD4CentreSet qbRef = {qbRef, qbRot ^ 2 * qbRef} ∧
    qbL qbD4CentreSet (qbRot * qbRef) = {qbRot * qbRef, qbRot ^ 3 * qbRef} ∧
    qbRot ^ 2 ∈ qbD4CentreSet ∧ qbRef ^ 2 = 1 ∧ (qbRot * qbRef) ^ 2 = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem quotientByCentreD4OpeningSpans :
    (closure ((center QBCD4 : Set QBCD4) ∪ {qbRot}) : Set QBCD4) = qbDR ∧
    (closure ((center QBCD4 : Set QBCD4) ∪ {qbRef}) : Set QBCD4) = qbDS ∧
    (closure ((center QBCD4 : Set QBCD4) ∪ {qbRot * qbRef}) : Set QBCD4) = qbDT ∧
    (∀ x ∈ qbDR, ∀ y ∈ qbDR, x * y = y * x) ∧
    (∀ x ∈ qbDS, ∀ y ∈ qbDS, x * y = y * x) ∧
    (∀ x ∈ qbDT, ∀ y ∈ qbDT, x * y = y * x) ∧
    qbC (qbRot ^ 3) = qbDR ∧ qbC (qbRot ^ 2 * qbRef) = qbDS ∧ qbC (qbRot ^ 3 * qbRef) = qbDT := by
  have R := qbSpanCentreAndRep _ qbDR qbD4CentreCarrier qbRot (by decide) (by decide)
  have S := qbSpanCentreAndRep _ qbDS qbD4CentreCarrier qbRef (by decide) (by decide)
  have T := qbSpanCentreAndRep _ qbDT qbD4CentreCarrier (qbRot * qbRef) (by decide) (by decide)
  exact ⟨R.1, S.1, T.1, R.2, S.2, T.2, by decide, by decide, by decide⟩

theorem quotientByCentreQuaternionOpeningCosets :
    (univ : Finset QBCQ8).image (qbL qbQ8CentreSet) =
      {qbQ8CentreSet, {qbI, qbZQ * qbI}, {qbJ, qbZQ * qbJ}, {qbK, qbZQ * qbK}} ∧
    qbL qbQ8CentreSet qbI = {qbI, qbZQ * qbI} ∧
    qbL qbQ8CentreSet qbJ = {qbJ, qbZQ * qbJ} ∧
    qbL qbQ8CentreSet qbK = {qbK, qbZQ * qbK} ∧
    qbI ^ 2 = qbZQ ∧ qbJ ^ 2 = qbZQ ∧ qbK ^ 2 = qbZQ := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem quotientByCentreQuaternionOpeningSpans (g : QBCQ8) (hg : g ∈ ({qbI, qbJ, qbK} : Finset QBCQ8)) :
    (closure ((center QBCQ8 : Set QBCQ8) ∪ {g}) : Set QBCQ8) = qbQSpan g ∧
    (∀ x ∈ qbQSpan g, ∀ y ∈ qbQSpan g, x * y = y * x) ∧
    qbC g = qbQSpan g ∧ (qbQSpan g).card = 4 := by
  have t : ∀ z ∈ ({qbI, qbJ, qbK} : Finset QBCQ8), qbC z = qbQSpan z ∧
      (∀ x ∈ qbQSpan z, ∃ k : Fin 4, ∃ a ∈ qbQ8CentreSet, x = z ^ k.val * a) ∧
      (qbQSpan z).card = 4 := by decide
  obtain ⟨eq, reps, size⟩ := t g hg
  obtain ⟨span, ab⟩ := qbSpanCentreAndRep _ _ qbQ8CentreCarrier g eq reps
  exact ⟨span, ab, eq, size⟩

private theorem qbFiniteCentralQuotientV4 {G : Type*} [Group G] [Finite G]
    (h : Nat.card (G ⧸ center G) = 4) (squares : ∀ x : G, x ^ 2 ∈ center G) :
    IsKleinFour (G ⧸ center G) := by
  refine ⟨h, ?_⟩
  have sq (x : G ⧸ center G) : x ^ 2 = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G) x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (squares g)
  have nt : Nontrivial (G ⧸ center G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, nx⟩ := exists_ne (1 : G ⧸ center G)
  have order : orderOf x = 2 := orderOf_eq_prime (p := 2) (sq x) nx
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr sq)
    (order ▸ Monoid.order_dvd_exponent x)

private theorem qbCardIndexOfCentre {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Z : Finset G) (z : (center G : Set G) = Z) :
    (center G).index = Fintype.card G / Z.card := by
  rw [Subgroup.index_eq_card_div, Nat.card_eq_fintype_card (α := G)]
  congr 1
  change Nat.card ↥(center G : Set G) = _
  rw [z]
  exact Nat.card_eq_finsetCard Z

theorem quotientByCentreBothOpeningQuotients :
    IsKleinFour (QBCD4 ⧸ center QBCD4) ∧ IsKleinFour (QBCQ8 ⧸ center QBCQ8) ∧
    ¬ IsMulCommutative QBCD4 ∧ ¬ IsMulCommutative QBCQ8 := by
  have d4 : Nat.card (QBCD4 ⧸ center QBCD4) = 4 := (qbCardIndexOfCentre _ qbD4CentreCarrier).trans (by decide)
  have q8 : Nat.card (QBCQ8 ⧸ center QBCQ8) = 4 := (qbCardIndexOfCentre _ qbQ8CentreCarrier).trans (by decide)
  refine ⟨qbFiniteCentralQuotientV4 d4 ?_, qbFiniteCentralQuotientV4 q8 ?_, ?_, ?_⟩
  · intro x
    change x ^ 2 ∈ (center QBCD4 : Set QBCD4)
    rw [qbD4CentreCarrier]
    exact (by decide : ∀ x : QBCD4, x ^ 2 ∈ qbD4CentreSet) x
  · intro x
    change x ^ 2 ∈ (center QBCQ8 : Set QBCQ8)
    rw [qbQ8CentreCarrier]
    exact (by decide : ∀ x : QBCQ8, x ^ 2 ∈ qbQ8CentreSet) x
  · exact fun h => (by decide : qbRot * qbRef ≠ qbRef * qbRot) (h.is_comm.comm qbRot qbRef)
  · exact fun h => (by decide : qbI * qbJ ≠ qbJ * qbI) (h.is_comm.comm qbI qbJ)

private def qbCommutingPairs {G : Type*} [Group G] [Fintype G] [DecidableEq G] : Finset (G × G) :=
  (univ : Finset (G × G)).filter (fun x => x.1 * x.2 = x.2 * x.1)

private def qbNumberClasses {G : Type*} [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  ((univ : Finset G).image (fun x => (univ : Finset G).image (fun y => y * x * y⁻¹))).card

theorem quotientByCentreCommutingCounts :
    qbNumberClasses (G := QBCS3) = 3 ∧
    qbNumberClasses (G := QBCD4) = 5 ∧ qbNumberClasses (G := QBCQ8) = 5 ∧
    (∑ x : QBCS3, (qbC x).card) = 6 + 3 + 3 + 2 + 2 + 2 ∧
    (∑ x : QBCD4, (qbC x).card) = 2 * 8 + 6 * 4 ∧
    (∑ x : QBCQ8, (qbC x).card) = 2 * 8 + 6 * 4 ∧
    (qbCommutingPairs (G := QBCS3)).card = 18 ∧ (18 : ℚ) / 36 = 1 / 2 ∧
    (qbCommutingPairs (G := QBCD4)).card = 40 ∧
    (qbCommutingPairs (G := QBCQ8)).card = 40 ∧ (40 : ℚ) / 64 = 5 / 8 ∧
    18 < 6 * 7 / 2 ∧ (centralizer ({qbT} : Set QBCS3)).index = 3 := by
  have size : Nat.card (centralizer ({qbT} : Set QBCS3)) = 2 := by
    change Nat.card ↥(centralizer ({qbT} : Set QBCS3) : Set QBCS3) = _
    rw [qbCActual]
    exact (Nat.card_eq_finsetCard (qbC qbT)).trans (by decide)
  have ix : (centralizer ({qbT} : Set QBCS3)).index = 3 := by
    rw [Subgroup.index_eq_card_div, size, Nat.card_eq_fintype_card]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by norm_num, by decide, by decide, by norm_num, by decide, ix⟩

theorem quotientByCentreNamedCommutators :
    qbRot * qbRef * qbRot⁻¹ * qbRef⁻¹ = qbRot ^ 2 ∧
    qbI * qbJ * qbI⁻¹ * qbJ⁻¹ = qbZQ ∧
    (∀ g : QBCD4, qbRot * g * qbRot⁻¹ * g⁻¹ ∈ qbD4CentreSet) ∧
    qbT * qbP * qbT⁻¹ * qbP⁻¹ = qbP ∧
    qbT * qbP ^ 2 * qbT⁻¹ * (qbP ^ 2)⁻¹ = qbP ^ 2 ∧
    qbT ^ 2 * qbP * (qbT ^ 2)⁻¹ * qbP⁻¹ = 1 ∧ qbP ^ 2 ≠ 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end

section

open Subgroup Matrix

structure UnitriangularThree (F : Type*) where
  a : F
  b : F
  c : F
  deriving DecidableEq

namespace UnitriangularThree

variable {F : Type*}

@[ext] theorem ext {x y : UnitriangularThree F} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) : x = y := by
  cases x
  cases y
  simp_all

private def coordEquiv (F : Type*) : UnitriangularThree F ≃ F × F × F where
  toFun x := (x.a, x.b, x.c)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance [Fintype F] : Fintype (UnitriangularThree F) := Fintype.ofEquiv _ (coordEquiv F).symm

variable [Field F]

instance : Group (UnitriangularThree F) where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩
  inv x := ⟨-x.a, -x.b + x.a * x.c, -x.c⟩
  mul_assoc x y z := by
    refine ext ?_ ?_ ?_
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a)
      ring
    · change x.b + y.b + x.a * y.c + z.b + (x.a + y.a) * z.c =
        x.b + (y.b + z.b + y.a * z.c) + x.a * (y.c + z.c)
      ring
    · change (x.c + y.c) + z.c = x.c + (y.c + z.c)
      ring
  one_mul x := by
    refine ext ?_ ?_ ?_
    · change 0 + x.a = x.a
      ring
    · change 0 + x.b + 0 * x.c = x.b
      ring
    · change 0 + x.c = x.c
      ring
  mul_one x := by
    refine ext ?_ ?_ ?_
    · change x.a + 0 = x.a
      ring
    · change x.b + 0 + x.a * 0 = x.b
      ring
    · change x.c + 0 = x.c
      ring
  inv_mul_cancel x := by
    refine ext ?_ ?_ ?_
    · change -x.a + x.a = 0
      ring
    · change -x.b + x.a * x.c + x.b + (-x.a) * x.c = 0
      ring
    · change -x.c + x.c = 0
      ring


def toMatrix (x : UnitriangularThree F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, x.a, x.b; 0, 1, x.c; 0, 0, 1]

theorem toMatrix_injective : Function.Injective (toMatrix : UnitriangularThree F → _) := by
  intro x y eq
  exact ext (congrArg (fun M => M 0 1) eq) (congrArg (fun M => M 0 2) eq) (congrArg (fun M => M 1 2) eq)

theorem toMatrix_mul (x y : UnitriangularThree F) :
    toMatrix (x * y) = toMatrix x * toMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · change x.a + y.a = y.a + x.a
    ring
  · change x.b + y.b + x.a * y.c = y.b + x.a * y.c + x.b
    ring
  · change x.c + y.c = y.c + x.c
    ring

theorem commute_iff (x y : UnitriangularThree F) :
    Commute x y ↔ x.a * y.c = y.a * x.c := by
  constructor
  · intro h
    have e := congrArg UnitriangularThree.b h.eq
    change x.b + y.b + x.a * y.c = y.b + x.b + y.a * x.c at e
    linear_combination e
  · intro h
    apply ext
    · exact add_comm _ _
    · change x.b + y.b + x.a * y.c = y.b + x.b + y.a * x.c
      rw [h, add_comm x.b y.b]
    · exact add_comm _ _

theorem mem_center_iff (x : UnitriangularThree F) : x ∈ center (UnitriangularThree F) ↔ x.a = 0 ∧ x.c = 0 := by
  constructor
  · intro h
    have a := (commute_iff (⟨0, 0, 1⟩ : UnitriangularThree F) x).mp (Subgroup.mem_center_iff.mp h _)
    have c := (commute_iff (⟨1, 0, 0⟩ : UnitriangularThree F) x).mp (Subgroup.mem_center_iff.mp h _)
    exact ⟨by simpa using a.symm, by simpa using c⟩
  · rintro ⟨ha, hc⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply (commute_iff y x).mpr
    simp [ha, hc]

private def projection : UnitriangularThree F →* Multiplicative (F × F) where
  toFun x := Multiplicative.ofAdd (x.a, x.c)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_fibres (x y : UnitriangularThree F) :
    QuotientGroup.mk' (center (UnitriangularThree F)) x =
      QuotientGroup.mk' (center (UnitriangularThree F)) y ↔ x.a = y.a ∧ x.c = y.c := by
  have K : center (UnitriangularThree F) = projection.ker := Subgroup.ext fun x => by
    rw [mem_center_iff]
    change x.a = 0 ∧ x.c = 0 ↔ (x.a, x.c) = ((0, 0) : F × F)
    simp
  refine QuotientGroup.eq_iff_div_mem.trans ?_
  rw [K, MonoidHom.mem_ker, map_div, div_eq_one]
  change ((x.a, x.c) : F × F) = (y.a, y.c) ↔ _
  simp

noncomputable def centreQuotientIso :
    (UnitriangularThree F ⧸ center (UnitriangularThree F)) ≃* Multiplicative (F × F) := by
  have K : center (UnitriangularThree F) = projection.ker := Subgroup.ext fun x => by
    rw [mem_center_iff]
    change x.a = 0 ∧ x.c = 0 ↔ (x.a, x.c) = ((0, 0) : F × F)
    simp
  have onto : Function.Surjective (projection (F := F)) := fun x =>
    ⟨⟨(Multiplicative.toAdd x).1, 0, (Multiplicative.toAdd x).2⟩, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq K).trans (QuotientGroup.quotientKerEquivOfSurjective _ onto)

private def centreEquiv : center (UnitriangularThree F) ≃ F where
  toFun x := x.val.b
  invFun b := ⟨⟨0, b, 0⟩, (mem_center_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨a, c⟩ := (mem_center_iff x.val).mp x.property
    exact Subtype.ext (ext a.symm rfl c.symm)
  right_inv _ := rfl

theorem cardinalities (p : ℕ) [Fact p.Prime] :
    Nat.card (UnitriangularThree (ZMod p)) = p ^ 3 ∧
    Nat.card (center (UnitriangularThree (ZMod p))) = p ∧
    Nat.card (UnitriangularThree (ZMod p) ⧸ center (UnitriangularThree (ZMod p))) = p ^ 2 := by
  have t : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
    change Nat.card (ZMod p × ZMod p) = p ^ 2
    rw [Nat.card_prod, Nat.card_zmod, pow_two]
  exact ⟨(Nat.card_congr (coordEquiv _)).trans (by rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring),
    (Nat.card_congr centreEquiv).trans (Nat.card_zmod p),
    (Nat.card_congr centreQuotientIso.toEquiv).trans t⟩

theorem quotientExponent (p : ℕ) [Fact p.Prime]
    (x : UnitriangularThree (ZMod p) ⧸ center (UnitriangularThree (ZMod p))) :
    x ^ p = 1 ∧ (x ≠ 1 → orderOf x = p) := by
  have e := centreQuotientIso (F := ZMod p)
  have ep : x ^ p = 1 := by
    apply e.injective
    rw [map_pow, map_one]
    change p • Multiplicative.toAdd (e x) = 0
    ext <;> simp [nsmul_eq_mul]
  exact ⟨ep, fun h => orderOf_eq_prime (p := p) ep h⟩

theorem quotientNotCyclic (p : ℕ) [Fact p.Prime] :
    ¬ IsCyclic (UnitriangularThree (ZMod p) ⧸ center (UnitriangularThree (ZMod p))) := by
  intro h
  obtain ⟨x, cx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
  have d := orderOf_dvd_iff_pow_eq_one.mpr (quotientExponent p x).1
  rw [cx, (cardinalities p).2.2] at d
  have hp := (Fact.out : p.Prime).two_le
  have le := Nat.le_of_dvd (by omega : 0 < p) d
  nlinarith

private def ur : UnitriangularThree (ZMod 2) := ⟨1, 0, 1⟩
private def us : UnitriangularThree (ZMod 2) := ⟨1, 0, 0⟩
private def squareImage : DihedralGroup 4 → UnitriangularThree (ZMod 2)
  | .r i => ur ^ i.val
  | .sr i => us * ur ^ i.val

theorem twoGeneratorRelations :
    ur ^ 4 = 1 ∧ ur ^ 2 ≠ 1 ∧ us ^ 2 = 1 ∧ us * ur * us⁻¹ = ur⁻¹ := by decide

noncomputable def overTwoIsDihedral : DihedralGroup 4 ≃* UnitriangularThree (ZMod 2) := by
  let f : DihedralGroup 4 →* UnitriangularThree (ZMod 2) :=
    { toFun := squareImage
      map_one' := by decide
      map_mul' := fun x y =>
        (by decide : ∀ a b, squareImage (a * b) = squareImage a * squareImage b) x y }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact (by decide : ∀ a b, squareImage a = squareImage b → a = b) x y h
  · exact (by decide : ∀ y, ∃ x, squareImage x = y)

end UnitriangularThree

namespace UnitriangularThree

variable {F : Type*} [Field F]

private theorem conjugationCoords (g x : UnitriangularThree F) :
    g * x * g⁻¹ = ⟨x.a, x.b + g.a * x.c - x.a * g.c, x.c⟩ := by
  refine ext ?_ ?_ ?_
  · change g.a + x.a + -g.a = x.a
    ring
  · change g.b + x.b + g.a * x.c + (-g.b + g.a * g.c) + (g.a + x.a) * -g.c =
      x.b + g.a * x.c - x.a * g.c
    ring
  · change g.c + x.c + -g.c = x.c
    ring

private theorem conjugateIfSameNoncentralCoords (x y : UnitriangularThree F)
    (a : x.a = y.a) (c : x.c = y.c) (noncentral : (x.a, x.c) ≠ ((0, 0) : F × F)) :
    IsConj x y := by
  rw [isConj_iff]
  by_cases hc : x.c = 0
  · have ha : x.a ≠ 0 := fun h => noncentral (Prod.ext h hc)
    refine ⟨⟨0, 0, (x.b - y.b) / x.a⟩, ?_⟩
    rw [conjugationCoords]
    refine ext a ?_ c
    change x.b + 0 * x.c - x.a * ((x.b - y.b) / x.a) = y.b
    rw [zero_mul, add_zero, mul_comm x.a, div_mul_cancel₀ _ ha]
    ring
  · refine ⟨⟨(y.b - x.b) / x.c, 0, 0⟩, ?_⟩
    rw [conjugationCoords]
    refine ext a ?_ c
    change x.b + ((y.b - x.b) / x.c) * x.c - x.a * 0 = y.b
    rw [div_mul_cancel₀ _ hc, mul_zero, sub_zero]
    ring

private def classModel (F : Type*) [Field F] := F ⊕ {x : F × F // x ≠ 0}

private def classRep : classModel F → UnitriangularThree F
  | .inl b => ⟨0, b, 0⟩
  | .inr p => ⟨p.val.1, 0, p.val.2⟩

private noncomputable def classEquiv : classModel F ≃ ConjClasses (UnitriangularThree F) := by
  let f : classModel F → ConjClasses (UnitriangularThree F) := ConjClasses.mk ∘ classRep
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have hc : IsConj (classRep x) (classRep y) := ConjClasses.mk_eq_mk_iff_isConj.mp he
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    rw [conjugationCoords] at hg
    cases x with
    | inl b =>
      cases y with
      | inl c =>
        have mid := congrArg UnitriangularThree.b hg
        change b + g.a * 0 - 0 * g.c = c at mid
        have eq : b = c := by simpa using mid
        exact congrArg Sum.inl eq
      | inr y =>
        have xa : (0 : F) = y.val.1 := congrArg UnitriangularThree.a hg
        have xc : (0 : F) = y.val.2 := congrArg UnitriangularThree.c hg
        exact (y.property (Prod.ext xa.symm xc.symm)).elim
    | inr x =>
      cases y with
      | inl b =>
        have xa : x.val.1 = (0 : F) := congrArg UnitriangularThree.a hg
        have xc : x.val.2 = (0 : F) := congrArg UnitriangularThree.c hg
        exact (x.property (Prod.ext xa xc)).elim
      | inr y =>
        have xa : x.val.1 = y.val.1 := congrArg UnitriangularThree.a hg
        have xc : x.val.2 = y.val.2 := congrArg UnitriangularThree.c hg
        exact congrArg Sum.inr (Subtype.ext (Prod.ext xa xc))
  · intro x
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective x
    by_cases central : (y.a, y.c) = ((0, 0) : F × F)
    · refine ⟨Sum.inl y.b, ?_⟩
      change ConjClasses.mk (⟨0, y.b, 0⟩ : UnitriangularThree F) = ConjClasses.mk y
      exact congrArg ConjClasses.mk (ext (congrArg Prod.fst central).symm rfl
        (congrArg Prod.snd central).symm)
    · refine ⟨Sum.inr ⟨(y.a, y.c), central⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
      exact conjugateIfSameNoncentralCoords ⟨y.a, 0, y.c⟩ y rfl rfl central

theorem conjugacyClassCount (p : ℕ) [Fact p.Prime] :
    Nat.card (ConjClasses (UnitriangularThree (ZMod p))) = p ^ 2 + p - 1 := by
  classical
  rw [← Nat.card_congr (classEquiv (F := ZMod p))]
  change Nat.card (ZMod p ⊕ {x : ZMod p × ZMod p // x ≠ 0}) = _
  rw [Nat.card_sum, Nat.card_zmod, Nat.card_eq_fintype_card (α := {x : ZMod p × ZMod p // x ≠ 0}),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, ZMod.card]
  have pos := (Fact.out : Nat.Prime p).pos
  have one : 1 ≤ p * p := Nat.succ_le_of_lt (Nat.mul_pos pos pos)
  rw [pow_two]
  omega

end UnitriangularThree

end

section

open Subgroup DihedralGroup

private abbrev QBCInfiniteDihedral := DihedralGroup 0

private def qbIntTranslation (b : ℤ) : Equiv.Perm ℤ where
  toFun t := t + b
  invFun t := t - b
  left_inv t := by change (t + b) - b = t; omega
  right_inv t := by change (t - b) + b = t; omega

private def qbIntReflection (b : ℤ) : Equiv.Perm ℤ where
  toFun t := -t + b
  invFun t := -t + b
  left_inv t := by change -(-t + b) + b = t; omega
  right_inv t := by change -(-t + b) + b = t; omega

private def qbD0Action : QBCInfiniteDihedral →* Equiv.Perm ℤ where
  toFun
    | r b => qbIntTranslation (b : ℤ)
    | sr b => qbIntReflection (-(b : ℤ))
  map_one' := by
    ext t
    change t + 0 = t
    omega
  map_mul' x y := by
    ext t
    cases x <;> cases y
    · rename_i a b
      rw [r_mul_r]
      change ℤ at a b
      change t + ((a : ℤ) + (b : ℤ)) = t + (b : ℤ) + (a : ℤ)
      omega
    · rename_i a b
      rw [r_mul_sr]
      change ℤ at a b
      change -t + -((b : ℤ) - (a : ℤ)) = -t + -(b : ℤ) + (a : ℤ)
      omega
    · rename_i a b
      rw [sr_mul_r]
      change ℤ at a b
      change -t + -((a : ℤ) + (b : ℤ)) = -(t + (b : ℤ)) + -(a : ℤ)
      omega
    · rename_i a b
      rw [sr_mul_sr]
      change ℤ at a b
      change t + ((b : ℤ) - (a : ℤ)) = -(-t + -(b : ℤ)) + -(a : ℤ)
      omega

theorem quotientByCentreInfiniteDihedralAffineModel : Function.Injective qbD0Action := by
  intro x y eq
  have E₀ := congrArg (fun p : Equiv.Perm ℤ => p 0) eq
  have E₁ := congrArg (fun p : Equiv.Perm ℤ => p 1) eq
  cases x <;> cases y
  · rename_i b c
    change ℤ at b c
    change 0 + (b : ℤ) = 0 + (c : ℤ) at E₀
    have h : (b : ℤ) = (c : ℤ) := by omega
    exact congrArg DihedralGroup.r h
  · rename_i b c
    change ℤ at b c
    change 0 + (b : ℤ) = -0 + -(c : ℤ) at E₀
    change 1 + (b : ℤ) = -1 + -(c : ℤ) at E₁
    omega
  · rename_i b c
    change ℤ at b c
    change -0 + -(b : ℤ) = 0 + (c : ℤ) at E₀
    change -1 + -(b : ℤ) = 1 + (c : ℤ) at E₁
    omega
  · rename_i b c
    change ℤ at b c
    change -0 + -(b : ℤ) = -0 + -(c : ℤ) at E₀
    have h : (b : ℤ) = (c : ℤ) := by omega
    exact congrArg DihedralGroup.sr h

private def qbInfiniteParity : QBCInfiniteDihedral →* Multiplicative (ZMod 2) where
  toFun
    | r _ => Multiplicative.ofAdd 0
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> try rfl
    change (0 : ZMod 2) = 1 + 1
    decide

private abbrev qbInfiniteTranslations := qbInfiniteParity.ker
private def qbRho (b : ℤ) : QBCInfiniteDihedral := sr (-(show ZMod 0 from b))
private def qbTau : QBCInfiniteDihedral := r 1

theorem quotientByCentreInfiniteDihedralMapFormulae (b t : ℤ) (k : ℕ) :
    qbD0Action (r (show ZMod 0 from b)) t = t + b ∧
    qbD0Action (qbRho b) t = -t + b ∧
    qbD0Action (qbRho b * qbRho b) t = t ∧
    qbD0Action (qbTau ^ k) t = t + k := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change -t + -(-b) = -t + b
    omega
  · rw [map_mul, Equiv.Perm.mul_apply]
    change -(-t + -(-b)) + -(-b) = t
    omega
  · rw [qbTau, r_one_pow]
    rfl

theorem quotientByCentreInfiniteDihedralPeriodicOutside :
    qbInfiniteTranslations.index = 2 ∧ qbInfiniteTranslations ≠ ⊤ ∧
    (∀ g : QBCInfiniteDihedral, g ∈ qbInfiniteTranslations ↔ ∃ b : ℤ, g = r (show ZMod 0 from b)) ∧
    (∀ g : QBCInfiniteDihedral, g ∉ qbInfiniteTranslations →
      ∃ b : ℤ, g = qbRho b ∧ orderOf g = 2) ∧
    qbTau ∈ qbInfiniteTranslations ∧ ¬ IsOfFinOrder qbTau := by
  have onto : Function.Surjective qbInfiniteParity := by
    intro x
    have bits : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    rcases bits x with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨sr 0, rfl⟩
  have ix : qbInfiniteTranslations.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr onto, Subgroup.card_top]
    exact Nat.card_zmod 2
  have proper : qbInfiniteTranslations ≠ ⊤ := by
    intro eq
    rw [eq, Subgroup.index_top] at ix
    omega
  refine ⟨ix, proper, ?_, ?_, rfl, ?_⟩
  · intro g
    cases g with
    | r b => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    | sr b =>
      constructor
      · intro h
        exact False.elim ((by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) h)
      · rintro ⟨b, e⟩
        cases e
  · intro g h
    cases g with
    | r b => exact False.elim (h rfl)
    | sr b =>
      refine ⟨-(b : ℤ), ?_, ?_⟩
      · change DihedralGroup.sr b = DihedralGroup.sr (-(-b))
        rw [neg_neg]
      · apply orderOf_eq_prime (p := 2)
        · rw [pow_two, sr_mul_self]
        · intro e
          rw [DihedralGroup.one_def] at e
          cases e
  · rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, eq⟩
    have ev := congrArg (fun x : QBCInfiniteDihedral => qbD0Action x 0) eq
    rw [(quotientByCentreInfiniteDihedralMapFormulae 0 0 k).2.2.2, map_one] at ev
    change 0 + (k : ℤ) = 0 at ev
    omega

theorem quotientByCentreInfiniteDihedralProductOfInvolutions :
    qbRho 1 * qbRho 0 = qbTau ∧ qbRho 0 * qbRho 1 = r (-1 : ZMod 0) ∧
    qbRho 1 * qbRho 0 ≠ qbRho 0 * qbRho 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [qbRho, qbRho, sr_mul_sr, qbTau]
    rfl
  · rw [qbRho, qbRho, sr_mul_sr]
    rfl
  · intro h
    have e := congrArg (fun x : QBCInfiniteDihedral => qbD0Action x 0) h
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at e
    change -(-0 + -(-0)) + -(-1) = -(-0 + -(-1)) + -(-0) at e
    omega

end

section

theorem quotientByCentreNonabelianOrdersSixTen {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 6 ∨ Nat.card G = 10) (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    center G = ⊥ := by
  rcases h with h | h
  · exact primeProductCentreTrivialByDivisorCases (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) h nonabelian
  · exact primeProductCentreTrivialByDivisorCases (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) h nonabelian

theorem quotientByCentreOrderFifteenCyclic {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 15) : IsCyclic G := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨Q⟩ := Sylow.nonempty (p := 5) (G := G)
  have factors : (15 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 := by
    calc
      (15 : ℕ).factorization = (3 * 5 : ℕ).factorization := rfl
      _ = (3 : ℕ).factorization + (5 : ℕ).factorization :=
        Nat.factorization_mul (by decide : 3 ≠ 0) (by decide : 5 ≠ 0)
      _ = _ := by rw [(by decide : Nat.Prime 3).factorization, (by decide : Nat.Prime 5).factorization]
  have sizeP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, h, factors]
    norm_num [Finsupp.single_apply]
  have sizeQ : Nat.card Q = 5 := by
    rw [Q.card_eq_multiplicity, h, factors]
    norm_num [Finsupp.single_apply]
  have indexP : P.index = 5 := by rw [P.toSubgroup.index_eq_card_div, sizeP, h]
  have indexQ : Q.index = 3 := by rw [Q.toSubgroup.index_eq_card_div, sizeQ, h]
  have uniqueP : Nat.card (Sylow 3 G) = 1 := by
    have d := P.card_dvd_index
    rw [indexP] at d
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp d with eq | eq
    · exact eq
    · have modP := card_sylow_modEq_one 3 G
      rw [eq] at modP
      exact ((by decide : ¬(5 ≡ 1 [MOD 3])) modP).elim
  have uniqueQ : Nat.card (Sylow 5 G) = 1 := by
    have d := Q.card_dvd_index
    rw [indexQ] at d
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d with eq | eq
    · exact eq
    · have modQ := card_sylow_modEq_one 5 G
      rw [eq] at modQ
      exact ((by decide : ¬(3 ≡ 1 [MOD 5])) modQ).elim
  have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp uniqueP).1
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp uniqueQ).1
  have normalP : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  have normalQ : Q.toSubgroup.Normal := Sylow.normal_of_subsingleton Q
  have d3 : 3 ∣ Nat.card P.toSubgroup := sizeP.symm ▸ dvd_rfl
  have d5 : 5 ∣ Nat.card Q.toSubgroup := sizeQ.symm ▸ dvd_rfl
  obtain ⟨a, oa⟩ := exists_prime_orderOf_dvd_card' (G := P.toSubgroup) 3 d3
  obtain ⟨b, ob⟩ := exists_prime_orderOf_dvd_card' (G := Q.toSubgroup) 5 d5
  let c : G := a.val * b.val * a.val⁻¹ * b.val⁻¹
  have cp : c ∈ P.toSubgroup := by
    simpa [c, mul_assoc] using
      P.toSubgroup.mul_mem a.property (normalP.conj_mem _ (P.toSubgroup.inv_mem a.property) b.val)
  have cq : c ∈ Q.toSubgroup :=
    Q.toSubgroup.mul_mem (normalQ.conj_mem _ b.property a.val) (Q.toSubgroup.inv_mem b.property)
  have disjoint : Disjoint P.toSubgroup Q.toSubgroup := Subgroup.disjoint_of_coprime_natCard
    (by rw [sizeP, sizeQ]; decide)
  have one : c = 1 := Subgroup.mem_bot.mp ((disjoint_iff.mp disjoint) ▸ (show c ∈ P.toSubgroup ⊓ Q.toSubgroup from ⟨cp, cq⟩))
  have comm : Commute a.val b.val := by
    change a.val * b.val = b.val * a.val
    calc
      a.val * b.val = c * (b.val * a.val) := by dsimp [c]; group
      _ = b.val * a.val := by rw [one, one_mul]
  have orderA : orderOf a.val = 3 := (orderOf_coe a).trans oa
  have orderB : orderOf b.val = 5 := (orderOf_coe b).trans ob
  apply isCyclic_of_orderOf_eq_card (a.val * b.val)
  have coprime : (orderOf a.val).Coprime (orderOf b.val) := by rw [orderA, orderB]; decide
  rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime coprime, orderA, orderB, h]

theorem quotientByCentreNonabelianOrderEightCentreTwo {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 8) (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have pgroup : IsPGroup 2 G := IsPGroup.of_card (n := 3) h
  have : Nontrivial (center G) := pgroup.center_nontrivial
  have ztwo : 2 ≤ Nat.card (center G) := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial (center G)›
  have ifour := noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian
  have eq := (center G).card_mul_index
  rw [h] at eq
  have upper := Nat.mul_le_mul_right (Nat.card (center G)) ifour
  rw [mul_comm (center G).index] at upper
  omega

theorem quotientByCentreOtherSmallCentres :
    center (DihedralGroup 5) = ⊥ ∧ center (alternatingGroup (Fin 4)) = ⊥ ∧
    (center (DihedralGroup 6) : Set (DihedralGroup 6)) =
      (({1, DihedralGroup.r 3} : Finset (DihedralGroup 6)) : Set (DihedralGroup 6)) := by
  have a : ∀ x : alternatingGroup (Fin 4), (∀ y : alternatingGroup (Fin 4), y * x = x * y) → x = 1 := by decide
  refine ⟨DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide), ?_, ?_⟩
  · ext x
    exact ⟨fun h => Subgroup.mem_bot.mpr (a x (Subgroup.mem_center_iff.mp h)),
      fun h => (center _).one_mem |> (Subgroup.mem_bot.mp h ▸ ·)⟩
  · exact qbCentreOfFiniteTable _ (by decide)

private theorem qbCentreTop {G : Type*} [Group G] (ab : IsMulCommutative G) :
    center G = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact Subgroup.mem_center_iff.mpr fun y => ab.is_comm.comm y x

private theorem qbCentralQuotientBot {G : Type*} [Group G] (base : center G = ⊥) :
    center (G ⧸ center G) = ⊥ := by
  let e : (G ⧸ center G) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq base).trans QuotientGroup.quotientBot
  apply eq_bot_iff.mpr
  intro x hx
  have im : e x ∈ center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨y, rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
  have inBot : e x ∈ (⊥ : Subgroup G) :=
    (congrArg (fun S : Subgroup G => e x ∈ S) base).mp im
  exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp inBot).trans (map_one e).symm))

theorem quotientByCentreWitnessMinimalityEight {G : Type*} [Group G] [Finite G]
    (nonabelian : ¬ IsMulCommutative G) (abquot : IsMulCommutative (G ⧸ center G)) :
    8 ≤ Nat.card G := by
  have nz : center G ≠ ⊥ := by
    intro h
    let e : (G ⧸ center G) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot
    apply nonabelian
    exact ⟨⟨fun a b => e.symm.injective (by rw [map_mul, map_mul, abquot.is_comm.comm])⟩⟩
  have zpos : 0 < Nat.card (center G) := Nat.card_pos
  have ztwo : 2 ≤ Nat.card (center G) := by
    by_contra! h
    exact nz (Subgroup.card_eq_one.mp (by omega))
  have idx : 4 ≤ (center G).index :=
    noncommutativeCentreIndexAtLeastFourWhenFinite (fun ab => nonabelian ⟨⟨ab⟩⟩)
  have lo := Nat.mul_le_mul ztwo idx
  exact (by decide : 8 ≤ 2 * 4).trans (lo.trans_eq (center G).card_mul_index)

theorem quotientByCentreBelowEightQuotientCentreTrivial {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 8) : center (G ⧸ center G) = ⊥ := by
  by_cases ab : IsMulCommutative G
  · have eq := qbCentreTop ab
    have h : Subsingleton (G ⧸ center G) := eq ▸ QuotientGroup.subsingleton_quotient_top
    exact eq_bot_iff.mpr (fun x _ => Subgroup.mem_bot.mpr (Subsingleton.elim x 1))
  · have idx : 4 ≤ (center G).index :=
      noncommutativeCentreIndexAtLeastFourWhenFinite (fun h => ab ⟨⟨h⟩⟩)
    have order := (center G).card_mul_index
    have hpos : 0 < Nat.card (center G) := Nat.card_pos
    have hone : Nat.card (center G) = 1 := by
      by_contra h
      have lo := Nat.mul_le_mul (show 2 ≤ Nat.card (center G) by omega) idx
      omega
    exact qbCentralQuotientBot (Subgroup.card_eq_one.mp hone)

private abbrev qbA3 := alternatingGroup (Fin 3)

theorem quotientByCentreS3CyclicOverNormalCounterexample :
    qbA3.Normal ∧ IsCyclic qbA3 ∧ IsCyclic (QBCS3 ⧸ qbA3) ∧
    qbT * qbP = qbU ∧ qbP * qbT = Equiv.swap 0 2 ∧ ¬ IsMulCommutative QBCS3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have size : Nat.card qbA3 = 3 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have idx : Nat.card (QBCS3 ⧸ qbA3) = 2 := alternatingGroup.index_eq_two
  exact ⟨inferInstance, isCyclic_of_prime_card size, isCyclic_of_prime_card idx,
    by decide, by decide, fun h => (by decide : qbT * qbP ≠ qbP * qbT) (h.is_comm.comm qbT qbP)⟩

theorem quotientByCentreS3CentreQuotientCentreless :
    Nonempty ((QBCS3 ⧸ center QBCS3) ≃* QBCS3) ∧ center (QBCS3 ⧸ center QBCS3) = ⊥ ∧
    ¬ IsCyclic (QBCS3 ⧸ center QBCS3) := by
  have bot : center QBCS3 = ⊥ := by
    ext x
    change x ∈ (center QBCS3 : Set QBCS3) ↔ x = 1
    rw [qbS3CentreCarrier]
    simp
  let e : (QBCS3 ⧸ center QBCS3) ≃* QBCS3 :=
    (QuotientGroup.quotientMulEquivOfEq bot).trans QuotientGroup.quotientBot
  refine ⟨⟨e⟩, qbCentralQuotientBot bot, ?_⟩
  intro h
  exact quotientByCentreS3CyclicOverNormalCounterexample.2.2.2.2.2 (e.isCyclic.mp h).isMulCommutative

theorem quotientByCentreV4CentreNotTrivial :
    center (QBCD4 ⧸ center QBCD4) = ⊤ ∧ center (QBCQ8 ⧸ center QBCQ8) = ⊤ := by
  have d := quotientByCentreBothOpeningQuotients.1
  have q := quotientByCentreBothOpeningQuotients.2.1
  exact ⟨qbCentreTop IsKleinFour.isMulCommutative, qbCentreTop IsKleinFour.isMulCommutative⟩

end

section

section GeneralQuotientByCentreExercises

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.quotient-by-centre.02(a,e).
theorem centreQuotEx02CyclicOnlyTrivial (cyclic : IsCyclic (G ⧸ center G)) :
    Nat.card (G ⧸ center G) = 1 := by
  let : Subsingleton (G ⧸ center G) := (cyclicQuotientByCentreByPowerProducts cyclic).2.2
  exact Nat.card_of_subsingleton (1 : G ⧸ center G)

theorem centreQuotEx02NotCyclicFour (four : Nat.card (G ⧸ center G) = 4) :
    ¬ IsCyclic (G ⧸ center G) := by
  intro cyclic
  have one := centreQuotEx02CyclicOnlyTrivial cyclic
  omega

private def centreQuotEx03Allowed (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => n / d ≠ 1 ∧ ¬ Nat.Prime (n / d))

-- x.grp.cosets.quotient-by-centre.03, using only the two forbidden types of index.
theorem centreQuotEx03ArithmeticCandidates :
    centreQuotEx03Allowed 21 = {1} ∧ centreQuotEx03Allowed 12 = {1, 2, 3} ∧
    centreQuotEx03Allowed 16 = {1, 2, 4} ∧ centreQuotEx03Allowed 30 = {1, 2, 3, 5} := by
  decide

theorem centreQuotEx03ActualCentreAmongCandidates [Finite G]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) ∈ centreQuotEx03Allowed (Nat.card G) := by
  rw [centreQuotEx03Allowed, Finset.mem_filter, Nat.mem_divisors, ← (center G).index_eq_card_div]
  refine ⟨⟨(center G).card_subgroup_dvd_card, Nat.card_pos.ne'⟩, ?_, centreIndexNotPrimeByCyclicQuotient⟩
  intro one
  exact nonabelian fun a b => mem_center_iff.mp ((index_eq_one.mp one).symm ▸ mem_top b) a

theorem centreQuotEx03CentreOfOrderSixteen [Finite G] (size : Nat.card G = 16)
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = 2 ∨ Nat.card (center G) = 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial (center G) := (IsPGroup.of_card (p := 2) (n := 4) size).center_nontrivial
  have big : 1 < Nat.card (center G) := Finite.one_lt_card
  have cand := centreQuotEx03ActualCentreAmongCandidates nonabelian
  rw [size, centreQuotEx03ArithmeticCandidates.2.2.1, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at cand
  exact cand.resolve_left (by omega)

-- x.grp.cosets.quotient-by-centre.05, lines B, E, A, F, C.
theorem centreQuotEx05CommutingCentralGenerators (x y : G) (xy : Commute x y)
    (generate : closure ((center G : Set G) ∪ {x, y}) = ⊤) :
    x ∈ center G ∧ y ∈ center G ∧ center G = ⊤ ∧ ∀ a b : G, a * b = b * a := by
  have xCentralizer : centralizer ({x} : Set G) = ⊤ := by
    apply top_unique
    rw [← generate]
    apply (Subgroup.closure_le (K := centralizer ({x} : Set G))).mpr
    intro w hw
    change w ∈ (center G : Set G) ∪ {x, y} at hw
    rcases hw with central | pair
    · exact center_le_centralizer _ central
    · rcases Set.mem_insert_iff.mp pair with rfl | last
      · exact mem_centralizer_singleton_iff.mpr (Commute.refl _)
      · obtain rfl := Set.mem_singleton_iff.mp last
        exact mem_centralizer_singleton_iff.mpr xy.symm
  have yCentralizer : centralizer ({y} : Set G) = ⊤ := by
    apply top_unique
    rw [← generate]
    apply (Subgroup.closure_le (K := centralizer ({y} : Set G))).mpr
    intro w hw
    rcases hw with central | pair
    · exact center_le_centralizer _ central
    · rcases Set.mem_insert_iff.mp pair with rfl | last
      · exact mem_centralizer_singleton_iff.mpr xy
      · obtain rfl := Set.mem_singleton_iff.mp last
        exact mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have xc : x ∈ center G := Set.singleton_subset_iff.mp (centralizer_eq_top_iff_subset.mp xCentralizer)
  have yc : y ∈ center G := Set.singleton_subset_iff.mp (centralizer_eq_top_iff_subset.mp yCentralizer)
  have full : center G = ⊤ := by
    apply top_unique
    rw [← generate]
    apply (Subgroup.closure_le (K := center G)).mpr
    intro w hw
    rcases hw with central | pair
    · exact central
    · rcases Set.mem_insert_iff.mp pair with rfl | last
      · exact xc
      · obtain rfl := Set.mem_singleton_iff.mp last
        exact yc
  exact ⟨xc, yc, full, fun a b => mem_center_iff.mp (full.symm ▸ mem_top b) a⟩

-- x.grp.cosets.quotient-by-centre.06, the conclusion justified by the coset criterion.
theorem centreQuotEx06ValidConclusion (x y : G)
    (h : ((x * y : G) : G ⧸ center G) = ((y * x : G) : G ⧸ center G)) :
    x⁻¹ * y⁻¹ * x * y ∈ center G := by
  have mem := QuotientGroup.eq.mp h.symm
  simpa only [mul_inv_rev, mul_assoc] using mem

-- x.grp.cosets.quotient-by-centre.07, the valid condition and corrected upper bounds.
theorem centreQuotEx07CorrectedBounds [Finite G] (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    (∀ x : G, centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G) ∧
    2 * Nat.card (CommutingPairs G) ≤ Nat.card G * (Nat.card G + Nat.card (center G)) ∧
    8 * Nat.card (CommutingPairs G) ≤ 5 * Nat.card G ^ 2 := by
  have b := centreCommutingPairsBoundAndEquality nonabelian
  refine ⟨fun x => ?_, b.1.1, b.1.2.2⟩
  rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
  rfl

-- x.grp.cosets.quotient-by-centre.08(a), enumerate finite indices below four.
theorem centreQuotEx08SmallIndex [(center G).FiniteIndex] (h : (center G).index < 4) :
    ∀ a b : G, a * b = b * a := by
  have pos := (center G).index_pos
  have notTwo : (center G).index ≠ 2 := fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_two)
  have notThree : (center G).index ≠ 3 := fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_three)
  have one : (center G).index = 1 := by omega
  have eq := index_eq_one.mp one
  exact fun a b => mem_center_iff.mp (eq.symm ▸ mem_top b) a

theorem centreQuotEx08LargeCentre [Finite G] (h : Nat.card G < 4 * Nat.card (center G)) :
    ∀ a b : G, a * b = b * a := by
  apply centreQuotEx08SmallIndex
  rw [← (center G).index_mul_card] at h
  exact Nat.lt_of_mul_lt_mul_right h

-- x.grp.cosets.quotient-by-centre.08(b), include the permitted nontrivial-centre result.
theorem centreQuotEx08PrimeSquare [Finite G] {p : ℕ} (prime : Nat.Prime p)
    (size : Nat.card G = p ^ 2) : ∀ a b : G, a * b = b * a := by
  let : Fact (Nat.Prime p) := ⟨prime⟩
  let : Nontrivial G := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [size, pow_two]
    have two := prime.two_le
    nlinarith
  let : Nontrivial (center G) := (IsPGroup.of_card size).center_nontrivial
  have hbig : 1 < Nat.card (center G) := Finite.one_lt_card
  have dvd : Nat.card (center G) ∣ p ^ 2 := size ▸ (center G).card_subgroup_dvd_card
  obtain ⟨k, hk, hpow⟩ := (Nat.dvd_prime_pow prime).mp dvd
  have alt : k = 1 ∨ k = 2 := by
    have ne : k ≠ 0 := by
      intro eq
      rw [eq, pow_zero] at hpow
      omega
    omega
  have count := (center G).index_mul_card
  rw [hpow, size] at count
  rcases alt with rfl | rfl
  · have eq : (center G).index = p := by
      rw [pow_one, pow_two] at count
      exact Nat.eq_of_mul_eq_mul_right prime.pos count
    exact (centreIndexNotPrimeByCyclicQuotient (eq.symm ▸ prime)).elim
  · have eq : (center G).index = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos prime.pos _) (count.trans (one_mul _).symm)
    have full := index_eq_one.mp eq
    exact fun a b => mem_center_iff.mp (full.symm ▸ mem_top b) a

-- x.grp.cosets.quotient-by-centre.09(a).
theorem centreQuotEx09ConjugationEqualIff (g h : G) :
    MulAut.conj g = MulAut.conj h ↔ h⁻¹ * g ∈ center G := by
  constructor
  · intro eq
    apply mem_center_iff.mpr
    intro x
    have e : g * x * g⁻¹ = h * x * h⁻¹ := congrArg (fun f : MulAut G => f x) eq
    calc
      x * (h⁻¹ * g) = h⁻¹ * (h * x * h⁻¹) * g := by group
      _ = h⁻¹ * (g * x * g⁻¹) * g := by rw [e]
      _ = (h⁻¹ * g) * x := by group
  · intro centre
    ext x
    change g * x * g⁻¹ = h * x * h⁻¹
    calc
      _ = h * ((h⁻¹ * g) * x) * g⁻¹ := by group
      _ = h * (x * (h⁻¹ * g)) * g⁻¹ := by rw [mem_center_iff.mp centre x]
      _ = _ := by group

private abbrev centreQuotExInn (G : Type*) [Group G] := (MulAut.conj (G := G)).range

-- x.grp.cosets.quotient-by-centre.09(b,c).
theorem centreQuotEx09CyclicInner (cyclic : IsCyclic (centreQuotExInn G)) :
    ∀ a b : G, a * b = b * a := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  obtain ⟨g, hg⟩ := q.property
  have liftGenerator : zpowers (QuotientGroup.mk' (center G) g) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center G) y
    let xinn : centreQuotExInn G := ⟨MulAut.conj x, x, rfl⟩
    have inside : xinn ∈ zpowers q := hq.symm ▸ mem_top xinn
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp inside
    have cmp : MulAut.conj x = MulAut.conj (g ^ i) := by
      rw [map_zpow, hg]
      exact (congrArg Subtype.val hi).symm
    have central := (centreQuotEx09ConjugationEqualIff x (g ^ i)).mp cmp
    refine ⟨i, ?_⟩
    change (QuotientGroup.mk' (center G) g) ^ i = QuotientGroup.mk' (center G) x
    rw [← map_zpow]
    exact QuotientGroup.eq.mpr central
  exact (cyclicQuotientByCentreByPowerProducts
    (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, liftGenerator⟩)).1

theorem centreQuotEx09CyclicAutomorphisms (cyclic : IsCyclic (MulAut G)) :
    ∀ a b : G, a * b = b * a := by
  let : IsCyclic (MulAut G) := cyclic
  exact centreQuotEx09CyclicInner inferInstance

noncomputable def centreQuotEx09InnerEquivalence :
    G ⧸ center G ≃* centreQuotExInn G := by
  have ker : (MulAut.conj (G := G)).ker = center G := by
    ext x
    change (MulAut.conj x = 1) ↔ x ∈ center G
    rw [← (MulAut.conj (G := G)).map_one]
    simpa only [inv_one, one_mul] using centreQuotEx09ConjugationEqualIff x 1
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := G)))

-- x.grp.cosets.quotient-by-centre.11(a), the two hypothetical left cosets.
theorem centreQuotEx11TwoCosets (two : (center G).index = 2) (a : G) (outside : a ∉ center G) :
    (∀ z ∈ center G, a * z ∉ center G) ∧
    Nat.card ↥(a • (center G : Set G)) = Nat.card (center G) ∧
    Disjoint (center G : Set G) (a • (center G : Set G)) ∧
    (center G : Set G) ∪ a • (center G : Set G) = Set.univ := by
  let Z := center G
  have out (z : G) (hz : z ∈ Z) : a * z ∉ Z := by
    intro inside
    have ha := Z.mul_mem inside (Z.inv_mem hz)
    rw [mul_inv_cancel_right] at ha
    exact outside ha
  have disjoint : Disjoint (Z : Set G) (a • (Z : Set G)) := by
    refine Set.disjoint_left.mpr fun g gZ gaZ => ?_
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp gaZ
    exact out z hz gZ
  refine ⟨out, Nat.card_congr (leftCosetEquivSubgroup (s := Z) a), disjoint, ?_⟩
  apply Set.eq_univ_of_forall
  intro g
  by_cases inside : g ∈ Z
  · exact Or.inl inside
  · have ainv : a⁻¹ ∉ Z := fun h => outside (Z.inv_mem_iff.mp h)
    have mem : a⁻¹ * g ∈ Z :=
      (mul_mem_iff_of_index_two two).mpr (iff_of_false ainv inside)
    exact Or.inr ((mem_leftCoset_iff a).mpr mem)

-- x.grp.cosets.quotient-by-centre.11(b), continue the previous argument to contradiction.
theorem centreQuotEx11NotIndexTwo : (center G).index ≠ 2 := by
  intro two
  obtain ⟨a, outside, _⟩ := index_eq_two_iff_exists_notMem_and'.mp two
  have cover := (centreQuotEx11TwoCosets two a outside).2.2.2
  let C := closure ((center G : Set G) ∪ {a})
  have gen : C = ⊤ := by
    apply top_unique
    intro g _
    have mem : g ∈ (center G : Set G) ∪ a • (center G : Set G) :=
      cover.symm ▸ Set.mem_univ g
    rcases mem with gZ | gA
    · exact subset_closure (Or.inl gZ)
    · obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp gA
      exact C.mul_mem (subset_closure (Or.inr rfl)) (subset_closure (Or.inl hz))
  have generatedQuotient := (quotientOfCentreGeneratedByOneElement a).mp gen
  have cyclic : IsCyclic (G ⧸ center G) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, generatedQuotient⟩
  have one := centreQuotEx02CyclicOnlyTrivial cyclic
  change (center G).index = 1 at one
  omega

end GeneralQuotientByCentreExercises
section OrderSixClassEquationExercise

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

private theorem centreQuotClassCarrier (x : G) :
    (ConjClasses.mk x).carrier = Set.range (fun g : G => g * x * g⁻¹) := by
  ext y
  rw [Set.mem_range, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]

private theorem centreQuotClassSizeIndex (x : G) :
    Nat.card (ConjClasses.mk x).carrier = (centralizer ({x} : Set G)).index := by
  rw [centreQuotClassCarrier]
  exact Nat.card_congr (Conjugation.conjugationOrbitClassEquivCentralizerCosets x)

-- x.grp.cosets.quotient-by-centre.10, centre and centralisers without identifying G.
theorem centreQuotEx10CentreAndCentralisers [Finite G] (size : Nat.card G = 6)
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    center G = ⊥ ∧ ∀ x : G, x ≠ 1 →
      Nat.card (centralizer ({x} : Set G)) = 2 ∨ Nat.card (centralizer ({x} : Set G)) = 3 := by
  have trivial : center G = ⊥ :=
    primeProductCentreTrivialByDivisorCases Nat.prime_two Nat.prime_three size nonabelian
  refine ⟨trivial, fun x nonidentity => ?_⟩
  let C := centralizer ({x} : Set G)
  have xc : x ∈ C := mem_centralizer_singleton_iff.mpr (Commute.refl x)
  have nontrivial : Nontrivial C :=
    ⟨⟨⟨x, xc⟩, 1, fun h => nonidentity (congrArg Subtype.val h)⟩⟩
  let := nontrivial
  have lower : 1 < Nat.card C := Finite.one_lt_card
  have proper : C ≠ ⊤ := by
    intro eq
    have mem : x ∈ center G := Set.singleton_subset_iff.mp
      (centralizer_eq_top_iff_subset.mp eq)
    rw [trivial, mem_bot] at mem
    exact nonidentity mem
  have idxNotOne : C.index ≠ 1 := fun e => proper (index_eq_one.mp e)
  have two : 2 ≤ C.index := by
    have pos := C.index_pos
    omega
  have upper : Nat.card C < 6 := by
    calc
      Nat.card C < 2 * Nat.card C := by omega
      _ ≤ C.index * Nat.card C := Nat.mul_le_mul_right _ two
      _ = 6 := C.index_mul_card.trans size
  have dvd := C.card_subgroup_dvd_card
  rw [size] at dvd
  exact (by decide : ∀ i : Fin 6, 1 < i.val → i.val ∣ 6 → i.val = 2 ∨ i.val = 3)
    ⟨Nat.card C, upper⟩ lower dvd

-- The class sizes are counted by the class equation, not by an isomorphism to S3.
theorem centreQuotEx10Classes [Finite G] (size : Nat.card G = 6)
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    Set.ncard {c : ConjClasses G | Nat.card c.carrier = 1} = 1 ∧
    Set.ncard {c : ConjClasses G | Nat.card c.carrier = 2} = 1 ∧
    Set.ncard {c : ConjClasses G | Nat.card c.carrier = 3} = 1 ∧
    ∀ c : ConjClasses G, Nat.card c.carrier = 1 ∨ Nat.card c.carrier = 2 ∨ Nat.card c.carrier = 3 := by
  classical
  have A := centreQuotEx10CentreAndCentralisers size nonabelian
  have oneClass : (ConjClasses.mk (1 : G)).carrier = {1} := by
    rw [centreQuotClassCarrier]
    ext x
    simp
  have counts (x : G) (ne : x ≠ 1) :
      Nat.card (ConjClasses.mk x).carrier = 2 ∨ Nat.card (ConjClasses.mk x).carrier = 3 := by
    have eq := (centralizer ({x} : Set G)).index_mul_card
    rw [← centreQuotClassSizeIndex, size] at eq
    rcases A.2 x ne with a | b
    · rw [a] at eq
      exact Or.inr (by omega)
    · rw [b] at eq
      exact Or.inl (by omega)
  have oneIff (c : ConjClasses G) :
      Nat.card c.carrier = 1 ↔ c = ConjClasses.mk (1 : G) := by
    induction c using Quotient.inductionOn with
    | _ x =>
      change Nat.card (ConjClasses.mk x).carrier = 1 ↔ ConjClasses.mk x = ConjClasses.mk (1 : G)
      constructor
      · intro eq
        by_cases hx : x = 1
        · rw [hx]
        · rcases counts x hx with a | b <;> omega
      · intro eq
        rw [eq, oneClass]
        exact Set.ncard_singleton _
  have noncenterIff (c : ConjClasses G) :
      c ∈ ConjClasses.noncenter G ↔ c ≠ ConjClasses.mk (1 : G) := by
    induction c using Quotient.inductionOn with
    | _ x =>
      change ConjClasses.mk x ∈ ConjClasses.noncenter G ↔
        ConjClasses.mk x ≠ ConjClasses.mk (1 : G)
      rw [ConjClasses.mem_noncenter]
      constructor
      · intro nt eq
        rw [eq, oneClass] at nt
        exact Set.not_nontrivial_singleton nt
      · intro ne
        have hx : x ≠ 1 := fun h => ne (congrArg ConjClasses.mk h)
        have lower : 1 < Nat.card (ConjClasses.mk x).carrier :=
          (counts x hx).elim (fun h => by omega) (fun h => by omega)
        exact Set.one_lt_ncard_iff_nontrivial.mp lower
  let : Fintype (ConjClasses.noncenter G) := Fintype.ofFinite _
  let s := (ConjClasses.noncenter G).toFinset
  let s₂ := s.filter (fun c => Nat.card c.carrier = 2)
  let s₃ := s.filter (fun c => Nat.card c.carrier = 3)
  have possible (c : ConjClasses G) :
      Nat.card c.carrier = 1 ∨ Nat.card c.carrier = 2 ∨ Nat.card c.carrier = 3 := by
    induction c using Quotient.inductionOn with
    | _ x =>
      change Nat.card (ConjClasses.mk x).carrier = 1 ∨
        Nat.card (ConjClasses.mk x).carrier = 2 ∨ Nat.card (ConjClasses.mk x).carrier = 3
      by_cases hx : x = 1
      · exact Or.inl ((oneIff _).mpr (congrArg ConjClasses.mk hx))
      · exact Or.inr (counts x hx)
  have twoOrThree (c : ConjClasses G) (hc : c ∈ s) :
      Nat.card c.carrier = 2 ∨ Nat.card c.carrier = 3 :=
    (possible c).resolve_left (fun h =>
      (noncenterIff c).mp (Set.mem_toFinset.mp hc) ((oneIff c).mp h))
  have union : s₂ ∪ s₃ = s := by
    ext c
    simp only [s₂, s₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      exact (twoOrThree c h).elim (fun e => Or.inl ⟨h, e⟩) (fun e => Or.inr ⟨h, e⟩)
  have disjoint : Disjoint s₂ s₃ := by
    apply Finset.disjoint_left.mpr
    intro c h₂ h₃
    have a := (Finset.mem_filter.mp h₂).2
    have b := (Finset.mem_filter.mp h₃).2
    omega
  have classEq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [A.1, Subgroup.card_bot, size, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype] at classEq
  have sumEq := Finset.sum_set_coe (f := fun c : ConjClasses G => Nat.card c.carrier)
    (ConjClasses.noncenter G)
  have count : 1 + ∑ c ∈ s, Nat.card c.carrier = 6 :=
    (congrArg (fun n : ℕ => 1 + n) sumEq).symm.trans classEq
  rw [← union, Finset.sum_union disjoint] at count
  have aSum : ∑ c ∈ s₂, Nat.card c.carrier = s₂.card * 2 :=
    Finset.sum_const_nat fun c h => (Finset.mem_filter.mp h).2
  have bSum : ∑ c ∈ s₃, Nat.card c.carrier = s₃.card * 3 :=
    Finset.sum_const_nat fun c h => (Finset.mem_filter.mp h).2
  rw [aSum, bSum] at count
  have a : s₂.card = 1 := by omega
  have b : s₃.card = 1 := by omega
  have eqOne : {c : ConjClasses G | Nat.card c.carrier = 1} = {ConjClasses.mk (1 : G)} :=
    Set.ext oneIff
  have eqTwo : {c : ConjClasses G | Nat.card c.carrier = 2} = (s₂ : Set (ConjClasses G)) := by
    ext c
    simp only [s₂, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨Set.mem_toFinset.mpr ((noncenterIff _).mpr (fun e => by
      have one := (oneIff _).mpr e
      omega)), h⟩, And.right⟩
  have eqThree : {c : ConjClasses G | Nat.card c.carrier = 3} = (s₃ : Set (ConjClasses G)) := by
    ext c
    simp only [s₃, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨Set.mem_toFinset.mpr ((noncenterIff _).mpr (fun e => by
      have one := (oneIff _).mpr e
      omega)), h⟩, And.right⟩
  exact ⟨by rw [eqOne, Set.ncard_singleton], by rwa [eqTwo, Set.ncard_coe_finset],
    by rwa [eqThree, Set.ncard_coe_finset], possible⟩

end OrderSixClassEquationExercise
section SmallGroupsCommutingCounts

open Subgroup

private def centreQuotExClassTable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  Finset.univ.image fun g => g * x * g⁻¹

private theorem centreQuotMemClassTable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {x y : G} :
    y ∈ centreQuotExClassTable x ↔ ConjClasses.mk x = ConjClasses.mk y := by
  simp only [centreQuotExClassTable, Finset.mem_image, Finset.mem_univ, true_and,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]

private theorem centreQuotClassCountByRepresentatives {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} (rep : Fin n → G)
    (covers : ∀ x : G, ∃ i : Fin n, x ∈ centreQuotExClassTable (rep i))
    (distinct : ∀ i j : Fin n, rep j ∈ centreQuotExClassTable (rep i) → i = j) :
    Nat.card (ConjClasses G) = n := by
  let f (i : Fin n) := ConjClasses.mk (rep i)
  have bij : Function.Bijective f := by
    refine ⟨fun i j e => distinct i j (centreQuotMemClassTable.mpr e), ?_⟩
    intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i, hi⟩ := covers x
      exact ⟨i, centreQuotMemClassTable.mp hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

private theorem centreQuotCentreFromUniqueSingleton {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (onlyOne : ∀ x : G, (centreQuotExClassTable x).card = 1 → x = 1) :
    Nat.card (center G) = 1 := by
  have trivial : center G = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    apply mem_bot.mpr
    apply onlyOne
    have e : centreQuotExClassTable x = {x} := by
      ext y
      simp only [centreQuotExClassTable, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨g, rfl⟩
        rw [mem_center_iff.mp hx g, mul_inv_cancel_right]
      · rintro rfl
        exact ⟨1, by simp⟩
    rw [e, Finset.card_singleton]
  rw [trivial, Subgroup.card_bot]

private abbrev CentreQuotExS4 := Equiv.Perm (Fin 4)
private abbrev CentreQuotExA4 := alternatingGroup (Fin 4)

private abbrev centreQuotExT12 : CentreQuotExS4 := Equiv.swap 0 1
private abbrev centreQuotExT23 : CentreQuotExS4 := Equiv.swap 1 2
private abbrev centreQuotExT34 : CentreQuotExS4 := Equiv.swap 2 3
private def centreQuotExA4a : CentreQuotExA4 :=
  ⟨centreQuotExT12 * centreQuotExT23, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def centreQuotExA4b : CentreQuotExA4 :=
  ⟨centreQuotExT12 * centreQuotExT34, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def centreQuotExA4Reps : Fin 4 → CentreQuotExA4 :=
  ![1, centreQuotExA4b, centreQuotExA4a, centreQuotExA4a⁻¹]

private abbrev CentreQuotExD5 := DihedralGroup 5
private abbrev centreQuotExD5r : CentreQuotExD5 := DihedralGroup.r 1
private abbrev centreQuotExD5s : CentreQuotExD5 := DihedralGroup.sr 0
private def centreQuotExD5Reps : Fin 4 → CentreQuotExD5 :=
  ![1, centreQuotExD5r, centreQuotExD5r ^ 2, centreQuotExD5s]

private def centreQuotExS4Reps : Fin 5 → CentreQuotExS4 :=
  ![1, centreQuotExT12, centreQuotExT12 * centreQuotExT34, centreQuotExT12 * centreQuotExT23,
    centreQuotExT12 * centreQuotExT23 * centreQuotExT34]

-- x.grp.cosets.quotient-by-centre.01, named classes and the class-count formula.
theorem centreQuotEx01ClassSizes :
    List.ofFn (fun i => (centreQuotExClassTable (centreQuotExA4Reps i)).card) = [1, 3, 4, 4] ∧
    List.ofFn (fun i => (centreQuotExClassTable (centreQuotExD5Reps i)).card) = [1, 2, 2, 5] ∧
    List.ofFn (fun i => (centreQuotExClassTable (centreQuotExS4Reps i)).card) = [1, 6, 3, 8, 6] ∧
    centreQuotExClassTable centreQuotExD5r = {centreQuotExD5r, centreQuotExD5r ^ 4} ∧
    centreQuotExClassTable (centreQuotExD5r ^ 2) = {centreQuotExD5r ^ 2, centreQuotExD5r ^ 3} ∧
    centreQuotExClassTable centreQuotExD5s = Finset.univ.image (fun i : ZMod 5 => DihedralGroup.sr i) := by
  decide

private noncomputable def centreQuotExProbability (G : Type*) [Group G] : ℚ :=
  (Nat.card {p : G × G // Commute p.1 p.2} : ℚ) / (Nat.card G : ℚ) ^ 2

private theorem centreQuotExCommutingData (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {n k P : ℕ} (order : Nat.card G = n) (classes : Nat.card (ConjClasses G) = k)
    (onlyOne : ∀ x : G, (centreQuotExClassTable x).card = 1 → x = 1) (pairs : k * n = P) :
    Nat.card G = n ∧ Nat.card (center G) = 1 ∧ Nat.card (ConjClasses G) = k ∧
    Nat.card {p : G × G // Commute p.1 p.2} = P ∧
    centreQuotExProbability G = (P : ℚ) / (n : ℚ) ^ 2 := by
  have Pcard := (card_comm_eq_card_conjClasses_mul_card G).trans
    ((congrArg₂ Nat.mul classes order).trans pairs)
  exact ⟨order, centreQuotCentreFromUniqueSingleton onlyOne, classes, Pcard,
    by rw [centreQuotExProbability, Pcard, order]⟩

theorem centreQuotEx01AlternatingFour :
    Nat.card CentreQuotExA4 = 12 ∧ Nat.card (center CentreQuotExA4) = 1 ∧
    Nat.card (ConjClasses CentreQuotExA4) = 4 ∧
    Nat.card {p : CentreQuotExA4 × CentreQuotExA4 // Commute p.1 p.2} = 48 ∧
    centreQuotExProbability CentreQuotExA4 = (1/3 : ℚ) ∧
    centreQuotExProbability CentreQuotExA4 < (5/8 : ℚ) := by
  have data := centreQuotExCommutingData CentreQuotExA4
    (n := 12) (k := 4) (P := 48) (by rw [Nat.card_eq_fintype_card]; decide)
    (centreQuotClassCountByRepresentatives centreQuotExA4Reps (by decide) (by decide))
    (by decide) (by decide)
  refine ⟨data.1, data.2.1, data.2.2.1, data.2.2.2.1, ?_, ?_⟩ <;>
    rw [data.2.2.2.2] <;> norm_num

theorem centreQuotEx01DihedralFive :
    Nat.card CentreQuotExD5 = 10 ∧ Nat.card (center CentreQuotExD5) = 1 ∧
    Nat.card (ConjClasses CentreQuotExD5) = 4 ∧
    Nat.card {p : CentreQuotExD5 × CentreQuotExD5 // Commute p.1 p.2} = 40 ∧
    centreQuotExProbability CentreQuotExD5 = (2/5 : ℚ) ∧
    centreQuotExProbability CentreQuotExD5 < (5/8 : ℚ) := by
  have data := centreQuotExCommutingData CentreQuotExD5
    (n := 10) (k := 4) (P := 40) DihedralGroup.nat_card
    (centreQuotClassCountByRepresentatives centreQuotExD5Reps (by decide) (by decide))
    (by decide) (by decide)
  refine ⟨data.1, data.2.1, data.2.2.1, data.2.2.2.1, ?_, ?_⟩ <;>
    rw [data.2.2.2.2] <;> norm_num

theorem centreQuotEx01SymmetricFour :
    Nat.card CentreQuotExS4 = 24 ∧ Nat.card (center CentreQuotExS4) = 1 ∧
    Nat.card (ConjClasses CentreQuotExS4) = 5 ∧
    Nat.card {p : CentreQuotExS4 × CentreQuotExS4 // Commute p.1 p.2} = 120 ∧
    centreQuotExProbability CentreQuotExS4 = (5/24 : ℚ) ∧
    centreQuotExProbability CentreQuotExS4 < (5/8 : ℚ) := by
  have data := centreQuotExCommutingData CentreQuotExS4
    (n := 24) (k := 5) (P := 120)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide)
    (centreQuotClassCountByRepresentatives centreQuotExS4Reps (by decide) (by decide))
    (by decide) (by decide)
  refine ⟨data.1, data.2.1, data.2.2.1, data.2.2.2.1, ?_, ?_⟩ <;>
    rw [data.2.2.2.2] <;> norm_num

end SmallGroupsCommutingCounts
section SmallCentralQuotientWitnesses

open Subgroup
open scoped Pointwise

private abbrev CentreQuotExD4 := DihedralGroup 4
private abbrev centreQuotExD4r : CentreQuotExD4 := DihedralGroup.r 1
private abbrev centreQuotExD4s : CentreQuotExD4 := DihedralGroup.sr 0
private abbrev CentreQuotExS3 := Equiv.Perm (Fin 3)

private def centreQuotExD4CentreList : Finset CentreQuotExD4 := {1, centreQuotExD4r ^ 2}

private theorem centreQuotExD4CentreMem (x : CentreQuotExD4) :
    x ∈ center CentreQuotExD4 ↔ x ∈ centreQuotExD4CentreList := by
  rw [mem_center_iff]
  exact (by decide : ∀ x : CentreQuotExD4, (∀ g : CentreQuotExD4, g * x = x * g) ↔
    x ∈ centreQuotExD4CentreList) x

private theorem centreQuotExD4CentreSize : Nat.card (center CentreQuotExD4) = 2 := by
  exact (Nat.subtype_card centreQuotExD4CentreList (fun x => (centreQuotExD4CentreMem x).symm)).trans
    (by decide)

private theorem centreQuotExD4Index : (center CentreQuotExD4).index = 4 := by
  have count := (center CentreQuotExD4).index_mul_card
  rw [centreQuotExD4CentreSize, DihedralGroup.nat_card] at count
  omega

-- x.grp.cosets.quotient-by-centre.02(b) and .11(c).
theorem centreQuotEx02D4HasKleinQuotient :
    Nat.card CentreQuotExD4 = 8 ∧ Nat.card (center CentreQuotExD4) = 2 ∧
    (center CentreQuotExD4).index = 4 ∧
    Nonempty ((CentreQuotExD4 ⧸ center CentreQuotExD4) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let : IsKleinFour (CentreQuotExD4 ⧸ center CentreQuotExD4) :=
    centreIndexFourGivesKleinFour centreQuotExD4Index
  exact ⟨DihedralGroup.nat_card, centreQuotExD4CentreSize, centreQuotExD4Index,
    IsKleinFour.nonempty_mulEquiv⟩

private theorem centreQuotExS3TrivialCentre : center CentreQuotExS3 = ⊥ := by
  ext x
  rw [mem_center_iff, mem_bot]
  exact (by decide : ∀ x : CentreQuotExS3, (∀ g : CentreQuotExS3, g*x = x*g) ↔ x=1) x

-- x.grp.cosets.quotient-by-centre.02(c), gZ maps to g because Z is trivial.
noncomputable def centreQuotEx02S3HasSelfQuotient :
    (CentreQuotExS3 ⧸ center CentreQuotExS3) ≃* CentreQuotExS3 :=
  (QuotientGroup.quotientMulEquivOfEq centreQuotExS3TrivialCentre).trans QuotientGroup.quotientBot

private abbrev CentreQuotExC4 := Multiplicative (ZMod 4)
private def centreQuotExC4N : Subgroup CentreQuotExC4 := zpowers (Multiplicative.ofAdd 2)

private theorem centreQuotExC4NTwoElements (x : CentreQuotExC4) :
    x ∈ centreQuotExC4N ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 := by
  let a : CentreQuotExC4 := Multiplicative.ofAdd 2
  have order : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  change x ∈ zpowers a ↔ x = 1 ∨ x = a
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
    rw [← zpow_mod_orderOf, order] at hj
    change a ^ (j % (2 : ℤ)) = x at hj
    have jtwo : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases jtwo with zero | one
    · rw [zero, zpow_zero] at hj
      exact Or.inl hj.symm
    · rw [one, zpow_one] at hj
      exact Or.inr hj.symm
  · rintro (rfl | rfl)
    · exact (zpowers a).one_mem
    · exact mem_zpowers a

-- x.grp.cosets.quotient-by-centre.02(d), C4 and the subgroup {0,2}.
theorem centreQuotEx02CentralKernelProper :
    centreQuotExC4N ≤ center CentreQuotExC4 ∧ centreQuotExC4N ≠ center CentreQuotExC4 ∧
    Nat.card (CentreQuotExC4 ⧸ centreQuotExC4N) = 2 ∧
    IsCyclic (CentreQuotExC4 ⧸ centreQuotExC4N) := by
  have two : Nat.card centreQuotExC4N = 2 := by
    exact (Nat.subtype_card ({1, Multiplicative.ofAdd 2} : Finset CentreQuotExC4)
      (by intro x; simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (centreQuotExC4NTwoElements x).symm)).trans (by decide)
  have size := centreQuotExC4N.index_mul_card
  rw [two, show Nat.card CentreQuotExC4 = 4 from Nat.card_zmod 4] at size
  have quotient : Nat.card (CentreQuotExC4 ⧸ centreQuotExC4N) = 2 := by
    change centreQuotExC4N.index = 2
    omega
  refine ⟨by rw [Subgroup.center_eq_top]; exact le_top, ?_, quotient,
    isCyclic_of_prime_card quotient⟩
  intro eq
  have h : (Multiplicative.ofAdd 1 : CentreQuotExC4) ∈ centreQuotExC4N := by
    rw [eq, Subgroup.center_eq_top]
    exact mem_top _
  have bad := (centreQuotExC4NTwoElements _).mp h
  exact (by decide : ¬ ((Multiplicative.ofAdd 1 : CentreQuotExC4) = 1 ∨
    (Multiplicative.ofAdd 1 : CentreQuotExC4) = Multiplicative.ofAdd 2)) bad

private abbrev CentreQuotExD6 := DihedralGroup 6
private abbrev centreQuotExD6r : CentreQuotExD6 := DihedralGroup.r 1
private abbrev centreQuotExD6s : CentreQuotExD6 := DihedralGroup.sr 0

private def centreQuotExD6CentreList : Finset CentreQuotExD6 := {1, centreQuotExD6r ^ 3}

private theorem centreQuotExD6CentreZPowers :
    center CentreQuotExD6 = zpowers (centreQuotExD6r ^ 3) := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide : Even 6) (by decide)]
  rfl

private theorem centreQuotExD6CentreMem (x : CentreQuotExD6) :
    x ∈ center CentreQuotExD6 ↔ x ∈ centreQuotExD6CentreList := by
  rw [centreQuotExD6CentreZPowers]
  have order : orderOf (centreQuotExD6r ^ 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
    rw [← zpow_mod_orderOf, order] at hj
    change (centreQuotExD6r ^ 3) ^ (j % (2 : ℤ)) = x at hj
    have alt : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases alt with z | o
    · rw [z, zpow_zero] at hj
      rw [← hj]
      decide
    · rw [o, zpow_one] at hj
      rw [← hj]
      decide
  · intro h
    simp only [centreQuotExD6CentreList, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact (zpowers _).one_mem
    · exact mem_zpowers _

private def centreQuotExD6Cosets : Finset (Finset CentreQuotExD6) :=
  Finset.univ.image (fun i : Fin 3 => {centreQuotExD6r ^ i.val, centreQuotExD6r ^ (i.val + 3)}) ∪
  Finset.univ.image (fun i : Fin 3 =>
    {centreQuotExD6r ^ i.val * centreQuotExD6s, centreQuotExD6r ^ (i.val + 3) * centreQuotExD6s})

-- x.grp.cosets.quotient-by-centre.04, all six cosets pair g with g r³.
theorem centreQuotEx04DihedralSixCosets :
    (center CentreQuotExD6 : Set CentreQuotExD6) = centreQuotExD6CentreList ∧
    (Finset.univ.image (fun g : CentreQuotExD6 =>
      centreQuotExD6CentreList.image (fun z => g * z))) = centreQuotExD6Cosets ∧
    centreQuotExD6Cosets.card = 6 := by
  exact ⟨Set.ext centreQuotExD6CentreMem, by decide, by decide⟩

theorem centreQuotEx04DihedralSixNonabelianQuotient :
    let Q := CentreQuotExD6 ⧸ center CentreQuotExD6
    let f := QuotientGroup.mk' (center CentreQuotExD6)
    Nat.card Q = 6 ∧ orderOf (f centreQuotExD6r) = 3 ∧ orderOf (f centreQuotExD6s) = 2 ∧
    centreQuotExD6s * centreQuotExD6r = centreQuotExD6r ^ 5 * centreQuotExD6s ∧
    (centreQuotExD6CentreList.image (fun z => (centreQuotExD6r * centreQuotExD6s) * z)) =
      {centreQuotExD6r * centreQuotExD6s, centreQuotExD6r ^ 4 * centreQuotExD6s} ∧
    f centreQuotExD6s * f centreQuotExD6r ≠ f centreQuotExD6r * f centreQuotExD6s ∧
    Nonempty (Q ≃* CentreQuotExS3) := by
  let Q := CentreQuotExD6 ⧸ center CentreQuotExD6
  let f := QuotientGroup.mk' (center CentreQuotExD6)
  have cz : Nat.card (center CentreQuotExD6) = 2 :=
    (Nat.subtype_card centreQuotExD6CentreList (fun x => (centreQuotExD6CentreMem x).symm)).trans
      (by decide)
  have c := (center CentreQuotExD6).index_mul_card
  change Nat.card Q * Nat.card (center CentreQuotExD6) = Nat.card CentreQuotExD6 at c
  rw [cz, DihedralGroup.nat_card] at c
  have size : Nat.card Q = 6 := by omega
  have rorder : orderOf (f centreQuotExD6r) = 3 := by
    apply orderOf_eq_prime (p := 3)
    · rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ((centreQuotExD6CentreMem _).mpr (by decide))
    · intro eq
      exact (by decide : centreQuotExD6r ∉ centreQuotExD6CentreList)
        ((centreQuotExD6CentreMem _).mp ((QuotientGroup.eq_one_iff _).mp eq))
  have sorder : orderOf (f centreQuotExD6s) = 2 := by
    apply orderOf_eq_prime (p := 2)
    · rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ((centreQuotExD6CentreMem _).mpr (by decide))
    · intro eq
      exact (by decide : centreQuotExD6s ∉ centreQuotExD6CentreList)
        ((centreQuotExD6CentreMem _).mp ((QuotientGroup.eq_one_iff _).mp eq))
  have noncommute : f centreQuotExD6s * f centreQuotExD6r ≠ f centreQuotExD6r * f centreQuotExD6s := by
    rw [← map_mul, ← map_mul]
    intro eq
    exact (by decide : (centreQuotExD6s * centreQuotExD6r)⁻¹ * (centreQuotExD6r * centreQuotExD6s) ∉
      centreQuotExD6CentreList) ((centreQuotExD6CentreMem _).mp (QuotientGroup.eq.mp eq))
  refine ⟨size, rorder, sorder, by decide, by decide, noncommute, ?_⟩
  rcases Arche.Lessons.Foundations.MixedSheet.exerciseGroupsOfOrderSix size with cyclic | iso
  · let : IsCyclic Q := cyclic
    exact (noncommute ((IsCyclic.commGroup (α := Q)).mul_comm _ _)).elim
  · exact iso

private abbrev CentreQuotExV4 := Multiplicative (ZMod 2 × ZMod 2)
private def centreQuotExV4a : CentreQuotExV4 := Multiplicative.ofAdd (1, 0)
private def centreQuotExV4b : CentreQuotExV4 := Multiplicative.ofAdd (0, 1)

-- x.grp.cosets.quotient-by-centre.05, rejected D and necessity of the commuting hypothesis.
theorem centreQuotEx05FourGroupTwoCommutingGenerators :
    Commute centreQuotExV4a centreQuotExV4b ∧
    Subgroup.closure ({centreQuotExV4a, centreQuotExV4b} : Set CentreQuotExV4) = ⊤ ∧
    ¬ IsCyclic CentreQuotExV4 := by
  refine ⟨mul_comm _ _, ?_, ?_⟩
  · let C := Subgroup.closure ({centreQuotExV4a, centreQuotExV4b} : Set CentreQuotExV4)
    have a : centreQuotExV4a ∈ C := subset_closure (by simp)
    have b : centreQuotExV4b ∈ C := subset_closure (by simp)
    apply top_unique
    intro x _
    rcases (by decide : ∀ x : CentreQuotExV4,
      x = 1 ∨ x = centreQuotExV4a ∨ x = centreQuotExV4b ∨ x = centreQuotExV4a * centreQuotExV4b) x
      with rfl | rfl | rfl | rfl
    · exact C.one_mem
    · exact a
    · exact b
    · exact C.mul_mem a b
  · rintro ⟨x, hx⟩
    have card : Nat.card CentreQuotExV4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
    have sq := (by decide : ∀ x : CentreQuotExV4, x ^ 2 = 1) x
    have dvd := orderOf_dvd_iff_pow_eq_one.mpr sq
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, card] at dvd
    exact (by decide : ¬ 4 ∣ 2) dvd

theorem centreQuotEx05D4NoncommutingGenerators :
    closure ((center CentreQuotExD4 : Set CentreQuotExD4) ∪
      {centreQuotExD4r, centreQuotExD4s}) = ⊤ ∧
    centreQuotExD4r * centreQuotExD4s ≠ centreQuotExD4s * centreQuotExD4r := by
  refine ⟨?_, by decide⟩
  have gen := (NormalSubgroups.dihedralRotationsNormalByGenerators 4).1
  apply top_unique
  rw [← gen]
  exact Subgroup.closure_mono Set.subset_union_right

-- x.grp.cosets.quotient-by-centre.06, the same actual two-element coset from distinct representatives.
theorem centreQuotEx06D4CosetCounterexample :
    let r := centreQuotExD4r
    let s := centreQuotExD4s
    (centreQuotExD4CentreList.image fun z => (r * s) * z) = {r*s,r^3*s} ∧
    (centreQuotExD4CentreList.image fun z => (s * r) * z) = {r*s,r^3*s} ∧
    ((r * s : CentreQuotExD4) : CentreQuotExD4 ⧸ center CentreQuotExD4) =
      ((s * r : CentreQuotExD4) : CentreQuotExD4 ⧸ center CentreQuotExD4) ∧ r*s ≠ s*r := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  apply QuotientGroup.eq.mpr
  rw [centreQuotExD4CentreMem]
  decide

-- x.grp.cosets.quotient-by-centre.07, identity centraliser and the two exact counts.
theorem centreQuotEx07WrongHalfBound :
    (∀ G : Type*, ∀ [Group G], centralizer ({1} : Set G) = ⊤) ∧
    Nat.card {p : CentreQuotExD4 × CentreQuotExD4 // Commute p.1 p.2} = 40 ∧
    Nat.card CentreQuotExD4 ^ 2 = 64 ∧
    2 * Nat.card {p : CentreQuotExD4 × CentreQuotExD4 // Commute p.1 p.2} > Nat.card CentreQuotExD4 ^ 2 ∧
    Nat.card {p : CentreQuotExS3 × CentreQuotExS3 // Commute p.1 p.2} = 18 ∧
    Nat.card CentreQuotExS3 ^ 2 = 36 := by
  have dcard : Nat.card (ConjClasses CentreQuotExD4) = 5 :=
    centreQuotClassCountByRepresentatives
      ![1, centreQuotExD4r, centreQuotExD4r ^ 2, centreQuotExD4s, centreQuotExD4r * centreQuotExD4s]
      (by decide) (by decide)
  let t : CentreQuotExS3 := Equiv.swap 0 1
  have scard : Nat.card (ConjClasses CentreQuotExS3) = 3 :=
    centreQuotClassCountByRepresentatives ![1, t, t * Equiv.swap 1 2] (by decide) (by decide)
  have n₆ : Nat.card CentreQuotExS3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have n₈ : Nat.card CentreQuotExD4 = 8 := DihedralGroup.nat_card
  have dPairs := (card_comm_eq_card_conjClasses_mul_card CentreQuotExD4).trans
    ((congrArg₂ Nat.mul dcard n₈).trans (by decide : 5 * 8 = 40))
  have sPairs := (card_comm_eq_card_conjClasses_mul_card CentreQuotExS3).trans
    ((congrArg₂ Nat.mul scard n₆).trans (by decide : 3 * 6 = 18))
  have dTotal := (congrArg (fun n : ℕ => n ^ 2) n₈).trans (by decide : 8 ^ 2 = 64)
  have sTotal := (congrArg (fun n : ℕ => n ^ 2) n₆).trans (by decide : 6 ^ 2 = 36)
  exact ⟨fun G _ => centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (center G).one_mem),
    dPairs, dTotal, by rw [dPairs, dTotal]; decide, sPairs, sTotal⟩

theorem centreQuotEx10NamedS3Classes :
    let a : CentreQuotExS3 := Equiv.swap 0 1
    let b : CentreQuotExS3 := Equiv.swap 0 2
    let c : CentreQuotExS3 := Equiv.swap 1 2
    centreQuotExClassTable (1 : CentreQuotExS3) = {1} ∧
    centreQuotExClassTable (a * c) = {a * c, (a * c)⁻¹} ∧
    centreQuotExClassTable a = {a, b, c} := by
  decide

-- The rejected line G in Exercise 5 and the false claim of Exercise 6.
theorem centreQuotEx06AbelianQuotientNonabelianWitness :
    (∀ x y : CentreQuotExD4 ⧸ center CentreQuotExD4, x * y = y * x) ∧
    ∃ r s : CentreQuotExD4, r * s ≠ s * r := by
  let : IsKleinFour (CentreQuotExD4 ⧸ center CentreQuotExD4) :=
    centreIndexFourGivesKleinFour centreQuotExD4Index
  let : IsMulCommutative (CentreQuotExD4 ⧸ center CentreQuotExD4) := IsKleinFour.isMulCommutative
  exact ⟨fun x y => mul_comm' x y, centreQuotExD4r, centreQuotExD4s, by decide⟩

theorem centreQuotEx04DihedralQuotientCentreless :
    center (CentreQuotExD6 ⧸ center CentreQuotExD6) = ⊥ := by
  obtain ⟨e⟩ := centreQuotEx04DihedralSixNonabelianQuotient.2.2.2.2.2.2
  apply le_antisymm ?_ bot_le
  intro x hx
  have h : e x ∈ center CentreQuotExS3 := (Subgroup.map_center_eq e) ▸
    (show e x ∈ (center (CentreQuotExD6 ⧸ center CentreQuotExD6)).map e.toMonoidHom from
      ⟨x, hx, rfl⟩)
  rw [centreQuotExS3TrivialCentre, mem_bot] at h
  exact mem_bot.mpr (e.injective (h.trans e.map_one.symm))

end SmallCentralQuotientWitnesses
section AffineOrderTwentyOneExercise

open Subgroup

private abbrev CentreQuotExR7 := Multiplicative (ZMod 7)
private def centreQuotExScaleTwo : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
private abbrev CentreQuotExMultipliers := zpowers centreQuotExScaleTwo

private def centreQuotExMultiply : (ZMod 7)ˣ →* MulAut CentreQuotExR7 where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd (u.val * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((u⁻¹).val * x.toAdd)
      left_inv := fun x => by
        change (u⁻¹).val * (u.val * x.toAdd) = x.toAdd
        rw [← mul_assoc]
        change (↑(u⁻¹ * u) : ZMod 7) * x.toAdd = x.toAdd
        simp
      right_inv := fun x => by
        change u.val * ((u⁻¹).val * x.toAdd) = x.toAdd
        rw [← mul_assoc]
        change (↑(u * u⁻¹) : ZMod 7) * x.toAdd = x.toAdd
        simp
      map_mul' := fun a b => by
        change u.val * (a.toAdd + b.toAdd) = u.val * a.toAdd + u.val * b.toAdd
        rw [mul_add] }
  map_one' := by
    ext x
    change (1 : ZMod 7) * x.toAdd = x.toAdd
    rw [one_mul]
  map_mul' := fun u v => by
    ext x
    change u.val * v.val * x.toAdd = u.val * (v.val * x.toAdd)
    rw [mul_assoc]

private def centreQuotExAffineAction : CentreQuotExMultipliers →* MulAut CentreQuotExR7 :=
  centreQuotExMultiply.comp (Subgroup.subtype CentreQuotExMultipliers)

private abbrev CentreQuotExAffine := CentreQuotExR7 ⋊[centreQuotExAffineAction] CentreQuotExMultipliers

-- x.grp.cosets.quotient-by-centre.03(a), translations and powers of multiplication by 2.
theorem centreQuotEx03AffineExample :
    Nat.card CentreQuotExAffine = 21 ∧ ¬ (∀ a b : CentreQuotExAffine, a * b = b * a) ∧
    Nat.card (center CentreQuotExAffine) = 1 := by
  let e : CentreQuotExAffine ≃ CentreQuotExR7 × CentreQuotExMultipliers :=
    ⟨fun x => (x.left, x.right), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have twoOrder : orderOf centreQuotExScaleTwo = 3 := orderOf_eq_prime (by decide) (by decide)
  have size : Nat.card CentreQuotExAffine = 21 := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zpowers, twoOrder]
    change Nat.card (ZMod 7) * 3 = 21
    rw [Nat.card_zmod]
  let u : CentreQuotExMultipliers := ⟨centreQuotExScaleTwo, mem_zpowers _⟩
  let t : CentreQuotExAffine := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let d : CentreQuotExAffine := SemidirectProduct.inr u
  have ne : ¬ (∀ a b : CentreQuotExAffine, a * b = b * a) := by
    intro commute
    have e := congrArg (fun x : CentreQuotExAffine => x.left.toAdd) (commute t d)
    change (1 : ZMod 7) + (1 : (ZMod 7)ˣ).val * 0 =
      0 + centreQuotExScaleTwo.val * 1 at e
    have wrong : (1 : ZMod 7) = 2 := by simpa [centreQuotExScaleTwo] using e
    exact (by decide : (1 : ZMod 7) ≠ 2) wrong
  have cz : Nat.card (center CentreQuotExAffine) = 1 := by
    let : Finite CentreQuotExAffine := Nat.finite_of_card_ne_zero (size.trans_ne (by decide))
    have candidates := centreQuotEx03ActualCentreAmongCandidates ne
    rw [size, centreQuotEx03ArithmeticCandidates.1, Finset.mem_singleton] at candidates
    exact candidates
  exact ⟨size, ne, cz⟩

end AffineOrderTwentyOneExercise

end

section

open Subgroup

variable {G : Type*} [Group G]

theorem quotientByCentreExercise12MinimalWithoutSmallGroupList [Finite G]
    (nonabelian : ¬ ∀ a b : G, a*b = b*a)
    (abelianQuotient : ∀ a b : G ⧸ center G, a*b = b*a) : 8 ≤ Nat.card G := by
  let q := QuotientGroup.mk' (center G)
  have nontrivial : center G ≠ ⊥ := by
    intro bottom
    have ker : q.ker = ⊥ := (QuotientGroup.ker_mk' _).trans bottom
    have inj := (MonoidHom.ker_eq_bot_iff q).mp ker
    exact nonabelian (fun a b => inj (by simpa only [map_mul] using abelianQuotient (q a) (q b)))
  have two : 2 ≤ Nat.card (center G) := by
    have pos : 0 < Nat.card (center G) := Nat.card_pos
    have ne1 : Nat.card (center G) ≠ 1 := fun e => nontrivial (Subgroup.card_eq_one.mp e)
    omega
  have four := noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian
  rw [← (center G).index_mul_card]
  exact Nat.mul_le_mul four two

theorem qbcLateProductCentre {A B : Type*} [Group A] [Group B] :
    center (A × B) = (center A).prod (center B) := by
  ext ⟨a,b⟩
  rw [Subgroup.mem_center_iff, Subgroup.mem_prod, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h
    exact ⟨fun x => congrArg Prod.fst (h (x,1)), fun y => congrArg Prod.snd (h (1,y))⟩
  · rintro ⟨ha,hb⟩ ⟨x,y⟩
    exact Prod.ext (ha x) (hb y)

noncomputable def qbcLateProductAbelianCentreQuotient {A B : Type*} [Group A] [CommGroup B] :
    ((A × B) ⧸ center (A × B)) ≃* (A ⧸ center A) := by
  let p := (QuotientGroup.mk' (center A)).comp (MonoidHom.fst A B)
  have ker : center (A × B) = p.ker := by
    rw [qbcLateProductCentre]
    ext ⟨a,b⟩
    change (a ∈ center A ∧ b ∈ center B) ↔ QuotientGroup.mk' (center A) a = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨And.left, fun h => ⟨h, Subgroup.mem_center_iff.mpr (fun x => mul_comm x b)⟩⟩
  refine QuotientGroup.liftEquiv _ ?_ ker
  intro y
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (center A) y
  exact ⟨(a,1),ha⟩

theorem quotientByCentreExercise12InfiniteExample :
    Infinite (DihedralGroup 4 × Multiplicative ℤ) ∧
    Infinite (center (DihedralGroup 4 × Multiplicative ℤ)) ∧
    Nonempty (((DihedralGroup 4 × Multiplicative ℤ) ⧸ center (DihedralGroup 4 × Multiplicative ℤ)) ≃*
      (DihedralGroup 4 ⧸ center (DihedralGroup 4))) := by
  have infG : Infinite (DihedralGroup 4 × Multiplicative ℤ) :=
    Infinite.of_injective (fun n : ℤ => ((1 : DihedralGroup 4), Multiplicative.ofAdd n))
      (fun a b e => congrArg (fun x : DihedralGroup 4 × Multiplicative ℤ => x.2.toAdd) e)
  have infZ : Infinite (center (DihedralGroup 4 × Multiplicative ℤ)) := by
    let f : ℤ → center (DihedralGroup 4 × Multiplicative ℤ) := fun n =>
      ⟨(1, Multiplicative.ofAdd n), by rw [qbcLateProductCentre]; exact ⟨(center _).one_mem,
        Subgroup.mem_center_iff.mpr (fun x => mul_comm x _)⟩⟩
    exact Infinite.of_injective f (fun a b e => congrArg
      (fun x : center (DihedralGroup 4 × Multiplicative ℤ) => x.val.2.toAdd) e)
  exact ⟨infG, infZ, ⟨qbcLateProductAbelianCentreQuotient⟩⟩

theorem quotientByCentreExercise14SomeNoncentralSquareNontrivial
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) : ∃ x : G, x ∉ center G ∧ x^2 ≠ 1 := by
  by_contra opposite
  push Not at opposite
  have proper : center G ≠ ⊤ := fun e => nonabelian (fun a b =>
    Subgroup.mem_center_iff.mp (e.symm ▸ (Subgroup.mem_top b)) a)
  have square := exponentFromOutsideCentre proper 2 opposite
  have inv (x : G) : x⁻¹ = x := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_two] using square x
  exact nonabelian (fun x y => by
    calc
      x*y = (x*y)⁻¹ := (inv (x*y)).symm
      _ = y⁻¹*x⁻¹ := mul_inv_rev x y
      _ = y*x := by rw [inv x, inv y])

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev qbcLateQuotient : G →* G ⧸ center G := QuotientGroup.mk' _

private def qbcLateSpan (x : G) : Subgroup G := (zpowers (qbcLateQuotient x)).comap qbcLateQuotient

private theorem qbcLateSpanFactors (x g : G) :
    g ∈ qbcLateSpan x ↔ ∃ k : ℤ, ∃ z ∈ center G, g = x^k*z := by
  constructor
  · intro hm
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hm
    refine ⟨k, (x^k)⁻¹*g, ?_, by group⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change qbcLateQuotient ((x^k)⁻¹*g) = 1
    rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
  · rintro ⟨k,z,hz,rfl⟩
    have qz : qbcLateQuotient z = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    change qbcLateQuotient (x^k*z) ∈ zpowers (qbcLateQuotient x)
    rw [map_mul, map_zpow, qz, mul_one]
    exact zpow_mem_zpowers _ _

private theorem qbcLateSpanCentre (x : G) : center G ≤ qbcLateSpan x := by
  intro z hz
  exact (qbcLateSpanFactors x z).mpr ⟨0,z,hz,by simp⟩

private theorem qbcLateSpanGenerator (x : G) : x ∈ qbcLateSpan x :=
  (qbcLateSpanFactors x x).mpr ⟨1,1,(center G).one_mem,by simp⟩

private theorem qbcLateSpanAbelian (x : G) : IsMulCommutative (qbcLateSpan x) := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have ha := a.property
  have hb := b.property
  obtain ⟨j,z,hz,ez⟩ := (qbcLateSpanFactors x a.val).mp ha
  obtain ⟨k,w,hw,ew⟩ := (qbcLateSpanFactors x b.val).mp hb
  change a.val*b.val = b.val*a.val
  rw [ez, ew]
  exact ((Commute.refl x).zpow_zpow j k).mul_right
    (Subgroup.mem_center_iff.mp hw (x^j)) |>.mul_left
      ((Subgroup.mem_center_iff.mp hz (x^k*w)).symm)

private theorem qbcLateSpanIndex (x : G) :
    (qbcLateSpan x).index = (zpowers (qbcLateQuotient x)).index :=
  (zpowers _).index_comap_of_surjective (QuotientGroup.mk'_surjective (center G))

private theorem qbcLateSpanRelativeIndex (x : G) :
    (center G).relIndex (qbcLateSpan x) = orderOf (qbcLateQuotient x) := by
  calc
    _ = (qbcLateQuotient (G := G)).ker.relIndex (qbcLateSpan x) :=
      congrArg (fun N : Subgroup G => N.relIndex (qbcLateSpan x)) (QuotientGroup.ker_mk' _).symm
    _ = Nat.card ((qbcLateSpan x).map qbcLateQuotient) := Subgroup.relIndex_ker _ _
    _ = _ := by
      change Nat.card (((zpowers (qbcLateQuotient x)).comap qbcLateQuotient).map qbcLateQuotient) = _
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _), Nat.card_zpowers]

private theorem qbcLateSpanEqClosure (x : G) :
    qbcLateSpan x = Subgroup.closure ((center G : Set G) ∪ {x}) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨k,z,hz,rfl⟩ := (qbcLateSpanFactors x g).mp hg
    exact (Subgroup.closure _).mul_mem
      ((Subgroup.closure _).zpow_mem (Subgroup.subset_closure (Or.inr rfl)) k)
      (Subgroup.subset_closure (Or.inl hz))
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases hg with hz | he
    · exact qbcLateSpanCentre x hz
    · have eq : g = x := he
      exact eq.symm ▸ qbcLateSpanGenerator x

theorem qbcLateNontrivialQuotientOrderOfPrimeSquared {p : ℕ} (prime : Nat.Prime p)
    (card : Nat.card (G ⧸ center G) = p^2) (nonabelian : ¬ ∀ a b : G, a*b = b*a)
    (a : G ⧸ center G) (ne : a ≠ 1) : orderOf a = p := by
  let : Finite (G ⧸ center G) := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ prime.ne_zero))
  have d := _root_.orderOf_dvd_natCard a
  rw [card] at d
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow prime).mp d
  interval_cases k
  · exact (ne (orderOf_eq_one_iff.mp (by simpa only [pow_zero] using h))).elim
  · simpa only [pow_one] using h
  · have top : zpowers a = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [Subgroup.card_top, Nat.card_zpowers, card, h]
    exact (nonabelian (cyclicQuotientByCentreByPowerProducts
      (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a,top⟩)).1).elim

private theorem qbcLatePrimeOrderSubgroupsCount {A : Type*} [Group A] [Finite A] {p : ℕ}
    (prime : Nat.Prime p) (size : Nat.card A = p^2) (ord : ∀ a : A, a ≠ 1 → orderOf a = p) :
    Nat.card {H : Subgroup A // Nat.card H = p} = p+1 := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype (Subgroup A) := Fintype.ofFinite _
  have case : (Finset.univ.filter (fun a : A => orderOf a = p)) = Finset.univ.erase 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h e => prime.ne_one (h.symm.trans (e ▸ orderOf_one)), ord x⟩
  have exactCount := Arche.Lessons.Cosets.Lagrange.elementsOfPrimeOrderCount (G := A) p prime
  change (Finset.univ.filter (fun a : A => orderOf a = p)).card =
    (p-1) * (Finset.univ.filter (fun H : Subgroup A => Nat.card H = p)).card at exactCount
  rw [case, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, size] at exactCount
  have subCard : (Finset.univ.filter (fun H : Subgroup A => Nat.card H = p)).card =
      Nat.card {H : Subgroup A // Nat.card H = p} := by
    let T := Finset.univ.filter (fun H : Subgroup A => Nat.card H = p)
    exact (Nat.card_eq_finsetCard T).symm.trans (Nat.card_congr
      { toFun := fun H => ⟨H.val, (Finset.mem_filter.mp H.property).2⟩
        invFun := fun H => ⟨H.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  rw [subCard] at exactCount
  apply Nat.eq_of_mul_eq_mul_left (by have := prime.one_lt; omega : 0 < p-1)
  rw [← exactCount, Nat.sub_mul, one_mul, show p*(p+1)=p^2+p by ring]
  omega

private def qbcLatePullbackSizeBijection {p : ℕ} [Finite G] (centerSize : Nat.card (center G) = p)
    (positive : 0 < p) :
    {H : Subgroup (G ⧸ center G) // Nat.card H = p} ≃
      {H : Subgroup G // center G ≤ H ∧ Nat.card H = p^2} := by
  let q := qbcLateQuotient (G := G)
  have onto := QuotientGroup.mk'_surjective (center G)
  have kernel : q.ker = center G := QuotientGroup.ker_mk' _
  have contains (H : Subgroup (G ⧸ center G)) : center G ≤ H.comap q := by
    intro x hx
    have fq : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change q x ∈ H
    rw [fq]
    exact H.one_mem
  have arithmetic (H : Subgroup G) (inc : center G ≤ H) :
      Nat.card H = Nat.card (H.map q) * p := by
    have h := (center G).relIndex_mul_card (K := H)
    rw [inf_eq_left.mpr inc, centerSize, ← kernel, Subgroup.relIndex_ker] at h
    exact h.symm
  refine
    { toFun := fun H => ⟨H.val.comap q, contains H.val, ?_⟩
      invFun := fun H => ⟨H.val.map q, ?_⟩
      left_inv := fun H => Subtype.ext (Subgroup.map_comap_eq_self_of_surjective onto _)
      right_inv := fun H => Subtype.ext (Subgroup.comap_map_eq_self (by
        intro x hx
        exact H.property.1 ((QuotientGroup.eq_one_iff x).mp hx))) }
  · rw [arithmetic _ (contains H.val), Subgroup.map_comap_eq_self_of_surjective onto, H.property, pow_two]
  · apply Nat.eq_of_mul_eq_mul_right positive
    rw [← arithmetic H.val H.property.1, H.property.2, pow_two]

theorem quotientByCentreExercise15PrimeCubeCentralisersAndCount [Finite G] {p : ℕ}
    (prime : Nat.Prime p) (ambient : Nat.card G = p^3) (centerSize : Nat.card (center G) = p)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    (∀ g : G, g^p ∈ center G) ∧
    (∀ x : G, x ∉ center G → qbcLateSpan x = centralizer ({x} : Set G) ∧
      IsMulCommutative (qbcLateSpan x) ∧ Nat.card (qbcLateSpan x) = p^2) ∧
    Nat.card {H : Subgroup G // center G ≤ H ∧ Nat.card H = p^2} = p+1 := by
  have prod := (center G).index_mul_card
  rw [centerSize, ambient] at prod
  have qsize : Nat.card (G ⧸ center G) = p^2 := by
    apply Nat.eq_of_mul_eq_mul_right prime.pos
    exact prod.trans (by ring)
  have elem := qbcLateNontrivialQuotientOrderOfPrimeSquared prime qsize nonabelian
  let q := qbcLateQuotient (G := G)
  have spans (x : G) (inside : x ∉ center G) : Nat.card (qbcLateSpan x) = p^2 := by
    have r := qbcLateSpanRelativeIndex x
    have qo : orderOf (qbcLateQuotient x) = p :=
      elem (qbcLateQuotient x) (fun h => inside ((QuotientGroup.eq_one_iff _).mp h))
    rw [qo] at r
    have sizes := (center G).relIndex_mul_card (K := qbcLateSpan x)
    rw [inf_eq_left.mpr (qbcLateSpanCentre x), centerSize, r, ← pow_two] at sizes
    exact sizes.symm
  refine ⟨?_, ?_, ?_⟩
  · intro g
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g^p) = 1
    rw [map_pow]
    by_cases zero : q g = 1
    · rw [zero, one_pow]
    · rw [← elem _ zero, pow_orderOf_eq_one]
  · intro x outside
    have cardA := spans x outside
    have ab := qbcLateSpanAbelian x
    have incl : qbcLateSpan x ≤ centralizer ({x} : Set G) := by
      intro g hg
      let := ab
      exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
        (mul_comm' (⟨g,hg⟩ : qbcLateSpan x) ⟨x,qbcLateSpanGenerator x⟩))
    have c := centralizer ({x} : Set G)
    have proper : centralizer ({x} : Set G) ≠ ⊤ := by
      intro e
      apply outside
      apply Subgroup.mem_center_iff.mpr
      intro g
      have m : g ∈ centralizer ({x} : Set G) := e.symm ▸ Subgroup.mem_top g
      exact (mem_centralizer_singleton_iff.mp m).eq
    have d := (centralizer ({x} : Set G)).card_subgroup_dvd_card
    rw [ambient] at d
    obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow prime).mp d
    have hhigh : Nat.card (centralizer ({x} : Set G)) < p^3 := by
      have hh := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr proper)
      rwa [Subgroup.card_top, ambient] at hh
    have hlo : Nat.card (qbcLateSpan x) ≤ Nat.card (centralizer ({x} : Set G)) := Subgroup.card_le_of_le incl
    rw [cardA,h] at hlo
    have cSize : Nat.card (centralizer ({x} : Set G)) = p^2 := by
      interval_cases k
      · rw [pow_zero] at hlo
        exact ((Nat.not_le.mpr (one_lt_pow₀ prime.one_lt (by decide : (2 : ℕ) ≠ 0))) hlo).elim
      · rw [pow_one] at hlo
        have f := Nat.pow_lt_pow_right prime.one_lt (by decide : 1 < 2)
        rw [pow_one] at f
        exact ((Nat.not_le.mpr f) hlo).elim
      · exact h
      · exact ((Nat.not_lt_of_ge h.ge) hhigh).elim
    exact ⟨Subgroup.eq_of_le_of_card_ge incl (by rw [cardA]; exact cSize.le), ab, cardA⟩
  · rw [← Nat.card_congr (qbcLatePullbackSizeBijection centerSize prime.pos)]
    exact qbcLatePrimeOrderSubgroupsCount prime qsize elem

theorem quotientByCentreExercise16SquaresAndCentralCommutators
    (four : (center G).index = 4) :
    (∀ x : G, x^2 ∈ center G) ∧
    (∀ x y : G, centreCommutator x y ∈ center G ∧ centreCommutator x y^2 = 1) ∧
    ∃ c : center G, orderOf c = 2 := by
  let q := qbcLateQuotient (G := G)
  let : IsKleinFour (G ⧸ center G) := centreIndexFourGivesKleinFour four
  let : IsMulCommutative (G ⧸ center G) := IsKleinFour.isMulCommutative
  have squares (x : G) : x^2 ∈ center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (x^2) = 1
    rw [map_pow, ← IsKleinFour.exponent_two (G := G ⧸ center G)]
    exact Monoid.pow_exponent_eq_one (q x)
  have comm (x y : G) : centreCommutator x y ∈ center G ∧ centreCommutator x y^2 = 1 := by
    have central : centreCommutator x y ∈ center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (centreCommutator x y) = 1
      simp only [centreCommutator, map_mul, map_inv]
      rw [mul_comm' (q x) (q y), mul_inv_cancel_right, mul_inv_cancel]
    refine ⟨central, ?_⟩
    have e := centreCommutatorFirstPower x y (Subgroup.mem_center_iff.mp central x).symm 2
    have identity : centreCommutator (x^2) y = 1 :=
      (centreCommutatorBasicIdentities _ _).1.mpr (Subgroup.mem_center_iff.mp (squares x) y).symm
    rw [zpow_ofNat, zpow_ofNat, identity] at e
    exact e.symm
  have nonabelian : ¬ ∀ a b : G, a*b = b*a := by
    intro ab
    have eq := commutativeCentreIsWhole ab
    rw [eq, Subgroup.index_top] at four
    contradiction
  push Not at nonabelian
  obtain ⟨x,y,h⟩ := nonabelian
  let c : center G := ⟨centreCommutator x y, (comm x y).1⟩
  have ne : c ≠ 1 := fun e => h ((centreCommutatorBasicIdentities _ _).1.mp (congrArg Subtype.val e))
  have sq : c^2 = 1 := Subtype.ext (comm x y).2
  exact ⟨squares, comm, c, orderOf_eq_prime (p := 2) sq ne⟩

theorem quotientByCentreExercise16Divisibility [Finite G] (four : (center G).index = 4) :
    8 ∣ Nat.card G := by
  obtain ⟨c, hc⟩ := (quotientByCentreExercise16SquaresAndCentralCommutators (G := G) four).2.2
  have d := _root_.orderOf_dvd_natCard c
  rw [hc] at d
  have size := (center G).index_mul_card
  rw [four] at size
  exact size ▸ Nat.mul_dvd_mul_left 4 d

theorem quotientByCentreExercise16OrderTwelveNotCentreThree [Finite G] (size : Nat.card G = 12) :
    Nat.card (center G) ≠ 3 := by
  intro three
  have product := (center G).index_mul_card
  rw [size,three] at product
  have d := quotientByCentreExercise16Divisibility (G := G) (by omega)
  rw [size] at d
  exact (by decide : ¬ (8 : ℕ) ∣ 12) d

end

section

open Subgroup
open scoped Pointwise Classical

variable {G : Type*} [Group G]

private theorem qbSpanMap (x : G) : (qbcLateSpan x).map qbcLateQuotient = zpowers (qbcLateQuotient x) :=
  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

theorem quotientByCentreExercise15CharacterisationAndCoverage [Finite G] {p : ℕ}
    (prime : Nat.Prime p) (ambient : Nat.card G = p^3) (zsize : Nat.card (center G) = p)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    (∀ H : Subgroup G, center G ≤ H ∧ Nat.card H = p^2 ↔ ∃ x ∉ center G, H = qbcLateSpan x) ∧
    (∀ x y : G, qbcLateSpan x = qbcLateSpan y ↔
      zpowers (qbcLateQuotient x) = zpowers (qbcLateQuotient y)) ∧
    (∀ g : G, ∃ x ∉ center G, g ∈ qbcLateSpan x) := by
  have details := (quotientByCentreExercise15PrimeCubeCentralisersAndCount prime ambient zsize nonabelian).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro H
    constructor
    · rintro ⟨inc, order⟩
      have fail : ¬ H ≤ center G := by
        intro inner
        have eq := congrArg (fun S : Subgroup G => Nat.card S) (le_antisymm inner inc)
        rw [order, zsize] at eq
        exact (Nat.not_lt_of_ge eq.le) (by
          have h := Nat.pow_lt_pow_right prime.one_lt (by decide : 1 < 2)
          simpa only [pow_one] using h)
      obtain ⟨x, hx, nz⟩ := (not_le_iff_exists_mem_notMem).mp fail
      have spanIn : qbcLateSpan x ≤ H := by
        intro g hg
        obtain ⟨k,z,hz,rfl⟩ := (qbcLateSpanFactors x g).mp hg
        exact H.mul_mem (H.zpow_mem hx k) (inc hz)
      exact ⟨x,nz,(Subgroup.eq_of_le_of_card_ge spanIn (by rw [order,(details x nz).2.2])).symm⟩
    · rintro ⟨x,nz,rfl⟩
      exact ⟨qbcLateSpanCentre x,(details x nz).2.2⟩
  · intro x y
    constructor
    · intro same
      exact (qbSpanMap x).symm.trans ((congrArg (fun S : Subgroup G => S.map qbcLateQuotient) same).trans (qbSpanMap y))
    · intro same
      exact congrArg (fun S : Subgroup (G ⧸ center G) => S.comap qbcLateQuotient) same
  · intro g
    by_cases central : g ∈ center G
    · have proper : center G ≠ ⊤ := fun e => nonabelian (fun a b =>
        Subgroup.mem_center_iff.mp (e.symm ▸ (Subgroup.mem_top b)) a)
      obtain ⟨x, _, nx⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp proper)
      exact ⟨x,nx,qbcLateSpanCentre x central⟩
    · exact ⟨g,central,qbcLateSpanGenerator g⟩

private theorem qbFourNonabelian (four : (center G).index = 4) :
    ¬ ∀ a b : G, a*b = b*a := by
  intro ab
  rw [commutativeCentreIsWhole ab, Subgroup.index_top] at four
  contradiction

private theorem qbFourOrd (four : (center G).index = 4) (x : G) (outside : x ∉ center G) :
    orderOf (qbcLateQuotient x) = 2 :=
  qbcLateNontrivialQuotientOrderOfPrimeSquared Nat.prime_two four (qbFourNonabelian four) _
    (fun e => outside ((QuotientGroup.eq_one_iff x).mp e))

theorem quotientByCentreExercise16ConjugacyClassSizes (four : (center G).index = 4) (x : G) :
    Nat.card (Set.range fun g : G => g * x * g⁻¹) = if x ∈ center G then 1 else 2 := by
  classical
  have index : Nat.card (Set.range fun g : G => g*x*g⁻¹) =
      (centralizer ({x} : Set G)).index :=
    (Nat.card_congr (CentreAndCentralisers.classCosetBijectionByConjugation x)).symm
  rw [index]
  by_cases central : x ∈ center G
  · rw [(CentreAndCentralisers.centraliserWholeExactlyForCentralPoint x).mpr central,
      Subgroup.index_top, ite_eq_left central]
  · have finite : Finite (G ⧸ center G) := Nat.finite_of_card_ne_zero (four.trans_ne (by decide))
    let Z := center G
    let C := centralizer ({x} : Set G)
    have between := CentreAndCentralisers.centraliserStrictlyBetweenForNoncentralPoint x central
    have product := relIndex_mul_index between.1.le
    change Z.relIndex C * C.index = Z.index at product
    rw [show Z.index = 4 from four] at product
    have cFin : C.index ≠ 0 := fun h => by rw [h,mul_zero] at product; contradiction
    have rFin : Z.relIndex C ≠ 0 := fun h => by rw [h,zero_mul] at product; contradiction
    have cNe : C.index ≠ 1 := fun r => between.2.ne (Subgroup.index_eq_one.mp r)
    have rNe : Z.relIndex C ≠ 1 := fun r =>
      between.1.ne (le_antisymm between.1.le (Subgroup.relIndex_eq_one.mp r))
    have low : 2 ≤ Z.relIndex C := by omega
    have high : 2*C.index ≤ 4 := product ▸ Nat.mul_le_mul_right _ low
    change C.index = _
    rw [ite_eq_right central]
    omega

private theorem qbFourSpanIndex (four : (center G).index = 4) (x : G) (outside : x ∉ center G) :
    (qbcLateSpan x).index = 2 := by
  let : Finite (G ⧸ center G) := Nat.finite_of_card_ne_zero (four.trans_ne (by decide))
  rw [qbcLateSpanIndex, Subgroup.index_eq_card_div, Nat.card_zpowers, qbFourOrd four x outside]
  exact congrArg (· / 2) four

theorem quotientByCentreExercise16TwoCosets (four : (center G).index = 4) (x : G) (outside : x ∉ center G) :
    (qbcLateSpan x : Set G) = (center G : Set G) ∪ x • (center G : Set G) := by
  classical
  ext g
  have ord := qbFourOrd four x outside
  let q := qbcLateQuotient (G := G)
  have gen : q g ∈ zpowers (q x) ↔ q g = 1 ∨ q g = q x := by
    have finite : IsOfFinOrder (q x) := orderOf_pos_iff.mp (ord.symm ▸ (by decide : 0 < 2))
    have finiteRep := finite.mem_zpowers_iff_mem_range_orderOf (y := q g)
    rw [ord] at finiteRep
    rw [finiteRep]
    change (q g ∈ (Finset.range 2).image (q x ^ ·)) ↔ q g = 1 ∨ q g = q x
    constructor
    · intro hg
      obtain ⟨k,hk,h⟩ := Finset.mem_image.mp hg
      have num := Finset.mem_range.mp hk
      interval_cases k
      · exact Or.inl (h.symm.trans (pow_zero _))
      · exact Or.inr (h.symm.trans (pow_one _))
    · rintro (e | e)
      · exact Finset.mem_image.mpr ⟨0, by decide, (pow_zero _).trans e.symm⟩
      · exact Finset.mem_image.mpr ⟨1, by decide, (pow_one _).trans e.symm⟩
  change q g ∈ zpowers (q x) ↔ g ∈ center G ∨ g ∈ x • (center G : Set G)
  rw [gen, mem_leftCoset_iff]
  exact or_congr (QuotientGroup.eq_one_iff g) ⟨fun h => QuotientGroup.eq.mp h.symm,
    fun h => (QuotientGroup.eq.mpr h).symm⟩

theorem quotientByCentreExercise16EveryIndexTwoOverCentre (four : (center G).index = 4) :
    (∀ H : Subgroup G, center G ≤ H ∧ H.index = 2 ↔ ∃ x ∉ center G, H = qbcLateSpan x) ∧
    (∀ x : G, x ∉ center G → IsMulCommutative (qbcLateSpan x) ∧
      ∀ y ∈ qbcLateSpan x, y ∉ center G → qbcLateSpan x = centralizer ({y} : Set G)) ∧
    (∀ g : G, ∃ x ∉ center G, g ∈ qbcLateSpan x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H
    constructor
    · rintro ⟨inc,order⟩
      have fail : ¬ H ≤ center G := by
        intro inner
        have eq := congrArg (fun S : Subgroup G => S.index) (le_antisymm inner inc)
        rw [order,four] at eq
        contradiction
      obtain ⟨x,hx,nx⟩ := (not_le_iff_exists_mem_notMem).mp fail
      have sub : qbcLateSpan x ≤ H := by
        intro g hg
        obtain ⟨k,z,hz,rfl⟩ := (qbcLateSpanFactors x g).mp hg
        exact H.mul_mem (H.zpow_mem hx k) (inc hz)
      let : H.FiniteIndex := ⟨order.trans_ne (by decide)⟩
      exact ⟨x,nx,(Subgroup.eq_of_index_dvd_index sub (by rw [qbFourSpanIndex four x nx,order])).symm⟩
    · rintro ⟨x,nx,rfl⟩
      exact ⟨qbcLateSpanCentre x,qbFourSpanIndex four x nx⟩
  · intro x nx
    let ab := qbcLateSpanAbelian x
    refine ⟨ab, fun y hy ny => ?_⟩
    have sub : qbcLateSpan x ≤ centralizer ({y} : Set G) := by
      intro g hg
      let := ab
      exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
        (mul_comm' (⟨g,hg⟩ : qbcLateSpan x) ⟨y,hy⟩))
    have counting := quotientByCentreExercise16ConjugacyClassSizes four y
    rw [ite_eq_right ny, ← Nat.card_congr (CentreAndCentralisers.classCosetBijectionByConjugation y)] at counting
    have cIdx : (centralizer ({y} : Set G)).index = 2 := counting
    let : (centralizer ({y} : Set G)).FiniteIndex := ⟨cIdx.trans_ne (by decide)⟩
    exact Subgroup.eq_of_index_dvd_index sub (by rw [qbFourSpanIndex four x nx,cIdx])
  · intro g
    by_cases hz : g ∈ center G
    · have proper : center G ≠ ⊤ := fun e => qbFourNonabelian four (fun a b =>
        Subgroup.mem_center_iff.mp (e.symm ▸ (Subgroup.mem_top b)) a)
      obtain ⟨x, _, nx⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp proper)
      exact ⟨x,nx,qbcLateSpanCentre x hz⟩
    · exact ⟨g,hz,qbcLateSpanGenerator g⟩

theorem quotientByCentreExercise16ExactlyThree (four : (center G).index = 4) :
    Nat.card {H : Subgroup G // center G ≤ H ∧ H.index = 2} = 3 := by
  let V := G ⧸ center G
  let q := qbcLateQuotient (G := G)
  let : Finite V := Nat.finite_of_card_ne_zero (four.trans_ne (by decide))
  have onto := QuotientGroup.mk'_surjective (center G)
  have size : Nat.card V = 4 := four
  have contains (H : Subgroup V) : center G ≤ H.comap q := by
    intro x hx
    have e : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change q x ∈ H
    rw [e]
    exact H.one_mem
  have index (H : Subgroup V) : (H.comap q).index = H.index := H.index_comap_of_surjective onto
  have Hnum (H : Subgroup V) : H.index = 2 ↔ Nat.card H = 2 := by
    have p := H.index_mul_card
    rw [size] at p
    exact ⟨fun i => by rw [i] at p; omega, fun c => by rw [c] at p; omega⟩
  let e : {H : Subgroup V // Nat.card H = 2} ≃ {H : Subgroup G // center G ≤ H ∧ H.index = 2} :=
    { toFun := fun H => ⟨H.val.comap q, contains H.val, (index H.val).trans ((Hnum H.val).mpr H.property)⟩
      invFun := fun H => ⟨H.val.map q, (Hnum _).mp (by
        rw [← index, Subgroup.comap_map_eq_self (by
          intro g hg
          exact H.property.1 ((QuotientGroup.eq_one_iff g).mp hg))]
        exact H.property.2)⟩
      left_inv := fun H => Subtype.ext (Subgroup.map_comap_eq_self_of_surjective onto _)
      right_inv := fun H => Subtype.ext (Subgroup.comap_map_eq_self (by
        intro g hg
        exact H.property.1 ((QuotientGroup.eq_one_iff g).mp hg))) }
  have order (x : V) (ne : x ≠ 1) : orderOf x = 2 :=
    qbcLateNontrivialQuotientOrderOfPrimeSquared Nat.prime_two four (qbFourNonabelian four) x ne
  exact (Nat.card_congr e).symm.trans (qbcLatePrimeOrderSubgroupsCount Nat.prime_two size order)

end

section

open Subgroup DihedralGroup

variable {G : Type*} [Group G]

private theorem qbcLateCardDihedral {n : ℕ} [NeZero n] : Nat.card (DihedralGroup n) = 2*n := by
  rw [Nat.card_eq_fintype_card, DihedralGroup.card, mul_comm]

private theorem qbcLateDihedralCentreCardOdd {n : ℕ} (size : 3 ≤ n) (odd : Odd n) :
    Nat.card (center (DihedralGroup n)) = 1 := by
  have trivial : center (DihedralGroup n) = ⊥ := by
    ext x
    rw [CentreAndCentralisers.centreAndCentralisersDihedralCentre size, Subgroup.mem_bot]
    have no : ¬ Even n := by
      rintro ⟨j,hj⟩
      obtain ⟨k,hk⟩ := odd
      omega
    simp [no]
  rw [trivial, Subgroup.card_bot]

private theorem qbcLateDihedralCentreCardEven {n : ℕ} [NeZero n] (size : 3 ≤ n) (even : Even n) :
    Nat.card (center (DihedralGroup n)) = 2 := by
  let half : DihedralGroup n := r ((n/2 : ℕ) : ZMod n)
  have different : half ≠ 1 := by
    intro eq
    change r ((n/2 : ℕ) : ZMod n) = r 0 at eq
    have ev := congrArg ZMod.val (DihedralGroup.r.inj eq)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at ev
    omega
  have z : (center (DihedralGroup n) : Set (DihedralGroup n)) = ↑({1,half} : Finset (DihedralGroup n)) := by
    ext x
    change x ∈ center (DihedralGroup n) ↔ x ∈ ({1,half} : Finset (DihedralGroup n))
    rw [CentreAndCentralisers.centreAndCentralisersDihedralCentre size]
    simp [even, half]
  change Nat.card ↥(center (DihedralGroup n) : Set (DihedralGroup n)) = _
  rw [z]
  change Nat.card ({1,half} : Finset (DihedralGroup n)) = 2
  rw [Nat.card_eq_finsetCard, Finset.card_insert_of_notMem, Finset.card_singleton]
  simpa only [Finset.mem_singleton] using different.symm

private theorem qbcLateNonabelianDihedral {n : ℕ} (size : 3 ≤ n) :
    ¬ ∀ a b : DihedralGroup n, a*b = b*a := by
  intro every
  have cent := Subgroup.mem_center_iff.mpr (every · (sr (0 : ZMod n)))
  exact (CentreAndCentralisers.centreAndCentralisersDihedralReflectionsNotCentral size 0).2 cent

theorem quotientByCentreExercise13DihedralFiveEighthsByClasses {n : ℕ} (size : 3 ≤ n) :
    8 * Nat.card (CommutingPairs (DihedralGroup n)) = 5 * Nat.card (DihedralGroup n)^2 ↔ n = 4 := by
  let : NeZero n := ⟨by omega⟩
  rw [CentreAndCentralisers.centreExercise17CommutingPairsByClasses]
  have factor : 8*(Nat.card (ConjClasses (DihedralGroup n)) * Nat.card (DihedralGroup n)) =
      (8*Nat.card (ConjClasses (DihedralGroup n))) * Nat.card (DihedralGroup n) := by ring
  have other : 5*Nat.card (DihedralGroup n)^2 =
      (5*Nat.card (DihedralGroup n))*Nat.card (DihedralGroup n) := by ring
  have cancel (a b : ℕ) : a * Nat.card (DihedralGroup n) = b * Nat.card (DihedralGroup n) ↔ a=b :=
    ⟨Nat.eq_of_mul_eq_mul_right Nat.card_pos, fun h => congrArg (· * Nat.card (DihedralGroup n)) h⟩
  rw [factor, other, cancel, qbcLateCardDihedral]
  rcases Nat.even_or_odd n with even | odd
  · rw [Arche.Lessons.Cosets.Conjugation.exercise02EvenClassCount n even size]
    omega
  · rw [Arche.Lessons.Cosets.Conjugation.exercise02OddClassCount n odd]
    obtain ⟨k,hk⟩ := odd
    omega

theorem quotientByCentreExercise13DihedralFiveEighthsByCentre {n : ℕ} (size : 3 ≤ n) :
    8 * Nat.card (CommutingPairs (DihedralGroup n)) = 5 * Nat.card (DihedralGroup n)^2 ↔ n = 4 := by
  let : NeZero n := ⟨by omega⟩
  have probability := (centreCommutingPairsBoundAndEquality (qbcLateNonabelianDihedral size)).2
  change (8 * Nat.card (CommutingPairs (DihedralGroup n)) = 5 * Nat.card (DihedralGroup n)^2 ↔
    (center (DihedralGroup n)).index = 4) at probability
  rw [probability]
  have product := (center (DihedralGroup n)).index_mul_card
  rw [qbcLateCardDihedral] at product
  rcases Nat.even_or_odd n with even | odd
  · rw [qbcLateDihedralCentreCardEven size even] at product
    omega
  · rw [qbcLateDihedralCentreCardOdd size odd] at product
    obtain ⟨k, hk⟩ := odd
    omega

private theorem qb18RatioImpliesNonabelian [Finite G]
    (ratio : 8 * Nat.card (CommutingPairs G) = 5 * Nat.card G^2) :
    ¬ ∀ a b : G, a*b = b*a := by
  intro ab
  let e : CommutingPairs G ≃ G × G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,ab x.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, ← pow_two] at ratio
  have positive : 0 < Nat.card G^2 := pow_pos Nat.card_pos 2
  omega

theorem quotientByCentreExercise18NecessaryOrders [Finite G] (size : Nat.card G ≤ 24)
    (ratio : 8 * Nat.card (CommutingPairs G) = 5 * Nat.card G^2) :
    Nat.card G = 8 ∨ Nat.card G = 16 ∨ Nat.card G = 24 := by
  have four := (centreCommutingPairsBoundAndEquality (qb18RatioImpliesNonabelian ratio)).2.mp ratio
  obtain ⟨k, hk⟩ := quotientByCentreExercise16Divisibility four
  have pos : 0 < Nat.card G := Nat.card_pos
  omega

theorem quotientByCentreExercise18ProductExamples {m : ℕ} [NeZero m] :
    let G := DihedralGroup 4 × Multiplicative (ZMod m)
    Nat.card G = 8*m ∧ Nat.card (center G) = 2*m ∧
      8 * Nat.card (CommutingPairs G) = 5 * Nat.card G^2 := by
  dsimp only
  let A := Multiplicative (ZMod m)
  have acard : Nat.card A = m := by
    change Nat.card (ZMod m) = m
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have dcard : Nat.card (DihedralGroup 4) = 8 := qbcLateCardDihedral
  have prod : Nat.card (DihedralGroup 4 × A) = 8*m := by rw [Nat.card_prod,dcard,acard]
  have central : Nat.card (center (DihedralGroup 4 × A)) = 2*m := by
    rw [qbcLateProductCentre, commutativeCentreIsWhole (fun a b : A => mul_comm a b)]
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top,
      acard, qbcLateDihedralCentreCardEven (by decide : 3 ≤ 4) (by decide)]
  have nonabelian : ¬ ∀ a b : DihedralGroup 4 × A, a*b = b*a := by
    intro ab
    apply qbcLateNonabelianDihedral (by decide : 3 ≤ 4)
    exact fun a b => congrArg Prod.fst (ab (a,1) (b,1))
  have product := (center (DihedralGroup 4 × A)).index_mul_card
  rw [prod,central] at product
  have four : (center (DihedralGroup 4 × A)).index = 4 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*m from Nat.mul_pos (by decide) (NeZero.pos m))
    exact product.trans (by ring)
  exact ⟨prod,central,(centreCommutingPairsBoundAndEquality nonabelian).2.mpr four⟩

end

section

open Subgroup

variable {G : Type*} [Group G]

theorem quotientByCentreExercise17CentreMapsIntoCentre (N : Subgroup G) [N.Normal] :
    (center G).map (QuotientGroup.mk' N) ≤ center (G ⧸ N) := by
  rintro _ ⟨z,hz,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro b
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N b
  simpa only [map_mul] using congrArg (QuotientGroup.mk' N) (Subgroup.mem_center_iff.mp hz g)

theorem quotientByCentreExercise17CentreOfExtension (N : Subgroup G) [N.Normal] :
    (center (G ⧸ N) = ⊥ → center G ≤ N) ∧
    (center G).subgroupOf N ≤ center (↥N) ∧
    (center (G ⧸ N) = ⊥ → center (↥N) = ⊥ → center G = ⊥) := by
  have within : center (G ⧸ N) = ⊥ → center G ≤ N := by
    intro trivial z hz
    have qz : QuotientGroup.mk' N z ∈ center (G ⧸ N) :=
      quotientByCentreExercise17CentreMapsIntoCentre N ⟨z,hz,rfl⟩
    exact (QuotientGroup.eq_one_iff z).mp (Subgroup.mem_bot.mp (trivial ▸ qz))
  have restricted : (center G).subgroupOf N ≤ center (↥N) := by
    intro z hz
    exact Subgroup.mem_center_iff.mpr (fun x => Subtype.ext (Subgroup.mem_center_iff.mp hz x.val))
  refine ⟨within, restricted, ?_⟩
  intro trivial ntrivial
  apply le_antisymm ?_ bot_le
  intro z hz
  let Z : N := ⟨z, within trivial hz⟩
  have hz' : Z ∈ center (↥N) := restricted hz
  have zz : Z = (1 : N) := Subgroup.mem_bot.mp (ntrivial ▸ hz')
  exact Subgroup.mem_bot.mpr (congrArg (fun h : N => h.val) zz)

private theorem qbc17CentrelessAcrossEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (trivial : center B = ⊥) : center A = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have h : e x ∈ center B := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := e.surjective y
    simpa only [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hx a)
  have he := Subgroup.mem_bot.mp (trivial ▸ h)
  exact Subgroup.mem_bot.mpr (e.injective (he.trans e.map_one.symm))

private theorem qbc17NontrivialCentralAcrossEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (nontrivial : center B ≠ ⊥) : center A ≠ ⊥ :=
  fun eq => nontrivial (qbc17CentrelessAcrossEquiv e.symm eq)

private abbrev QB17C2 := Multiplicative (ZMod 2)
private abbrev QB17S3 := Equiv.Perm (Fin 3)
private abbrev QB17Group := QB17C2 × QB17S3
private abbrev qb17N1 : Subgroup QB17Group := (MonoidHom.snd QB17C2 QB17S3).ker
private abbrev qb17N2 : Subgroup QB17Group := (MonoidHom.fst QB17C2 QB17S3).ker

private theorem qb17C2CentreNotTrivial : center QB17C2 ≠ ⊥ := by
  intro eq
  have m : (Multiplicative.ofAdd (1 : ZMod 2) : QB17C2) ∈ center QB17C2 :=
    Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _)
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : QB17C2) ≠ 1) (Subgroup.mem_bot.mp (eq ▸ m))

private theorem qb17S3Trivial : center QB17S3 = ⊥ :=
  CentreAndCentralisers.centreExercise19SymmetricCentreViaRelabelledTranspositions (by decide)

private def qb17N1First : qb17N1 ≃* QB17C2 where
  toFun x := x.val.1
  invFun x := ⟨(x,1),rfl⟩
  map_mul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.mp x.property).symm)
  right_inv _ := rfl

private def qb17N2Second : qb17N2 ≃* QB17S3 where
  toFun x := x.val.2
  invFun x := ⟨(1,x),rfl⟩
  map_mul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp x.property).symm rfl)
  right_inv _ := rfl

private noncomputable def qb17Q1Second : (QB17Group ⧸ qb17N1) ≃* QB17S3 := by
  let f : QB17Group →* QB17S3 := MonoidHom.snd QB17C2 QB17S3
  exact QuotientGroup.liftEquiv qb17N1 (φ := f) (fun x => ⟨(1,x),rfl⟩) rfl

private noncomputable def qb17Q2First : (QB17Group ⧸ qb17N2) ≃* QB17C2 := by
  let f : QB17Group →* QB17C2 := MonoidHom.fst QB17C2 QB17S3
  exact QuotientGroup.liftEquiv qb17N2 (φ := f) (fun x => ⟨(x,1),rfl⟩) rfl

theorem quotientByCentreExercise17BothAssumptionsNecessary :
    center QB17Group = qb17N1 ∧ center QB17Group ≠ ⊥ ∧
    center (QB17Group ⧸ qb17N1) = ⊥ ∧ center qb17N1 ≠ ⊥ ∧
    center qb17N2 = ⊥ ∧ center (QB17Group ⧸ qb17N2) ≠ ⊥ := by
  have c2Top : center QB17C2 = ⊤ := commutativeCentreIsWhole (fun a b => mul_comm a b)
  have equal : center QB17Group = qb17N1 := by
    rw [qbcLateProductCentre, c2Top, qb17S3Trivial]
    exact (MonoidHom.ker_snd (G := QB17C2) (G' := QB17S3)).symm
  have neq : center QB17Group ≠ ⊥ := by
    intro e
    have m : (Multiplicative.ofAdd (1 : ZMod 2), 1) ∈ center QB17Group := equal.symm ▸ (show
      (Multiplicative.ofAdd (1 : ZMod 2), 1) ∈ qb17N1 from rfl)
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2), (1 : QB17S3)) ≠ 1)
      (Subgroup.mem_bot.mp (e ▸ m))
  exact ⟨equal,neq,qbc17CentrelessAcrossEquiv qb17Q1Second qb17S3Trivial,
    qbc17NontrivialCentralAcrossEquiv qb17N1First qb17C2CentreNotTrivial,
    qbc17CentrelessAcrossEquiv qb17N2Second qb17S3Trivial,
    qbc17NontrivialCentralAcrossEquiv qb17Q2First qb17C2CentreNotTrivial⟩

private abbrev qb17A3 := alternatingGroup (Fin 3)

theorem quotientByCentreExercise17S3CounterexampleToConverse :
    center QB17S3 = ⊥ ∧ center qb17A3 ≠ ⊥ ∧ center (QB17S3 ⧸ qb17A3) ≠ ⊥ := by
  have card : Nat.card qb17A3 = 3 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have qcard : Nat.card (QB17S3 ⧸ qb17A3) = 2 := alternatingGroup.index_eq_two
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic qb17A3 := isCyclic_of_prime_card card
  let : IsCyclic (QB17S3 ⧸ qb17A3) := isCyclic_of_prime_card qcard
  let : IsMulCommutative qb17A3 := IsCyclic.isMulCommutative
  let : IsMulCommutative (QB17S3 ⧸ qb17A3) := IsCyclic.isMulCommutative
  refine ⟨qb17S3Trivial, ?_, ?_⟩
  · intro eq
    have eq1 : Nat.card (center qb17A3) = 1 := eq ▸ Subgroup.card_bot
    rw [commutativeCentreIsWhole (fun _ _ => mul_comm' _ _), Subgroup.card_top, card] at eq1
    contradiction
  · intro eq
    have eq1 : Nat.card (center (QB17S3 ⧸ qb17A3)) = 1 := eq ▸ Subgroup.card_bot
    rw [commutativeCentreIsWhole (fun _ _ => mul_comm' _ _), Subgroup.card_top, qcard] at eq1
    contradiction

end

section

open Subgroup
open scoped BigOperators Classical

variable {G : Type*} [Group G]

private theorem qb19LeastPrimeBelowNonunitDivisor {p n m : ℕ}
    (least : ∀ q : ℕ, Nat.Prime q → q ∣ n → p ≤ q)
    (divides : m ∣ n) (nonunit : m ≠ 1) (positive : 0 < m) : p ≤ m := by
  let q := m.minFac
  have prime : Nat.Prime q := Nat.minFac_prime nonunit
  have dq : q ∣ m := Nat.minFac_dvd m
  exact (least q prime (dq.trans divides)).trans (Nat.le_of_dvd positive dq)

private theorem qb19CentreIndexAtLeastPrimeSquared [Finite G] {p : ℕ}
    (least : ∀ q : ℕ, Nat.Prime q → q ∣ Nat.card G → p ≤ q)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) : p^2 ≤ (center G).index := by
  let d := (center G).index
  have first : 4 ≤ d := noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian
  have dpos : 0 < d := by omega
  have dp : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
  have dn : d ∣ Nat.card G := (center G).index_dvd_card
  obtain ⟨m, hm⟩ := Nat.minFac_dvd d
  have mpos : 0 < m := by
    by_contra! h
    have z : m = 0 := by omega
    rw [z,mul_zero] at hm
    omega
  have mne : m ≠ 1 := by
    intro one
    have dd : d = d.minFac := by rwa [one,mul_one] at hm
    exact centreIndexNotPrimeByCyclicQuotient (dd.symm ▸ dp)
  have md : m ∣ d := ⟨d.minFac, hm.trans (mul_comm _ _)⟩
  have dm : d.minFac ∣ Nat.card G := (Nat.minFac_dvd d).trans dn
  change p^2 ≤ d
  calc
    p^2 = p*p := pow_two p
    _ ≤ d.minFac*m := Nat.mul_le_mul (least _ dp dm) (qb19LeastPrimeBelowNonunitDivisor least (md.trans dn) mne mpos)
    _ = d := hm.symm

private theorem qb19LocalCentraliserIndex [Finite G] {p : ℕ}
    (least : ∀ q : ℕ, Nat.Prime q → q ∣ Nat.card G → p ≤ q) (positiveP : 0 < p)
    (x : G) (outside : x ∉ center G) :
    p ≤ (centralizer ({x} : Set G)).index ∧
    ((center G).index = p^2 → (centralizer ({x} : Set G)).index = p) := by
  let C := centralizer ({x} : Set G)
  have u := CentreAndCentralisers.centraliserStrictlyBetweenForNoncentralPoint x outside
  have pLow : p ≤ C.index := qb19LeastPrimeBelowNonunitDivisor least C.index_dvd_card
    (by intro one; exact u.2.ne (Subgroup.index_eq_one.mp one)) C.index_pos
  refine ⟨pLow, ?_⟩
  intro sharp
  have factors := relIndex_mul_index u.1.le
  change (center G).relIndex C * C.index = (center G).index at factors
  have relNe : (center G).relIndex C ≠ 1 := fun e => u.1.ne (le_antisymm u.1.le (relIndex_eq_one.mp e))
  have rel := qb19LeastPrimeBelowNonunitDivisor least
    (((center G).relIndex_dvd_card (K := C)).trans C.card_subgroup_dvd_card) relNe Nat.card_pos
  have bound := Nat.mul_le_mul_right C.index rel
  rw [factors,sharp,pow_two] at bound
  exact le_antisymm (Nat.le_of_mul_le_mul_left bound positiveP) pLow

private theorem qb19LocalPointwise [Finite G] {p : ℕ}
    (prime : Nat.Prime p) (least : ∀ q : ℕ, Nat.Prime q → q ∣ Nat.card G → p ≤ q) (x : G) :
    p * Nat.card (centralizer ({x} : Set G)) ≤ Nat.card G +
      if x ∈ center G then (p-1)*Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · rw [(CentreAndCentralisers.centraliserWholeExactlyForCentralPoint x).mpr central, Subgroup.card_top,
      ite_eq_left central]
    have eq : p = 1 + (p-1) := by have := prime.pos; omega
    exact le_of_eq (calc
      p * Nat.card G = (1+(p-1))*Nat.card G := congrArg (· * Nat.card G) eq
      _ = _ := by rw [add_mul, one_mul])
  · rw [ite_eq_right central, add_zero]
    have h := Nat.mul_le_mul_right (Nat.card (centralizer ({x} : Set G)))
      (qb19LocalCentraliserIndex least prime.pos x central).1
    rwa [(centralizer ({x} : Set G)).index_mul_card] at h

private theorem qb19SumOfPointwise [Fintype G] (k : ℕ) :
    (∑ x : G, (Nat.card G + if x ∈ center G then k*Nat.card G else 0)) =
      Nat.card G * (Nat.card G + k * Nat.card (center G)) := by
  classical
  have card : (Finset.univ.filter fun x : G => x ∈ center G).card = Nat.card (center G) := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    have same : {x : G | x ∈ Finset.univ ∧ x ∈ center G} = (center G : Set G) := by
      ext x
      simp
    rw [same, ← Nat.card_coe_set_eq]
    rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card, card]
  ring

theorem quotientByCentreExercise19SmallestPrimeBoundAndSharpness [Finite G] {p : ℕ}
    (prime : Nat.Prime p) (least : ∀ q : ℕ, Nat.Prime q → q ∣ Nat.card G → p ≤ q)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    (p^3 * Nat.card (CommutingPairs G) ≤ (p^2+p-1) * Nat.card G^2) ∧
    (p^3 * Nat.card (CommutingPairs G) = (p^2+p-1) * Nat.card G^2 ↔ (center G).index = p^2) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let n := Nat.card G
  let z := Nat.card (center G)
  let pairs := Nat.card (CommutingPairs G)
  let k := p-1
  have ppos := prime.pos
  have kpos : 0 < k := by dsimp [k]; exact Nat.sub_pos_of_lt prime.one_lt
  have npos : 0 < n := Nat.card_pos
  have nprod : (center G).index * z = n := (center G).index_mul_card
  have centreBound : p^2*z ≤ n := nprod ▸ Nat.mul_le_mul_right z (qb19CentreIndexAtLeastPrimeSquared least nonabelian)
  have first : p*pairs ≤ n*(n+k*z) := by
    change p * Nat.card (CommutingPairs G) ≤ _
    rw [centrePairsByFirstCoordinate, Finset.mul_sum, ← qb19SumOfPointwise k]
    apply Finset.sum_le_sum
    intro x _
    by_cases central : x ∈ center G
    · simpa only [ite_eq_left central, k] using qb19LocalPointwise prime least x
    · simpa only [ite_eq_right central] using qb19LocalPointwise prime least x
  have factor : p^3*pairs = p^2*(p*pairs) := by ring
  have mid : p^2 * (n*(n+k*z)) = n*(p^2*n+k*(p^2*z)) := by ring
  have symm : (p^2+p-1) = p^2 + k := by dsimp [k]; omega
  have ending : (p^2+p-1)*n^2 = n*(p^2*n+k*n) := by rw [symm]; ring
  have before : p^3*pairs ≤ n*(p^2*n+k*(p^2*z)) := by
    rw [factor, ← mid]
    exact Nat.mul_le_mul_left _ first
  have after : n*(p^2*n+k*(p^2*z)) ≤ (p^2+p-1)*n^2 := by
    rw [ending]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ centreBound) _)
  refine ⟨before.trans after, ?_⟩
  constructor
  · intro equality
    have tight := le_antisymm after (equality ▸ before)
    rw [ending] at tight
    have t := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left npos tight)
    have exactZ := Nat.eq_of_mul_eq_mul_left kpos t
    exact Nat.eq_of_mul_eq_mul_right (show 0 < z from Nat.card_pos) (nprod.trans exactZ.symm)
  · intro exactIndex
    have point (x : G) : p * Nat.card (centralizer ({x} : Set G)) =
        n + if x ∈ center G then k*n else 0 := by
      by_cases central : x ∈ center G
      · rw [(CentreAndCentralisers.centraliserWholeExactlyForCentralPoint x).mpr central, Subgroup.card_top,
          ite_eq_left central]
        change p*n = n+k*n
        have h : p = 1+k := by dsimp [k]; omega
        conv_lhs => rw [h, add_mul, one_mul]
      · rw [ite_eq_right central, add_zero]
        have c := (centralizer ({x} : Set G)).index_mul_card
        rw [(qb19LocalCentraliserIndex least prime.pos x central).2 exactIndex] at c
        exact c
    have equality : p*pairs = n*(n+k*z) := by
      change p * Nat.card (CommutingPairs G) = _
      rw [centrePairsByFirstCoordinate, Finset.mul_sum, ← qb19SumOfPointwise k]
      exact Finset.sum_congr rfl (fun x _ => point x)
    have exactZ : p^2*z = n := by rwa [exactIndex] at nprod
    change p^3*pairs = (p^2+p-1)*n^2
    rw [factor,equality,mid,exactZ,ending]

end

section

-- The bound in Exercise 19 decreases from 5/8 at p = 2 to 11/27 at p = 3.
theorem quotientByCentreExercise19BoundStrictlyDecreases {x y : ℚ}
    (hx : 2 ≤ x) (hxy : x < y) :
    (y^2 + y - 1) / y^3 < (x^2 + x - 1) / x^3 := by
  have xPos : 0 < x := by linarith
  have yPos : 0 < y := xPos.trans hxy
  have yTwo : 2 ≤ y := hx.trans hxy.le
  have sqX : 0 ≤ x^2-1 := by
    nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x+1 by linarith)]
  have sqY : 0 ≤ y^2-1 := by
    nlinarith only [mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y+1 by linarith)]
  have xy : 0 ≤ x*y-1 := by
    nlinarith only [hx, yTwo, mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ y-1 by linarith)]
  have pos : 0 < x^2*y^2 + x*y*(x+y) - (x^2+x*y+y^2) := by
    have le := mul_nonneg xy (show 0 ≤ x+y-2 by linarith)
    nlinarith only [mul_nonneg sqX sqY, le, xy, hx, yTwo]
  apply (div_lt_div_iff₀ (pow_pos yPos _) (pow_pos xPos _)).mpr
  have strict := mul_pos (sub_pos.mpr hxy) pos
  nlinarith only [strict]

theorem quotientByCentreExercise19PrimeAtLeastThreeBound (p : ℕ) (large : 3 ≤ p) :
    ((p : ℚ)^2 + p - 1) / (p : ℚ)^3 ≤ 11/27 := by
  obtain rfl | lt := large.eq_or_lt
  · norm_num
  · have e := quotientByCentreExercise19BoundStrictlyDecreases
      (x := 3) (y := p) (by norm_num) (by exact_mod_cast lt)
    norm_num at e
    exact e.le

theorem quotientByCentreExercise19OddOrderBound {G : Type*} [Group G] [Finite G]
    (odd : Odd (Nat.card G)) (nonabelian : ¬ ∀ x y : G, x*y = y*x) :
    (Nat.card (CommutingPairs G) : ℚ) / (Nat.card G : ℚ)^2 ≤ 11/27 := by
  let n := Nat.card G
  let p := n.minFac
  have nPositive : 0 < n := Nat.card_pos
  have nNe : n ≠ 1 := by
    intro h
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact nonabelian (fun _ _ => Subsingleton.elim _ _)
  have prime : Nat.Prime p := Nat.minFac_prime nNe
  have pNe : p ≠ 2 := fun e => odd.not_two_dvd_nat (e ▸ Nat.minFac_dvd n)
  have pLarge : 3 ≤ p := by have := prime.two_le; omega
  have least (q : ℕ) (hq : Nat.Prime q) (strong : q ∣ Nat.card G) : p ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le strong
  have count := (quotientByCentreExercise19SmallestPrimeBoundAndSharpness prime least nonabelian).1
  have atLeastOne : 1 ≤ p^2+p := by have := prime.two_le; omega
  have castCount : (((p^3 * Nat.card (CommutingPairs G) : ℕ)) : ℚ) ≤
      (((p^2+p-1) * Nat.card G^2 : ℕ) : ℚ) := by exact_mod_cast count
  push_cast [Nat.cast_sub atLeastOne] at castCount
  have pQ : (0 : ℚ) < p := by exact_mod_cast prime.pos
  have nQ : (0 : ℚ) < Nat.card G := by exact_mod_cast nPositive
  apply le_trans _ (quotientByCentreExercise19PrimeAtLeastThreeBound p pLarge)
  apply (div_le_div_iff₀ (pow_pos nQ 2) (pow_pos pQ 3)).mpr
  simpa only [mul_comm] using castCount

end

section

open Subgroup

@[ext] structure QB19Affine where
  scale : ZMod 3
  shift : ZMod 7
  deriving DecidableEq

private def qb19AffineCoordinates : QB19Affine ≃ ZMod 3 × ZMod 7 :=
  ⟨fun x => (x.scale,x.shift), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype QB19Affine := Fintype.ofEquiv _ qb19AffineCoordinates.symm

private def qb19Power (i : ZMod 3) : ZMod 7 := (2 : ZMod 7)^i.val

private theorem qb19PowerAdd (i j : ZMod 3) : qb19Power (i+j) = qb19Power i * qb19Power j :=
  (by decide : ∀ i j : ZMod 3, qb19Power (i+j) = qb19Power i * qb19Power j) i j

private def qb19AffineOne : QB19Affine := ⟨0,0⟩
private def qb19AffineMul (g h : QB19Affine) : QB19Affine :=
  ⟨g.scale+h.scale,g.shift+qb19Power g.scale*h.shift⟩
private def qb19AffineInv (g : QB19Affine) : QB19Affine :=
  ⟨-g.scale,-(qb19Power (-g.scale)*g.shift)⟩

instance : Group QB19Affine where
  one := qb19AffineOne
  mul := qb19AffineMul
  inv := qb19AffineInv
  mul_assoc g h k := by
    apply QB19Affine.ext
    · exact add_assoc _ _ _
    · change g.shift+qb19Power g.scale*h.shift+qb19Power (g.scale+h.scale)*k.shift =
        g.shift+qb19Power g.scale*(h.shift+qb19Power h.scale*k.shift)
      rw [qb19PowerAdd]
      ring
  one_mul g := by
    apply QB19Affine.ext
    · exact zero_add _
    · change 0+qb19Power 0*g.shift = g.shift
      rw [show qb19Power 0 = 1 by decide, one_mul, zero_add]
  mul_one g := by
    apply QB19Affine.ext
    · exact add_zero _
    · change g.shift + qb19Power g.scale * 0 = g.shift
      rw [mul_zero, add_zero]
  inv_mul_cancel g := by
    apply QB19Affine.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _

private def qb19AffineRepresentatives : Fin 5 → QB19Affine :=
  ![⟨0,0⟩,⟨0,1⟩,⟨0,3⟩,⟨1,0⟩,⟨2,0⟩]

set_option maxRecDepth 8192 in
theorem quotientByCentreExercise19AffineClassCount :
    Nat.card QB19Affine = 21 ∧ center QB19Affine = ⊥ ∧ Nat.card (ConjClasses QB19Affine) = 5 := by
  have num : Nat.card QB19Affine = 21 := (Nat.card_congr qb19AffineCoordinates).trans (by
    rw [Nat.card_eq_fintype_card]
    decide)
  have noCentre : center QB19Affine = ⊥ := by
    ext x
    rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
    exact (by decide : ∀ x : QB19Affine, (∀ y : QB19Affine, y*x = x*y) ↔ x = 1) x
  let f : Fin 5 → ConjClasses QB19Affine := ConjClasses.mk ∘ qb19AffineRepresentatives
  have inject : Function.Injective f := by
    intro i j e
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
    exact (by decide : ∀ i j : Fin 5, ∀ g : QB19Affine,
      MulAut.conj g (qb19AffineRepresentatives i) = qb19AffineRepresentatives j → i = j) i j g hg
  have onto : Function.Surjective f := by
    rintro ⟨x⟩
    obtain ⟨i,g,hg⟩ := (by decide : ∀ x : QB19Affine, ∃ i : Fin 5, ∃ g : QB19Affine,
      MulAut.conj g (qb19AffineRepresentatives i) = x) x
    exact ⟨i,ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,hg⟩)⟩
  exact ⟨num,noCentre,(Nat.card_congr (Equiv.ofBijective f ⟨inject,onto⟩)).symm.trans (Nat.card_fin 5)⟩

theorem quotientByCentreExercise19NamedFractions :
    (Nat.card (CommutingPairs (UnitriangularThree (ZMod 3))) : ℚ) / 27^2 = 11/27 ∧
    (Nat.card (CommutingPairs QB19Affine) : ℚ) / 21^2 = 5/21 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · rw [CentreAndCentralisers.centreExercise17CommutingPairsByClasses,
      UnitriangularThree.conjugacyClassCount 3, (UnitriangularThree.cardinalities 3).1]
    norm_num
  · rw [CentreAndCentralisers.centreExercise17CommutingPairsByClasses,
      quotientByCentreExercise19AffineClassCount.2.2, quotientByCentreExercise19AffineClassCount.1]
    norm_num

end

section

open Subgroup

variable {G : Type*} [Group G]

theorem quotientByCentreExercise20CommutatorInBothCyclics
    (normal : ∀ x : G, (zpowers x).Normal) (x y : G) :
    centreCommutator x y ∈ zpowers x ⊓ zpowers y ∧
    (∃ n m : ℤ, centreCommutator x y = x^n ∧ centreCommutator x y = y^m) ∧
    Commute (centreCommutator x y) x ∧ Commute (centreCommutator x y) y := by
  have inX : centreCommutator x y ∈ zpowers x := by
    unfold centreCommutator
    rw [show x*y*x⁻¹*y⁻¹ = x*(y*x⁻¹*y⁻¹) by group]
    exact (zpowers x).mul_mem (mem_zpowers _) ((normal x).conj_mem _ ((zpowers x).inv_mem (mem_zpowers _)) y)
  have inY : centreCommutator x y ∈ zpowers y :=
    (zpowers y).mul_mem ((normal y).conj_mem _ (mem_zpowers _) x) ((zpowers y).inv_mem (mem_zpowers _))
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp inX
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp inY
  exact ⟨⟨inX,inY⟩, ⟨n,m,hn.symm,hm.symm⟩,
    hn ▸ (Commute.refl x).zpow_left n, hm ▸ (Commute.refl y).zpow_left m⟩

theorem quotientByCentreExercise20NoncommutingElementsPeriodic
    (normal : ∀ x : G, (zpowers x).Normal) (x y : G) (failure : x*y ≠ y*x) :
    IsOfFinOrder (centreCommutator x y) ∧ IsOfFinOrder x := by
  obtain ⟨_, ⟨n,m,hn,hm⟩, cx, cy⟩ := quotientByCentreExercise20CommutatorInBothCyclics normal x y
  let c := centreCommutator x y
  have ne : c ≠ 1 := fun e => failure ((centreCommutatorBasicIdentities x y).1.mp e)
  have nz : n ≠ 0 := fun e => ne (by simpa [e] using hn)
  have mz : m ≠ 0 := fun e => ne (by simpa [e] using hm)
  have identity : centreCommutator x (y^m) = 1 :=
    (centreCommutatorBasicIdentities x (y^m)).1.mpr (hm ▸ cx).symm
  have pow : c^m = 1 := (centreCommutatorSecondPower x y cy m).symm.trans identity
  have cfin : IsOfFinOrder c := isOfFinOrder_iff_zpow_eq_one.mpr ⟨m,mz,pow⟩
  refine ⟨cfin, ?_⟩
  have dpos : 0 < orderOf c := orderOf_pos_iff.mpr cfin
  apply isOfFinOrder_iff_zpow_eq_one.mpr
  refine ⟨n * orderOf c, mul_ne_zero nz (by exact_mod_cast dpos.ne'), ?_⟩
  rw [zpow_mul, ← hn, zpow_natCast, pow_orderOf_eq_one]

theorem quotientByCentreExercise20AllCyclicNormalForcesPeriodic
    (normal : ∀ x : G, (zpowers x).Normal) (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    ∀ x : G, IsOfFinOrder x := by
  have proper : center G ≠ ⊤ := fun e => nonabelian (fun a b =>
    Subgroup.mem_center_iff.mp (e.symm ▸ (Subgroup.mem_top b)) a)
  apply allOrdersFiniteFromOutsideCentre proper
  intro x nx
  have notAll : ¬ ∀ y : G, y*x = x*y := fun h => nx (Subgroup.mem_center_iff.mpr h)
  push Not at notAll
  obtain ⟨y, failure⟩ := notAll
  exact (quotientByCentreExercise20NoncommutingElementsPeriodic normal x y (Ne.symm failure)).2

theorem quotientByCentreExercise20IntegersHaveInfiniteOrderElement :
    (∀ S : Subgroup (Multiplicative ℤ), S.Normal) ∧
    ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  intro fin
  obtain ⟨n, ne, equal⟩ := isOfFinOrder_iff_zpow_eq_one.mp fin
  have e := congrArg Multiplicative.toAdd equal
  change n • (1 : ℤ) = 0 at e
  exact ne (by simpa using e)

private def qb20i : QuaternionGroup 2 := QuaternionGroup.a 1
private def qb20j : QuaternionGroup 2 := QuaternionGroup.xa 0
private def qb20z : QuaternionGroup 2 := QuaternionGroup.a 2

theorem quotientByCentreExercise20QuaternionWitness :
    qb20i⁻¹ = qb20z*qb20i ∧ qb20j⁻¹ = qb20z*qb20j ∧
    centreCommutator qb20i qb20j = qb20z ∧ qb20i^2 = qb20z ∧ qb20j^2 = qb20z ∧
    qb20z ∈ center (QuaternionGroup 2) ∧ orderOf qb20z = 2 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    Subgroup.mem_center_iff.mpr (by decide), orderOf_eq_prime (p := 2) (by decide) (by decide)⟩

end

section

open Subgroup DihedralGroup

variable {G : Type*} [Group G]

private abbrev QB21V := ZMod 2 × ZMod 2 × ZMod 2

private def qb21Beta (u v : QB21V) : QB21V :=
  (u.1*v.2.1, u.1*v.2.2, u.2.1*v.2.2)

private theorem qb21BetaAddLeft (u v w : QB21V) :
    qb21Beta (u+v) w = qb21Beta u w + qb21Beta v w := by
  simp [qb21Beta, add_mul]

private theorem qb21BetaAddRight (u v w : QB21V) :
    qb21Beta u (v+w) = qb21Beta u v + qb21Beta u w := by
  simp [qb21Beta, mul_add]

private theorem qb21VectorDouble (u : QB21V) : u+u = 0 := (by decide : ∀ u : QB21V, u+u = 0) u

@[ext] structure QB21Model where
  u : QB21V
  w : QB21V

private def qb21One : QB21Model := ⟨0,0⟩
private def qb21Mul (x y : QB21Model) : QB21Model :=
  ⟨x.u+y.u, x.w+y.w+qb21Beta x.u y.u⟩
private def qb21Inv (x : QB21Model) : QB21Model :=
  ⟨x.u, x.w+qb21Beta x.u x.u⟩

instance : Group QB21Model where
  one := qb21One
  mul := qb21Mul
  inv := qb21Inv
  mul_assoc x y z := by
    change qb21Mul (qb21Mul x y) z = qb21Mul x (qb21Mul y z)
    apply QB21Model.ext
    · exact add_assoc _ _ _
    · change x.w + y.w + qb21Beta x.u y.u + z.w + qb21Beta (x.u+y.u) z.u =
        x.w + (y.w+z.w+qb21Beta y.u z.u) + qb21Beta x.u (y.u+z.u)
      rw [qb21BetaAddLeft, qb21BetaAddRight]
      abel
  one_mul x := by
    change qb21Mul qb21One x = x
    cases x
    simp [qb21Mul, qb21One, qb21Beta]
  mul_one x := by
    change qb21Mul x qb21One = x
    cases x
    simp [qb21Mul, qb21One, qb21Beta]
  inv_mul_cancel x := by
    change qb21Mul (qb21Inv x) x = qb21One
    apply QB21Model.ext
    · exact qb21VectorDouble _
    · change (x.w + qb21Beta x.u x.u) + x.w + qb21Beta x.u x.u = 0
      rw [show (x.w + qb21Beta x.u x.u) + x.w + qb21Beta x.u x.u =
        (x.w + qb21Beta x.u x.u) + (x.w + qb21Beta x.u x.u) by abel,
        qb21VectorDouble]

theorem quotientByCentreExercise21ModelCommutation (x y : QB21Model) :
    x*y = y*x ↔ qb21Beta x.u y.u = qb21Beta y.u x.u := by
  change qb21Mul x y = qb21Mul y x ↔ _
  constructor
  · intro e
    have e' := congrArg QB21Model.w e
    change x.w+y.w+qb21Beta x.u y.u = y.w+x.w+qb21Beta y.u x.u at e'
    rw [add_comm y.w x.w] at e'
    exact add_left_cancel e'
  · intro e
    apply QB21Model.ext
    · exact add_comm _ _
    · change x.w+y.w+qb21Beta x.u y.u = y.w+x.w+qb21Beta y.u x.u
      rw [add_comm y.w x.w, e]

private def qb21TestVector (u : QB21V) : QB21V := if u.1 = 1 then (0,1,0) else (1,0,0)

private theorem qb21Asymmetry (u : QB21V) (nonzero : u ≠ 0) :
    qb21Beta u (qb21TestVector u) ≠ qb21Beta (qb21TestVector u) u :=
  (by decide : ∀ u : QB21V, u ≠ 0 →
    qb21Beta u (qb21TestVector u) ≠ qb21Beta (qb21TestVector u) u) u nonzero

theorem quotientByCentreExercise21ModelCentre (x : QB21Model) :
    x ∈ center QB21Model ↔ x.u = 0 := by
  constructor
  · intro h
    by_contra nz
    let y : QB21Model := ⟨qb21TestVector x.u,0⟩
    exact qb21Asymmetry x.u nz ((quotientByCentreExercise21ModelCommutation x y).mp
      ((mem_center_iff.mp h y).symm))
  · intro zero
    apply mem_center_iff.mpr
    intro y
    apply (quotientByCentreExercise21ModelCommutation y x).mpr
    simp [zero, qb21Beta]

private def qb21Projection : QB21Model →* Multiplicative QB21V where
  toFun x := Multiplicative.ofAdd x.u
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def quotientByCentreExercise21ElementaryAbelianEight :
    (QB21Model ⧸ center QB21Model) ≃* Multiplicative QB21V := by
  apply QuotientGroup.liftEquiv (center QB21Model) (φ := qb21Projection)
  · intro u
    exact ⟨⟨u.toAdd,0⟩,rfl⟩
  · ext x
    exact quotientByCentreExercise21ModelCentre x

theorem quotientByCentreExercise21ModelOrders :
    Nat.card QB21Model = 64 ∧ Nat.card (center QB21Model) = 8 := by
  let e : QB21Model ≃ QB21V × QB21V :=
    ⟨fun x => (x.u,x.w), fun q => ⟨q.1,q.2⟩, fun _ => rfl, fun _ => rfl⟩
  let c : center QB21Model ≃ QB21V :=
    ⟨fun x => x.val.w,
      fun w => ⟨⟨0,w⟩, (quotientByCentreExercise21ModelCentre _).mpr rfl⟩,
      fun ⟨⟨u,w⟩, hu⟩ => Subtype.ext (by
        have z := (quotientByCentreExercise21ModelCentre _).mp hu
        change u = 0 at z
        subst u
        rfl),
      fun _ => rfl⟩
  exact ⟨(Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card]; decide),
    (Nat.card_congr c).trans (by rw [Nat.card_eq_fintype_card]; decide)⟩

private abbrev QB21D8 := DihedralGroup 8
private def qb21D8r : QB21D8 := r 1
private def qb21D8s : QB21D8 := sr 0
private def qb21D8Z : Finset QB21D8 := {1, qb21D8r^4}
private def qb21ReduceD8 : QB21D8 →* DihedralGroup 4 where
  toFun
  | r i => r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
  | sr i => sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
  map_one' := by decide
  map_mul' := by decide

private theorem qb21D8CentreCarrier : (center QB21D8 : Set QB21D8) = qb21D8Z := by
  ext x
  change x ∈ center QB21D8 ↔ x ∈ qb21D8Z
  rw [Subgroup.mem_center_iff]
  exact (by decide : ∀ x : QB21D8, (∀ y : QB21D8, y*x = x*y) ↔ x ∈ qb21D8Z) x

noncomputable def quotientByCentreExercise21D8GivesD4 :
    (QB21D8 ⧸ center QB21D8) ≃* DihedralGroup 4 := by
  apply QuotientGroup.liftEquiv (center QB21D8) (φ := qb21ReduceD8)
  · exact (by decide : ∀ x : DihedralGroup 4, ∃ y : QB21D8, qb21ReduceD8 y = x)
  · ext x
    change x ∈ (center QB21D8 : Set QB21D8) ↔ qb21ReduceD8 x = 1
    rw [qb21D8CentreCarrier]
    exact (by decide : ∀ x : QB21D8, x ∈ qb21D8Z ↔ qb21ReduceD8 x = 1) x

theorem quotientByCentreExercise21D8ConcreteData :
    centreCommutator qb21D8r qb21D8s = qb21D8r^2 ∧ qb21D8r^2 ∉ center QB21D8 ∧
    orderOf (QuotientGroup.mk' (center QB21D8) qb21D8r) = 4 ∧
    (Finset.univ.filter fun g : DihedralGroup 4 => g ≠ 1 ∧ g^2 = 1).card = 5 := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · change qb21D8r^2 ∉ (center QB21D8 : Set QB21D8)
    rw [qb21D8CentreCarrier]
    exact (by decide : qb21D8r^2 ∉ qb21D8Z)
  · have eq := orderOf_injective quotientByCentreExercise21D8GivesD4.toMonoidHom
      quotientByCentreExercise21D8GivesD4.injective (QuotientGroup.mk' (center QB21D8) qb21D8r)
    exact eq.symm.trans DihedralGroup.orderOf_r_one

private theorem qb21LiftedPairGenerates {A : Type*} [Group A] (f : G →* A)
    (ker : f.ker = center G) (x y : G) (gen : Subgroup.closure ({f x, f y} : Set A) = ⊤) :
    Subgroup.closure ((center G : Set G) ∪ {x,y}) = ⊤ := by
  let H := Subgroup.closure ((center G : Set G) ∪ {x,y})
  have inside : f.ker ≤ H := by
    rw [ker]
    exact fun _ h => Subgroup.subset_closure (Or.inl h)
  have covers : H.map f = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    intro a ha
    change a = f x ∨ a = f y at ha
    rcases ha with rfl | rfl
    · exact ⟨x, Subgroup.subset_closure (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨y, Subgroup.subset_closure (Or.inr (Or.inr rfl)), rfl⟩
  have e : (H.map f).comap f = H := comap_map_eq_self inside
  rw [covers, comap_top] at e
  exact e.symm

private theorem qb21CommutesWithLiftedGenerators (x y t : G)
    (gen : Subgroup.closure ((center G : Set G) ∪ {x,y}) = ⊤)
    (cx : Commute x t) (cy : Commute y t) : t ∈ center G := by
  apply Subgroup.mem_center_iff.mpr
  have contains : Subgroup.closure ((center G : Set G) ∪ {x,y}) ≤ centralizer ({t} : Set G) := by
    apply (closure_le _).mpr
    rintro a (za | xy)
    · exact center_le_centralizer _ za
    · change a = x ∨ a = y at xy
      rcases xy with rfl | rfl
      · exact mem_centralizer_singleton_iff.mpr cx
      · exact mem_centralizer_singleton_iff.mpr cy
  rw [gen] at contains
  exact fun g => (mem_centralizer_singleton_iff.mp (contains (Subgroup.mem_top g))).eq

private abbrev QB21Q8 := QuaternionGroup 2
private def qb21i : QB21Q8 := QuaternionGroup.a 1
private def qb21j : QB21Q8 := QuaternionGroup.xa 0

private theorem qb21Q8Generates : Subgroup.closure ({qb21i,qb21j} : Set QB21Q8) = ⊤ := by
  let H := Subgroup.closure ({qb21i,qb21j} : Set QB21Q8)
  have gen : ∀ a : QB21Q8, ∃ i : Fin 4, a = qb21i^i.val ∨ a = qb21i^i.val * qb21j := by decide
  have hi : qb21i ∈ H := Subgroup.subset_closure (by simp)
  have hj : qb21j ∈ H := Subgroup.subset_closure (by simp)
  apply top_unique
  intro a _
  obtain ⟨i,rfl | rfl⟩ := gen a
  · exact H.pow_mem hi _
  · exact H.mul_mem (H.pow_mem hi _) hj

theorem quotientByCentreExercise21QuaternionNotCentralQuotient :
    ¬ Nonempty ((G ⧸ center G) ≃* QB21Q8) := by
  rintro ⟨iso⟩
  let q := QuotientGroup.mk' (center G)
  let f := iso.toMonoidHom.comp q
  have onto : Function.Surjective f := iso.surjective.comp (QuotientGroup.mk'_surjective _)
  have ker : f.ker = center G := by
    change (iso.toMonoidHom.comp q).ker = center G
    rw [MonoidHom.ker_comp_of_injective q iso.toMonoidHom iso.injective, QuotientGroup.ker_mk']
  obtain ⟨x, hx⟩ := onto qb21i
  obtain ⟨y, hy⟩ := onto qb21j
  have gens : Subgroup.closure ((center G : Set G) ∪ {x,y}) = ⊤ :=
    qb21LiftedPairGenerates f ker x y (by rw [hx,hy]; exact qb21Q8Generates)
  have sameSquares : f (y^2) = f (x^2) := by
    rw [map_pow, map_pow, hx, hy]
    decide
  have w : (x^2)⁻¹*y^2 ∈ center G := by
    rw [← ker]
    change f ((x^2)⁻¹*y^2) = 1
    rw [map_mul,map_inv,sameSquares,inv_mul_cancel]
  have cy : Commute y (y^2) := (Commute.refl y).pow_right _
  have cx : Commute x (y^2) := by
    have c := (Commute.refl x).pow_right 2 |>.mul_right (Subgroup.mem_center_iff.mp w x)
    rwa [mul_inv_cancel_left] at c
  have centred := qb21CommutesWithLiftedGenerators x y (y^2) gens cx cy
  rw [← ker] at centred
  change f (y^2) = 1 at centred
  rw [map_pow, hy] at centred
  exact (by decide : qb21j^2 ≠ 1) centred

private abbrev QB21C4C2 := Multiplicative (ZMod 4 × ZMod 2)
private def qb21four : QB21C4C2 := Multiplicative.ofAdd (1,0)
private def qb21two : QB21C4C2 := Multiplicative.ofAdd (0,1)

private theorem qb21FourTwoGenerates : Subgroup.closure ({qb21four,qb21two} : Set QB21C4C2) = ⊤ := by
  let H := Subgroup.closure ({qb21four,qb21two} : Set QB21C4C2)
  have gen : ∀ a : QB21C4C2, ∃ i : Fin 4, ∃ j : Fin 2, a = qb21four^i.val * qb21two^j.val := by decide
  have hx : qb21four ∈ H := Subgroup.subset_closure (by simp)
  have hy : qb21two ∈ H := Subgroup.subset_closure (by simp)
  apply top_unique
  intro a _
  obtain ⟨i,j,rfl⟩ := gen a
  exact H.mul_mem (H.pow_mem hx _) (H.pow_mem hy _)

theorem quotientByCentreExercise21FourTimesTwoNotCentralQuotient :
    ¬ Nonempty ((G ⧸ center G) ≃* QB21C4C2) := by
  rintro ⟨iso⟩
  let q := QuotientGroup.mk' (center G)
  let f := iso.toMonoidHom.comp q
  have onto : Function.Surjective f := iso.surjective.comp (QuotientGroup.mk'_surjective _)
  have ker : f.ker = center G := by
    change (iso.toMonoidHom.comp q).ker = center G
    rw [MonoidHom.ker_comp_of_injective q iso.toMonoidHom iso.injective, QuotientGroup.ker_mk']
  obtain ⟨x,hx⟩ := onto qb21four
  obtain ⟨y,hy⟩ := onto qb21two
  have gen := qb21LiftedPairGenerates f ker x y (by rw [hx,hy]; exact qb21FourTwoGenerates)
  have comm : centreCommutator x y ∈ center G := by
    rw [← ker]
    change f (centreCommutator x y) = 1
    simp only [centreCommutator, map_mul, map_inv, hx, hy]
    decide
  have yCentral : y^2 ∈ center G := by
    rw [← ker]
    change f (y^2) = 1
    rw [map_pow, hy]
    decide
  have c2 : centreCommutator x (y^2) = centreCommutator x y ^ (2 : ℤ) := by
    simpa only [zpow_ofNat] using centreCommutatorSecondPower x y (Subgroup.mem_center_iff.mp comm y).symm 2
  have identity : centreCommutator x (y^2) = 1 :=
    (centreCommutatorBasicIdentities _ _).1.mpr (Subgroup.mem_center_iff.mp yCentral x)
  have cSquare : centreCommutator x y ^ (2 : ℤ) = 1 := c2.symm.trans identity
  have first : centreCommutator (x^2) y = 1 := by
    simpa only [zpow_ofNat] using
      (centreCommutatorFirstPower x y (Subgroup.mem_center_iff.mp comm x).symm 2).trans cSquare
  have yy : Commute y (x^2) := show y * x^2 = x^2*y from ((centreCommutatorBasicIdentities _ _).1.mp first).symm
  have centred := qb21CommutesWithLiftedGenerators x y (x^2) gen ((Commute.refl x).pow_right _) yy
  rw [← ker] at centred
  change f (x^2) = 1 at centred
  rw [map_pow, hx] at centred
  exact (by decide : qb21four^2 ≠ 1) centred

end

end Arche.Lessons.Cosets.QuotientByCentre
