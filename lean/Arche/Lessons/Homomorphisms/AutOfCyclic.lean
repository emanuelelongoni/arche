import Mathlib
import Arche.Lessons.Homomorphisms.MapsFromCyclic

import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Lessons.Foundations.MixedSheet

namespace Arche.Lessons.Homomorphisms.AutOfCyclic

open Subgroup
open Arche.Lessons.Homomorphisms.MapsFromCyclic

section PowerMaps

variable {G : Type*} [CommGroup G]

def cyclicPowerHom (G : Type*) [CommGroup G] (k : ℤ) : G →* G :=
  { toFun := fun x => x^k
    map_one' := one_zpow _
    map_mul' := fun x y => (Commute.all x y).mul_zpow k }

theorem cyclicPowerHom_comp (k l : ℤ) :
    (cyclicPowerHom G k).comp (cyclicPowerHom G l) = cyclicPowerHom G (k*l) := by
  ext x
  change (x^l)^k = x^(k*l)
  rw [← zpow_mul,mul_comm]

theorem cyclicEndomorphismsArePowerMaps (a : G) (gen : zpowers a = ⊤) (f : G →* G) :
    ∃ k : ℤ, f a = a^k ∧ f = cyclicPowerHom G k := by
  obtain ⟨k,h⟩ := mem_zpowers_iff.mp (gen ▸ Subgroup.mem_top (f a))
  exact ⟨k,h.symm,homDeterminedByGenerator a gen f (cyclicPowerHom G k) h.symm⟩

theorem sameCyclicPowerHomIffCongruent (a : G) (gen : zpowers a = ⊤) (k l : ℤ) :
    cyclicPowerHom G k = cyclicPowerHom G l ↔ k ≡ l [ZMOD orderOf a] := by
  rw [← zpow_eq_zpow_iff_modEq (x := a)]
  exact ⟨fun h => congrArg (fun f : G →* G => f a) h,
    homDeterminedByGenerator a gen (cyclicPowerHom G k) (cyclicPowerHom G l)⟩

-- aut-of-cyclic.proof-filter-the-power-maps, the inverse from Bezout.
theorem powerHomInverseByBezout (a : G) (gen : zpowers a = ⊤) (k : ℤ)
    (cop : Int.gcd k (orderOf a) = 1) :
    let f := cyclicPowerHom G k
    let g := cyclicPowerHom G (Int.gcdA k (orderOf a))
    Function.LeftInverse g f ∧ Function.RightInverse g f := by
  let s := Int.gcdA k (orderOf a)
  have bez := Int.gcd_eq_gcd_ab k (orderOf a)
  rw [cop,Int.natCast_one] at bez
  have congr : k*s ≡ 1 [ZMOD orderOf a] := Int.modEq_iff_dvd.mpr ⟨Int.gcdB k (orderOf a),by
    rw [bez]
    ring⟩
  have left : (cyclicPowerHom G s).comp (cyclicPowerHom G k) = cyclicPowerHom G 1 := by
    rw [cyclicPowerHom_comp,mul_comm]
    exact (sameCyclicPowerHomIffCongruent a gen _ _).mpr congr
  have right : (cyclicPowerHom G k).comp (cyclicPowerHom G s) = cyclicPowerHom G 1 := by
    rw [cyclicPowerHom_comp]
    exact (sameCyclicPowerHomIffCongruent a gen _ _).mpr congr
  exact ⟨fun x => (congrArg (fun f : G →* G => f x) left).trans (zpow_one x),
    fun x => (congrArg (fun f : G →* G => f x) right).trans (zpow_one x)⟩

theorem commonFactorGivesExplicitPowerKernel (a : G) (k : ℤ) (finiteOrder : 0 < orderOf a)
    (notCoprime : Int.gcd k (orderOf a) ≠ 1) :
    let d := Int.gcd k (orderOf a)
    let t := orderOf a / d
    a^t ≠ 1 ∧ cyclicPowerHom G k (a^t) = 1 := by
  let n := orderOf a
  intro d t
  have dDvd : d ∣ n := by
    exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right k n)
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dDvd finiteOrder
  have oneD : 1 < d := by omega
  have tpos : 0 < t := Nat.div_pos (Nat.le_of_dvd finiteOrder dDvd) dpos
  have tlt : t < n := Nat.div_lt_self finiteOrder oneD
  have out : a^t ≠ 1 := by
    intro eq
    exact (not_le_of_gt tlt) (Nat.le_of_dvd tpos (orderOf_dvd_iff_pow_eq_one.mpr eq))
  have dt : d*t = n := Nat.mul_div_cancel' dDvd
  obtain ⟨s,hs⟩ := Int.gcd_dvd_left k n
  have exp : (t : ℤ)*k = (n : ℤ)*s := by
    change k = (d : ℤ)*s at hs
    have dt' : (d : ℤ)*(t : ℤ) = (n : ℤ) := by exact_mod_cast dt
    calc
      (t : ℤ)*k = (d*t : ℤ)*s := by rw [hs]; ring
      _ = (n : ℤ)*s := by rw [dt']
  refine ⟨out,?_⟩
  change (a^t)^k = 1
  rw [← zpow_natCast,← zpow_mul,exp,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow]

theorem powerHomBijectiveIffByBezout (a : G) (gen : zpowers a = ⊤) (k : ℤ)
    (finiteOrder : 0 < orderOf a) :
    Function.Bijective (cyclicPowerHom G k) ↔ Int.gcd k (orderOf a) = 1 := by
  constructor
  · intro bij
    by_contra no
    have obstruction := commonFactorGivesExplicitPowerKernel a k finiteOrder no
    exact obstruction.1 (bij.injective (obstruction.2.trans ((cyclicPowerHom G k).map_one).symm))
  · intro cop
    have inv := powerHomInverseByBezout a gen k cop
    exact ⟨inv.1.injective,inv.2.surjective⟩

-- aut-of-cyclic.proof-generators-to-generators
private theorem imageOfGeneratorGenerates (a : G) (gen : zpowers a = ⊤)
    (f : G →* G) (surj : Function.Surjective f) : zpowers (f a) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (gen ▸ Subgroup.mem_top x)
  rw [map_zpow]
  exact zpow_mem_zpowers _ _

noncomputable def cyclicAutomorphismsByGeneratorImages [Finite G] (a : G) (gen : zpowers a = ⊤) :
    MulAut G ≃ {b : G // zpowers b = ⊤} := by
  let evaluate (f : MulAut G) : {b : G // zpowers b = ⊤} :=
    ⟨f a,imageOfGeneratorGenerates a gen f.toMonoidHom f.surjective⟩
  apply Equiv.ofBijective evaluate
  constructor
  · intro f g same
    have hom := homDeterminedByGenerator a gen f.toMonoidHom g.toMonoidHom
      (congrArg (fun b : {b : G // zpowers b = ⊤} => b.val) same)
    exact MulEquiv.ext fun x => congrArg (fun f : G →* G => f x) hom
  · rintro ⟨b,hb⟩
    have condition : orderOf a = 0 ∨ b ^ orderOf a = 1 := by
      right
      rw [orderOf_eq_card_of_zpowers_eq_top gen, ← orderOf_eq_card_of_zpowers_eq_top hb,
        pow_orderOf_eq_one]
    let f := byMatchingExponents a gen b condition
    have value (k : ℤ) : f (a^k) = b^k := byMatchingExponents_apply a gen b condition k
    have onto : Function.Surjective f := by
      intro y
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (hb ▸ Subgroup.mem_top y)
      exact ⟨a^k,value k⟩
    let := Fintype.ofFinite G
    have bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
    refine ⟨MulEquiv.ofBijective f bij,Subtype.ext ?_⟩
    change f a = b
    simpa only [zpow_one] using value 1

end PowerMaps

section

open Finset
open scoped BigOperators

section NearOne

private theorem binomialWithoutMiddle (t : ℤ) (p : ℕ) (large : 2 ≤ p) :
    (1+t)^p = 1 + (p : ℤ)*t + (∑ i ∈ range (p-2), t^(i+2)*(p.choose (i+2) : ℤ)) + t^p := by
  let term (i : ℕ) := t^i*(p.choose i : ℤ)
  have bin : (1+t)^p = ∑ i ∈ range (p+1), term i := by
    rw [add_comm,add_pow]
    simp only [one_pow,mul_one,term]
  have middle :
      (∑ i ∈ range p, term i) = term 0 + term 1 + ∑ i ∈ range (p-2), term (i+2) := by
    conv_lhs => rw [show p = (p-2)+1+1 by omega]
    rw [sum_range_succ',sum_range_succ']
    ring
  rw [bin,sum_range_succ,middle]
  simp only [term,pow_zero,pow_one,Nat.choose_zero_right,Nat.choose_one_right,Nat.choose_self,
    Nat.cast_one,mul_one]
  ring

private theorem powersNearOneBinomialStep (p : ℕ) (prime : p.Prime) (j : ℕ) (pos : 1 ≤ j)
    (two : p = 2 → 2 ≤ j) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    ∃ v : ℤ, ¬ (p : ℤ) ∣ v ∧ (1+(p : ℤ)^j*u)^p = 1+(p : ℤ)^(j+1)*v := by
  let P := (p : ℤ)
  let t := P^j*u
  have middle : P^(j+2) ∣ ∑ i ∈ range (p-2), t^(i+2)*(p.choose (i+2) : ℤ) := by
    apply Finset.dvd_sum
    intro i hi
    have ip : i+2 < p := by have := mem_range.mp hi; omega
    obtain ⟨c,hc⟩ := prime.dvd_choose_self (by omega : i+2 ≠ 0) ip
    use P^(j-1)*u^2*t^i*c
    have gj : j+2+(j-1) = j+j+1 := by omega
    calc
      t^(i+2)*(p.choose (i+2) : ℤ) = P^(j+j+1)*(u^2*t^i*(c : ℤ)) := by
        rw [hc,Nat.cast_mul,pow_add,pow_two]
        change t^i*(P^j*u*(P^j*u))*(P*(c : ℤ)) = _
        rw [pow_add,pow_add,pow_one]
        ring
      _ = P^(j+2)*(P^(j-1)*u^2*t^i*c) := by rw [← gj,pow_add]; ring
  have enough : j+2 ≤ p*j := by
    by_cases small : p = 2
    · rw [small]
      have := two small
      omega
    · have hp : 3 ≤ p := by have := prime.two_le; omega
      exact (by omega : j+2 ≤ 3*j).trans (Nat.mul_le_mul_right j hp)
  have last : P^(j+2) ∣ t^p := by
    dsimp only [t]
    rw [mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P (by simpa only [Nat.mul_comm] using enough)) _
  obtain ⟨w,hw⟩ := dvd_add middle last
  refine ⟨u+P*w,?_,?_⟩
  · intro h
    apply hu
    have d := Int.dvd_sub h (dvd_mul_right P w)
    simpa only [add_sub_cancel_right] using d
  · calc
      (1+t)^p = 1 + P*t + ((∑ i ∈ range (p-2), t^(i+2)*(p.choose (i+2) : ℤ)) + t^p) := by
        rw [binomialWithoutMiddle t p prime.two_le]
        ring
      _ = 1+P^(j+1)*(u+P*w) := by
        rw [hw]
        dsimp only [t]
        rw [show j+2 = j+1+1 by omega, pow_succ P (j+1), pow_succ P j]
        ring

-- powers-near-one.proof-binomial-induction
theorem powersNearOneByBinomialInduction (p : ℕ) (prime : p.Prime) (j : ℕ) (pos : 1 ≤ j)
    (two : p = 2 → 2 ≤ j) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (k : ℕ) :
    ∃ v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (1+(p : ℤ)^j*u)^(p^k) = 1+(p : ℤ)^(j+k)*v := by
  induction k with
  | zero => exact ⟨u,hu,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv,eq⟩ := ih
    obtain ⟨w,hw,step⟩ := powersNearOneBinomialStep p prime (j+k) (by omega)
      (fun h => by have := two h; omega) v hv
    exact ⟨w,hw,by rw [pow_succ p k,pow_mul,eq,step]; rfl⟩

end NearOne

end

section

section OrderNearOne

private theorem intCastEqualOneOfDifferenceDvd (m : ℕ) (x : ℤ) :
    (x : ZMod m) = 1 ↔ (m : ℤ) ∣ x-1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero]

theorem nearOnePowerEqualOne (p : ℕ) (prime : p.Prime) (j : ℕ) (pos : 1 ≤ j)
    (two : p = 2 → 2 ≤ j) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (e : ℕ) (inc : j ≤ e) :
    (((1 + (p : ℤ)^j*u : ℤ) : ZMod (p^e)))^(p^(e-j)) = 1 := by
  obtain ⟨v,_,eq⟩ := powersNearOneByBinomialInduction p prime j pos two u hu (e-j)
  rw [← Int.cast_pow,intCastEqualOneOfDifferenceDvd,eq,Nat.add_sub_of_le inc,add_sub_cancel_left,
    Nat.cast_pow]
  exact dvd_mul_right _ _

noncomputable def nearOneUnit (p : ℕ) (prime : p.Prime) (j : ℕ) (pos : 1 ≤ j)
    (two : p = 2 → 2 ≤ j) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (e : ℕ) (inc : j ≤ e) :
    (ZMod (p^e))ˣ :=
  ((isUnit_pow_iff (pow_ne_zero _ prime.ne_zero)).mp
    ((nearOnePowerEqualOne p prime j pos two u hu e inc).symm ▸ isUnit_one)).unit

theorem nearOneUnit_coe (p : ℕ) (prime : p.Prime) (j : ℕ) (pos : 1 ≤ j)
    (two : p = 2 → 2 ≤ j) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (e : ℕ) (inc : j ≤ e) :
    ↑(nearOneUnit p prime j pos two u hu e inc) = ((1 + (p : ℤ)^j*u : ℤ) : ZMod (p^e)) :=
  IsUnit.unit_spec _

-- order-of-one-plus-p.proof-read-off-the-exponent
theorem orderOfUnitNearOneByExactPower (p : ℕ) (prime : p.Prime) (j : ℕ) (pos : 1 ≤ j)
    (two : p = 2 → 2 ≤ j) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (e : ℕ) (inc : j ≤ e) :
    orderOf (nearOneUnit p prime j pos two u hu e inc) = p^(e-j) := by
  let z := nearOneUnit p prime j pos two u hu e inc
  have turns : z^(p^(e-j)) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,nearOneUnit_coe,Units.val_one]
    exact nearOnePowerEqualOne p prime j pos two u hu e inc
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr turns
  obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow prime).mp dvd
  rcases eq_or_lt_of_le hi with rfl|lt
  · exact eq
  · exfalso
    have smaller : z^(p^(e-j-1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ pow_dvd_pow p (by omega))
    have castSmaller := congrArg (fun z : (ZMod (p^e))ˣ => (z : ZMod (p^e))) smaller
    rw [Units.val_pow_eq_pow_val,nearOneUnit_coe,Units.val_one,← Int.cast_pow,
      intCastEqualOneOfDifferenceDvd] at castSmaller
    obtain ⟨v,hv,atPower⟩ :=
      powersNearOneByBinomialInduction p prime j pos two u hu (e-j-1)
    rw [atPower,add_sub_cancel_left,show j+(e-j-1) = e-1 by omega,Nat.cast_pow,
      show e = (e-1)+1 by omega, pow_succ] at castSmaller
    have impossible : (p : ℤ) ∣ v :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast prime.ne_zero))).mp castSmaller
    exact hv impossible

end OrderNearOne

end

section

open Subgroup

section UnitsAction

variable {G : Type*} [CommGroup G]

private noncomputable def powerHomFromResidue (a : G) (r : ZMod (orderOf a)) : G →* G :=
  cyclicPowerHom G (ZMod.intCast_surjective r).choose

private theorem residuePowerIsIntegerPower (a : G) (gen : zpowers a = ⊤) (k : ℤ) :
    powerHomFromResidue a (k : ZMod (orderOf a)) = cyclicPowerHom G k := by
  apply (sameCyclicPowerHomIffCongruent a gen _ _).mpr
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (ZMod.intCast_surjective (k : ZMod (orderOf a))).choose_spec

private theorem residuePowerOne (a : G) (gen : zpowers a = ⊤) :
    powerHomFromResidue a (1 : ZMod (orderOf a)) = MonoidHom.id G := by
  rw [← Int.cast_one, residuePowerIsIntegerPower a gen]
  exact MonoidHom.ext zpow_one

private theorem residuePowerProduct (a : G) (gen : zpowers a = ⊤) (r s : ZMod (orderOf a)) :
    powerHomFromResidue a (r*s) = (powerHomFromResidue a r).comp (powerHomFromResidue a s) := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨l,rfl⟩ := ZMod.intCast_surjective s
  rw [← Int.cast_mul,residuePowerIsIntegerPower a gen,residuePowerIsIntegerPower a gen,
    residuePowerIsIntegerPower a gen,cyclicPowerHom_comp]

private noncomputable def unitPowerAction (a : G) (gen : zpowers a = ⊤) (u : (ZMod (orderOf a))ˣ) :
    MulAut G where
  toFun := powerHomFromResidue a u.val
  invFun := powerHomFromResidue a u.inv
  left_inv x := by
    change ((powerHomFromResidue a u.inv).comp (powerHomFromResidue a u.val)) x = x
    rw [← residuePowerProduct a gen,u.inv_val,residuePowerOne a gen]
    rfl
  right_inv x := by
    change ((powerHomFromResidue a u.val).comp (powerHomFromResidue a u.inv)) x = x
    rw [← residuePowerProduct a gen,u.val_inv,residuePowerOne a gen]
    rfl
  map_mul' := (powerHomFromResidue a u.val).map_mul

private theorem coprimeExponentRepresentsUnit (n : ℕ) (k : ℤ) (h : Int.gcd k n = 1) :
    IsUnit (k : ZMod n) := by
  have bez := Int.gcd_eq_gcd_ab k n
  rw [h,Int.natCast_one] at bez
  apply IsUnit.of_mul_eq_one ((Int.gcdA k n : ℤ) : ZMod n)
  have reduced := congrArg (fun u : ℤ => (u : ZMod n)) bez
  simpa only [Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]
    using reduced.symm

-- aut-of-cyclic.proof-filter-the-power-maps, the map [k] ↦ p_k.
noncomputable def cyclicAutomorphismUnitsIso (a : G) (gen : zpowers a = ⊤)
    (positive : 0 < orderOf a) : (ZMod (orderOf a))ˣ ≃* MulAut G := by
  let hom : (ZMod (orderOf a))ˣ →* MulAut G :=
    { toFun := unitPowerAction a gen
      map_one' := MulEquiv.ext fun x => by
        change powerHomFromResidue a (1 : ZMod (orderOf a)) x = x
        rw [residuePowerOne a gen]; rfl
      map_mul' := fun u v => MulEquiv.ext fun x => by
        change powerHomFromResidue a (u.val*v.val) x =
          ((powerHomFromResidue a u.val).comp (powerHomFromResidue a v.val)) x
        rw [residuePowerProduct a gen] }
  refine MulEquiv.ofBijective hom ⟨?_,?_⟩
  · intro u v same
    have equality : powerHomFromResidue a u.val = powerHomFromResidue a v.val :=
      MonoidHom.ext fun x => congrArg (fun f : MulAut G => f x) same
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective u.val
    obtain ⟨l,hl⟩ := ZMod.intCast_surjective v.val
    rw [← hk,← hl,residuePowerIsIntegerPower a gen,residuePowerIsIntegerPower a gen] at equality
    exact Units.ext (hk.symm.trans (((ZMod.intCast_eq_intCast_iff _ _ _).mpr
      ((sameCyclicPowerHomIffCongruent a gen k l).mp equality)).trans hl))
  · intro f
    obtain ⟨k,_,eq⟩ := cyclicEndomorphismsArePowerMaps a gen f.toMonoidHom
    have bij : Function.Bijective (cyclicPowerHom G k) := eq ▸ f.bijective
    have cop := (powerHomBijectiveIffByBezout a gen k positive).mp bij
    let ku := coprimeExponentRepresentsUnit (orderOf a) k cop
    refine ⟨ku.unit,MulEquiv.ext fun x => ?_⟩
    change powerHomFromResidue a ku.unit.val x = f x
    rw [ku.unit_spec,residuePowerIsIntegerPower a gen,← eq]
    rfl

theorem cyclicAutomorphismUnitsIso_apply (a : G) (gen : zpowers a = ⊤) (positive : 0 < orderOf a)
    (u : (ZMod (orderOf a))ˣ) (k : ℤ) (repr : (k : ZMod (orderOf a)) = u.val) (x : G) :
    cyclicAutomorphismUnitsIso a gen positive u x = x^k := by
  change powerHomFromResidue a u.val x = x^k
  rw [← repr,residuePowerIsIntegerPower a gen]
  rfl

theorem cyclicAutomorphismUnitsIso_symm_value (a : G) (gen : zpowers a = ⊤) (positive : 0 < orderOf a)
    (f : MulAut G) (k : ℤ) (value : f a = a^k) :
    ↑((cyclicAutomorphismUnitsIso a gen positive).symm f) = (k : ZMod (orderOf a)) := by
  let e := cyclicAutomorphismUnitsIso a gen positive
  let u := e.symm f
  obtain ⟨l,hl⟩ := ZMod.intCast_surjective u.val
  have h := cyclicAutomorphismUnitsIso_apply a gen positive u l hl a
  change e (e.symm f) a = a^l at h
  rw [e.apply_symm_apply,value] at h
  exact hl.symm.trans ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (zpow_eq_zpow_iff_modEq.mp h.symm))

theorem cyclicAutomorphismCount (a : G) (gen : zpowers a = ⊤) (positive : 0 < orderOf a) :
    Nat.card (MulAut G) = (orderOf a).totient := by
  have : NeZero (orderOf a) := ⟨positive.ne'⟩
  rw [← Nat.card_congr (cyclicAutomorphismUnitsIso a gen positive).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

-- Both infinite proofs use the generator calculation km = 1.
theorem infiniteCyclicAutomorphismsAreSigns (a : G) (gen : zpowers a = ⊤) (infinite : orderOf a = 0)
    (f : MulAut G) : f.toMonoidHom = cyclicPowerHom G 1 ∨ f.toMonoidHom = cyclicPowerHom G (-1) := by
  obtain ⟨k,_,eq⟩ := cyclicEndomorphismsArePowerMaps a gen f.toMonoidHom
  obtain ⟨x,xe⟩ := f.surjective a
  obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp (gen ▸ Subgroup.mem_top x)
  change f.toMonoidHom (a^m) = a at xe
  rw [eq] at xe
  change (a^m)^k = a at xe
  rw [← zpow_mul] at xe
  have exponents : m*k = 1 := by
    nth_rw 2 [← zpow_one a] at xe
    have mod := zpow_eq_zpow_iff_modEq.mp xe
    rwa [infinite,Nat.cast_zero,Int.modEq_zero_iff] at mod
  have unitK : IsUnit k := IsUnit.of_mul_eq_one m ((mul_comm k m).trans exponents)
  rcases Int.isUnit_iff.mp unitK with h|h
  · exact Or.inl (h ▸ eq)
  · exact Or.inr (h ▸ eq)

end UnitsAction

end

section

open Finset
open scoped BigOperators

section ChineseRemainder

variable {ι : Type*} [Fintype ι]

abbrev cyclicModulusProduct (m : ι → ℕ) := ∏ i, m i

private theorem factorDividesProduct (m : ι → ℕ) (i : ι) : m i ∣ cyclicModulusProduct m :=
  dvd_prod_of_mem m (mem_univ i)

abbrev residueReduction (m : ι → ℕ) (i : ι) :
    ZMod (cyclicModulusProduct m) →+* ZMod (m i) :=
  ZMod.castHom (factorDividesProduct m i) _

def residueReductions (m : ι → ℕ) : ZMod (cyclicModulusProduct m) →+* (∀ i, ZMod (m i)) where
  toFun x i := residueReduction m i x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def unitReductions (m : ι → ℕ) : (ZMod (cyclicModulusProduct m))ˣ →* (∀ i, (ZMod (m i))ˣ) where
  toFun u i := Units.map (residueReduction m i).toMonoidHom u
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_one' := funext fun _ => map_one _

private theorem cyclicProductDvdOfPairwise (m : ι → ℕ)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) (x : ℤ)
    (each : ∀ i, (m i : ℤ) ∣ x) : (cyclicModulusProduct m : ℤ) ∣ x := by
  rw [Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime (fun i j different => (cop different).isCoprime) each

private theorem residueReductionsInjective (m : ι → ℕ)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    Function.Injective (residueReductions m) := by
  intro x y he
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  apply cyclicProductDvdOfPairwise m cop
  intro i
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  have coord := congrFun he i
  change residueReduction m i (a : ZMod (cyclicModulusProduct m)) = residueReduction m i (b : ZMod (cyclicModulusProduct m)) at coord
  simpa only [map_intCast] using coord

private theorem unitReductionsInjective (m : ι → ℕ)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    Function.Injective (unitReductions m) := by
  intro u v he
  apply Units.ext
  apply residueReductionsInjective m cop
  exact funext fun i => congrArg (fun w : (ZMod (m i))ˣ => (w : ZMod (m i))) (congrFun he i)

private theorem unitReductionsOntoOfResiduesOnto (m : ι → ℕ) [∀ i, NeZero (m i)]
    (onto : Function.Surjective (residueReductions m)) : Function.Surjective (unitReductions m) := by
  have : NeZero (cyclicModulusProduct m) := ⟨prod_ne_zero_iff.mpr fun i _ => NeZero.ne (m i)⟩
  intro u
  obtain ⟨x,hx⟩ := onto fun i => (u i : ZMod (m i))
  have cop : x.val.Coprime (cyclicModulusProduct m) := by
    refine Nat.coprime_prod_right_iff.mpr fun i _ => (ZMod.isUnit_iff_coprime _ _).mp ?_
    have e : (x.val : ZMod (m i)) = (u i : ZMod (m i)) := by
      have ei := congrFun hx i
      change residueReduction m i x = (u i : ZMod (m i)) at ei
      rw [← ZMod.natCast_zmod_val x,map_natCast] at ei
      exact ei
    exact e.symm ▸ (u i).isUnit
  refine ⟨ZMod.unitOfCoprime x.val cop,funext fun i => Units.ext ?_⟩
  change residueReduction m i (x.val : ZMod (cyclicModulusProduct m)) = (u i : ZMod (m i))
  rw [ZMod.natCast_zmod_val]
  exact congrFun hx i

-- units-mod-n-decomposition.proof-injective-then-count
noncomputable def residuesCRTByCounting (m : ι → ℕ) [∀ i, NeZero (m i)]
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    ZMod (cyclicModulusProduct m) ≃+* (∀ i, ZMod (m i)) := by
  classical
  haveI : NeZero (cyclicModulusProduct m) := ⟨prod_ne_zero_iff.mpr fun i _ => NeZero.ne (m i)⟩
  have eqCard : Nat.card (ZMod (cyclicModulusProduct m)) = Nat.card (∀ i, ZMod (m i)) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,Fintype.card_pi]
    simp only [ZMod.card]
  exact RingEquiv.ofBijective (residueReductions m)
    ((Nat.bijective_iff_injective_and_card (residueReductions m)).mpr
      ⟨residueReductionsInjective m cop,eqCard⟩)

noncomputable def unitsCRTByCounting (m : ι → ℕ) [∀ i, NeZero (m i)]
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    (ZMod (cyclicModulusProduct m))ˣ ≃* (∀ i, (ZMod (m i))ˣ) :=
  MulEquiv.ofBijective (unitReductions m)
    ⟨unitReductionsInjective m cop,
      unitReductionsOntoOfResiduesOnto m (residuesCRTByCounting m cop).surjective⟩

private theorem explicitlyChooseCRTIdempotents (m : ι → ℕ) [∀ i, NeZero (m i)]
    (cop : Pairwise fun i j => (m i).Coprime (m j)) (i : ι) :
    ∃ E : ℤ, (E : ZMod (m i)) = 1 ∧ ∀ j, j ≠ i → (E : ZMod (m j)) = 0 := by
  classical
  let M := ∏ j ∈ univ.erase i, m j
  have copM : Nat.Coprime M (m i) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro j hj
    exact cop (ne_of_mem_erase hj)
  obtain ⟨t,s,bez⟩ := copM.isCoprime
  refine ⟨t*(M : ℤ),?_,?_⟩
  ·
    have vanish : ((m i : ℤ) : ZMod (m i)) = 0 := by simp
    have e := congrArg (fun x : ℤ => (x : ZMod (m i))) bez
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_one,vanish,mul_zero,add_zero] using e
  · intro j eq
    rw [Int.cast_mul]
    have div : m j ∣ M := dvd_prod_of_mem m (mem_erase.mpr ⟨eq,mem_univ j⟩)
    have vanish : ((M : ℤ) : ZMod (m j)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr div)
    rw [vanish,mul_zero]

-- units-mod-n-decomposition.proof-build-the-preimage
noncomputable def unitsCRTByExplicitPreimage (m : ι → ℕ) [∀ i, NeZero (m i)]
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    (ZMod (cyclicModulusProduct m))ˣ ≃* (∀ i, (ZMod (m i))ˣ) := by
  classical
  have onto : Function.Surjective (residueReductions m) := by
    intro residues
    choose E hOne hZero using explicitlyChooseCRTIdempotents m cop
    choose u hu using fun i => ZMod.intCast_surjective (residues i)
    let x := ∑ i, u i * E i
    refine ⟨(x : ZMod (cyclicModulusProduct m)),funext fun j => ?_⟩
    change residueReduction m j (x : ZMod (cyclicModulusProduct m)) = residues j
    rw [map_intCast]
    dsimp only [x]
    rw [Int.cast_sum]
    rw [Finset.sum_eq_single j]
    · rw [Int.cast_mul,hOne,mul_one,hu]
    · intro i _ ne
      rw [Int.cast_mul,hZero i j ne.symm,mul_zero]
    · intro absent
      exact (absent (mem_univ j)).elim
  exact MulEquiv.ofBijective (unitReductions m)
    ⟨unitReductionsInjective m cop,unitReductionsOntoOfResiduesOnto m onto⟩

end ChineseRemainder

end

section

section OddPrimePowers

private theorem primeDoesNotDivideIntegerOne (p : ℕ) (prime : p.Prime) :
    ¬ (p : ℤ) ∣ 1 := by
  intro h
  have asNat : p ∣ 1 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((1 : ℕ) : ℤ) from h)
  exact prime.ne_one (Nat.dvd_one.mp asNat)

noncomputable def onePlusPrimeUnit (p : ℕ) (prime : p.Prime) (odd : p ≠ 2) (e : ℕ)
    (pos : 1 ≤ e) : (ZMod (p^e))ˣ :=
  nearOneUnit p prime 1 le_rfl (fun h => (odd h).elim) 1 (primeDoesNotDivideIntegerOne p prime) e pos

theorem onePlusPrimeUnit_value (p : ℕ) (prime : p.Prime) (odd : p ≠ 2) (e : ℕ)
    (pos : 1 ≤ e) : ↑(onePlusPrimeUnit p prime odd e pos) = (1 + p : ZMod (p^e)) := by
  simp only [onePlusPrimeUnit,nearOneUnit_coe,pow_one,mul_one,Int.cast_add,Int.cast_one,Int.cast_natCast]

theorem onePlusPrimeUnit_order (p : ℕ) (prime : p.Prime) (odd : p ≠ 2) (e : ℕ)
    (pos : 1 ≤ e) : orderOf (onePlusPrimeUnit p prime odd e pos) = p^(e-1) :=
  orderOfUnitNearOneByExactPower p prime 1 le_rfl (fun h => (odd h).elim) 1
    (primeDoesNotDivideIntegerOne p prime) e pos

private theorem primePowerUnitCard (p e : ℕ) (prime : p.Prime) (pos : 1 ≤ e) :
    Nat.card (ZMod (p^e))ˣ = (p-1)*p^(e-1) := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow prime (by omega),mul_comm]

-- units-mod-odd-prime-power.proof-coprime-orders
theorem oddPrimePowerGeneratorByCoprimeOrders (p : ℕ) (prime : p.Prime) (odd : p ≠ 2)
    (e : ℕ) (pos : 1 ≤ e) (g : (ZMod (p^e))ˣ)
    (primitive : orderOf (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0)) g) = p-1) :
    ∃ k ≤ e-1, orderOf g = (p-1)*p^k ∧ orderOf (g^(p^k)) = p-1 ∧
      orderOf (g^(p^k) * onePlusPrimeUnit p prime odd e pos) = Nat.card (ZMod (p^e))ˣ := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have divides := orderOf_map_dvd (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0))) g
  rw [primitive] at divides
  have maxD := orderOf_dvd_natCard g
  rw [primePowerUnitCard p e prime pos] at maxD
  obtain ⟨d,hd⟩ := divides
  rw [hd] at maxD
  have ppos : 0 < p-1 := by have := prime.two_le; omega
  have dd : d ∣ p^(e-1) := (Nat.mul_dvd_mul_iff_left ppos).mp maxD
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow prime).mp dd
  have powOrder : orderOf (g^(p^k)) = p-1 := by
    have d : p^k ∣ orderOf g := hd ▸ dvd_mul_left _ _
    have value := orderOf_pow_of_dvd (pow_ne_zero _ prime.ne_zero) d
    rw [hd,Nat.mul_div_cancel _ (pow_pos prime.pos _)] at value
    exact value
  refine ⟨k,hk,hd,powOrder,?_⟩
  have co : (orderOf (g^(p^k))).Coprime (orderOf (onePlusPrimeUnit p prime odd e pos)) := by
    rw [powOrder,onePlusPrimeUnit_order]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,Nat.coprime_self_sub_right prime.pos]
    exact Nat.coprime_one_right _
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime co,powOrder,onePlusPrimeUnit_order,
    primePowerUnitCard p e prime pos]

theorem oddPrimePowerCyclicByCoprimeOrders (p : ℕ) (prime : p.Prime) (odd : p ≠ 2)
    (e : ℕ) (pos : 1 ≤ e) : IsCyclic (ZMod (p^e))ˣ := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨c,hc⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime prime)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hc
  obtain ⟨g,gg⟩ := ZMod.unitsMap_surjective (dvd_pow_self p (by omega : e ≠ 0)) c
  obtain ⟨k,_,_,_,size⟩ := oddPrimePowerGeneratorByCoprimeOrders p prime odd e pos g ((congrArg orderOf gg).trans hc)
  exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨_,size⟩

end OddPrimePowers

end

section

open Finset
open scoped BigOperators

section PrimitiveLift

private theorem unitOfIntNonzeroModuloPrime (p : ℕ) (prime : p.Prime) (e : ℕ) (pos : 1 ≤ e)
    (c : ℤ) (nonzero : (c : ZMod p) ≠ 0) : IsUnit (c : ZMod (p^e)) := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let r : ZMod (p^e) := c
  have h : ¬ p ∣ r.val := by
    intro div
    apply nonzero
    let reduce : ZMod (p^e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) _
    have castId : ((r.val : ℕ) : ZMod p) = (c : ZMod p) := by
      calc
        ((r.val : ℕ) : ZMod p) = reduce (r.val : ZMod (p^e)) := (map_natCast reduce r.val).symm
        _ = reduce r := by rw [ZMod.natCast_zmod_val]
        _ = (c : ZMod p) := map_intCast reduce c
    rw [← castId]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr div
  rw [← show (r.val : ZMod (p^e)) = (c : ZMod (p^e)) from ZMod.natCast_zmod_val r]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow prime (by omega)).mpr h

private theorem reducedUnitRepresentedBySameInteger (p e : ℕ) (pos : 1 ≤ e)
    (g : (ZMod (p^e))ˣ) (z : (ZMod p)ˣ) (c : ℤ)
    (gVal : (g : ZMod (p^e)) = (c : ZMod (p^e))) (zVal : (z : ZMod p) = (c : ZMod p)) :
    ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0)) g = z := by
  apply Units.ext
  change ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (g : ZMod (p^e)) = _
  rw [gVal,map_intCast,zVal]

-- units-mod-odd-prime-power.proof-lift-a-generator, the same integer at every level.
theorem primitiveLiftByExactOrder (p : ℕ) (prime : p.Prime) (odd : p ≠ 2) (c : ℤ)
    (z : (ZMod p)ˣ) (primitive : orderOf z = p-1) (rep : (z : ZMod p) = (c : ZMod p))
    (notLiftTrivial : ((c : ZMod (p^2))^(p-1)) ≠ 1) (e : ℕ) (pos : 1 ≤ e) :
    ∃ g : (ZMod (p^e))ˣ, (g : ZMod (p^e)) = (c : ZMod (p^e)) ∧
      orderOf g = Nat.card (ZMod (p^e))ˣ := by
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have nz : (c : ZMod p) ≠ 0 := rep ▸ Units.ne_zero z
  let g := (unitOfIntNonzeroModuloPrime p prime e pos c nz).unit
  have vg : (g : ZMod (p^e)) = (c : ZMod (p^e)) := IsUnit.unit_spec _
  have red := reducedUnitRepresentedBySameInteger p e pos g z c vg rep
  have base : ((c : ZMod p)^(p-1)) = 1 := by
    rw [← rep, ← Units.val_pow_eq_pow_val,← primitive,pow_orderOf_eq_one,Units.val_one]
  rw [← Int.cast_pow,intCastEqualOneOfDifferenceDvd] at base
  obtain ⟨u,hu⟩ := base
  have expand : c^(p-1) = 1+(p : ℤ)*u := by omega
  have uNot : ¬ (p : ℤ) ∣ u := by
    rintro ⟨r,rfl⟩
    apply notLiftTrivial
    rw [← Int.cast_pow,intCastEqualOneOfDifferenceDvd,expand,add_sub_cancel_left,Nat.cast_pow,pow_two,← mul_assoc]
    exact dvd_mul_right _ _
  let special := nearOneUnit p prime 1 le_rfl (fun h => (odd h).elim) u uNot e pos
  have same : g^(p-1) = special := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,vg,← Int.cast_pow,expand,nearOneUnit_coe,pow_one]
  have ord := orderOfUnitNearOneByExactPower p prime 1 le_rfl (fun h => (odd h).elim) u uNot e pos
  have div := orderOf_map_dvd (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0))) g
  rw [red,primitive] at div
  have value := orderOf_pow_of_dvd (show p-1 ≠ 0 by have := prime.two_le; omega) div
  rw [same] at value
  have hMul := Nat.div_mul_cancel div
  refine ⟨g,vg,?_⟩
  rw [primePowerUnitCard p e prime pos,← hMul,← value,ord,mul_comm]

private theorem shiftOnePrimeBinomial (p : ℕ) (prime : p.Prime) (g : ℤ) :
    ((g : ZMod (p^2))+(p : ZMod (p^2)))^(p-1) =
      (g : ZMod (p^2))^(p-1) + ((p-1 : ℕ) : ZMod (p^2))*(g : ZMod (p^2))^(p-2)*p := by
  let P := (p : ZMod (p^2))
  let G := (g : ZMod (p^2))
  have square : P^2 = 0 := by
    change (p : ZMod (p^2))^2 = 0
    rw [← Nat.cast_pow,ZMod.natCast_self]
  let term (i : ℕ) := P^i*G^(p-1-i)*((p-1).choose i : ZMod (p^2))
  have zeroTerms (i : ℕ) (two : 2 ≤ i) : term i = 0 := by
    dsimp only [term]
    rw [show i = 2+(i-2) by omega,pow_add,square,zero_mul,zero_mul,zero_mul]
  have npos : 2 ≤ p := prime.two_le
  have expansion : (G+P)^(p-1) = ∑ i ∈ range ((p-1)+1), term i := by
    rw [add_comm,add_pow]
  have firstTwo :
      (∑ i ∈ range ((p-1)+1), term i) = term 0 + term 1 := by
    have inclusion : ({0,1} : Finset ℕ) ⊆ range ((p-1)+1) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> exact mem_range.mpr (by omega)
    rw [← Finset.sum_subset inclusion (fun i _ h => zeroTerms i (by
      simp only [mem_insert,mem_singleton,not_or] at h
      omega)),Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  rw [expansion,firstTwo]
  simp only [term,pow_zero,pow_one,Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,one_mul]
  rw [show p-1-1 = p-2 by omega]
  ring

theorem shiftingPrimitiveRootByPrimeRepairsLift (p : ℕ) (prime : p.Prime) (g : ℤ)
    (notDivides : ¬ (p : ℤ) ∣ g) (bad : (g : ZMod (p^2))^(p-1) = 1) :
    ((g+(p : ℤ) : ℤ) : ZMod (p^2))^(p-1) ≠ 1 := by
  intro candidate
  rw [Int.cast_add,Int.cast_natCast,shiftOnePrimeBinomial p prime g,bad] at candidate
  have expr : (((p-1 : ℕ) : ZMod (p^2))) = p-1 := by
    rw [Nat.cast_sub (show 1 ≤ p from by have := prime.two_le; omega),Nat.cast_one]
  rw [expr] at candidate
  have square : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have zero : (((p : ℤ)*g^(p-2) : ℤ) : ZMod (p^2)) = 0 := by
    push_cast
    calc
      (p : ZMod (p^2))*(g : ZMod (p^2))^(p-2) =
          (p : ZMod (p^2))^2*(g : ZMod (p^2))^(p-2) -
            ((1+((p : ZMod (p^2))-1)*(g : ZMod (p^2))^(p-2)*p)-1) := by ring
      _ = 0 := by rw [square,candidate]; simp
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  rw [Nat.cast_pow,pow_two] at div
  have cancel := (mul_dvd_mul_iff_left (by exact_mod_cast prime.ne_zero : (p : ℤ) ≠ 0)).mp div
  exact notDivides ((Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow cancel)

theorem oneOfTwoPrimitiveLiftsWorks (p : ℕ) (prime : p.Prime) (c : ℤ)
    (z : (ZMod p)ˣ) (repr : (z : ZMod p) = (c : ZMod p)) :
    ∃ g, (g = c ∨ g = c+p) ∧ (z : ZMod p) = (g : ZMod p) ∧
      (g : ZMod (p^2))^(p-1) ≠ 1 := by
  have : Fact p.Prime := ⟨prime⟩
  by_cases bad : (c : ZMod (p^2))^(p-1) = 1
  · have notDivides : ¬ (p : ℤ) ∣ c := by
      intro h
      exact Units.ne_zero z (repr.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h))
    refine ⟨c+p,Or.inr rfl,?_,shiftingPrimitiveRootByPrimeRepairsLift p prime c notDivides bad⟩
    rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero,repr]
  · exact ⟨c,Or.inl rfl,repr,bad⟩

theorem oddPrimePowerCyclicByLifting (p : ℕ) (prime : p.Prime) (odd : p ≠ 2)
    (e : ℕ) (pos : 1 ≤ e) : IsCyclic (ZMod (p^e))ˣ := by
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime prime)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hz
  obtain ⟨c,repr⟩ := ZMod.intCast_surjective (z : ZMod p)
  obtain ⟨g,_,newRepr,good⟩ := oneOfTwoPrimitiveLiftsWorks p prime c z repr.symm
  obtain ⟨G,_,ord⟩ := primitiveLiftByExactOrder p prime odd g z hz newRepr good e pos
  exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨G,ord⟩

end PrimitiveLift

end

section

open Subgroup

section PowersOfTwo

theorem orderOfFiveByExactPower (e : ℕ) (bound : 2 ≤ e) :
    orderOf (ZMod.unitFive : (ZMod (2^e))ˣ) = 2^(e-2) := by
  let x := nearOneUnit 2 Nat.prime_two 2 (by decide) (fun _ => le_rfl) 1 (by decide) e bound
  have eq : x = (ZMod.unitFive : (ZMod (2^e))ˣ) := by
    apply Units.ext
    dsimp only [x]
    rw [nearOneUnit_coe,ZMod.coe_unitFive]
    norm_num
  rw [← eq]
  exact orderOfUnitNearOneByExactPower 2 Nat.prime_two 2 (by decide) (fun _ => le_rfl) 1 (by decide) e bound

def signedFiveUnit (e : ℕ) (b : Bool) (k : ℕ) : (ZMod (2^e))ˣ :=
  (if b then -1 else 1) * ZMod.unitFive^k

private abbrev reduceSignedFiveToFour (e : ℕ) (h : 2 ≤ e) : (ZMod (2^e))ˣ →* (ZMod (2^2))ˣ :=
  ZMod.unitsMap (pow_dvd_pow 2 h)

theorem signedFiveReducesToSign (e : ℕ) (h : 2 ≤ e) (b : Bool) (k : ℕ) :
    reduceSignedFiveToFour e h (signedFiveUnit e b k) = if b then -1 else 1 := by
  unfold signedFiveUnit
  rw [map_mul,map_pow,ZMod.unitsMap_unitFive,ZMod.unitFive_eq_one le_rfl,one_pow,mul_one]
  cases b
  · exact map_one _
  · change ZMod.unitsMap (pow_dvd_pow 2 h) (-1 : (ZMod (2^e))ˣ) = -1
    rw [ZMod.unitsMap_def,Units.map_neg_one]

private theorem signedFiveEqualIffSamePair (e : ℕ) (h : 3 ≤ e) (a b : Bool)
    (i j : Fin (2^(e-2))) (equal : signedFiveUnit e a i = signedFiveUnit e b j) :
    a = b ∧ i = j := by
  have eq := congrArg (reduceSignedFiveToFour e (by omega)) equal
  rw [signedFiveReducesToSign,signedFiveReducesToSign] at eq
  have ab : a = b := by
    cases a <;> cases b <;> try rfl
    · exact (by decide : (1 : (ZMod (2^2))ˣ) ≠ -1) eq |>.elim
    · exact (by decide : (-1 : (ZMod (2^2))ˣ) ≠ 1) eq |>.elim
  subst b
  refine ⟨rfl,Fin.ext ?_⟩
  have powers := mul_left_cancel equal
  have p := pow_eq_pow_iff_modEq.mp powers
  rw [orderOfFiveByExactPower e (by omega),Nat.ModEq, Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at p
  exact p

-- units-mod-power-of-two.proof-split-off-minus-one
noncomputable def signedFiveEquivalenceByCounting (e : ℕ) (h : 3 ≤ e) :
    Bool × Fin (2^(e-2)) ≃ (ZMod (2^e))ˣ := by
  let F : Bool × Fin (2^(e-2)) → (ZMod (2^e))ˣ := fun z => signedFiveUnit e z.1 z.2
  have inj : Function.Injective F := fun _ _ he =>
    Prod.ext (signedFiveEqualIffSamePair e h _ _ _ _ he).1 (signedFiveEqualIffSamePair e h _ _ _ _ he).2
  have : NeZero (2^e : ℕ) := ⟨by positivity⟩
  have eqCard : Nat.card (Bool × Fin (2^(e-2))) = Nat.card (ZMod (2^e))ˣ := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
      Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega)]
    rw [show 2 - 1 = 1 by decide,mul_one, show e-1 = (e-2)+1 by omega,pow_succ']
  exact Equiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr ⟨inj,eqCard⟩)

theorem signedFiveUnique (e : ℕ) (h : 3 ≤ e) (u : (ZMod (2^e))ˣ) :
    ∃! z : Bool × Fin (2^(e-2)), signedFiveUnit e z.1 z.2 = u :=
  (signedFiveEquivalenceByCounting e h).bijective.existsUnique u

theorem unitsPowTwoExponentBySigns (e : ℕ) (h : 3 ≤ e) (u : (ZMod (2^e))ˣ) :
    u^(2^(e-2)) = 1 := by
  obtain ⟨⟨b,i⟩,rfl⟩ := (signedFiveEquivalenceByCounting e h).surjective u
  change signedFiveUnit e b i.val ^ (2^(e-2)) = 1
  have five : (ZMod.unitFive : (ZMod (2^e))ˣ)^(2^(e-2)) = 1 := by
    rw [← orderOfFiveByExactPower e (by omega),pow_orderOf_eq_one]
  have tail : ((ZMod.unitFive : (ZMod (2^e))ˣ)^i.val)^(2^(e-2)) = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,five,one_pow]
  rw [signedFiveUnit,mul_pow,tail,mul_one]
  cases b
  · exact one_pow _
  · change (-1 : (ZMod (2^e))ˣ)^(2^(e-2)) = 1
    rw [show e-2 = (e-3)+1 by omega,pow_succ',pow_mul,neg_one_sq,one_pow]

theorem fiveHalfPowerValue (e : ℕ) (h : 3 ≤ e) :
    (↑((ZMod.unitFive : (ZMod (2^e))ˣ)^(2^(e-3))) : ZMod (2^e)) = 1+(2 : ZMod (2^e))^(e-1) := by
  obtain ⟨u,hu,eq⟩ := powersNearOneByBinomialInduction 2 Nat.prime_two 2 (by decide)
    (fun _ => le_rfl) 1 (by decide) (e-3)
  norm_num only [pow_two,Int.reduceMul,mul_one,Int.reduceAdd] at eq
  have value : (5 : ℤ)^(2^(e-3)) = 1+(2 : ℤ)^(e-1)*u := by
    rw [show e-1 = 2+(e-3) by omega]
    exact eq
  rw [Units.val_pow_eq_pow_val,ZMod.coe_unitFive,← Int.cast_ofNat (R := ZMod (2^e)) 5,← Int.cast_pow,value]
  have even : Even (u-1) := by
    have odd : Odd u := Int.not_even_iff_odd.mp (fun h => hu (even_iff_two_dvd.mp h))
    obtain ⟨r,rr⟩ := odd
    exact ⟨r,by omega⟩
  obtain ⟨r,rr⟩ := even_iff_two_dvd.mp even
  have diff : ((2^e : ℕ) : ℤ) ∣ (1+(2 : ℤ)^(e-1)*u) - (1+(2 : ℤ)^(e-1)) := by
    refine ⟨r,?_⟩
    have modulus : ((2^e : ℕ) : ℤ) = (2 : ℤ)^(e-1)*2 := by
      rw [← pow_succ, show e-1+1 = e by omega, Nat.cast_pow]
      rfl
    rw [modulus]
    calc
      (1+(2 : ℤ)^(e-1)*u)-(1+(2 : ℤ)^(e-1)) = (2 : ℤ)^(e-1)*(u-1) := by ring
      _ = _ := by rw [rr]; ring
  have equal := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr diff
  simpa only [Int.cast_add,Int.cast_one,Int.cast_pow,Int.cast_ofNat] using equal.symm

end PowersOfTwo

end

section

section SquareRootsOfOne

private theorem signedFiveSquareIff (e : ℕ) (h : 3 ≤ e) (b : Bool) (i : Fin (2^(e-2))) :
    signedFiveUnit e b i.val ^ 2 = 1 ↔ i.val = 0 ∨ i.val = 2^(e-3) := by
  have sign : (if b then -1 else (1 : (ZMod (2^e))ˣ))^2 = 1 := by cases b <;> simp
  have doubling : (2 : ℕ)^(e-2) = 2*2^(e-3) := by
    rw [show e-2 = (e-3)+1 by omega,pow_succ']
  rw [signedFiveUnit,mul_pow,sign,one_mul,← pow_mul,← orderOf_dvd_iff_pow_eq_one,
    orderOfFiveByExactPower e (by omega)]
  have reductions (k : ℕ) : (2 : ℕ)^(e-2) ∣ k*2 ↔ (2 : ℕ)^(e-3) ∣ k := by
    rw [doubling,Nat.mul_comm k 2,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  rw [reductions]
  constructor
  · intro div
    obtain ⟨k,hk⟩ := div
    have low : (2 : ℕ)^(e-3)*k < (2 : ℕ)^(e-3)*2 := by
      calc
        (2 : ℕ)^(e-3)*k = i.val := hk.symm
        _ < 2^(e-2) := i.isLt
        _ = _ := doubling.trans (Nat.mul_comm _ _)
    have adjusted : k * (2 : ℕ)^(e-3) < 2 * 2^(e-3) := by
      rw [Nat.mul_comm k _,Nat.mul_comm 2 _]
      exact low
    have kk : k < 2 := (Nat.mul_lt_mul_right (by positivity : 0 < (2:ℕ)^(e-3))).mp adjusted
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl|rfl
    · exact Or.inl (by simpa only [mul_zero] using hk)
    · exact Or.inr (by simpa only [mul_one] using hk)
  · rintro (zero|half)
    · rw [zero]; exact dvd_zero _
    · rw [half]

private theorem signedFiveHalfNegativeValue (e : ℕ) (h : 3 ≤ e) :
    (↑(-(ZMod.unitFive : (ZMod (2^e))ˣ)^(2^(e-3))) : ZMod (2^e)) =
      (2 : ZMod (2^e))^(e-1)-1 := by
  have dbl : 2*(2 : ZMod (2^e))^(e-1) = 0 := by
    calc
      2*(2 : ZMod (2^e))^(e-1) = (2 : ZMod (2^e))^((e-1)+1) := (pow_succ' _ _).symm
      _ = (2 : ZMod (2^e))^e := by rw [show e-1+1 = e by omega]
      _ = 0 := by exact (Nat.cast_pow (α := ZMod (2^e)) 2 e).symm.trans (ZMod.natCast_self _)
  rw [Units.val_neg,fiveHalfPowerValue e h]
  calc
    -(1+(2 : ZMod (2^e))^(e-1)) = (2 : ZMod (2^e))^(e-1)-1 - 2*2^(e-1) := by ring
    _ = _ := by rw [dbl,sub_zero]

theorem squareRootsOfOneModuloTwoPowerBySignedFive (e : ℕ) (h : 3 ≤ e) (x : ZMod (2^e)) :
    x^2 = 1 ↔ x = 1 ∨ x = -1 ∨ x = 1+2^(e-1) ∨ x = 2^(e-1)-1 := by
  constructor
  · intro square
    have unit : IsUnit x := IsUnit.of_mul_eq_one x (by rwa [← pow_two])
    obtain ⟨⟨b,i⟩,eq⟩ := (signedFiveEquivalenceByCounting e h).surjective unit.unit
    change signedFiveUnit e b i.val = unit.unit at eq
    have unitSq : signedFiveUnit e b i.val ^ 2 = 1 := by
      apply Units.ext
      rw [eq,Units.val_pow_eq_pow_val,unit.unit_spec,Units.val_one,square]
    have eqVal : (↑(signedFiveUnit e b i.val) : ZMod (2^e)) = x :=
      (congrArg (fun u : (ZMod (2^e))ˣ => (u : ZMod (2^e))) eq).trans unit.unit_spec
    rcases (signedFiveSquareIff e h b i).mp unitSq with zero|half
    · rw [zero] at eqVal
      cases b
      · exact Or.inl (eqVal.symm.trans (by simp [signedFiveUnit]))
      · exact Or.inr (Or.inl (eqVal.symm.trans (by simp [signedFiveUnit])))
    · rw [half] at eqVal
      cases b
      · exact Or.inr (Or.inr (Or.inl (eqVal.symm.trans (by simpa [signedFiveUnit] using fiveHalfPowerValue e h))))
      · exact Or.inr (Or.inr (Or.inr (eqVal.symm.trans (by simpa [signedFiveUnit] using signedFiveHalfNegativeValue e h))))
  · intro hx
    have factor : (2 : ℕ)^(e-3) < 2^(e-2) := by
      rw [show e-2 = (e-3)+1 by omega,pow_succ']
      have pos : 0 < (2 : ℕ)^(e-3) := pow_pos (by decide) _
      omega
    let i : Fin (2^(e-2)) := ⟨2^(e-3),factor⟩
    have both (b : Bool) : (↑(signedFiveUnit e b i) : ZMod (2^e))^2 = 1 := by
      have uSq := (signedFiveSquareIff e h b i).mpr (Or.inr rfl)
      exact congrArg (fun u : (ZMod (2^e))ˣ => (u : ZMod (2^e))) uSq
    rcases hx with rfl|rfl|rfl|rfl
    · exact one_pow _
    · rw [neg_one_sq]
    · have value : (↑(signedFiveUnit e false i) : ZMod (2^e)) = 1+(2 : ZMod (2^e))^(e-1) := by
        simpa [signedFiveUnit,i] using fiveHalfPowerValue e h
      rw [← value]; exact both false
    · have value : (↑(signedFiveUnit e true i) : ZMod (2^e)) = (2 : ZMod (2^e))^(e-1)-1 := by
        simpa [signedFiveUnit,i] using signedFiveHalfNegativeValue e h
      rw [← value]; exact both true

theorem signedFiveHasTwoDistinctInvolutions (e : ℕ) (h : 3 ≤ e) :
    ∃ a b : (ZMod (2^e))ˣ, a ≠ b ∧ orderOf a = 2 ∧ orderOf b = 2 := by
  have factor : (2 : ℕ)^(e-3) < 2^(e-2) := by
    rw [show e-2 = (e-3)+1 by omega,pow_succ']
    have pos : 0 < (2 : ℕ)^(e-3) := pow_pos (by decide) _
    omega
  let i : Fin (2^(e-2)) := ⟨2^(e-3),factor⟩
  let j : Fin (2^(e-2)) := ⟨0,by positivity⟩
  let a := signedFiveUnit e true j
  let b := signedFiveUnit e false i
  have different : a ≠ b := by
    intro he
    exact (by decide : true ≠ false) (signedFiveEqualIffSamePair e h _ _ j i he).1
  have one : signedFiveUnit e false j = 1 := by simp [signedFiveUnit,j]
  have an : a ≠ 1 := fun he => (by decide : true ≠ false)
    (signedFiveEqualIffSamePair e h _ _ j j (he.trans one.symm)).1
  have bn : b ≠ 1 := by
    intro he
    have same := (signedFiveEqualIffSamePair e h _ _ i j (he.trans one.symm)).2
    have hj : i.val ≠ j.val := by change (2 : ℕ)^(e-3) ≠ 0; positivity
    exact hj (congrArg Fin.val same)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨a,b,different,
    orderOf_eq_prime ((signedFiveSquareIff e h true j).mpr (Or.inl rfl)) an,
    orderOf_eq_prime ((signedFiveSquareIff e h false i).mpr (Or.inr rfl)) bn⟩

end SquareRootsOfOne

end

section

open Subgroup

section TwoPowerOther

theorem minusOneUnitOrderForModulus (n : ℕ) (large : 2 < n) :
    orderOf (-1 : (ZMod n)ˣ) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime (neg_one_sq)
  intro eq
  have eqVal : (-1 : ZMod n) = 1 :=
    congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) eq
  rcases ZMod.neg_one_eq_one_iff.mp eqVal with small|small <;> omega

theorem twoPowerSignAndFiveComplements (e : ℕ) (h : 3 ≤ e) :
    (zpowers (-1 : (ZMod (2^e))ˣ)).IsComplement' (zpowers (ZMod.unitFive : (ZMod (2^e))ˣ)) := by
  have : NeZero (2^e : ℕ) := ⟨by positivity⟩
  have more : 2 < (2 : ℕ)^e := by
    have low : (2 : ℕ)^3 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  apply Subgroup.isComplement'_of_card_mul_and_disjoint
  · rw [Nat.card_zpowers,Nat.card_zpowers,minusOneUnitOrderForModulus _ more,orderOfFiveByExactPower e (by omega),
      Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega),
      show 2-1 = 1 by decide,mul_one,show e-1=(e-2)+1 by omega,pow_succ']
  · apply Subgroup.disjoint_def.mpr
    rintro u ⟨z,rfl⟩ ⟨k,eq⟩
    have red := congrArg (reduceSignedFiveToFour e (by omega)) eq
    have minus : reduceSignedFiveToFour e (by omega) (-1) = -1 := by
      change ZMod.unitsMap (pow_dvd_pow 2 (by omega : 2 ≤ e)) (-1) = -1
      rw [ZMod.unitsMap_def,Units.map_neg_one]
    rw [map_zpow,map_zpow,minus,ZMod.unitsMap_unitFive,ZMod.unitFive_eq_one le_rfl,one_zpow] at red
    have d := orderOf_dvd_iff_zpow_eq_one.mpr red.symm
    rw [minusOneUnitOrderForModulus _ (by decide)] at d
    apply orderOf_dvd_iff_zpow_eq_one.mp
    rwa [minusOneUnitOrderForModulus _ more]

noncomputable def unitsTwoPowerProductBySignedFive (e : ℕ) (h : 3 ≤ e) :
    zpowers (-1 : (ZMod (2^e))ˣ) × zpowers (ZMod.unitFive : (ZMod (2^e))ˣ) ≃* (ZMod (2^e))ˣ := by
  let f : zpowers (-1 : (ZMod (2^e))ˣ) × zpowers (ZMod.unitFive : (ZMod (2^e))ˣ) →* (ZMod (2^e))ˣ :=
    { toFun := fun x => x.1.val*x.2.val
      map_one' := one_mul 1
      map_mul' := fun x y => by
        change (x.1.val*y.1.val)*(x.2.val*y.2.val) = (x.1.val*x.2.val)*(y.1.val*y.2.val)
        ac_rfl }
  exact MulEquiv.ofBijective f (twoPowerSignAndFiveComplements e h)

-- units-mod-power-of-two.proof-repeated-squaring
theorem repeatedSquaringOfOddInt (u : ℤ) (odd : Odd u) (k : ℕ) :
    ∃ x : ℤ, u^(2^(k+1)) = 1+(2 : ℤ)^(k+3)*x := by
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := odd
    obtain ⟨x,hx⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self a)
    refine ⟨x,?_⟩
    norm_num only [zero_add,pow_one,show (2 : ℕ)^1 = 2 by decide]
    calc
      u^2 = 1+4*(a*(a+1)) := by rw [ha]; ring
      _ = _ := by rw [hx]; norm_num; ring
  | succ k ih =>
    obtain ⟨x,eq⟩ := ih
    refine ⟨x+(2 : ℤ)^(k+2)*x^2,?_⟩
    rw [show k+1+1 = (k+1)+1 by rfl,pow_succ (2 : ℕ) (k+1),pow_mul,eq]
    rw [show k+1+3 = (k+3)+1 by omega,pow_succ (2 : ℤ) (k+3)]
    have exp : (k+3)+(k+3) = (k+3)+1+(k+2) := by omega
    have power : ((2 : ℤ)^(k+3))^2 = (2 : ℤ)^(k+3)*2*(2 : ℤ)^(k+2) := by
      rw [pow_two,← pow_add, exp]
      rw [pow_add,pow_succ]
    linear_combination x^2 * power

theorem unitsPowTwoExponentByRepeatedSquaring (e : ℕ) (h : 3 ≤ e) (u : (ZMod (2^e))ˣ) :
    u^(2^(e-2)) = 1 := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (u : ZMod (2^e))
  have odd : Odd a := by
    apply Int.not_even_iff_odd.mp
    intro even
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr (even_iff_two_dvd.mp even)
    let f : ZMod (2^e) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) _
    have eq : f (u : ZMod (2^e)) = 0 := by rw [← ha,map_intCast,z]
    exact (u.isUnit.map f).ne_zero eq
  obtain ⟨x,eq⟩ := repeatedSquaringOfOddInt a odd (e-3)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,← ha,Units.val_one,← Int.cast_pow,intCastEqualOneOfDifferenceDvd,
    show e-2 = (e-3)+1 by omega,eq,show e-3+3 = e by omega,add_sub_cancel_left,Nat.cast_pow]
  exact dvd_mul_right _ _

theorem twoPowerNoncyclicByRepeatedSquaring (e : ℕ) (h : 3 ≤ e) :
    ¬ IsCyclic (ZMod (2^e))ˣ := by
  have : NeZero (2^e : ℕ) := ⟨by positivity⟩
  intro cy
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cy
  have d := orderOf_dvd_iff_pow_eq_one.mpr (unitsPowTwoExponentByRepeatedSquaring e h g)
  rw [hg,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega),
    show 2-1 = 1 by decide,mul_one,show e-1=(e-2)+1 by omega,pow_succ'] at d
  have pos : 0 < (2 : ℕ)^(e-2) := by positivity
  have impossible := Nat.le_of_dvd pos d
  omega

end TwoPowerOther

end

section

open Subgroup

section CyclicUnitsClassification

abbrev admissiblePrimitiveRootModulus (n : ℕ) :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ a ∧ (n = p^a ∨ n = 2*p^a)

private noncomputable def unitsBinaryCRT {m n : ℕ} (co : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder co).toMulEquiv).trans MulEquiv.prodUnits

private theorem unitsCyclicOfAdmissible (n : ℕ) (h : admissiblePrimitiveRootModulus n) :
    IsCyclic (ZMod n)ˣ := by
  rcases h with rfl|rfl|rfl|⟨p,a,hp,odd,ha,rfl|rfl⟩
  · exact ZMod.isCyclic_units_one
  · exact ZMod.isCyclic_units_two
  · exact ZMod.isCyclic_units_four
  · exact oddPrimePowerCyclicByCoprimeOrders p hp (by rintro rfl; exact (by decide : ¬ Odd 2) odd) a ha
  · have : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let e := unitsBinaryCRT (Nat.coprime_two_left.mpr (odd.pow (n := a)))
    apply e.isCyclic.mpr
    rw [Group.isCyclic_prod_iff]
    have cardTwo : Nat.card (ZMod 2)ˣ = 1 := by rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide
    refine ⟨ZMod.isCyclic_units_two,
      oddPrimePowerCyclicByCoprimeOrders p hp (by rintro rfl; exact (by decide : ¬ Odd 2) odd) a ha,?_⟩
    rw [cardTwo]
    exact Nat.coprime_one_left _

private theorem twoInvolutionsBlockCyclic {G : Type*} [Group G] (x y : G) (ne : x ≠ y)
    (hx : orderOf x = 2) (hy : orderOf y = 2) : ¬ IsCyclic G := by
  intro inst
  let := inst
  have xSq : x^(2:ℤ) = 1 := (zpow_natCast x 2).trans (by rw [← hx,pow_orderOf_eq_one])
  let : Finite (zpowers x) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers,hx]; decide)
  let : Finite (zpowers y) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers,hy]; decide)
  have equal : zpowers x = zpowers y := IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers,Nat.card_zpowers,hx,hy])
  obtain ⟨k,atPow⟩ := mem_zpowers_iff.mp
    (show y ∈ zpowers x from equal.symm ▸ mem_zpowers y)
  have parity := Int.even_or_odd k
  rcases parity with ⟨m,hm⟩|⟨m,hm⟩
  · have one : y = 1 := by rw [← atPow,hm,← two_mul,zpow_mul,xSq,one_zpow]
    rw [one,orderOf_one] at hy
    contradiction
  · have same : y = x := by rw [← atPow,hm,zpow_add,zpow_mul,xSq,one_zpow,zpow_one,one_mul]
    exact ne same.symm

private theorem noncyclicTwoCoprimeFactorsByInvolutions (m n : ℕ)
    (hm : 2 < m) (hn : 2 < n) (co : m.Coprime n) :
    ¬ IsCyclic (ZMod (m*n))ˣ := by
  rw [(unitsBinaryCRT co).isCyclic]
  let a : (ZMod m)ˣ × (ZMod n)ˣ := (-1,1)
  let b : (ZMod m)ˣ × (ZMod n)ˣ := (1,-1)
  have ne : a ≠ b := by
    intro eq
    have fst : (-1 : (ZMod m)ˣ) = 1 := congrArg Prod.fst eq
    have order := minusOneUnitOrderForModulus m hm
    rw [fst,orderOf_one] at order
    contradiction
  apply twoInvolutionsBlockCyclic a b ne
  · change orderOf ((-1 : (ZMod m)ˣ),(1 : (ZMod n)ˣ)) = 2
    rw [Prod.orderOf_mk,minusOneUnitOrderForModulus m hm,orderOf_one,Nat.lcm_one_right]
  · change orderOf ((1 : (ZMod m)ˣ),(-1 : (ZMod n)ˣ)) = 2
    rw [Prod.orderOf_mk,minusOneUnitOrderForModulus n hn,orderOf_one,Nat.lcm_one_left]

private theorem noncyclicTwoCoprimeFactorsByOrders (m n : ℕ)
    (hm : 2 < m) (hn : 2 < n) (co : m.Coprime n) :
    ¬ IsCyclic (ZMod (m*n))ˣ := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [(unitsBinaryCRT co).isCyclic,Group.isCyclic_prod_iff]
  rintro ⟨_,_,cop⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient] at cop
  have d₁ : 2 ∣ m.totient := (Nat.totient_even hm).two_dvd
  have d₂ : 2 ∣ n.totient := (Nat.totient_even hn).two_dvd
  have no : 2 ∣ 1 := cop ▸ Nat.dvd_gcd d₁ d₂
  exact (by decide : ¬ 2 ∣ 1) no

private theorem classifiesByCoprimeFactorObstructions
    (badPair : ∀ (m n : ℕ), 2 < m → 2 < n → m.Coprime n → ¬ IsCyclic (ZMod (m*n))ˣ)
    (badTwo : ∀ e : ℕ, 3 ≤ e → ¬ IsCyclic (ZMod (2^e))ˣ)
    (n : ℕ) (pos : 0 < n) (cyclic : IsCyclic (ZMod n)ˣ) : admissiblePrimitiveRootModulus n := by
  have : NeZero n := ⟨pos.ne'⟩
  let := cyclic
  let e := n.factorization 2
  let m := n / 2^e
  have fac : 2^e*m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have eSmall : e ≤ 2 := by
    by_contra ht
    have onto := ZMod.unitsMap_surjective (Nat.ordProj_dvd n 2)
    exact badTwo e (by omega) (isCyclic_of_surjective (ZMod.unitsMap _) onto)
  by_cases small : m = 1
  · have opts : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rw [small,mul_one] at fac
    rcases opts with h|h|h
    · exact Or.inl (fac.symm.trans (by rw [h]; decide))
    · exact Or.inr (Or.inl (fac.symm.trans (by rw [h]; decide)))
    · exact Or.inr (Or.inr (Or.inl (fac.symm.trans (by rw [h]; decide))))
  have mPos : 0 < m := Nat.ordCompl_pos 2 pos.ne'
  have mOdd : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two pos.ne')
  have mBig : 2 < m := by
    by_contra no
    have one : m = 1 := by obtain ⟨k,hk⟩ := mOdd; omega
    exact small one
  have eTiny : e ≤ 1 := by
    by_contra ht
    have eTwo : e = 2 := by omega
    have co : Nat.Coprime 4 m := (Nat.coprime_ordCompl Nat.prime_two pos.ne').pow_left 2
    have equal : 4*m = n := by rw [eTwo] at fac; exact fac
    exact badPair 4 m (by decide) mBig co (equal.symm ▸ cyclic)
  obtain ⟨p,hp,pDvd⟩ := Nat.exists_prime_and_dvd small
  have pOdd : Odd p := mOdd.of_dvd_nat pDvd
  let a := m.factorization p
  let q := p^a
  let r := m / q
  have facM : q*r = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have aPos : 1 ≤ a := hp.factorization_pos_of_dvd mPos.ne' pDvd
  have rOne : r = 1 := by
    by_contra neq
    have qBig : 2 < q := by
      have pBig : 2 < p := by have := hp.two_le; obtain ⟨k,hk⟩ := pOdd; omega
      exact pBig.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos aPos)
    have rPos : 0 < r := Nat.ordCompl_pos p mPos.ne'
    have rOdd : Odd r := mOdd.of_dvd_nat (Nat.ordCompl_dvd m p)
    have rBig : 2 < r := by obtain ⟨k,hk⟩ := rOdd; omega
    have co : q.Coprime r := (Nat.coprime_ordCompl hp mPos.ne').pow_left a
    have cycM : IsCyclic (ZMod m)ˣ :=
      isCyclic_of_surjective (ZMod.unitsMap (Nat.ordCompl_dvd n 2)) (ZMod.unitsMap_surjective _)
    exact badPair q r qBig rBig co (facM.symm ▸ cycM)
  rw [rOne,mul_one] at facM
  refine Or.inr (Or.inr (Or.inr ⟨p,a,hp,pOdd,aPos,?_⟩))
  have choices : e = 0 ∨ e = 1 := by omega
  rcases choices with h|h
  · exact Or.inl (fac.symm.trans (by rw [h,pow_zero,one_mul,← facM]))
  · exact Or.inr (fac.symm.trans (by rw [h,pow_one,← facM]))

-- cyclic-unit-groups.proof-count-involutions
theorem cyclicUnitsCriterionByInvolutions (n : ℕ) (pos : 0 < n) :
    IsCyclic (ZMod n)ˣ ↔ admissiblePrimitiveRootModulus n :=
  ⟨classifiesByCoprimeFactorObstructions noncyclicTwoCoprimeFactorsByInvolutions
     (fun e h => by
       obtain ⟨a,b,ne,ha,hb⟩ := signedFiveHasTwoDistinctInvolutions e h
       exact twoInvolutionsBlockCyclic a b ne ha hb) n pos,unitsCyclicOfAdmissible n⟩

-- cyclic-unit-groups.proof-coprime-cyclic-factors
theorem cyclicUnitsCriterionByOrders (n : ℕ) (pos : 0 < n) :
    IsCyclic (ZMod n)ˣ ↔ admissiblePrimitiveRootModulus n :=
  ⟨classifiesByCoprimeFactorObstructions noncyclicTwoCoprimeFactorsByOrders
    twoPowerNoncyclicByRepeatedSquaring n pos,unitsCyclicOfAdmissible n⟩

end CyclicUnitsClassification

end

section

open Subgroup
open scoped BigOperators

section CyclicAndCRTConclusions

variable {G : Type*} [CommGroup G]

theorem generatorImageExponentsCompose (a : G) (f g : MulAut G) (k l : ℤ)
    (fk : f a = a^k) (gl : g a = a^l) :
    (f*g) a = a^(k*l) := by
  change f (g a) = _
  rw [gl,map_zpow,fk,← zpow_mul]

theorem abelianAutomorphismGroupOfCyclic (a : G) (gen : zpowers a = ⊤) :
    ∀ f g : MulAut G, f*g = g*f := by
  intro f g
  obtain ⟨k,_,fk⟩ := cyclicEndomorphismsArePowerMaps a gen f.toMonoidHom
  obtain ⟨l,_,gl⟩ := cyclicEndomorphismsArePowerMaps a gen g.toMonoidHom
  have comp : ((f*g).toMonoidHom) = (f.toMonoidHom).comp (g.toMonoidHom) := rfl
  have comp' : ((g*f).toMonoidHom) = (g.toMonoidHom).comp (f.toMonoidHom) := rfl
  apply MulEquiv.ext
  intro x
  have he : (f*g).toMonoidHom = (g*f).toMonoidHom := by
    rw [comp,comp',fk,gl,cyclicPowerHom_comp,cyclicPowerHom_comp,mul_comm]
  exact congrArg (fun h : G →* G => h x) he

private def cyclicInverseSign (G : Type*) [CommGroup G] : MulAut G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev,mul_comm]

theorem infiniteCyclicExactlyTwoAutomorphisms (a : G) (gen : zpowers a = ⊤) (infinite : orderOf a = 0) :
    Nat.card (MulAut G) = 2 := by
  let signs (b : Bool) : MulAut G := if b then cyclicInverseSign G else 1
  have unequal : (1 : MulAut G) ≠ cyclicInverseSign G := by
    intro same
    have e : a^((1 : ℤ)) = a^((-1 : ℤ)) := by
      rw [zpow_one,zpow_neg_one]
      exact congrArg (fun f : MulAut G => f a) same
    have eq := zpow_eq_zpow_iff_modEq.mp e
    rw [infinite,Nat.cast_zero,Int.modEq_zero_iff] at eq
    exact (by decide : (1 : ℤ) ≠ -1) eq
  have bij : Function.Bijective signs := by
    constructor
    · intro a b eq
      cases a <;> cases b <;> try rfl
      · exact (unequal eq).elim
      · exact (unequal eq.symm).elim
    · intro f
      rcases infiniteCyclicAutomorphismsAreSigns a gen infinite f with pos|neg
      · refine ⟨false,MulEquiv.ext fun x => ?_⟩
        have atX : f x = x^((1 : ℤ)) := congrArg (fun h : G →* G => h x) pos
        exact ((atX.trans (zpow_one x))).symm
      · refine ⟨true,MulEquiv.ext fun x => ?_⟩
        have atX : f x = x^((-1 : ℤ)) := congrArg (fun h : G →* G => h x) neg
        exact ((atX.trans (zpow_neg_one x))).symm
  rw [← Nat.card_congr (Equiv.ofBijective signs bij),Nat.card_eq_fintype_card,Fintype.card_bool]

theorem totientOfProductByUnitsCRT {ι : Type*} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (cop : Pairwise fun i j => (m i).Coprime (m j)) :
    (cyclicModulusProduct m).totient = ∏ i, (m i).totient := by
  classical
  have : NeZero (cyclicModulusProduct m) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (m i)⟩
  have size := Nat.card_congr (unitsCRTByCounting m cop).toEquiv
  simp only [Nat.card_eq_fintype_card,Fintype.card_pi,ZMod.card_units_eq_totient] at size
  exact size

noncomputable def unitGroupTwoPowerCyclicFactors (e : ℕ) (large : 3 ≤ e) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod (2^(e-2))) ≃* (ZMod (2^e))ˣ := by
  have bound : 2 < (2 : ℕ)^e := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) large
    omega
  let x : (ZMod (2^e))ˣ := -1
  let y : (ZMod (2^e))ˣ := ZMod.unitFive
  let first := zmodCyclicMulEquiv (G := zpowers x) inferInstance
  let second := zmodCyclicMulEquiv (G := zpowers y) inferInstance
  have cx : Nat.card (zpowers x) = 2 := (Nat.card_zpowers x).trans (minusOneUnitOrderForModulus _ bound)
  have cy : Nat.card (zpowers y) = 2^(e-2) :=
    (Nat.card_zpowers y).trans (orderOfFiveByExactPower e (by omega))
  let p : Multiplicative (ZMod 2) ≃* zpowers x := Eq.mp (congrArg (fun n => Multiplicative (ZMod n) ≃* zpowers x) cx) first
  let q : Multiplicative (ZMod (2^(e-2))) ≃* zpowers y := Eq.mp (congrArg (fun n => Multiplicative (ZMod n) ≃* zpowers y) cy) second
  exact (p.prodCongr q).trans (unitsTwoPowerProductBySignedFive e large)

end CyclicAndCRTConclusions

end

section

section SmallUnitsTable

open Finset Subgroup

abbrev NamedUnitGroup (n : ℕ) := (ZMod n)ˣ
private abbrev NCyclic (n : ℕ) := Multiplicative (ZMod n)
private def ncUnit (n a : ℕ) (coprime : Nat.Coprime a n) : NamedUnitGroup n :=
  ZMod.unitOfCoprime a coprime

private theorem ncUnitCoprime {n : ℕ} [NeZero n] (u : NamedUnitGroup n) :
    Nat.Coprime (u.val.val) n := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [ZMod.natCast_zmod_val]
  exact u.isUnit

private theorem ncPowerPeriodic {G : Type*} [Group G] {m : ℕ} (u : G) (period : u^m = 1) (k : ℕ) :
    u^(k % m) = u^k := by
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, period, one_pow, mul_one]

private def ncCyclicPowers {G : Type*} [Group G] (m : ℕ) [NeZero m]
    (u : G) (period : u^m = 1) : NCyclic m →* G where
  toFun x := u^x.toAdd.val
  map_one' := by
    change u^(0 : ZMod m).val = 1
    rw [ZMod.val_zero,pow_zero]
  map_mul' x y := by
    change u^(x.toAdd+y.toAdd).val = u^x.toAdd.val * u^y.toAdd.val
    rw [ZMod.val_add, ncPowerPeriodic _ period, pow_add]

private def ncPairedPowers (n m l : ℕ) [NeZero m] [NeZero l] (x y : NamedUnitGroup n)
    (perX : x^m = 1) (perY : y^l = 1) : NCyclic m × NCyclic l →* NamedUnitGroup n where
  toFun z := x^z.1.toAdd.val * y^z.2.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    change (ncCyclicPowers m x perX (a.1*b.1)) * (ncCyclicPowers l y perY (a.2*b.2)) =
      (ncCyclicPowers m x perX a.1 * ncCyclicPowers l y perY a.2) *
      (ncCyclicPowers m x perX b.1 * ncCyclicPowers l y perY b.2)
    rw [map_mul,map_mul]
    ac_rfl

structure NamedCyclicUnitRow (n m g : ℕ) : Prop where
  count : Nat.card (NamedUnitGroup n) = m
  isomorphism : Nonempty (NCyclic m ≃* NamedUnitGroup n)
  least : ∀ a : Fin g, a.val ≠ 0 → Nat.Coprime a.val n →
    ∃ z : ZMod n, Nat.Coprime z.val n ∧ ∀ j : Fin m, (a.val : ZMod n)^j.val ≠ z

private theorem ncBuildCyclicRow (n m g : ℕ) [NeZero n] [NeZero m]
    (isUnit : Nat.Coprime g n) (period : (g : ZMod n)^m = 1)
    (onto : ∀ z : ZMod n, Nat.Coprime z.val n → ∃ j : Fin m, (g : ZMod n)^j.val = z)
    (inj : ∀ i j : Fin m, (g : ZMod n)^i.val = (g : ZMod n)^j.val → i = j)
    (least : ∀ a : Fin g, a.val ≠ 0 → Nat.Coprime a.val n →
      ∃ z : ZMod n, Nat.Coprime z.val n ∧ ∀ j : Fin m, (a.val : ZMod n)^j.val ≠ z) :
    NamedCyclicUnitRow n m g := by
  let u := ncUnit n g isUnit
  have up : u^m = 1 := Units.ext period
  let power := ncCyclicPowers m u up
  have injective : Function.Injective power := by
    intro x y he
    have pe : (g : ZMod n)^x.toAdd.val = (g : ZMod n)^y.toAdd.val :=
      congrArg (fun z : NamedUnitGroup n => z.val) he
    have eq := congrArg Fin.val (inj ⟨x.toAdd.val,x.toAdd.val_lt⟩ ⟨y.toAdd.val,y.toAdd.val_lt⟩ pe)
    exact ZMod.val_injective m eq
  have surjective : Function.Surjective power := by
    intro z
    obtain ⟨j,eq⟩ := onto z.val (ncUnitCoprime z)
    refine ⟨Multiplicative.ofAdd (j.val : ZMod m), Units.ext ?_⟩
    change (g : ZMod n)^(j.val : ZMod m).val = _
    rw [ZMod.val_natCast_of_lt j.isLt]
    exact eq
  let e := MulEquiv.ofBijective power ⟨injective,surjective⟩
  exact ⟨(Nat.card_congr e.toEquiv).symm.trans (Nat.card_zmod m), ⟨e⟩, least⟩

structure NamedPairedUnitRow (n m l x y : ℕ) : Prop where
  count : Nat.card (NamedUnitGroup n) = m*l
  isomorphism : Nonempty (NCyclic m × NCyclic l ≃* NamedUnitGroup n)

private theorem ncBuildPairedRow (n m l x y : ℕ) [NeZero n] [NeZero m] [NeZero l]
    (cx : Nat.Coprime x n) (cy : Nat.Coprime y n)
    (perX : (x : ZMod n)^m = 1) (perY : (y : ZMod n)^l = 1)
    (onto : ∀ z : ZMod n, Nat.Coprime z.val n →
      ∃ j : Fin m, ∃ k : Fin l, (x : ZMod n)^j.val * (y : ZMod n)^k.val = z)
    (inj : ∀ a b : Fin m × Fin l,
      (x : ZMod n)^a.1.val * (y : ZMod n)^a.2.val =
        (x : ZMod n)^b.1.val * (y : ZMod n)^b.2.val → a = b) :
    NamedPairedUnitRow n m l x y := by
  let f := ncPairedPowers n m l (ncUnit n x cx) (ncUnit n y cy) (Units.ext perX) (Units.ext perY)
  have injective : Function.Injective f := by
    intro a b he
    have raw := congrArg (fun z : NamedUnitGroup n => z.val) he
    let i : Fin m × Fin l := (⟨a.1.toAdd.val,a.1.toAdd.val_lt⟩,⟨a.2.toAdd.val,a.2.toAdd.val_lt⟩)
    let j : Fin m × Fin l := (⟨b.1.toAdd.val,b.1.toAdd.val_lt⟩,⟨b.2.toAdd.val,b.2.toAdd.val_lt⟩)
    have agree := inj i j raw
    exact Prod.ext (ZMod.val_injective m (congrArg (fun z => z.1.val) agree))
      (ZMod.val_injective l (congrArg (fun z => z.2.val) agree))
  have surjective : Function.Surjective f := by
    intro z
    obtain ⟨j,k,eq⟩ := onto z.val (ncUnitCoprime z)
    refine ⟨(Multiplicative.ofAdd (j.val : ZMod m), Multiplicative.ofAdd (k.val : ZMod l)), Units.ext ?_⟩
    change (x : ZMod n)^(j.val : ZMod m).val * (y : ZMod n)^(k.val : ZMod l).val = _
    rw [ZMod.val_natCast_of_lt j.isLt,ZMod.val_natCast_of_lt k.isLt]
    exact eq
  let e := MulEquiv.ofBijective f ⟨injective,surjective⟩
  refine ⟨(Nat.card_congr e.toEquiv).symm.trans ?_,⟨e⟩⟩
  exact (Nat.card_prod _ _).trans (congrArg₂ (· * ·) (Nat.card_zmod m) (Nat.card_zmod l))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem autOfCyclicNamedUnitsTableCyclic :
    NamedCyclicUnitRow 1 1 1 ∧ NamedCyclicUnitRow 2 1 1 ∧ NamedCyclicUnitRow 3 2 2 ∧
    NamedCyclicUnitRow 4 2 3 ∧ NamedCyclicUnitRow 5 4 2 ∧ NamedCyclicUnitRow 6 2 5 ∧
    NamedCyclicUnitRow 7 6 3 ∧ NamedCyclicUnitRow 9 6 2 ∧ NamedCyclicUnitRow 10 4 3 ∧
    NamedCyclicUnitRow 11 10 2 ∧ NamedCyclicUnitRow 13 12 2 ∧ NamedCyclicUnitRow 14 6 3 ∧
    NamedCyclicUnitRow 17 16 3 ∧ NamedCyclicUnitRow 18 6 5 ∧ NamedCyclicUnitRow 19 18 2 := by
  repeat' apply And.intro
  all_goals exact ncBuildCyclicRow _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem autOfCyclicNamedUnitsTableNoncyclic :
    NamedPairedUnitRow 8 2 2 3 5 ∧ NamedPairedUnitRow 12 2 2 5 7 ∧
    NamedPairedUnitRow 15 2 4 14 2 ∧ NamedPairedUnitRow 16 2 4 15 5 ∧
    NamedPairedUnitRow 20 2 4 19 3 := by
  repeat' apply And.intro
  all_goals exact ncBuildPairedRow _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end SmallUnitsTable

end

section

section SmallPowerMapOpenings

open Finset Subgroup

private def ncMulResidue {n : ℕ} (a : ZMod n) : ZMod n →+ ZMod n where
  toFun x := a*x
  map_zero' := mul_zero _
  map_add' x y := mul_add a x y

theorem autOfCyclicOpeningAdditiveMapValue (n : ℕ) (f : ZMod n →+ ZMod n) (x : ZMod n) :
    f x = f 1 * x := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
  conv_lhs => rw [show (k : ZMod n) = k • (1 : ZMod n) by simp]
  rw [map_zsmul,zsmul_eq_mul,mul_comm]

theorem autOfCyclicOpeningMultipliersCompose (n : ℕ) (k l : ZMod n) :
    (ncMulResidue k).comp (ncMulResidue l) = ncMulResidue (k*l) :=
  AddMonoidHom.ext (fun x => (mul_assoc k l x).symm)

private theorem ncMulResidueBijectionOfUnit {n : ℕ} {a : ZMod n} (u : IsUnit a) :
    Function.Bijective (ncMulResidue a) := by
  obtain ⟨v,rfl⟩ := u
  change Function.Bijective (fun x : ZMod n => (v : ZMod n) * x)
  constructor
  · intro x y he
    have h := congrArg (fun z : ZMod n => (↑v⁻¹ : ZMod n) * z) he
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h
  · intro t
    refine ⟨(↑v⁻¹ : ZMod n) * t, ?_⟩
    change (↑v : ZMod n) * ((↑v⁻¹ : ZMod n) * t) = t
    rw [← mul_assoc, Units.mul_inv, one_mul]

theorem autOfCyclicOpeningModuloFive :
    (∀ f : ZMod 5 ≃+ ZMod 5, f 1 = 1 ∨ f 1 = 2 ∨ f 1 = 3 ∨ f 1 = 4) ∧
    (∀ a : ZMod 5, a ≠ 0 → Function.Bijective (ncMulResidue a)) ∧
    (∀ i : Fin 5, ncMulResidue (2 : ZMod 5) i.val = ![0,2,4,1,3] i) ∧
    (∀ i : Fin 5, ncMulResidue (3 : ZMod 5) i.val = ![0,3,1,4,2] i) ∧
    (∀ i : Fin 5, ncMulResidue (4 : ZMod 5) i.val = ![0,4,3,2,1] i) ∧
    (∀ i : Fin 4, (2 : ZMod 5)^(i.val+1) = ![2,4,3,1] i) ∧
    (∀ a : ZMod 5, a^2=1 ↔ a=1 ∨ a=4) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_,fun a ha => ncMulResidueBijectionOfUnit (isUnit_iff_ne_zero.mpr ha),
    by decide,by decide,by decide,by decide,?_⟩
  · intro f
    have nonzero : f 1 ≠ 0 := by
      intro h
      exact (by decide : (1 : ZMod 5) ≠ 0) (f.injective (h.trans (map_zero f).symm))
    exact (by decide : ∀ a : ZMod 5, a ≠ 0 → a=1 ∨ a=2 ∨ a=3 ∨ a=4) _ nonzero
  · intro a
    constructor
    · intro h
      have factored : (a-1)*(a+1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp factored with left | right
      · exact Or.inl (sub_eq_zero.mp left)
      · exact Or.inr ((eq_neg_of_add_eq_zero_left right).trans (by decide))
    · rintro (rfl | rfl) <;> decide

private theorem ncCoprimeEightIffOdd (x : ZMod 8) : Nat.Coprime x.val 8 ↔ Odd x.val :=
  (by decide : ∀ x : ZMod 8, Nat.Coprime x.val 8 ↔ Odd x.val) x

private theorem ncModuloEightUnitOdd (x : ZMod 8) : IsUnit x ↔ Odd x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  exact ncCoprimeEightIffOdd x

theorem autOfCyclicOpeningModuloEight :
    (∀ a : ZMod 8, Function.Bijective (ncMulResidue a) ↔ Odd a.val) ∧
    (∀ a : ZMod 8, ¬ Odd a.val → ∀ x : ZMod 8, Even ((ncMulResidue a) x).val) ∧
    (∀ f : ZMod 8 ≃+ ZMod 8, f 1 = 1 ∨ f 1 = 3 ∨ f 1 = 5 ∨ f 1 = 7) ∧
    ((3 : ZMod 8)^2=1 ∧ (5 : ZMod 8)^2=1 ∧ (7 : ZMod 8)^2=1 ∧ (3 : ZMod 8)*5=7) ∧
    (∀ a : ZMod 8, a^2=1 ↔ a=1 ∨ a=3 ∨ a=5 ∨ a=7) := by
  have parity : ∀ (a : ZMod 8), ¬ Odd a.val → ∀ x : ZMod 8, Even (a*x).val := by decide
  have oddValues : ∀ a : ZMod 8, Odd a.val → a=1 ∨ a=3 ∨ a=5 ∨ a=7 := by decide
  have bij : ∀ a : ZMod 8, Function.Bijective (ncMulResidue a) ↔ Odd a.val := by
    intro a
    constructor
    · intro f
      by_contra even
      obtain ⟨x, e⟩ := f.surjective 1
      have hx := parity a even x
      change a*x = 1 at e
      rw [e] at hx
      exact (by decide : ¬ Even (1 : ZMod 8).val) hx
    · intro odd
      exact ncMulResidueBijectionOfUnit ((ncModuloEightUnitOdd a).mpr odd)
  refine ⟨bij,parity,?_,by decide,by decide⟩
  intro f
  apply oddValues
  have eq : f.toAddMonoidHom = ncMulResidue (f 1) :=
    AddMonoidHom.ext (autOfCyclicOpeningAdditiveMapValue 8 f.toAddMonoidHom)
  exact (bij _).mp (eq ▸ f.bijective)

theorem autOfCyclicEightSquareViaSplit (k : ℤ) (odd : Odd k) : (8 : ℤ) ∣ k^2 - 1 := by
  obtain ⟨j,h⟩ := odd
  have which : ((4 : ℤ) ∣ k-1) ∧ ((2 : ℤ) ∣ k+1) ∨
      ((2 : ℤ) ∣ k-1) ∧ ((4 : ℤ) ∣ k+1) := by omega
  have divides : (8 : ℤ) ∣ (k-1)*(k+1) := by
    rcases which with ⟨left,right⟩ | ⟨left,right⟩
    · exact mul_dvd_mul left right
    · exact mul_dvd_mul left right
  rwa [show (k-1)*(k+1) = k^2-1 by ring] at divides

end SmallPowerMapOpenings

end

section

section SmallPrimePowerComputations

open Finset Subgroup

private theorem ncUnitOrderFromResidues (n m g : ℕ) (coprime : Nat.Coprime g n) (pos : 0 < m)
    (period : (g : ZMod n)^m = 1)
    (short : ∀ k : Fin m, k.val ≠ 0 → (g : ZMod n)^k.val ≠ 1) :
    orderOf (ncUnit n g coprime) = m := by
  let u := ncUnit n g coprime
  have div : orderOf u ∣ m := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext period)
  have nonzero : orderOf u ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at div
    exact pos.ne' div
  have lower : m ≤ orderOf u := by
    by_contra h
    have le : orderOf u < m := Nat.lt_of_not_ge h
    exact short ⟨orderOf u,le⟩ nonzero (congrArg (fun z : NamedUnitGroup n => z.val) (pow_orderOf_eq_one u))
  exact le_antisymm (Nat.le_of_dvd pos div) lower

private theorem ncUnitCard (n : ℕ) [NeZero n] : Nat.card (NamedUnitGroup n) = Nat.totient n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem autOfCyclicSevenAndSixModulo25 :
    orderOf (ncUnit 5 7 (by decide)) = 4 ∧
    (7 : ZMod 25)^2 = -1 ∧ orderOf (ncUnit 25 7 (by decide)) = 4 ∧
    (6 : ℕ)^5 = 311*25+1 ∧ orderOf (ncUnit 25 6 (by decide)) = 5 ∧
    (ncUnit 25 7 (by decide)) * (ncUnit 25 6 (by decide)) = ncUnit 25 17 (by decide) ∧
    orderOf (ncUnit 25 17 (by decide)) = 20 ∧ Nat.card (NamedUnitGroup 25) = 20 := by
  have seven := ncUnitOrderFromResidues 25 4 7 (by decide) (by decide) (by decide) (by decide)
  have six := ncUnitOrderFromResidues 25 5 6 (by decide) (by decide) (by decide) (by decide)
  have eq : ncUnit 25 7 (by decide) * ncUnit 25 6 (by decide) = ncUnit 25 17 (by decide) :=
    Units.ext (by decide)
  have cop : Nat.Coprime (orderOf (ncUnit 25 7 (by decide))) (orderOf (ncUnit 25 6 (by decide))) := by
    rw [seven,six]
    decide
  have order := (Commute.all (ncUnit 25 7 (by decide)) (ncUnit 25 6 (by decide))).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [eq,seven,six] at order
  exact ⟨ncUnitOrderFromResidues 5 4 7 (by decide) (by decide) (by decide) (by decide),
    by decide,seven,by decide,six,eq,order,(ncUnitCard 25).trans (by decide)⟩

theorem autOfCyclicTwelveModulo25 :
    (7 : ℕ)^4 = 1 + 5*480 ∧ (5 : ℕ) ∣ 480 ∧
    (12 : ZMod 25)^2 = 19 ∧ (12 : ZMod 25)^4 = 11 ∧
    (12 : ZMod 25)^10 = -1 ∧ orderOf (ncUnit 25 12 (by decide)) = 20 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  let u := ncUnit 25 12 (by decide)
  have div : orderOf u ∣ 20 := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by decide))
  have noFour : ¬ orderOf u ∣ 4 := by
    intro h
    exact (by decide : (12 : ZMod 25)^4 ≠ 1)
      (congrArg (fun x : NamedUnitGroup 25 => x.val) (orderOf_dvd_iff_pow_eq_one.mp h))
  have noTen : ¬ orderOf u ∣ 10 := by
    intro h
    exact (by decide : (12 : ZMod 25)^10 ≠ 1)
      (congrArg (fun x : NamedUnitGroup 25 => x.val) (orderOf_dvd_iff_pow_eq_one.mp h))
  have table : ∀ d : Fin 21, d.val ∣ 20 → ¬ d.val ∣ 4 → ¬ d.val ∣ 10 → d.val = 20 := by decide
  exact table ⟨orderOf u,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ div noFour noTen

theorem autOfCyclicUnitsMod32 :
    NamedPairedUnitRow 32 2 8 31 5 ∧ orderOf (ncUnit 32 5 (by decide)) = 8 ∧
    (∀ i : Fin 8, (5 : ZMod 32)^i.val = ![1,5,25,29,17,21,9,13] i) ∧
    (∀ i : Fin 8, -(5 : ZMod 32)^i.val = ![31,27,7,3,15,11,23,19] i) ∧
    (∀ i : Fin 8, ((5 : ZMod 32)^i.val).val % 4 = 1 ∧ (-(5 : ZMod 32)^i.val).val % 4 = 3) ∧
    (∀ x : ZMod 32, x^2=1 ↔ x=1 ∨ x=31 ∨ x=17 ∨ x=15) ∧
    (3 : ZMod 32) = -(5 : ZMod 32)^3 ∧ orderOf (ncUnit 32 3 (by decide)) = 8 := by
  exact ⟨ncBuildPairedRow 32 2 8 31 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 32 8 5 (by decide) (by decide) (by decide) (by decide),
    by decide,by decide,by decide,by decide,by decide,
    ncUnitOrderFromResidues 32 8 3 (by decide) (by decide) (by decide) (by decide)⟩

theorem autOfCyclicThreeBreaksTwoAdicPattern :
    orderOf (ncUnit 2 3 (by decide)) = 1 ∧ orderOf (ncUnit 4 3 (by decide)) = 2 ∧
    orderOf (ncUnit 8 3 (by decide)) = 2 ∧ (3 : ZMod 8)^2 = 1 ∧
    ¬ ((2 : ℕ)^3 ∣ 2^(2*1)) ∧ (3 : ℕ)^2 = 1+2*2+2^2 :=
  ⟨ncUnitOrderFromResidues 2 1 3 (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 4 2 3 (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 8 2 3 (by decide) (by decide) (by decide) (by decide),
    by decide,by decide,by decide⟩

theorem autOfCyclicModuloNineNonliftingClasses :
    orderOf (ncUnit 3 8 (by decide)) = 2 ∧ orderOf (ncUnit 9 8 (by decide)) = 2 ∧
    orderOf (ncUnit 9 2 (by decide)) = 6 ∧ orderOf (ncUnit 9 5 (by decide)) = 6 ∧
    (∀ i : Fin 6, (2 : ZMod 9)^(i.val+1) = ![2,4,8,7,5,1] i) ∧
    (∀ i : Fin 6, (5 : ZMod 9)^(i.val+1) = ![5,7,8,4,2,1] i) ∧
    (∀ x : ZMod 9, x.val % 3 = 2 ↔ x=2 ∨ x=5 ∨ x=8) :=
  ⟨ncUnitOrderFromResidues 3 2 8 (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 9 2 8 (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 9 6 2 (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 9 6 5 (by decide) (by decide) (by decide) (by decide),
    by decide,by decide,by decide⟩

private theorem ncNoEarlyExponent {n g m : ℕ} (co : Nat.Coprime g n)
    (order : orderOf (ncUnit n g co) = m) (k : Fin m) (nk : k.val ≠ 0) : g^k.val % n ≠ 1 % n := by
  intro eq
  have raw : ((g^k.val : ℕ) : ZMod n) = (1 : ZMod n) := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr eq
  have power : (ncUnit n g co)^k.val = 1 := Units.ext (by
    change (g : ZMod n)^k.val = 1
    simpa only [Nat.cast_pow] using raw)
  have divides := orderOf_dvd_iff_pow_eq_one.mpr power
  rw [order] at divides
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero nk) divides
  exact (Nat.not_le_of_lt k.isLt) le

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
private theorem ncNoSmallNormalizedLiftFailure :
    ∀ p : Fin 29, Nat.Prime p.val → p.val ≠ 2 → ∀ g : Fin p.val, g.val ≠ 0 →
      (∀ k : Fin (p.val-1), k.val ≠ 0 → g.val^k.val % p.val ≠ 1 % p.val) →
        g.val^(p.val-1) % (p.val^2) ≠ 1 := by decide

theorem autOfCyclicLeastNormalizedFailureAt29 :
    orderOf (ncUnit 29 14 (by decide)) = 28 ∧ (14 : ZMod (29^2))^28 = 1 ∧
    (∀ (p g : ℕ), Nat.Prime p → p ≠ 2 → p < 29 → 0 < g → g < p →
      ∀ co : Nat.Coprime g p, orderOf (ncUnit p g co) = p-1 → g^(p-1) % (p^2) ≠ 1) ∧
    (∀ g : ℕ, 0 < g → g < 14 → ∀ co : Nat.Coprime g 29,
      orderOf (ncUnit 29 g co) = 28 → g^28 % (29^2) ≠ 1) := by
  refine ⟨ncUnitOrderFromResidues 29 28 14 (by decide) (by decide) (by decide) (by decide),
    by decide,?_,?_⟩
  · intro p g prime odd small pos held co order
    exact ncNoSmallNormalizedLiftFailure ⟨p,small⟩ prime odd ⟨g,held⟩ pos.ne'
      (ncNoEarlyExponent co order)
  · intro g pos small co order
    have exactCheck : ∀ g : Fin 14, g.val ≠ 0 →
        (∀ k : Fin 28, k.val ≠ 0 → g.val^k.val % 29 ≠ 1) → g.val^28 % (29^2) ≠ 1 := by decide
    exact exactCheck ⟨g,small⟩ pos.ne' (ncNoEarlyExponent co order)

end SmallPrimePowerComputations

end

section

section SmallUnitCounterexamples

open Subgroup

private noncomputable def ncUnitAsCyclicAut {n : ℕ} (u : NamedUnitGroup n) :
    MulAut (NCyclic n) :=
  MulEquiv.ofBijective (ncMulResidue (u : ZMod n)).toMultiplicative
    (ncMulResidueBijectionOfUnit u.isUnit)

/-- The opening identifies each automorphism with its multiplier at the generator \(1\). -/
noncomputable def openingAutOfCyclicByMultipliers (n : ℕ) :
    NamedUnitGroup n ≃* MulAut (NCyclic n) := by
  let eval (f : MulAut (NCyclic n)) : ZMod n := (f (Multiplicative.ofAdd 1)).toAdd
  let hom : NamedUnitGroup n →* MulAut (NCyclic n) :=
    { toFun := ncUnitAsCyclicAut
      map_one' := MulEquiv.ext fun x => Multiplicative.toAdd.injective (one_mul x.toAdd)
      map_mul' u v := MulEquiv.ext fun x =>
        Multiplicative.toAdd.injective (mul_assoc (u : ZMod n) (v : ZMod n) x.toAdd) }
  apply MulEquiv.ofBijective hom
  constructor
  · intro u v same
    have eq := congrArg eval same
    change (↑u : ZMod n) * 1 = (↑v : ZMod n) * 1 at eq
    exact Units.ext (by simpa only [mul_one] using eq)
  · intro f
    have value (x : ZMod n) : (f (Multiplicative.ofAdd x)).toAdd = eval f * x :=
      autOfCyclicOpeningAdditiveMapValue n f.toMonoidHom.toAdditive x
    have inv : eval f * eval f.symm = 1 := by
      rw [← value (eval f.symm)]
      change (f (f.symm (Multiplicative.ofAdd 1))).toAdd = 1
      rw [MulEquiv.apply_symm_apply]
      rfl
    let u : NamedUnitGroup n := ⟨eval f,eval f.symm,inv,(mul_comm _ _).trans inv⟩
    exact ⟨u,MulEquiv.ext fun x => Multiplicative.toAdd.injective (value x.toAdd).symm⟩

private theorem ncCyclicRowCyclic {n m g : ℕ} (row : NamedCyclicUnitRow n m g) :
    IsCyclic (NamedUnitGroup n) := by
  obtain ⟨e⟩ := row.isomorphism
  exact e.isCyclic.mp inferInstance

private theorem ncNotCyclicOfSmallExponent {G : Type*} [Group G] {k : ℕ}
    (small : ∀ g : G, g^k = 1) (notDivide : ¬ Nat.card G ∣ k) : ¬ IsCyclic G := by
  intro cyclic
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  exact notDivide ((orderOf_eq_card_of_zpowers_eq_top gen) ▸ orderOf_dvd_iff_pow_eq_one.mpr (small g))

theorem autOfCyclicOpeningCyclicFiveAndKleinEight :
    Nonempty (MulAut (NCyclic 5) ≃* NCyclic 4) ∧ IsCyclic (MulAut (NCyclic 5)) ∧
    Nonempty (MulAut (NCyclic 8) ≃* (NCyclic 2 × NCyclic 2)) := by
  obtain ⟨e5⟩ := autOfCyclicNamedUnitsTableCyclic.2.2.2.2.1.isomorphism
  obtain ⟨e8⟩ := autOfCyclicNamedUnitsTableNoncyclic.1.isomorphism
  exact ⟨⟨(openingAutOfCyclicByMultipliers 5).symm.trans e5.symm⟩,
    (openingAutOfCyclicByMultipliers 5).isCyclic.mp (e5.isCyclic.mp inferInstance),
    ⟨(openingAutOfCyclicByMultipliers 8).symm.trans e8.symm⟩⟩

private theorem ncUnitsPowerEight (u : NamedUnitGroup 8) : u^2=1 := by
  apply Units.ext
  exact (by decide : ∀ x : ZMod 8, Nat.Coprime x.val 8 → x^2=1) u.val (ncUnitCoprime u)

private theorem ncUnitsPowerFifteen (u : NamedUnitGroup 15) : u^4=1 := by
  apply Units.ext
  exact (by decide : ∀ x : ZMod 15, Nat.Coprime x.val 15 → x^4=1) u.val (ncUnitCoprime u)

theorem autOfCyclicFirstAndFirstOddNoncyclic :
    ¬ IsCyclic (MulAut (NCyclic 8)) ∧ ¬ IsCyclic (MulAut (NCyclic 15)) ∧
    (∀ n : ℕ, 1 ≤ n → n < 8 → IsCyclic (MulAut (NCyclic n))) ∧
    (∀ n : ℕ, n < 15 → Odd n → IsCyclic (MulAut (NCyclic n))) ∧
    ∀ u : NamedUnitGroup 15, orderOf u = 2 ↔ u.val=4 ∨ u.val=11 ∨ u.val=14 := by
  have n8 : ¬ IsCyclic (NamedUnitGroup 8) :=
    ncNotCyclicOfSmallExponent ncUnitsPowerEight (by rw [ncUnitCard]; decide)
  have n15 : ¬ IsCyclic (NamedUnitGroup 15) :=
    ncNotCyclicOfSmallExponent ncUnitsPowerFifteen (by rw [ncUnitCard]; decide)
  refine ⟨fun h => n8 ((openingAutOfCyclicByMultipliers 8).isCyclic.mpr h),
    fun h => n15 ((openingAutOfCyclicByMultipliers 15).isCyclic.mpr h), ?_, ?_, ?_⟩
  · intro n pos small
    apply (openingAutOfCyclicByMultipliers n).isCyclic.mp
    rcases autOfCyclicNamedUnitsTableCyclic with ⟨c1,c2,c3,c4,c5,c6,c7,_,_,_,_,_,_,_,_⟩
    interval_cases n <;> first | exact ncCyclicRowCyclic c1 | exact ncCyclicRowCyclic c2 |
      exact ncCyclicRowCyclic c3 | exact ncCyclicRowCyclic c4 | exact ncCyclicRowCyclic c5 |
      exact ncCyclicRowCyclic c6 | exact ncCyclicRowCyclic c7
  · intro n small odd
    apply (openingAutOfCyclicByMultipliers n).isCyclic.mp
    rcases autOfCyclicNamedUnitsTableCyclic with ⟨c1,_,c3,_,c5,_,c7,c9,_,c11,c13,_,_,_,_⟩
    have rem := Nat.odd_iff.mp odd
    interval_cases n <;> first | exact ncCyclicRowCyclic c1 | exact ncCyclicRowCyclic c3 |
      exact ncCyclicRowCyclic c5 | exact ncCyclicRowCyclic c7 | exact ncCyclicRowCyclic c9 |
      exact ncCyclicRowCyclic c11 | exact ncCyclicRowCyclic c13 | omega
  · intro u
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff]
    have sq : u^2=1 ↔ u.val^2=1 := ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
    have ne : u ≠ 1 ↔ u.val ≠ 1 :=
      not_congr ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
    rw [sq,ne]
    exact (by decide : ∀ x : ZMod 15, Nat.Coprime x.val 15 →
      (x^2=1 ∧ x≠1 ↔ x=4 ∨ x=11 ∨ x=14)) u.val (ncUnitCoprime u)

theorem autOfCyclicDroppingCyclicityKleinFour :
    ¬ Nonempty (MulAut Automorphisms.AutomorphismsV4 ≃* NamedUnitGroup 4) ∧
    ∀ (k : ℕ) (x : Automorphisms.AutomorphismsV4), x^k = if k % 2 = 0 then 1 else x := by
  refine ⟨?_, Automorphisms.automorphismsV4PowerMapsOnlyTwo⟩
  rintro ⟨e⟩
  have card := Nat.card_congr e.toEquiv
  rw [Automorphisms.automorphismsV4TableAndOrders.2.2.2.1, ncUnitCard] at card
  exact (by decide : 6 ≠ Nat.totient 4) card

/-- Reduction is multiplicative because each modulus divides the source modulus. -/
def namedReductionOfUnits (m n : ℕ) :
    NamedUnitGroup (m*n) →* NamedUnitGroup m × NamedUnitGroup n :=
  (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom).prod
    (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom)

theorem autOfCyclicNoncoprimeReductionFails :
    ¬ Nonempty (NamedUnitGroup 4 ≃* NamedUnitGroup 2 × NamedUnitGroup 2) ∧
    ¬ Nonempty (NamedUnitGroup 8 ≃* NamedUnitGroup 2 × NamedUnitGroup 4) ∧
    ¬ Function.Injective (namedReductionOfUnits 2 2) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨e⟩
    have c := Nat.card_congr e.toEquiv
    rw [ncUnitCard,Nat.card_prod] at c
    simp only [ncUnitCard] at c
    exact (by decide : Nat.totient 4 ≠ Nat.totient 2 * Nat.totient 2) c
  · rintro ⟨e⟩
    have c := Nat.card_congr e.toEquiv
    rw [ncUnitCard,Nat.card_prod] at c
    simp only [ncUnitCard] at c
    exact (by decide : Nat.totient 8 ≠ Nat.totient 2 * Nat.totient 4) c
  · intro inj
    have image : namedReductionOfUnits 2 2 (ncUnit 4 3 (by decide)) = 1 := by
      apply Prod.ext <;> apply Units.ext <;> decide
    rw [← (namedReductionOfUnits 2 2).map_one] at image
    exact (by decide : ncUnit 4 3 (by decide) ≠ 1) (inj image)

theorem autOfCyclicCoprimeFactorsDoNotPreserveCyclicity :
    Nat.Coprime 3 5 ∧ IsCyclic (NamedUnitGroup 3) ∧ IsCyclic (NamedUnitGroup 5) ∧
    ¬ IsCyclic (NamedUnitGroup (3*5)) ∧ ∀ u : NamedUnitGroup (3*5), orderOf u ≤ 4 := by
  rcases autOfCyclicNamedUnitsTableCyclic with ⟨_,_,c3,_,c5,_,_,_,_,_,_,_,_,_,_⟩
  exact ⟨by decide,ncCyclicRowCyclic c3,ncCyclicRowCyclic c5,
    ncNotCyclicOfSmallExponent ncUnitsPowerFifteen (by rw [ncUnitCard]; decide),
    fun u => Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (ncUnitsPowerFifteen u))⟩

theorem autOfCyclicProductCyclicityRequiresSmallModulus (m n : ℕ) [NeZero m] [NeZero n]
    (cyc : IsCyclic (NamedUnitGroup m × NamedUnitGroup n)) : m ≤ 2 ∨ n ≤ 2 := by
  by_contra! h
  have coprime := (Group.isCyclic_prod_iff.mp cyc).2.2
  rw [ncUnitCard,ncUnitCard] at coprime
  have hd : 2 ∣ Nat.gcd m.totient n.totient :=
    Nat.dvd_gcd ((even_iff_two_dvd.mp (Nat.totient_even h.1))) ((even_iff_two_dvd.mp (Nat.totient_even h.2)))
  rw [coprime] at hd
  norm_num at hd

private theorem ncPairedRowNotCyclic {n m k a b : ℕ} [NeZero m] [NeZero k]
    (row : NamedPairedUnitRow n m k a b) (notCoprime : ¬ Nat.Coprime m k) :
    ¬ IsCyclic (NamedUnitGroup n) := by
  obtain ⟨e⟩ := row.isomorphism
  intro cyclic
  have coprime := (Group.isCyclic_prod_iff.mp (e.isCyclic.mpr cyclic)).2.2
  change (Nat.card (ZMod m)).Coprime (Nat.card (ZMod k)) at coprime
  rw [Nat.card_zmod, Nat.card_zmod] at coprime
  exact notCoprime coprime

theorem autOfCyclicNamedPairedRowsAreNoncyclic :
    ¬ IsCyclic (NamedUnitGroup 8) ∧ ¬ IsCyclic (NamedUnitGroup 12) ∧
    ¬ IsCyclic (NamedUnitGroup 15) ∧ ¬ IsCyclic (NamedUnitGroup 16) ∧
    ¬ IsCyclic (NamedUnitGroup 20) := by
  rcases autOfCyclicNamedUnitsTableNoncyclic with ⟨r8,r12,r15,r16,r20⟩
  exact ⟨ncPairedRowNotCyclic r8 (by decide),ncPairedRowNotCyclic r12 (by decide),
    ncPairedRowNotCyclic r15 (by decide),ncPairedRowNotCyclic r16 (by decide),
    ncPairedRowNotCyclic r20 (by decide)⟩

theorem autOfCyclicFifteenSignedTable :
    orderOf (ncUnit 15 14 (by decide)) = 2 ∧ orderOf (ncUnit 15 2 (by decide)) = 4 ∧
    (∀ i : Fin 4, (2 : ZMod 15)^(i.val+1) = ![2,4,8,1] i) ∧
    (∀ i : Fin 4, -(2 : ZMod 15)^(i.val+1) = ![13,11,7,14] i) := by
  exact ⟨ncUnitOrderFromResidues 15 2 14 (by decide) (by decide) (by decide) (by decide),
    ncUnitOrderFromResidues 15 4 2 (by decide) (by decide) (by decide) (by decide),by decide,by decide⟩

end SmallUnitCounterexamples

end

section

section SmallPrimitiveRootLift

private theorem ncTwelveCoprimeFivePower (e : ℕ) : Nat.Coprime 12 (5^e) :=
  (by decide : Nat.Coprime 12 5).pow_right e

/-- Here \(12^4=1+5\cdot4147\), so the coefficient really is a unit modulo \(5\). -/
theorem autOfCyclicTwelveLiftsThroughFivePowers (e : ℕ) :
    orderOf (ncUnit (5^(e+1)) 12 (ncTwelveCoprimeFivePower (e+1))) =
      Nat.totient (5^(e+1)) := by
  let g := ncUnit (5^(e+1)) 12 (ncTwelveCoprimeFivePower (e+1))
  let v := nearOneUnit 5 Nat.prime_five 1 (by decide) (by decide) 4147 (by decide) (e+1) (by omega)
  have g4 : g^4 = v := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (↑(12 : ℕ) : ZMod (5^(e+1)))^4 = v.val
    dsimp only [v]
    rw [nearOneUnit_coe]
    push_cast
    ring
  have vOrder : orderOf v = 5^e := by
    change orderOf (nearOneUnit 5 Nat.prime_five 1 _ _ 4147 _ (e+1) _) = 5^e
    rw [orderOfUnitNearOneByExactPower, Nat.add_sub_cancel]
  let red : NamedUnitGroup (5^(e+1)) →* NamedUnitGroup 5 :=
    Units.map (ZMod.castHom (dvd_pow_self 5 (Nat.succ_ne_zero e)) (ZMod 5)).toMonoidHom
  have redg : red g = ncUnit 5 2 (by decide) := by
    apply Units.ext
    change (ZMod.castHom _ (ZMod 5)) ((12 : ℕ) : ZMod (5^(e+1))) = (2 : ZMod 5)
    rw [map_natCast]
    decide
  have four : 4 ∣ orderOf g := by
    have d := orderOf_map_dvd red g
    rw [redg] at d
    rwa [ncUnitOrderFromResidues 5 4 2 (by decide) (by decide) (by decide) (by decide)] at d
  have five : 5^e ∣ orderOf g := by
    rw [← vOrder, ← g4]
    exact orderOf_pow_dvd 4
  have coprime : Nat.Coprime (5^e) 4 := (by decide : Nat.Coprime 5 4).pow_left e
  have degree : Nat.totient (5^(e+1)) = 5^e*4 := Nat.totient_prime_pow_succ Nat.prime_five e
  rw [degree]
  apply Nat.dvd_antisymm
  · have d := orderOf_dvd_natCard g
    let : NeZero (5^(e+1)) := ⟨pow_ne_zero _ (by decide)⟩
    rwa [ncUnitCard, degree] at d
  · exact coprime.mul_dvd_of_dvd_of_dvd five four

end SmallPrimitiveRootLift

end

section

private abbrev acExC (n : ℕ) := Multiplicative (ZMod n)

private def acExInversion (G : Type*) [CommGroup G] : MulAut G where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

-- Exercise 03: inversion is a nonidentity involution, so its order divides the automorphism group's size.
theorem autOfCyclicEx03EvenByInversion (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    2 ∣ Nat.card (MulAut (acExC n)) := by
  let a : acExC n := Multiplicative.ofAdd 1
  have ha : orderOf a = n := by
    change addOrderOf (1 : ZMod n) = n
    exact ZMod.addOrderOf_one n
  have hinv : acExInversion (acExC n) ≠ 1 := by
    intro he
    have same : a⁻¹ = a := DFunLike.congr_fun he a
    have sq : a ^ 2 = 1 := by
      rw [pow_two]
      calc a * a = a⁻¹ * a := congrArg (· * a) same.symm
           _ = 1 := inv_mul_cancel a
    have div : n ∣ 2 := by rw [← ha]; exact orderOf_dvd_of_pow_eq_one sq
    exact (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by decide) div)
  have sq : acExInversion (acExC n) ^ 2 = 1 := by
    ext x
    change x⁻¹⁻¹ = x
    exact inv_inv x
  have horder := orderOf_eq_prime (p := 2) sq hinv
  rw [← horder]
  exact orderOf_dvd_natCard _

private theorem acExCoprimeIntOfPrimeNotDvd {p : ℕ} (hp : p.Prime) {x : ℤ}
    (h : ¬ (p : ℤ) ∣ x) : IsCoprime (p : ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  change p.Coprime x.natAbs
  rw [hp.coprime_iff_not_dvd]
  simpa only [Int.natCast_dvd] using h

-- Exercise 04: a common odd prime divisor would divide the difference two; cancel the other factor.
theorem autOfCyclicEx04RootsByDifference (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (e : ℕ) (x : ℤ) (hx : (p : ℤ) ^ e ∣ x ^ 2 - 1) :
    (p : ℤ) ^ e ∣ x - 1 ∨ (p : ℤ) ^ e ∣ x + 1 := by
  have hprod : (p : ℤ) ^ e ∣ (x - 1) * (x + 1) := by
    convert hx using 1
    ring
  by_cases hm : (p : ℤ) ∣ x - 1
  · have hn : ¬ (p : ℤ) ∣ x + 1 := by
      intro hplus
      have hd : (p : ℤ) ∣ (2 : ℤ) := by
        convert dvd_sub hplus hm using 1
        ring
      have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hd
      have ple := Nat.le_of_dvd (by decide : 0 < 2) hp2
      have equal : p = 2 := by grind [hp.two_le]
      exact (by decide : ¬ Odd (2 : ℕ)) (equal ▸ hodd)
    left
    exact (acExCoprimeIntOfPrimeNotDvd hp hn).pow_left.dvd_of_dvd_mul_left
      (mul_comm (x + 1) (x - 1) ▸ hprod)
  · exact Or.inr ((acExCoprimeIntOfPrimeNotDvd hp hm).pow_left.dvd_of_dvd_mul_left hprod)

theorem autOfCyclicEx04ModEightRoots (x : ZMod 8) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by decide +revert

private theorem acExPrimePowerTotientDvdEight {n p : ℕ} (hn : n ≠ 0)
    (h : n.totient = 8) (ha : 0 < n.factorization p) :
    p ^ (n.factorization p - 1) * (p - 1) ∣ 8 := by
  have hp : p ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr ha.ne'
  rw [← h, Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem _ hp

-- Exercise 08: constrain each prime-power totient factor, then run the four cases for 3 and 5.
theorem autOfCyclicEx08TotientEight (n : ℕ) :
    n.totient = 8 ↔ n = 15 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 30 := by
  constructor
  · intro h
    have hn : n ≠ 0 := by rintro rfl; norm_num at h
    have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have ha : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hn (Nat.dvd_of_mem_primeFactors hp)
      have hd : p - 1 ∣ 8 := (dvd_mul_left _ _).trans (acExPrimePowerTotientDvdEight hn h ha)
      have bound := Nat.le_of_dvd (by decide : 0 < 8) hd
      have pbound : p ≤ 9 := by omega
      interval_cases p <;> try decide
      all_goals norm_num at hd
      norm_num at hpp
    have oddExp (p : ℕ) (hp : p = 3 ∨ p = 5) : n.factorization p ≤ 1 := by
      by_contra! hgt
      have ha : 0 < n.factorization p := by omega
      have hd := acExPrimePowerTotientDvdEight hn h ha
      have pd : p ∣ p ^ (n.factorization p - 1) :=
        dvd_pow_self p (by omega)
      have : p ∣ 8 := (pd.trans (dvd_mul_right _ _)).trans hd
      rcases hp with rfl | rfl <;> norm_num at this
    let a := n.factorization 2
    let b := n.factorization 3
    let c := n.factorization 5
    have hb : b ≤ 1 := oddExp 3 (Or.inl rfl)
    have hc : c ≤ 1 := oddExp 5 (Or.inr rfl)
    have nform : n = 2 ^ a * 3 ^ b * 5 ^ c := by
      apply Nat.factorization_inj hn (by dsimp; positivity)
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
        Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
      ext p
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (2 : ℕ) = p
      · subst p; simp [a]
      by_cases h3 : (3 : ℕ) = p
      · subst p; simp [b]
      by_cases h5 : (5 : ℕ) = p
      · subst p; simp [c]
      have hp : p ∉ n.primeFactors := by
        intro hm
        rcases hprime p hm with he | he | he
        · exact h2 he.symm
        · exact h3 he.symm
        · exact h5 he.symm
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)
      simp [Ne.symm h2, Ne.symm h3, Ne.symm h5, hz]
    have t2 : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
      by_cases ha : a = 0
      · simp [ha]
      · rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by omega), show 2 - 1 = 1 by decide, mul_one]
    rw [nform, Nat.totient_mul (((by decide : Nat.Coprime 2 5).pow a c).mul_left
      ((by decide : Nat.Coprime 3 5).pow b c)),
      Nat.totient_mul ((by decide : Nat.Coprime 2 3).pow a b), t2] at h
    interval_cases b <;> interval_cases c <;> norm_num at h nform
    all_goals try simp only [show Nat.totient 3 = 2 by decide, show Nat.totient 5 = 4 by decide] at h
    · have ha : a - 1 = 3 := Nat.pow_right_injective (by decide : 2 ≤ 2) (h.trans (by decide : 8 = 2^3))
      have ae : a = 4 := by omega
      simp [ae] at nform
      exact Or.inr (Or.inl nform)
    · have hp : 2 ^ (a - 1) = 2 ^ 1 := by omega
      have ha : a - 1 = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) hp
      have ae : a = 2 := by omega
      norm_num [ae] at nform
      exact Or.inr (Or.inr (Or.inl nform))
    · have hp : 2 ^ (a - 1) = 2 ^ 2 := by omega
      have ha : a - 1 = 2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hp
      have ae : a = 3 := by omega
      norm_num [ae] at nform
      exact Or.inr (Or.inr (Or.inr (Or.inl nform)))
    · have hp : 2 ^ (a - 1) = 2 ^ 0 := by omega
      have ha : a - 1 = 0 := Nat.pow_right_injective (by decide : 2 ≤ 2) hp
      have ab : a ≤ 1 := by omega
      interval_cases a <;> norm_num at nform
      · exact Or.inl nform
      · exact Or.inr (Or.inr (Or.inr (Or.inr nform)))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

-- Exercise 10: the original induction first fails at k = 0, with even new coefficient.
theorem autOfCyclicEx10WrongBaseStep :
    2 ^ (0 : ℕ) * 1 ^ 2 = (1 : ℤ) ∧ Even (1 + 1 ^ 2 : ℤ) ∧
      (3 : ℤ) ^ (2 ^ 1 : ℕ) = 1 + 2 ^ 2 * 2 := by decide

theorem autOfCyclicEx10RepairedInduction (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : ℤ, Odd w ∧ (3 : ℤ) ^ (2 ^ k : ℕ) = 1 + 2 ^ (k + 2) * w := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, by decide, by decide⟩
  | succ k hk ih =>
      obtain ⟨w, hw, hpow⟩ := ih
      have htwo : Even ((2 : ℤ) ^ (k + 1)) := by
        rw [pow_succ]
        exact (by decide : Even (2 : ℤ)).mul_left _
      refine ⟨w + 2 ^ (k + 1) * w ^ 2, hw.add_even (htwo.mul_right _), ?_⟩
      rw [pow_succ (2 : ℕ), pow_mul, hpow, show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
      ring


private abbrev acExCycles (n : ℕ) := Multiplicative (ZMod n)

private abbrev acExU (n : ℕ) := (ZMod n)ˣ

private def acExUCRT {m n : ℕ} (h : Nat.Coprime m n) :
    acExU (m * n) ≃* acExU m × acExU n :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private def acExCCRT {m n : ℕ} (h : Nat.Coprime m n) :
    acExCycles (m * n) ≃* acExCycles m × acExCycles n where
  toEquiv := (ZMod.chineseRemainder h).toEquiv
  map_mul' x y := (ZMod.chineseRemainder h).map_add x y

private theorem acExCardU (n : ℕ) [NeZero n] : Nat.card (acExU n) = n.totient := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem acExOrderByResidues {n d : ℕ} (u : acExU n) (hd : 0 < d)
    (last : (u : ZMod n) ^ d = 1)
    (prior : ∀ k : Fin d, 0 < k.val → (u : ZMod n) ^ k.val ≠ 1) : orderOf u = d := by
  apply (orderOf_eq_iff hd).mpr
  refine ⟨Units.ext last, fun k lt pos h => ?_⟩
  apply prior ⟨k, lt⟩ pos
  exact congrArg (fun u : acExU n => (u : ZMod n)) h

private theorem acExCyclicByOrder {n : ℕ} [NeZero n] (u : acExU n)
    (h : orderOf u = n.totient) : IsCyclic (acExU n) :=
  isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨u, h.trans (acExCardU n).symm⟩

private noncomputable def acExUCycle (n d : ℕ) [NeZero n] [NeZero d]
    (u : acExU n) (h : orderOf u = n.totient) (hcard : n.totient = d) :
    acExU n ≃* acExCycles d := by
  letI : IsCyclic (acExU n) := acExCyclicByOrder u h
  letI : IsCyclic (acExCycles d) := isCyclic_multiplicative_iff.mpr inferInstance
  exact mulEquivOfCyclicCardEq ((acExCardU n).trans (hcard.trans (Nat.card_zmod d).symm))

private def acExTwo3 : acExU 3 := ZMod.unitOfCoprime 2 (by decide)
private def acExThree4 : acExU 4 := ZMod.unitOfCoprime 3 (by decide)
private def acExTwo5 : acExU 5 := ZMod.unitOfCoprime 2 (by decide)
private def acExFive6 : acExU 6 := ZMod.unitOfCoprime 5 (by decide)
private def acExThree7 : acExU 7 := ZMod.unitOfCoprime 3 (by decide)
private def acExTwo9 : acExU 9 := ZMod.unitOfCoprime 2 (by decide)

private theorem acExTwo3Order : orderOf acExTwo3 = 2 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExThree4Order : orderOf acExThree4 = 2 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExTwo5Order : orderOf acExTwo5 = 4 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExFive6Order : orderOf acExFive6 = 2 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExThree7Order : orderOf acExThree7 = 6 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExTwo9Order : orderOf acExTwo9 = 6 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private noncomputable def acExU3Cycle : acExU 3 ≃* acExCycles 2 :=
  acExUCycle 3 2 acExTwo3 acExTwo3Order (by decide)

private noncomputable def acExU4Cycle : acExU 4 ≃* acExCycles 2 :=
  acExUCycle 4 2 acExThree4 acExThree4Order (by decide)

private noncomputable def acExU5Cycle : acExU 5 ≃* acExCycles 4 :=
  acExUCycle 5 4 acExTwo5 acExTwo5Order (by decide)

private noncomputable def acExU9Cycle : acExU 9 ≃* acExCycles 6 :=
  acExUCycle 9 6 acExTwo9 acExTwo9Order (by decide)

private theorem acExU2Subsingleton : Subsingleton (acExU 2) :=
  ⟨by decide⟩

private def acExDropU2 (G : Type*) [Group G] : acExU 2 × G ≃* G where
  toFun := Prod.snd
  invFun x := (1, x)
  left_inv _ := Prod.ext (acExU2Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def acExDoubleOdd (n : ℕ) (h : Nat.Coprime 2 n) : acExU (2 * n) ≃* acExU n :=
  (acExUCRT h).trans (acExDropU2 _)

private def acExCRT360 : acExU 360 ≃* acExU 8 × acExU 9 × acExU 5 :=
  (acExUCRT (m := 8) (n := 45) (by decide)).trans
    ((MulEquiv.refl _).prodCongr (acExUCRT (m := 9) (n := 5) (by decide)))

-- Exercise 07(a): the three CRT factors, with the cyclic order-six factor split again.
noncomputable def autOfCyclicEx07PrimePowerFactors
    (kleinEight : acExU 8 ≃* (acExCycles 2 × acExCycles 2)) :
    acExU 360 ≃* (acExCycles 2 × acExCycles 2) ×
      (acExCycles 2 × acExCycles 3) × acExCycles 4 :=
  acExCRT360.trans (kleinEight.prodCongr
    ((acExU9Cycle.trans (acExCCRT (m := 2) (n := 3) (by decide))).prodCongr acExU5Cycle))

theorem autOfCyclicEx07CountUnits : Nat.card (acExU 360) = 96 := by
  rw [Nat.card_congr acExCRT360.toEquiv, Nat.card_prod, Nat.card_prod,
    acExCardU, acExCardU, acExCardU]
  decide

private abbrev acExRootSet (G : Type*) [Monoid G] := {x : G // x ^ 2 = 1}

private def acExRootEquiv {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) :
    acExRootSet G ≃ acExRootSet H :=
  Equiv.subtypeEquiv e.toEquiv fun x => by
    change x ^ 2 = 1 ↔ e x ^ 2 = 1
    rw [← map_pow, ← map_one e, e.injective.eq_iff]

private def acExRootProd (G H : Type*) [Monoid G] [Monoid H] :
    acExRootSet (G × H) ≃ acExRootSet G × acExRootSet H where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), Prod.ext x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def acExRingRootEquiv (n : ℕ) : acExRootSet (ZMod n) ≃ acExRootSet (acExU n) where
  toFun x :=
    let hx : x.val * x.val = 1 := pow_two x.val ▸ x.property
    ⟨⟨x.val, x.val, hx, hx⟩, Units.ext x.property⟩
  invFun x := ⟨(x.val : ZMod n), congrArg (fun u : acExU n => (u : ZMod n)) x.property⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

private theorem acExRootCardC2 : Nat.card (acExRootSet (acExCycles 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem acExRootCardC6 : Nat.card (acExRootSet (acExCycles 6)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem acExRootCardC4 : Nat.card (acExRootSet (acExCycles 4)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

-- Exercise 07(b): square roots are units, and each CRT coordinate must square to one.
theorem autOfCyclicEx07RootsByCoordinates
    (kleinEight : acExU 8 ≃* (acExCycles 2 × acExCycles 2)) :
    Nat.card (acExRootSet (ZMod 360)) = 16 := by
  rw [Nat.card_congr (acExRingRootEquiv 360), Nat.card_congr (acExRootEquiv acExCRT360),
    Nat.card_congr (acExRootProd (acExU 8) (acExU 9 × acExU 5)),
    Nat.card_prod, Nat.card_congr (acExRootProd (acExU 9) (acExU 5)), Nat.card_prod,
    Nat.card_congr (acExRootEquiv kleinEight), Nat.card_congr (acExRootEquiv acExU9Cycle),
    Nat.card_congr (acExRootEquiv acExU5Cycle), Nat.card_congr (acExRootProd (acExCycles 2) (acExCycles 2)),
    Nat.card_prod, acExRootCardC2, acExRootCardC6, acExRootCardC4]

private def acEx137 : acExU 360 := ZMod.unitOfCoprime 137 (by decide)

private theorem acExCRT137 : acExCRT360 acEx137 = (1, acExTwo9, acExTwo5) := by
  apply Prod.ext
  · apply Units.ext
    decide
  · apply Prod.ext <;> apply Units.ext <;> decide

-- Exercise 07(c): orders divide the least common multiple; 137 attains it.
theorem autOfCyclicEx07LargestOrder :
    (∀ x : acExU 360, orderOf x ∣ 12) ∧ orderOf acEx137 = 12 := by
  constructor
  · intro x
    rw [← acExCRT360.orderOf_eq, Prod.orderOf, Prod.orderOf]
    apply Nat.lcm_dvd
    · have h : (acExCRT360 x).1 ^ 2 = 1 := (by decide : ∀ u : acExU 8, u ^ 2 = 1) _
      exact (orderOf_dvd_of_pow_eq_one h).trans (by decide)
    · apply Nat.lcm_dvd
      · exact (orderOf_dvd_natCard (acExCRT360 x).2.1).trans (by rw [acExCardU]; decide)
      · exact (orderOf_dvd_natCard (acExCRT360 x).2.2).trans (by rw [acExCardU]; decide)
  · rw [← acExCRT360.orderOf_eq, acExCRT137, Prod.orderOf_mk, Prod.orderOf_mk,
      orderOf_one, acExTwo9Order, acExTwo5Order]
    decide

noncomputable def autOfCyclicEx08Units15 : acExU 15 ≃* acExCycles 2 × acExCycles 4 :=
  (acExUCRT (m := 3) (n := 5) (by decide)).trans (acExU3Cycle.prodCongr acExU5Cycle)

noncomputable def autOfCyclicEx08Units30 : acExU 30 ≃* acExCycles 2 × acExCycles 4 :=
  (acExDoubleOdd 15 (by decide)).trans autOfCyclicEx08Units15

noncomputable def autOfCyclicEx08Units20 : acExU 20 ≃* acExCycles 2 × acExCycles 4 :=
  (acExUCRT (m := 4) (n := 5) (by decide)).trans (acExU4Cycle.prodCongr acExU5Cycle)

noncomputable def autOfCyclicEx08Units24
    (kleinEight : acExU 8 ≃* (acExCycles 2 × acExCycles 2)) :
    acExU 24 ≃* (acExCycles 2 × acExCycles 2) × acExCycles 2 :=
  (acExUCRT (m := 8) (n := 3) (by decide)).trans (kleinEight.prodCongr acExU3Cycle)


private def acExCyclicModulus (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p e : ℕ, p.Prime ∧ Odd p ∧ (n = p ^ e ∨ n = 2 * p ^ e)

-- Exercise 09(a), first proof: all divisors of the listed moduli are still on the list.
theorem autOfCyclicEx09DivisorsInList {d n : ℕ} (h : acExCyclicModulus n) (hd : d ∣ n) :
    acExCyclicModulus d := by
  rcases h with hn | hn | hn | ⟨p, e, pp, odd, he | he⟩
  · have eq : d = 1 := Nat.dvd_one.mp (hn ▸ hd)
    exact Or.inl eq
  · subst n
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have dle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  · subst n
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have dle : d ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | norm_num at hd
  · subst n
    obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow pp).mp hd
    exact Or.inr (Or.inr (Or.inr ⟨p, f, pp, odd, Or.inl hf⟩))
  · subst n
    obtain ⟨v, w, hv, hw, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨f, _, rfl⟩ := (Nat.dvd_prime_pow pp).mp hw
    rcases (Nat.dvd_prime Nat.prime_two).mp hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨p, f, pp, odd, Or.inl (one_mul _)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, f, pp, odd, Or.inr rfl⟩))

-- Exercise 09(a), second proof: choose the residue 1 at primes of n missing from d.
theorem autOfCyclicEx09ReductionOntoByMissingPrimes {d n : ℕ} [NeZero n] (hd : d ∣ n) :
    Function.Surjective (ZMod.unitsMap hd) := by
  let : NeZero d := ⟨fun h => NeZero.ne n (Nat.zero_dvd.mp (h ▸ hd))⟩
  let primes := n.primeFactors.filter (fun p => ¬ p ∣ d)
  let P := primes.prod id
  have cop : d.Coprime P := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpP
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpP
    obtain ⟨hqn, hqd⟩ := Finset.mem_filter.mp hq
    have h := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqn)).mp hpq
    exact hqd (h ▸ hpd)
  intro u
  let r := (u : ZMod d).val
  let x := Nat.chineseRemainder cop r 1
  have xu : x.val.Coprime n := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpn
    by_cases hpd : p ∣ d
    · have hpr : p ∣ r := Nat.modEq_zero_iff_dvd.mp
        (((x.property.1.of_dvd hpd).symm).trans hpx.modEq_zero_nat)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpr, hpd⟩)
        (ZMod.val_coe_unit_coprime u)
    · have has : p ∈ primes := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, NeZero.ne n⟩, hpd⟩
      have hpP : p ∣ P := Finset.dvd_prod_of_mem id has
      have one : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp
        (((x.property.2.of_dvd hpP).symm).trans hpx.modEq_zero_nat)
      exact hp.not_dvd_one one
  refine ⟨ZMod.unitOfCoprime x.val xu, Units.ext ?_⟩
  change ZMod.castHom hd (ZMod d) (x.val : ZMod n) = (u : ZMod d)
  rw [map_natCast, ← ZMod.natCast_zmod_val (u : ZMod d)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr x.property.1

theorem autOfCyclicEx09CyclicImage {d n : ℕ} [NeZero n] (hd : d ∣ n)
    [IsCyclic (acExU n)] : IsCyclic (acExU d) :=
  isCyclic_of_surjective (ZMod.unitsMap hd) (autOfCyclicEx09ReductionOntoByMissingPrimes hd)

private theorem acExCyclicTrivial (n : ℕ) [NeZero n] (h : n.totient = 1) : IsCyclic (acExU n) :=
  acExCyclicByOrder 1 (orderOf_one.trans h.symm)

theorem autOfCyclicEx09FirstSevenCyclic (n : ℕ) (hn : 1 ≤ n) (h7 : n ≤ 7) :
    IsCyclic (acExU n) := by
  interval_cases n
  · exact acExCyclicTrivial 1 (by decide)
  · exact acExCyclicTrivial 2 (by decide)
  · exact acExCyclicByOrder acExTwo3 acExTwo3Order
  · exact acExCyclicByOrder acExThree4 acExThree4Order
  · exact acExCyclicByOrder acExTwo5 acExTwo5Order
  · exact acExCyclicByOrder acExFive6 acExFive6Order
  · exact acExCyclicByOrder acExThree7 acExThree7Order

private theorem acExNoncyclicByExponent {G : Type*} [Group G] [Finite G] {e : ℕ}
    (square : ∀ x : G, x ^ e = 1) (card : ¬ Nat.card G ∣ e) : ¬ IsCyclic G := by
  intro hc
  obtain ⟨x, order⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  exact card (order ▸ orderOf_dvd_of_pow_eq_one (square x))

-- Exercise 09(b): the first noncyclic example is eight; all its proper divisors are cyclic.
theorem autOfCyclicEx09EightWitness :
    (∀ d : ℕ, d ∣ 8 → d < 8 → IsCyclic (acExU d)) ∧ ¬ IsCyclic (acExU 8) := by
  constructor
  · intro d hd hlt
    exact autOfCyclicEx09FirstSevenCyclic d (Nat.pos_of_dvd_of_pos hd (by decide)) (by omega)
  · apply acExNoncyclicByExponent (e := 2)
    · decide
    · rw [acExCardU]
      decide

theorem autOfCyclicEx09OtherWitnesses :
    ((∀ d : ℕ, d ∣ 12 → d < 12 → IsCyclic (acExU d)) ∧ ¬ IsCyclic (acExU 12)) ∧
    ((∀ d : ℕ, d ∣ 15 → d < 15 → IsCyclic (acExU d)) ∧ ¬ IsCyclic (acExU 15)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro d hd hlt
    have hpos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 12)
    suffices h : d ≤ 7 from autOfCyclicEx09FirstSevenCyclic d hpos h
    by_contra! h
    interval_cases d <;> norm_num at hd
  · apply acExNoncyclicByExponent (e := 2)
    · decide
    · rw [acExCardU]
      decide
  · intro d hd hlt
    have hpos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 15)
    suffices h : d ≤ 7 from autOfCyclicEx09FirstSevenCyclic d hpos h
    by_contra! h
    interval_cases d <;> norm_num at hd
  · apply acExNoncyclicByExponent (e := 4)
    · intro u
      apply autOfCyclicEx08Units15.injective
      rw [map_pow, map_one]
      exact (by decide : ∀ x : acExCycles 2 × acExCycles 4, x ^ 4 = 1) _
    · rw [acExCardU]
      decide

private def acExUnit3Pow2 (e : ℕ) : acExU (2 ^ e) :=
  ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right e)

private theorem acExPow3Pow2Criterion (e k : ℕ) :
    acExUnit3Pow2 e ^ (2 ^ k) = 1 ↔ ((2 ^ e : ℕ) : ℤ) ∣ (3 : ℤ) ^ (2 ^ k : ℕ) - 1 := by
  rw [← Units.val_inj]
  change ((3 : ℕ) : ZMod (2 ^ e)) ^ (2 ^ k) = 1 ↔ _
  rw [show ((3 : ℕ) : ZMod (2 ^ e)) = ((3 : ℤ) : ZMod (2 ^ e)) by norm_num,
    ← Int.cast_pow, ← Int.cast_one (R := ZMod (2 ^ e)), eq_comm,
    ZMod.intCast_eq_intCast_iff_dvd_sub]

-- Exercise 10: consecutive power-of-two tests with the repaired valuation give the exact order.
theorem autOfCyclicEx10RepairedOrder (e : ℕ) (he : 3 ≤ e) :
    orderOf (acExUnit3Pow2 e) = 2 ^ (e - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k + 3 := ⟨e - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega]
  apply orderOf_eq_prime_pow (p := 2)
  · rw [acExPow3Pow2Criterion]
    cases k with
    | zero => decide
    | succ k =>
      obtain ⟨w, hw, hpow⟩ := autOfCyclicEx10RepairedInduction (k + 1) (by omega)
      have hr : (3 : ℤ) ^ (2 ^ (k + 1) : ℕ) - 1 = 2 ^ (k + 1 + 2) * w := by omega
      rw [hr, Nat.cast_pow, Nat.cast_ofNat, show k + 1 + 3 = (k + 1 + 2) + 1 by omega, pow_succ]
      intro h
      have hh := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (k + 1 + 2) ≠ 0)).mp h
      obtain ⟨a, ha⟩ := hw
      obtain ⟨b, hb⟩ := hh
      omega
  · rw [acExPow3Pow2Criterion, Nat.cast_pow, Nat.cast_ofNat]
    obtain ⟨w, _, hpow⟩ := autOfCyclicEx10RepairedInduction (k + 1) (by omega)
    exact ⟨w, by rw [hpow]; ring⟩


private def acExAutUnits (n : ℕ) : MulAut (acExCycles n) ≃* acExU n :=
  (MulAutMultiplicative (ZMod n)).trans (AddEquiv.toMultiplicativeLeft (ZMod.AddAutEquivUnits n))

private theorem acExAutUnitsEval (n : ℕ) (f : MulAut (acExCycles n)) :
    (acExAutUnits n f : ZMod n) = (f (Multiplicative.ofAdd 1)).toAdd := rfl

private def acExP5 : MulAut (acExCycles 12) := (acExAutUnits 12).symm (ZMod.unitOfCoprime 5 (by decide))
private def acExP7 : MulAut (acExCycles 12) := (acExAutUnits 12).symm (ZMod.unitOfCoprime 7 (by decide))
private def acExP11 : MulAut (acExCycles 12) := (acExAutUnits 12).symm (ZMod.unitOfCoprime 11 (by decide))

-- Exercise 01: the allowed generator images and the multiplication of their exponents.
theorem autOfCyclicEx01Images (f : MulAut (acExCycles 12)) :
    (f (Multiplicative.ofAdd 1)).toAdd = 1 ∨ (f (Multiplicative.ofAdd 1)).toAdd = 5 ∨
      (f (Multiplicative.ofAdd 1)).toAdd = 7 ∨ (f (Multiplicative.ofAdd 1)).toAdd = 11 := by
  rw [← acExAutUnitsEval]
  exact (by decide : ∀ u : acExU 12,
    (u : ZMod 12) = 1 ∨ (u : ZMod 12) = 5 ∨ (u : ZMod 12) = 7 ∨ (u : ZMod 12) = 11) _

theorem autOfCyclicEx01NamedImages :
    (acExP5 (Multiplicative.ofAdd 1)).toAdd = 5 ∧
      (acExP7 (Multiplicative.ofAdd 1)).toAdd = 7 ∧
      (acExP11 (Multiplicative.ofAdd 1)).toAdd = 11 := by
  simp only [← acExAutUnitsEval, acExP5, acExP7, acExP11, MulEquiv.apply_symm_apply,
    ZMod.coe_unitOfCoprime, Nat.cast_ofNat, and_self]

theorem autOfCyclicEx01OrdersAndProduct :
    orderOf (1 : MulAut (acExCycles 12)) = 1 ∧ orderOf acExP5 = 2 ∧ orderOf acExP7 = 2 ∧
      orderOf acExP11 = 2 ∧ acExP5 * acExP7 = acExP11 := by
  refine ⟨orderOf_one, ?_, ?_, ?_, ?_⟩
  · rw [← (acExAutUnits 12).orderOf_eq, acExP5, MulEquiv.apply_symm_apply]
    apply orderOf_eq_prime (p := 2) <;> decide
  · rw [← (acExAutUnits 12).orderOf_eq, acExP7, MulEquiv.apply_symm_apply]
    apply orderOf_eq_prime (p := 2) <;> decide
  · rw [← (acExAutUnits 12).orderOf_eq, acExP11, MulEquiv.apply_symm_apply]
    apply orderOf_eq_prime (p := 2) <;> decide
  · apply (acExAutUnits 12).injective
    simp only [map_mul, acExP5, acExP7, acExP11, MulEquiv.apply_symm_apply]
    decide

theorem autOfCyclicEx01ElevenIsInversion :
    acExP11 = acExInversion (acExCycles 12) := by
  apply (acExAutUnits 12).injective
  apply Units.ext
  rw [acExAutUnitsEval, ← acExAutUnitsEval 12 acExP11]
  change ((acExAutUnits 12) ((acExAutUnits 12).symm _ ) : ZMod 12) = -1
  rw [MulEquiv.apply_symm_apply]
  decide

noncomputable def autOfCyclicEx01Klein :
    MulAut (acExCycles 12) ≃* (acExCycles 2 × acExCycles 2) :=
  (acExAutUnits 12).trans Arche.Lessons.Homomorphisms.Isomorphisms.isoEx04Units12Klein

theorem autOfCyclicEx03TotientAndSmall :
    (∀ n, 3 ≤ n → 2 ∣ n.totient) ∧ Nat.card (MulAut (acExCycles 1)) = 1 ∧
      Nat.card (MulAut (acExCycles 2)) = 1 := by
  constructor
  · intro n hn
    let : NeZero n := ⟨by omega⟩
    rw [← acExCardU, ← Nat.card_congr (acExAutUnits n).toEquiv]
    exact autOfCyclicEx03EvenByInversion n hn
  · rw [Nat.card_congr (acExAutUnits 1).toEquiv, Nat.card_congr (acExAutUnits 2).toEquiv,
      acExCardU, acExCardU]
    decide

private def acExFour243 : acExU 243 := ZMod.unitOfCoprime 4 (by decide)
private def acExSix125 : acExU 125 := ZMod.unitOfCoprime 6 (by decide)
private def acExSeventeen64 : acExU 64 := ZMod.unitOfCoprime 17 (by decide)
private def acExTen81 : acExU 81 := ZMod.unitOfCoprime 10 (by decide)

-- Exercise 02: each listed residue has the stated form 1 + p^j.
theorem autOfCyclicEx02OrdersByNearOne :
    orderOf acExFour243 = 81 ∧ orderOf acExSix125 = 25 ∧
      orderOf acExSeventeen64 = 4 ∧ orderOf acExTen81 = 9 := by
  have h4 := orderOfUnitNearOneByExactPower 3 (by decide) 1 (by decide) (by omega)
    1 (by decide) 5 (by decide)
  have h6 := orderOfUnitNearOneByExactPower 5 (by decide) 1 (by decide) (by omega)
    1 (by decide) 3 (by decide)
  have h17 := orderOfUnitNearOneByExactPower 2 (by decide) 4 (by decide) (by omega)
    1 (by decide) 6 (by decide)
  have h10 := orderOfUnitNearOneByExactPower 3 (by decide) 2 (by decide) (by omega)
    1 (by decide) 4 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h4 using 1
    congr 1
    apply Units.ext
    rw [nearOneUnit_coe]
    decide
  · convert h6 using 1
    congr 1
    apply Units.ext
    rw [nearOneUnit_coe]
    decide
  · convert h17 using 1
    congr 1
    apply Units.ext
    rw [nearOneUnit_coe]
    decide
  · convert h10 using 1
    congr 1
    apply Units.ext
    rw [nearOneUnit_coe]
    decide

theorem autOfCyclicEx02SeventeenDirect :
    (17 : ZMod 64) ^ 2 = 33 ∧ (33 : ZMod 64) ≠ 1 ∧ (33 : ZMod 64) ^ 2 = 1 := by decide

private noncomputable def acExKlein8 : acExU 8 ≃* (acExCycles 2 × acExCycles 2) :=
  Arche.Lessons.Homomorphisms.Isomorphisms.isoEx04Units8Klein

noncomputable def autOfCyclicEx07PrimePowerFactorsConcrete :
    acExU 360 ≃* (acExCycles 2 × acExCycles 2) ×
      (acExCycles 2 × acExCycles 3) × acExCycles 4 :=
  autOfCyclicEx07PrimePowerFactors acExKlein8

theorem autOfCyclicEx07SixteenRoots : Nat.card (acExRootSet (ZMod 360)) = 16 :=
  autOfCyclicEx07RootsByCoordinates acExKlein8

private noncomputable def acExCyclicGenerated {G : Type*} [Group G] (u : G) (d : ℕ) [NeZero d]
    (hd : orderOf u = d) : Subgroup.zpowers u ≃* acExCycles d := by
  letI : IsCyclic (acExCycles d) := isCyclic_multiplicative_iff.mpr inferInstance
  exact mulEquivOfCyclicCardEq ((Nat.card_zpowers u).trans (hd.trans (Nat.card_zmod d).symm))

private noncomputable def acExComplementProduct {G : Type*} [CommGroup G] {H K : Subgroup G}
    (h : H.IsComplement' K) : H × K ≃* G := by
  let f : H × K →* G :=
    { toFun := fun x => x.1.val * x.2.val
      map_one' := by change (1 : G) * 1 = 1; simp
      map_mul' := fun x y => by
        change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
          (x.1.val * x.2.val) * (y.1.val * y.2.val)
        ac_rfl }
  exact MulEquiv.ofBijective f ((Subgroup.isComplement_iff_bijective H K).mp h)

-- Exercise 08: modulo sixteen the two factors are the powers of -1 and of 5.
noncomputable def autOfCyclicEx08Units16 : acExU 16 ≃* acExCycles 2 × acExCycles 4 := by
  let m : acExU 16 := -1
  let u : acExU 16 := (ZMod.unitFive : acExU (2 ^ 4))
  have hm : orderOf m = 2 := by
    apply orderOf_eq_prime (p := 2) <;> decide
  have hu : orderOf u = 4 := ZMod.orderOf_unitFive 4
  let h : (Subgroup.zpowers m).IsComplement' (Subgroup.zpowers u) :=
    (ZMod.isComplement'_zpowers_unitFive_neg_one 4).symm
  exact (acExComplementProduct h).symm.trans ((acExCyclicGenerated m 2 hm).prodCongr
    (acExCyclicGenerated u 4 hu))

theorem autOfCyclicEx08AutCardEight (n : ℕ) [NeZero n] :
    Nat.card (MulAut (acExCycles n)) = 8 ↔ n = 15 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 30 := by
  rw [Nat.card_congr (acExAutUnits n).toEquiv, acExCardU, autOfCyclicEx08TotientEight]

noncomputable def autOfCyclicEx08Aut15 : MulAut (acExCycles 15) ≃* acExCycles 2 × acExCycles 4 :=
  (acExAutUnits 15).trans autOfCyclicEx08Units15

noncomputable def autOfCyclicEx08Aut16 : MulAut (acExCycles 16) ≃* acExCycles 2 × acExCycles 4 :=
  (acExAutUnits 16).trans autOfCyclicEx08Units16

noncomputable def autOfCyclicEx08Aut20 : MulAut (acExCycles 20) ≃* acExCycles 2 × acExCycles 4 :=
  (acExAutUnits 20).trans autOfCyclicEx08Units20

noncomputable def autOfCyclicEx08Aut24 : MulAut (acExCycles 24) ≃* (acExCycles 2 × acExCycles 2) × acExCycles 2 :=
  (acExAutUnits 24).trans (autOfCyclicEx08Units24 acExKlein8)

noncomputable def autOfCyclicEx08Aut30 : MulAut (acExCycles 30) ≃* acExCycles 2 × acExCycles 4 :=
  (acExAutUnits 30).trans autOfCyclicEx08Units30


private theorem acExCyclicModulusIff (n : ℕ) (hn : n ≠ 0) :
    IsCyclic (acExU n) ↔ acExCyclicModulus n := by
  rw [ZMod.isCyclic_units_iff]
  constructor
  · rintro (rfl | h | h | h | ⟨p, e, hp, odd, _, he⟩)
    · contradiction
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨p,e,hp,odd,he⟩))
  · rintro (h | h | h | ⟨p,e,hp,odd,he⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · cases e with
      | zero =>
        rcases he with h | h
        · exact Or.inr (Or.inl (h.trans (pow_zero p)))
        · exact Or.inr (Or.inr (Or.inl (h.trans (by simp))))
      | succ e => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p,e+1,hp,odd,by omega,he⟩)))

theorem autOfCyclicEx09CyclicDivisorByClassification {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hc : IsCyclic (acExU n)) : IsCyclic (acExU d) := by
  have hd0 : d ≠ 0 := fun h => hn (Nat.zero_dvd.mp (h ▸ hd))
  apply (acExCyclicModulusIff d hd0).mpr
  exact autOfCyclicEx09DivisorsInList ((acExCyclicModulusIff n hn).mp hc) hd

theorem autOfCyclicEx08NoneCyclic (n : ℕ) [NeZero n] (h : Nat.card (MulAut (acExCycles n)) = 8) :
    ¬ IsCyclic (MulAut (acExCycles n)) := by
  have h24 : ¬ IsCyclic ((acExCycles 2 × acExCycles 2) × acExCycles 2) := by
    apply acExNoncyclicByExponent (e := 2)
    · decide
    · simp only [Nat.card_prod]
      change ¬ (Nat.card (ZMod 2) * Nat.card (ZMod 2) * Nat.card (ZMod 2)) ∣ 2
      rw [Nat.card_zmod]
      decide
  have hother : ¬ IsCyclic (acExCycles 2 × acExCycles 4) := by
    apply acExNoncyclicByExponent (e := 4)
    · decide
    · rw [Nat.card_prod]
      change ¬ (Nat.card (ZMod 2) * Nat.card (ZMod 4)) ∣ 4
      rw [Nat.card_zmod, Nat.card_zmod]
      decide
  rcases (autOfCyclicEx08AutCardEight n).mp h with rfl | rfl | rfl | rfl | rfl
  · exact hother ∘ autOfCyclicEx08Aut15.isCyclic.mp
  · exact hother ∘ autOfCyclicEx08Aut16.isCyclic.mp
  · exact hother ∘ autOfCyclicEx08Aut20.isCyclic.mp
  · exact h24 ∘ autOfCyclicEx08Aut24.isCyclic.mp
  · exact hother ∘ autOfCyclicEx08Aut30.isCyclic.mp


private def acExPrimitive (n g : ℕ) : Prop :=
  ∃ h : g.Coprime n, orderOf (ZMod.unitOfCoprime g h) = n.totient

private theorem acExDoublePrimitiveIff {n g : ℕ} (hn : Nat.Coprime 2 n) :
    acExPrimitive (2 * n) g ↔ Odd g ∧ acExPrimitive n g := by
  have preserve (h : g.Coprime (2*n)) (h' : g.Coprime n) :
      acExDoubleOdd n hn (ZMod.unitOfCoprime g h) = ZMod.unitOfCoprime g h' := by
    apply Units.ext
    change ((ZMod.chineseRemainder hn) (g : ZMod (2*n))).2 = (g : ZMod n)
    rw [map_natCast]
    rfl
  have tot : Nat.totient (2 * n) = n.totient := by
    rw [Nat.totient_mul hn, Nat.totient_two, one_mul]
  constructor
  · intro ⟨h, hor⟩
    obtain ⟨h2, hn'⟩ := Nat.coprime_mul_iff_right.mp h
    refine ⟨Nat.coprime_two_right.mp h2, ⟨hn', ?_⟩⟩
    rw [← preserve h hn', (acExDoubleOdd n hn).orderOf_eq, hor, tot]
  · intro ⟨hodd, h, hor⟩
    let h' : g.Coprime (2*n) := Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr hodd,h⟩
    exact ⟨h', by rw [← (acExDoubleOdd n hn).orderOf_eq, preserve h' h, hor, tot]⟩

private theorem acExLiftByPrimitiveCriterion (p g e : ℕ) (hp : p.Prime) (odd : p ≠ 2)
    (he : 1 ≤ e) (hcop : g.Coprime p)
    (hbase : orderOf (ZMod.unitOfCoprime g hcop) = p-1)
    (hbad : (g : ZMod (p^2)) ^ (p-1) ≠ 1) :
    orderOf (ZMod.unitOfCoprime g (hcop.pow_right e)) = (p^e).totient := by
  let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hrep : (ZMod.unitOfCoprime g hcop : ZMod p) = ((g : ℤ) : ZMod p) := by
    rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
  rw [← Int.cast_natCast] at hbad
  obtain ⟨u, hu, ord⟩ := primitiveLiftByExactOrder p hp odd g _ hbase hrep hbad e he
  have same : ZMod.unitOfCoprime g (hcop.pow_right e) = u := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, hu, Int.cast_natCast]
  rw [same, ord, acExCardU]

private def acExThreeMod5 : acExU 5 := ZMod.unitOfCoprime 3 (by decide)
private def acExFiveMod3 : acExU 3 := ZMod.unitOfCoprime 5 (by decide)

theorem autOfCyclicEx05BaseTests :
    (3 : ZMod 5)^1 = 3 ∧ (3 : ZMod 5)^2 = 4 ∧ (3 : ZMod 5)^3 = 2 ∧
    (3 : ZMod 5)^4 = 1 ∧ (3 : ZMod 25)^4 = 6 ∧ (3 : ZMod 25)^4 ≠ 1 ∧
    (5 : ZMod 3) = 2 ∧ (5 : ZMod 9)^2 ≠ 1 := by decide

private theorem acExThreeMod5Order : orderOf acExThreeMod5 = 4 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExFiveMod3Order : orderOf acExFiveMod3 = 2 := by
  apply acExOrderByResidues (hd := by decide) <;> decide

private theorem acExPrimitiveOneOnly {n : ℕ} (h : n.totient ≠ 1) :
    ¬ acExPrimitive n 1 := by
  rintro ⟨hc, hg⟩
  have hunit : ZMod.unitOfCoprime 1 hc = 1 := Units.ext (by simp [ZMod.coe_unitOfCoprime])
  rw [hunit, orderOf_one] at hg
  exact h hg.symm

-- Exercise 05: use the residue test to lift, then drop the trivial factor modulo two.
theorem autOfCyclicEx05LeastPrimitiveRoots :
    acExPrimitive 50 3 ∧ (∀ g, 0 < g → g < 3 → ¬ acExPrimitive 50 g) ∧
      acExPrimitive 54 5 ∧ (∀ g, 0 < g → g < 5 → ¬ acExPrimitive 54 g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (acExDoublePrimitiveIff (n := 25) (by decide)).mpr
    exact ⟨by decide, ⟨by decide, acExLiftByPrimitiveCriterion 5 3 2 (by decide)
      (by decide) (by decide) (by decide) acExThreeMod5Order (by decide)⟩⟩
  · intro g h0 h3
    interval_cases g
    · exact acExPrimitiveOneOnly (by decide)
    · rintro ⟨hc, _⟩
      exact (by decide : ¬ Nat.Coprime 2 50) hc
  · apply (acExDoublePrimitiveIff (n := 27) (by decide)).mpr
    exact ⟨by decide, ⟨by decide, acExLiftByPrimitiveCriterion 3 5 3 (by decide)
      (by decide) (by decide) (by decide) acExFiveMod3Order (by decide)⟩⟩
  · intro g h0 h5
    interval_cases g
    · exact acExPrimitiveOneOnly (by decide)
    · rintro ⟨hc, _⟩
      exact (by decide : ¬ Nat.Coprime 2 54) hc
    · rintro ⟨hc, _⟩
      exact (by decide : ¬ Nat.Coprime 3 54) hc
    · rintro ⟨hc, _⟩
      exact (by decide : ¬ Nat.Coprime 4 54) hc

-- Exercise 06: order two modulo three, but its square already fails the modulus-nine test.
theorem autOfCyclicEx06TwoEveryPower (e : ℕ) (he : 1 ≤ e) :
    orderOf (ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right e)) =
      2 * 3^(e-1) := by
  have h := acExLiftByPrimitiveCriterion 3 2 e (by decide) (by decide) he (by decide)
    acExTwo3Order (by decide)
  rw [h, Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega), mul_comm]

theorem autOfCyclicEx06ModNinePowers :
    (2 : ZMod 9)^1 = 2 ∧ (2 : ZMod 9)^2 = 4 ∧ (2 : ZMod 9)^3 = 8 ∧
      (2 : ZMod 9)^4 = 7 ∧ (2 : ZMod 9)^5 = 5 ∧ (2 : ZMod 9)^6 = 1 ∧
      (2 : ZMod 9)^2 ≠ 1 := by decide


theorem autOfCyclicEx04CongruenceForm (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (e : ℕ) (x : ℤ) (hx : (x : ZMod (p^e)) ^ 2 = 1) :
    (x : ZMod (p^e)) = 1 ∨ (x : ZMod (p^e)) = -1 := by
  have div : ((p^e : ℕ) : ℤ) ∣ x ^ 2 - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [hx, sub_self])
  rw [Nat.cast_pow] at div
  rcases autOfCyclicEx04RootsByDifference p hp hodd e x div with hm | hp
  · left
    rw [← Nat.cast_pow] at hm
    have hm' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
    push_cast at hm'
    exact sub_eq_zero.mp hm'
  · right
    rw [← Nat.cast_pow] at hp
    have hp' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
    push_cast at hp'
    exact eq_neg_of_add_eq_zero_left hp'

noncomputable def autOfCyclicEx07WithC6 :
    acExU 360 ≃* (acExCycles 2 × acExCycles 2) × acExCycles 6 × acExCycles 4 :=
  acExCRT360.trans (acExKlein8.prodCongr (acExU9Cycle.prodCongr acExU5Cycle))

noncomputable def autOfCyclicEx07WithC12 :
    acExU 360 ≃* (acExCycles 2 × acExCycles 2) × acExCycles 2 × acExCycles 12 :=
  autOfCyclicEx07PrimePowerFactorsConcrete.trans ((MulEquiv.refl _).prodCongr
    ((MulEquiv.prodAssoc : (acExCycles 2 × acExCycles 3) × acExCycles 4 ≃* _).trans ((MulEquiv.refl _).prodCongr
      ((acExCCRT (m := 3) (n := 4) (by decide)).symm))))

theorem autOfCyclicEx07SixteenRepresentatives :
    Nat.card {x : Fin 360 // ((x.val : ℕ) : ZMod 360)^2 = 1} = 16 := by
  let e : Fin 360 ≃ ZMod 360 := (ZMod.finEquiv 360).toEquiv
  have eval (x : Fin 360) : e x = (x.val : ZMod 360) := by
    exact (Fin.cast_val_eq_self x).symm
  let r : {x : Fin 360 // ((x.val : ℕ) : ZMod 360)^2 = 1} ≃ acExRootSet (ZMod 360) :=
    Equiv.subtypeEquiv e fun x => by
      change ((x.val : ℕ) : ZMod 360) ^ 2 = 1 ↔ (e x) ^ 2 = 1
      rw [eval]
  rw [Nat.card_congr r, autOfCyclicEx07SixteenRoots]

theorem autOfCyclicEx07NotCyclic : ¬ IsCyclic (acExU 360) := by
  intro hc
  obtain ⟨x, order⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  rw [autOfCyclicEx07CountUnits] at order
  have dvd := autOfCyclicEx07LargestOrder.1 x
  rw [order] at dvd
  exact (by decide : ¬ 96 ∣ 12) dvd

theorem autOfCyclicEx10OriginalStepAtPositiveIndex (k : ℕ) (hk : 1 ≤ k)
    (u : ℤ) (hu : Odd u) : Odd (u + 2 ^ k * u ^ 2) := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 1 := ⟨k-1, by omega⟩
  have he : Even ((2 : ℤ) ^ (l+1)) := by
    rw [pow_succ]
    exact (by decide : Even (2 : ℤ)).mul_left _
  exact hu.add_even (he.mul_right _)

end

section

open Subgroup
open scoped Nat

theorem acLateUniqueOrderTwo {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have d := orderOf_dvd_card (x := x)
  rw [hx] at d
  have card : ({a : G | orderOf a = 2} : Finset G).card = 1 :=
    (IsCyclic.card_orderOf_eq_totient d).trans (by decide)
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have mx : x ∈ ({a : G | orderOf a = 2} : Finset G) := by simpa
  have my : y ∈ ({a : G | orderOf a = 2} : Finset G) := by simpa
  rw [hz,Finset.mem_singleton] at mx my
  exact mx.trans my.symm

private theorem ac11UnitNegOneDifferent {n : ℕ} (h : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro eq
  have r : (-1 : ZMod n) = 1 := congrArg (fun u : (ZMod n)ˣ => u.val) eq
  rcases ZMod.neg_one_eq_one_iff.mp r with hh | hh <;> omega

theorem acLateOrderNegOne {n : ℕ} (h : 3 ≤ n) : orderOf (-1 : (ZMod n)ˣ) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime (hg1 := ac11UnitNegOneDifferent h)
  simp [pow_two]

noncomputable def acLateUnitsCRT {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private theorem ac11Factorisation {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (diff : p ≠ q) (dp : p ∣ n) (dq : q ∣ n) :
    ∃ a b m : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n = p^a*(q^b*m) ∧
      (p^a).Coprime (q^b*m) ∧ (q^b).Coprime m := by
  let a := n.factorization p
  let k := ordCompl[p] n
  let b := k.factorization q
  let m := ordCompl[q] k
  have hk : k ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have dq' : q ∣ k := Nat.dvd_ordCompl_of_dvd_not_dvd dq (fun h => diff ((hq.dvd_iff_eq hp.ne_one).mp h).symm)
  have nx : p^a*k=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have kx : q^b*m=k := Nat.ordProj_mul_ordCompl_eq_self k q
  have aPos : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn).mp dp
  have bPos : 1 ≤ b := (hq.dvd_iff_one_le_factorization hk).mp dq'
  exact ⟨a,b,m,aPos,bPos,by rw [kx,nx],
    kx.symm ▸ (Nat.coprime_ordCompl hp hn).pow_left _,(Nat.coprime_ordCompl hq hk).pow_left _⟩

theorem acExercise11TwoOddPrimesGiveDistinctInvolutions {n p q : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (diff : p ≠ q) (dp : p ∣ n) (dq : q ∣ n) :
    (∃ x y : (ZMod n)ˣ, orderOf x = 2 ∧ orderOf y = 2 ∧ x ≠ y) ∧
      ¬ IsCyclic (ZMod n)ˣ := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨a,b,m,ha,hb,eq,hcop,hcop'⟩ := ac11Factorisation hn hp hq diff dp dq
  let e : (ZMod n)ˣ ≃* (ZMod (p^a))ˣ × ((ZMod (q^b))ˣ × (ZMod m)ˣ) :=
    (eq ▸ (acLateUnitsCRT hcop : (ZMod (p^a*(q^b*m)))ˣ ≃* _)).trans
      (MulEquiv.prodCongr (MulEquiv.refl _) (acLateUnitsCRT hcop'))
  have pp : 3 ≤ p^a := by
    have := hp.two_le
    obtain ⟨r, hr⟩ := hpo
    have lb : 3 ≤ p := by omega
    exact lb.trans (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have qq : 3 ≤ q^b := by
    have := hq.two_le
    obtain ⟨r, hr⟩ := hqo
    have lb : 3 ≤ q := by omega
    exact lb.trans (by simpa using Nat.pow_le_pow_right hq.pos hb)
  let x : (ZMod (p^a))ˣ × ((ZMod (q^b))ˣ × (ZMod m)ˣ) := (-1,1,1)
  let y : (ZMod (p^a))ˣ × ((ZMod (q^b))ˣ × (ZMod m)ˣ) := (1,-1,1)
  have different : x ≠ y := fun h => ac11UnitNegOneDifferent pp (congrArg Prod.fst h)
  have ox : orderOf x = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by simp [x,pow_two]) (fun h => ac11UnitNegOneDifferent pp (congrArg Prod.fst h))
  have oy : orderOf y = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by simp [y,pow_two])
      (fun h => ac11UnitNegOneDifferent qq (congrArg (fun z => z.2.1) h))
  have ox' : orderOf (e.symm x) = 2 := (orderOf_injective e.symm.toMonoidHom e.symm.injective _).trans ox
  have oy' : orderOf (e.symm y) = 2 := (orderOf_injective e.symm.toMonoidHom e.symm.injective _).trans oy
  have distinct := fun h => different (e.symm.injective h)
  exact ⟨⟨_,_,ox',oy',distinct⟩,fun hc =>
    have : IsCyclic (ZMod n)ˣ := hc
    distinct (acLateUniqueOrderTwo ox' oy')⟩

private theorem ac12CyclicSquareOrderFour {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (w : G) (hw : orderOf w = 2) :
    (∃ x : G, x^2 = w) ↔ 4 ∣ Nat.card G := by
  have hwNontriv : w ≠ 1 := by
    intro eq
    simp [eq] at hw
  constructor
  · rintro ⟨x,hx⟩
    have x4 : x^4 = 1 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul,hx,← hw,pow_orderOf_eq_one]
    have div : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr x4
    have small : ¬ orderOf x ∣ 2 := fun hd => hwNontriv (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
    have four : orderOf x = 4 := by
      have test : ∀ i : Fin 5, i.val ∣ 4 → ¬ i.val ∣ 2 → i.val = 4 := by decide
      exact test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ div small
    exact four ▸ orderOf_dvd_natCard x
  · intro hn
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
    have hcard : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top hg
    let x := g^(Nat.card G/4)
    have ord : orderOf x = 4 := by
      have div := Nat.div_dvd_of_dvd hn
      dsimp [x]
      rw [orderOf_pow,hcard,Nat.gcd_eq_right div]
      obtain ⟨k,hk⟩ := hn
      have pos : 0 < k := by
        have := Nat.card_pos (α := G)
        omega
      rw [hk,Nat.mul_div_cancel_left _ (by decide : 0 < 4),Nat.mul_div_cancel _ pos]
    have o2 : orderOf (x^2) = 2 := by rw [orderOf_pow,ord]; decide
    exact ⟨x,acLateUniqueOrderTwo o2 hw⟩

theorem acExercise12MinusOneSquareIff {p e : ℕ} (hp : p.Prime) (po : Odd p) (he : 1 ≤ e) :
    (∃ x : ZMod (p^e), x^2 = -1) ↔ p % 4 = 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  let : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ne2 : p ≠ 2 := by
    obtain ⟨t,ht⟩ := po
    omega
  have lb : 3 ≤ p := by have := hp.two_le; omega
  have pp : 3 ≤ p^(a+1) := lb.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ a+1 by omega))
  let : IsCyclic (ZMod (p^(a+1)))ˣ := ZMod.isCyclic_units_of_prime_pow p hp ne2 _
  have lifts : (∃ x : ZMod (p^(a+1)), x^2 = -1) ↔
      ∃ x : (ZMod (p^(a+1)))ˣ, x^2 = -1 := by
    constructor
    · rintro ⟨x,hx⟩
      have inverse : x * (-x) = 1 := by rw [mul_neg,← pow_two,hx,neg_neg]
      let u : (ZMod (p^(a+1)))ˣ := ⟨x,-x,inverse,mul_comm x (-x) ▸ inverse⟩
      exact ⟨u,Units.ext hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x.val, congrArg (fun u : (ZMod (p^(a+1)))ˣ => u.val) hx⟩
  rw [lifts,ac12CyclicSquareOrderFour _ (acLateOrderNegOne pp),Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ hp]
  have oc : (4 : ℕ).Coprime (p^a) := by
    have cp : Nat.Coprime 2 p := by
      rw [Nat.prime_two.coprime_iff_not_dvd]
      exact Odd.not_two_dvd_nat po
    convert (cp.pow_left 2).pow_right a using 1
  constructor
  · intro h
    have d := oc.dvd_of_dvd_mul_left h
    omega
  · intro h
    exact dvd_mul_of_dvd_right (by omega : 4 ∣ p-1) _

theorem acExercise12AtTwo :
    (∃ x : ZMod 2, x^2 = -1) ∧ ¬ ∃ x : ZMod 4, x^2 = -1 := by decide

end

section

open Subgroup
open scoped Nat

private theorem ac13SquaringDescends {m n : ℕ} [NeZero n] (h : m ∣ n)
    (sq : ∀ u : (ZMod n)ˣ, u^2 = 1) : ∀ u : (ZMod m)ˣ, u^2 = 1 := by
  intro u
  obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective h u
  rw [← map_pow,sq,map_one]

private theorem ac13OddLocal {p a : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (ha : 1 ≤ a)
    (sq : ∀ u : (ZMod (p^a))ˣ, u^2 = 1) : p = 3 ∧ a = 1 := by
  let : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod (p^a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp h2 a
  obtain ⟨c,hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (ZMod (p^a))ˣ)
  have size := orderOf_dvd_iff_pow_eq_one.mpr (sq c)
  rw [orderOf_eq_card_of_zpowers_eq_top hc,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp ha] at size
  have large := hp.two_le
  have pos : 0 < p-1 := by omega
  have base := Nat.le_mul_of_pos_left (p-1) (pow_pos hp.pos (a-1))
  have top := Nat.le_of_dvd (by decide : 0 < 2) size
  have eq : p = 3 := by omega
  refine ⟨eq,?_⟩
  by_contra! ane
  have lower : p ≤ p^(a-1) := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ a-1 by omega)
  rw [eq] at lower top
  omega

private theorem ac13TwoLocal {a : ℕ} (sq : ∀ u : (ZMod (2^a))ˣ, u^2 = 1) : a ≤ 3 := by
  by_contra! contra
  let u := nearOneUnit 2 Nat.prime_two 2 (by decide) (fun _ => by decide) 1 (by decide) a (by omega)
  have bound := orderOf_dvd_iff_pow_eq_one.mpr (sq u)
  change orderOf (nearOneUnit 2 Nat.prime_two 2 (by decide) (fun _ => by decide) 1 (by decide) a (by omega)) ∣ 2 at bound
  rw [orderOfUnitNearOneByExactPower] at bound
  have one : 4 ≤ 2^(a-2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ a-2 by omega)
  have top := Nat.le_of_dvd (by decide : 0 < 2) bound
  omega

private theorem ac13Factorization24 :
    (24 : ℕ).factorization = Finsupp.single 2 3 + Finsupp.single 3 1 := by
  have two : Nat.Prime 2 := by decide
  have three : Nat.Prime 3 := by decide
  rw [show (24 : ℕ) = 2^3*3 by decide,
    Nat.factorization_mul (by decide : (2:ℕ)^3 ≠ 0) three.ne_zero,
    two.factorization_pow,three.factorization]

theorem acExercise13AllSquaresOneIffDivides24 {n : ℕ} (hn : n ≠ 0) :
    (∀ u : (ZMod n)ˣ, u^2 = 1) ↔ n ∣ 24 := by
  let : NeZero n := ⟨hn⟩
  constructor
  · intro sq
    apply (Nat.factorization_le_iff_dvd hn (by decide : (24:ℕ) ≠ 0)).mp
    intro p
    have d := Nat.ordProj_dvd n p
    have test := ac13SquaringDescends d sq
    rw [ac13Factorization24,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
    by_cases h : p = 2
    · subst p
      simp only [show (3:ℕ) ≠ 2 by decide,ite_false,add_zero]
      exact ac13TwoLocal test
    · by_cases hp : p.Prime
      · by_cases zero : n.factorization p = 0
        · rw [zero]; exact Nat.zero_le _
        · obtain ⟨rfl,a⟩ := ac13OddLocal hp h (Nat.pos_of_ne_zero zero) test
          simp [a]
      · rw [Nat.factorization_eq_zero_of_not_prime n hp]
        exact Nat.zero_le _
  · intro d
    have sq : ∀ u : (ZMod 24)ˣ, u^2 = 1 := by decide
    exact ac13SquaringDescends d sq

noncomputable def acLateUnitsToAut (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ≃* MulAut (Multiplicative (ZMod n)) := by
  let : IsCyclic (Multiplicative (ZMod n)) := inferInstance
  have card : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
  have e := (IsCyclic.mulAutMulEquiv (G := Multiplicative (ZMod n))).symm
  rw [card] at e
  exact e

theorem acExercise13AllAutomorphismsSquareToOne {n : ℕ} (hn : n ≠ 0) :
    (∀ f : MulAut (Multiplicative (ZMod n)), f^2 = 1) ↔ n ∣ 24 := by
  let : NeZero n := ⟨hn⟩
  let e := acLateUnitsToAut n
  rw [← acExercise13AllSquaresOneIffDivides24 hn]
  constructor
  · intro h u
    apply e.injective
    rw [map_pow,map_one,h]
  · intro h f
    obtain ⟨u,rfl⟩ := e.surjective f
    rw [← map_pow,h,map_one]

private theorem ac14CardUnits (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

private theorem ac14FourKlein {G : Type*} [Group G] [Finite G] (card : Nat.card G = 4)
    (h : ¬ IsCyclic G) : IsKleinFour G := by
  have sq (x : G) : x^2 = 1 := by
    have d := orderOf_dvd_natCard x
    rw [card] at d
    have test : ∀ i : Fin 5, i.val ∣ 4 → i.val ∣ 2 ∨ i.val = 4 := by decide
    rcases test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d with yes | no
    · exact orderOf_dvd_iff_pow_eq_one.mp yes
    · exact (h (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,no.trans card.symm⟩)).elim
  have exp := Monoid.exponent_dvd.mpr (fun x => orderOf_dvd_iff_pow_eq_one.mpr (sq x))
  have notOne : Monoid.exponent G ≠ 1 := by
    intro one
    have trivial : Subsingleton G := ⟨fun x y =>
      have hx : x = 1 := by simpa [one] using Monoid.pow_exponent_eq_one x
      have hy : y = 1 := by simpa [one] using Monoid.pow_exponent_eq_one y
      hx.trans hy.symm⟩
    exact (by decide : (4 : ℕ) ≠ 1) (card.symm.trans Nat.card_unique)
  exact ⟨card,((Nat.dvd_prime Nat.prime_two).mp exp).resolve_left notOne⟩

private theorem ac14SixCyclic {G : Type*} [CommGroup G] [Finite G] (card : Nat.card G = 6) :
    IsCyclic G := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [card]; decide)
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [card]; decide)
  have eq := (Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx,hy]; decide)
  exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x*y,by rw [eq,hx,hy,card]⟩

theorem acExercise14AllSmallerEvenAbelianRealised {G : Type*} [CommGroup G] [Finite G]
    (even : Even (Nat.card G)) (small : Nat.card G < 8) :
    ∃ n : ℕ, Nonempty (G ≃* MulAut (Multiplicative (ZMod n))) := by
  have pos := Nat.card_pos (α := G)
  have cases : Nat.card G = 2 ∨ Nat.card G = 4 ∨ Nat.card G = 6 := by
    obtain ⟨k,hk⟩ := even
    omega
  have realise (n : ℕ) [NeZero n] (hg : IsCyclic G) (hu : IsCyclic (ZMod n)ˣ)
      (size : Nat.card G = n.totient) : Nonempty (G ≃* MulAut (Multiplicative (ZMod n))) := by
    let := hg
    let := hu
    exact ⟨(mulEquivOfCyclicCardEq (size.trans (ac14CardUnits n).symm)).trans (acLateUnitsToAut n)⟩
  rcases cases with two | four | six
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨3,realise 3 (isCyclic_of_prime_card two) (ZMod.isCyclic_units_prime (by decide)) (two.trans (by decide))⟩
  · by_cases cg : IsCyclic G
    · exact ⟨5,realise 5 cg (ZMod.isCyclic_units_prime (by decide)) (four.trans (by decide))⟩
    · let : IsKleinFour G := ac14FourKlein four cg
      let : IsKleinFour (ZMod 8)ˣ := ac14FourKlein (by rw [ac14CardUnits]; decide) ZMod.not_isCyclic_units_eight
      obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := G) (G₂ := (ZMod 8)ˣ)
      exact ⟨8,⟨e.trans (acLateUnitsToAut 8)⟩⟩
  · exact ⟨7,realise 7 (ac14SixCyclic six) (ZMod.isCyclic_units_prime (by decide)) (six.trans (by decide))⟩

theorem acExercise14CyclicEightNotRealised
    (totientCases : ∀ n : ℕ, n.totient = 8 → n = 15 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 30)
    (n : ℕ) [NeZero n] : ¬ Nonempty (MulAut (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod 8)) := by
  rintro ⟨e⟩
  let e' := (acLateUnitsToAut n).trans e
  have card := Nat.card_congr e'.toEquiv
  change Nat.card (ZMod n)ˣ = Nat.card (ZMod 8) at card
  rw [ac14CardUnits,Nat.card_zmod] at card
  have cy : IsCyclic (ZMod n)ˣ := e'.isCyclic.mpr inferInstance
  rcases totientCases n card with rfl | rfl | rfl | rfl | rfl
  · exact (ZMod.not_isCyclic_units_of_mul_coprime 3 5 ⟨1,rfl⟩ (by decide) ⟨2,rfl⟩ (by decide) (by decide)) cy
  · exact ((ZMod.isCyclic_units_two_pow_iff 4).mp cy |> (by decide : ¬ 4 ≤ 2))
  · exact (by decide : ¬ ((5 : ℕ) = 0 ∨ 5 = 1)) ((ZMod.isCyclic_units_four_mul_iff 5).mp cy)
  · let := cy
    exact ZMod.not_isCyclic_units_eight (isCyclic_of_surjective _ (ZMod.unitsMap_surjective (by decide : 8 ∣ 24)))
  · let := cy
    exact (ZMod.not_isCyclic_units_of_mul_coprime 3 5 ⟨1,rfl⟩ (by decide) ⟨2,rfl⟩
      (by decide) (by decide)) (isCyclic_of_surjective _ (ZMod.unitsMap_surjective (by decide : 15 ∣ 30)))

end

section

open Finset Subgroup
open scoped BigOperators Nat

noncomputable def acExercise18Roots (n k : ℕ) := Nat.card {x : ZMod n // x^k = 1}

private noncomputable def ac18RootsAsUnits (n : ℕ) :
    {x : ZMod n // x^2 = 1} ≃ {u : (ZMod n)ˣ // u^2 = 1} where
  toFun x := ⟨⟨x.val,x.val,by simpa only [pow_two] using x.property,by simpa only [pow_two] using x.property⟩,
    Units.ext x.property⟩
  invFun u := ⟨u.val.val,congrArg Units.val u.property⟩
  left_inv x := Subtype.ext rfl
  right_inv u := Subtype.ext (Units.ext rfl)

theorem acExercise18RootsMultiply {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    acExercise18Roots (m*n) k = acExercise18Roots m k * acExercise18Roots n k := by
  let e := ZMod.chineseRemainder h
  let f : {x : ZMod (m*n) // x^k = 1} ≃
      ({x : ZMod m // x^k = 1} × {x : ZMod n // x^k = 1}) := by
    refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
    · intro x
      have ex : e x.val ^ k = 1 := by rw [← map_pow,x.property,map_one]
      exact ⟨⟨(e x.val).1,congrArg Prod.fst ex⟩,⟨(e x.val).2,congrArg Prod.snd ex⟩⟩
    · intro u
      refine ⟨e.symm (u.1.val,u.2.val),?_⟩
      apply e.injective
      rw [map_pow,map_one,e.apply_symm_apply]
      exact Prod.ext u.1.property u.2.property
    · intro x
      exact Subtype.ext (e.symm_apply_apply _)
    · intro u
      exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _)))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _)))
  exact (Nat.card_congr f).trans (Nat.card_prod _ _)

private theorem ac18OddPrimePower (p a : ℕ) (hp : p.Prime) (po : Odd p) (ha : 0 < a) :
    acExercise18Roots (p^a) 2 = 2 := by
  have large : 3 ≤ p^a := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := po
    have lb : 3 ≤ p := by omega
    exact lb.trans (by simpa using Nat.pow_le_pow_right hp.pos ha)
  let : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have not2 : p ≠ 2 := by
    obtain ⟨k,hk⟩ := po
    omega
  let : IsCyclic (ZMod (p^a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp not2 _
  have minus := acLateOrderNegOne large
  let e : Bool ≃ {u : (ZMod (p^a))ˣ // u^2 = 1} := Equiv.ofBijective
    (fun b => if b then ⟨-1,by simp [pow_two]⟩ else ⟨1,by simp⟩) (by
      have ne : (-1 : (ZMod (p^a))ˣ) ≠ 1 := by
        intro h
        simp [h] at minus
      constructor
      · intro x y he
        cases x <;> cases y <;> try rfl
        · exact (ne (congrArg Subtype.val he).symm).elim
        · exact (ne (congrArg Subtype.val he)).elim
      · rintro ⟨u,hu⟩
        by_cases h : u = 1
        · exact ⟨false,Subtype.ext h.symm⟩
        · have ord : orderOf u = 2 := orderOf_eq_prime (p := 2) hu h
          exact ⟨true,Subtype.ext (acLateUniqueOrderTwo minus ord)⟩)
  unfold acExercise18Roots
  rw [Nat.card_congr (ac18RootsAsUnits _),← Nat.card_congr e,Nat.card_eq_fintype_card]
  rfl

theorem acExercise18OddPart (m : ℕ) (h : Odd m) :
    acExercise18Roots m 2 = 2^m.primeFactors.card := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at h
  | one =>
    simp only [Nat.primeFactors_one,Finset.card_empty,pow_zero]
    have : Unique {x : ZMod 1 // x^2 = 1} := ⟨⟨1,by simp⟩,fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  | prime_pow_mul m p a hp hnot ha ih =>
    have oddM : Odd m := (Nat.odd_mul.mp h).2
    have oddPower : Odd (p^a) := (Nat.odd_mul.mp h).1
    have oddP : Odd p := by
      by_contra ht
      have even := Nat.not_odd_iff_even.mp ht
      exact (Nat.not_even_iff_odd.mpr oddPower) (even.pow_of_ne_zero ha.ne')
    have posM := oddM.pos
    have cop : (p^a).Coprime m := ((hp.coprime_iff_not_dvd).mpr hnot).pow_left _
    have pf : (p^a*m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) posM.ne',
        Nat.primeFactors_prime_pow ha.ne' hp]
      simp
    rw [acExercise18RootsMultiply cop,ac18OddPrimePower p a hp oddP ha,ih oddM,pf,
      Finset.card_insert_of_notMem (fun hm => hnot (Nat.dvd_of_mem_primeFactors hm)),pow_succ,mul_comm]

theorem acExercise18ClosedFormula
    (twoPower : ∀ a : ℕ, acExercise18Roots (2^a) 2 = if a ≤ 1 then 1 else if a = 2 then 2 else 4)
    (a m : ℕ) (hm : Odd m) :
    acExercise18Roots (2^a*m) 2 =
      2^m.primeFactors.card * (if a ≤ 1 then 1 else if a = 2 then 2 else 4) := by
  have cop : (2^a).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left _
  rw [acExercise18RootsMultiply cop,twoPower,acExercise18OddPart m hm,mul_comm]

private def ac18CountByRepresentatives (n : ℕ) :
    Finset ℕ := (range n).filter (fun x => x^2 % n = 1%n)

theorem acExercise18Table :
    (List.range 24).map (fun i => (ac18CountByRepresentatives (i+1)).card) =
      [1,1,2,2,2,2,2,4,2,2,2,4,2,2,4,4,2,2,2,4,4,2,2,8] := by decide

theorem acExercise18RepresentativeCount (n : ℕ) [NeZero n] :
    acExercise18Roots n 2 = (ac18CountByRepresentatives n).card := by
  let e : {x : ZMod n // x^2 = 1} ≃ (ac18CountByRepresentatives n) := by
    refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
    · intro x
      refine ⟨x.val.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),?_⟩⟩
      have eq := congrArg ZMod.val x.property
      rw [← ZMod.natCast_zmod_val x.val,← Nat.cast_pow,ZMod.val_natCast] at eq
      exact eq.trans (show (1 : ZMod n).val = 1%n by simpa only [Nat.cast_one] using ZMod.val_natCast n 1)
    · intro y
      refine ⟨(y.val : ZMod n),?_⟩
      rw [← Nat.cast_pow,← Nat.cast_one,ZMod.natCast_eq_natCast_iff]
      exact (Finset.mem_filter.mp y.property).2
    · intro x
      exact Subtype.ext (ZMod.natCast_zmod_val _)
    · intro y
      exact Subtype.ext (ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp y.property).1))
  rw [acExercise18Roots,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem acExercise18GeneralAbelianCounterexample :
    Nat.card {x : Multiplicative (ZMod 3 × ZMod 3) // x^2 = 1} = 1 ∧
      ¬ IsCyclic (Multiplicative (ZMod 3 × ZMod 3)) := by
  have single : ∀ x : Multiplicative (ZMod 3 × ZMod 3), x^2 = 1 → x = 1 := by decide
  have cube : ∀ x : Multiplicative (ZMod 3 × ZMod 3), x^3 = 1 := by decide
  have card : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
    change Nat.card (ZMod 3 × ZMod 3) = 9
    simp
  constructor
  · have : Unique {x : Multiplicative (ZMod 3 × ZMod 3) // x^2 = 1} :=
      ⟨⟨1,by simp⟩,fun x => Subtype.ext (single x.val x.property)⟩
    exact Nat.card_unique
  · intro h
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
    have div := orderOf_dvd_iff_pow_eq_one.mpr (cube g)
    rw [orderOf_eq_card_of_zpowers_eq_top hg,card] at div
    exact (by decide : ¬ 9 ∣ 3) div

end

section

open Subgroup

private abbrev ac15Units (e : ℕ) := (ZMod (2^e))ˣ

private def ac15Reduce (e : ℕ) (he : 3 ≤ e) : ac15Units e →* (ZMod 8)ˣ :=
  ZMod.unitsMap (show 8 ∣ 2^e from pow_dvd_pow 2 he)

private theorem ac15OddSquareInteger (y : ℤ) (odd : Odd y) : (8 : ℤ) ∣ y^2-1 := by
  obtain ⟨a,rfl⟩ := odd
  have two : (2 : ℤ) ∣ a*(a+1) := by
    have options := Int.emod_two_eq_zero_or_one a
    rcases options with even | odd
    · exact dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr even) _
    · have h : (a+1)%2=0 := by omega
      exact dvd_mul_of_dvd_right (Int.dvd_iff_emod_eq_zero.mpr h) _
  obtain ⟨k,hk⟩ := two
  exact ⟨k,by linear_combination 4*hk⟩

private theorem ac15RangeOfSquares (e : ℕ) (he : 3 ≤ e) :
    (powMonoidHom (α := ac15Units e) 2).range = zpowers ((ZMod.unitFive : ac15Units e)^2) := by
  ext u
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨⟨b,i⟩,lift⟩ := (signedFiveEquivalenceByCounting e he).surjective x
    change signedFiveUnit e b i.val = x at lift
    change x^2 = u at hx
    rw [← lift] at hx
    refine ⟨i.val,?_⟩
    change ((ZMod.unitFive : ac15Units e)^2)^(i.val : ℤ) = u
    rw [zpow_natCast]
    calc
      _ = (signedFiveUnit e b i.val)^2 := by
        cases b <;> simp [signedFiveUnit,← pow_mul,Nat.mul_comm]
      _ = _ := hx
  · rintro ⟨i,hi⟩
    refine ⟨(ZMod.unitFive : ac15Units e)^i,?_⟩
    change ((ZMod.unitFive : ac15Units e)^i)^2 = u
    change ((ZMod.unitFive : ac15Units e)^2)^i = u at hi
    calc
      _ = ((ZMod.unitFive : ac15Units e)^i)^(2 : ℤ) := rfl
      _ = ((ZMod.unitFive : ac15Units e)^(2 : ℤ))^i := by rw [← zpow_mul,← zpow_mul,mul_comm]
      _ = u := hi

private theorem ac15SquareImageCard (e : ℕ) (he : 3 ≤ e) :
    Nat.card (powMonoidHom (α := ac15Units e) 2).range = 2^(e-3) := by
  rw [ac15RangeOfSquares e he,Nat.card_zpowers,orderOf_pow,orderOfFiveByExactPower e (by omega)]
  have dvd : 2 ∣ 2^(e-2) := dvd_pow_self 2 (by omega)
  rw [Nat.gcd_eq_right dvd,show e-2=(e-3)+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem ac15TargetCard (e : ℕ) (he : 3 ≤ e) :
    Nat.card (ac15Reduce e he).ker = 2^(e-3) := by
  let : NeZero (2^e : ℕ) := ⟨by positivity⟩
  have onto := ZMod.unitsMap_surjective (show 8 ∣ 2^e from pow_dvd_pow 2 he)
  let f := ac15Reduce e he
  let eq := QuotientGroup.quotientKerEquivOfSurjective f onto
  have index : f.ker.index = 4 := by
    rw [Subgroup.index_eq_card,Nat.card_congr eq.toEquiv,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    decide
  have count := f.ker.index_mul_card
  rw [index,Nat.card_eq_fintype_card (α := ac15Units e),ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_two (by omega),show (2 : ℕ)-1=1 by decide,mul_one,
    show e-1=(e-3)+2 by omega,pow_add,show (2 : ℕ)^2=4 by decide] at count
  change Nat.card f.ker = 2^(e-3)
  omega

theorem acExercise15SquaresExactlyReduceToOne (e : ℕ) (he : 3 ≤ e) :
    (powMonoidHom (α := ac15Units e) 2).range = (ac15Reduce e he).ker := by
  have inc : (powMonoidHom (α := ac15Units e) 2).range ≤ (ac15Reduce e he).ker := by
    rintro u ⟨x,rfl⟩
    change (ac15Reduce e he) (x^2) = 1
    rw [map_pow]
    exact (by decide : ∀ a : (ZMod 8)ˣ, a^2=1) _
  have card : Nat.card (powMonoidHom (α := ac15Units e) 2).range =
      Nat.card (ac15Reduce e he).ker := (ac15SquareImageCard e he).trans (ac15TargetCard e he).symm
  let : NeZero (2^e : ℕ) := ⟨by positivity⟩
  exact Subgroup.eq_of_le_of_card_ge inc card.ge

private def ac15FibreEquivalence {G : Type*} [CommGroup G] (u : G) :
    {x : G // x^2 = u^2} ≃ {x : G // x^2 = 1} where
  toFun x := ⟨u⁻¹*x.val,by rw [mul_pow,inv_pow,x.property,inv_mul_cancel]⟩
  invFun x := ⟨u*x.val,by rw [mul_pow,x.property,mul_one]⟩
  left_inv x := Subtype.ext (mul_inv_cancel_left u x.val)
  right_inv x := Subtype.ext (inv_mul_cancel_left u x.val)

theorem acExercise15FourRootsOfEachSquare (e : ℕ)
    (u : ac15Units e)
    (count : Nat.card {x : ZMod (2^e) // x^2=1} = 4) :
    Nat.card {x : ZMod (2^e) // x^2=(u.val)^2} = 4 := by
  let e1 : {x : ZMod (2^e) // x^2=(u.val)^2} ≃ {x : ac15Units e // x^2=u^2} :=
    { toFun := fun x => ⟨⟨x.val,x.val*(u⁻¹).val^2,by
          rw [← mul_assoc,← pow_two,x.property,← mul_pow,← Units.val_mul,mul_inv_cancel,Units.val_one,one_pow],
          by
            rw [mul_assoc, mul_comm ((u⁻¹).val^2) x.val, ← mul_assoc,← pow_two,x.property,
              ← mul_pow,← Units.val_mul,mul_inv_cancel,Units.val_one,one_pow]⟩,
          Units.ext x.property⟩
      invFun := fun x => ⟨x.val.val,congrArg Units.val x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  exact (Nat.card_congr (e1.trans ((ac15FibreEquivalence u).trans (ac18RootsAsUnits _).symm))).trans count

end

section

open Subgroup Finset
open scoped BigOperators Nat

theorem acExercise18LargeTwoPower (e : ℕ) (he : 3 ≤ e) :
    acExercise18Roots (2^e) 2 = 4 := by
  let half : Fin (2^(e-2)) := ⟨2^(e-3),by
    rw [show e-2=(e-3)+1 by omega,pow_succ']
    have pos : 0 < (2:ℕ)^(e-3) := by positivity
    omega⟩
  let zero : Fin (2^(e-2)) := ⟨0,by positivity⟩
  have ne : zero ≠ half := by
    intro eq
    have same := congrArg Fin.val eq
    have : 0 < (2:ℕ)^(e-3) := by positivity
    change 0 = 2^(e-3) at same
    omega
  let pick : Bool → Fin (2^(e-2)) := fun b => if b then half else zero
  let F : Bool × Bool → {u : ac15Units e // u^2=1} :=
    fun z => ⟨signedFiveUnit e z.1 (pick z.2).val,
      (signedFiveSquareIff e he _ _).mpr (by
        rcases z with ⟨_,b⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl)⟩
  have eq : ∀ a b : Bool, pick a = pick b → a=b := by
    intro a b h
    cases a <;> cases b <;> try rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ h
      have hh := congrArg (fun u : {u : ac15Units e // u^2=1} => u.val) h
      have pairs : (a,pick i) = (b,pick j) :=
        (signedFiveEquivalenceByCounting e he).injective hh
      have hf : a=b := congrArg (fun z : Bool × Fin (2^(e-2)) => z.1) pairs
      exact Prod.ext hf (eq i j (congrArg Prod.snd pairs))
    · rintro ⟨u,hu⟩
      obtain ⟨⟨b,i⟩,lift⟩ := (signedFiveEquivalenceByCounting e he).surjective u
      change signedFiveUnit e b i.val = u at lift
      have sq : signedFiveUnit e b i.val ^ 2 = 1 := lift.symm ▸ hu
      rcases (signedFiveSquareIff e he b i).mp sq with z | hf
      · have : i = zero := Fin.ext z
        refine ⟨(b,false),Subtype.ext ?_⟩
        change signedFiveUnit e b zero.val = u
        rw [← this]
        exact lift
      · have : i = half := Fin.ext hf
        refine ⟨(b,true),Subtype.ext ?_⟩
        change signedFiveUnit e b half.val = u
        rw [← this]
        exact lift
  unfold acExercise18Roots
  rw [Nat.card_congr (ac18RootsAsUnits _),← Nat.card_congr (Equiv.ofBijective F bij),Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]

theorem acExercise18TwoPower (e : ℕ) :
    acExercise18Roots (2^e) 2 = if e ≤ 1 then 1 else if e = 2 then 2 else 4 := by
  by_cases h : 3 ≤ e
  · rw [acExercise18LargeTwoPower e h]
    simp [show ¬e ≤ 1 by omega,show e ≠ 2 by omega]
  · have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · rw [acExercise18RepresentativeCount]
      decide
    · rw [acExercise18RepresentativeCount]
      decide
    · rw [acExercise18RepresentativeCount]
      decide

theorem acExercise18Formula (a m : ℕ) (hm : Odd m) :
    acExercise18Roots (2^a*m) 2 =
      2^m.primeFactors.card * (if a ≤ 1 then 1 else if a = 2 then 2 else 4) :=
  acExercise18ClosedFormula acExercise18TwoPower a m hm

theorem acExercise18AtMostTwoCondition (a m : ℕ) (hm : Odd m) :
    acExercise18Roots (2^a*m) 2 ≤ 2 ↔
      (m.primeFactors.card = 0 ∧ a ≤ 2) ∨ (m.primeFactors.card = 1 ∧ a ≤ 1) := by
  rw [acExercise18Formula a m hm]
  have cutoff (k : ℕ) : 2^k ≤ 2 ↔ k ≤ 1 := by
    nth_rw 2 [show (2 : ℕ) = 2^1 by decide]
    exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)
  have cutoff' (k : ℕ) : 2^k ≤ 1 ↔ k = 0 := by
    change 2^k ≤ 2^0 ↔ k = 0
    rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2),Nat.le_zero]
  split_ifs with h h'
  · simp only [mul_one,cutoff]
    omega
  · have x := cutoff' m.primeFactors.card
    omega
  · have x : 1 ≤ (2 : ℕ)^m.primeFactors.card := Nat.succ_le_of_lt (by positivity)
    omega

end

section

private theorem ac15OddIntGivesUnit (e : ℕ) (x : ℤ) (odd : Odd x) :
    IsUnit (x : ZMod (2^e)) := by
  have two : IsCoprime (2 : ℤ) x := by
    obtain ⟨a,ha⟩ := odd
    exact ⟨-a,1,by rw [ha]; ring⟩
  obtain ⟨a,b,eq⟩ := two.pow_left (m := e)
  have heq : (a : ZMod (2^e))*(2 : ZMod (2^e))^e + (b : ZMod (2^e))*(x : ZMod (2^e)) = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun q : ℤ => (q : ZMod (2^e))) eq
  have zero : (2 : ZMod (2^e))^e = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod (2^e)),← Nat.cast_pow,ZMod.natCast_self]
  rw [zero,mul_zero,zero_add,mul_comm] at heq
  exact IsUnit.of_mul_eq_one _ heq

theorem acExercise15IntegerCriterion (e : ℕ) (he : 3 ≤ e) (x : ℤ) (odd : Odd x) :
    (∃ y : ZMod (2^e), y^2 = (x : ZMod (2^e))) ↔ (x : ZMod 8) = 1 := by
  let z := (ac15OddIntGivesUnit e x odd).unit
  have hz : (z : ZMod (2^e)) = x := IsUnit.unit_spec _
  have red : (ac15Reduce e he z : ZMod 8) = x := by
    change ZMod.castHom (show 8 ∣ 2^e from pow_dvd_pow 2 he) (ZMod 8) z.val = x
    rw [hz,map_intCast]
  rw [← red]
  have target : (ac15Reduce e he z : ZMod 8) = 1 ↔ z ∈ (ac15Reduce e he).ker :=
    ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
  rw [target,← acExercise15SquaresExactlyReduceToOne e he]
  constructor
  · rintro ⟨y,hy⟩
    have unit : IsUnit y := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (by
      rw [hy,← hz]
      exact z.isUnit)
    refine ⟨unit.unit,Units.ext ?_⟩
    change unit.unit.val^2 = z.val
    rw [unit.unit_spec,hy,hz]
  · rintro ⟨u,hu⟩
    exact ⟨u.val,(congrArg Units.val hu).trans hz⟩

theorem acExercise15IntegerFourRoots (e : ℕ) (he : 3 ≤ e) (x : ℤ) (odd : Odd x)
    (hx : (x : ZMod 8) = 1) :
    Nat.card {y : ZMod (2^e) // y^2 = (x : ZMod (2^e))} = 4 := by
  let z := (ac15OddIntGivesUnit e x odd).unit
  have hz : (z : ZMod (2^e)) = x := IsUnit.unit_spec _
  obtain ⟨y,hy⟩ := (acExercise15IntegerCriterion e he x odd).mpr hx
  have unit : IsUnit y := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (by
    rw [hy,← hz]
    exact z.isUnit)
  have sq : (x : ZMod (2^e)) = unit.unit.val^2 := by rw [unit.unit_spec,hy]
  rw [sq]
  exact acExercise15FourRootsOfEachSquare e unit.unit (acExercise18LargeTwoPower e he)

end

section

open Finset Subgroup
open scoped BigOperators Pointwise

private theorem ac16ProductOfRootSubgroup {G : Type*} [CommGroup G] [Fintype G]
    (V : Subgroup G) [Fintype V] (roots : ∀ x : G, x ∈ V ↔ x^2 = 1) :
    (∏ x : G, x) = ∏ x : V, (x : G) := by
  classical
  let T := (univ : Finset G).filter (fun x => x^2=1)
  let R := (univ : Finset G).filter (fun x => ¬ x^2=1)
  have cancels : (∏ x ∈ R, x) = 1 := by
    refine Finset.prod_involution (fun x _ => x⁻¹) (fun x _ => mul_inv_cancel x)
      (fun x hx _ contra => ?_) (fun x hx => ?_) (fun x _ => inv_inv x)
    · have h : ¬ x^2=1 := (Finset.mem_filter.mp hx).2
      apply h
      rw [pow_two]
      exact (congrArg (fun z : G => z*x) contra.symm).trans (inv_mul_cancel x)
    · have h : ¬ x^2=1 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => h (by simpa using congrArg Inv.inv eq)⟩
  have split : (univ : Finset G) = T ∪ R := by ext x; by_cases h : x^2=1 <;> simp [T,R,h]
  have disjoint : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro x ht hr
    exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp ht).2
  calc
    _ = ∏ x ∈ T, x := by rw [split,Finset.prod_union disjoint,cancels,mul_one]
    _ = _ := by
      symm
      refine Finset.prod_nbij (fun x : V => x.val) ?_ ?_ ?_ ?_
      · exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(roots _).mp x.property⟩
      · exact fun _ _ _ _ eq => Subtype.ext eq
      · intro x hx
        exact ⟨⟨x,(roots _).mpr (Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩
      · intros
        rfl

private def ac16Four {V : Type*} [CommGroup V] (square : ∀ x : V, x^2 = 1)
    (v w : V) : Subgroup V where
  carrier := {1,v,w,v*w}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have vv : v*v = 1 := by simpa only [pow_two] using square v
    have ww : w*w = 1 := by simpa only [pow_two] using square w
    have vw : v*w*v = w := by calc
      _ = v*v*w := by ac_rfl
      _ = _ := by rw [vv,one_mul]
    have wv : v*w*w = v := by rw [mul_assoc,ww,mul_one]
    have prod : (v*w)*(v*w) = 1 := by rw [← pow_two,square]
    have hx' : x=1 ∨ x=v ∨ x=w ∨ x=v*w := by simpa using hx
    have hy' : y=1 ∨ y=v ∨ y=w ∨ y=v*w := by simpa using hy
    change x*y ∈ ({1,v,w,v*w} : Set V)
    have vv' : v*(v*w)=w := by rw [← mul_assoc,vv,one_mul]
    have wv' : w*(v*w)=v := by rw [mul_left_comm,ww,mul_one]
    rcases hx' with hx | hx | hx | hx <;>
      rcases hy' with hy | hy | hy | hy <;>
      rw [hx,hy] <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff,one_mul,mul_one,vv,ww,vw,wv,
        prod,vv',wv'] <;> first | tauto | exact Or.inr (Or.inr (Or.inr (mul_comm w v)))

  inv_mem' {x} hx := by
    have self : x⁻¹ = x := ((mul_eq_one_iff_eq_inv).mp (by simpa only [pow_two] using square x)).symm
    rwa [self]

private theorem ac16ProductOverFourCoset {V : Type*} [CommGroup V] [Fintype V]
    (square : ∀ x : V, x^2 = 1) (v w : V) (hv : v ≠ 1) (hw : w ≠ 1) (ne : v ≠ w)
    (x : V) :
    let W := ac16Four square v w
    letI := Fintype.ofFinite (x • (W : Set V) : Set V)
    (∏ y : (x • (W : Set V) : Set V), y.val) = 1 := by
  classical
  intro W
  let := Fintype.ofFinite (x • (W : Set V) : Set V)
  let S : Finset V := {1,v,w,v*w}
  let equiv : W ≃ S := Equiv.subtypeEquivRight (fun y => by simp [S,W,ac16Four])
  let e := (Subgroup.leftCosetEquivSubgroup (s := W) x).trans equiv
  have apply (u : S) : (e.symm u).val = x*u.val := rfl
  change (∏ y : (x • (W : Set V) : Set V), y.val) = 1
  rw [← Fintype.prod_equiv e.symm (fun u : S => x*u.val) (fun u => u.val) (fun y => (apply y).symm)]
  rw [Finset.prod_coe_sort_eq_attach,Finset.prod_attach]
  have x4 : x^4 = 1 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,square]
  have hvw : v*w ≠ 1 := by
    intro h
    exact ne ((mul_eq_one_iff_eq_inv.mp h).trans
      (((mul_eq_one_iff_eq_inv).mp (by simpa only [pow_two] using square w)).symm))
  have vv : v*v = 1 := by simpa only [pow_two] using square v
  have ww : w*w = 1 := by simpa only [pow_two] using square w
  have hvwV : v*w ≠ v := fun h => hw (mul_left_cancel (h.trans (mul_one v).symm))
  have hvwW : v*w ≠ w := fun h => hv (mul_right_cancel (h.trans (one_mul w).symm))
  dsimp [S]
  rw [Finset.prod_insert (by simp [Ne.symm hv,Ne.symm hw,Ne.symm hvw]),
    Finset.prod_insert (by simp [ne,Ne.symm hvwV]),Finset.prod_insert (by simpa using Ne.symm hvwW),
    Finset.prod_singleton]
  calc
    _ = x^4*(v*v)*(w*w) := by simp only [pow_succ,pow_zero,one_mul]; ac_rfl
    _ = _ := by rw [x4,vv,ww,mul_one,mul_one]

theorem acExercise16CosetsCancel {G : Type*} [CommGroup G] [Fintype G]
    {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2) (diff : u ≠ v) :
    (∏ x : G, x) = 1 := by
  classical
  let V := (powMonoidHom (α := G) 2).ker
  let : Fintype V := Fintype.ofFinite V
  have sq (x : V) : x^2 = 1 := Subtype.ext x.property
  let a : V := ⟨u,(orderOf_dvd_iff_pow_eq_one.mp (by rw [hu] : orderOf u ∣ 2))⟩
  let b : V := ⟨v,(orderOf_dvd_iff_pow_eq_one.mp (by rw [hv] : orderOf v ∣ 2))⟩
  have ha : a ≠ 1 := fun e => by
    have eq : u = 1 := congrArg Subtype.val e
    simp [eq] at hu
  have hb : b ≠ 1 := fun e => by
    have eq : v = 1 := congrArg Subtype.val e
    simp [eq] at hv
  have ab : a ≠ b := fun e => diff (congrArg Subtype.val e)
  let W := ac16Four sq a b
  let : Fintype W := Fintype.ofFinite W
  let : Fintype (V ⧸ W) := Fintype.ofFinite _
  let F : (V ⧸ W) × W → V := fun x => Quotient.out x.1 * (x.2 : V)
  have project (q : V ⧸ W) (w : W) : (F (q,w) : V ⧸ W) = q := by
    change QuotientGroup.mk (Quotient.out q * (w : V)) = q
    have hout : (QuotientGroup.mk (s := W) (Quotient.out q)) = q := Quotient.out_eq q
    have hw : (QuotientGroup.mk (s := W) (w : V)) = 1 := (QuotientGroup.eq_one_iff _).mpr w.property
    rw [QuotientGroup.mk_mul,hout,hw,mul_one]
  let e : (V ⧸ W) × W ≃ V := Equiv.ofBijective F (by
    constructor
    · rintro ⟨q,w⟩ ⟨r,z⟩ h
      have c := congrArg (QuotientGroup.mk : V → V ⧸ W) h
      rw [project,project] at c
      subst r
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro x
      let q := QuotientGroup.mk (s := W) x
      have mem : (Quotient.out q)⁻¹*x ∈ W :=
        QuotientGroup.eq.mp (Quotient.out_eq q)
      exact ⟨(q,⟨_,mem⟩),mul_inv_cancel_left _ _⟩)
  have collapse : (∏ y : V, y) = 1 := by
    rw [← Fintype.prod_equiv e F (fun y => y) (fun _ => rfl),Fintype.prod_prod_type]
    apply Finset.prod_eq_one
    intro x _
    let := Fintype.ofFinite (Quotient.out x • (W : Set V) : Set V)
    let c := Subgroup.leftCosetEquivSubgroup (s := W) (Quotient.out x)
    change (∏ w : W, (c.symm w).val) = 1
    rw [Fintype.prod_equiv c.symm (fun w : W => (c.symm w).val) (fun t => t.val) (fun _ => rfl)]
    exact ac16ProductOverFourCoset sq a b ha hb ab (Quotient.out x)
  rw [ac16ProductOfRootSubgroup V (fun _ => Iff.rfl)]
  change (∏ x : V, V.subtype x) = 1
  rw [← map_prod,collapse,map_one]

theorem acExercise16UnitProductOfCyclicModulus {n : ℕ} [NeZero n] (h : 3 ≤ n) (cy : IsCyclic (ZMod n)ˣ) :
    (∏ u : (ZMod n)ˣ, u) = -1 := by
  let := cy
  have ne : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro eq
    have c := acLateOrderNegOne h
    simp [eq] at c
  refine (Arche.Lessons.Foundations.MixedSheet.productByInversesAndTranslation
    (G := (ZMod n)ˣ)).1 (-1) ne (by simp [pow_two]) ?_
  intro u hu
  by_cases eq : u = 1
  · exact Or.inl eq
  · exact Or.inr (acLateUniqueOrderTwo (orderOf_eq_prime (p := 2) hu eq) (acLateOrderNegOne h))

theorem acExercise16SampleProducts :
    ((1 : ZMod 8)*3*5*7 = 1) ∧ ((1 : ZMod 9)*2*4*5*7*8 = -1) := by decide

end

section

open Subgroup Finset
open scoped BigOperators Nat

private theorem ac18SizeForCyclicUnits (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (cy : IsCyclic (ZMod n)ˣ) : acExercise18Roots n 2 ≤ 2 := by
  let := cy
  have neg := acLateOrderNegOne hn
  let f : {u : (ZMod n)ˣ // u^2=1} → Bool := fun u => if u.val=1 then false else true
  have inj : Function.Injective f := by
    intro x y he
    have same : x.val = 1 ↔ y.val = 1 := by
      change (if x.val=1 then false else true) = (if y.val=1 then false else true) at he
      by_cases hx : x.val=1 <;> by_cases hy : y.val=1 <;> simp_all
    by_cases h : x.val=1
    · exact Subtype.ext (h.trans (same.mp h).symm)
    · have x2 : orderOf x.val = 2 := orderOf_eq_prime (p := 2) x.property h
      have y2 : orderOf y.val = 2 := orderOf_eq_prime (p := 2) y.property (fun e => h (same.mpr e))
      exact Subtype.ext (acLateUniqueOrderTwo x2 y2)
  unfold acExercise18Roots
  rw [Nat.card_congr (ac18RootsAsUnits _)]
  exact (Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_eq_fintype_card.trans Fintype.card_bool)

private theorem ac18AtMostTwoToAdmissible (n : ℕ) (pos : 0 < n)
    (small : acExercise18Roots n 2 ≤ 2) : admissiblePrimitiveRootModulus n := by
  let a := n.factorization 2
  let m := ordCompl[2] n
  have fac : 2^a*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have od : Odd m := (Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two pos.ne'))
  have cases := (acExercise18AtMostTwoCondition a m od).mp (fac.symm ▸ small)
  rcases cases with ⟨zero,ha⟩ | ⟨one,ha⟩
  · have mone : m=1 := by
      have empty := Finset.card_eq_zero.mp zero
      have hh := Nat.primeFactors_eq_empty.mp empty
      exact hh.resolve_left od.pos.ne'
    have h : a=0 ∨ a=1 ∨ a=2 := by omega
    rw [mone,mul_one] at fac
    rcases h with z | z | z
    · exact Or.inl (fac.symm.trans (by rw [z]; decide))
    · exact Or.inr (Or.inl (fac.symm.trans (by rw [z]; decide)))
    · exact Or.inr (Or.inr (Or.inl (fac.symm.trans (by rw [z]; decide))))
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have pmem : p ∈ m.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have prime := Nat.prime_of_mem_primeFactors pmem
    have notTwo : p ≠ 2 := fun eq => od.not_two_dvd_nat (eq ▸ Nat.dvd_of_mem_primeFactors pmem)
    have odd : Odd p := prime.odd_of_ne_two notTwo
    have exponent : 1 ≤ m.factorization p := (prime.dvd_iff_one_le_factorization od.pos.ne').mp
      (Nat.dvd_of_mem_primeFactors pmem)
    have mform : p^m.factorization p = m := by
      have form := Nat.prod_primeFactors_pow_factorization od.pos.ne'
      rw [hp,Finset.prod_singleton] at form
      exact form.symm
    refine Or.inr (Or.inr (Or.inr ⟨p,m.factorization p,prime,odd,exponent,?_⟩))
    have h : a=0 ∨ a=1 := by omega
    rcases h with z | z
    · exact Or.inl (by rw [← fac,z,pow_zero,one_mul,mform])
    · exact Or.inr (by rw [← fac,z,pow_one,mform])

theorem acExercise18AtMostTwoIffCyclic (n : ℕ) (pos : 0 < n) :
    acExercise18Roots n 2 ≤ 2 ↔ IsCyclic (ZMod n)ˣ := by
  let : NeZero n := ⟨pos.ne'⟩
  constructor
  · exact fun h => (cyclicUnitsCriterionByInvolutions n pos).mpr (ac18AtMostTwoToAdmissible n pos h)
  · intro cy
    by_cases hn : 3 ≤ n
    · exact ac18SizeForCyclicUnits n hn cy
    · have c : n=1 ∨ n=2 := by omega
      rcases c with rfl | rfl <;> rw [acExercise18RepresentativeCount] <;> decide

private theorem ac16NoncyclicWitnesses (n : ℕ) [NeZero n] (hn : 3 ≤ n) (cy : ¬ IsCyclic (ZMod n)ˣ) :
    ∃ a b : (ZMod n)ˣ, orderOf a = 2 ∧ orderOf b = 2 ∧ a ≠ b := by
  have big : 2 < acExercise18Roots n 2 :=
    lt_of_not_ge (fun h => cy ((acExercise18AtMostTwoIffCyclic n (by omega)).mp h))
  have neg := acLateOrderNegOne hn
  have out : ∃ u : (ZMod n)ˣ, u^2=1 ∧ u≠1 ∧ u≠-1 := by
    by_contra! h
    let f : {u : (ZMod n)ˣ // u^2=1} → Bool := fun u => if u.val=1 then false else true
    have inj : Function.Injective f := by
      intro x y he
      change (if x.val=1 then false else true) = (if y.val=1 then false else true) at he
      by_cases hx : x.val=1 <;> by_cases hy : y.val=1
      · exact Subtype.ext (hx.trans hy.symm)
      · simp [hx,hy] at he
      · simp [hx,hy] at he
      · exact Subtype.ext ((h _ x.property hx).trans (h _ y.property hy).symm)
    have bd := Nat.card_le_card_of_injective f inj
    unfold acExercise18Roots at big
    rw [Nat.card_congr (ac18RootsAsUnits _)] at big
    rw [Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at bd
    omega
  obtain ⟨u,sq,no,neq⟩ := out
  exact ⟨u,-1,orderOf_eq_prime (p := 2) sq no,neg,neq⟩

theorem acExercise16GeneralUnitProduct (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (admissiblePrimitiveRootModulus n → (∏ u : (ZMod n)ˣ, u) = -1) ∧
    (¬ admissiblePrimitiveRootModulus n → (∏ u : (ZMod n)ˣ, u) = 1) := by
  constructor
  · exact fun h => acExercise16UnitProductOfCyclicModulus hn ((cyclicUnitsCriterionByInvolutions n (by omega)).mpr h)
  · intro h
    obtain ⟨u,v,hu,hv,ne⟩ := ac16NoncyclicWitnesses n hn
      (fun cy => h ((cyclicUnitsCriterionByInvolutions n (by omega)).mp cy))
    exact acExercise16CosetsCancel hu hv ne

theorem acExercise16IntegerProductReducesToUnitProduct (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ((∏ x ∈ (Icc 1 n).filter (fun x => x.Coprime n), x : ℕ) : ZMod n) =
      ∏ u : (ZMod n)ˣ, (u : ZMod n) := by
  classical
  rw [Nat.cast_prod]
  symm
  refine Finset.prod_nbij (fun u : (ZMod n)ˣ => u.val.val) ?_ ?_ ?_ ?_
  · intro u _
    have lt := ZMod.val_lt u.val
    have cp := ZMod.val_coe_unit_coprime u
    have pos : 1 ≤ u.val.val := by
      by_contra! h
      rw [show u.val.val=0 by omega,Nat.coprime_zero_left] at cp
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,lt.le⟩,cp⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective n h)
  · intro x hx
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hx
    have le := (Finset.mem_Icc.mp hi).2
    have lt : x < n := by
      by_contra! h
      have eq : x=n := le_antisymm le h
      rw [eq,Nat.coprime_self] at hc
      omega
    refine ⟨ZMod.unitOfCoprime x hc,Finset.mem_univ _,?_⟩
    change ((ZMod.unitOfCoprime x hc : (ZMod n)ˣ) : ZMod n).val = x
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt lt]
  · intro u _
    exact (ZMod.natCast_zmod_val _).symm

end

section

open Subgroup

section InternalRestriction

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

omit [Finite G] [IsCyclic G] in
private theorem ac17FactorsMeetTrivially (M N : Subgroup G)
    (cop : (Nat.card M).Coprime (Nat.card N)) : M ⊓ N = ⊥ := by
  have dm : Nat.card (M ⊓ N : Subgroup G) ∣ Nat.card M := Subgroup.card_dvd_of_le inf_le_left
  have dn : Nat.card (M ⊓ N : Subgroup G) ∣ Nat.card N := Subgroup.card_dvd_of_le inf_le_right
  exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd dm dn))

private def ac17Multiply (M N : Subgroup G) : M × N →* G where
  toFun x := (x.1 : G)*x.2
  map_one' := one_mul 1
  map_mul' x y := by
    change ((x.1 : G)*y.1)*((x.2 : G)*y.2) = ((x.1 : G)*x.2)*((y.1 : G)*y.2)
    ac_rfl

omit [Finite G] in
private theorem ac17MultiplyInjective (M N : Subgroup G) (meet : M ⊓ N = ⊥) :
    Function.Injective (ac17Multiply M N) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  change (x : G)*y = (u : G)*v at eq
  have move : (u : G)⁻¹*x = (v : G)*(y : G)⁻¹ := by
    calc
      _ = (u : G)⁻¹*((x : G)*y)*(y : G)⁻¹ := by group
      _ = _ := by rw [eq]; group
  have both : (u : G)⁻¹*x ∈ M ⊓ N :=
    ⟨M.mul_mem (M.inv_mem u.property) x.property,move.symm ▸ N.mul_mem v.property (N.inv_mem y.property)⟩
  have one := Subgroup.mem_bot.mp (meet ▸ both)
  exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp one).symm)
    (Subtype.ext (mul_inv_eq_one.mp (move.symm.trans one)).symm)

private noncomputable def ac17ProductIso (M N : Subgroup G)
    (cop : (Nat.card M).Coprime (Nat.card N)) (count : Nat.card M*Nat.card N = Nat.card G) : M × N ≃* G := by
  have one := ac17MultiplyInjective M N (ac17FactorsMeetTrivially M N cop)
  have both : Nat.card (M × N) = Nat.card G := (Nat.card_prod _ _).trans count
  exact MulEquiv.ofBijective (ac17Multiply M N)
    (one.bijective_of_nat_card_le both.ge)

private theorem ac17CharacteristicOfCyclic (M : Subgroup G) (f : MulAut G) :
    M.map f.toMonoidHom = M :=
  IsCyclic.subgroup_eq_iff_card_eq.mpr (Nat.card_congr (f.subgroupMap M).symm.toEquiv)

private def ac17Restrict (M : Subgroup G) (f : MulAut G) : MulAut M :=
  (f.subgroupMap M).trans (MulEquiv.subgroupCongr (ac17CharacteristicOfCyclic M f))

private def ac17Restriction (M N : Subgroup G) : MulAut G →* MulAut M × MulAut N where
  toFun f := (ac17Restrict M f,ac17Restrict N f)
  map_one' := by
    apply Prod.ext <;> ext x <;> rfl
  map_mul' f g := by
    apply Prod.ext <;> ext x <;> rfl

noncomputable def acExercise17ByInternalRestriction (M N : Subgroup G)
    (cop : (Nat.card M).Coprime (Nat.card N)) (count : Nat.card M*Nat.card N = Nat.card G) :
    MulAut G ≃* MulAut M × MulAut N := by
  let e := ac17ProductIso M N cop count
  refine MulEquiv.ofBijective (ac17Restriction M N) ⟨?_,?_⟩
  · intro f g same
    have hm := congrArg Prod.fst same
    have hn := congrArg Prod.snd same
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    change f ((x : G)*y) = g ((x : G)*y)
    rw [map_mul,map_mul]
    have xm : f (x : G) = g (x : G) :=
      congrArg (fun h : MulAut M => (h x : G)) hm
    have yn : f (y : G) = g (y : G) :=
      congrArg (fun h : MulAut N => (h y : G)) hn
    rw [xm,yn]
  · rintro ⟨α,β⟩
    let f := (e.symm.trans (MulEquiv.prodCongr α β)).trans e
    have fm (x : M) : f (x : G) = α x := by
      have ex : e (x,1) = x := by change (x : G)*1 = x; rw [mul_one]
      rw [← ex]
      change e (MulEquiv.prodCongr α β (e.symm (e (x,1)))) = _
      rw [e.symm_apply_apply]
      change (α x : G)*(β 1 : N) = α x
      simp
    have fn (x : N) : f (x : G) = β x := by
      have ex : e (1,x) = x := by change (1 : G)*x = x; rw [one_mul]
      rw [← ex]
      change e (MulEquiv.prodCongr α β (e.symm (e (1,x)))) = _
      rw [e.symm_apply_apply]
      change ((α 1 : M) : G)*β x = β x
      simp
    exact ⟨f,Prod.ext (MulEquiv.ext (fun x => Subtype.ext (fm x)))
      (MulEquiv.ext (fun x => Subtype.ext (fn x)))⟩

theorem acExercise17RestrictionRepresentatives (M N : Subgroup G)
    (cop : (Nat.card M).Coprime (Nat.card N)) (count : Nat.card M*Nat.card N = Nat.card G)
    (f : MulAut G) (x : M) (y : N) :
    ((acExercise17ByInternalRestriction M N cop count f).1 x : G) = f x ∧
    ((acExercise17ByInternalRestriction M N cop count f).2 y : G) = f y :=
  ⟨rfl,rfl⟩

omit [IsCyclic G] in
theorem acExercise17OrdersOfTheFactors (a : G) (gen : zpowers a = ⊤)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (size : Nat.card G = m*n) :
    Nat.card (zpowers (a^n)) = m ∧ Nat.card (zpowers (a^m)) = n := by
  have h := (orderOf_eq_card_of_zpowers_eq_top gen).trans size
  simp only [Nat.card_zpowers,orderOf_pow,h]
  constructor
  · rw [Nat.gcd_eq_right (dvd_mul_left n m),Nat.mul_div_cancel _ hn]
  · rw [Nat.gcd_eq_right (dvd_mul_right m n),Nat.mul_div_cancel_left _ hm]

noncomputable def acExercise17CyclicSplit (a : G) (gen : zpowers a = ⊤)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (size : Nat.card G = m*n) (cop : m.Coprime n) :
    MulAut G ≃* MulAut (Multiplicative (ZMod m)) × MulAut (Multiplicative (ZMod n)) := by
  let M := zpowers (a^n)
  let N := zpowers (a^m)
  obtain ⟨hM,hN⟩ := acExercise17OrdersOfTheFactors a gen m n hm hn size
  have em : Multiplicative (ZMod m) ≃* M :=
    hM ▸ zmodCyclicMulEquiv (inferInstance : IsCyclic M)
  have en : Multiplicative (ZMod n) ≃* N :=
    hN ▸ zmodCyclicMulEquiv (inferInstance : IsCyclic N)
  have c : (Nat.card M).Coprime (Nat.card N) := by rw [hM,hN]; exact cop
  have cnt : Nat.card M*Nat.card N = Nat.card G := by rw [hM,hN,size]
  exact (acExercise17ByInternalRestriction M N c cnt).trans
    (MulEquiv.prodCongr (MulAut.congr em.symm) (MulAut.congr en.symm))

end InternalRestriction

end

section

open Finset Subgroup
open scoped BigOperators

private theorem ac19BinomialLinear {R : Type*} [CommRing R] (a b : R) (hb : b^2 = 0)
    (k : ℕ) : (a+b)^(k+1) = a^(k+1) + (↑k+1)*a^k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a+b),ih,Nat.cast_succ,pow_succ a (k+1),pow_succ a k]
    calc
      _ = a^k*a*a + (((k : R)+1)*a^k)*b^2 + (((k : R)+1)+1)*(a^k*a)*b := by ring
      _ = _ := by rw [hb]; ring

private theorem ac19Expand {p : ℕ} (hp : 3 ≤ p) (g t s : ℤ)
    (hs : g^(p-1) = 1+(p:ℤ)*s) :
    (((g+t*(p:ℤ) : ℤ) : ZMod (p^2)))^(p-1) =
      ((1+(p:ℤ)*(s - t*g^(p-2)) : ℤ) : ZMod (p^2)) := by
  let R := ZMod (p^2)
  have zero : ((p : R)^2) = 0 := by
    change ((p : ZMod (p^2))^2) = 0
    rw [← Nat.cast_pow,ZMod.natCast_self]
  have zero' : (((t : R)*(p : R))^2) = 0 := by rw [mul_pow,zero,mul_zero]
  have castEq : ((g : R)^(p-1)) = 1+(p : R)*(s : R) := by
    simpa only [Int.cast_pow,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : R)) hs
  have kk : p-2+1 = p-1 := by omega
  have coef : ((↑(p-2) : R)+1) = (p : R)-1 := by
    apply eq_sub_of_add_eq
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
  have eq := ac19BinomialLinear (g : R) ((t : R)*(p : R)) zero' (p-2)
  rw [kk,coef,castEq] at eq
  push_cast
  change ((g : R)+(t : R)*(p : R))^(p-1) = 1+(p : R)*((s : R)-(t : R)*(g : R)^(p-2))
  calc
    _ = _ := eq
    _ = 1+(p : R)*((s : R)-(t : R)*(g : R)^(p-2)) +
        ((t : R)*(g : R)^(p-2))*(p : R)^2 := by ring
    _ = _ := by rw [zero,mul_zero,add_zero]

private theorem ac19FermatInteger {p : ℕ} (hp : p.Prime) (g : ℤ) (hg : (g : ZMod p) ≠ 0) :
    ∃ s : ℤ, g^(p-1) = 1+(p:ℤ)*s := by
  let : Fact p.Prime := ⟨hp⟩
  have h := ZMod.pow_card_sub_one_eq_one hg
  have z : ((g^(p-1)-1 : ℤ) : ZMod p) = 0 := by push_cast; rw [h,sub_self]
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  exact ⟨s,by linarith⟩

private theorem ac19Cancellation {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ((1+(p:ℤ)*a : ℤ) : ZMod (p^2)) = 1 ↔ (a : ZMod p) = 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eq : ((1+(p:ℤ)*a : ℤ) : ZMod (p^2)) = 1 ↔
      ((p*a : ℤ) : ZMod (p^2)) = 0 := by simp
  rw [eq,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,pow_two]
  exact mul_dvd_mul_iff_left hp0

theorem acExercise19ExactlyOneBadLift {p : ℕ} (hp : p.Prime) (odd : Odd p) (g : ℤ)
    (hg : (g : ZMod p) ≠ 0) :
    ∃ bad : Fin p, ∀ t : Fin p,
      (((g+(t.val : ℤ)*(p:ℤ) : ℤ) : ZMod (p^2)))^(p-1) = 1 ↔ t = bad := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have three : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨s,hs⟩ := ac19FermatInteger hp g hg
  let coeff := (g : ZMod p)^(p-2)
  have coeffNZ : coeff ≠ 0 := pow_ne_zero _ hg
  let bound := (s : ZMod p)/coeff
  let bad : Fin p := ⟨bound.val,ZMod.val_lt bound⟩
  refine ⟨bad,fun t => ?_⟩
  rw [ac19Expand three g (t.val : ℤ) s hs,ac19Cancellation hp]
  push_cast
  constructor
  · intro h
    have hs' : (s : ZMod p) = (t.val : ZMod p)*coeff := sub_eq_zero.mp h
    have ht : (t.val : ZMod p) = bound := (eq_div_iff coeffNZ).mpr hs'.symm
    apply Fin.ext
    have val := congrArg ZMod.val ht
    rwa [ZMod.val_natCast_of_lt t.isLt] at val
  · rintro rfl
    change (s : ZMod p) - (bad.val : ZMod p)*coeff = 0
    change (s : ZMod p) - (bound.val : ZMod p)*coeff = 0
    rw [ZMod.natCast_zmod_val]
    exact sub_eq_zero.mpr ((div_mul_cancel₀ _ coeffNZ).symm)

theorem acExercise19OrderEither {G H : Type*} [Group G] [Group H] [Finite G]
    (p : ℕ) (hp : p.Prime) (rho : G →* H) (u : G) (order : orderOf (rho u) = p-1)
    (card : Nat.card G = p*(p-1)) :
    orderOf u = p-1 ∨ orderOf u = p*(p-1) := by
  have divis := orderOf_map_dvd rho u
  rw [order] at divis
  obtain ⟨k,hk⟩ := divis
  have full := orderOf_dvd_natCard u
  rw [card,hk,mul_comm p (p-1)] at full
  have kd : k ∣ p := (Nat.dvd_of_mul_dvd_mul_left (by have := hp.two_le; omega) full)
  rcases (Nat.dvd_prime hp).mp kd with one | p'
  · exact Or.inl (by rw [hk,one,mul_one])
  · exact Or.inr (by rw [hk,p',mul_comm])

theorem acExercise19LiftCountFromBad {p : ℕ} (hp : p.Prime) (odd : Odd p) (g : ℤ)
    (hg : (g : ZMod p) ≠ 0) :
    Nat.card {t : Fin p // (((g+(t.val : ℤ)*(p:ℤ) : ℤ) : ZMod (p^2)))^(p-1) ≠ 1} = p-1 := by
  classical
  obtain ⟨bad,unique⟩ := acExercise19ExactlyOneBadLift hp odd g hg
  have e : {t : Fin p // (((g+(t.val : ℤ)*(p:ℤ) : ℤ) : ZMod (p^2)))^(p-1) ≠ 1} ≃
      {t : Fin p // t ∈ univ.erase bad} :=
    Equiv.subtypeEquivRight (fun t => (not_congr (unique t)).trans (by simp))
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

theorem acExercise19TotalCountAgrees {p : ℕ} (hp : p.Prime) :
    (p^2).totient.totient = (p-1)*(p-1).totient := by
  rw [show (2 : ℕ) = 1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one,
    Nat.totient_mul ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right _)),Nat.totient_prime hp]

end

section

open Finset
open scoped BigOperators

private def ac19LiftUnit {p : ℕ} (g : ℕ) (hg : g.Coprime p) (t : Fin p) : (ZMod (p^2))ˣ :=
  ZMod.unitOfCoprime (g+t.val*p) (((Nat.coprime_add_mul_right_left g p t.val).mpr hg).pow_right _)

theorem acExercise19ExactlyPMinusOnePrimitiveLifts {p : ℕ} (hp : p.Prime) (po : Odd p)
    (g : ℕ) (hg : g.Coprime p) (primitive : orderOf (ZMod.unitOfCoprime g hg) = p-1) :
    Nat.card {t : Fin p // orderOf (ac19LiftUnit g hg t) = p*(p-1)} = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let rho := ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))
  have lift (t : Fin p) : rho (ac19LiftUnit g hg t) = ZMod.unitOfCoprime g hg := by
    apply Units.ext
    have val := ZMod.coe_unitOfCoprime (g+t.val*p) (((Nat.coprime_add_mul_right_left g p t.val).mpr hg).pow_right 2)
    change ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (ZMod p) (ac19LiftUnit g hg t).val =
      (ZMod.unitOfCoprime g hg).val
    rw [show (ac19LiftUnit g hg t).val = (↑(g+t.val*p) : ZMod (p^2)) from val, ZMod.coe_unitOfCoprime,map_natCast,
      Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  have size : Nat.card (ZMod (p^2))ˣ = p*(p-1) := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,show (2 : ℕ)=1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one]
  have hun : (g : ZMod p) ≠ 0 := by
    have base := (ZMod.unitOfCoprime g hg).isUnit
    rw [ZMod.coe_unitOfCoprime] at base
    exact base.ne_zero
  have large : p-1 < p*(p-1) := by
    have := hp.two_le
    exact (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < p-1 by omega))
  let e : {t : Fin p // orderOf (ac19LiftUnit g hg t) = p*(p-1)} ≃
      {t : Fin p // (((↑g+(t.val : ℤ)*(p:ℤ) : ℤ) : ZMod (p^2)))^(p-1) ≠ 1} :=
    Equiv.subtypeEquivRight (fun t => by
      have order : orderOf (rho (ac19LiftUnit g hg t)) = p-1 := (congrArg orderOf (lift t)).trans primitive
      have opts := acExercise19OrderEither p hp rho (ac19LiftUnit g hg t) order size
      have val : (ac19LiftUnit g hg t).val = ((↑g+(t.val : ℤ)*(p:ℤ) : ℤ) : ZMod (p^2)) := by
        unfold ac19LiftUnit
        rw [ZMod.coe_unitOfCoprime]
        push_cast
        rfl
      have eq : (((↑g+(t.val : ℤ)*(p:ℤ) : ℤ) : ZMod (p^2)))^(p-1) = 1 ↔
          (ac19LiftUnit g hg t)^(p-1) = 1 := by
        rw [← val]
        exact ⟨fun h => Units.ext h,congrArg Units.val⟩
      refine Iff.trans ?_ (not_congr eq).symm
      rw [← orderOf_dvd_iff_pow_eq_one]
      rcases opts with ho | ho
      · simp [ho,large.ne]
      · simp only [ho,true_iff]
        intro div
        exact (not_le_of_gt large) (Nat.le_of_dvd (by have := hp.two_le; omega) div))
  exact (Nat.card_congr e).trans (acExercise19LiftCountFromBad hp po g (by simpa only [Int.cast_natCast] using hun))

private def ac19Unit25 (n : ℕ) (cop : n.Coprime 25) : (ZMod 25)ˣ := ZMod.unitOfCoprime n cop

theorem acExercise19FiveSample :
    (ac19Unit25 2 (by decide))^4 ≠ 1 ∧
    (ac19Unit25 7 (by decide))^4 = 1 ∧
    (ac19Unit25 12 (by decide))^4 ≠ 1 ∧
    (ac19Unit25 17 (by decide))^4 ≠ 1 ∧
    (ac19Unit25 22 (by decide))^4 ≠ 1 ∧ (25 : ℕ).totient.totient = 8 := by decide

end

section

open Subgroup

private noncomputable def ac17UnitsForGenerator {G : Type*} [CommGroup G]
    (a : G) (gen : zpowers a = ⊤) (n : ℕ) (h : 0 < n) (size : orderOf a = n) :
    (ZMod n)ˣ ≃* MulAut G := by
  subst n
  exact cyclicAutomorphismUnitsIso a gen h

private theorem ac17UnitsForGeneratorPower {G : Type*} [CommGroup G]
    (a : G) (gen : zpowers a = ⊤) (n : ℕ) (h : 0 < n) (size : orderOf a = n)
    (u : (ZMod n)ˣ) (k : ℤ) (hk : (k : ZMod n) = u.val) (x : G) :
    ac17UnitsForGenerator a gen n h size u x = x^k := by
  subst n
  exact cyclicAutomorphismUnitsIso_apply a gen h u k hk x

private theorem ac17ReducedExponent {d n : ℕ} (dv : d ∣ n) (u : (ZMod n)ˣ)
    (k : ℤ) (hk : (k : ZMod n) = u.val) :
    (k : ZMod d) = (ZMod.unitsMap dv u).val := by
  change _ = ZMod.castHom dv (ZMod d) u.val
  rw [← hk,map_intCast]

theorem acExercise17UnitsReductionThroughRestrictions {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (a : G) (gen : zpowers a = ⊤) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (size : Nat.card G = m*n) (cop : m.Coprime n) :
    let M := zpowers (a^n)
    let N := zpowers (a^m)
    ∃ (R : MulAut G ≃* MulAut M × MulAut N)
      (E : (ZMod (m*n))ˣ ≃* MulAut G)
      (EM : (ZMod m)ˣ ≃* MulAut M) (EN : (ZMod n)ˣ ≃* MulAut N),
      (∀ f x, ((R f).1 x : G) = f x) ∧ (∀ f x, ((R f).2 x : G) = f x) ∧
      ∀ u, R (E u) = (EM (ZMod.unitsMap (dvd_mul_right m n) u),EN (ZMod.unitsMap (dvd_mul_left n m) u)) := by
  intro M N
  let aM : M := ⟨a^n,mem_zpowers _⟩
  let aN : N := ⟨a^m,mem_zpowers _⟩
  obtain ⟨hm',hn'⟩ := acExercise17OrdersOfTheFactors a gen m n hm hn size
  have szM : orderOf aM = m := (orderOf_injective M.subtype Subtype.val_injective aM).symm.trans
    ((Nat.card_zpowers (a^n)).symm.trans hm')
  have szN : orderOf aN = n := (orderOf_injective N.subtype Subtype.val_injective aN).symm.trans
    ((Nat.card_zpowers (a^m)).symm.trans hn')
  have sz : orderOf a = m*n := (orderOf_eq_card_of_zpowers_eq_top gen).trans size
  have genM : zpowers aM = ⊤ := (zpowers aM).eq_top_of_card_eq (by rw [Nat.card_zpowers,szM]; exact hm'.symm)
  have genN : zpowers aN = ⊤ := (zpowers aN).eq_top_of_card_eq (by rw [Nat.card_zpowers,szN]; exact hn'.symm)
  have cc : (Nat.card M).Coprime (Nat.card N) := by rw [hm',hn']; exact cop
  have ct : Nat.card M*Nat.card N = Nat.card G := by rw [hm',hn',size]
  let R := acExercise17ByInternalRestriction M N cc ct
  let E := ac17UnitsForGenerator a gen (m*n) (Nat.mul_pos hm hn) sz
  let EM := ac17UnitsForGenerator aM genM m hm szM
  let EN := ac17UnitsForGenerator aN genN n hn szN
  refine ⟨R,E,EM,EN,?_,?_,?_⟩
  · intro f x
    exact (acExercise17RestrictionRepresentatives M N cc ct f x 1).1
  · intro f x
    exact (acExercise17RestrictionRepresentatives M N cc ct f 1 x).2
  · intro u
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective u.val
    apply Prod.ext
    · ext x
      have lef := (acExercise17RestrictionRepresentatives M N cc ct (E u) x 1).1
      change ((R (E u)).1 x : G) = (EM (ZMod.unitsMap (dvd_mul_right m n) u) x : G)
      rw [lef]
      have he := ac17UnitsForGeneratorPower a gen (m*n) (Nat.mul_pos hm hn) sz u k hk (x : G)
      have hr := ac17UnitsForGeneratorPower aM genM m hm szM _ k
        (ac17ReducedExponent (dvd_mul_right m n) u k hk) x
      exact he.trans ((congrArg (fun y : M => (y : G)) hr).symm)
    · ext x
      have lef := (acExercise17RestrictionRepresentatives M N cc ct (E u) 1 x).2
      change ((R (E u)).2 x : G) = (EN (ZMod.unitsMap (dvd_mul_left n m) u) x : G)
      rw [lef]
      have he := ac17UnitsForGeneratorPower a gen (m*n) (Nat.mul_pos hm hn) sz u k hk (x : G)
      have hr := ac17UnitsForGeneratorPower aN genN n hn szN _ k
        (ac17ReducedExponent (dvd_mul_left n m) u k hk) x
      exact he.trans ((congrArg (fun y : N => (y : G)) hr).symm)

end

section

open Subgroup Finset
open scoped BigOperators

theorem acExercise19TotalViaFibres {p : ℕ} (hp : p.Prime) (po : Odd p) :
    Nat.card {u : (ZMod (p^2))ˣ // orderOf u = p*(p-1)} =
      (p-1)*(p-1).totient := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let rho := ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))
  have onto := ZMod.unitsMap_surjective (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))
  have big : Nat.card (ZMod (p^2))ˣ = p*(p-1) := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,show (2 : ℕ)=1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one]
  have small : Fintype.card (ZMod p)ˣ = p-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
  let A := {u : (ZMod (p^2))ˣ // orderOf u = p*(p-1)}
  let B := {u : (ZMod p)ˣ // orderOf u = p-1}
  let toBase : A → B := fun u => ⟨rho u.val,by
    have generates : zpowers u.val = ⊤ := (zpowers u.val).eq_top_of_card_eq (by
      rw [Nat.card_zpowers,u.property,big])
    have image : zpowers (rho u.val) = ⊤ := by
      rw [← rho.map_zpowers,generates,Subgroup.map_top_of_surjective rho onto]
    exact (orderOf_eq_card_of_zpowers_eq_top image).trans (Nat.card_eq_fintype_card.trans small)⟩
  have countB : Nat.card B = (p-1).totient := by
    classical
    let s : Finset (ZMod p)ˣ := {a | orderOf a = p-1}
    have eq : B ≃ s := Equiv.subtypeEquivRight (fun _ => by simp [s])
    rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_orderOf_eq_totient (small.symm ▸ dvd_rfl)
  have each (b : B) : Nat.card {u : A // toBase u = b} = p-1 := by
    let g := b.val.val.val
    have cp : g.Coprime p := ZMod.val_coe_unit_coprime b.val
    have val : ZMod.unitOfCoprime g cp = b.val := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]
    have primitive : orderOf (ZMod.unitOfCoprime g cp) = p-1 := val ▸ b.property
    have bound (t : Fin p) : g+t.val*p < p^2 := by
      calc
        _ < p+t.val*p := Nat.add_lt_add_right (ZMod.val_lt b.val.val) _
        _ = (t.val+1)*p := by ring
        _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p (Nat.succ_le_of_lt t.isLt)
    have lifts (t : Fin p) : rho (ac19LiftUnit g cp t) = b.val := by
      apply Units.ext
      change ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (ZMod p) (ac19LiftUnit g cp t).val = b.val.val
      unfold ac19LiftUnit
      rw [ZMod.coe_unitOfCoprime,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
      exact ZMod.natCast_zmod_val _
    have reduction (u : A) (eq : toBase u = b) : u.val.val.val % p = g := by
      have rhoeq : rho u.val = b.val := congrArg Subtype.val eq
      have h := congrArg (fun u : (ZMod p)ˣ => u.val.val) rhoeq
      change (ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (ZMod p) u.val.val).val = g at h
      rw [← ZMod.natCast_zmod_val u.val.val,map_natCast,ZMod.val_natCast] at h
      exact h
    let L := {t : Fin p // orderOf (ac19LiftUnit g cp t) = p*(p-1)}
    let e : L ≃ {u : A // toBase u = b} := by
      let F : L → {u : A // toBase u = b} := fun t =>
        ⟨⟨ac19LiftUnit g cp t.val,t.property⟩,Subtype.ext (lifts t.val)⟩
      apply Equiv.ofBijective F
      constructor
      · intro t t' same
        have h := congrArg (fun u : {u : A // toBase u = b} => u.val.val.val.val) same
        change ((ac19LiftUnit g cp t.val).val).val = ((ac19LiftUnit g cp t'.val).val).val at h
        unfold ac19LiftUnit at h
        rw [ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt (bound _),
          ZMod.val_natCast_of_lt (bound _)] at h
        exact Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel h)))
      · rintro ⟨u,eq⟩
        let v := u.val.val.val
        have lt : v < p^2 := ZMod.val_lt u.val.val
        let t : Fin p := ⟨v/p,(Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using lt)⟩
        have expansion : g+t.val*p=v := by
          change g+v/p*p=v
          rw [← reduction u eq,Nat.mul_comm (v/p) p,Nat.mod_add_div]
        have same : ac19LiftUnit g cp t = u.val := by
          apply Units.ext
          unfold ac19LiftUnit
          rw [ZMod.coe_unitOfCoprime,expansion,ZMod.natCast_zmod_val]
        exact ⟨⟨t,same.symm ▸ u.property⟩,Subtype.ext (Subtype.ext same)⟩
    exact (Nat.card_congr e.symm).trans (acExercise19ExactlyPMinusOnePrimitiveLifts hp po g cp primitive)
  classical
  let : Fintype B := Fintype.ofFinite B
  let (b : B) := Fintype.ofFinite {u : A // toBase u = b}
  change Nat.card A = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toBase),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card,each,Finset.sum_const, nsmul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card,countB,mul_comm]
  rfl

end

section

theorem acExercise11UnusedDivisibilityIsTrue {n p q : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (diff : p ≠ q) (dp : p ∣ n) (dq : q ∣ n) :
    4 ∣ n.totient ∧ (5 : ℕ).totient = 4 ∧ IsCyclic (ZMod 5)ˣ := by
  obtain ⟨a,b,m,ha,hb,eq,co,co'⟩ := ac11Factorisation hn hp hq diff dp dq
  have pp : 2 < p^a := by
    have := hp.two_le
    obtain ⟨r, hr⟩ := hpo
    have q : 3 ≤ p := by omega
    exact q.trans (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have qq : 2 < q^b := by
    have := hq.two_le
    obtain ⟨r, hr⟩ := hqo
    have p : 3 ≤ q := by omega
    exact p.trans (by simpa using Nat.pow_le_pow_right hq.pos hb)
  refine ⟨?_,by decide,ZMod.isCyclic_units_prime (by decide)⟩
  rw [eq,Nat.totient_mul co,Nat.totient_mul co',← mul_assoc]
  exact ((Nat.mul_dvd_mul (Nat.totient_even pp).two_dvd (Nat.totient_even qq).two_dvd).trans (dvd_mul_right _ _))

theorem acExercise13DivisorList (n : ℕ) :
    n ∣ 24 ↔ n ∈ ([1,2,3,4,6,8,12,24] : List ℕ) := by
  have test : ∀ i : Fin 25, i.val ∣ 24 ↔ i.val ∈ ([1,2,3,4,6,8,12,24] : List ℕ) := by decide
  by_cases h : n < 25
  · exact test ⟨n,h⟩
  · exact ⟨fun d => (h (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d))).elim,
      fun m => (h (by simp at m; omega)).elim⟩

theorem acExercise14CyclicThreeNotRealised (n : ℕ) [NeZero n] :
    ¬Nonempty (MulAut (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod 3)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr ((acLateUnitsToAut n).trans e).toEquiv
  change Nat.card (ZMod n)ˣ = Nat.card (ZMod 3) at h
  rw [ac14CardUnits,Nat.card_zmod] at h
  by_cases large : 2 < n
  · have even := Nat.totient_even large
    rw [h] at even
    exact (by decide : ¬ Even (3:ℕ)) even
  · have d : n=1 ∨ n=2 := by have := NeZero.ne n; omega
    rcases d with rfl | rfl <;> contradiction

theorem acExercise18OtherRootsFactor (n : ℕ) (h : 0 < n) (x : ℤ)
    (root : (n : ℤ) ∣ x^2-1) (notOne : ¬(n : ℤ) ∣ x-1) (notNegOne : ¬(n : ℤ) ∣ x+1) :
    1 < Int.gcd (x-1) n ∧ Int.gcd (x-1) n < n := by
  have nd : ((Int.gcd (x-1) n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right _ _
  have bound : Int.gcd (x-1) n ≤ n := Nat.le_of_dvd h (Int.natCast_dvd_natCast.mp nd)
  have high : Int.gcd (x-1) n ≠ n := by
    intro eq
    apply notOne
    rw [← eq]
    exact Int.gcd_dvd_left _ _
  have low : Int.gcd (x-1) n ≠ 1 := by
    intro eq
    have cop : IsCoprime (x-1) (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr eq
    apply notNegOne
    apply cop.symm.dvd_of_dvd_mul_left
    convert root using 1
    ring
  have pos : 0 < Int.gcd (x-1) n := by
    by_contra! hzero
    have z : Int.gcd (x-1) n = 0 := by omega
    rw [z,Nat.cast_zero,zero_dvd_iff] at nd
    have eq := Int.ofNat_eq_zero.mp nd
    omega
  omega

end

section

theorem acExercise14CyclicEightCannotOccur (n : ℕ) [NeZero n] :
    ¬ Nonempty (MulAut (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod 8)) :=
  acExercise14CyclicEightNotRealised (fun j => (autOfCyclicEx08TotientEight j).mp) n

end

end Arche.Lessons.Homomorphisms.AutOfCyclic
