import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Homomorphisms.CharacteristicSubgroups
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Products.ComplementsAndSplitting
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.InternalSemidirectProducts
import Arche.Lessons.Products.SemidirectProducts

open scoped Pointwise MatrixGroups

namespace Arche.Lessons.Products.SemidirectFamilies

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts
open DihedralGroup

section Dihedral

variable (n : ℕ)

def familyDihVertexPerm : DihedralGroup n → Equiv.Perm (ZMod n)
  | r i => semiNamedAffinePerm (ZMod n) i 1
  | sr i => semiNamedAffinePerm (ZMod n) (-i) (-1)

def familyDihVertexAction : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun := familyDihVertexPerm n
  map_one' := by
    ext x
    change 1*x+0=x
    rw [one_mul,add_zero]
  map_mul' x y := by
    cases x <;> cases y <;> ext x <;>
      simp only [familyDihVertexPerm, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, Equiv.Perm.mul_apply,
        semiNamedAffinePerm_apply, Units.val_one, Units.val_neg, one_mul, neg_mul, neg_add_rev] <;> ring

theorem familyDihVertexRotationPower (k : ℕ) (x : ZMod n) :
    familyDihVertexAction n ((r 1 : DihedralGroup n)^k) x=x+k := by
  rw [r_one_pow]
  change 1*x+k=x+k
  rw [one_mul]

theorem familyDihVertexReflection (x : ZMod n) :
    familyDihVertexAction n (sr 0) x = -x := by
  change (-1 : ZMod n)*x+(-0) = -x
  ring

theorem familyDihReflectionConjugatesRotation (k : ℤ) :
    (sr 0 : DihedralGroup n) * (r 1)^k * (sr 0)⁻¹ = (r 1)^(-k) := by
  simp only [r_zpow, one_mul, inv_sr, sr_mul_r, zero_add, sr_mul_sr, zero_sub, Int.cast_neg]

def familyDihRotationSubgroup : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (r (1 : ZMod n))

def familyDihReflectingSubgroup : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (sr (0 : ZMod n))

theorem familyDihRotationSubgroup_carrier (i : ZMod n) : r i ∈ familyDihRotationSubgroup n := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective i
  exact ⟨z,by change (r (1 : ZMod n))^z = r (z : ZMod n); rw [r_zpow,one_mul]⟩

theorem familyDihRotationSubgroup_noReflections (i : ZMod n) : sr i ∉ familyDihRotationSubgroup n := by
  rintro ⟨z,he⟩
  change (r (1 : ZMod n))^z = sr i at he
  rw [r_zpow,one_mul] at he
  cases he

theorem familyDihReflectingSubgroup_carrier (x : DihedralGroup n) :
    x ∈ familyDihReflectingSubgroup n ↔ x=1 ∨ x=sr 0 := by
  constructor
  · intro hm
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hm
    have order : orderOf (sr (0 : ZMod n)) = 2 := orderOf_sr _
    by_cases h : k%2=0
    · have eq : (sr (0 : ZMod n))^k=1 :=
        orderOf_dvd_iff_zpow_eq_one.mp (by rw [order]; exact Int.dvd_of_emod_eq_zero h)
      exact Or.inl (hk.symm.trans eq)
    · have congr : k ≡ 1 [ZMOD (orderOf (sr (0 : ZMod n)) : ℤ)] := by
        rw [order]
        change k%2=1%2
        omega
      exact Or.inr (hk.symm.trans ((zpow_eq_zpow_iff_modEq.mpr congr).trans (zpow_one _)))
  · rintro (rfl | rfl)
    · exact (familyDihReflectingSubgroup n).one_mem
    · exact Subgroup.mem_zpowers _

/-- Proof A gets the normal rotations from index two, then applies the finite criterion. -/
theorem familyFiniteDihedralByIndexAndOrder [NeZero n] :
    (familyDihRotationSubgroup n).Normal ∧
    internalFactorises (familyDihRotationSubgroup n) (familyDihReflectingSubgroup n) ∧
    familyDihRotationSubgroup n ⊓ familyDihReflectingSubgroup n = ⊥ := by
  have rSize : Nat.card (familyDihRotationSubgroup n) = n := by
    rw [familyDihRotationSubgroup,Nat.card_zpowers,orderOf_r_one]
  have sSize : Nat.card (familyDihReflectingSubgroup n) = 2 := by
    rw [familyDihReflectingSubgroup,Nat.card_zpowers,orderOf_sr]
  have pos := NeZero.pos n
  have index : (familyDihRotationSubgroup n).index=2 := by
    have eq := (familyDihRotationSubgroup n).card_mul_index
    rw [rSize,nat_card,mul_comm 2 n] at eq
    exact Nat.eq_of_mul_eq_mul_left pos eq
  have meet : familyDihRotationSubgroup n ⊓ familyDihReflectingSubgroup n = ⊥ := by
    apply bot_unique
    intro x hx
    rcases (familyDihReflectingSubgroup_carrier n x).mp hx.2 with he | he
    · exact Subgroup.mem_bot.mpr he
    · exact False.elim (familyDihRotationSubgroup_noReflections n 0 (he ▸ hx.1))
  refine ⟨Subgroup.normal_of_index_eq_two index,?_,meet⟩
  apply (internalFiniteCriterionByCounting (familyDihRotationSubgroup n)
    (familyDihReflectingSubgroup n)).1 meet
  rw [rSize,sSize,nat_card,mul_comm n 2]

private def familyDihFromCyclicRotation [NeZero n] : Multiplicative (ZMod n) →* DihedralGroup n :=
  semiNamedCyclicPowers n (r 1) r_one_pow_n

private def familyDihFromCyclicReflection : Multiplicative (ZMod 2) →* DihedralGroup n :=
  semiNamedCyclicPowers 2 (sr 0) (by rw [pow_two,sr_mul_sr,sub_self,r_zero])

private theorem familyDihFromCyclicRotation_apply [NeZero n] (i : Multiplicative (ZMod n)) :
    familyDihFromCyclicRotation n i=r i.toAdd := by
  rw [familyDihFromCyclicRotation,semiNamedCyclicPowers_apply,r_one_pow,ZMod.natCast_zmod_val]

/-- Proof B constructs the map using compatibility, and reads its kernel at vertex zero. -/
noncomputable def familyFiniteDihedralByUniversalProperty [NeZero n] :
    SemiNamedDihedral (ZMod n) ≃* DihedralGroup n := by
  let α := familyDihFromCyclicRotation n
  let β := familyDihFromCyclicReflection n
  have compat : semidirectCompatible (semiNamedReflection (ZMod n)) α β := by
    intro j i
    have alternatives : j.toAdd=0 ∨ j.toAdd=1 := (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) j.toAdd
    rcases alternatives with h | h
    · have hj : j=1 := Multiplicative.toAdd.injective h
      rw [hj,map_one,map_one,one_mul,inv_one,mul_one]
      rfl
    · have hj : j=Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h
      rw [hj]
      change α (Multiplicative.ofAdd ((-1 : ZMod n)^((1 : ZMod 2).val)*i.toAdd)) =
        (sr 0)^((1 : ZMod 2).val) * α i * ((sr 0)^((1 : ZMod 2).val))⁻¹
      rw [show (1 : ZMod 2).val=1 by decide, pow_one,pow_one,neg_one_mul]
      change familyDihFromCyclicRotation n _ = sr 0 * familyDihFromCyclicRotation n _ * (sr 0)⁻¹
      rw [familyDihFromCyclicRotation_apply,familyDihFromCyclicRotation_apply,inv_sr,sr_mul_r,
          zero_add,sr_mul_sr,zero_sub]
      rfl
  let θ := semidirectMapFromFactors (semiNamedReflection (ZMod n)) α β compat
  have injective : Function.Injective θ := by
    apply (MonoidHom.ker_eq_bot_iff θ).mp
    apply bot_unique
    intro x he
    have eq : α x.left * β x.right = 1 := he
    have fixed : familyDihVertexAction n (β x.right) 0 = 0 := by
      have alternatives : x.right.toAdd=0 ∨ x.right.toAdd=1 := (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) _
      rcases alternatives with h | h
      · change familyDihVertexAction n ((sr 0)^x.right.toAdd.val) 0=0
        rw [h,ZMod.val_zero,pow_zero,map_one]; rfl
      · change familyDihVertexAction n ((sr 0)^x.right.toAdd.val) 0=0
        rw [h,show (1 : ZMod 2).val=1 by decide,pow_one,familyDihVertexReflection,neg_zero]
    have atZero := congrArg (fun y : DihedralGroup n => familyDihVertexAction n y 0) eq
    rw [map_mul,map_one,Equiv.Perm.mul_apply] at atZero
    change familyDihVertexAction n (α x.left) (familyDihVertexAction n (β x.right) 0) = 0 at atZero
    rw [fixed] at atZero
    change familyDihVertexAction n ((r 1)^x.left.toAdd.val) 0=0 at atZero
    rw [familyDihVertexRotationPower,zero_add,ZMod.natCast_zmod_val] at atZero
    have leftOne : x.left=1 := Multiplicative.toAdd.injective atZero
    rw [leftOne,map_one,one_mul] at eq
    have alternatives : x.right.toAdd=0 ∨ x.right.toAdd=1 := (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) _
    have rightOne : x.right=1 := by
      rcases alternatives with h | h
      · exact Multiplicative.toAdd.injective h
      · change (sr 0 : DihedralGroup n)^x.right.toAdd.val=1 at eq
        rw [h,show (1 : ZMod 2).val=1 by decide,pow_one,one_def] at eq
        cases eq
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext leftOne rightOne)
  have size : Nat.card (SemiNamedDihedral (ZMod n)) = Nat.card (DihedralGroup n) := by
    rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
    change Nat.card (ZMod n)*Nat.card (ZMod 2)=Nat.card (DihedralGroup n)
    rw [Nat.card_zmod,Nat.card_zmod,nat_card,mul_comm n 2]
  let : Fintype (SemiNamedDihedral (ZMod n)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  exact MulEquiv.ofBijective θ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective,size⟩)

/-- The order-and-index route first recognizes the internal product, then relabels its factors. -/
noncomputable def familyFiniteDihedralByRecognition [NeZero n] :
    SemiNamedDihedral (ZMod n) ≃* DihedralGroup n := by
  let R := familyDihRotationSubgroup n
  let S := familyDihReflectingSubgroup n
  haveI : R.Normal := (familyFiniteDihedralByIndexAndOrder n).1
  let a : Multiplicative (ZMod n) →* R := (familyDihFromCyclicRotation n).codRestrict R (fun i => by
    rw [familyDihFromCyclicRotation_apply]
    exact familyDihRotationSubgroup_carrier n _)
  let b : Multiplicative (ZMod 2) →* S := (familyDihFromCyclicReflection n).codRestrict S
    (fun j => ⟨j.toAdd.val, by
      change (sr 0 : DihedralGroup n)^((j.toAdd.val : ℕ) : ℤ)=familyDihFromCyclicReflection n j
      rw [zpow_natCast]
      rfl⟩)
  have aApply (i : Multiplicative (ZMod n)) : (a i).val = r i.toAdd :=
    familyDihFromCyclicRotation_apply n i
  have bApply (j : Multiplicative (ZMod 2)) : (b j).val = (sr 0)^j.toAdd.val := rfl
  have aBijective : Function.Bijective a := by
    constructor
    · intro i j he
      have hh := congrArg Subtype.val he
      rw [aApply,aApply] at hh
      exact Multiplicative.toAdd.injective (DihedralGroup.r.inj hh)
    · rintro ⟨g,hg⟩
      cases g with
      | r i => exact ⟨Multiplicative.ofAdd i,Subtype.ext (aApply _)⟩
      | sr i => exact (familyDihRotationSubgroup_noReflections n i hg).elim
  have bZero : (b 1).val=1 := congrArg Subtype.val (map_one b)
  have bOne : (b (Multiplicative.ofAdd 1)).val=sr 0 := by
    rw [bApply]
    change (sr 0 : DihedralGroup n)^((1 : ZMod 2).val)=sr 0
    rw [show (1 : ZMod 2).val=1 by decide,pow_one]
  have cases2 (j : Multiplicative (ZMod 2)) : j=1 ∨ j=Multiplicative.ofAdd 1 :=
    ((by decide : ∀ i : ZMod 2, i=0 ∨ i=1) j.toAdd).imp
      (fun he => Multiplicative.toAdd.injective he) (fun he => Multiplicative.toAdd.injective he)
  have bBijective : Function.Bijective b := by
    constructor
    · intro j k eq
      have he := congrArg Subtype.val eq
      rcases cases2 j with rfl | rfl <;> rcases cases2 k with rfl | rfl <;>
        simp only [bZero,bOne] at he ⊢
      all_goals rw [one_def] at he; cases he
    · rintro ⟨g,hg⟩
      rcases (familyDihReflectingSubgroup_carrier n _).mp hg with rfl | rfl
      · exact ⟨1,Subtype.ext bZero⟩
      · exact ⟨Multiplicative.ofAdd 1,Subtype.ext bOne⟩
  let aIso := MulEquiv.ofBijective a aBijective
  let bIso := MulEquiv.ofBijective b bBijective
  have compatible (j : Multiplicative (ZMod 2)) : ∀ i : Multiplicative (ZMod n),
      a (semiNamedReflection (ZMod n) j i)=internalConjugationAction R S (b j) (a i) := by
    intro i
    apply Subtype.ext
    change (a (semiNamedReflection (ZMod n) j i)).val=(b j).val*(a i).val*((b j).val)⁻¹
    rcases cases2 j with rfl | rfl
    · rw [bZero,map_one,one_mul,inv_one,mul_one]
      rfl
    · rw [aApply,aApply,bOne]
      change r ((-1 : ZMod n)^((1 : ZMod 2).val)*i.toAdd) = sr 0 * r i.toAdd * (sr 0)⁻¹
      rw [show (1 : ZMod 2).val=1 by decide,pow_one,neg_one_mul,inv_sr,sr_mul_r,
        zero_add,sr_mul_sr,zero_sub]
  let relabel : SemiNamedDihedral (ZMod n) ≃* (R ⋊[internalConjugationAction R S] S) :=
    SemidirectProduct.congr aIso bIso
    (fun j => MulEquiv.ext (fun i => compatible j i))
  exact relabel.trans (internalSemidirectByMoving R S (familyFiniteDihedralByIndexAndOrder n).2.1
    (familyFiniteDihedralByIndexAndOrder n).2.2)

end Dihedral

end

section

open Arche.Lessons.Products.SemidirectProducts

section GeneralisedDihedral

variable (A : Type*) [CommGroup A]

def familyInversion : MulAut A where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

theorem familyInversionSq : familyInversion A ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  change x⁻¹⁻¹ = x
  exact inv_inv x

abbrev FamiliesC2 := Multiplicative (ZMod 2)

def familyReflectionSign : FamiliesC2 := Multiplicative.ofAdd 1

theorem familySignTwoElements : ∀ j : FamiliesC2, j=1 ∨ j=familyReflectionSign := by decide

private theorem familySignNe : familyReflectionSign ≠ 1 := by decide
private theorem familySignSq : familyReflectionSign*familyReflectionSign=1 := by decide

def familyInversionAction : FamiliesC2 →* MulAut A :=
  semiNamedCyclicPowers 2 (familyInversion A) (familyInversionSq A)

abbrev FamilyDihedral := A ⋊[familyInversionAction A] FamiliesC2

private theorem familyInversionActionAtSign (x : A) :
    familyInversionAction A familyReflectionSign x=x⁻¹ := by
  change ((familyInversion A)^1) x = x⁻¹
  rw [pow_one]
  rfl

def familyDihRotation (a : A) : FamilyDihedral A := ⟨a,1⟩
def familyDihReflection (a : A) : FamilyDihedral A := ⟨a,familyReflectionSign⟩

theorem familyDihMultiplyRotation (a b : A) (h : FamiliesC2) :
    familyDihRotation A a * (⟨b,h⟩ : FamilyDihedral A) = ⟨a*b,h⟩ := by
  ext
  · change a * familyInversionAction A 1 b = a*b
    rw [map_one]
    rfl
  · change 1*h=h
    exact one_mul h

theorem familyDihMultiplyReflection (a b : A) (h : FamiliesC2) :
    familyDihReflection A a * (⟨b,h⟩ : FamilyDihedral A) =
      ⟨a*b⁻¹,familyReflectionSign*h⟩ := by
  ext
  · change a*familyInversionAction A familyReflectionSign b = _
    rw [familyInversionActionAtSign]
  · rfl

theorem familyDihReflectionHasOrderTwo (a : A) :
    orderOf (familyDihReflection A a) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [pow_two]
    change familyDihReflection A a * ⟨a,familyReflectionSign⟩ = 1
    rw [familyDihMultiplyReflection,mul_inv_cancel,familySignSq]
    rfl
  · exact fun he => familySignNe (congrArg SemidirectProduct.right he)

theorem familyDihReflectionInverse (a : A) :
    (familyDihReflection A a)⁻¹ = familyDihReflection A a := by
  have sq := pow_orderOf_eq_one (familyDihReflection A a)
  rw [familyDihReflectionHasOrderTwo] at sq
  exact (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using sq)).symm

theorem familyDihReflectionInvertsRotation (a b : A) :
    familyDihReflection A a * familyDihRotation A b * (familyDihReflection A a)⁻¹ =
      familyDihRotation A b⁻¹ := by
  rw [familyDihReflectionInverse]
  unfold familyDihRotation
  rw [familyDihMultiplyReflection, mul_one]
  change familyDihReflection A (a*b⁻¹) * ⟨a,familyReflectionSign⟩ = _
  rw [familyDihMultiplyReflection,familySignSq]
  exact SemidirectProduct.ext (by rw [mul_comm a b⁻¹,mul_assoc,mul_inv_cancel,mul_one]) rfl

theorem familyDihTrivialIffAllSquaresOne :
    semidirectTrivialAction (familyInversionAction A) ↔ ∀ x : A, x*x=1 := by
  constructor
  · intro trivial x
    have e := trivial familyReflectionSign x
    rw [familyInversionActionAtSign] at e
    exact (congrArg (fun y => y*x) e).symm.trans (inv_mul_cancel x)
  · intro hs h x
    rcases familySignTwoElements h with eq | eq
    · rw [eq,map_one]
      rfl
    · rw [eq,familyInversionActionAtSign]
      exact (eq_inv_of_mul_eq_one_left (hs x)).symm

theorem familyDihAbelianIffAllSquaresOne :
    semidirectPairwiseCommutes (FamilyDihedral A) ↔ ∀ x : A, x*x=1 := by
  rw [semidirectAbelianByDirectProduct]
  exact ⟨fun h => (familyDihTrivialIffAllSquaresOne A).mp h.2.2,
    fun h => ⟨mul_comm,mul_comm,(familyDihTrivialIffAllSquaresOne A).mpr h⟩⟩

theorem familyDihCentreWhenNontrivial (existsNonSquareOne : ∃ a : A, a*a≠1)
    (x : FamilyDihedral A) :
    x ∈ Subgroup.center (FamilyDihedral A) ↔ x.right=1 ∧ x.left*x.left=1 := by
  rw [semidirectCentreWhenBaseAbelian]
  constructor
  · rintro ⟨_,fix,id⟩
    refine ⟨?_,?_⟩
    · rcases familySignTwoElements x.right with eq | eq
      · exact eq
      · obtain ⟨a,ha⟩ := existsNonSquareOne
        have atA : familyInversionAction A x.right a = a := DFunLike.congr_fun id a
        rw [eq,familyInversionActionAtSign] at atA
        exact False.elim (ha ((congrArg (fun y => y*a) atA).symm.trans (inv_mul_cancel a)))
    · have eq := fix familyReflectionSign
      rw [familyInversionActionAtSign] at eq
      exact (congrArg (fun y => y*x.left) eq).symm.trans (inv_mul_cancel _)
  · rintro ⟨h,sq⟩
    refine ⟨Subgroup.mem_center_iff.mpr (fun z => mul_comm z _),?_,?_⟩
    · intro k
      rcases familySignTwoElements k with eq | eq
      · rw [eq,map_one]; rfl
      · rw [eq,familyInversionActionAtSign]
        exact (eq_inv_of_mul_eq_one_left sq).symm
    · rw [h,map_one]

theorem familyDihConjugateByRotation (a b : A) :
    familyDihRotation A b * familyDihReflection A a * (familyDihRotation A b)⁻¹ =
      familyDihReflection A (a*b^2) := by
  have inv : (familyDihRotation A b)⁻¹ = familyDihRotation A b⁻¹ := by
    change (SemidirectProduct.inl b : FamilyDihedral A)⁻¹ = SemidirectProduct.inl b⁻¹
    rw [map_inv]
  rw [inv]
  change familyDihRotation A b * ⟨a,familyReflectionSign⟩ * _ = _
  rw [familyDihMultiplyRotation]
  change familyDihReflection A (b*a) * ⟨b⁻¹,1⟩ = _
  rw [familyDihMultiplyReflection,inv_inv,mul_one,pow_two]
  exact SemidirectProduct.ext (by ac_rfl) rfl

theorem familyDihConjugateByReflection (a b : A) :
    familyDihReflection A b * familyDihReflection A a * (familyDihReflection A b)⁻¹ =
      familyDihReflection A (a*(a⁻¹*b)^2) := by
  rw [familyDihReflectionInverse]
  change familyDihReflection A b * ⟨a,familyReflectionSign⟩ * _ = _
  rw [familyDihMultiplyReflection,familySignSq]
  change familyDihRotation A (b*a⁻¹) * ⟨b,familyReflectionSign⟩ = _
  rw [familyDihMultiplyRotation,pow_two]
  apply SemidirectProduct.ext
  swap
  · rfl
  change (b*a⁻¹)*b = a*((a⁻¹*b)*(a⁻¹*b))
  calc
    _ = (b*a⁻¹)*b*(a*a⁻¹) := by rw [mul_inv_cancel,mul_one]
    _ = _ := by ac_rfl

theorem familyDihReflectionConjugacy (a c : A) :
    IsConj (familyDihReflection A a) (familyDihReflection A c) ↔ ∃ b : A, c=a*b^2 := by
  rw [isConj_iff]
  constructor
  · rintro ⟨x,eq⟩
    rcases familySignTwoElements x.right with h | h
    · have hx : x = familyDihRotation A x.left := SemidirectProduct.ext rfl h
      rw [hx,familyDihConjugateByRotation] at eq
      exact ⟨x.left,(congrArg SemidirectProduct.left eq).symm⟩
    · have hx : x = familyDihReflection A x.left := SemidirectProduct.ext rfl h
      rw [hx,familyDihConjugateByReflection] at eq
      exact ⟨a⁻¹*x.left,(congrArg SemidirectProduct.left eq).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨familyDihRotation A b,familyDihConjugateByRotation A a b⟩

def familySquareSubgroup : Subgroup A := (powMonoidHom 2 : A →* A).range

theorem familyDihProjectionPreservesClass {x y : FamilyDihedral A} (conj : IsConj x y) :
    x.right=y.right := by
  obtain ⟨g,rel⟩ := conj
  have eq := congrArg (SemidirectProduct.rightHom : FamilyDihedral A →* FamiliesC2) rel
  rw [map_mul,map_mul] at eq
  change ((g : FamilyDihedral A).right)*x.right = y.right*((g : FamilyDihedral A).right) at eq
  exact mul_left_cancel (eq.trans (mul_comm _ _))

theorem familyDihReflectionConjugatesExact (a : A) (x : FamilyDihedral A) :
    x ∈ conjugatesOf (familyDihReflection A a) ↔
      ∃ b ∈ familySquareSubgroup A, x=familyDihReflection A (a*b) := by
  constructor
  · intro hm
    have right := (familyDihProjectionPreservesClass A hm).symm
    have point : x = familyDihReflection A x.left := SemidirectProduct.ext rfl right
    rw [point] at hm
    obtain ⟨b,eq⟩ := (familyDihReflectionConjugacy A a x.left).mp hm
    exact ⟨b^2,⟨b,rfl⟩,point.trans (congrArg (familyDihReflection A) eq)⟩
  · rintro ⟨b,⟨c,rfl⟩,rfl⟩
    exact (familyDihReflectionConjugacy A a _).mpr ⟨c,rfl⟩

noncomputable def familyDihReflectionClassEquivSquares (a : A) :
    conjugatesOf (familyDihReflection A a) ≃ familySquareSubgroup A := by
  let f : familySquareSubgroup A → conjugatesOf (familyDihReflection A a) :=
    fun b => ⟨familyDihReflection A (a*b.val),(familyDihReflectionConjugatesExact A a _).mpr
      ⟨b.val,b.property,rfl⟩⟩
  apply (Equiv.ofBijective f ?_).symm
  constructor
  · intro b c he
    exact Subtype.ext (mul_left_cancel (congrArg
      (fun z : conjugatesOf (familyDihReflection A a) => z.val.left) he))
  · intro x
    obtain ⟨b,hb,eq⟩ := (familyDihReflectionConjugatesExact A a x).mp x.property
    exact ⟨⟨b,hb⟩,Subtype.ext eq.symm⟩

theorem familyDihReflectionClassSize (a : A) :
    (conjugatesOf (familyDihReflection A a)).ncard = Nat.card (familySquareSubgroup A) :=
  Nat.card_congr (familyDihReflectionClassEquivSquares A a)

theorem familyDihReflectionClassesBySquareCosets (a c : A) :
    IsConj (familyDihReflection A a) (familyDihReflection A c) ↔
      (a : A ⧸ familySquareSubgroup A) = (c : A ⧸ familySquareSubgroup A) := by
  rw [familyDihReflectionConjugacy]
  refine Iff.trans ?_ (QuotientGroup.mk'_eq_mk' (N := familySquareSubgroup A)).symm
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b^2,⟨b,rfl⟩,rfl⟩
  · rintro ⟨z,⟨b,rfl⟩,eq⟩
    exact ⟨b,eq.symm⟩


end GeneralisedDihedral

end

section

open scoped RealInnerProductSpace

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtract f(0), then use the squared-distance expression for the real inner product. -/
theorem familyOriginAdjustedPreservesInner (f : E → E) (isom : Isometry f) (x y : E) :
    ⟪f x-f 0,f y-f 0⟫ = ⟪x,y⟫ := by
  let g : E → E := fun x => f x-f 0
  have preserve (u v : E) : ‖g u-g v‖ = ‖u-v‖ := by
    change ‖f u-f 0-(f v-f 0)‖ = _
    rw [show f u-f 0-(f v-f 0)=f u-f v by abel,← dist_eq_norm,← dist_eq_norm,isom.dist_eq]
  have zero : g 0 = 0 := sub_self _
  have norms (u : E) : ‖g u‖ = ‖u‖ := by
    have eq := preserve u 0
    simpa only [zero,sub_zero] using eq
  have polar := norm_sub_sq_real (g x) (g y)
  rw [preserve,norms,norms,norm_sub_sq_real x y] at polar
  linear_combination polar / 2

/-- The squared norm of g(cx+dy)−c g(x)−d g(y) is the corresponding zero norm. -/
theorem familyOriginAdjustedLinearCombination (f : E → E) (isom : Isometry f)
    (x y : E) (c d : ℝ) :
    f (c • x + d • y) - f 0 = c • (f x-f 0) + d • (f y-f 0) := by
  let g : E → E := fun x => f x-f 0
  let z := c • x + d • y
  have inner (u v : E) : ⟪g u,g v⟫ = ⟪u,v⟫ :=
    familyOriginAdjustedPreservesInner f isom u v
  have sq : ‖g z-(c • g x+d • g y)‖^2 = ‖z-(c • x+d • y)‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner]
  rw [show z-(c • x+d • y)=0 from sub_self _,norm_zero,zero_pow (by decide : (2 : ℕ)≠0)] at sq
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero sq))

def familyOriginAdjustedLinearIsometry (f : E → E) (isom : Isometry f) : E →ₗᵢ[ℝ] E where
  toLinearMap :=
    { toFun := fun x => f x-f 0
      map_add' x y := by simpa only [one_smul] using familyOriginAdjustedLinearCombination f isom x y 1 1
      map_smul' c x := by
        simpa only [zero_smul,add_zero,RingHom.id_apply] using familyOriginAdjustedLinearCombination f isom x 0 c 0 }
  norm_map' x := by
    change ‖f x-f 0‖ = ‖x‖
    rw [← dist_eq_norm, isom.dist_eq, dist_zero_right]

variable [FiniteDimensional ℝ E]

noncomputable def familyIsometryLinearPart (f : E → E) (isom : Isometry f) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.ofSurjective (familyOriginAdjustedLinearIsometry f isom)
    (LinearMap.injective_iff_surjective.mp (familyOriginAdjustedLinearIsometry f isom).injective)

theorem familyIsometryUniqueAffine (f : E → E) (isom : Isometry f) :
    ∃! q : (E ≃ₗᵢ[ℝ] E) × E, ∀ x, f x = q.1 x + q.2 := by
  let A := familyIsometryLinearPart f isom
  have atPoint (x : E) : A x = f x-f 0 := rfl
  refine ⟨(A,f 0),fun x => (sub_eq_iff_eq_add.mp (atPoint x).symm),?_⟩
  rintro ⟨B,b⟩ hb
  have base : f 0=b := by simpa only [map_zero,zero_add] using hb 0
  refine Prod.ext (LinearIsometryEquiv.ext (fun x => ?_)) base.symm
  rw [atPoint,base,hb x,add_sub_cancel_right]

omit [FiniteDimensional ℝ E] in
theorem familyAffineLinearIsometryComposition (A C : E ≃ₗᵢ[ℝ] E) (b d x : E) :
    A (C x + d) + b = (C.trans A) x + (A d+b) := by
  rw [map_add,add_assoc]
  rfl

omit [FiniteDimensional ℝ E] in
theorem familyAffineLinearIsometryInverse (A : E ≃ₗᵢ[ℝ] E) (b x : E) :
    A (A.symm x-A.symm b)+b=x ∧ A.symm (A x+b)-A.symm b=x := by
  constructor
  · rw [map_sub,A.apply_symm_apply,A.apply_symm_apply,sub_add_cancel]
  · rw [map_add,A.symm_apply_apply,add_sub_cancel_right]

omit [FiniteDimensional ℝ E] in
theorem familyAffineLinearIsometryConjugatesTranslation (A : E ≃ₗᵢ[ℝ] E) (b x : E) :
    A (A.symm x+b)=x+A b := by rw [map_add,A.apply_symm_apply]

def familyEuclideanLinearAction : (E ≃ₗᵢ[ℝ] E) →* MulAut (Multiplicative E) where
  toFun A :=
    { toFun := fun x => Multiplicative.ofAdd (A x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (A.symm x.toAdd)
      left_inv := A.symm_apply_apply
      right_inv := A.apply_symm_apply
      map_mul' := A.map_add }
  map_one' := MulEquiv.ext (fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext (fun _ => rfl)

abbrev FamiliesEuclideanProduct := Multiplicative E ⋊[familyEuclideanLinearAction (E := E)] (E ≃ₗᵢ[ℝ] E)

def familyEuclideanPermutation (A : E ≃ₗᵢ[ℝ] E) (b : E) : Equiv.Perm E where
  toFun x := A x+b
  invFun x := A.symm (x-b)
  left_inv x := by
    change A.symm (A x+b-b)=x
    rw [add_sub_cancel_right,A.symm_apply_apply]
  right_inv x := by
    change A (A.symm (x-b))+b=x
    rw [A.apply_symm_apply,sub_add_cancel]

def familyEuclideanPermRepresentation : FamiliesEuclideanProduct (E := E) →* Equiv.Perm E where
  toFun x := familyEuclideanPermutation x.right x.left.toAdd
  map_one' := by
    ext x
    change x+0=x
    rw [add_zero]
  map_mul' x y := by
    ext z
    change x.right (y.right z)+(x.left.toAdd+x.right y.left.toAdd) =
      x.right (y.right z+y.left.toAdd)+x.left.toAdd
    rw [map_add]
    abel

omit [FiniteDimensional ℝ E] in
theorem familyEuclideanPermutationIsometry (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    Isometry (familyEuclideanPermutation A b) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖A x+b-(A y+b)‖=‖x-y‖
  rw [show A x+b-(A y+b)=A x-A y by abel,← map_sub,A.norm_map]

omit [FiniteDimensional ℝ E] in
theorem familyEuclideanPermRepresentationInjective :
    Function.Injective (familyEuclideanPermRepresentation (E := E)) := by
  intro x y he
  have b := congrArg (fun p : Equiv.Perm E => p 0) he
  change x.right 0+x.left.toAdd=y.right 0+y.left.toAdd at b
  rw [map_zero,map_zero,zero_add,zero_add] at b
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective b) (LinearIsometryEquiv.ext (fun z => ?_))
  have apply := congrArg (fun p : Equiv.Perm E => p z) he
  change x.right z+x.left.toAdd=y.right z+y.left.toAdd at apply
  rw [b] at apply
  exact add_right_cancel apply

theorem familyEuclideanImageExactlyIsometries (p : Equiv.Perm E) :
    p ∈ (familyEuclideanPermRepresentation (E := E)).range ↔ Isometry p := by
  constructor
  · rintro ⟨x,rfl⟩
    exact familyEuclideanPermutationIsometry x.right x.left.toAdd
  · intro iso
    obtain ⟨⟨A,b⟩,eq,_⟩ := familyIsometryUniqueAffine p iso
    exact ⟨⟨Multiplicative.ofAdd b,A⟩,Equiv.ext (fun x => (eq x).symm)⟩

noncomputable def familyEuclideanIsometriesAsSemidirectProduct :
    FamiliesEuclideanProduct (E := E) ≃* (familyEuclideanPermRepresentation (E := E)).range :=
  MonoidHom.ofInjective familyEuclideanPermRepresentationInjective

omit [FiniteDimensional ℝ E] in
theorem familyEuclideanLinearPartKernel :
    (SemidirectProduct.rightHom : FamiliesEuclideanProduct (E := E) →* (E ≃ₗᵢ[ℝ] E)).ker =
      SemidirectProduct.inl.range :=
  Arche.Lessons.Products.SemidirectProducts.semidirectProjectionKernel _

omit [FiniteDimensional ℝ E] in
theorem familyEuclideanFixesZero (g : FamiliesEuclideanProduct (E := E)) :
    familyEuclideanPermRepresentation g 0=0 ↔
      g ∈ (SemidirectProduct.inr : (E ≃ₗᵢ[ℝ] E) →* FamiliesEuclideanProduct (E := E)).range := by
  rw [Arche.Lessons.Products.SemidirectProducts.semidirectMemComplement]
  change g.right 0+g.left.toAdd=0 ↔ g.left=1
  rw [map_zero,zero_add]
  exact ⟨fun h => Multiplicative.toAdd.injective h,fun h => congrArg Multiplicative.toAdd h⟩

end Euclidean

theorem familyOrthogonalMatrixFromLinearIsometry {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    A.toLinearEquiv.toLinearMap.toMatrix b.toBasis b.toBasis ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  exact A.toMatrix_mem_unitaryGroup b b

end

section

open Arche.Lessons.Products.SemidirectProducts
open scoped MatrixGroups

section AffineLine

variable {F : Type*} [Field F]

local notation "Affine" => SemiNamedAffine F
local notation "aff" => semiNamedAffinePair F

theorem familyAffineConjugation (b d : F) (a c : Fˣ) :
    aff d c * aff b a * (aff d c)⁻¹ = aff ((c : F)*b+d*(1-(a : F))) a := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  rw [semiNamedAffinePair_mul,semiNamedAffinePair_mul]
  ext
  · change d+(c : F)*b = (c : F)*b+d*(1-(a : F))+(a : F)*d
    ring
  · exact congrArg Units.val (mul_comm c a)

theorem familyAffineTranslationFixed (b x : F) :
    semiNamedAffinePerm F b 1 x=x ↔ b=0 := by
  change (1 : F)*x+b=x ↔ _
  rw [one_mul,add_eq_left]

theorem familyAffineNontranslationFixed (b : F) (a : Fˣ) (ha : a≠1) (x : F) :
    semiNamedAffinePerm F b a x=x ↔ x=b/(1-(a : F)) := by
  have nonzero : 1-(a : F)≠0 := sub_ne_zero.mpr (fun h => ha (Units.ext h.symm))
  change (a : F)*x+b=x ↔ _
  rw [eq_div_iff nonzero]
  constructor <;> intro eq <;> linear_combination -eq

theorem familyAffineUniqueFixedPoint (b : F) (a : Fˣ) (ha : a≠1) :
    ∃! x, semiNamedAffinePerm F b a x=x := by
  exact ⟨b/(1-(a : F)),(familyAffineNontranslationFixed b a ha _).mpr rfl,
    fun x => (familyAffineNontranslationFixed b a ha x).mp⟩

theorem familyAffineConjugacyPreservesMultiplier (x y : Affine) (conj : IsConj x y) :
    x.right=y.right := by
  obtain ⟨g,eq⟩ := isConj_iff.mp conj
  have e := congrArg (SemidirectProduct.rightHom : Affine →* Fˣ) eq
  rw [map_mul,map_mul,map_inv,mul_comm (SemidirectProduct.rightHom g), mul_assoc,
    mul_inv_cancel,mul_one] at e
  exact e

theorem familyAffineNontranslationClassBySliding (b d : F) (a : Fˣ) (ha : a≠1) :
    IsConj (aff b a) (aff d a) := by
  let k := (d-b)/(1-(a : F))
  have hk : k*(1-(a : F))=d-b :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr (fun h => ha (Units.ext h.symm))))
  apply isConj_iff.mpr
  refine ⟨aff k 1,?_⟩
  rw [familyAffineConjugation,Units.val_one,one_mul,hk,add_sub_cancel]

theorem familyAffineNonzeroTranslationsClass (b d : F) (hb : b≠0) (hd : d≠0) :
    IsConj (aff b 1) (aff d 1) := by
  let c : Fˣ := Units.mk0 (d/b) (div_ne_zero hd hb)
  apply isConj_iff.mpr
  refine ⟨aff 0 c,?_⟩
  rw [familyAffineConjugation,zero_mul,add_zero]
  change aff ((d/b)*b) 1 = _
  rw [div_mul_cancel₀ _ hb]

theorem familyAffineTranslationClassExact (b d : F) (hb : b≠0) :
    IsConj (aff b 1) (aff d 1) ↔ d≠0 := by
  constructor
  · rintro ⟨g,eq⟩ hd
    have formula := isConj_iff.mp (show IsConj (aff b 1) (aff d 1) from ⟨g,eq⟩)
    obtain ⟨g,he⟩ := formula
    cases g with
    | mk x a =>
      change aff x.toAdd a * aff b 1 * (aff x.toAdd a)⁻¹ = aff d 1 at he
      rw [familyAffineConjugation,Units.val_one,sub_self,mul_zero,add_zero,hd] at he
      exact (mul_ne_zero (Units.ne_zero a) hb) (congrArg (fun z : Affine => z.left.toAdd) he)
  · exact familyAffineNonzeroTranslationsClass b d hb

theorem familyAffineSameMultiplierClassExact (b d : F) (a c : Fˣ) (ha : a≠1) :
    IsConj (aff b a) (aff d c) ↔ a=c := by
  constructor
  · exact familyAffineConjugacyPreservesMultiplier _ _
  · rintro rfl
    exact familyAffineNontranslationClassBySliding b d a ha

/-- An affine map fixing x has offset (1−a)x, so this stabiliser is abelian. -/
theorem familyAffinePointStabiliserCommutative (x : F) (f g : Affine)
    (hf : semiNamedToAffinePerm F f x=x) (hg : semiNamedToAffinePerm F g x=x) :
    Commute f g := by
  cases f with
  | mk b a =>
    cases g with
    | mk d c =>
      change (a : F)*x+b.toAdd=x at hf
      change (c : F)*x+d.toAdd=x at hg
      have hb : b.toAdd=(1-(a : F))*x := by linear_combination hf
      have hd : d.toAdd=(1-(c : F))*x := by linear_combination hg
      show aff b.toAdd a * aff d.toAdd c = aff d.toAdd c * aff b.toAdd a
      rw [semiNamedAffinePair_mul,semiNamedAffinePair_mul,hb,hd,mul_comm a c]
      congr 1
      ring

/-- Proof B identifies the centraliser by preserving the unique fixed point. -/
theorem familyAffineNontranslationCentraliserAtFixedPoint (b : F) (a : Fˣ) (ha : a≠1)
    (g : Affine) :
    Commute (aff b a) g ↔ semiNamedToAffinePerm F g (b/(1-(a : F))) = b/(1-(a : F)) := by
  let x := b/(1-(a : F))
  have fx : semiNamedToAffinePerm F (aff b a) x = x :=
    (familyAffineNontranslationFixed b a ha x).mpr rfl
  constructor
  · intro hm
    have commute := congrArg (fun p : Affine => semiNamedToAffinePerm F p x) hm.eq
    rw [map_mul,map_mul] at commute
    change semiNamedToAffinePerm F (aff b a) (semiNamedToAffinePerm F g x) =
      semiNamedToAffinePerm F g (semiNamedToAffinePerm F (aff b a) x) at commute
    rw [fx] at commute
    exact (familyAffineNontranslationFixed b a ha _).mp commute
  · exact familyAffinePointStabiliserCommutative x (aff b a) g fx

theorem familyAffineNonzeroTranslationCentraliser (b : F) (hb : b≠0) (g : Affine) :
    Commute g (aff b 1) ↔ g.right=1 := by
  cases g with
  | mk d c =>
    change Commute (aff d.toAdd c) (aff b 1) ↔ c=1
    rw [commute_iff_eq,← mul_inv_eq_iff_eq_mul, familyAffineConjugation,Units.val_one,sub_self,mul_zero,add_zero]
    constructor
    · intro he
      have eq : (c : F)*b=b := congrArg (fun z : Affine => z.left.toAdd) he
      exact Units.ext (mul_right_cancel₀ hb (by rw [eq,Units.val_one,one_mul]))
    · rintro rfl
      rw [Units.val_one,one_mul]

def familyAffineStabiliserAt (x : F) : Subgroup Affine :=
  (MulAction.stabilizer (Equiv.Perm F) x).comap (semiNamedToAffinePerm F)

theorem familyAffineFixedPointStabiliserEquation (x b : F) (a : Fˣ) :
    aff b a ∈ familyAffineStabiliserAt x ↔ b=(1-(a : F))*x := by
  change (a : F)*x+b=x ↔ b=(1-(a : F))*x
  constructor <;> intro eq <;> linear_combination eq

noncomputable def familyAffineStabiliserEquivUnits (x : F) : familyAffineStabiliserAt x ≃ Fˣ where
  toFun p := p.val.right
  invFun a := ⟨aff ((1-(a : F))*x) a,(familyAffineFixedPointStabiliserEquation x _ _).mpr rfl⟩
  left_inv p := by
    apply Subtype.ext
    have e : (aff p.val.left.toAdd p.val.right) ∈ familyAffineStabiliserAt x := p.property
    have solved := (familyAffineFixedPointStabiliserEquation x _ _).mp e
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective solved.symm) rfl
  right_inv _ := rfl

theorem familyAffineCentraliserIsStabiliser (b : F) (a : Fˣ) (ha : a≠1) :
    Subgroup.centralizer ({aff b a} : Set Affine) = familyAffineStabiliserAt (b/(1-(a : F))) := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff,Commute.symm_iff]
  exact familyAffineNontranslationCentraliserAtFixedPoint b a ha g

theorem familyAffineGroupCard :
    Nat.card Affine = Nat.card F * (Nat.card F-1) := by
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
  change Nat.card F * Nat.card Fˣ = _
  rw [Nat.card_units]

theorem familyAffineNontranslationClassByCentraliserSize [Finite F] (b : F) (a : Fˣ) (ha : a≠1) :
    (conjugatesOf (aff b a)).ncard = Nat.card F := by
  let C := Subgroup.centralizer ({aff b a} : Set Affine)
  have size : Nat.card C = Nat.card F-1 := by
    change Nat.card (Subgroup.centralizer ({aff b a} : Set Affine)) = _
    rw [familyAffineCentraliserIsStabiliser b a ha,Nat.card_congr (familyAffineStabiliserEquivUnits _),Nat.card_units]
  have eq := C.card_mul_index
  rw [size,familyAffineGroupCard,mul_comm (Nat.card F)] at eq
  have two : 2 ≤ Nat.card F := Finite.one_lt_card
  have index := Nat.eq_of_mul_eq_mul_left (show 0<Nat.card F-1 by omega) eq
  exact (Subgroup.index_centralizer_eq_ncard (aff b a)).symm.trans index

theorem familyAffineTranslationClassByCentraliserSize [Finite F] (b : F) (hb : b≠0) :
    (conjugatesOf (aff b 1)).ncard = Nat.card F-1 := by
  let C := Subgroup.centralizer ({aff b 1} : Set Affine)
  let e : C ≃ F :=
    { toFun := fun g => g.val.left.toAdd
      invFun := fun d => ⟨aff d 1,Subgroup.mem_centralizer_singleton_iff.mpr
        ((familyAffineNonzeroTranslationCentraliser b hb _).mpr rfl)⟩
      left_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl
        ((familyAffineNonzeroTranslationCentraliser b hb _).mp
          (Subgroup.mem_centralizer_singleton_iff.mp g.property)).symm)
      right_inv := fun _ => rfl }
  have eq := C.card_mul_index
  rw [Nat.card_congr e,familyAffineGroupCard] at eq
  have index := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := F)) eq
  exact (Subgroup.index_centralizer_eq_ncard (aff b 1)).symm.trans index

/-- The counting argument finishes by trapping the class in a finite set of the same size. -/
theorem familyAffineNontranslationClassByCounting [Finite F] (b : F) (a : Fˣ) (ha : a≠1) :
    conjugatesOf (aff b a) = {g : Affine | g.right=a} := by
  let e : F ≃ {g : Affine // g.right=a} :=
    { toFun := fun d => ⟨aff d a,rfl⟩
      invFun := fun g => g.val.left.toAdd
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl g.property.symm) }
  let : Finite {g : Affine // g.right=a} := Finite.of_equiv F e
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · intro g hg
    exact (familyAffineConjugacyPreservesMultiplier _ _ hg).symm
  · rw [← Nat.card_coe_set_eq, familyAffineNontranslationClassByCentraliserSize b a ha]
    change Nat.card {g : Affine // g.right=a} ≤ Nat.card F
    exact (Nat.card_congr e).symm.le

theorem familyAffineTranslationClassByCounting [Finite F] (b : F) (hb : b≠0) :
    conjugatesOf (aff b 1) = {g : Affine | g.right=1 ∧ g.left.toAdd≠0} := by
  classical
  let e : {d : F // d≠0} ≃ {g : Affine // g.right=1 ∧ g.left.toAdd≠0} :=
    { toFun := fun d => ⟨aff d 1,rfl,d.property⟩
      invFun := fun g => ⟨g.val.left.toAdd,g.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl g.property.1.symm) }
  have card : Nat.card {d : F // d≠0} = Nat.card F-1 := by
    have size := Nat.card_congr (Equiv.sumCompl (fun d : F => d=0))
    let : Unique {d : F // d=0} := ⟨⟨⟨0,rfl⟩⟩,fun d => Subtype.ext d.property⟩
    rw [Nat.card_sum,Nat.card_unique] at size
    change 1 + Nat.card {d : F // d≠0} = Nat.card F at size
    omega
  let : Finite {g : Affine // g.right=1 ∧ g.left.toAdd≠0} := Finite.of_equiv {d : F // d≠0} e
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · intro g hg
    have aOne : g.right=1 := (familyAffineConjugacyPreservesMultiplier _ _ hg).symm
    refine ⟨aOne,fun h => ?_⟩
    have idg : g=1 := SemidirectProduct.ext (Multiplicative.toAdd.injective h) aOne
    have hc : IsConj (aff b 1) g := hg
    have idf : aff b 1=1 := isConj_one_left.mp (idg ▸ hc)
    exact hb (congrArg (fun z : Affine => z.left.toAdd) idf)
  · rw [← Nat.card_coe_set_eq, familyAffineTranslationClassByCentraliserSize b hb]
    change Nat.card {g : Affine // g.right=1 ∧ g.left.toAdd≠0} ≤ Nat.card F-1
    exact ((Nat.card_congr e).symm.trans card).le

theorem familyAffineNontranslationOrder (b : F) (a : Fˣ) (ha : a≠1) :
    orderOf (aff b a)=orderOf a := by
  have conjugate := familyAffineNontranslationClassBySliding b 0 a ha
  obtain ⟨g,rel⟩ := conjugate
  have equal := SemiconjBy.orderOf_eq (g : Affine) rel
  let i : Fˣ →* Affine := SemidirectProduct.inr
  have exactOrder : orderOf (i a)=orderOf a :=
    orderOf_injective i (SemidirectProduct.inr_injective (φ := semiNamedScalarAction F)) a
  exact equal.trans exactOrder

theorem familyAffineTranslationPowerIsOne (b : F) (hb : b≠0) (k : ℕ) :
    (aff b 1)^k=1 ↔ (k : F)=0 := by
  let j : Multiplicative F →* Affine := SemidirectProduct.inl
  have injective : Function.Injective j := SemidirectProduct.inl_injective
  change (j (Multiplicative.ofAdd b))^k=1 ↔ _
  rw [← map_pow,← map_one j,injective.eq_iff]
  change k • b=0 ↔ _
  rw [nsmul_eq_mul, mul_eq_zero]
  exact or_iff_left hb

def familyAffineMatrix (b : F) (a : Fˣ) : Matrix (Fin 2) (Fin 2) F :=
  !![(a : F),b; 0,1]

theorem familyAffineMatrixDeterminant (b : F) (a : Fˣ) :
    (familyAffineMatrix b a).det=(a : F) := by
  unfold familyAffineMatrix
  rw [Matrix.det_fin_two_of,mul_one,mul_zero,sub_zero]

def familyAffineToGeneralLinear : Affine →* GL (Fin 2) F where
  toFun x := Matrix.GeneralLinearGroup.mkOfDetNeZero (familyAffineMatrix x.left.toAdd x.right) (by
    rw [familyAffineMatrixDeterminant]
    exact Units.ne_zero _)
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [familyAffineMatrix]
  map_mul' x y := by
    apply Units.ext
    change familyAffineMatrix (x.left.toAdd+(x.right : F)*y.left.toAdd) (x.right*y.right) =
      familyAffineMatrix x.left.toAdd x.right * familyAffineMatrix y.left.toAdd y.right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [familyAffineMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem familyAffineToGeneralLinearInjective :
    Function.Injective (familyAffineToGeneralLinear : Affine →* GL (Fin 2) F) := by
  intro x y he
  have b : x.left.toAdd=y.left.toAdd :=
    congrArg (fun M : GL (Fin 2) F => (M : Matrix (Fin 2) (Fin 2) F) 0 1) he
  have a : (x.right : F)=(y.right : F) :=
    congrArg (fun M : GL (Fin 2) F => (M : Matrix (Fin 2) (Fin 2) F) 0 0) he
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective b) (Units.ext a)

private def familyAffineClassRepresentative : Bool ⊕ {a : Fˣ // a≠1} → Affine
  | .inl false => aff 0 1
  | .inl true => aff 1 1
  | .inr a => aff 0 a.val

noncomputable def familyAffineClassesByMultiplier :
    (Bool ⊕ {a : Fˣ // a≠1}) ≃ ConjClasses Affine := by
  let f := ConjClasses.mk ∘ (familyAffineClassRepresentative (F := F))
  apply Equiv.ofBijective f
  constructor
  · intro l r e
    have hc : IsConj (familyAffineClassRepresentative l) (familyAffineClassRepresentative r) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp e
    have m := familyAffineConjugacyPreservesMultiplier _ _ hc
    match l, r with
    | .inl false, .inl false | .inl true, .inl true => rfl
    | .inl false, .inl true =>
      exact False.elim ((familyAffineTranslationClassExact 1 0 one_ne_zero).mp hc.symm rfl)
    | .inl true, .inl false =>
      exact False.elim ((familyAffineTranslationClassExact 1 0 one_ne_zero).mp hc rfl)
    | .inl a, .inr b =>
      cases a <;> exact False.elim (b.property m.symm)
    | .inr a, .inl b =>
      cases b <;> exact False.elim (a.property m)
    | .inr a, .inr b => exact congrArg Sum.inr (Subtype.ext m)
  · intro c
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨b,a⟩ := x
    change ∃ i, ConjClasses.mk (familyAffineClassRepresentative i) = ConjClasses.mk (aff b.toAdd a)
    by_cases ha : a=1
    · subst a
      by_cases hb : b.toAdd=0
      · exact ⟨Sum.inl false,by rw [hb]; rfl⟩
      · exact ⟨Sum.inl true,ConjClasses.mk_eq_mk_iff_isConj.mpr
          (familyAffineNonzeroTranslationsClass 1 b.toAdd one_ne_zero hb)⟩
    · exact ⟨Sum.inr ⟨a,ha⟩,ConjClasses.mk_eq_mk_iff_isConj.mpr
        (familyAffineNontranslationClassBySliding 0 b.toAdd a ha)⟩

theorem familyAffineNumberOfClasses [Finite F] : Nat.card (ConjClasses Affine)=Nat.card F := by
  classical
  have two : 2 ≤ Nat.card F := Finite.one_lt_card
  have eq := Nat.card_congr (Equiv.sumCompl (fun a : Fˣ => a=1))
  let : Unique {a : Fˣ // a=1} :=
    { default := ⟨1,rfl⟩
      uniq := fun x => Subtype.ext x.property }
  rw [Nat.card_sum,Nat.card_unique,Nat.card_units] at eq
  have h : 1 + Nat.card {a : Fˣ // a≠1} = Nat.card F-1 := eq
  rw [Nat.card_congr (familyAffineClassesByMultiplier (F := F)).symm,Nat.card_sum]
  have twoBool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; decide
  omega

theorem familyAffineClassEquation [Finite F] :
    Nat.card Affine = 1 + (Nat.card F-1) + (Nat.card F-2)*Nat.card F := by
  have two : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [familyAffineGroupCard]
  calc
    Nat.card F*(Nat.card F-1) = Nat.card F*((Nat.card F-2)+1) := by congr 1; omega
    _ = Nat.card F*(Nat.card F-2)+Nat.card F := by rw [Nat.mul_add,Nat.mul_one]
    _ = _ := by rw [mul_comm (Nat.card F) (Nat.card F-2)]; omega

end AffineLine

end

section

open Arche.Lessons.Products.SemidirectProducts

section AffineLinear

variable (F E : Type*) [Field F] [AddCommGroup E] [Module F E]

def familyLinearAffineAction : (E ≃ₗ[F] E) →* MulAut (Multiplicative E) where
  toFun A :=
    { toFun := fun x => Multiplicative.ofAdd (A x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (A.symm x.toAdd)
      left_inv := A.symm_apply_apply
      right_inv := A.apply_symm_apply
      map_mul' := A.map_add }
  map_one' := by ext x; rfl
  map_mul' A C := by ext x; rfl

abbrev FamiliesAffineLinear := Multiplicative E ⋊[familyLinearAffineAction F E] (E ≃ₗ[F] E)

def familyLinearAffinePerm (A : E ≃ₗ[F] E) (b : E) : Equiv.Perm E where
  toFun x := A x+b
  invFun x := A.symm (x-b)
  left_inv x := by
    change A.symm (A x+b-b)=x
    rw [add_sub_cancel_right,A.symm_apply_apply]
  right_inv x := by
    change A (A.symm (x-b))+b=x
    rw [A.apply_symm_apply,sub_add_cancel]

def familyLinearAffinePermutationRepresentation : FamiliesAffineLinear F E →* Equiv.Perm E where
  toFun x := familyLinearAffinePerm F E x.right x.left.toAdd
  map_one' := by ext x; change x+0=x; rw [add_zero]
  map_mul' x y := by
    ext z
    change x.right (y.right z)+(x.left.toAdd+x.right y.left.toAdd) =
      x.right (y.right z+y.left.toAdd)+x.left.toAdd
    rw [map_add]
    abel

theorem familyLinearAffinePermRepresentationInjective :
    Function.Injective (familyLinearAffinePermutationRepresentation F E) := by
  intro x y he
  have offset := congrArg (fun f : Equiv.Perm E => f 0) he
  change x.right 0+x.left.toAdd=y.right 0+y.left.toAdd at offset
  rw [map_zero,map_zero,zero_add,zero_add] at offset
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective offset) (LinearEquiv.ext (fun v => ?_))
  have apply := congrArg (fun f : Equiv.Perm E => f v) he
  change x.right v+x.left.toAdd=y.right v+y.left.toAdd at apply
  rw [offset] at apply
  exact add_right_cancel apply

noncomputable def familyLinearAffineAsPermutationGroup :
    FamiliesAffineLinear F E ≃* (familyLinearAffinePermutationRepresentation F E).range :=
  MonoidHom.ofInjective (familyLinearAffinePermRepresentationInjective F E)

theorem familyLinearAffineFixedZero (x : FamiliesAffineLinear F E) :
    familyLinearAffinePermutationRepresentation F E x 0=0 ↔ x.left=1 := by
  change x.right 0+x.left.toAdd=0 ↔ x.left=1
  rw [map_zero,zero_add]
  exact ⟨fun h => Multiplicative.toAdd.injective h,congrArg Multiplicative.toAdd⟩

theorem familyLinearAffineConjugation (A : E ≃ₗ[F] E) (b : E) :
    (SemidirectProduct.inr A : FamiliesAffineLinear F E) * SemidirectProduct.inl (Multiplicative.ofAdd b) *
      (SemidirectProduct.inr A)⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (A b)) :=
  semidirectConjugationByComplement (familyLinearAffineAction F E) _ _

end AffineLinear

end

section

open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Cosets.CentreAndCentralisers

section Symmetric

private theorem familyNormalOrderTwoForcesCentral {G : Type*} [Group G] (H : Subgroup G)
    [H.Normal] (size : Nat.card H=2) : H ≤ Subgroup.center G := by
  obtain ⟨u,nu,unique⟩ := (Nat.card_eq_two_iff' (1 : H)).mp size
  intro h hm
  let hv : H := ⟨h,hm⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  by_cases id : hv=1
  · have hh : h=1 := congrArg Subtype.val id
    rw [hh,mul_one,one_mul]
  · have hU : hv=u := unique hv id
    let conj : H := ⟨g*h*g⁻¹,‹H.Normal›.conj_mem h hm g⟩
    have nontriv : conj≠1 := by
      intro c1
      have eq : g*h*g⁻¹=1 := congrArg Subtype.val c1
      have hOne : h=1 := (MulAut.conj g).injective (eq.trans (map_one (MulAut.conj g)).symm)
      exact id (Subtype.ext hOne)
    have eq : g*h*g⁻¹=h := congrArg Subtype.val ((unique conj nontriv).trans hU.symm)
    exact mul_inv_eq_iff_eq_mul.mp eq

private theorem familyOddInvolutionOrder {n : ℕ} (t : Equiv.Perm (Fin n))
    (odd : Equiv.Perm.sign t≠1) (sq : t^2=1) : orderOf t=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime sq (fun h => odd (h.symm ▸ Equiv.Perm.sign.map_one))

theorem familyOddInvolutionGivesComplement {n : ℕ} (size : 2≤n)
    (t : Equiv.Perm (Fin n)) (odd : Equiv.Perm.sign t≠1) (sq : t^2=1) :
    (alternatingGroup (Fin n)).IsComplement' (Subgroup.zpowers t) := by
  let : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  let A := alternatingGroup (Fin n)
  let T := Subgroup.zpowers t
  have tOfOrderTwo := familyOddInvolutionOrder t odd sq
  have tCard : Nat.card T=2 := (Nat.card_zpowers t).trans tOfOrderTwo
  have nA := A.card_mul_index
  rw [alternatingGroup.index_eq_two] at nA
  have meet : A ⊓ T = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨k,eq⟩ := Subgroup.mem_zpowers_iff.mp hx.2
    by_cases par : k%2=0
    · have h : t^k=1 := orderOf_dvd_iff_zpow_eq_one.mp
        (by rw [tOfOrderTwo]; exact Int.dvd_of_emod_eq_zero par)
      exact Subgroup.mem_bot.mpr (eq.symm.trans h)
    · have kmod : k ≡ 1 [ZMOD (orderOf t : ℤ)] := by
        rw [tOfOrderTwo]
        change k%2=1%2
        omega
      have tEquals : t=x := (zpow_one t).symm.trans ((zpow_eq_zpow_iff_modEq.mpr kmod).symm.trans eq)
      have mem : t ∈ A := by rw [tEquals]; exact hx.1
      exact False.elim (odd (Equiv.Perm.mem_alternatingGroup.mp mem))
  exact Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [tCard,nA]) (disjoint_iff.mpr meet)

theorem familyNoNormalAlternatingComplement {n : ℕ} (size : 3≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (comp : (alternatingGroup (Fin n)).IsComplement' H) :
    ¬ H.Normal := by
  intro normal
  let : H.Normal := normal
  let : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  let A := alternatingGroup (Fin n)
  have sizeA := A.card_mul_index
  rw [alternatingGroup.index_eq_two] at sizeA
  have hTwo : Nat.card H=2 := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A))
    (comp.card_mul_card.trans sizeA.symm)
  have hCentral := familyNormalOrderTwoForcesCentral H hTwo
  rw [centreExercise19SymmetricCentreViaRelabelledTranspositions size] at hCentral
  have bot := bot_unique hCentral
  rw [bot,Subgroup.card_bot] at hTwo
  contradiction

theorem familySymmetricNotAbstractDirectWithC2 {n : ℕ} (size : 3≤n) :
    ¬ Nonempty ((alternatingGroup (Fin n) × Multiplicative (ZMod 2)) ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  let c : alternatingGroup (Fin n) × Multiplicative (ZMod 2) := (1,Multiplicative.ofAdd 1)
  have central : e c ∈ Subgroup.center (Equiv.Perm (Fin n)) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← map_mul,← map_mul]
    exact congrArg e (Prod.ext (by simp [c]) (mul_comm _ _))
  rw [centreExercise19SymmetricCentreViaRelabelledTranspositions size,Subgroup.mem_bot] at central
  have cOne : c=1 := e.injective (central.trans e.map_one.symm)
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) (congrArg Prod.snd cOne)

/-- The three-pairing proof takes the kernel and recovers a factorisation by subtracting a lift. -/
theorem familyFactorFromPairingSection {G Q : Type*} [Group G] [Group Q]
    (θ : G →* Q) (P : Subgroup G) (restrict : Function.Bijective (θ.comp P.subtype)) :
    θ.ker.Normal ∧ internalFactorises θ.ker P ∧ θ.ker ⊓ P = ⊥ := by
  refine ⟨inferInstance,?_,?_⟩
  · intro g
    obtain ⟨s,eq⟩ := restrict.surjective (θ g)
    have atS : θ s=θ g := eq
    refine ⟨⟨g*(s : G)⁻¹,?_⟩,s,inv_mul_cancel_right g s⟩
    change θ (g*(s : G)⁻¹)=1
    rw [map_mul,map_inv,atS,mul_inv_cancel]
  · apply bot_unique
    intro g hg
    let h : P := ⟨g,hg.2⟩
    have identity : (θ.comp P.subtype) h = (θ.comp P.subtype) 1 :=
      (show θ g=1 from hg.1).trans (map_one _).symm
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (restrict.injective identity))

end Symmetric

end

section

open Arche.Lessons.Products.InternalSemidirectProducts

section PointStabiliser

variable {X : Type*} [Fintype X] (p : X) (K : Subgroup (Equiv.Perm X))

local notation "P" => MulAction.stabilizer (Equiv.Perm X) p

private noncomputable def familyPointEvaluation : K → X := fun k => k.val p

omit [Fintype X] in
theorem familyPointEvaluationInjective (meet : K ⊓ P = ⊥) :
    Function.Injective (familyPointEvaluation p K) := by
  intro k l he
  have move : (l.val⁻¹*k.val) p = p := by
    change l.val.symm (k.val p)=p
    change k.val p=l.val p at he
    rw [he,Equiv.symm_apply_apply]
  have both : l.val⁻¹*k.val ∈ K ⊓ P := ⟨K.mul_mem (K.inv_mem l.property) k.property,move⟩
  rw [meet,Subgroup.mem_bot] at both
  exact Subtype.ext (inv_mul_eq_one.mp both).symm

omit [Fintype X] in
theorem familyPointEvaluationSurjective (full : internalFactorises K P) :
    Function.Surjective (familyPointEvaluation p K) := by
  classical
  intro x
  obtain ⟨k,h,he⟩ := full (Equiv.swap p x)
  have he' := congrArg (fun f : Equiv.Perm X => f p) he
  have fixed : h.val p=p := h.property
  change k.val (h.val p)=Equiv.swap p x p at he'
  rw [fixed,Equiv.swap_apply_left] at he'
  exact ⟨k,he'⟩

noncomputable def familyEvaluationEquiv (full : internalFactorises K P) (meet : K ⊓ P = ⊥) : K ≃ X :=
  Equiv.ofBijective _ ⟨familyPointEvaluationInjective p K meet,familyPointEvaluationSurjective p K full⟩

omit [Fintype X] in
theorem familyPointComplementCard (full : internalFactorises K P) (meet : K ⊓ P = ⊥) :
    Nat.card K = Nat.card X := Nat.card_congr (familyEvaluationEquiv p K full meet)

omit [Fintype X] in
theorem familyEvaluationConjugation [K.Normal] (h : P) (k : K) :
    familyPointEvaluation p K (internalConjugationAction K P h k) =
      h.val (familyPointEvaluation p K k) := by
  have fixed : h.val p=p := h.property
  have invFix : h.val.symm p=p := by
    apply h.val.injective
    rw [Equiv.apply_symm_apply,fixed]
  change h.val (k.val (h.val.symm p)) = h.val (k.val p)
  rw [invFix]

private theorem familyChooseOutsideFinset {T : Type*} [Finite T] [DecidableEq T]
    (s : Finset T) (small : s.card < Nat.card T) : ∃ x, x ∉ s := by
  let : Fintype T := Fintype.ofFinite T
  by_contra! he
  rw [Finset.eq_univ_of_forall he,Finset.card_univ,← Nat.card_eq_fintype_card] at small
  exact (lt_irrefl _ small)

theorem familyNoLargeNormalPointComplementByTransposition [K.Normal] (size : 5 ≤ Nat.card X)
    (full : internalFactorises K P) (meet : K ⊓ P = ⊥) : False := by
  classical
  let β := familyEvaluationEquiv p K full meet
  have β_one : β 1=p := rfl
  have big : 5 ≤ Nat.card K := (familyPointComplementCard p K full meet).symm ▸ size
  obtain ⟨a,ha⟩ := familyChooseOutsideFinset ({1} : Finset K) (by rw [Finset.card_singleton]; omega)
  have neA : a≠1 := fun eq => ha (Finset.mem_singleton.mpr eq)
  have bCap : ({1,a,a⁻¹} : Finset K).card≤3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  obtain ⟨b,hb⟩ := familyChooseOutsideFinset ({1,a,a⁻¹} : Finset K) (by omega)
  have neB : b≠1 := fun eq => hb (by simp [eq])
  have neBA : b≠a := fun eq => hb (by simp [eq])
  have neBinv : b≠a⁻¹ := fun eq => hb (by simp [eq])
  let c := a*b
  have cOne : c≠1 := fun eq => neBinv (eq_inv_of_mul_eq_one_right eq)
  have cA : c≠a := fun eq => neB (mul_left_cancel (eq.trans (mul_one a).symm))
  have cB : c≠b := fun eq => neA (mul_right_cancel (eq.trans (one_mul b).symm))
  have dCap : ({1,a,b,c} : Finset K).card≤4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  obtain ⟨d,hd⟩ := familyChooseOutsideFinset ({1,a,b,c} : Finset K) (by omega)
  have dOne : d≠1 := fun eq => hd (by simp [eq])
  have dA : d≠a := fun eq => hd (by simp [eq])
  have dB : d≠b := fun eq => hd (by simp [eq])
  have dC : d≠c := fun eq => hd (by simp [eq])
  let τ := Equiv.swap (β c) (β d)
  let h : P := ⟨τ,by
    change τ p=p
    rw [← β_one]
    exact Equiv.swap_apply_of_ne_of_ne (fun eq => cOne (β.injective eq.symm))
      (fun eq => dOne (β.injective eq.symm))⟩
  let γ := internalConjugationAction K P h
  have intertwines (k : K) : β (γ k)=τ (β k) := familyEvaluationConjugation p K h k
  have afix : γ a=a := β.injective ((intertwines a).trans
    (Equiv.swap_apply_of_ne_of_ne (fun eq => cA (β.injective eq.symm)) (fun eq => dA (β.injective eq.symm))))
  have bfix : γ b=b := β.injective ((intertwines b).trans
    (Equiv.swap_apply_of_ne_of_ne (fun eq => cB (β.injective eq.symm)) (fun eq => dB (β.injective eq.symm))))
  have cfix : γ c=c := by change γ (a*b)=a*b; rw [map_mul,afix,bfix]
  have moves : γ c=d := β.injective ((intertwines c).trans (Equiv.swap_apply_left _ _))
  exact dC (moves.symm.trans cfix)

end PointStabiliser

end

section

open Arche.Lessons.Products.ComplementsAndSplitting
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Homomorphisms.SimpleGroups

section SymmetricStructure

theorem familyS4ByOrders :
    internalFactorises InternalSemiS4Klein InternalSemiS4FixFour ∧
      InternalSemiS4Klein ⊓ InternalSemiS4FixFour=⊥ :=
  ⟨(internalFactorisesIffFullProduct _ _).mpr internalSemiS4KleinComplement.mul_eq,
    disjoint_iff.mp internalSemiS4KleinComplement.disjoint⟩

noncomputable def familyS4QuotientByOrders :
    InternalSemiS4FixFour ≃* (InternalSemiS4 ⧸ InternalSemiS4Klein) :=
  internalComplementBySecondIso _ _ familyS4ByOrders.1 familyS4ByOrders.2

private theorem familyPairingRestriction :
    Function.Bijective (complementsEx04PairingsAction.comp InternalSemiS4FixFour.subtype) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff]
    apply bot_unique
    intro g hg
    have inKernel : g.val ∈ complementsEx04PairingsAction.ker := hg
    rw [complementsEx04PairingsKernel] at inKernel
    have both : g.val ∈ InternalSemiS4Klein ⊓ InternalSemiS4FixFour :=
      ⟨inKernel,g.property⟩
    rw [familyS4ByOrders.2,Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)
  · intro s
    let g := complementsEx04SectionFixingFour s
    refine ⟨⟨g,complementsEx04SectionFixingFourIsSection.2.1 s⟩,?_⟩
    exact DFunLike.congr_fun complementsEx04SectionFixingFourIsSection.1 s

theorem familyS4ByPairings :
    internalFactorises InternalSemiS4Klein InternalSemiS4FixFour ∧
      InternalSemiS4Klein ⊓ InternalSemiS4FixFour=⊥ := by
  have split := (familyFactorFromPairingSection
    complementsEx04PairingsAction InternalSemiS4FixFour familyPairingRestriction).2
  rwa [complementsEx04PairingsKernel] at split

noncomputable def familyS4QuotientByPairings :
    (InternalSemiS4 ⧸ InternalSemiS4Klein) ≃* Equiv.Perm (Fin 3) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective complementsEx04PairingsAction
    (fun s => by
      obtain ⟨g,he⟩ := familyPairingRestriction.surjective s
      exact ⟨g,he⟩)
  exact (QuotientGroup.quotientMulEquivOfEq
    complementsEx04PairingsKernel.symm).trans e

theorem familyA4ByPairings :
    internalFactorises InternalSemiA4Klein InternalSemiA4CyclePart ∧
      InternalSemiA4Klein ⊓ InternalSemiA4CyclePart=⊥ := by
  constructor
  · intro g
    obtain ⟨v,p,he⟩ := familyS4ByPairings.1 g.val
    have kleinEven : (v.val : InternalSemiS4) ∈ InternalSemiA4 :=
      (show InternalSemiS4Klein ≤ InternalSemiA4 from by
        intro a ha
        exact (by decide : ∀ a : InternalSemiS4,
          a∈({1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,
            Equiv.swap 0 3*Equiv.swap 1 2} : Finset InternalSemiS4) →
          Equiv.Perm.sign a=1) a ha) v.property
    have pEven : p.val ∈ InternalSemiA4 := by
      have pe : p.val=v.val⁻¹*g.val := by rw [← he,inv_mul_cancel_left]
      rw [pe]
      exact InternalSemiA4.mul_mem (InternalSemiA4.inv_mem kleinEven) g.property
    exact ⟨⟨⟨v.val,kleinEven⟩,v.property⟩,⟨⟨p.val,pEven⟩,p.property⟩,Subtype.ext he⟩
  · apply bot_unique
    intro g hg
    have h : g.val ∈ InternalSemiS4Klein ⊓ InternalSemiS4FixFour := ⟨hg.1,hg.2⟩
    rw [familyS4ByPairings.2,Subgroup.mem_bot] at h
    exact Subgroup.mem_bot.mpr (Subtype.ext h)

noncomputable def familyA4QuotientByPairings :
    InternalSemiA4CyclePart ≃* (InternalSemiA4 ⧸ InternalSemiA4Klein) :=
  internalComplementBySecondIso _ _ familyA4ByPairings.1 familyA4ByPairings.2

end SymmetricStructure

section PointOrders

open Equiv.Perm

private theorem familyFactorialTail {n : ℕ} (size : 5 ≤ n) : 24 ≤ (n-1).factorial :=
  (show 24 = Nat.factorial 4 from rfl).le.trans (Nat.factorial_le (by omega))

theorem familyAlternatingOrderLarger {n : ℕ} (size : 5≤n) :
    n < Nat.card (alternatingGroup (Fin n)) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [nat_card_alternatingGroup,Nat.card_fin]
  have fact : n.factorial = n * (n-1).factorial := by
    conv_lhs => rw [show n=(n-1)+1 by omega,Nat.factorial_succ]
    rw [show n-1+1=n by omega]
  have lb : n*24 ≤ n.factorial := fact ▸ Nat.mul_le_mul_left n (familyFactorialTail size)
  omega

theorem familyPointComplementCardByOrders {n : ℕ} (p : Fin n)
    (K : Subgroup (Equiv.Perm (Fin n)))
    (full : internalFactorises K (MulAction.stabilizer (Equiv.Perm (Fin n)) p))
    (meet : K ⊓ MulAction.stabilizer (Equiv.Perm (Fin n)) p=⊥) :
    Nat.card K=n := by
  let P := MulAction.stabilizer (Equiv.Perm (Fin n)) p
  have idx : P.index=n := (MulAction.index_stabilizer_of_transitive (Equiv.Perm (Fin n)) p).trans
    (Nat.card_fin n)
  have total := (internalFiniteCriterionByCounting K P).2.2 meet full
  have matchSize : n * Nat.card P = Nat.card K * Nat.card P :=
    (idx ▸ P.index_mul_card).trans total.symm
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos matchSize).symm

theorem familyNoLargeNormalPointComplementByOrders {n : ℕ} (size : 5≤n) (p : Fin n)
    (K : Subgroup (Equiv.Perm (Fin n))) [K.Normal]
    (full : internalFactorises K (MulAction.stabilizer (Equiv.Perm (Fin n)) p))
    (meet : K ⊓ MulAction.stabilizer (Equiv.Perm (Fin n)) p=⊥) : False := by
  have c := familyPointComplementCardByOrders p K full meet
  let : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have leK : alternatingGroup (Fin n) ≤ K :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simpa using size) inferInstance
  have hc := Nat.card_le_card_of_injective (Subgroup.inclusion leK) (Subgroup.inclusion_injective leK)
  rw [c] at hc
  exact (not_lt_of_ge hc) (familyAlternatingOrderLarger size)

end PointOrders

end

section

section NamedAffineFamilies

open Subgroup Matrix
open Arche.Lessons.Products.SemidirectProducts
open scoped MatrixGroups commutatorElement

private instance semiFamNamedFintype (N H : Type*) [Group N] [Group H] [Fintype N] [Fintype H]
    (φ : H →* MulAut N) : Fintype (N ⋊[φ] H) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
private instance semiFamNamedDecEq (N H : Type*) [Group N] [Group H] [DecidableEq N] [DecidableEq H]
    (φ : H →* MulAut N) : DecidableEq (N ⋊[φ] H) := SemidirectProduct.equivProd.injective.decidableEq

private theorem semiFamNamedOrderTest {G : Type*} [Group G] (x : G) {n : ℕ} (pos : 0<n) :
    orderOf x=n ↔ x^n=1 ∧ ∀ k : Fin n, 0<k.val → x^k.val≠1 := by
  rw [orderOf_eq_iff pos]
  exact ⟨fun h => ⟨h.1,fun k => h.2 k.val k.isLt⟩,fun h => ⟨h.1,fun k hk => h.2 ⟨k,hk⟩⟩⟩

variable {R : Type*} [CommRing R]

@[simp] theorem semiFamNamedAffineInv (b : R) (a : Rˣ) :
    (semiNamedAffinePair R b a)⁻¹ = semiNamedAffinePair R (-(↑a⁻¹ : R)*b) a⁻¹ := by
  apply mul_eq_one_iff_inv_eq.mp
  rw [semiNamedAffinePair_mul]
  refine SemidirectProduct.ext ?_ (mul_inv_cancel a)
  apply Multiplicative.toAdd.injective
  change b+(a : R)*(-(↑a⁻¹ : R)*b)=0
  rw [← mul_assoc, mul_neg, Units.mul_inv,neg_one_mul,add_neg_cancel]

theorem semiFamNamedAffineConjugation (a c : Rˣ) (b d : R) :
    semiNamedAffinePair R d c * semiNamedAffinePair R b a * (semiNamedAffinePair R d c)⁻¹ =
      semiNamedAffinePair R ((c : R)*b+(1-(a : R))*d) a := by
  rw [semiFamNamedAffineInv,semiNamedAffinePair_mul,semiNamedAffinePair_mul]
  refine SemidirectProduct.ext ?_ ?_
  swap
  · change c*a*c⁻¹=a
    rw [mul_comm c a,mul_assoc,mul_inv_cancel,mul_one]
  apply Multiplicative.toAdd.injective
  change d+(c : R)*b+(↑(c*a) : R)*(-(↑c⁻¹ : R)*d) = (c : R)*b+(1-(a : R))*d
  have cancel : (↑(c*a) : R)*(-(↑c⁻¹ : R)*d)=-(a : R)*d := by
    change ((c : R)*(a : R))*(-(↑c⁻¹ : R)*d)=-(a : R)*d
    rw [← mul_assoc,mul_comm (c : R) (a : R),mul_assoc (a : R),mul_neg,Units.mul_inv,
      mul_neg,mul_one]
  rw [cancel]
  ring

theorem semiFamNamedAffineTranslationConjugation (a : Rˣ) (b t : R) :
    semiNamedAffinePair R b a * semiNamedAffinePair R t 1 * (semiNamedAffinePair R b a)⁻¹ =
      semiNamedAffinePair R ((a : R)*t) 1 := by
  simpa only [Units.val_one,sub_self,zero_mul,add_zero] using semiFamNamedAffineConjugation (1:Rˣ) a t b

theorem semiFamNamedAffineFactorization (a : Rˣ) (b : R) :
    semiNamedAffinePair R b a = semiNamedAffinePair R b 1 * semiNamedAffinePair R 0 a := by
  rw [semiNamedAffinePair_mul]
  simp

variable {F : Type*} [Field F]

theorem semiFamNamedAffineFixedByDivision (a : Fˣ) (b : F) (ne : (a : F)≠1) (x : F) :
    semiNamedAffinePerm F b a x=x ↔ x=b/(1-(a : F)) := by
  rw [semiNamedAffinePerm_apply,eq_div_iff (sub_ne_zero.mpr ne.symm)]
  constructor <;> intro h <;> linear_combination -h

theorem semiFamNamedAffineOrderByFixedPoint (a : Fˣ) (b : F) (ne : (a : F)≠1) :
    orderOf (semiNamedAffinePair F b a)=orderOf a := by
  let x := b/(1-(a : F))
  have bx : (1-(a : F))*x=b := by
    dsimp [x]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  have rex : semiNamedAffinePair F x 1 * semiNamedAffinePair F 0 a * (semiNamedAffinePair F x 1)⁻¹ =
      semiNamedAffinePair F b a := by
    rw [semiFamNamedAffineConjugation,mul_zero,zero_add,bx]
  rw [← rex,← MulAut.conj_apply,(MulAut.conj (semiNamedAffinePair F x 1)).orderOf_eq]
  exact orderOf_injective (SemidirectProduct.inr : Fˣ →* SemiNamedAffine F) SemidirectProduct.inr_injective a

private def semiFamFiveUnit (a : ℕ) (h : Nat.Coprime a 5) : (ZMod 5)ˣ := ZMod.unitOfCoprime a h

private def semiFamFiveTwo := semiFamFiveUnit 2 (by decide)
private def semiFamFiveThree := semiFamFiveUnit 3 (by decide)
private def semiFamFiveFour := semiFamFiveUnit 4 (by decide)

theorem semiFamNamedF5ExampleFixedPoint (x : ZMod 5) :
    semiNamedAffinePerm (ZMod 5) 1 semiFamFiveTwo x=x ↔ x=4 := by
  rw [semiFamNamedAffineFixedByDivision _ _ (by decide),
    show (1 : ZMod 5)/(1-(semiFamFiveTwo : ZMod 5))=4 from by
      apply (div_eq_iff (by decide : (1 : ZMod 5) - ↑semiFamFiveTwo≠0)).mpr
      decide]

theorem semiFamNamedF5AffineOrders (a : (ZMod 5)ˣ) (b : ZMod 5) :
    orderOf (semiNamedAffinePair (ZMod 5) b a) =
      if a=1 then if b=0 then 1 else 5 else if a=semiFamFiveFour then 2 else 4 := by
  split_ifs with hA hB h4
  · subst a b
    exact orderOf_one
  · subst a
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime
    · exact (by decide : ∀ b : ZMod 5, (semiNamedAffinePair (ZMod 5) b 1)^5=1) b
    · intro eq
      exact hB (congrArg (fun p : SemiNamedAffine (ZMod 5) => p.left.toAdd) eq)
  · subst a
    rw [semiFamNamedAffineOrderByFixedPoint _ _ (by decide)]
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · have ne : (a : ZMod 5)≠1 := fun e => hA (Units.ext e)
    rw [semiFamNamedAffineOrderByFixedPoint _ _ ne]
    have opt : a=semiFamFiveTwo ∨ a=semiFamFiveThree :=
      (by decide : ∀ a : (ZMod 5)ˣ, a≠1 → a≠semiFamFiveFour → a=semiFamFiveTwo ∨ a=semiFamFiveThree) a hA h4
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases opt with rfl|rfl <;> exact orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)

theorem semiFamNamedF5AffineClass (a c : (ZMod 5)ˣ) (b d : ZMod 5) :
    IsConj (semiNamedAffinePair (ZMod 5) b a) (semiNamedAffinePair (ZMod 5) d c) ↔
      a=c ∧ (a=1 → (b=0 ↔ d=0)) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨⟨t,m⟩,eq⟩
    change (semiNamedAffinePair (ZMod 5) t.toAdd m)*(semiNamedAffinePair (ZMod 5) b a)*
      (semiNamedAffinePair (ZMod 5) t.toAdd m)⁻¹ = _ at eq
    rw [semiFamNamedAffineConjugation] at eq
    have h := congrArg SemidirectProduct.right eq
    refine ⟨h,fun one => ?_⟩
    have changeB := congrArg (fun p : SemiNamedAffine (ZMod 5) => p.left.toAdd) eq
    change (m : ZMod 5)*b+(1-(a : ZMod 5))*t.toAdd=d at changeB
    rw [one,Units.val_one,sub_self,zero_mul,add_zero] at changeB
    exact ⟨fun h => by rw [← changeB,h,mul_zero],fun h =>
      (mul_eq_zero.mp (changeB.trans h)).resolve_left m.ne_zero⟩
  · rintro ⟨rfl,same⟩
    by_cases h : a=1
    · subst a
      by_cases zero : b=0
      · have dZero := (same rfl).mp zero
        subst b d
        exact ⟨1,by simp⟩
      · have dNe : d≠0 := fun h => zero ((same rfl).mpr h)
        let c := Units.mk0 (d/b) (div_ne_zero dNe zero)
        refine ⟨semiNamedAffinePair _ 0 c,?_⟩
        rw [semiFamNamedAffineConjugation, mul_zero,add_zero]
        exact SemidirectProduct.ext (Multiplicative.toAdd.injective (div_mul_cancel₀ _ zero)) rfl
    · let t := (d-b)/(1-(a : ZMod 5))
      have hn : (1-(a : ZMod 5))≠0 := sub_ne_zero.mpr (fun bad => h (Units.ext bad.symm))
      refine ⟨semiNamedAffinePair _ t 1,?_⟩
      rw [semiFamNamedAffineConjugation,Units.val_one,one_mul]
      apply congrArg (fun x => semiNamedAffinePair (ZMod 5) x a)
      rw [mul_div_cancel₀ _ hn]
      ring

theorem semiFamNamedF5AffineDerived : commutator (SemiNamedAffine (ZMod 5)) =
    (SemidirectProduct.inl : SemiNamedC 5 →* SemiNamedAffine (ZMod 5)).range := by
  apply le_antisymm
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Group.Abelianization.commutator_le_ker _
  · rintro _ ⟨b,rfl⟩
    let a := semiNamedAffinePair (ZMod 5) 0 semiFamFiveTwo
    let t := semiNamedAffinePair (ZMod 5) b.toAdd 1
    have conj := semiFamNamedAffineTranslationConjugation semiFamFiveTwo (0:ZMod 5) b.toAdd
    have eq : ⁅a,t⁆ = (SemidirectProduct.inl b : SemiNamedAffine (ZMod 5)) := by
      change (a*t*a⁻¹)*t⁻¹ = _
      change (semiNamedAffinePair (ZMod 5) 0 semiFamFiveTwo * semiNamedAffinePair (ZMod 5) b.toAdd 1 *
        (semiNamedAffinePair (ZMod 5) 0 semiFamFiveTwo)⁻¹) * t⁻¹ = _
      rw [conj]
      dsimp [t]
      rw [semiFamNamedAffineInv,semiNamedAffinePair_mul]
      refine SemidirectProduct.ext ?_ rfl
      apply Multiplicative.toAdd.injective
      change (2 : ZMod 5)*b.toAdd + 1 * (-(1 : ZMod 5)*b.toAdd)=b.toAdd
      ring
    exact eq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top t)

theorem semiFamNamedF5AffineCard : Nat.card (SemiNamedAffine (ZMod 5))=20 :=
  (Nat.card_congr (semiNamedAffineGroupByComposition (ZMod 5)).toEquiv).trans semiNamedFiveAffineCard

theorem semiFamNamedRingFourAndEight :
    Nat.card (SemiNamedAffine (ZMod 4))=8 ∧ Nat.card (SemiNamedAffine (ZMod 8))=32 ∧
    (∀ x : ZMod 4, 3*x+1≠x) ∧ (∀ x : ZMod 4, 3*x=x ↔ x=0 ∨ x=2) ∧
    (∀ x : ZMod 8, 3*x+1≠x) ∧ (∀ x : ZMod 8, 3*x=x ↔ x=0 ∨ x=4) := by
  exact ⟨Nat.card_eq_fintype_card.trans (by decide),Nat.card_eq_fintype_card.trans (by decide),
    by decide,by decide,by decide,by decide⟩

private def semiFamNamedUnitParity (R : Type*) [Ring R] : SemiNamedC 2 →* Rˣ :=
  semiNamedCyclicPowers 2 (-1 : Rˣ) (by simp)

noncomputable def semiFamNamedD4AffineIso : DihedralGroup 4 ≃* SemiNamedAffineMaps (ZMod 4) := by
  let e := MulEquiv.ofBijective (semiFamNamedUnitParity (ZMod 4))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide,by decide⟩)
  exact (semiNamedMathlibDihedralIso 4).symm.trans
    ((SemidirectProduct.congr (MulEquiv.refl _) e (fun _ => rfl)).trans (semiNamedAffineGroupByComposition _))

noncomputable def semiFamNamedF3AffineIso : SemiNamedAffineMaps (ZMod 3) ≃* Equiv.Perm (Fin 3) := by
  let e := MulEquiv.ofBijective (semiFamNamedUnitParity (ZMod 3))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide,by decide⟩)
  exact (semiNamedAffineGroupByComposition _).symm.trans
    ((SemidirectProduct.congr (MulEquiv.refl _) e (fun _ => rfl)).symm.trans semiNamedTriangleIso)

theorem semiFamNamedF2F7AffineCards : Nat.card (SemiNamedAffineMaps (ZMod 2))=2 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 7))=42 :=
  ⟨(Nat.card_congr (semiNamedAffineGroupByComposition _).symm.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide)),
   (Nat.card_congr (semiNamedAffineGroupByComposition _).symm.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide))⟩

private def semiFamNamedAffineMatrixUnit (a : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![(a : R),b;0,1]
  inv := !![(↑a⁻¹ : R), -(↑a⁻¹ : R)*b;0,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def semiFamNamedAffineMatrixHom : SemiNamedAffine R →* GL (Fin 2) R where
  toFun p := semiFamNamedAffineMatrixUnit p.right p.left.toAdd
  map_one' := Units.ext (by
    change (!![(1 : R),0;0,1] : Matrix (Fin 2) (Fin 2) R)=1
    ext i j
    fin_cases i <;> fin_cases j <;> simp)
  map_mul' p q := by
    apply Units.ext
    obtain ⟨b,a⟩ := p
    obtain ⟨d,c⟩ := q
    change !![(↑(a*c) : R),(b.toAdd+(a : R)*d.toAdd);0,1] =
      !![(a : R),b.toAdd;0,1] * !![(c : R),d.toAdd;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

noncomputable def semiFamNamedAffineMatrixIso : SemiNamedAffineMaps R ≃* (semiFamNamedAffineMatrixHom (R:=R)).range :=
  (semiNamedAffineGroupByComposition R).symm.trans <| MonoidHom.ofInjective (by
    intro p q eq
    have onDiag := congrArg (fun g : GL (Fin 2) R => g.val 0 0) eq
    have onOff := congrArg (fun g : GL (Fin 2) R => g.val 0 1) eq
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective onOff) (Units.ext onDiag))

private def semiFamNamedF5ClassPred (p q : SemiNamedAffine (ZMod 5)) : Prop :=
  p.right=q.right ∧ (p.right=1 → (p.left.toAdd=0 ↔ q.left.toAdd=0))

private instance (p q : SemiNamedAffine (ZMod 5)) : Decidable (semiFamNamedF5ClassPred p q) :=
  inferInstanceAs (Decidable (p.right=q.right ∧ (p.right=1 → (p.left.toAdd=0 ↔ q.left.toAdd=0))))

private theorem semiFamNamedF5ClassPredIff (p q : SemiNamedAffine (ZMod 5)) :
    IsConj p q ↔ semiFamNamedF5ClassPred p q :=
  semiFamNamedF5AffineClass p.right q.right p.left.toAdd q.left.toAdd

theorem semiFamNamedF5ClassSizes :
    Nat.card {q : SemiNamedAffine (ZMod 5) // IsConj (semiNamedAffinePair (ZMod 5) 0 1) q}=1 ∧
    Nat.card {q : SemiNamedAffine (ZMod 5) // IsConj (semiNamedAffinePair (ZMod 5) 1 1) q}=4 ∧
    Nat.card {q : SemiNamedAffine (ZMod 5) // IsConj (semiNamedAffinePair (ZMod 5) 0 semiFamFiveTwo) q}=5 ∧
    Nat.card {q : SemiNamedAffine (ZMod 5) // IsConj (semiNamedAffinePair (ZMod 5) 0 semiFamFiveThree) q}=5 ∧
    Nat.card {q : SemiNamedAffine (ZMod 5) // IsConj (semiNamedAffinePair (ZMod 5) 0 semiFamFiveFour) q}=5 := by
  have transfer (p : SemiNamedAffine (ZMod 5)) :
      Nat.card {q // IsConj p q}=Fintype.card {q // semiFamNamedF5ClassPred p q} :=
    (Nat.card_congr (Equiv.subtypeEquivRight (semiFamNamedF5ClassPredIff p))).trans Nat.card_eq_fintype_card
  simp only [transfer]
  decide

theorem semiFamNamedF5AffineTrivialCentre : Subgroup.center (SemiNamedAffine (ZMod 5))=⊥ := by
  apply le_antisymm ?_ bot_le
  intro p h
  have comm := Subgroup.mem_center_iff.mp h
  obtain ⟨b,a⟩ := p
  let t := semiNamedAffinePair (ZMod 5) 1 1
  let s := semiNamedAffinePair (ZMod 5) 0 semiFamFiveTwo
  have mulA := comm t
  change t*semiNamedAffinePair (ZMod 5) b.toAdd a = semiNamedAffinePair (ZMod 5) b.toAdd a*t at mulA
  have left := congrArg (fun x : SemiNamedAffine (ZMod 5) => x.left.toAdd) mulA
  change 1 + (1 : ZMod 5)*b.toAdd = b.toAdd+(a : ZMod 5)*1 at left
  rw [one_mul,mul_one,add_comm 1] at left
  have aOne : a=1 := Units.ext (add_left_cancel left.symm)
  subst a
  have mulB := comm s
  change s*semiNamedAffinePair (ZMod 5) b.toAdd 1 = semiNamedAffinePair (ZMod 5) b.toAdd 1*s at mulB
  have left2 := congrArg (fun x : SemiNamedAffine (ZMod 5) => x.left.toAdd) mulB
  change 0+2*b.toAdd = b.toAdd+(1 : ZMod 5)*0 at left2
  have bZero : b.toAdd=0 := (by decide : ∀ x : ZMod 5, 0+2*x=x+1*0 → x=0) _ left2
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Multiplicative.toAdd.injective bZero) rfl)

theorem semiFamNamedF5PentagonIndex : (semiNamedSignedToAffine (ZMod 5)).range.index=2 := by
  have inj := (semiNamedSignedToPerm_injective (ZMod 5) (by decide))
  have i : Function.Injective (semiNamedSignedToAffine (ZMod 5)) :=
    fun _ _ h => inj (congrArg (semiNamedToAffinePerm (ZMod 5)) h)
  have h10 : Nat.card (semiNamedSignedToAffine (ZMod 5)).range=10 :=
    (Nat.card_congr (MonoidHom.ofInjective i).symm.toEquiv).trans
      (Nat.card_eq_fintype_card.trans (by decide))
  have eq := (semiNamedSignedToAffine (ZMod 5)).range.card_mul_index
  rw [h10,semiFamNamedF5AffineCard] at eq
  omega

end NamedAffineFamilies

end

section

section NamedDihedralFamilies

open DihedralGroup Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts

private def semiFamNamedDihOrderLabel (n : ℕ) : DihedralGroup n → ℕ
  | .r i => n / Nat.gcd n i.val
  | .sr _ => 2

private theorem semiFamNamedDihOrderLabelExact (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    orderOf g=semiFamNamedDihOrderLabel n g := by
  cases g with
  | r i => exact DihedralGroup.orderOf_r i
  | sr i => exact DihedralGroup.orderOf_sr i

theorem semiFamNamedD4Spectrum :
    (Finset.univ.filter fun p : DihedralGroup 4 => orderOf p=1).card=1 ∧
    (Finset.univ.filter fun p : DihedralGroup 4 => orderOf p=2).card=5 ∧
    (Finset.univ.filter fun p : DihedralGroup 4 => orderOf p=4).card=2 := by
  simp only [semiFamNamedDihOrderLabelExact]
  decide

theorem semiFamNamedD5Spectrum :
    (Finset.univ.filter fun p : DihedralGroup 5 => orderOf p=1).card=1 ∧
    (Finset.univ.filter fun p : DihedralGroup 5 => orderOf p=2).card=5 ∧
    (Finset.univ.filter fun p : DihedralGroup 5 => orderOf p=5).card=4 := by
  simp only [semiFamNamedDihOrderLabelExact]
  decide

theorem semiFamNamedD6Spectrum :
    (Finset.univ.filter fun p : DihedralGroup 6 => orderOf p=1).card=1 ∧
    (Finset.univ.filter fun p : DihedralGroup 6 => orderOf p=2).card=7 ∧
    (Finset.univ.filter fun p : DihedralGroup 6 => orderOf p=3).card=2 ∧
    (Finset.univ.filter fun p : DihedralGroup 6 => orderOf p=6).card=2 := by
  simp only [semiFamNamedDihOrderLabelExact]
  decide

theorem semiFamNamedPentagonRotationMovesCorners (b x : ZMod 5) (nonzero : b≠0) :
    semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 0) x≠x := by
  intro h
  simp only [semiNamedSignedToPerm_apply,ZMod.val_zero,pow_zero,one_mul] at h
  exact nonzero (add_eq_left.mp h)

theorem semiFamNamedPentagonReflectionFixes (b x : ZMod 5) :
    semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 1) x=x ↔ x=3*b :=
  (by decide : ∀ b x : ZMod 5,
    semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 1) x=x ↔ x=3*b) b x

theorem semiFamNamedPentagonReflectionTable :
    List.ofFn (fun b : Fin 5 => (3 : ZMod 5)*(b.val : ZMod 5))=[0,3,1,4,2] := by decide

theorem semiFamNamedPentagonReflectionInvertsRotation (b : ZMod 5) :
    semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 1) *
      semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) 1 0) *
      (semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 1))⁻¹ =
      semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) (-1) 0) :=
  (by decide : ∀ b : ZMod 5,
    semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 1) *
      semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) 1 0) *
      (semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) b 1))⁻¹ =
      semiNamedSignedToPerm (ZMod 5) (semiNamedDihedralPair (ZMod 5) (-1) 0)) b

theorem semiFamNamedSquareReflectionFixedCounts :
    (Finset.univ.filter fun x : ZMod 4 => semiNamedSignedToPerm _ (semiNamedDihedralPair (ZMod 4) 0 1) x=x).card=2 ∧
    (Finset.univ.filter fun x : ZMod 4 => semiNamedSignedToPerm _ (semiNamedDihedralPair (ZMod 4) 2 1) x=x).card=2 ∧
    (Finset.univ.filter fun x : ZMod 4 => semiNamedSignedToPerm _ (semiNamedDihedralPair (ZMod 4) 1 1) x=x).card=0 ∧
    (Finset.univ.filter fun x : ZMod 4 => semiNamedSignedToPerm _ (semiNamedDihedralPair (ZMod 4) 3 1) x=x).card=0 := by
  decide

theorem semiFamNamedDihedralNotAbelian {n : ℕ} (size : 3≤n) : ¬ IsMulCommutative (DihedralGroup n) := by
  intro h
  have test := h.is_comm.comm (DihedralGroup.sr (0 : ZMod n)) (DihedralGroup.r 1)
  rw [sr_mul_r,r_mul_sr,zero_add,zero_sub] at test
  have same := DihedralGroup.sr.inj test
  have eq : (2 : ZMod n)=0 := by
    calc (2 : ZMod n)=1+1 := by ring
    _ = 1+(-1) := congrArg (1+·) same
    _ = 0 := add_neg_cancel 1
  have dvd := (ZMod.natCast_eq_zero_iff 2 n).mp eq
  have bad := Nat.le_of_dvd (by decide : (0 : ℕ)<2) dvd
  omega

theorem semiFamNamedDihedralNotCyclicDirect {n : ℕ} (size : 3≤n) :
    ¬ Nonempty (DihedralGroup n ≃* (SemiNamedC n × SemiNamedC 2)) := by
  rintro ⟨e⟩
  exact semiFamNamedDihedralNotAbelian size ⟨⟨fun a b => e.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩

theorem semiFamNamedDihedralEvenCentreCard {m : ℕ} (large : 2 ≤ m) :
    Nat.card (Subgroup.center (DihedralGroup (2*m)))=2 := by
  let : NeZero (2*m) := ⟨by omega⟩
  have half : (2*m)/2=m := by omega
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by exact ⟨m,by omega⟩) (by omega),half,Nat.card_zpowers,
    DihedralGroup.orderOf_r,ZMod.val_natCast_of_lt (by omega : m < 2*m)]
  have g : Nat.gcd (2*m) m=m := Nat.gcd_eq_right (by rw [mul_comm]; exact dvd_mul_right m 2)
  rw [g, Nat.mul_div_cancel _ (by omega : 0 < m)]

private def semiFamNamedProdCentreEquiv {G H : Type*} [Group G] [Group H] :
    Subgroup.center (G × H) ≃ (Subgroup.center G × Subgroup.center H) where
  toFun p := (⟨p.val.1,Subgroup.mem_center_iff.mpr (fun x =>
    congrArg Prod.fst ((Subgroup.mem_center_iff.mp p.property) (x,1)))⟩,
    ⟨p.val.2,Subgroup.mem_center_iff.mpr (fun y =>
    congrArg Prod.snd ((Subgroup.mem_center_iff.mp p.property) (1,y)))⟩)
  invFun p := ⟨(p.1.val,p.2.val),Subgroup.mem_center_iff.mpr (fun q => Prod.ext
    ((Subgroup.mem_center_iff.mp p.1.property) q.1) ((Subgroup.mem_center_iff.mp p.2.property) q.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def semiFamNamedCentreOfIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup.center G ≃ Subgroup.center H where
  toFun a := ⟨e a,Subgroup.mem_center_iff.mpr (fun h => by
    obtain ⟨g,rfl⟩ := e.surjective h
    rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp a.property) g])⟩
  invFun b := ⟨e.symm b,Subgroup.mem_center_iff.mpr (fun g => by
    obtain ⟨h,rfl⟩ := e.symm.surjective g
    rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp b.property) h])⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv b := Subtype.ext (e.apply_symm_apply b)

theorem semiFamNamedDoubleDihedralFalseEven {m : ℕ} (positive : 0 < m) :
    ¬ Nonempty (DihedralGroup (2*(2*m)) ≃* (DihedralGroup (2*m) × SemiNamedC 2)) := by
  rintro ⟨e⟩
  have eq := Nat.card_congr ((semiFamNamedCentreOfIso e).trans semiFamNamedProdCentreEquiv)
  have c2 : Nat.card (Subgroup.center (SemiNamedC 2))=2 := by
    rw [Subgroup.center_eq_top,Subgroup.card_top,Nat.card_eq_fintype_card]
    decide
  rw [semiFamNamedDihedralEvenCentreCard (by omega : 2 ≤ 2*m),Nat.card_prod,c2] at eq
  by_cases mOne : m=1
  · subst m
    have center2 : Subgroup.center (DihedralGroup 2)=⊤ := by
      apply top_unique
      intro x _
      exact Subgroup.mem_center_iff.mpr (fun y => (by decide : ∀ x y : DihedralGroup 2, x*y=y*x) y x)
    rw [show (2 : ℕ)*1=2 from rfl,center2,Subgroup.card_top,Nat.card_eq_fintype_card] at eq
    exact (by decide : ¬ 2=Fintype.card (DihedralGroup 2)*2) eq
  · rw [semiFamNamedDihedralEvenCentreCard (by omega : 2 ≤ m)] at eq
    omega

private def semiFamNamedQ8I : InternalSemiQ8 := QuaternionGroup.a 1
private def semiFamNamedQ8J : InternalSemiQ8 := QuaternionGroup.xa 0

theorem semiFamNamedQuaternionInvertingWitness :
    Nat.card InternalSemiQ8=8 ∧ orderOf semiFamNamedQ8I=4 ∧
    semiFamNamedQ8J∉zpowers semiFamNamedQ8I ∧
    semiFamNamedQ8J*semiFamNamedQ8I*semiFamNamedQ8J⁻¹=semiFamNamedQ8I⁻¹ ∧
    semiFamNamedQ8J^2=internalSemiQ8MinusOne ∧ semiFamNamedQ8J^2≠1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have oi : orderOf semiFamNamedQ8I=4 := orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)
  refine ⟨Nat.card_eq_fintype_card.trans (by decide),oi,?_,by decide,by decide,by decide⟩
  rw [mem_zpowers_iff_mem_range_orderOf,oi]
  decide

theorem semiFamNamedQuaternionNotD4 : ¬ Nonempty (InternalSemiQ8 ≃* DihedralGroup 4) := by
  rintro ⟨e⟩
  let a : DihedralGroup 4 := DihedralGroup.sr 0
  let b : DihedralGroup 4 := DihedralGroup.sr 1
  have ao := (e.symm.orderOf_eq a).trans (DihedralGroup.orderOf_sr 0)
  have bo := (e.symm.orderOf_eq b).trans (DihedralGroup.orderOf_sr 1)
  have same := ((internalSemiQ8UniqueInvolution _).mp ao).trans ((internalSemiQ8UniqueInvolution _).mp bo).symm
  exact (by decide : a≠b) (e.symm.injective same)

end NamedDihedralFamilies

end

section

section NamedGeneralisedFamilies

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

noncomputable def semiFamNamedTrivialGeneralised (A : Type*) [CommGroup A] (squares : ∀ a : A, a*a=1) :
    FamilyDihedral A ≃* A × FamiliesC2 := by
  have triv := (familyDihTrivialIffAllSquaresOne A).mpr squares
  have eq : familyInversionAction A=1 := MonoidHom.ext fun h => MulEquiv.ext (triv h)
  change (A ⋊[familyInversionAction A] FamiliesC2) ≃* _
  rw [eq]
  exact SemidirectProduct.mulEquivProd

noncomputable def semiFamNamedDihC2IsKlein : FamilyDihedral (SemiNamedC 2) ≃* SemiNamedC 2 × SemiNamedC 2 :=
  semiFamNamedTrivialGeneralised _ (by decide)

noncomputable def semiFamNamedDihV4IsDirect : FamilyDihedral AutomorphismsV4 ≃* AutomorphismsV4 × SemiNamedC 2 :=
  semiFamNamedTrivialGeneralised _ (by decide)

theorem semiFamNamedDihV4CardAndOrders (x : FamilyDihedral AutomorphismsV4) :
    Nat.card (FamilyDihedral AutomorphismsV4)=8 ∧ (x≠1 → orderOf x=2) := by
  have all := (by decide : ∀ p : AutomorphismsV4 × SemiNamedC 2, p^2=1) (semiFamNamedDihV4IsDirect x)
  refine ⟨(Nat.card_congr semiFamNamedDihV4IsDirect.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide)), fun h => ?_⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (semiFamNamedDihV4IsDirect.injective
    ((map_pow _ _ _).trans (all.trans (map_one _).symm))) h

private theorem semiFamNamedInversionScalars (R : Type*) [CommRing R] (j : FamiliesC2) :
    familyInversionAction (Multiplicative R) j=semiNamedReflection R j := by
  apply MulEquiv.ext
  intro x
  rcases familySignTwoElements j with eq|eq
  · rw [eq,map_one,map_one]
  · rw [eq,familyInversionActionAtSign]
    apply Multiplicative.toAdd.injective
    change -x.toAdd=(semiNamedNegation R 2 _ familyReflectionSign x).toAdd
    rw [semiNamedNegation_apply,show familyReflectionSign.toAdd.val=1 from by decide,pow_one,neg_one_mul]

noncomputable def semiFamNamedGeneralisedSignedIso (R : Type*) [CommRing R] :
    FamilyDihedral (Multiplicative R) ≃* SemiNamedDihedral R :=
  SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun j => by
    change (familyInversionAction (Multiplicative R) j).trans (MulEquiv.refl _) =
      (MulEquiv.refl _).trans (semiNamedReflection R j)
    rw [semiFamNamedInversionScalars]
    rfl)

noncomputable def semiFamNamedDihC3AsS3 : FamilyDihedral (SemiNamedC 3) ≃* AutomorphismsS3 :=
  (semiFamNamedGeneralisedSignedIso (ZMod 3)).trans semiNamedTriangleIso

noncomputable def semiFamNamedDihC4AsD4 : FamilyDihedral (SemiNamedC 4) ≃* DihedralGroup 4 :=
  (semiFamNamedGeneralisedSignedIso (ZMod 4)).trans (semiNamedMathlibDihedralIso 4)

theorem semiFamNamedDihC3TrivialCentre : Subgroup.center (FamilyDihedral (SemiNamedC 3)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x h
  have cond := (familyDihCentreWhenNontrivial _ (by decide) x).mp h
  have left := (by decide : ∀ z : SemiNamedC 3, z*z=1 → z=1) x.left cond.2
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext left cond.1)

theorem semiFamNamedDihC4CentreCard : Nat.card (Subgroup.center (FamilyDihedral (SemiNamedC 4)))=2 := by
  exact (Nat.card_congr (semiFamNamedCentreOfIso semiFamNamedDihC4AsD4)).trans
    (semiFamNamedDihedralEvenCentreCard (m:=2) (by decide))

variable {A B : Type*} [CommGroup A] [CommGroup B]

private theorem semiFamNamedGeneralisedCoordinates (squares : ∀ b : B, b*b=1) (j : FamiliesC2) (x : A × B) :
    familyInversionAction (A × B) j x=(familyInversionAction A j x.1,x.2) := by
  rcases familySignTwoElements j with h|h
  · rw [h,map_one,map_one]
    rfl
  · rw [h,familyInversionActionAtSign,familyInversionActionAtSign]
    exact Prod.ext rfl (mul_eq_one_iff_inv_eq.mp (squares x.2))

def semiFamNamedTrivialFactorSplitsOff (squares : ∀ b : B, b*b=1) :
    FamilyDihedral (A × B) ≃* FamilyDihedral A × B where
  toFun p := (⟨p.left.1,p.right⟩,p.left.2)
  invFun p := ⟨(p.1.left,p.2),p.1.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    apply Prod.ext
    · refine SemidirectProduct.ext ?_ ?_
      swap
      · rfl
      change p.left.1 * (familyInversionAction (A × B) p.right q.left).1 =
        p.left.1 * familyInversionAction A p.right q.left.1
      rw [semiFamNamedGeneralisedCoordinates squares]
    · change p.left.2 * (familyInversionAction (A × B) p.right q.left).2 = p.left.2*q.left.2
      rw [semiFamNamedGeneralisedCoordinates squares]

noncomputable def semiFamNamedDihC4C2AsD4C2 :
    FamilyDihedral (SemiNamedC 4 × SemiNamedC 2) ≃* DihedralGroup 4 × SemiNamedC 2 :=
  (semiFamNamedTrivialFactorSplitsOff (by decide)).trans (semiFamNamedDihC4AsD4.prodCongr (MulEquiv.refl _))

theorem semiFamNamedDihC4C2CardAndCentre :
    Nat.card (FamilyDihedral (SemiNamedC 4 × SemiNamedC 2))=16 ∧
    (∀ x : FamilyDihedral (SemiNamedC 4 × SemiNamedC 2),
      x∈Subgroup.center (FamilyDihedral (SemiNamedC 4 × SemiNamedC 2)) ↔ x.right=1 ∧ x.left*x.left=1) := by
  refine ⟨(Nat.card_congr semiFamNamedDihC4C2AsD4C2.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide)),?_⟩
  exact familyDihCentreWhenNontrivial _ (by decide)

end NamedGeneralisedFamilies

end

section

section NamedEuclidean

open Arche.Lessons.Products.SemidirectProducts

private theorem semiFamNamedLineSlope (A : ℝ ≃ₗᵢ[ℝ] ℝ) (x : ℝ) : A x=x*A 1 := by
  simpa only [smul_eq_mul,mul_one] using A.map_smul x (1 : ℝ)

theorem semiFamNamedOrthogonalLine (A : ℝ ≃ₗᵢ[ℝ] ℝ) :
    (∀ x, A x=x) ∨ ∀ x, A x=-x := by
  have n : |A 1|=1 := by simpa only [Real.norm_eq_abs,abs_one] using A.norm_map 1
  by_cases positive : 0 ≤ A 1
  · rw [abs_of_nonneg positive] at n
    exact Or.inl (fun x => by rw [semiFamNamedLineSlope,n,mul_one])
  · rw [abs_of_neg (lt_of_not_ge positive)] at n
    exact Or.inr (fun x => by rw [semiFamNamedLineSlope,show A 1 = -1 by linarith,mul_neg_one])

theorem semiFamNamedLineIsometryIff (p : Equiv.Perm ℝ) :
    Isometry p ↔ p ∈ (semiNamedSignedToPerm ℝ).range := by
  constructor
  · intro iso
    obtain ⟨⟨A,b⟩,form,_⟩ := familyIsometryUniqueAffine p iso
    rcases semiFamNamedOrthogonalLine A with positive | negative
    · refine ⟨semiNamedDihedralPair ℝ b 0,Equiv.ext (fun x => ?_)⟩
      rw [semiNamedSignedToPerm_apply,form x]
      simp [positive x]
    · refine ⟨semiNamedDihedralPair ℝ b 1,Equiv.ext (fun x => ?_)⟩
      rw [semiNamedSignedToPerm_apply,form x]
      simp [negative x,show (1 : ZMod 2).val = 1 by decide]
  · rintro ⟨x,rfl⟩
    rcases x with ⟨b,j⟩
    change Isometry (semiNamedSignedToPerm ℝ (semiNamedDihedralPair ℝ b.toAdd j.toAdd))
    apply Isometry.of_dist_eq
    intro x y
    simp only [Real.dist_eq,semiNamedSignedToPerm_apply]
    have signs : j.toAdd=0 ∨ j.toAdd=1 := by generalize j.toAdd = k; fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases signs with sign | sign
    · simp [sign]
    · simp [sign,show (1 : ZMod 2).val = 1 by decide]
      rw [show -x + y = -(x-y) by ring,abs_neg]

noncomputable def semiFamNamedLineIsometriesAsDih :
    FamilyDihedral (Multiplicative ℝ) ≃* (familyEuclideanPermRepresentation (E:=ℝ)).range :=
  (semiFamNamedGeneralisedSignedIso ℝ).trans ((semiNamedDihedralIsoSignedAffine ℝ (by norm_num)).trans
    (MulEquiv.subgroupCongr (Subgroup.ext (fun p =>
      (semiFamNamedLineIsometryIff p).symm.trans (familyEuclideanImageExactlyIsometries p).symm))))

private def semiFamNamedIntegerPoints : Set ℝ := Set.range fun k : ℤ => (k : ℝ)

theorem semiFamNamedSignedPreservesIntegerPoints (b : ℝ) (j : ZMod 2) :
    (semiNamedSignedToPerm ℝ (semiNamedDihedralPair ℝ b j)) '' semiFamNamedIntegerPoints =
        semiFamNamedIntegerPoints ↔ b ∈ semiFamNamedIntegerPoints := by
  constructor
  · intro preserves
    have mem : semiNamedSignedToPerm ℝ (semiNamedDihedralPair ℝ b j) 0 ∈ semiFamNamedIntegerPoints := by
      rw [← preserves]
      exact ⟨0,⟨0,Int.cast_zero⟩,rfl⟩
    simpa only [semiNamedSignedToPerm_apply,mul_zero,zero_add] using mem
  · rintro ⟨k,rfl⟩
    have signs : j=0 ∨ j=1 := by fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      rcases signs with sign | sign
      · exact ⟨y+k,by simp [sign]⟩
      · exact ⟨-y+k,by simp [sign,show (1 : ZMod 2).val = 1 by decide]⟩
    · rintro ⟨y,rfl⟩
      rcases signs with sign | sign
      · refine ⟨((y-k : ℤ) : ℝ),⟨y-k,rfl⟩,?_⟩
        simp [sign]
      · refine ⟨((k-y : ℤ) : ℝ),⟨k-y,rfl⟩,?_⟩
        simp [sign,show (1 : ZMod 2).val = 1 by decide]

theorem semiFamNamedIntegerRestriction (k x : ℤ) (j : ZMod 2) :
    semiNamedSignedToPerm ℝ (semiNamedDihedralPair ℝ (k:ℝ) j) (x:ℝ) =
      ((semiNamedSignedToPerm ℤ (semiNamedDihedralPair ℤ k j) x : ℤ) : ℝ) := by
  rw [semiNamedSignedToPerm_apply,semiNamedSignedToPerm_apply]
  push_cast
  rfl

theorem semiFamNamedGlideReflection :
    let g := familyEuclideanPermutation Complex.conjLIE (1 : ℂ)
    Isometry g ∧ Complex.conjLIE Complex.I ≠ Complex.I ∧
      (∀ z : ℂ, (g z).re=z.re+1 ∧ (g z).im=-z.im ∧ g z≠z) ∧
      Set.range (fun z : ℂ => z - Complex.conjLIE z) = {z | z.re=0} := by
  dsimp only
  refine ⟨familyEuclideanPermutationIsometry _ _,?_,?_,?_⟩
  · intro h
    have im := congrArg Complex.im h
    norm_num at im
  · intro z
    change (star z+1).re=z.re+1 ∧ (star z+1).im=-z.im ∧ star z+1≠z
    have re : (star z+1).re = z.re+1 := by simp
    refine ⟨re,by simp,fun fixed => ?_⟩
    have eq := congrArg Complex.re fixed
    linarith
  · ext z
    change (∃ w : ℂ, w - star w = z) ↔ z.re = 0
    constructor
    · rintro ⟨w,rfl⟩
      simp
    · intro hz
      refine ⟨⟨0,z.im/2⟩,Complex.ext ?_ ?_⟩
      · simp [← hz]
      · simp

open scoped BigOperators

noncomputable def semiFamNamedRegularVertices (u : ℂ) (n : ℕ) : Finset ℂ :=
  (Finset.range n).image (u^·)

theorem semiFamNamedRegularVerticesCentre {u : ℂ} {n : ℕ}
    (root : IsPrimitiveRoot u n) (size : 3 ≤ n) :
    (semiFamNamedRegularVertices u n).card=n ∧
      ∑ z ∈ semiFamNamedRegularVertices u n, z=0 := by
  classical
  have inj : Set.InjOn (u^·) (Finset.range n : Set ℕ) := by
    intro i hi j hj eq
    exact root.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
  have nonone : u≠1 := by
    intro one
    exact (by omega : (0 : ℕ)≠1) (root.pow_inj (by omega : 0<n) (by omega : 1<n) (by simp [one]))
  constructor
  · simp [semiFamNamedRegularVertices,Finset.card_image_of_injOn inj]
  · rw [semiFamNamedRegularVertices,Finset.sum_image inj]
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr nonone)
    rw [geom_sum_mul,root.pow_eq_one,sub_self]

theorem semiFamNamedRegularPolygonSymmetriesFixOrigin {u : ℂ} {n : ℕ}
    (root : IsPrimitiveRoot u n) (size : 3 ≤ n) (p : Equiv.Perm ℂ) (iso : Isometry p)
    (stable : (semiFamNamedRegularVertices u n).image p = semiFamNamedRegularVertices u n) : p 0=0 := by
  classical
  let vertices := semiFamNamedRegularVertices u n
  obtain ⟨card,centre⟩ := semiFamNamedRegularVerticesCentre root size
  obtain ⟨⟨A,b⟩,affine,_⟩ := familyIsometryUniqueAffine p iso
  have sumEq : ∑ z ∈ vertices, p z = 0 := by
    calc
      ∑ z ∈ vertices, p z = ∑ z ∈ vertices.image p, z :=
        (Finset.sum_image (f:=id) (g:=p) (fun _ _ _ _ h => p.injective h)).symm
      _ = 0 := by dsimp [vertices]; rw [stable,centre]
  have offsets : n • b=0 := by
    calc
      n • b = A (∑ z ∈ vertices, z) + vertices.card • b := by rw [card,centre,map_zero,zero_add]
      _ = ∑ z ∈ vertices, (A z + b) := by rw [Finset.sum_add_distrib,map_sum,Finset.sum_const]
      _ = ∑ z ∈ vertices, p z := Finset.sum_congr rfl (fun x _ => (affine x).symm)
      _ = 0 := sumEq
  have bzero : b=0 := by
    rw [nsmul_eq_mul] at offsets
    exact (mul_eq_zero.mp offsets).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  simpa [bzero] using affine 0


private theorem semiFamNamedRegularPolygonStar {u : ℂ} {n : ℕ}
    (root : IsPrimitiveRoot u n) (size : 3 ≤ n) : star u = u^(n-1) := by
  have unit := Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one (by omega)
  apply (mul_left_cancel₀ (show u ≠ 0 from fun eq => by simp [eq] at unit))
  change u * (starRingEnd ℂ u) = _
  rw [Complex.mul_conj',unit]
  rw [← pow_succ',show n-1+1=n by omega,root.pow_eq_one]
  norm_num

theorem semiFamNamedRegularPolygonSymmetryForms {u : ℂ} {n : ℕ}
    (root : IsPrimitiveRoot u n) (size : 3 ≤ n) (p : Equiv.Perm ℂ) (iso : Isometry p)
    (stable : (semiFamNamedRegularVertices u n).image p = semiFamNamedRegularVertices u n) :
    ∃ k < n, (∀ z : ℂ, p z=u^k*z) ∨ ∀ z : ℂ, p z=u^k*star z := by
  classical
  have origin := semiFamNamedRegularPolygonSymmetriesFixOrigin root size p iso stable
  obtain ⟨⟨A,b⟩,affine,_⟩ := familyIsometryUniqueAffine p iso
  have offset : b=0 := by simpa [origin] using (affine 0).symm
  have linear (z : ℂ) : p z=A z := by simpa [offset] using affine z
  have oneVertex : 1 ∈ semiFamNamedRegularVertices u n :=
    Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),pow_zero _⟩
  have base : p 1 ∈ semiFamNamedRegularVertices u n := by
    rw [← stable]
    exact Finset.mem_image.mpr ⟨1,oneVertex,rfl⟩
  obtain ⟨k,kr,eq⟩ := Finset.mem_image.mp base
  obtain ⟨a,rot | reflected⟩ := linear_isometry_complex A
  · have aeq : (a : ℂ)=u^k := by
      have h := linear (1 : ℂ)
      rw [rot,rotation_apply,mul_one] at h
      exact h.symm.trans eq.symm
    exact ⟨k,Finset.mem_range.mp kr,Or.inl (fun z => by rw [linear,rot,rotation_apply,aeq])⟩
  · have aeq : (a : ℂ)=u^k := by
      have h := linear (1 : ℂ)
      rw [reflected,LinearIsometryEquiv.trans_apply,rotation_apply] at h
      change p 1 = (a : ℂ)*star (1 : ℂ) at h
      simpa using h.symm.trans eq.symm
    exact ⟨k,Finset.mem_range.mp kr,Or.inr (fun z => by
      rw [linear,reflected,LinearIsometryEquiv.trans_apply,rotation_apply,aeq]
      rfl)⟩

theorem semiFamNamedRegularPolygonFormPreservesVertices {u : ℂ} {n : ℕ}
    (root : IsPrimitiveRoot u n) (size : 3 ≤ n) (p : Equiv.Perm ℂ)
    {k : ℕ} (form : (∀ z : ℂ, p z=u^k*z) ∨ ∀ z : ℂ, p z=u^k*star z) :
    Isometry p ∧ (semiFamNamedRegularVertices u n).image p = semiFamNamedRegularVertices u n := by
  classical
  have normk : ‖u^k‖=1 := by rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one (by omega),one_pow]
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm]
    rcases form with rot | reflected
    · rw [rot x,rot y,← mul_sub,norm_mul,normk,one_mul]
    · rw [reflected x,reflected y,← mul_sub,← star_sub,norm_mul,normk,one_mul]
      exact Complex.norm_conj _
  · apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have repr (j : ℕ) (h : p (u^i)=u^j) : p (u^i) ∈ semiFamNamedRegularVertices u n :=
        Finset.mem_image.mpr ⟨j%n,Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),(pow_eq_pow_mod j root.pow_eq_one).symm.trans h.symm⟩
      rcases form with rot | reflected
      · exact repr (k+i) (by rw [rot,pow_add])
      · apply repr (k+(n-1)*i)
        rw [reflected,star_pow,semiFamNamedRegularPolygonStar root size,pow_add,pow_mul]
    · rw [Finset.card_image_of_injective _ p.injective]

end NamedEuclidean

end

section

section NamedFourElementField

open Subgroup Equiv.Perm
open Arche.Lessons.Products.SemidirectProducts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

private theorem semiFamNamedF4TranslationEven (size : Fintype.card F=4) (b : F) :
    sign (semiNamedToAffinePerm F (semiNamedAffinePair F b 1))=1 := by
  by_cases hb : b=0
  · subst b
    change sign (semiNamedToAffinePerm F 1)=1
    rw [map_one,map_one]
  let σ := semiNamedToAffinePerm F (semiNamedAffinePair F b 1)
  have bt : b+b=0 := by
    have two : (2 : F)=0 := by exact_mod_cast (CharP.cast_eq_zero F 2)
    rw [← two_mul,two,zero_mul]
  have σsq : σ^2=1 := by
    rw [← map_pow]
    have e : (semiNamedAffinePair F b 1)^2=1 := by
      rw [pow_two,semiNamedAffinePair_mul]
      change semiNamedAffinePair F (b+(1 : F)*b) (1*1)=1
      rw [one_mul,one_mul,bt]
      rfl
    rw [e,map_one]
  have allMoved : σ.supportFinset=Finset.univ := by
    ext x
    rw [mem_supportFinset_iff]
    simp only [Finset.mem_univ,iff_true]
    change (1 : F)*x+b≠x
    rw [one_mul]
    exact fun h => hb (add_eq_left.mp h)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have lens := (pow_prime_eq_one_iff.mp σsq)
  have cycle := (Multiset.eq_replicate.mpr ⟨rfl,lens⟩ :
    σ.cycleType=Multiset.replicate σ.cycleType.card 2)
  have sum := sum_cycleType σ
  rw [allMoved,Finset.card_univ,size] at sum
  have num : σ.cycleType.card=2 := by
    rw [cycle] at sum
    simp at sum
    omega
  change sign σ=1
  rw [sign_of_cycleType',cycle,num,Multiset.map_replicate,Multiset.prod_replicate]
  decide

omit [CharP F 2] in
private theorem semiFamNamedF4MultiplierEven (size : Fintype.card F=4) (a : Fˣ) :
    sign (semiNamedToAffinePerm F (semiNamedAffinePair F 0 a))=1 := by
  have units : Fintype.card Fˣ=3 := by rw [Fintype.card_units,size]
  let hom : Fˣ →* ℤˣ := sign.comp ((semiNamedToAffinePerm F).comp SemidirectProduct.inr)
  have apow := pow_card_eq_one (x:=a)
  rw [units] at apow
  have h := congrArg hom apow
  rw [map_pow,map_one] at h
  exact (by decide : ∀ a : ℤˣ, a^3=1 → a=1) (hom a) h

private def semiFamNamedF4ToAlternating (size : Fintype.card F=4) :
    SemiNamedAffine F →* alternatingGroup F :=
  (semiNamedToAffinePerm F).codRestrict _ (fun x => by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    obtain ⟨b,a⟩ := x
    change sign (semiNamedToAffinePerm F (semiNamedAffinePair F b.toAdd a))=1
    rw [semiFamNamedAffineFactorization,map_mul,map_mul,semiFamNamedF4TranslationEven size,
      semiFamNamedF4MultiplierEven size,mul_one])

noncomputable def semiFamNamedAffineOfFourAsA4 (size : Fintype.card F=4) :
    SemiNamedAffineMaps F ≃* alternatingGroup (Fin 4) := by
  let e : F ≃ Fin 4 := Fintype.equivOfCardEq (size.trans (Fintype.card_fin 4).symm)
  let f := semiFamNamedF4ToAlternating size
  have injective : Function.Injective f := by
    intro p q eq
    exact (semiNamedToAffinePerm_injective F) (congrArg Subtype.val eq)
  have count : Fintype.card (SemiNamedAffine F)=Fintype.card (alternatingGroup F) := by
    let : Nontrivial F := inferInstance
    rw [Fintype.card_congr SemidirectProduct.equivProd,Fintype.card_prod,Fintype.card_multiplicative,
      Fintype.card_units,card_alternatingGroup,size]
    decide
  exact (semiNamedAffineGroupByComposition F).symm.trans
    ((MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective,count⟩)).trans e.altCongrHom)

noncomputable def semiFamNamedF4AsA4 : SemiNamedAffineMaps (GaloisField 2 2) ≃* alternatingGroup (Fin 4) := by
  classical
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  exact semiFamNamedAffineOfFourAsA4 ((Nat.card_eq_fintype_card.symm).trans
    (GaloisField.card 2 2 (by decide)))

end NamedFourElementField

end

section

section NamedFamiliesCoverage

open Subgroup Equiv.Perm
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem semiFamNamedOrderTwoPowers {G : Type*} [Group G] [Finite G] {s x : G} (h : orderOf s=2) :
    x ∈ Subgroup.zpowers s → x=1 ∨ x=s := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf,h]
  rintro h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have bound := Finset.mem_range.mp hi
  interval_cases i <;> simp

theorem semiFamNamedReflectionsComplementNotNormal {n : ℕ} (size : 3 ≤ n) :
    ¬ (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup n)).Normal := by
  let : NeZero n := ⟨by omega⟩
  let s : DihedralGroup n := DihedralGroup.sr 0
  let r : DihedralGroup n := DihedralGroup.r 1
  intro normal
  have h := normal.conj_mem s (Subgroup.mem_zpowers _) r
  have order : orderOf s=2 := DihedralGroup.orderOf_sr 0
  have conjugate : r*s*r⁻¹=DihedralGroup.sr (-(2 : ZMod n)) := by
    change DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ = _
    rw [DihedralGroup.r_mul_sr,DihedralGroup.inv_r,DihedralGroup.sr_mul_r]
    congr 1
    ring
  rcases semiFamNamedOrderTwoPowers order h with identity | reflected
  · rw [conjugate,DihedralGroup.one_def] at identity
    cases identity
  · change r*s*r⁻¹=DihedralGroup.sr 0 at reflected
    rw [conjugate] at reflected
    have eq := neg_eq_zero.mp (DihedralGroup.sr.inj reflected)
    have bound := Nat.le_of_dvd (by decide : (0 : ℕ)<2) ((ZMod.natCast_eq_zero_iff 2 n).mp eq)
    omega

theorem semiFamNamedEvenHalfTurnInSmallerDihedral {m : ℕ} :
    (DihedralGroup.r 1 : DihedralGroup (2*(2*m)))^(2*m) ∈
      closure {(DihedralGroup.r 1 : DihedralGroup (2*(2*m)))^2,DihedralGroup.sr 0} := by
  rw [pow_mul]
  exact pow_mem (subset_closure (by simp)) _

theorem semiFamNamedS3WitnessConjugations :
    automorphismsS3t13*automorphismsS3t12*automorphismsS3t13⁻¹=automorphismsS3t23 ∧
    automorphismsS3t12*automorphismsS3cycle*automorphismsS3t12⁻¹=automorphismsS3cycle⁻¹ := by decide

theorem semiFamNamedS3ComplementNotNormal :
    ¬ (Subgroup.zpowers automorphismsS3t12).Normal := by
  intro normal
  have h := normal.conj_mem _ (Subgroup.mem_zpowers automorphismsS3t12) automorphismsS3t13
  rw [semiFamNamedS3WitnessConjugations.1] at h
  have order : orderOf automorphismsS3t12=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  exact (by decide : ¬ (automorphismsS3t23=1 ∨ automorphismsS3t23=automorphismsS3t12))
    (semiFamNamedOrderTwoPowers order h)

theorem semiFamNamedS3NotCyclicDirect :
    Subgroup.center AutomorphismsS3=⊥ ∧
      IsMulCommutative (alternatingGroup (Fin 3) × SemiNamedC 2) ∧
      ¬ Nonempty (AutomorphismsS3 ≃* alternatingGroup (Fin 3) × SemiNamedC 2) := by
  have mulA : ∀ a b : alternatingGroup (Fin 3), a*b=b*a := by
    intro a b
    apply Subtype.ext
    have comm : ∀ x y : AutomorphismsS3, sign x=1 → sign y=1 → x*y=y*x := by decide
    exact comm a b a.property b.property
  have mulP (a b : alternatingGroup (Fin 3) × SemiNamedC 2) : a*b=b*a :=
    Prod.ext (mulA a.1 b.1) (mul_comm a.2 b.2)
  refine ⟨automorphismsS3CentreTrivial,⟨⟨mulP⟩⟩,?_⟩
  rintro ⟨e⟩
  have commute : automorphismsS3t12*automorphismsS3t13=automorphismsS3t13*automorphismsS3t12 :=
    e.injective (by rw [map_mul,map_mul,mulP])
  exact (by decide : automorphismsS3t12*automorphismsS3t13≠automorphismsS3t13*automorphismsS3t12) commute

theorem semiFamNamedF5CentreFromSingletonClasses : Subgroup.center (SemiNamedAffine (ZMod 5))=⊥ := by
  apply le_antisymm ?_ bot_le
  intro p h
  have only (q : SemiNamedAffine (ZMod 5)) (inClass : semiFamNamedF5ClassPred p q) : p=q := by
    obtain ⟨a,rfl⟩ := isConj_iff.mp ((semiFamNamedF5ClassPredIff p q).mpr inClass)
    rw [(Subgroup.mem_center_iff.mp h) a,mul_inv_cancel_right]
  exact Subgroup.mem_bot.mpr ((by decide : ∀ p : SemiNamedAffine (ZMod 5),
    (∀ q : SemiNamedAffine (ZMod 5), semiFamNamedF5ClassPred p q → p=q) → p=1) p only)

theorem semiFamNamedZ8AffineCard : Nat.card (SemiNamedAffineMaps (ZMod 8))=32 :=
  (Nat.card_congr (semiNamedAffineGroupByComposition (ZMod 8)).symm.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide))

theorem semiFamNamedDihC4C2CentreCard :
    Nat.card (Subgroup.center (FamilyDihedral (SemiNamedC 4 × SemiNamedC 2)))=4 := by
  have e := (semiFamNamedCentreOfIso semiFamNamedDihC4C2AsD4C2).trans semiFamNamedProdCentreEquiv
  rw [Nat.card_congr e,Nat.card_prod,semiFamNamedDihedralEvenCentreCard (m:=2) (by decide),
    Subgroup.center_eq_top,Subgroup.card_top,Nat.card_eq_fintype_card]
  decide


def semiFamNamedExtendIntegralIsometry : SemiNamedDihedral ℤ →* Equiv.Perm ℝ :=
  (semiNamedSignedToPerm ℝ).comp
    { toFun := fun g => semiNamedDihedralPair ℝ (g.left.toAdd : ℝ) g.right.toAdd
      map_one' := by change semiNamedDihedralPair ℝ ((0 : ℤ) : ℝ) 0 = 1; simp; rfl
      map_mul' := by
        rintro ⟨b,j⟩ ⟨c,k⟩
        change semiNamedDihedralPair ℝ
          (((semiNamedDihedralPair ℤ b.toAdd j.toAdd * semiNamedDihedralPair ℤ c.toAdd k.toAdd).left.toAdd : ℤ) : ℝ)
          (semiNamedDihedralPair ℤ b.toAdd j.toAdd * semiNamedDihedralPair ℤ c.toAdd k.toAdd).right.toAdd =
          semiNamedDihedralPair ℝ (b.toAdd : ℝ) j.toAdd * semiNamedDihedralPair ℝ (c.toAdd : ℝ) k.toAdd
        rw [semiNamedDihedralMul,semiNamedDihedralMul]
        change semiNamedDihedralPair ℝ ((↑(b.toAdd + (-1 : ℤ)^j.toAdd.val*c.toAdd) : ℝ)) (j.toAdd+k.toAdd) =
          semiNamedDihedralPair ℝ ((b.toAdd : ℝ) + (-1 : ℝ)^j.toAdd.val*(c.toAdd : ℝ)) (j.toAdd+k.toAdd)
        push_cast
        rfl }

theorem semiFamNamedIntegralLineIsometryIff (p : Equiv.Perm ℝ) :
    p ∈ semiFamNamedExtendIntegralIsometry.range ↔
      Isometry p ∧ p '' semiFamNamedIntegerPoints = semiFamNamedIntegerPoints := by
  constructor
  · rintro ⟨⟨b,j⟩,rfl⟩
    change Isometry (semiNamedSignedToPerm ℝ (semiNamedDihedralPair ℝ (b.toAdd : ℝ) j.toAdd)) ∧ _
    exact ⟨(semiFamNamedLineIsometryIff _).2 ⟨_,rfl⟩,
      (semiFamNamedSignedPreservesIntegerPoints _ _).2 ⟨b.toAdd,rfl⟩⟩
  · rintro ⟨iso,stable⟩
    obtain ⟨⟨b,j⟩,rfl⟩ := (semiFamNamedLineIsometryIff p).1 iso
    obtain ⟨k,offset⟩ := (semiFamNamedSignedPreservesIntegerPoints b.toAdd j.toAdd).1 stable
    exact ⟨semiNamedDihedralPair ℤ k j.toAdd,
      congrArg (fun y => semiNamedSignedToPerm ℝ (semiNamedDihedralPair ℝ y j.toAdd)) offset⟩

noncomputable def semiFamNamedIntegralLineIsometriesAsInfiniteDihedral :
    SemiNamedDihedral ℤ ≃* semiFamNamedExtendIntegralIsometry.range := by
  apply MonoidHom.ofInjective
  rintro ⟨b,j⟩ ⟨c,k⟩ eq
  have signed := semiNamedSignedToPerm_injective ℝ (by norm_num) eq
  have offset := congrArg (fun g : SemiNamedDihedral ℝ => g.left.toAdd) signed
  have sign := congrArg (fun g : SemiNamedDihedral ℝ => g.right) signed
  change j=k at sign
  change (b.toAdd : ℝ)=(c.toAdd : ℝ) at offset
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (Int.cast_injective offset)) sign

noncomputable def semiFamNamedLineIsometriesAsAffineSubgroup :
    (familyEuclideanPermRepresentation (E:=ℝ)).range ≃* (semiNamedSignedToAffine ℝ).range := by
  refine semiFamNamedLineIsometriesAsDih.symm.trans ((semiFamNamedGeneralisedSignedIso ℝ).trans ?_)
  apply MonoidHom.ofInjective
  intro x y h
  exact semiNamedSignedToPerm_injective ℝ (by norm_num)
    (congrArg (semiNamedToAffinePerm ℝ) h)

end NamedFamiliesCoverage

end

section

section FamiliesD8Exercise

open DihedralGroup

private def semiFamiliesReflect {n : ℕ} (i : ZMod n) : DihedralGroup n :=
  sr (-i)

private theorem semiFamiliesReflectNormalForm {n : ℕ} (i : ZMod n) :
    semiFamiliesReflect i = r i * sr 0 := by
  rw [r_mul_sr, zero_sub, semiFamiliesReflect]

theorem semiFamiliesEx01Products :
    semiFamiliesReflect (3 : ZMod 8) * semiFamiliesReflect 5 = r 6 ∧
    semiFamiliesReflect (5 : ZMod 8) * semiFamiliesReflect 3 = r 2 ∧
    (semiFamiliesReflect (3 : ZMod 8))⁻¹ = semiFamiliesReflect 3 ∧
    semiFamiliesReflect (1 : ZMod 8) * r 2 = semiFamiliesReflect 7 ∧
    sr (0 : ZMod 8) * r 3 * (sr 0)⁻¹ = r 5 ∧
    semiFamiliesReflect (2 : ZMod 8) * r 3 * (semiFamiliesReflect 2)⁻¹ = r 5 ∧
    r (2 : ZMod 8) * semiFamiliesReflect 1 * (r 2)⁻¹ = semiFamiliesReflect 5 := by
  simp only [semiFamiliesReflect, sr_mul_sr, sr_mul_r, r_mul_sr, inv_sr, inv_r,
    DihedralGroup.r.injEq, DihedralGroup.sr.injEq]
  decide

theorem semiFamiliesEx01Orders :
    orderOf (r (6 : ZMod 8)) = 4 ∧
    orderOf (semiFamiliesReflect (3 : ZMod 8)) = 2 ∧
    orderOf (r (3 : ZMod 8)) = 8 := by
  rw [orderOf_r, semiFamiliesReflect, orderOf_sr, orderOf_r]
  decide

theorem semiFamiliesEx01GeneralConjugation {n : ℕ} (i k : ZMod n) :
    semiFamiliesReflect k * r i * (semiFamiliesReflect k)⁻¹ = r (-i) ∧
    r k * semiFamiliesReflect i * (r k)⁻¹ = semiFamiliesReflect (i + 2*k) ∧
    semiFamiliesReflect k * semiFamiliesReflect i * (semiFamiliesReflect k)⁻¹ =
      semiFamiliesReflect (2*k-i) := by
  simp only [semiFamiliesReflect, sr_mul_r, sr_mul_sr, r_mul_sr, inv_sr, inv_r,
    DihedralGroup.r.injEq, DihedralGroup.sr.injEq]
  exact ⟨by ring, by ring, by ring⟩

end FamiliesD8Exercise

end

section

section FamiliesAffineSevenExercise

open Arche.Lessons.Products.SemidirectProducts

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev FamilyExF7 := ZMod 7
private abbrev FamilyExAffine7 := SemiNamedAffine FamilyExF7
local notation "aff₇" => semiNamedAffinePair FamilyExF7

private def semiFamiliesSevenUnit (a : ℕ) (h : Nat.Coprime a 7) : FamilyExF7ˣ :=
  ZMod.unitOfCoprime a h

private def semiFamiliesSevenTwo := semiFamiliesSevenUnit 2 (by decide)
private def semiFamiliesSevenThree := semiFamiliesSevenUnit 3 (by decide)
private def semiFamiliesSevenFour := semiFamiliesSevenUnit 4 (by decide)
private def semiFamiliesSevenFive := semiFamiliesSevenUnit 5 (by decide)
private def semiFamiliesSevenSix := semiFamiliesSevenUnit 6 (by decide)

theorem semiFamiliesEx02Composition :
    aff₇ 2 semiFamiliesSevenThree * aff₇ 1 semiFamiliesSevenFive = aff₇ 5 1 ∧
    aff₇ 1 semiFamiliesSevenFive * aff₇ 2 semiFamiliesSevenThree = aff₇ 4 1 ∧
    (aff₇ 2 semiFamiliesSevenThree)⁻¹ = aff₇ 4 semiFamiliesSevenFive := by
  refine ⟨?_,?_,?_⟩
  · rw [semiNamedAffinePair_mul]
    exact congrArg₂ aff₇ (by decide) (by decide)
  · rw [semiNamedAffinePair_mul]
    exact congrArg₂ aff₇ (by decide) (by decide)
  · apply inv_eq_of_mul_eq_one_right
    rw [semiNamedAffinePair_mul]
    exact congrArg₂ aff₇ (by decide : (2 : FamilyExF7)+(semiFamiliesSevenThree : FamilyExF7)*4=0)
      (by decide : semiFamiliesSevenThree*semiFamiliesSevenFive=1)

private def semiFamiliesSevenSlopes : Fin 6 → FamilyExF7ˣ :=
  ![1,semiFamiliesSevenTwo,semiFamiliesSevenThree,semiFamiliesSevenFour,
    semiFamiliesSevenFive,semiFamiliesSevenSix]

private def semiFamiliesSevenSlopeOrders : Fin 6 → ℕ := ![1,3,6,3,6,2]

private theorem semiFamiliesSevenSlopesEnumerate (a : FamilyExF7ˣ) :
    ∃ i, semiFamiliesSevenSlopes i=a := (by decide : ∀ a : FamilyExF7ˣ, ∃ i, semiFamiliesSevenSlopes i=a) a

private theorem semiFamiliesSevenSlopeOrder (i : Fin 6) :
    orderOf (semiFamiliesSevenSlopes i)=semiFamiliesSevenSlopeOrders i := by
  apply (orderOf_eq_iff ((by decide : ∀ i, 0<semiFamiliesSevenSlopeOrders i) i)).mpr
  refine ⟨(by decide : ∀ i, semiFamiliesSevenSlopes i^semiFamiliesSevenSlopeOrders i=1) i,?_⟩
  intro k hk hkpos
  exact (by decide : ∀ i (k : Fin (semiFamiliesSevenSlopeOrders i)), 0<k.val →
    semiFamiliesSevenSlopes i^k.val≠1) i ⟨k,hk⟩ hkpos

private theorem semiFamiliesSevenTranslationOrder (b : FamilyExF7) (hb : b≠0) :
    orderOf (aff₇ b 1)=7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime
  · exact (familyAffineTranslationPowerIsOne b hb 7).mpr (by decide)
  · intro eq
    exact hb (congrArg (fun f : FamilyExAffine7 => f.left.toAdd) eq)

theorem semiFamiliesEx02FixedPoints (x : FamilyExF7) :
    (semiNamedAffinePerm FamilyExF7 2 semiFamiliesSevenThree x=x ↔ x=6) ∧
    (semiNamedAffinePerm FamilyExF7 4 semiFamiliesSevenSix x=x ↔ x=2) ∧
    (semiNamedAffinePerm FamilyExF7 5 semiFamiliesSevenTwo x=x ↔ x=2) ∧
    semiNamedAffinePerm FamilyExF7 3 1 x≠x := by
  rw [familyAffineNontranslationFixed _ _ (by decide : semiFamiliesSevenThree≠1),
    familyAffineNontranslationFixed _ _ (by decide : semiFamiliesSevenSix≠1),
    familyAffineNontranslationFixed _ _ (by decide : semiFamiliesSevenTwo≠1)]
  have divTwo : (2 : FamilyExF7)/(1-(semiFamiliesSevenThree : FamilyExF7))=6 :=
    (div_eq_iff (by decide : (1 : FamilyExF7)-(semiFamiliesSevenThree : FamilyExF7)≠0)).mpr (by decide)
  have divFour : (4 : FamilyExF7)/(1-(semiFamiliesSevenSix : FamilyExF7))=2 :=
    (div_eq_iff (by decide : (1 : FamilyExF7)-(semiFamiliesSevenSix : FamilyExF7)≠0)).mpr (by decide)
  have divFive : (5 : FamilyExF7)/(1-(semiFamiliesSevenTwo : FamilyExF7))=2 :=
    (div_eq_iff (by decide : (1 : FamilyExF7)-(semiFamiliesSevenTwo : FamilyExF7)≠0)).mpr (by decide)
  rw [divTwo,divFour,divFive]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,fun h => (by decide : (3 : FamilyExF7)≠0) ((familyAffineTranslationFixed _ _).mp h)⟩

theorem semiFamiliesEx02FourOrders :
    orderOf (aff₇ 2 semiFamiliesSevenThree)=6 ∧
    orderOf (aff₇ 4 semiFamiliesSevenSix)=2 ∧
    orderOf (aff₇ 5 semiFamiliesSevenTwo)=3 ∧
    orderOf (aff₇ 3 1)=7 := by
  refine ⟨?_,?_,?_,semiFamiliesSevenTranslationOrder 3 (by decide)⟩
  · exact (familyAffineNontranslationOrder _ _ (by decide)).trans (semiFamiliesSevenSlopeOrder 2)
  · exact (familyAffineNontranslationOrder _ _ (by decide)).trans (semiFamiliesSevenSlopeOrder 5)
  · exact (familyAffineNontranslationOrder _ _ (by decide)).trans (semiFamiliesSevenSlopeOrder 1)

theorem semiFamiliesEx02ClassSizes :
    (conjugatesOf (aff₇ 0 1)).ncard=1 ∧
    (conjugatesOf (aff₇ 1 1)).ncard=6 ∧
    ∀ a : FamilyExF7ˣ, a≠1 → (conjugatesOf (aff₇ 0 a)).ncard=7 := by
  have card : Nat.card FamilyExF7=7 := by simp
  refine ⟨?_,?_,fun a ha => (familyAffineNontranslationClassByCentraliserSize 0 a ha).trans card⟩
  · change (conjugatesOf (1 : FamilyExAffine7)).ncard=1
    rw [show conjugatesOf (1 : FamilyExAffine7)={1} by ext g; simp [conjugatesOf]]
    simp
  · rw [familyAffineTranslationClassByCentraliserSize 1 (by decide),card]

theorem semiFamiliesEx02ClassesComplete (g : FamilyExAffine7) :
    g=1 ∨ IsConj (aff₇ 1 1) g ∨ ∃ a : FamilyExF7ˣ, a≠1 ∧ IsConj (aff₇ 0 a) g := by
  rcases g with ⟨b,a⟩
  change aff₇ b.toAdd a=1 ∨ IsConj (aff₇ 1 1) (aff₇ b.toAdd a) ∨ _
  by_cases ha : a=1
  · subst a
    by_cases hb : b.toAdd=0
    · exact .inl (by rw [hb]; rfl)
    · exact .inr (.inl (familyAffineNonzeroTranslationsClass _ _ (by decide) hb))
  · exact .inr (.inr ⟨a,ha,familyAffineNontranslationClassBySliding 0 _ a ha⟩)

private def semiFamiliesSevenOrder (g : FamilyExAffine7) : ℕ :=
  if g.right=1 then if g.left.toAdd=0 then 1 else 7
  else if g.right=semiFamiliesSevenSix then 2
  else if g.right=semiFamiliesSevenTwo ∨ g.right=semiFamiliesSevenFour then 3
  else 6

private theorem semiFamiliesSevenOrderComputed (g : FamilyExAffine7) :
    orderOf g=semiFamiliesSevenOrder g := by
  rcases g with ⟨b,a⟩
  change orderOf (aff₇ b.toAdd a)=semiFamiliesSevenOrder (aff₇ b.toAdd a)
  by_cases ha : a=1
  · subst a
    by_cases hb : b.toAdd=0
    · rw [hb]
      change orderOf (1 : FamilyExAffine7)=1
      exact orderOf_one
    · change orderOf (aff₇ b.toAdd 1)=(if b.toAdd=0 then 1 else 7)
      simpa [hb] using semiFamiliesSevenTranslationOrder b.toAdd hb
  · obtain ⟨i,hi⟩ := semiFamiliesSevenSlopesEnumerate a
    subst a
    rw [familyAffineNontranslationOrder _ _ ha,semiFamiliesSevenSlopeOrder]
    exact (by decide : ∀ (i : Fin 6) (b : FamilyExF7), semiFamiliesSevenSlopes i≠1 →
      semiFamiliesSevenSlopeOrders i=semiFamiliesSevenOrder (aff₇ b (semiFamiliesSevenSlopes i))) i b.toAdd ha

private local instance : Fintype FamilyExAffine7 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private theorem semiFamiliesSevenOrderCountTransfer (k : ℕ) :
    Nat.card {g : FamilyExAffine7 // orderOf g=k}=Fintype.card {g : FamilyExAffine7 // semiFamiliesSevenOrder g=k} :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun g => by rw [semiFamiliesSevenOrderComputed]))).trans Nat.card_eq_fintype_card

theorem semiFamiliesEx02OrderCounts :
    Nat.card {g : FamilyExAffine7 // orderOf g=1}=1 ∧
    Nat.card {g : FamilyExAffine7 // orderOf g=2}=7 ∧
    Nat.card {g : FamilyExAffine7 // orderOf g=3}=14 ∧
    Nat.card {g : FamilyExAffine7 // orderOf g=6}=14 ∧
    Nat.card {g : FamilyExAffine7 // orderOf g=7}=6 := by
  simp only [semiFamiliesSevenOrderCountTransfer]
  decide

end FamiliesAffineSevenExercise

end

section

section FamiliesDihedralClassesExercise

open DihedralGroup

theorem semiFamiliesEx04RotationClass {n : ℕ} (i : ZMod n) (x : DihedralGroup n) :
    IsConj (r i) x ↔ x=r i ∨ x=r (-i) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k|k,h⟩
    · exact .inl (h.symm.trans (by simp only [r_mul_r,inv_r,r.injEq]; ring))
    · exact .inr (h.symm.trans (by simp only [sr_mul_r,sr_mul_sr,inv_sr,r.injEq]; ring))
  · rintro (rfl|rfl)
    · exact ⟨1,by simp⟩
    · exact ⟨sr 0,by simp only [sr_mul_r,sr_mul_sr,inv_sr,r.injEq]; ring⟩

theorem semiFamiliesEx04ReflectionClass {n : ℕ} (i : ZMod n) (x : DihedralGroup n) :
    IsConj (sr i) x ↔ ∃ k : ZMod n, x=sr (i-2*k) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k|k,h⟩
    · exact ⟨k,h.symm.trans (by simp only [r_mul_sr,sr_mul_r,inv_r,sr.injEq]; ring)⟩
    · exact ⟨i-k,h.symm.trans (by simp only [sr_mul_sr,r_mul_sr,inv_sr,sr.injEq]; ring)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨r k,by simp only [r_mul_sr,sr_mul_r,inv_r,sr.injEq]; ring⟩

theorem semiFamiliesEx04OddReflections {n : ℕ} (odd : Odd n) (i j : ZMod n) :
    IsConj (sr i) (sr j) := by
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)
  have hu : (u : ZMod n)=2 := ZMod.coe_unitOfCoprime _ _
  refine (semiFamiliesEx04ReflectionClass i _).mpr ⟨(↑u⁻¹ : ZMod n)*(i-j),?_⟩
  rw [sr.injEq,← hu,← mul_assoc,Units.mul_inv,one_mul]
  ring

private def semiFamiliesParity {n : ℕ} (even : 2 ∣ n) : ZMod n →+* ZMod 2 :=
  ZMod.castHom even _

private theorem semiFamiliesParityVal {n : ℕ} [NeZero n] (even : 2 ∣ n) (x : ZMod n) :
    semiFamiliesParity even x=(x.val : ZMod 2) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast _ _

private theorem semiFamiliesParityZero {n : ℕ} [NeZero n] (even : 2 ∣ n) (x : ZMod n) :
    semiFamiliesParity even x=0 ↔ ∃ k : ZMod n, x=2*k := by
  constructor
  · intro h
    rw [semiFamiliesParityVal,ZMod.natCast_eq_zero_iff] at h
    obtain ⟨k,hk⟩ := h
    refine ⟨(k : ZMod n),?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]
    rfl
  · rintro ⟨k,rfl⟩
    rw [map_mul,map_ofNat]
    exact (by decide : (2 : ZMod 2)=0) ▸ zero_mul _

theorem semiFamiliesEx04EvenReflections {n : ℕ} [NeZero n] (even : 2 ∣ n) (i j : ZMod n) :
    IsConj (sr i) (sr j) ↔ semiFamiliesParity even i=semiFamiliesParity even j := by
  rw [semiFamiliesEx04ReflectionClass]
  constructor
  · rintro ⟨k,h⟩
    rw [sr.injEq] at h
    rw [h,map_sub,(semiFamiliesParityZero even _).mpr ⟨k,rfl⟩,sub_zero]
  · intro h
    obtain ⟨k,hk⟩ := (semiFamiliesParityZero even (i-j)).mp (by rwa [map_sub,sub_eq_zero])
    refine ⟨k,congrArg sr ?_⟩
    rw [← hk]
    ring

private theorem semiFamiliesTwoNeZero {n : ℕ} (large : 3≤n) : (2 : ZMod n)≠0 := by
  let : NeZero n := ⟨by omega⟩
  intro h
  have dvd : n∣2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
  have := Nat.le_of_dvd Nat.zero_lt_two dvd
  omega

theorem semiFamiliesEx04Centre {n : ℕ} (large : 3≤n) (x : DihedralGroup n) :
    x∈Subgroup.center (DihedralGroup n) ↔ ∃ i : ZMod n, x=r i ∧ i+i=0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · rcases x with i|i
    · intro h
      have c := h (sr 0)
      rw [sr_mul_r,r_mul_sr, zero_add,zero_sub,sr.injEq] at c
      exact ⟨i,rfl,eq_neg_iff_add_eq_zero.mp c⟩
    · intro h
      have c := h (r 1)
      rw [r_mul_sr,sr_mul_r,sr.injEq] at c
      exact (semiFamiliesTwoNeZero large (by linear_combination -c)).elim
  · rintro ⟨i,rfl,h⟩ (j|j)
    · simp [r_mul_r,add_comm]
    · simp only [sr_mul_r,r_mul_sr,sr.injEq]
      linear_combination h

theorem semiFamiliesEx04OddCentre {n : ℕ} (large : 3≤n) (odd : Odd n) :
    Subgroup.center (DihedralGroup n)=⊥ := by
  ext x
  rw [semiFamiliesEx04Centre large,Subgroup.mem_bot]
  constructor
  · rintro ⟨i,rfl,hi⟩
    rw [(ZMod.add_self_eq_zero_iff_eq_zero odd).mp hi,r_zero]
  · rintro rfl
    exact ⟨0,r_zero.symm,zero_add _⟩

theorem semiFamiliesEx04EvenCentre {m : ℕ} (large : 2 ≤ m) (x : DihedralGroup (2 * m)) :
    x∈Subgroup.center (DihedralGroup (2 * m)) ↔ x=1 ∨ x=r (m : ZMod (2 * m)) := by
  have large' : 3≤2 * m := by omega
  let : NeZero (2 * m) := ⟨by omega⟩
  rw [semiFamiliesEx04Centre large']
  constructor
  · rintro ⟨i,rfl,h⟩
    have d : 2 * m ∣ (i.val+i.val) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using h
    have d' : m ∣ i.val := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      simpa [two_mul] using d
    have small := ZMod.val_lt i
    have key : i.val=0 ∨ i.val=m := by
      obtain ⟨a,ha⟩ := d'
      rcases a with _|(_|a)
      · left; simp [ha]
      · right; simp [ha]
      · have ge : m*2 ≤ i.val := by rw [ha]; exact Nat.mul_le_mul_left m (by omega)
        omega
    rcases key with k|k
    · left; rw [(ZMod.val_eq_zero i).mp k,r_zero]
    · right; rw [← ZMod.natCast_zmod_val i,k]
  · rintro (rfl|rfl)
    · exact ⟨0,r_zero.symm,zero_add _⟩
    · refine ⟨_,rfl,?_⟩
      rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]

end FamiliesDihedralClassesExercise

end

section

section FamiliesDihedralClassSizesExercise

open DihedralGroup

theorem semiFamiliesEx04RotationClassSize {n : ℕ} (i : ZMod n) :
    (conjugatesOf (r i)).ncard=if i+i=0 then 1 else 2 := by
  classical
  have eq : conjugatesOf (r i) = ({r i,r (-i)} : Set (DihedralGroup n)) := by
    ext x
    exact semiFamiliesEx04RotationClass i x
  rw [eq]
  by_cases h : i+i=0
  · have same : r i=r (-i) := congrArg r (eq_neg_iff_add_eq_zero.mpr h)
    rw [same,Set.pair_eq_singleton]
    simp [h]
  · have distinct : r i≠r (-i) := fun e => h (eq_neg_iff_add_eq_zero.mp (r.inj e))
    rw [Set.ncard_pair distinct]
    simp [h]

private noncomputable def semiFamiliesOddReflectionClassLabels {n : ℕ} (odd : Odd n) (i : ZMod n) :
    ZMod n ≃ conjugatesOf (sr i) := by
  apply Equiv.ofBijective (fun j => ⟨sr j,semiFamiliesEx04OddReflections odd i j⟩)
  constructor
  · intro j k eq
    exact sr.inj (congrArg Subtype.val eq)
  · rintro ⟨x,hx⟩
    obtain ⟨k,rfl⟩ := (semiFamiliesEx04ReflectionClass i x).mp hx
    exact ⟨_,Subtype.ext rfl⟩

theorem semiFamiliesEx04OddReflectionSize {n : ℕ} (odd : Odd n) (i : ZMod n) :
    (conjugatesOf (sr i)).ncard=n :=
  (Nat.card_congr (semiFamiliesOddReflectionClassLabels odd i).symm).trans (Nat.card_zmod n)

theorem semiFamiliesEx04ReflectingParitySize {n : ℕ} [NeZero n] (even : 2∣n) (i : ZMod n) :
    (conjugatesOf (sr i)).ncard=n/2 := by
  let f : Multiplicative (ZMod n) →* Multiplicative (ZMod 2) :=
    (semiFamiliesParity even).toAddMonoidHom.toMultiplicative
  have onto : Function.Surjective f := fun y => by
    obtain ⟨x,h⟩ := ZMod.castHom_surjective even y.toAdd
    exact ⟨Multiplicative.ofAdd x,Multiplicative.toAdd.injective h⟩
  have index : f.ker.index=2 := by
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,Subgroup.card_top]
    exact Nat.card_zmod 2
  have size := f.ker.index_mul_card
  rw [index,show Nat.card (Multiplicative (ZMod n))=n from Nat.card_zmod n] at size
  let e : f.ker ≃ conjugatesOf (sr i) := by
    apply Equiv.ofBijective (fun x => ⟨sr (x.val.toAdd+i),
      (semiFamiliesEx04EvenReflections even _ _).mpr (by
        have h : semiFamiliesParity even x.val.toAdd=0 := x.property
        rw [map_add,h,zero_add])⟩)
    constructor
    · intro a b eq
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      exact add_right_cancel (sr.inj (congrArg Subtype.val eq))
    · rintro ⟨x,rel⟩
      obtain ⟨k,rfl⟩ := (semiFamiliesEx04ReflectionClass i x).mp rel
      let j : ZMod n := i-2*k
      have same := (semiFamiliesEx04EvenReflections even i j).mp rel
      refine ⟨⟨Multiplicative.ofAdd (j-i),?_⟩,Subtype.ext (by change sr (j-i+i)=sr j; rw [sub_add_cancel])⟩
      change semiFamiliesParity even (j-i)=0
      rw [map_sub,same,sub_self]
  change Nat.card (conjugatesOf (sr i))=n/2
  rw [← Nat.card_congr e]
  omega

private def semiFamiliesD5ClassReps : Fin 4 → DihedralGroup 5 :=
  ![r 0,r 1,r 2,sr 0]

private def semiFamiliesD6ClassReps : Fin 6 → DihedralGroup 6 :=
  ![r 0,r 3,r 1,r 2,sr 0,sr 1]

private def semiFamiliesD5ClassLabel : DihedralGroup 5 → Fin 4
  | r i => if i=0 then 0 else if i=1 ∨ i=4 then 1 else 2
  | sr _ => 3

private def semiFamiliesD6ClassLabel : DihedralGroup 6 → Fin 6
  | r i => if i=0 then 0 else if i=3 then 1 else if i=1 ∨ i=5 then 2 else 3
  | sr i => if semiFamiliesParity (by decide : 2∣6) i=0 then 4 else 5

theorem semiFamiliesEx04D5Classes (x : DihedralGroup 5) (k : Fin 4) :
    IsConj (semiFamiliesD5ClassReps k) x ↔ semiFamiliesD5ClassLabel x=k := by
  fin_cases k
  · change IsConj (r 0) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (r 1) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (r 2) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (sr 0) x ↔ _
    rw [semiFamiliesEx04ReflectionClass]
    decide +revert

theorem semiFamiliesEx04D6Classes (x : DihedralGroup 6) (k : Fin 6) :
    IsConj (semiFamiliesD6ClassReps k) x ↔ semiFamiliesD6ClassLabel x=k := by
  fin_cases k
  · change IsConj (r 0) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (r 3) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (r 1) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (r 2) x ↔ _
    rw [semiFamiliesEx04RotationClass]
    decide +revert
  · change IsConj (sr 0) x ↔ _
    rw [semiFamiliesEx04ReflectionClass]
    decide +revert
  · change IsConj (sr 1) x ↔ _
    rw [semiFamiliesEx04ReflectionClass]
    decide +revert

theorem semiFamiliesEx04D5ClassEquation (k : Fin 4) :
    (conjugatesOf (semiFamiliesD5ClassReps k)).ncard=(![1,2,2,5] : Fin 4 → ℕ) k := by
  fin_cases k
  · change (conjugatesOf (r 0 : DihedralGroup 5)).ncard=1
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · change (conjugatesOf (r 1 : DihedralGroup 5)).ncard=2
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · change (conjugatesOf (r 2 : DihedralGroup 5)).ncard=2
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · exact semiFamiliesEx04OddReflectionSize (by decide : Odd 5) 0

theorem semiFamiliesEx04D6ClassEquation (k : Fin 6) :
    (conjugatesOf (semiFamiliesD6ClassReps k)).ncard=(![1,1,2,2,3,3] : Fin 6 → ℕ) k := by
  fin_cases k
  · change (conjugatesOf (r 0 : DihedralGroup 6)).ncard=1
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · change (conjugatesOf (r 3 : DihedralGroup 6)).ncard=1
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · change (conjugatesOf (r 1 : DihedralGroup 6)).ncard=2
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · change (conjugatesOf (r 2 : DihedralGroup 6)).ncard=2
    rw [semiFamiliesEx04RotationClassSize]
    decide
  · exact semiFamiliesEx04ReflectingParitySize (by decide : 2∣6) 0
  · exact semiFamiliesEx04ReflectingParitySize (by decide : 2∣6) 1

end FamiliesDihedralClassSizesExercise

end

section

section FamiliesDihedralSubgroupsExercise

open DihedralGroup Subgroup
open Arche.Lessons.Cosets.NormalSubgroups

private def semiFamiliesRotateHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun x := r x.toAdd
  map_one' := r_zero
  map_mul' x y := (r_mul_r x.toAdd y.toAdd).symm

private theorem semiFamiliesRotateHom_injective (n : ℕ) :
    Function.Injective (semiFamiliesRotateHom n) :=
  fun _ _ h => Multiplicative.toAdd.injective (r.inj h)

private abbrev SemiFamiliesDivisor (n : ℕ) := {d : ℕ // d ∈ n.divisors}

private def semiFamiliesReduce {n : ℕ} (d : SemiFamiliesDivisor n) : ZMod n →+* ZMod d.val :=
  ZMod.castHom (Nat.mem_divisors.mp d.property).1 _

private def semiFamiliesReductionHom {n : ℕ} (d : SemiFamiliesDivisor n) :
    Multiplicative (ZMod n) →* Multiplicative (ZMod d.val) :=
  (semiFamiliesReduce d).toAddMonoidHom.toMultiplicative

private theorem semiFamiliesReduceOnto {n : ℕ} (d : SemiFamiliesDivisor n) :
    Function.Surjective (semiFamiliesReduce d) :=
  ZMod.castHom_surjective (Nat.mem_divisors.mp d.property).1

private theorem semiFamiliesReductionIndex {n : ℕ} (d : SemiFamiliesDivisor n) :
    (semiFamiliesReductionHom d).ker.index=d.val := by
  let : NeZero d.val := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.property)⟩
  have onto : Function.Surjective (semiFamiliesReductionHom d) := fun y => by
    obtain ⟨x,h⟩ := semiFamiliesReduceOnto d y.toAdd
    exact ⟨Multiplicative.ofAdd x,Multiplicative.toAdd.injective h⟩
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,Subgroup.card_top]
  exact Nat.card_zmod _

private theorem semiFamiliesRotationCyclic (n : ℕ) : IsCyclic (Multiplicative (ZMod n)) := by
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨Multiplicative.ofAdd 1,top_le_iff.mp ?_⟩
  intro x _
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective x.toAdd
  exact mem_zpowers_iff.mpr ⟨a, by
    apply Multiplicative.toAdd.injective
    change a • (1 : ZMod n)=x.toAdd
    rwa [zsmul_eq_mul,mul_one]⟩

private theorem semiFamiliesDihRotationIntersection {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) :
    ∃! d : SemiFamiliesDivisor n, H.comap (semiFamiliesRotateHom n)=(semiFamiliesReductionHom d).ker := by
  let K := H.comap (semiFamiliesRotateHom n)
  have card : Nat.card (Multiplicative (ZMod n))=n := Nat.card_zmod _
  have divides : K.index∣n := by simpa only [card] using K.index_dvd_card
  let d : SemiFamiliesDivisor n := ⟨K.index,Nat.mem_divisors.mpr ⟨divides,NeZero.ne n⟩⟩
  let : IsCyclic (Multiplicative (ZMod n)) := semiFamiliesRotationCyclic n
  refine ⟨d,IsCyclic.subgroup_eq_iff_index_eq.mpr (semiFamiliesReductionIndex d).symm,?_⟩
  intro e he
  exact Subtype.ext ((semiFamiliesReductionIndex e).symm.trans (congrArg Subgroup.index he.symm))

def semiFamiliesEx05RotationSubgroup {n : ℕ} (d : SemiFamiliesDivisor n) :
    Subgroup (DihedralGroup n) :=
  (semiFamiliesReductionHom d).ker.map (semiFamiliesRotateHom n)

private theorem semiFamiliesRotationMem {n : ℕ} (d : SemiFamiliesDivisor n) (x : ZMod n) :
    r x ∈ semiFamiliesEx05RotationSubgroup d ↔ semiFamiliesReduce d x=0 := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact (r.inj eq) ▸ hy
  · intro h
    exact ⟨Multiplicative.ofAdd x,h,rfl⟩

private theorem semiFamiliesRotationNoReflections {n : ℕ} (d : SemiFamiliesDivisor n) (x : ZMod n) :
    sr x ∉ semiFamiliesEx05RotationSubgroup d := by
  rintro ⟨_,_,eq⟩
  cases eq

def semiFamiliesEx05ReflectionSubgroup {n : ℕ} (d : SemiFamiliesDivisor n) (i : ZMod d.val) :
    Subgroup (DihedralGroup n) where
  carrier := {g | match g with
    | r x => semiFamiliesReduce d x=0
    | sr x => semiFamiliesReduce d x=i}
  one_mem' := map_zero _
  mul_mem' {a b} := by
    change (match a with | r x => semiFamiliesReduce d x=0 | sr x => semiFamiliesReduce d x=i) →
      (match b with | r x => semiFamiliesReduce d x=0 | sr x => semiFamiliesReduce d x=i) → _
    rcases a with x|x <;> rcases b with y|y <;> intro hx hy
    · change semiFamiliesReduce d (x+y)=0
      rw [map_add,hx,hy,add_zero]
    · change semiFamiliesReduce d (y-x)=i
      rw [map_sub,hy,hx,sub_zero]
    · change semiFamiliesReduce d (x+y)=i
      rw [map_add,hx,hy,add_zero]
    · change semiFamiliesReduce d (y-x)=0
      rw [map_sub,hy,hx,sub_self]
  inv_mem' {a} := by
    rcases a with x|x
    · change semiFamiliesReduce d x=0 → semiFamiliesReduce d (-x)=0
      intro hx
      rw [map_neg,hx,neg_zero]
    · exact id

private theorem semiFamiliesWithRotationIntersection {n : ℕ} (H : Subgroup (DihedralGroup n))
    (d : SemiFamiliesDivisor n) (h : H.comap (semiFamiliesRotateHom n)=(semiFamiliesReductionHom d).ker)
    (x : ZMod n) : r x ∈ H ↔ semiFamiliesReduce d x=0 := by
  have eq := SetLike.ext_iff.mp h (Multiplicative.ofAdd x)
  exact eq

theorem semiFamiliesEx05ByIntersectionAndReflection {n : ℕ} [NeZero n]
    (H : Subgroup (DihedralGroup n)) :
    (∃ d : SemiFamiliesDivisor n, H=semiFamiliesEx05RotationSubgroup d) ∨
    (∃ (d : SemiFamiliesDivisor n) (i : ZMod d.val), H=semiFamiliesEx05ReflectionSubgroup d i) := by
  obtain ⟨d,hd,-⟩ := semiFamiliesDihRotationIntersection H
  have rot := semiFamiliesWithRotationIntersection H d hd
  by_cases outside : ∃ j : ZMod n, sr j∈H
  · obtain ⟨j,hj⟩ := outside
    refine .inr ⟨d,semiFamiliesReduce d j,?_⟩
    ext x
    rcases x with k|k
    · exact rot k
    · change sr k∈H ↔ semiFamiliesReduce d k=semiFamiliesReduce d j
      constructor
      · intro hk
        have hprod := H.mul_mem hj hk
        rw [sr_mul_sr] at hprod
        have hz := (rot (k-j)).mp hprod
        rwa [map_sub,sub_eq_zero] at hz
      · intro he
        have hzero : semiFamiliesReduce d (k-j)=0 := by rw [map_sub,he,sub_self]
        have hprod := H.mul_mem hj ((rot _).mpr hzero)
        rwa [sr_mul_r,add_sub_cancel] at hprod
  · refine .inl ⟨d,?_⟩
    ext x
    rcases x with k|k
    · exact (rot k).trans (semiFamiliesRotationMem d k).symm
    · exact ⟨fun hk => (outside ⟨k,hk⟩).elim,fun hk => (semiFamiliesRotationNoReflections d k hk).elim⟩

private theorem semiFamiliesRotationPullback {n : ℕ} (d : SemiFamiliesDivisor n) :
    (semiFamiliesEx05RotationSubgroup d).comap (semiFamiliesRotateHom n)=(semiFamiliesReductionHom d).ker := by
  ext x
  exact semiFamiliesRotationMem d x.toAdd

private theorem semiFamiliesReflectionPullback {n : ℕ} (d : SemiFamiliesDivisor n) (i : ZMod d.val) :
    (semiFamiliesEx05ReflectionSubgroup d i).comap (semiFamiliesRotateHom n)=(semiFamiliesReductionHom d).ker := rfl

noncomputable def semiFamiliesEx05SubgroupEnumeration (n : ℕ) [NeZero n] :
    SemiFamiliesDivisor n ⊕ (Σ d : SemiFamiliesDivisor n, ZMod d.val) ≃ Subgroup (DihedralGroup n) := by
  let f : SemiFamiliesDivisor n ⊕ (Σ d : SemiFamiliesDivisor n, ZMod d.val) → Subgroup (DihedralGroup n) :=
    fun d => d.elim semiFamiliesEx05RotationSubgroup (fun d => semiFamiliesEx05ReflectionSubgroup d.1 d.2)
  have identify (H K : Subgroup (DihedralGroup n)) (d e : SemiFamiliesDivisor n)
      (hd : H.comap (semiFamiliesRotateHom n)=(semiFamiliesReductionHom d).ker)
      (he : K.comap (semiFamiliesRotateHom n)=(semiFamiliesReductionHom e).ker) (h : H=K) : d=e := by
    have eq := congrArg Subgroup.index (hd.symm.trans (h ▸ he))
    exact Subtype.ext ((semiFamiliesReductionIndex d).symm.trans (eq.trans (semiFamiliesReductionIndex e)))
  apply Equiv.ofBijective f
  constructor
  · rintro (d|⟨d,i⟩) (e|⟨e,j⟩) h
    · exact congrArg Sum.inl (identify _ _ _ _
        (semiFamiliesRotationPullback d) (semiFamiliesRotationPullback e) h)
    · change semiFamiliesEx05RotationSubgroup d=semiFamiliesEx05ReflectionSubgroup e j at h
      obtain ⟨k,hk⟩ := semiFamiliesReduceOnto e j
      exact False.elim (semiFamiliesRotationNoReflections d k (h.symm ▸ (show sr k∈semiFamiliesEx05ReflectionSubgroup e j from hk)))
    · change semiFamiliesEx05ReflectionSubgroup d i=semiFamiliesEx05RotationSubgroup e at h
      obtain ⟨k,hk⟩ := semiFamiliesReduceOnto d i
      exact False.elim (semiFamiliesRotationNoReflections e k (h ▸ (show sr k∈semiFamiliesEx05ReflectionSubgroup d i from hk)))
    · have eq := identify _ _ _ _
        (semiFamiliesReflectionPullback d i) (semiFamiliesReflectionPullback e j) h
      subst e
      obtain ⟨k,hk⟩ := semiFamiliesReduceOnto d i
      change semiFamiliesEx05ReflectionSubgroup d i=semiFamiliesEx05ReflectionSubgroup d j at h
      have hj : sr k∈semiFamiliesEx05ReflectionSubgroup d j :=
        h ▸ (show sr k∈semiFamiliesEx05ReflectionSubgroup d i from hk)
      change semiFamiliesReduce d k=j at hj
      rw [hk.symm.trans hj]
  · intro H
    rcases semiFamiliesEx05ByIntersectionAndReflection H with ⟨d,h⟩|⟨d,i,h⟩
    · exact ⟨.inl d,h.symm⟩
    · exact ⟨.inr ⟨d,i⟩,h.symm⟩

theorem semiFamiliesEx05SubgroupCount (n : ℕ) [NeZero n] :
    Nat.card (Subgroup (DihedralGroup n)) =
      n.divisors.card + ∑ d ∈ n.divisors, d := by
  let finite (d : SemiFamiliesDivisor n) : NeZero d.val :=
    ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.property)⟩
  let : ∀ d : SemiFamiliesDivisor n, Finite (ZMod d.val) := fun d => by
    let := finite d
    infer_instance
  rw [← Nat.card_congr (semiFamiliesEx05SubgroupEnumeration n),Nat.card_sum,
    Nat.card_eq_finsetCard,Nat.card_sigma]
  simp only [Nat.card_zmod]
  congr 1
  exact Finset.sum_attach n.divisors (fun d : ℕ => d)

theorem semiFamiliesEx05NormalCounts (n : ℕ) [NeZero n] :
    (Odd n → Nat.card {H : Subgroup (DihedralGroup n) // H.Normal}=n.divisors.card+1) ∧
    (Even n → Nat.card {H : Subgroup (DihedralGroup n) // H.Normal}=n.divisors.card+3) :=
  ⟨exerciseDihedralOddNormalSubgroupCount,fun h => exerciseDihedralEvenNormalSubgroupCount (even_iff_two_dvd.mp h)⟩

theorem semiFamiliesEx05SmallCounts :
    Nat.card (Subgroup (DihedralGroup 4))=10 ∧
    Nat.card (Subgroup (DihedralGroup 5))=8 ∧
    Nat.card (Subgroup (DihedralGroup 6))=16 ∧
    Nat.card {H : Subgroup (DihedralGroup 4) // H.Normal}=6 ∧
    Nat.card {H : Subgroup (DihedralGroup 5) // H.Normal}=3 ∧
    Nat.card {H : Subgroup (DihedralGroup 6) // H.Normal}=7 := by
  rw [semiFamiliesEx05SubgroupCount,semiFamiliesEx05SubgroupCount,semiFamiliesEx05SubgroupCount,
    (semiFamiliesEx05NormalCounts 4).2 (by decide), (semiFamiliesEx05NormalCounts 5).1 (by decide),
    (semiFamiliesEx05NormalCounts 6).2 (by decide)]
  decide

end FamiliesDihedralSubgroupsExercise

end

section

section FamiliesDihedralSubgroupOrdersExercise

open Subgroup DihedralGroup

theorem semiFamiliesEx05NamedRotationGenerator {n : ℕ} [NeZero n] (d : SemiFamiliesDivisor n) :
    semiFamiliesEx05RotationSubgroup d=Subgroup.zpowers (r (d.val : ZMod n)) := by
  ext g
  rcases g with x|x
  · rw [semiFamiliesRotationMem,mem_zpowers_iff]
    constructor
    · intro h
      have cast : semiFamiliesReduce d x=(x.val : ZMod d.val) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast _ _
      rw [cast,ZMod.natCast_eq_zero_iff] at h
      obtain ⟨k,hk⟩ := h
      refine ⟨k,?_⟩
      rw [r_zpow,Int.cast_natCast,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]
    · rintro ⟨k,hk⟩
      rw [r_zpow,r.injEq] at hk
      rw [← hk,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  · suffices ¬∃ k : ℤ, (r (d.val : ZMod n))^k=sr x by
      exact ⟨fun h => (semiFamiliesRotationNoReflections d x h).elim,fun h => (this (mem_zpowers_iff.mp h)).elim⟩
    rintro ⟨k,hk⟩
    rw [r_zpow] at hk
    cases hk

theorem semiFamiliesEx05NamedReflectionGenerators {n : ℕ} [NeZero n] (d : SemiFamiliesDivisor n) (i : ZMod n) :
    semiFamiliesEx05ReflectionSubgroup d (semiFamiliesReduce d i)=
      Subgroup.closure ({r (d.val : ZMod n),sr i} : Set (DihedralGroup n)) := by
  let H := Subgroup.closure ({r (d.val : ZMod n),sr i} : Set (DihedralGroup n))
  have rmem : r (d.val : ZMod n)∈H := Subgroup.subset_closure (Set.mem_insert _ _)
  have smem : sr i∈H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have rotations : semiFamiliesEx05RotationSubgroup d ≤ H := by
    rw [semiFamiliesEx05NamedRotationGenerator,zpowers_le]
    exact rmem
  apply le_antisymm
  · rintro (k|k) hk
    · exact rotations ((semiFamiliesRotationMem _ _).mpr hk)
    · have hkernel : semiFamiliesReduce d (k-i)=0 := by
        change semiFamiliesReduce d k=semiFamiliesReduce d i at hk
        rw [map_sub,hk,sub_self]
      have rpart := rotations ((semiFamiliesRotationMem _ _).mpr hkernel)
      have := H.mul_mem smem rpart
      rwa [sr_mul_r,add_sub_cancel] at this
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases (show g=r (d.val : ZMod n) ∨ g=sr i by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg) with rfl|rfl
    · change semiFamiliesReduce d (d.val : ZMod n)=0
      rw [map_natCast,ZMod.natCast_self]
    · rfl

theorem semiFamiliesEx05ReflectionNormalRequiresSmallDivisor {n : ℕ} [NeZero n] (d : SemiFamiliesDivisor n)
    (i : ZMod d.val) (normal : (semiFamiliesEx05ReflectionSubgroup d i).Normal) : d.val∣2 := by
  obtain ⟨j,hj⟩ := semiFamiliesReduceOnto d i
  have membership : sr j∈semiFamiliesEx05ReflectionSubgroup d i := hj
  have h := normal.conj_mem _ membership (r 1)
  rw [inv_r,r_mul_sr,sr_mul_r] at h
  change semiFamiliesReduce d (j-1+(-1))=i at h
  rw [map_add,map_sub,map_neg,map_one,hj] at h
  have eq : (2 : ZMod d.val)=0 := by linear_combination -h
  exact (ZMod.natCast_eq_zero_iff 2 d.val).mp eq

private theorem semiFamiliesEx05KernelCard {n : ℕ} [NeZero n] (d : SemiFamiliesDivisor n) :
    Nat.card (semiFamiliesReductionHom d).ker=n/d.val := by
  have card := (semiFamiliesReductionHom d).ker.card_mul_index
  rw [semiFamiliesReductionIndex,show Nat.card (Multiplicative (ZMod n))=n from Nat.card_zmod n] at card
  calc
    Nat.card (semiFamiliesReductionHom d).ker =
        (Nat.card (semiFamiliesReductionHom d).ker*d.val)/d.val :=
      (Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors d.property)).symm
    _ = n/d.val := congrArg (fun x : ℕ => x/d.val) card

theorem semiFamiliesEx05RotationOrder {n : ℕ} [NeZero n] (d : SemiFamiliesDivisor n) :
    Nat.card (semiFamiliesEx05RotationSubgroup d)=n/d.val := by
  let f := (semiFamiliesRotateHom n).comp (semiFamiliesReductionHom d).ker.subtype
  have range : f.range=semiFamiliesEx05RotationSubgroup d := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  have embed := MonoidHom.ofInjective (f:=f)
    (fun a b h => Subtype.ext (semiFamiliesRotateHom_injective n h))
  rw [← range,Nat.card_congr embed.symm.toEquiv,semiFamiliesEx05KernelCard]

theorem semiFamiliesEx05ReflectionOrder {n : ℕ} [NeZero n] (d : SemiFamiliesDivisor n)
    (i : ZMod d.val) : Nat.card (semiFamiliesEx05ReflectionSubgroup d i)=2*(n/d.val) := by
  obtain ⟨j,hj⟩ := semiFamiliesReduceOnto d i
  let R := (semiFamiliesReductionHom d).ker
  let e : R ⊕ R ≃ semiFamiliesEx05ReflectionSubgroup d i := by
    apply Equiv.ofBijective (fun x => match x with
      | .inl a => ⟨r a.val.toAdd,a.property⟩
      | .inr a => ⟨sr (j+a.val.toAdd),by
        change semiFamiliesReduce d (j+a.val.toAdd)=i
        rw [map_add,hj,show semiFamiliesReduce d a.val.toAdd=0 from a.property,add_zero]⟩)
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (Multiplicative.toAdd.injective
          (r.inj (congrArg Subtype.val h))))
      · cases h
      · cases h
      · exact congrArg Sum.inr (Subtype.ext (Multiplicative.toAdd.injective
          (add_left_cancel (sr.inj (congrArg Subtype.val h)))))
    · rintro ⟨x,hx⟩
      rcases x with k|k
      · exact ⟨.inl ⟨Multiplicative.ofAdd k,hx⟩,Subtype.ext rfl⟩
      · have hk : semiFamiliesReduce d k=i := hx
        have hR : Multiplicative.ofAdd (k-j)∈R := by
          change semiFamiliesReduce d (k-j)=0
          rw [map_sub,hk,hj,sub_self]
        exact ⟨.inr ⟨Multiplicative.ofAdd (k-j),hR⟩,Subtype.ext (congrArg sr (add_sub_cancel j k))⟩
  rw [← Nat.card_congr e,Nat.card_sum,two_mul]
  have card : Nat.card R=n/d.val := semiFamiliesEx05KernelCard d
  rw [card]

end FamiliesDihedralSubgroupOrdersExercise

end

section

section FamiliesDoubleDihedralExercise

open Subgroup DihedralGroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct

private def semiFamiliesExerciseProductCentre {G H : Type*} [Group G] [Group H] :
    Subgroup.center (G × H) ≃ (Subgroup.center G × Subgroup.center H) where
  toFun p := (⟨p.val.1,Subgroup.mem_center_iff.mpr (fun x =>
    congrArg Prod.fst ((Subgroup.mem_center_iff.mp p.property) (x,1)))⟩,
    ⟨p.val.2,Subgroup.mem_center_iff.mpr (fun y =>
    congrArg Prod.snd ((Subgroup.mem_center_iff.mp p.property) (1,y)))⟩)
  invFun p := ⟨(p.1.val,p.2.val),Subgroup.mem_center_iff.mpr (fun q => Prod.ext
    ((Subgroup.mem_center_iff.mp p.1.property) q.1) ((Subgroup.mem_center_iff.mp p.2.property) q.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def semiFamiliesExerciseTransportCentre {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup.center G ≃ Subgroup.center H where
  toFun a := ⟨e a,Subgroup.mem_center_iff.mpr (fun h => by
    obtain ⟨g,rfl⟩ := e.surjective h
    rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp a.property) g])⟩
  invFun b := ⟨e.symm b,Subgroup.mem_center_iff.mpr (fun g => by
    obtain ⟨h,rfl⟩ := e.symm.surjective g
    rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp b.property) h])⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv b := Subtype.ext (e.apply_symm_apply b)

theorem semiFamiliesEx06CentreDistinguishes :
    Nat.card (Subgroup.center (DihedralGroup 15))=1 ∧
    Nat.card (Subgroup.center (DihedralGroup 5 × SemiNamedC 3))=3 ∧
    ¬Nonempty (DihedralGroup 15 ≃* (DihedralGroup 5 × SemiNamedC 3)) := by
  have one : Nat.card (Subgroup.center (DihedralGroup 15))=1 := by
    rw [semiFamiliesEx04OddCentre (by decide : 3≤15) (by decide),Subgroup.card_bot]
  have three : Nat.card (Subgroup.center (DihedralGroup 5 × SemiNamedC 3))=3 := by
    rw [Nat.card_congr semiFamiliesExerciseProductCentre,Nat.card_prod,
      semiFamiliesEx04OddCentre (by decide : 3≤5) (by decide),Subgroup.card_bot,Subgroup.center_eq_top,
      Subgroup.card_top,one_mul]
    exact Nat.card_zmod 3
  exact ⟨one,three,fun ⟨e⟩ => (by decide : (1 : ℕ)≠3)
    (one.symm.trans ((Nat.card_congr (semiFamiliesExerciseTransportCentre e)).trans three))⟩

theorem semiFamiliesEx06OddDirect (m : ℕ) (odd : Odd m) :
    Nonempty (DihedralGroup (2*m) ≃* (DihedralGroup m × SemiNamedC 2)) := by
  by_cases small : m=1
  · subst m
    let : Unique (SemiNamedC 1) := uniqueOfSubsingleton 1
    let e : DihedralGroup 1 ≃* SemiNamedC 2 := (semiNamedMathlibDihedralIso 1).symm.trans (semiNamedDihedralOne.trans (MulEquiv.uniqueProd (N := SemiNamedC 1) (M := SemiNamedC 2)))
    exact ⟨(semiNamedMathlibDihedralIso 2).symm.trans
      (semiNamedDihedralTwo.trans (MulEquiv.prodCongr e.symm (MulEquiv.refl _)))⟩
  have large : 2 ≤ m := by have := odd.pos; omega
  let : NeZero m := ⟨by omega⟩
  let : NeZero (2*m) := ⟨by omega⟩
  let N := internalSemidirectEx08EvenSubgroup m
  let z : DihedralGroup (2*m) := r (m : ZMod (2*m))
  have zVal : (m : ZMod (2*m)).val=m := ZMod.val_natCast_of_lt (by omega)
  have zOrder : orderOf z=2 := by
    change orderOf (r (m : ZMod (2*m)))=2
    rw [orderOf_r,zVal,Nat.gcd_mul_left_left,Nat.mul_div_cancel _ (by omega : 0 < m)]
  have zCentral : z∈Subgroup.center (DihedralGroup (2*m)) :=
    (semiFamiliesEx04EvenCentre large z).mpr (.inr rfl)
  let c := semiNamedCyclicPowers 2 z ((by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (orderOf_eq_prime_iff.mp zOrder).1) : z^2=1)
  have cOne : c familyReflectionSign=z := by change z^1=z; rw [pow_one]
  have cInj : Function.Injective c := by
    intro x y he
    have nontrivial : z≠1 := fun hz => by rw [hz,orderOf_one] at zOrder; omega
    rcases familySignTwoElements x with rfl|rfl <;> rcases familySignTwoElements y with rfl|rfl
    · rfl
    · rw [map_one,cOne] at he
      exact (nontrivial he.symm).elim
    · rw [map_one,cOne] at he
      exact (nontrivial he).elim
    · rfl
  let Z := c.range
  let eZ : SemiNamedC 2 ≃* Z := MonoidHom.ofInjective cInj
  have Zcard : Nat.card Z=2 := (Nat.card_congr eZ.toEquiv.symm).trans (Nat.card_zmod 2)
  let : Z.Normal := Subgroup.normal_of_le_center (by
    rintro x ⟨y,rfl⟩
    rcases familySignTwoElements y with rfl|rfl <;> first | rw [map_one]; exact Subgroup.one_mem _ | rwa [cOne])
  obtain ⟨hn,⟨eN⟩,-⟩ := internalSemidirectEx08EvenSubgroupComplements m large
  let : N.Normal := hn
  have ncard : Nat.card N=2*m := (Nat.card_congr eN.symm.toEquiv).trans DihedralGroup.nat_card
  have zNotN : z∉N := by
    intro belongs
    have even := (internalSemidirectEx08EvenSubgroupCoordinates m _).1.mp belongs
    rw [zVal] at even
    exact (Nat.not_even_iff_odd.mpr odd) even
  have disjoint : Disjoint N Z := by
    apply disjoint_iff_inf_le.mpr
    rintro x ⟨hx,⟨y,rfl⟩⟩
    rcases familySignTwoElements y with rfl|rfl
    · rw [map_one]
      exact Subgroup.one_mem _
    · rw [cOne] at hx
      exact (zNotN hx).elim
  have cover : N.IsComplement' Z := Subgroup.isComplement'_of_card_mul_and_disjoint (by
    rw [ncard,Zcard,DihedralGroup.nat_card]
    ring) disjoint
  exact ⟨(internalIsoByMultiplication N Z (disjoint_iff.mp disjoint) cover.mul_eq).symm.trans
    (MulEquiv.prodCongr eN.symm eZ.symm)⟩

theorem semiFamiliesEx06AffineTwoAbelian :
    Nat.card (SemiNamedAffine (ZMod 2))=2 ∧ IsMulCommutative (SemiNamedAffine (ZMod 2)) := by
  have size := familyAffineGroupCard (F:=ZMod 2)
  rw [Nat.card_zmod] at size
  refine ⟨size,?_⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isCyclic_of_prime_card (p:=2) size).isMulCommutative

theorem semiFamiliesEx06ReflectionCounter :
    ¬IsConj (sr (0 : ZMod 4)) (sr (-1)) :=
  fun h => (by decide : semiFamiliesParity (by decide : 2∣4) 0≠semiFamiliesParity (by decide : 2∣4) (-1))
    ((semiFamiliesEx04EvenReflections (by decide : 2∣4) _ _).mp h)

end FamiliesDoubleDihedralExercise

end

section

section FamiliesDihedralRecognitionExercise

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts

@[instance_reducible] private def semiFamiliesCommGroupOfSubgroup {G : Type*} [Group G] (A : Subgroup G)
    (commute : ∀ a b : A, a*b=b*a) : CommGroup A :=
  { (inferInstance : Group A) with mul_comm := commute }

theorem semiFamiliesEx07Recognise {G : Type*} [Group G] (A : Subgroup G)
    (commute : ∀ a b : A, a*b=b*a) (index : A.index=2)
    (involutions : ∀ g : G, g∉A → orderOf g=2) :
    let : CommGroup A := semiFamiliesCommGroupOfSubgroup A commute
    Nonempty (G ≃* FamilyDihedral A) := by
  let : CommGroup A := semiFamiliesCommGroupOfSubgroup A commute
  let : A.Normal := Subgroup.normal_of_index_eq_two index
  obtain ⟨t,tOutside,cover⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp index
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have tSquare := (orderOf_eq_prime_iff.mp (involutions t tOutside)).1
  have tNe := (orderOf_eq_prime_iff.mp (involutions t tOutside)).2
  let powers := semiNamedCyclicPowers 2 t tSquare
  have atSign : powers familyReflectionSign=t := by
    change t^1=t
    rw [pow_one]
  let T := powers.range
  have powersInjective : Function.Injective powers := by
    intro x y he
    rcases familySignTwoElements x with rfl|rfl <;> rcases familySignTwoElements y with rfl|rfl
    · rfl
    · rw [map_one,atSign] at he
      exact (tNe he.symm).elim
    · rw [map_one,atSign] at he
      exact (tNe he).elim
    · rfl
  let e : FamiliesC2 ≃* T := MonoidHom.ofInjective powersInjective
  let tT : T := ⟨t,⟨familyReflectionSign,atSign⟩⟩
  have eSign : e familyReflectionSign=tT := Subtype.ext atSign
  have tSelfInverse : t⁻¹=t := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using tSquare)
  have covers : internalFactorises A T := by
    intro g
    rcases cover g with gt|hg
    · exact ⟨⟨g*t,gt⟩,tT,by change (g*t)*t=g; rw [mul_assoc,← pow_two,tSquare,mul_one]⟩
    · exact ⟨⟨g,hg⟩,1,mul_one g⟩
  have meet : A⊓T=⊥ := by
    apply bot_unique
    rintro x ⟨hx,⟨j,hj⟩⟩
    rcases familySignTwoElements j with rfl|rfl
    · exact Subgroup.mem_bot.mpr (hj.symm.trans (map_one powers))
    · rw [atSign] at hj
      exact (tOutside (hj.symm ▸ hx)).elim
  have conjugates (a : A) : internalConjugationAction A T tT a=a⁻¹ := by
    apply Subtype.ext
    rw [internalConjugationAction_apply]
    have taOutside : t*(a : G)∉A := by
      intro h
      exact tOutside (by simpa only [mul_assoc,mul_inv_cancel,mul_one] using A.mul_mem h (A.inv_mem a.property))
    have h := (orderOf_eq_prime_iff.mp (involutions _ taOutside)).1
    change t*(a : G)*t⁻¹=(a : G)⁻¹
    rw [tSelfInverse]
    apply eq_inv_of_mul_eq_one_left
    simpa only [pow_two,mul_assoc] using h
  let φ := internalConjugationAction A T
  let α : A ≃* A := MulEquiv.refl A
  have relabel : internalRelabelAction φ α e.symm=familyInversionAction A := by
    apply MonoidHom.ext
    intro j
    apply MulEquiv.ext
    intro a
    rcases familySignTwoElements j with rfl|rfl
    · rw [map_one,map_one]
    · have h := internalRelabelActionAtImage φ α e.symm tT a
      rw [← eSign,e.symm_apply_apply] at h
      change internalRelabelAction φ α e.symm familyReflectionSign a = φ (e familyReflectionSign) a at h
      rw [h,eSign,conjugates]
      change a⁻¹=((familyInversion A)^1) a
      rw [pow_one]
      rfl
  let relabelled := internalRelabelByTwistedRule φ α e.symm
  have changeAction : (A ⋊[internalRelabelAction φ α e.symm] FamiliesC2) ≃* FamilyDihedral A :=
    SemidirectProduct.congr α (MulEquiv.refl _) (by intro j; rw [relabel]; ext a; rfl)
  exact ⟨(internalSemidirectByMoving A T covers meet).symm.trans (relabelled.trans changeAction)⟩

private abbrev FamilyC4C2 := Multiplicative (ZMod 4) × FamiliesC2
private def semiFamiliesEx07FirstAxis : Subgroup FamilyC4C2 :=
  (MonoidHom.snd (Multiplicative (ZMod 4)) FamiliesC2).ker

private def semiFamiliesEx07OneInSecond : FamilyC4C2 := (1,familyReflectionSign)
private def semiFamiliesEx07BothOne : FamilyC4C2 := (Multiplicative.ofAdd 1,familyReflectionSign)

theorem semiFamiliesEx07OutsideOneFails :
    semiFamiliesEx07FirstAxis.index=2 ∧
    semiFamiliesEx07OneInSecond∉semiFamiliesEx07FirstAxis ∧ orderOf semiFamiliesEx07OneInSecond=2 ∧
    semiFamiliesEx07BothOne∉semiFamiliesEx07FirstAxis ∧ orderOf semiFamiliesEx07BothOne=4 ∧
    ¬Nonempty (FamilyC4C2 ≃* FamilyDihedral (Multiplicative (ZMod 4))) := by
  have notIdentity : familyReflectionSign≠1 := by decide
  refine ⟨?_,notIdentity,?_,notIdentity,?_,?_⟩
  · rw [semiFamiliesEx07FirstAxis,Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (fun x => ⟨(1,x),rfl⟩),Subgroup.card_top]
    exact Nat.card_zmod 2
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)
  · rintro ⟨e⟩
    have comm : semidirectPairwiseCommutes (FamilyDihedral (Multiplicative (ZMod 4))) := by
      intro a b
      apply e.symm.injective
      rw [map_mul,map_mul]
      exact mul_comm _ _
    have all := familyDihAbelianIffAllSquaresOne (A:=Multiplicative (ZMod 4)) |>.mp comm
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))*(Multiplicative.ofAdd 1)≠1) (all (Multiplicative.ofAdd 1))

end FamiliesDihedralRecognitionExercise

end

section

section FamiliesOrderEighteenExercise

open Subgroup DihedralGroup

private abbrev FamilyC3Square := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)
private abbrev FamilyDihC3Square := FamilyDihedral FamilyC3Square

private theorem semiFamiliesC3SquareCard : Nat.card FamilyC3Square=9 := by
  rw [Nat.card_prod]
  show Nat.card (ZMod 3)*Nat.card (ZMod 3)=9
  rw [Nat.card_zmod]

private theorem semiFamiliesC3SquareCube (a : FamilyC3Square) : a^3=1 := (by decide : ∀ a : FamilyC3Square, a^3=1) a

private theorem semiFamiliesC3SquareSquares (a : FamilyC3Square) : a^2=1 ↔ a=1 :=
  (by decide : ∀ a : FamilyC3Square, a^2=1 ↔ a=1) a

private theorem semiFamiliesC3SquareSquareOnto : Function.Surjective (powMonoidHom 2 : FamilyC3Square →* _) := by
  intro x
  refine ⟨x^2,?_⟩
  change (x^2)^2=x
  rw [← pow_mul]
  change x^(3+1)=x
  rw [pow_succ,semiFamiliesC3SquareCube,one_mul]

private theorem semiFamiliesDihC3SquareClass (a : FamilyC3Square) (g : FamilyDihC3Square) :
    IsConj (familyDihRotation _ a) g ↔ g=familyDihRotation _ a ∨ g=familyDihRotation _ a⁻¹ := by
  have move (b : FamilyC3Square) :
      familyDihRotation _ b * familyDihRotation _ a =
        familyDihRotation _ a * familyDihRotation _ b := by
    change familyDihRotation _ b * ⟨a,1⟩ = familyDihRotation _ a * ⟨b,1⟩
    rw [familyDihMultiplyRotation,familyDihMultiplyRotation,mul_comm b a]
  rw [isConj_iff]
  constructor
  · rintro ⟨⟨b,j⟩,rel⟩
    rcases familySignTwoElements j with rfl|rfl
    · left
      apply mul_right_cancel (b:=familyDihRotation _ b)
      exact (mul_inv_eq_iff_eq_mul.mp rel).symm.trans (move b)
    · right
      exact rel.symm.trans (familyDihReflectionInvertsRotation FamilyC3Square b a)
  · rintro (rfl|rfl)
    · exact ⟨1,by simp⟩
    · exact ⟨familyDihReflection _ 1,familyDihReflectionInvertsRotation FamilyC3Square 1 a⟩

private theorem semiFamiliesDihC3SquareRotationOrder (a : FamilyC3Square) :
    orderOf (familyDihRotation _ a : FamilyDihC3Square)=if a=1 then 1 else 3 := by
  let f : FamilyC3Square →* FamilyDihC3Square := SemidirectProduct.inl
  change orderOf (f a)=_
  rw [orderOf_injective f SemidirectProduct.inl_injective]
  by_cases ha : a=1
  · rw [ha]; simp
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    simpa [ha] using (orderOf_eq_prime (semiFamiliesC3SquareCube a) ha)

theorem semiFamiliesEx08GeneralisedClasses (a : FamilyC3Square) :
    (conjugatesOf (familyDihRotation _ a : FamilyDihC3Square)).ncard=(if a=1 then 1 else 2) ∧
    (conjugatesOf (familyDihReflection _ a : FamilyDihC3Square)).ncard=9 := by
  have sqTop : familySquareSubgroup FamilyC3Square=⊤ :=
    MonoidHom.range_eq_top.mpr semiFamiliesC3SquareSquareOnto
  refine ⟨?_,by rw [familyDihReflectionClassSize,sqTop,Subgroup.card_top,semiFamiliesC3SquareCard]⟩
  have eq : conjugatesOf (familyDihRotation _ a : FamilyDihC3Square)=
      {familyDihRotation _ a,familyDihRotation _ a⁻¹} := by
    ext x
    exact semiFamiliesDihC3SquareClass a x
  rw [eq]
  by_cases ha : a=1
  · subst a
    simp
  · have ne : familyDihRotation _ a≠familyDihRotation FamilyC3Square a⁻¹ := by
      intro h
      have ai := congrArg (SemidirectProduct.left : FamilyDihC3Square → FamilyC3Square) h
      exact ha ((semiFamiliesC3SquareSquares a).mp (by
        rw [pow_two]
        exact (congrArg (fun x => x*a) ai).trans (inv_mul_cancel a)))
    simp [Set.ncard_pair ne,ha]

theorem semiFamiliesEx08GeneralisedCentre :
    Subgroup.center FamilyDihC3Square=⊥ := by
  have nonSq : ∃ a : FamilyC3Square, a*a≠1 := ⟨(Multiplicative.ofAdd 1,1),by decide⟩
  ext x
  rw [familyDihCentreWhenNontrivial _ nonSq,Subgroup.mem_bot]
  constructor
  · rintro ⟨hr,hl⟩
    exact SemidirectProduct.ext ((semiFamiliesC3SquareSquares _).mp (by simpa only [pow_two] using hl)) hr
  · rintro rfl
    exact ⟨rfl,one_mul _⟩

private def semiFamiliesDihC3SquareOrderDisplay (g : FamilyDihC3Square) : ℕ :=
  if g.right=1 then if g.left=1 then 1 else 3 else 2

private theorem semiFamiliesDihC3SquareOrder (g : FamilyDihC3Square) :
    orderOf g=semiFamiliesDihC3SquareOrderDisplay g := by
  rcases g with ⟨a,j⟩
  rcases familySignTwoElements j with rfl|rfl
  · exact semiFamiliesDihC3SquareRotationOrder a
  · change orderOf (familyDihReflection _ a)=_
    exact familyDihReflectionHasOrderTwo _ a

private local instance : Fintype FamilyDihC3Square :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private theorem semiFamiliesDihC3SquareOrderCount (n : ℕ) :
    Nat.card {g : FamilyDihC3Square // orderOf g=n} =
      Fintype.card {g : FamilyDihC3Square // semiFamiliesDihC3SquareOrderDisplay g=n} :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun g => by rw [semiFamiliesDihC3SquareOrder]))).trans Nat.card_eq_fintype_card

theorem semiFamiliesEx08GeneralisedOrders :
    Nat.card FamilyDihC3Square=18 ∧
    Nat.card {g : FamilyDihC3Square // orderOf g=1}=1 ∧
    Nat.card {g : FamilyDihC3Square // orderOf g=2}=9 ∧
    Nat.card {g : FamilyDihC3Square // orderOf g=3}=8 := by
  simp only [semiFamiliesDihC3SquareOrderCount]
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,semiFamiliesC3SquareCard]
  change 9*Nat.card (ZMod 2)=18 ∧ _
  rw [Nat.card_zmod]
  decide

private def semiFamiliesD9OrderDisplay : DihedralGroup 9 → ℕ
  | r i => if i=0 then 1 else if i=3 ∨ i=6 then 3 else 9
  | sr _ => 2

private theorem semiFamiliesD9Orders (g : DihedralGroup 9) :
    orderOf g=semiFamiliesD9OrderDisplay g := by
  rcases g with i|i
  · rw [orderOf_r]
    decide +revert
  · exact orderOf_sr i

private theorem semiFamiliesD9OrderCount (n : ℕ) :
    Nat.card {g : DihedralGroup 9 // orderOf g=n} =
      Fintype.card {g : DihedralGroup 9 // semiFamiliesD9OrderDisplay g=n} :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun g => by rw [semiFamiliesD9Orders]))).trans Nat.card_eq_fintype_card

theorem semiFamiliesEx08D9Orders :
    Nat.card (DihedralGroup 9)=18 ∧
    Nat.card {g : DihedralGroup 9 // orderOf g=1}=1 ∧
    Nat.card {g : DihedralGroup 9 // orderOf g=2}=9 ∧
    Nat.card {g : DihedralGroup 9 // orderOf g=3}=2 ∧
    Nat.card {g : DihedralGroup 9 // orderOf g=9}=6 := by
  simp only [semiFamiliesD9OrderCount,DihedralGroup.nat_card]
  decide

theorem semiFamiliesEx08D9Classes :
    Subgroup.center (DihedralGroup 9)=⊥ ∧
    (∀ i : ZMod 9, (conjugatesOf (r i)).ncard=if i=0 then 1 else 2) ∧
    (∀ i : ZMod 9, (conjugatesOf (sr i)).ncard=9) := by
  refine ⟨semiFamiliesEx04OddCentre (by decide) (by decide),fun i => ?_,
    semiFamiliesEx04OddReflectionSize (by decide)⟩
  grind [semiFamiliesEx04RotationClassSize,ZMod.add_self_eq_zero_iff_eq_zero (by decide : Odd 9)]

theorem semiFamiliesEx08NotIso : ¬Nonempty (DihedralGroup 9 ≃* FamilyDihC3Square) := by
  rintro ⟨e⟩
  have impossible : ¬∃ g : FamilyDihC3Square, orderOf g=9 := by
    rintro ⟨g,hg⟩
    rw [semiFamiliesDihC3SquareOrder] at hg
    unfold semiFamiliesDihC3SquareOrderDisplay at hg
    split_ifs at hg <;> omega
  exact impossible ⟨e (r 1),(e.orderOf_eq _).trans orderOf_r_one⟩

end FamiliesOrderEighteenExercise

end

section

section FamiliesAffineSubgroupsExercise

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

private def semiFamiliesAffineSubgroup {F : Type*} [Field F] (K : Subgroup Fˣ) :
    Subgroup (SemiNamedAffine F) :=
  K.comap SemidirectProduct.rightHom

private def semiFamiliesAffineSubgroupPairs {F : Type*} [Field F] (K : Subgroup Fˣ) :
    semiFamiliesAffineSubgroup K ≃ F × K :=
  { toFun := fun g => (g.val.left.toAdd,⟨g.val.right,g.property⟩)
    invFun := fun p => ⟨semiNamedAffinePair F p.1 p.2,p.2.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl }

private theorem semiFamiliesAffineSubgroupCard {F : Type*} [Field F] (K : Subgroup Fˣ) :
    Nat.card (semiFamiliesAffineSubgroup K)=Nat.card F*Nat.card K :=
  (Nat.card_congr (semiFamiliesAffineSubgroupPairs K)).trans (Nat.card_prod _ _)

private theorem semiFamiliesAffineDoesNotCommute {F : Type*} [Field F] (a : Fˣ)
    (ne : a≠1) :
    semiNamedAffinePair F 0 a * semiNamedAffinePair F 1 1 ≠
      semiNamedAffinePair F 1 1 * semiNamedAffinePair F 0 a := by
  rw [semiNamedAffinePair_mul,semiNamedAffinePair_mul,zero_add,mul_one,mul_zero,add_zero,one_mul,mul_one]
  intro eq
  exact ne (Units.ext (congrArg (fun x : SemiNamedAffine F => x.left.toAdd) eq))

private theorem semiFamiliesAffineSubgroupNoncommutative {F : Type*} [Field F]
    (K : Subgroup Fˣ) (a : Fˣ) (ha : a∈K) (ne : a≠1) :
    ¬IsMulCommutative (semiFamiliesAffineSubgroup K) := by
  intro h
  let l : semiFamiliesAffineSubgroup K := ⟨semiNamedAffinePair F 0 a,ha⟩
  let r : semiFamiliesAffineSubgroup K := ⟨semiNamedAffinePair F 1 1,K.one_mem⟩
  exact semiFamiliesAffineDoesNotCommute a ne (congrArg Subtype.val (h.is_comm.comm l r))

private def semiFamiliesSignedSlopes (F : Type*) [Field F] : Subgroup Fˣ :=
  (semiNamedCyclicPowers 2 (-1 : Fˣ) (by simp)).range

private theorem semiFamiliesSignedSlopesExact {F : Type*} [Field F] (a : Fˣ) :
    a∈semiFamiliesSignedSlopes F ↔ a=1 ∨ a= -1 := by
  constructor
  · rintro ⟨j,rfl⟩
    rcases familySignTwoElements j with rfl|rfl
    · left
      exact map_one _
    · right
      change (-1 : Fˣ)^1= -1
      rw [pow_one]
  · rintro (rfl|rfl)
    · exact Subgroup.one_mem _
    · exact ⟨familyReflectionSign,pow_one _⟩

private theorem semiFamiliesSignedSlopesCard {F : Type*} [Field F] (ne : (1 : F)≠-1) :
    Nat.card (semiFamiliesSignedSlopes F)=2 := by
  let f := semiNamedCyclicPowers 2 (-1 : Fˣ) (by simp)
  have fSign : f familyReflectionSign= -1 := by change (-1 : Fˣ)^1= -1; rw [pow_one]
  have injective : Function.Injective f := by
    intro x y he
    rcases familySignTwoElements x with rfl|rfl <;> rcases familySignTwoElements y with rfl|rfl
    · rfl
    · rw [map_one,fSign] at he
      exact (ne (congrArg Units.val he)).elim
    · rw [map_one,fSign] at he
      exact (ne (congrArg Units.val he.symm)).elim
    · rfl
  exact (Nat.card_congr (MonoidHom.ofInjective injective).toEquiv.symm).trans (Nat.card_zmod 2)

private theorem semiFamiliesSignedAffineRange {F : Type*} [Field F] :
    (semiNamedSignedToAffine F).range=semiFamiliesAffineSubgroup (semiFamiliesSignedSlopes F) := by
  ext g
  rcases g with ⟨b,a⟩
  constructor
  · rintro ⟨⟨t,j⟩,h⟩
    exact ⟨j,congrArg SemidirectProduct.right h⟩
  · rintro ⟨j,h⟩
    exact ⟨⟨b,j⟩,SemidirectProduct.ext rfl h⟩

theorem semiFamiliesEx09OddPrime (p : ℕ) [Fact (Nat.Prime p)] (odd : Odd p) :
    Nat.card (SemiNamedAffine (ZMod p))=p*(p-1) ∧
    Nat.card (semiFamiliesAffineSubgroup (semiFamiliesSignedSlopes (ZMod p)))=2*p ∧
    ¬IsMulCommutative (semiFamiliesAffineSubgroup (semiFamiliesSignedSlopes (ZMod p))) ∧
    ¬IsMulCommutative (SemiNamedAffine (ZMod p)) ∧
    Nonempty (DihedralGroup p ≃* semiFamiliesAffineSubgroup (semiFamiliesSignedSlopes (ZMod p))) := by
  have two : p≠2 := fun h => (by decide : ¬Odd 2) (h ▸ odd)
  have ne : (1 : ZMod p)≠-1 := by
    intro eq
    have zero : (2 : ZMod p)=0 := by linear_combination eq
    have dvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp zero
    exact (Fact.out : Nat.Prime p).not_dvd_one
      (by have bound := Nat.le_of_dvd Nat.zero_lt_two dvd
          have prime := (Fact.out : Nat.Prime p).two_le
          omega)
  have neUnit : (-1 : (ZMod p)ˣ)≠1 := fun e => ne (congrArg Units.val e.symm)
  refine ⟨by rw [familyAffineGroupCard,Nat.card_zmod],?_,?_,?_,?_⟩
  · rw [semiFamiliesAffineSubgroupCard,Nat.card_zmod,semiFamiliesSignedSlopesCard ne,mul_comm]
  · exact semiFamiliesAffineSubgroupNoncommutative _ (-1)
      ((semiFamiliesSignedSlopesExact _).mpr (.inr rfl)) neUnit
  · intro h
    exact semiFamiliesAffineDoesNotCommute _ neUnit (h.is_comm.comm _ _)
  · let f := semiNamedSignedToAffine (ZMod p)
    have inj : Function.Injective f := fun _ _ h => semiNamedSignedToPerm_injective _ ne
      (congrArg (semiNamedToAffinePerm (ZMod p)) h)
    let e := (semiNamedMathlibDihedralIso p).symm.trans (MonoidHom.ofInjective inj)
    exact ⟨e.trans (MulEquiv.subgroupCongr semiFamiliesSignedAffineRange)⟩

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def semiFamiliesOrderThreeSlopes : Subgroup (ZMod 7)ˣ :=
  (semiNamedCyclicPowers 3 semiFamiliesSevenTwo (by decide)).range

private theorem semiFamiliesOrderThreeSlopeList (a : (ZMod 7)ˣ) :
    a∈semiFamiliesOrderThreeSlopes ↔ a=1 ∨ a=semiFamiliesSevenTwo ∨ a=semiFamiliesSevenFour := by
  change (∃ j : SemiNamedC 3, semiFamiliesSevenTwo^j.toAdd.val=a) ↔ _
  decide +revert

theorem semiFamiliesEx09OrderTwentyOne :
    Nat.card (semiFamiliesAffineSubgroup semiFamiliesOrderThreeSlopes)=21 ∧
    ¬IsMulCommutative (semiFamiliesAffineSubgroup semiFamiliesOrderThreeSlopes) := by
  have slopes : Nat.card semiFamiliesOrderThreeSlopes=3 := by
    have h : (semiFamiliesOrderThreeSlopes : Set (ZMod 7)ˣ)=
        ({1,semiFamiliesSevenTwo,semiFamiliesSevenFour} : Finset (ZMod 7)ˣ) := by
      ext a
      rw [SetLike.mem_coe,semiFamiliesOrderThreeSlopeList]
      simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
    change Nat.card (semiFamiliesOrderThreeSlopes : Set (ZMod 7)ˣ)=3
    rw [h]
    exact (Nat.card_eq_finsetCard ({1,semiFamiliesSevenTwo,semiFamiliesSevenFour} : Finset (ZMod 7)ˣ)).trans
      (by decide)
  refine ⟨by rw [semiFamiliesAffineSubgroupCard,Nat.card_zmod,slopes],?_⟩
  exact semiFamiliesAffineSubgroupNoncommutative _ _
    ((semiFamiliesOrderThreeSlopeList _).mpr (.inr (.inl rfl))) (by decide)

theorem semiFamiliesEx09NoLargerAffineAbelian {F : Type*} [Field F]
    (given : ∃ a : F, a≠0 ∧ a≠1) : ¬IsMulCommutative (SemiNamedAffine F) := by
  rintro h
  obtain ⟨a,a0,a1⟩ := given
  let u := Units.mk0 a a0
  have u1 : u≠1 := fun e => a1 (congrArg Units.val e)
  exact semiFamiliesAffineDoesNotCommute u u1 (h.is_comm.comm _ _)

end FamiliesAffineSubgroupsExercise

end

section

section FamiliesAffineActionsExercise

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Homomorphisms.SimpleGroups
open scoped MatrixGroups

noncomputable def semiFamiliesEx10Three : SemiNamedAffineMaps (ZMod 3) ≃* Equiv.Perm (Fin 3) :=
  semiFamNamedF3AffineIso

noncomputable def semiFamiliesEx10Four :
    SemiNamedAffineMaps (GaloisField 2 2) ≃* alternatingGroup (Fin 4) :=
  semiFamNamedF4AsA4

private abbrev FamilyPlaneF2 := Fin 2 → ZMod 2
private abbrev FamilyAffinePlaneF2 := FamiliesAffineLinear (ZMod 2) FamilyPlaneF2

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem semiFamiliesPlaneF2Card : Nat.card FamilyPlaneF2=4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem semiFamiliesEx10F2LinearCard :
    Nat.card (FamilyPlaneF2 ≃ₗ[ZMod 2] FamilyPlaneF2)=6 := by
  let e := (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := ZMod 2)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (R := ZMod 2) (M := FamilyPlaneF2))
  rw [← Nat.card_congr e.toEquiv,Matrix.card_GL_field]
  decide

private theorem semiFamiliesEx10AffinePlaneCard : Nat.card FamilyAffinePlaneF2=24 := by
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
  change Nat.card FamilyPlaneF2 * Nat.card (FamilyPlaneF2 ≃ₗ[ZMod 2] FamilyPlaneF2)=24
  rw [semiFamiliesPlaneF2Card,semiFamiliesEx10F2LinearCard]

private noncomputable def semiFamiliesPlaneLabels : FamilyPlaneF2 ≃ Fin 4 :=
  (Fintype.equivOfCardEq (by decide : Fintype.card FamilyPlaneF2=Fintype.card (Fin 4))).setValue 0 3

private theorem semiFamiliesPlaneLabelsZero : semiFamiliesPlaneLabels 0=3 := by
  apply Equiv.setValue_eq

noncomputable def semiFamiliesEx10AGL2 : FamilyAffinePlaneF2 ≃* Equiv.Perm (Fin 4) := by
  let f := familyLinearAffinePermutationRepresentation (ZMod 2) FamilyPlaneF2
  have count : Nat.card FamilyAffinePlaneF2 = Nat.card (Equiv.Perm FamilyPlaneF2) := by
    rw [semiFamiliesEx10AffinePlaneCard,Nat.card_perm,semiFamiliesPlaneF2Card]
    decide
  classical
  let : Finite (FamilyPlaneF2 ≃ₗ[ZMod 2] FamilyPlaneF2) :=
    Finite.of_injective (fun g : FamilyPlaneF2 ≃ₗ[ZMod 2] FamilyPlaneF2 => g.toEquiv)
      (fun a b h => LinearEquiv.ext (fun x => Equiv.congr_fun h x))
  let : Fintype (FamilyPlaneF2 ≃ₗ[ZMod 2] FamilyPlaneF2) := Fintype.ofFinite _
  let : Fintype FamilyAffinePlaneF2 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  have fcount : Fintype.card FamilyAffinePlaneF2=Fintype.card (Equiv.Perm FamilyPlaneF2) := by
    simpa only [Nat.card_eq_fintype_card] using count
  exact (MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨familyLinearAffinePermRepresentationInjective _ _,fcount⟩)).trans
      semiFamiliesPlaneLabels.permCongrHom

private def semiFamiliesPlaneTranslations : Subgroup FamilyAffinePlaneF2 :=
  (SemidirectProduct.inl : Multiplicative FamilyPlaneF2 →* FamilyAffinePlaneF2).range

private theorem semiFamiliesPlaneKleinCriterion (p : Equiv.Perm (Fin 4)) :
    p∈simpleExamplesS4Klein ↔ p=1 ∨ (p^2=1 ∧ ∀ x, p x≠x) := by
  change p∈({1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,
    Equiv.swap 0 3*Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 4))) ↔ _
  decide +revert

theorem semiFamiliesEx10TranslationsGoToKlein :
    semiFamiliesPlaneTranslations.map semiFamiliesEx10AGL2.toMonoidHom=simpleExamplesS4Klein := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro p hp
    obtain ⟨f,⟨b,rfl⟩,rfl⟩ := hp
    apply (semiFamiliesPlaneKleinCriterion _).mpr
    by_cases zero : b.toAdd=0
    · have h : b=1 := zero
      rw [h,map_one,map_one]
      exact .inl rfl
    · right
      constructor
      · rw [← map_pow, ← map_pow]
        have square : b^2=1 := by
          rw [pow_two]
          change b.toAdd+b.toAdd=0
          ext i
          exact (by decide : ∀ c : ZMod 2, c+c=0) (b.toAdd i)
        rw [square,map_one,map_one]
      · intro i fixed
        change semiFamiliesPlaneLabels
          ((familyLinearAffinePermutationRepresentation (ZMod 2) FamilyPlaneF2 (SemidirectProduct.inl b))
            (semiFamiliesPlaneLabels.symm i))=i at fixed
        have h := semiFamiliesPlaneLabels.injective (fixed.trans (semiFamiliesPlaneLabels.apply_symm_apply i).symm)
        change (1 : FamilyPlaneF2 ≃ₗ[ZMod 2] FamilyPlaneF2) (semiFamiliesPlaneLabels.symm i)+b.toAdd =
          semiFamiliesPlaneLabels.symm i at h
        change semiFamiliesPlaneLabels.symm i+b.toAdd=semiFamiliesPlaneLabels.symm i at h
        exact zero (add_eq_left.mp h)
  · rw [internalSemiS4KleinSize]
    have h₁ := Nat.card_congr (MonoidHom.ofInjective
      (f := (SemidirectProduct.inl : Multiplicative FamilyPlaneF2 →* FamilyAffinePlaneF2))
      SemidirectProduct.inl_injective).toEquiv
    have h₂ := Nat.card_congr (semiFamiliesEx10AGL2.subgroupMap semiFamiliesPlaneTranslations).toEquiv
    exact (h₂.symm.trans (h₁.symm.trans semiFamiliesPlaneF2Card)).ge

theorem semiFamiliesEx10LinearPartIsPointStabiliser (f : FamilyAffinePlaneF2) :
    semiFamiliesEx10AGL2 f 3 = 3 ↔ f.left=1 := by
  rw [← semiFamiliesPlaneLabelsZero]
  change semiFamiliesPlaneLabels ((familyLinearAffinePermutationRepresentation (ZMod 2) FamilyPlaneF2 f)
    (semiFamiliesPlaneLabels.symm (semiFamiliesPlaneLabels 0)))=semiFamiliesPlaneLabels 0 ↔ _
  rw [Equiv.symm_apply_apply,semiFamiliesPlaneLabels.injective.eq_iff]
  exact familyLinearAffineFixedZero _ _ _

end FamiliesAffineActionsExercise

end

section

section FamiliesPlaneExerciseCore

private abbrev FamilyPlane := EuclideanSpace ℝ (Fin 2)
private def familyPlanePoint (x y : ℝ) : FamilyPlane := WithLp.toLp 2 ![x,y]

@[simp] private theorem familyPlanePointZero (x y : ℝ) : familyPlanePoint x y 0=x := rfl
@[simp] private theorem familyPlanePointOne (x y : ℝ) : familyPlanePoint x y 1=y := rfl

private theorem familyPlanePointCoefficients (v : FamilyPlane) : familyPlanePoint (v 0) (v 1)=v := by
  ext i
  fin_cases i <;> rfl

private theorem familyPlaneDistances (x y X Y : ℝ) :
    dist (familyPlanePoint x y) (familyPlanePoint X Y)^2=(x-X)^2+(y-Y)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem familyPlaneDistanceSquare (x y : FamilyPlane) :
    dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2 := by
  conv_lhs => rw [← familyPlanePointCoefficients x,← familyPlanePointCoefficients y]
  exact familyPlaneDistances _ _ _ _

private def familyPlaneSymmetries (S : Set FamilyPlane) : Subgroup (Equiv.Perm FamilyPlane) where
  carrier := {f | Isometry f ∧ ∀ x, f x∈S ↔ x∈S}
  one_mem' := ⟨Isometry.of_dist_eq (fun _ _ => rfl),fun _ => Iff.rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨hf.1.comp hg.1,fun x => (hf.2 (g x)).trans (hg.2 x)⟩
  inv_mem' {f} hf := by
    refine ⟨Isometry.of_dist_eq (fun x y => ?_), fun x => ?_⟩
    · convert (hf.1.dist_eq (f.symm x) (f.symm y)).symm using 1
      rw [f.apply_symm_apply,f.apply_symm_apply]
    · change f.symm x∈S ↔ x∈S
      have h := (hf.2 (f.symm x)).symm
      simpa only [Equiv.apply_symm_apply] using h

private theorem familyPlaneSymmetryFacts (S : Set FamilyPlane) (f : familyPlaneSymmetries S) :
    Isometry f.val ∧ ∀ x, f.val x∈S ↔ x∈S := f.property

private theorem familyPlaneFixesCentroid {ι : Type*} [Fintype ι] [Nonempty ι]
    (points : ι → FamilyPlane) (injective : Function.Injective points)
    (centroid : ∑ i, points i=0) (f : familyPlaneSymmetries (Set.range points)) :
    f.val 0=0 := by
  classical
  let e := Equiv.ofInjective points injective
  let fp := f.val.subtypePerm (familyPlaneSymmetryFacts _ f).2
  let σ : Equiv.Perm ι := (e.trans fp).trans e.symm
  have action (i : ι) : f.val (points i)=points (σ i) := by
    have eq := congrArg Subtype.val (e.apply_symm_apply (fp (e i)))
    exact eq.symm
  obtain ⟨⟨A,b⟩,formula,-⟩ := familyIsometryUniqueAffine f.val (familyPlaneSymmetryFacts _ f).1
  have eq : ∑ i, f.val (points i)=0 := by
    simp_rw [action]
    rw [Equiv.sum_comp,centroid]
  have offsets : (Fintype.card ι : ℝ) • b=0 := by
    simp_rw [formula] at eq
    have eqMap : (∑ i, A (points i))=A (∑ i,points i) := (map_sum A.toLinearMap _ _).symm
    rw [Finset.sum_add_distrib,eqMap,centroid,map_zero,zero_add,
      Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ] at eq
    exact eq
  have b0 := (smul_eq_zero.mp offsets).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [formula,map_zero,b0,add_zero]

private theorem familyPlaneSimpleLinear {S : Set FamilyPlane} (f : familyPlaneSymmetries S) (zero : f.val 0=0) :
    ∃ A : FamilyPlane ≃ₗᵢ[ℝ] FamilyPlane, ∀ v, f.val v=A v := by
  obtain ⟨⟨A,b⟩,formula,-⟩ := familyIsometryUniqueAffine f.val (familyPlaneSymmetryFacts _ f).1
  have b0 := formula 0
  rw [zero,map_zero,zero_add] at b0
  exact ⟨A,fun v => by rw [formula,← b0,add_zero]⟩

private abbrev FamilySignPair := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private def familyPlaneSign (j : Multiplicative (ZMod 2)) : ℝ := if j=1 then 1 else -1

private theorem familyPlaneSignOne : familyPlaneSign 1=1 := by simp [familyPlaneSign]

private theorem familyPlaneSignOther : familyPlaneSign (Multiplicative.ofAdd 1)= -1 := by
  show (if (Multiplicative.ofAdd (1 : ZMod 2))=1 then (1:ℝ) else -1)= -1
  have ne : (Multiplicative.ofAdd (1 : ZMod 2))≠1 := by decide
  simp [ne]

private theorem familyPlaneSignTwo (j : Multiplicative (ZMod 2)) :
    j=1 ∨ j=Multiplicative.ofAdd 1 := (by decide : ∀ j : Multiplicative (ZMod 2), j=1 ∨ j=Multiplicative.ofAdd 1) j

private theorem familyPlaneSignSquare (j : Multiplicative (ZMod 2)) : familyPlaneSign j^2=1 := by
  rcases familyPlaneSignTwo j with rfl|rfl
  · rw [familyPlaneSignOne]; ring
  · rw [familyPlaneSignOther]; ring

private theorem familyPlaneSignInjective : Function.Injective familyPlaneSign := by
  intro j k eq
  rcases familyPlaneSignTwo j with rfl|rfl <;> rcases familyPlaneSignTwo k with rfl|rfl
  · rfl
  · rw [familyPlaneSignOne,familyPlaneSignOther] at eq
    linarith
  · rw [familyPlaneSignOne,familyPlaneSignOther] at eq
    linarith
  · rfl

private theorem familyPlaneSignMul (j k : Multiplicative (ZMod 2)) :
    familyPlaneSign (j*k)=familyPlaneSign j*familyPlaneSign k := by
  rcases familyPlaneSignTwo j with rfl|rfl
  · rw [one_mul,familyPlaneSignOne,one_mul]
  · rcases familyPlaneSignTwo k with rfl|rfl
    · rw [mul_one,familyPlaneSignOne,mul_one]
    · rw [show (Multiplicative.ofAdd (1 : ZMod 2))*(Multiplicative.ofAdd 1)=1 by decide,
        familyPlaneSignOne,familyPlaneSignOther]
      ring

private def familyPlaneSignPoint (k : FamilySignPair) (z : FamilyPlane) : FamilyPlane :=
  familyPlanePoint (familyPlaneSign k.1*z 0) (familyPlaneSign k.2*z 1)

private theorem familyPlaneSignPointApply (k : FamilySignPair) (x y : ℝ) :
    familyPlaneSignPoint k (familyPlanePoint x y)=
      familyPlanePoint (familyPlaneSign k.1*x) (familyPlaneSign k.2*y) := rfl

private theorem familyPlaneSignTwice (k : FamilySignPair) (v : FamilyPlane) :
    familyPlaneSignPoint k (familyPlaneSignPoint k v)=v := by
  unfold familyPlaneSignPoint
  simp only [familyPlanePointZero,familyPlanePointOne,← mul_assoc,← pow_two,familyPlaneSignSquare,one_mul,
    familyPlanePointCoefficients]

private def familyPlaneSignPerm (k : FamilySignPair) : Equiv.Perm FamilyPlane where
  toFun := familyPlaneSignPoint k
  invFun := familyPlaneSignPoint k
  left_inv := familyPlaneSignTwice k
  right_inv := familyPlaneSignTwice k

private theorem familyPlaneSignIsometry (k : FamilySignPair) : Isometry (familyPlaneSignPerm k) := by
  apply Isometry.of_dist_eq
  intro x y
  have sq : dist (familyPlaneSignPerm k x) (familyPlaneSignPerm k y)^2=dist x y^2 := by
    rw [familyPlaneDistanceSquare,familyPlaneDistanceSquare]
    change (familyPlaneSign k.1*x 0-familyPlaneSign k.1*y 0)^2+
      (familyPlaneSign k.2*x 1-familyPlaneSign k.2*y 1)^2=_
    simp only [← mul_sub,mul_pow,familyPlaneSignSquare,one_mul]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp sq

private theorem familyPlaneSignPointLinear (k : FamilySignPair) (c d : ℝ) (u v : FamilyPlane) :
    familyPlaneSignPoint k (c • u + d • v)=c • familyPlaneSignPoint k u+d • familyPlaneSignPoint k v := by
  ext i
  fin_cases i
  · change familyPlaneSign k.1*(c*u 0+d*v 0)=c*(familyPlaneSign k.1*u 0)+d*(familyPlaneSign k.1*v 0)
    ring
  · change familyPlaneSign k.2*(c*u 1+d*v 1)=c*(familyPlaneSign k.2*u 1)+d*(familyPlaneSign k.2*v 1)
    ring

private theorem familyPlaneLinearMapsAgree {S : Set FamilyPlane} (f : familyPlaneSymmetries S)
    (zero : f.val 0=0) (k : FamilySignPair) (u v : FamilyPlane)
    (spans : ∀ x : FamilyPlane, ∃ a b : ℝ, a • u+b • v=x)
    (hu : f.val u=familyPlaneSignPerm k u) (hv : f.val v=familyPlaneSignPerm k v) :
    f.val=familyPlaneSignPerm k := by
  obtain ⟨A,linear⟩ := familyPlaneSimpleLinear f zero
  apply Equiv.ext
  intro x
  obtain ⟨a,b,rfl⟩ := spans x
  rw [linear,map_add,map_smul,map_smul,← linear u,← linear v,hu,hv]
  exact (familyPlaneSignPointLinear k a b u v).symm

private theorem familyPlaneRestrictSigns (S : Set FamilyPlane)
    (preserves : ∀ k x, x∈S → familyPlaneSignPerm k x∈S)
    (exhausts : ∀ f : familyPlaneSymmetries S, ∃ k, f.val=familyPlaneSignPerm k) :
    Nonempty (FamilySignPair ≃* familyPlaneSymmetries S) := by
  let f : FamilySignPair →* familyPlaneSymmetries S :=
    { toFun := fun k => ⟨familyPlaneSignPerm k,familyPlaneSignIsometry k,by
        intro x
        refine ⟨fun h => ?_,preserves _ _⟩
        exact familyPlaneSignTwice k x ▸ preserves k _ h⟩
      map_one' := by
        apply Subtype.ext
        ext x i
        fin_cases i
        · change familyPlaneSign 1*x 0=x 0
          rw [familyPlaneSignOne,one_mul]
        · change familyPlaneSign 1*x 1=x 1
          rw [familyPlaneSignOne,one_mul]
      map_mul' := fun k l => by
        apply Subtype.ext
        ext x i
        fin_cases i <;>
          change familyPlaneSign (_*_) * _ = familyPlaneSign _ * (familyPlaneSign _ * _) <;>
          rw [familyPlaneSignMul,mul_assoc] }
  have inj : Function.Injective f := by
    intro k l h
    have eq := congrArg (fun g : familyPlaneSymmetries S => g.val (familyPlanePoint 1 1)) h
    apply Prod.ext
    · apply familyPlaneSignInjective
      have at0 := congrArg (fun z : FamilyPlane => z 0) eq
      change familyPlaneSign k.1 * 1=familyPlaneSign l.1 * 1 at at0
      simpa only [mul_one] using at0
    · apply familyPlaneSignInjective
      have at1 := congrArg (fun z : FamilyPlane => z 1) eq
      change familyPlaneSign k.2 * 1=familyPlaneSign l.2 * 1 at at1
      simpa only [mul_one] using at1
  exact ⟨MulEquiv.ofBijective f ⟨inj,fun g => by
    obtain ⟨k,h⟩ := exhausts g
    exact ⟨k,Subtype.ext h.symm⟩⟩⟩

end FamiliesPlaneExerciseCore

end

section

section FamiliesPlaneCornersExercise

private def semiFamiliesRectanglePoints (p q : ℝ) : Fin 4 → FamilyPlane :=
  ![familyPlanePoint p q,familyPlanePoint p (-q),
    familyPlanePoint (-p) q,familyPlanePoint (-p) (-q)]

private def semiFamiliesRhombusPoints (p q : ℝ) : Fin 4 → FamilyPlane :=
  ![familyPlanePoint p 0,familyPlanePoint (-p) 0,familyPlanePoint 0 q,familyPlanePoint 0 (-q)]

private theorem semiFamiliesRectangleInjective (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    Function.Injective (semiFamiliesRectanglePoints p q) := by
  intro i j eq
  have x := congrArg (fun z : FamilyPlane => z 0) eq
  have y := congrArg (fun z : FamilyPlane => z 1) eq
  fin_cases i <;> fin_cases j <;> first | rfl | (
    simp [semiFamiliesRectanglePoints] at x y
    exfalso
    linarith)

private theorem semiFamiliesRhombusInjective (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    Function.Injective (semiFamiliesRhombusPoints p q) := by
  intro i j eq
  have x := congrArg (fun z : FamilyPlane => z 0) eq
  have y := congrArg (fun z : FamilyPlane => z 1) eq
  fin_cases i <;> fin_cases j <;> first | rfl | (
    simp [semiFamiliesRhombusPoints] at x y
    exfalso
    linarith)

private theorem semiFamiliesRectangleCentroid (p q : ℝ) : ∑ i, semiFamiliesRectanglePoints p q i=0 := by
  rw [Fin.sum_univ_four]
  ext i
  fin_cases i
  · change p+p+ -p+ -p=0
    ring
  · change q+ -q+q+ -q=0
    ring

private theorem semiFamiliesRhombusCentroid (p q : ℝ) : ∑ i, semiFamiliesRhombusPoints p q i=0 := by
  rw [Fin.sum_univ_four]
  ext i
  fin_cases i
  · change p+ -p+0+0=0
    ring
  · change (0 : ℝ)+0+q+ -q=0
    ring

private def semiFamiliesRectanglePartner : Fin 4 → Fin 4 := ![1,0,3,2]

private theorem semiFamiliesRectanglePartnerForced (p q : ℝ) (pq : q<p) (hq : 0<q) (i j : Fin 4) :
    dist (semiFamiliesRectanglePoints p q i) (semiFamiliesRectanglePoints p q j)^2=(2*q)^2 ↔
      j=semiFamiliesRectanglePartner i := by
  have hp : 0<p := hq.trans pq
  have pp := sq_pos_of_pos hp
  have qq := sq_pos_of_pos hq
  have large := mul_pos (sub_pos.mpr pq) (add_pos hp hq)
  fin_cases i <;> fin_cases j <;>
    simp [semiFamiliesRectanglePoints,familyPlaneDistances,semiFamiliesRectanglePartner] <;> nlinarith

private theorem semiFamiliesRhombusLongAxis (p q : ℝ) (pq : q<p) (hq : 0<q) (i j : Fin 4) :
    dist (semiFamiliesRhombusPoints p q i) (semiFamiliesRhombusPoints p q j)^2=(2*p)^2 ↔
      (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
  have hp : 0<p := hq.trans pq
  have pp := sq_pos_of_pos hp
  have qq := sq_pos_of_pos hq
  have large := mul_pos (sub_pos.mpr pq) (add_pos hp hq)
  fin_cases i <;> fin_cases j <;>
    simp [semiFamiliesRhombusPoints,familyPlaneDistances] <;> nlinarith

private def semiFamiliesRectangleSigns : Fin 4 → FamilySignPair :=
  let n := Multiplicative.ofAdd (1 : ZMod 2)
  ![(1,1),(1,n),(n,1),(n,n)]

private theorem semiFamiliesRectangleSignsValues (p q : ℝ) (i : Fin 4) :
    semiFamiliesRectanglePoints p q i =
        familyPlaneSignPerm (semiFamiliesRectangleSigns i) (semiFamiliesRectanglePoints p q 0) ∧
    semiFamiliesRectanglePoints p q (semiFamiliesRectanglePartner i) =
        familyPlaneSignPerm (semiFamiliesRectangleSigns i) (semiFamiliesRectanglePoints p q 1) := by
  fin_cases i <;>
    simp [semiFamiliesRectanglePoints,semiFamiliesRectanglePartner,semiFamiliesRectangleSigns,
      familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]

private theorem semiFamiliesRectangleSpan (p q : ℝ) (hp : 0<p) (hq : 0<q) (x : FamilyPlane) :
    ∃ a b : ℝ, a • semiFamiliesRectanglePoints p q 0+b • semiFamiliesRectanglePoints p q 1=x := by
  refine ⟨(x 0 / p+x 1 / q)/2,(x 0 / p-x 1 / q)/2,?_⟩
  ext i
  fin_cases i
  · change (x 0 / p+x 1 / q)/2*p+(x 0 / p-x 1 / q)/2*p=x 0
    field_simp
    ring
  · change (x 0 / p+x 1 / q)/2*q+(x 0 / p-x 1 / q)/2*(-q)=x 1
    field_simp
    ring

private theorem semiFamiliesRhombusSpan (p q : ℝ) (hp : 0<p) (hq : 0<q) (x : FamilyPlane) :
    ∃ a b : ℝ, a • semiFamiliesRhombusPoints p q 0+b • semiFamiliesRhombusPoints p q 2=x := by
  refine ⟨x 0 / p,x 1 / q,?_⟩
  ext i
  fin_cases i
  · change (x 0 / p)*p+(x 1 / q)*0=x 0
    rw [mul_zero,add_zero,div_mul_cancel₀ _ (ne_of_gt hp)]
  · change (x 0 / p)*0+(x 1 / q)*q=x 1
    rw [mul_zero,zero_add,div_mul_cancel₀ _ (ne_of_gt hq)]

private theorem semiFamiliesRectangleSignsPreserve (p q : ℝ) (k : FamilySignPair) (z : FamilyPlane)
    (belongs : z ∈ Set.range (semiFamiliesRectanglePoints p q)) :
    familyPlaneSignPerm k z ∈ Set.range (semiFamiliesRectanglePoints p q) := by
  obtain ⟨i,rfl⟩ := belongs
  obtain ⟨a,b⟩ := k
  rcases familyPlaneSignTwo a with rfl|rfl <;> rcases familyPlaneSignTwo b with rfl|rfl <;>
    fin_cases i <;> first |
      (refine ⟨(0 : Fin 4),?_⟩; simp [semiFamiliesRectanglePoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]; done) |
      (refine ⟨(1 : Fin 4),?_⟩; simp [semiFamiliesRectanglePoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]; done) |
      (refine ⟨(2 : Fin 4),?_⟩; simp [semiFamiliesRectanglePoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]; done) |
      (refine ⟨(3 : Fin 4),?_⟩; simp [semiFamiliesRectanglePoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther])

private theorem semiFamiliesRhombusSignsPreserve (p q : ℝ) (k : FamilySignPair) (z : FamilyPlane)
    (belongs : z ∈ Set.range (semiFamiliesRhombusPoints p q)) :
    familyPlaneSignPerm k z ∈ Set.range (semiFamiliesRhombusPoints p q) := by
  obtain ⟨i,rfl⟩ := belongs
  obtain ⟨a,b⟩ := k
  rcases familyPlaneSignTwo a with rfl|rfl <;> rcases familyPlaneSignTwo b with rfl|rfl <;>
    fin_cases i <;> first |
      (refine ⟨(0 : Fin 4),?_⟩; simp [semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]; done) |
      (refine ⟨(1 : Fin 4),?_⟩; simp [semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]; done) |
      (refine ⟨(2 : Fin 4),?_⟩; simp [semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther]; done) |
      (refine ⟨(3 : Fin 4),?_⟩; simp [semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther])

theorem semiFamiliesEx03Rectangle (p q : ℝ) (pq : q<p) (hq : 0<q) :
    Nonempty (FamilySignPair ≃* familyPlaneSymmetries (Set.range (semiFamiliesRectanglePoints p q))) := by
  apply familyPlaneRestrictSigns _ (semiFamiliesRectangleSignsPreserve p q)
  intro f
  let c := semiFamiliesRectanglePoints p q
  have facts := familyPlaneSymmetryFacts _ f
  have hp := hq.trans pq
  have fixes := familyPlaneFixesCentroid c (semiFamiliesRectangleInjective _ _ hp hq)
    (semiFamiliesRectangleCentroid p q) f
  obtain ⟨i,hi⟩ : f.val (c 0)∈Set.range c := (facts.2 _).mpr ⟨0,rfl⟩
  obtain ⟨j,hj⟩ : f.val (c 1)∈Set.range c := (facts.2 _).mpr ⟨1,rfl⟩
  have jPartner : j=semiFamiliesRectanglePartner i := by
    apply (semiFamiliesRectanglePartnerForced p q pq hq i j).mp
    change dist (c i) (c j)^2=(2*q)^2
    rw [hi,hj,facts.1.dist_eq]
    exact (semiFamiliesRectanglePartnerForced p q pq hq 0 1).mpr rfl
  subst j
  let k := semiFamiliesRectangleSigns i
  have values := semiFamiliesRectangleSignsValues p q i
  exact ⟨k,familyPlaneLinearMapsAgree f fixes k (c 0) (c 1)
    (semiFamiliesRectangleSpan _ _ hp hq) (hi.symm.trans values.1) (hj.symm.trans values.2)⟩

theorem semiFamiliesEx03Rhombus (p q : ℝ) (pq : q<p) (hq : 0<q) :
    Nonempty (FamilySignPair ≃* familyPlaneSymmetries (Set.range (semiFamiliesRhombusPoints p q))) := by
  apply familyPlaneRestrictSigns _ (semiFamiliesRhombusSignsPreserve p q)
  intro f
  let c := semiFamiliesRhombusPoints p q
  have facts := familyPlaneSymmetryFacts _ f
  have hp := hq.trans pq
  have fixes := familyPlaneFixesCentroid c (semiFamiliesRhombusInjective _ _ hp hq)
    (semiFamiliesRhombusCentroid p q) f
  obtain ⟨i,hi⟩ : f.val (c 0)∈Set.range c := (facts.2 _).mpr ⟨0,rfl⟩
  obtain ⟨j,hj⟩ : f.val (c 1)∈Set.range c := (facts.2 _).mpr ⟨1,rfl⟩
  obtain ⟨l,hl⟩ : f.val (c 2)∈Set.range c := (facts.2 _).mpr ⟨2,rfl⟩
  have axes : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
    apply (semiFamiliesRhombusLongAxis p q pq hq i j).mp
    change dist (c i) (c j)^2=(2*p)^2
    rw [hi,hj,facts.1.dist_eq]
    exact (semiFamiliesRhombusLongAxis p q pq hq 0 1).mpr (.inl ⟨rfl,rfl⟩)
  have different (u v : Fin 4) (ne : u≠v) : f.val (c u)≠f.val (c v) :=
    fun h => ne (semiFamiliesRhombusInjective _ _ hp hq (f.val.injective h))
  have li : l≠i := fun h => different 2 0 (by decide) (hl.symm.trans (h.symm ▸ hi))
  have lj : l≠j := fun h => different 2 1 (by decide) (hl.symm.trans (h.symm ▸ hj))
  have lVertical : l=2 ∨ l=3 := by
    have top : l≠0 ∧ l≠1 := by rcases axes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact ⟨li,lj⟩; exact ⟨lj,li⟩
    exact (by decide : ∀ l : Fin 4, l≠0 → l≠1 → l=2 ∨ l=3) l top.1 top.2
  obtain rfl|rfl : i=0 ∨ i=1 := axes.elim (fun h => .inl h.1) (fun h => .inr h.1)
  all_goals rcases lVertical with rfl|rfl
  · refine ⟨(1,1),familyPlaneLinearMapsAgree f fixes _ (c 0) (c 2) (semiFamiliesRhombusSpan _ _ hp hq) ?_ ?_⟩
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne] using hi.symm
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne] using hl.symm
  · refine ⟨(1,Multiplicative.ofAdd 1),familyPlaneLinearMapsAgree f fixes _ (c 0) (c 2) (semiFamiliesRhombusSpan _ _ hp hq) ?_ ?_⟩
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther] using hi.symm
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther] using hl.symm
  · refine ⟨(Multiplicative.ofAdd 1,1),familyPlaneLinearMapsAgree f fixes _ (c 0) (c 2) (semiFamiliesRhombusSpan _ _ hp hq) ?_ ?_⟩
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther] using hi.symm
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOne,familyPlaneSignOther] using hl.symm
  · refine ⟨(Multiplicative.ofAdd 1,Multiplicative.ofAdd 1),familyPlaneLinearMapsAgree f fixes _ (c 0) (c 2) (semiFamiliesRhombusSpan _ _ hp hq) ?_ ?_⟩
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOther] using hi.symm
    · simpa [c,semiFamiliesRhombusPoints,familyPlaneSignPerm,familyPlaneSignPoint,familyPlaneSignOther] using hl.symm

end FamiliesPlaneCornersExercise

end

section

section FamiliesColoredHexagonExercise

open DihedralGroup
open Arche.Lessons.Products.InternalSemidirectProducts

private def semiFamiliesHexagonColor : ZMod 6 → ZMod 2 :=
  ZMod.castHom (by decide : 2∣6) (ZMod 2)

theorem semiFamiliesEx03ColoredHexagonCriterion (g : DihedralGroup 6) :
    (∀ x, semiFamiliesHexagonColor (familyDihVertexAction 6 g x)=semiFamiliesHexagonColor x) ↔
      g∈internalSemidirectEx08EvenSubgroup 3 := by
  rcases g with i|i
  · rw [(internalSemidirectEx08EvenSubgroupCoordinates 3 i).1]
    change (∀ x, semiFamiliesHexagonColor ((1 : ZMod 6)*x+i)=semiFamiliesHexagonColor x) ↔ _
    decide +revert
  · rw [(internalSemidirectEx08EvenSubgroupCoordinates 3 i).2]
    change (∀ x, semiFamiliesHexagonColor ((-1 : ZMod 6)*x+(-i))=semiFamiliesHexagonColor x) ↔ _
    decide +revert

theorem semiFamiliesEx03ColorVerticesAreDihedralThree :
    Nonempty (DihedralGroup 3 ≃* internalSemidirectEx08EvenSubgroup 3) ∧
    Nat.card (internalSemidirectEx08EvenSubgroup 3)=6 := by
  obtain ⟨e⟩ := (internalSemidirectEx08EvenSubgroupComplements 3 (by decide)).2.1
  exact ⟨⟨e⟩,(Nat.card_congr e.symm.toEquiv).trans DihedralGroup.nat_card⟩

end FamiliesColoredHexagonExercise

end

section

section FamiliesLineLatticeExercise

open Arche.Lessons.Products.SemidirectProducts

private def semiFamiliesIntegerLine : Set FamilyPlane :=
  Set.range (fun n : ℤ => familyPlanePoint (n : ℝ) 0)

private abbrev FamilyLineParams := SemiNamedDihedral ℤ × Multiplicative (ZMod 2)

private def semiFamiliesLineSigns (a : FamilyLineParams) : FamilySignPair := (a.1.right,a.2)
private def semiFamiliesLineOffset (a : FamilyLineParams) : FamilyPlane :=
  familyPlanePoint (a.1.left.toAdd : ℝ) 0

private def semiFamiliesLineMotion (a : FamilyLineParams) : Equiv.Perm FamilyPlane where
  toFun x := familyPlaneSignPoint (semiFamiliesLineSigns a) x+semiFamiliesLineOffset a
  invFun x := familyPlaneSignPoint (semiFamiliesLineSigns a) (x-semiFamiliesLineOffset a)
  left_inv x := by
    change familyPlaneSignPoint (semiFamiliesLineSigns a)
      (familyPlaneSignPoint (semiFamiliesLineSigns a) x+semiFamiliesLineOffset a-semiFamiliesLineOffset a)=x
    rw [add_sub_cancel_right,familyPlaneSignTwice]
  right_inv x := by
    change familyPlaneSignPoint (semiFamiliesLineSigns a)
      (familyPlaneSignPoint (semiFamiliesLineSigns a) (x-semiFamiliesLineOffset a))+semiFamiliesLineOffset a=x
    rw [familyPlaneSignTwice,sub_add_cancel]

private theorem semiFamiliesLineMotionMem (a : FamilyLineParams) :
    semiFamiliesLineMotion a∈familyPlaneSymmetries semiFamiliesIntegerLine := by
  refine ⟨?_,?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    change dist (familyPlaneSignPoint _ x + _) (familyPlaneSignPoint _ y + _)=dist x y
    rw [dist_add_right]
    exact (familyPlaneSignIsometry (semiFamiliesLineSigns a)).dist_eq x y
  · intro x
    constructor
    · rintro ⟨n,h⟩
      rcases familyPlaneSignTwo a.1.right with hs|hs
      · refine ⟨n-a.1.left.toAdd,?_⟩
        ext i
        have h0 := congrArg (fun z : FamilyPlane => z 0) h
        have h1 := congrArg (fun z : FamilyPlane => z 1) h
        change (n : ℝ)=familyPlaneSign a.1.right*x 0+(a.1.left.toAdd : ℝ) at h0
        change (0 : ℝ)=familyPlaneSign a.2*x 1+0 at h1
        rw [hs,familyPlaneSignOne,one_mul] at h0
        have hy : x 1=0 := by
          have hsq := familyPlaneSignSquare a.2
          have nonzero : familyPlaneSign a.2≠0 := by intro z; rw [z] at hsq; norm_num at hsq
          exact (mul_eq_zero.mp (by simpa only [add_zero] using h1.symm)).resolve_left nonzero
        fin_cases i
        · change ((n-a.1.left.toAdd : ℤ):ℝ)=x 0
          push_cast
          linarith
        · exact hy.symm
      · refine ⟨a.1.left.toAdd-n,?_⟩
        ext i
        have h0 := congrArg (fun z : FamilyPlane => z 0) h
        have h1 := congrArg (fun z : FamilyPlane => z 1) h
        change (n : ℝ)=familyPlaneSign a.1.right*x 0+(a.1.left.toAdd : ℝ) at h0
        change (0 : ℝ)=familyPlaneSign a.2*x 1+0 at h1
        rw [hs,familyPlaneSignOther,neg_one_mul] at h0
        have hy : x 1=0 := by
          have hsq := familyPlaneSignSquare a.2
          have nonzero : familyPlaneSign a.2≠0 := by intro z; rw [z] at hsq; norm_num at hsq
          exact (mul_eq_zero.mp (by simpa only [add_zero] using h1.symm)).resolve_left nonzero
        fin_cases i
        · change ((a.1.left.toAdd-n : ℤ):ℝ)=x 0
          push_cast
          linarith
        · exact hy.symm
    · rintro ⟨n,rfl⟩
      rcases familyPlaneSignTwo a.1.right with hs|hs
      · refine ⟨n+a.1.left.toAdd,?_⟩
        ext i
        fin_cases i
        · change ((n+a.1.left.toAdd : ℤ):ℝ)=familyPlaneSign a.1.right*(n : ℝ)+(a.1.left.toAdd : ℝ)
          rw [hs,familyPlaneSignOne,one_mul,Int.cast_add]
        · change (0 : ℝ)=familyPlaneSign a.2*0+0
          rw [mul_zero,add_zero]
      · refine ⟨-n+a.1.left.toAdd,?_⟩
        ext i
        fin_cases i
        · change ((-n+a.1.left.toAdd : ℤ):ℝ)=familyPlaneSign a.1.right*(n : ℝ)+(a.1.left.toAdd : ℝ)
          rw [hs,familyPlaneSignOther,neg_one_mul,Int.cast_add,Int.cast_neg]
        · change (0 : ℝ)=familyPlaneSign a.2*0+0
          rw [mul_zero,add_zero]

private theorem semiFamiliesLineAxisSign (x : ℝ) (h : x^2=1) :
    ∃ j : Multiplicative (ZMod 2), x=familyPlaneSign j := by
  have product : (x-1)*(x+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp product with h|h
  · exact ⟨1,by rw [familyPlaneSignOne]; linarith⟩
  · exact ⟨Multiplicative.ofAdd 1,by rw [familyPlaneSignOther]; linarith⟩

private theorem semiFamiliesLineMotionSurjective (f : familyPlaneSymmetries semiFamiliesIntegerLine) :
    ∃ a : FamilyLineParams, f.val=semiFamiliesLineMotion a := by
  let e1 := familyPlanePoint 1 0
  let e2 := familyPlanePoint 0 1
  have p0 : familyPlanePoint 0 0=0 := familyPlanePointCoefficients 0
  have zero : (0 : FamilyPlane)∈semiFamiliesIntegerLine := by
    refine ⟨0,?_⟩
    change familyPlanePoint (↑(0 : ℤ)) 0=0
    rw [Int.cast_zero,p0]
  have one : e1∈semiFamiliesIntegerLine := ⟨1,rfl⟩
  have facts := familyPlaneSymmetryFacts _ f
  obtain ⟨m,hm⟩ := (facts.2 0).mpr zero
  obtain ⟨n,hn⟩ := (facts.2 e1).mpr one
  change familyPlanePoint (m : ℝ) 0=f.val 0 at hm
  change familyPlanePoint (n : ℝ) 0=f.val e1 at hn
  obtain ⟨⟨A,b⟩,formula,-⟩ := familyIsometryUniqueAffine f.val facts.1
  change ∀ x, f.val x=A x+b at formula
  have bName : b=familyPlanePoint (m : ℝ) 0 := by rw [hm,formula,map_zero,zero_add]
  have firstValues : A e1=familyPlanePoint ((n : ℝ)-m) 0 := by
    have h := (formula e1).symm.trans hn.symm
    rw [bName] at h
    ext i
    have point := congrArg (fun z : FamilyPlane => z i) h
    fin_cases i
    · change A e1 0+(m : ℝ)=(n : ℝ) at point
      exact eq_sub_of_add_eq point
    · change A e1 1+0=0 at point
      rwa [add_zero] at point
  have hDistFirst := congrArg (fun r : ℝ => r^2) (facts.1.dist_eq e1 0)
  rw [← hn,← hm,← p0] at hDistFirst
  change dist (familyPlanePoint (n : ℝ) 0) (familyPlanePoint (m : ℝ) 0)^2=
    dist (familyPlanePoint 1 0) (familyPlanePoint 0 0)^2 at hDistFirst
  rw [familyPlaneDistances,familyPlaneDistances] at hDistFirst
  norm_num only [sub_self,zero_pow,show (2 : ℕ)≠0 by decide,add_zero,sub_zero,one_pow] at hDistFirst
  obtain ⟨ε,hε⟩ := semiFamiliesLineAxisSign _ hDistFirst
  have first : A e1=familyPlanePoint (familyPlaneSign ε) 0 := by rw [firstValues,hε]
  have e2Unit := congrArg (fun r : ℝ => r^2) (A.isometry.dist_eq e2 0)
  rw [map_zero,familyPlaneDistanceSquare,familyPlaneDistanceSquare] at e2Unit
  change (A e2 0-0)^2+(A e2 1-0)^2=(0-0 : ℝ)^2+(1-0 : ℝ)^2 at e2Unit
  norm_num at e2Unit
  have e2Distance := congrArg (fun r : ℝ => r^2) (A.isometry.dist_eq e2 e1)
  rw [first,familyPlaneDistanceSquare,familyPlaneDistanceSquare] at e2Distance
  change (A e2 0-familyPlaneSign ε)^2+(A e2 1-0)^2=(0-1 : ℝ)^2+(1-0 : ℝ)^2 at e2Distance
  norm_num at e2Distance
  have factor : A e2 0*familyPlaneSign ε=0 := by
    nlinarith only [e2Unit,e2Distance,familyPlaneSignSquare ε]
  have signNe : familyPlaneSign ε≠0 := by
    intro h
    have sq := familyPlaneSignSquare ε
    rw [h] at sq
    norm_num at sq
  have xz := (mul_eq_zero.mp factor).resolve_right signNe
  have ySq : (A e2 1)^2=1 := by rw [xz] at e2Unit; nlinarith
  obtain ⟨η,hη⟩ := semiFamiliesLineAxisSign _ ySq
  have second : A e2=familyPlanePoint 0 (familyPlaneSign η) := by
    rw [← familyPlanePointCoefficients (A e2),xz,hη]
  refine ⟨(⟨Multiplicative.ofAdd m,ε⟩,η),Equiv.ext (fun x => ?_)⟩
  have base : x 0 • e1+x 1 • e2=x := by
    ext i
    fin_cases i
    · change x 0*1+x 1*0=x 0; ring
    · change x 0*0+x 1*1=x 1; ring
  have eval : A x=x 0 • A e1+x 1 • A e2 := by
    conv_lhs => rw [← base]
    rw [map_add,map_smul,map_smul]
  rw [formula,eval,bName,first,second]
  ext i
  fin_cases i
  · change x 0*familyPlaneSign ε+x 1*0+(m : ℝ)=familyPlaneSign ε*x 0+(m : ℝ)
    ring
  · change x 0*0+x 1*familyPlaneSign η+0=familyPlaneSign η*x 1+0
    ring

private theorem semiFamiliesLineIntSign (j : Multiplicative (ZMod 2)) :
    familyPlaneSign j = ((-1 : ℤ)^j.toAdd.val : ℝ) := by
  rcases familyPlaneSignTwo j with rfl|rfl
  · rw [familyPlaneSignOne]
    norm_num
  · rw [familyPlaneSignOther]
    change (-1 : ℝ)=((-1 : ℤ)^1 : ℝ)
    norm_num

theorem semiFamiliesEx03LineLattice :
    Nonempty (FamilyLineParams ≃* familyPlaneSymmetries semiFamiliesIntegerLine) := by
  let f : FamilyLineParams →* familyPlaneSymmetries semiFamiliesIntegerLine :=
    { toFun := fun a => ⟨semiFamiliesLineMotion a,semiFamiliesLineMotionMem a⟩
      map_one' := by
        apply Subtype.ext
        ext x i
        fin_cases i
        · change familyPlaneSign 1*x 0+0=x 0
          rw [familyPlaneSignOne,one_mul,add_zero]
        · change familyPlaneSign 1*x 1+0=x 1
          rw [familyPlaneSignOne,one_mul,add_zero]
      map_mul' := fun a b => by
        obtain ⟨⟨m,s⟩,j⟩ := a
        obtain ⟨⟨n,t⟩,k⟩ := b
        apply Subtype.ext
        ext x i
        fin_cases i
        · have mulFormula := congrArg (fun z : SemiNamedDihedral ℤ => z.left.toAdd)
              (semiNamedDihedralMul ℤ m.toAdd n.toAdd s.toAdd t.toAdd)
          change ((⟨m,s⟩ : SemiNamedDihedral ℤ)*⟨n,t⟩).left.toAdd =
            m.toAdd+(-1 : ℤ)^s.toAdd.val*n.toAdd at mulFormula
          change familyPlaneSign (s*t)*x 0+
            (((⟨m,s⟩ : SemiNamedDihedral ℤ)*⟨n,t⟩).left.toAdd : ℝ)=
              familyPlaneSign s*(familyPlaneSign t*x 0+(n.toAdd : ℝ))+(m.toAdd : ℝ)
          have signCast : (((-1 : ℤ)^s.toAdd.val : ℤ) : ℝ)=familyPlaneSign s := by
            rw [semiFamiliesLineIntSign,Int.cast_pow]
          rw [familyPlaneSignMul,mulFormula,Int.cast_add,Int.cast_mul,signCast]
          ring
        · change familyPlaneSign (j*k)*x 1+0=familyPlaneSign j*(familyPlaneSign k*x 1+0)+0
          rw [familyPlaneSignMul,mul_assoc,add_zero,add_zero,add_zero] }
  have inj : Function.Injective f := by
    rintro ⟨⟨m,s⟩,j⟩ ⟨⟨n,t⟩,k⟩ eq
    have eval (x : FamilyPlane) := congrArg (fun y : familyPlaneSymmetries semiFamiliesIntegerLine => y.val x) eq
    have mEq := congrArg (fun x : FamilyPlane => x 0) (eval 0)
    change familyPlaneSign s*0+(m.toAdd : ℝ)=familyPlaneSign t*0+(n.toAdd : ℝ) at mEq
    simp only [mul_zero,zero_add] at mEq
    have mn := Multiplicative.toAdd.injective (Int.cast_injective mEq)
    subst n
    have sEq := congrArg (fun x : FamilyPlane => x 0) (eval (familyPlanePoint 1 0))
    have jEq := congrArg (fun x : FamilyPlane => x 1) (eval (familyPlanePoint 0 1))
    change familyPlaneSign s*1+(m.toAdd : ℝ)=familyPlaneSign t*1+(m.toAdd : ℝ) at sEq
    change familyPlaneSign j*1+0=familyPlaneSign k*1+0 at jEq
    rw [mul_one,mul_one] at sEq
    simp only [mul_one,add_zero] at jEq
    rw [familyPlaneSignInjective (add_right_cancel sEq),familyPlaneSignInjective jEq]
  exact ⟨MulEquiv.ofBijective f ⟨inj,fun g => by
    obtain ⟨a,h⟩ := semiFamiliesLineMotionSurjective g
    exact ⟨a,Subtype.ext h.symm⟩⟩⟩

end FamiliesLineLatticeExercise

end

section

section SharpDoubleTransitivity

open Arche.Lessons.Products.SemidirectProducts

variable {F : Type*} [Field F]

theorem exercise11AffineSolvedTwoEquations (x y u v : F) (xy : x≠y) (uv : u≠v) :
    ∃! f : SemiNamedAffine F, semiNamedToAffinePerm F f x=u ∧ semiNamedToAffinePerm F f y=v := by
  let a := (u-v)/(x-y)
  have ane : a≠0 := div_ne_zero (sub_ne_zero.mpr uv) (sub_ne_zero.mpr xy)
  let A : Fˣ := Units.mk0 a ane
  let b := u-a*x
  let f := semiNamedAffinePair F b A
  have product : a*(x-y)=u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr xy)
  have image : semiNamedToAffinePerm F f x=u ∧ semiNamedToAffinePerm F f y=v := by
    change a*x+b=u ∧ a*y+b=v
    dsimp [b]
    rw [mul_sub] at product
    constructor
    · ring
    · linear_combination -product
  refine ⟨f,image,?_⟩
  rintro ⟨d,C⟩ ⟨hx,hy⟩
  change (C : F)*x+d.toAdd=u at hx
  change (C : F)*y+d.toAdd=v at hy
  have ca : (C : F)=a := (eq_div_iff (sub_ne_zero.mpr xy)).mpr (by rw [mul_sub]; linear_combination hx-hy)
  have db : d.toAdd=b := by rw [ca] at hx; exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hx)
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective db) (Units.ext ca)

abbrev Exercise11OrderedPairs (F : Type*) := {p : F × F // p.1≠p.2}

instance exercise11OrderedPairsAction : MulAction (SemiNamedAffine F) (Exercise11OrderedPairs F) where
  smul f p := ⟨(semiNamedToAffinePerm F f p.val.1,semiNamedToAffinePerm F f p.val.2),
    fun e => p.property ((semiNamedToAffinePerm F f).injective e)⟩
  one_smul p := by
    apply Subtype.ext
    change (semiNamedToAffinePerm F 1 p.val.1,semiNamedToAffinePerm F 1 p.val.2)=p.val
    rw [map_one]
    rfl
  mul_smul f g p := by
    apply Subtype.ext
    change (semiNamedToAffinePerm F (f*g) p.val.1,semiNamedToAffinePerm F (f*g) p.val.2) =
      (semiNamedToAffinePerm F f (semiNamedToAffinePerm F g p.val.1),
        semiNamedToAffinePerm F f (semiNamedToAffinePerm F g p.val.2))
    rw [map_mul]
    rfl

theorem exercise11PairSentToZeroOne (p : Exercise11OrderedPairs F) :
    ∃ f : SemiNamedAffine F, f • p = (⟨(0,1),zero_ne_one⟩ : Exercise11OrderedPairs F) := by
  let x := p.val.1
  let y := p.val.2
  have ne : y-x≠0 := sub_ne_zero.mpr p.property.symm
  let a := Units.mk0 (y-x) ne
  let translate := semiNamedAffinePair F (-x) 1
  let scale := semiNamedAffinePair F 0 a⁻¹
  have e : scale • (translate • p) = (⟨(0,1),zero_ne_one⟩ : Exercise11OrderedPairs F) := by
    apply Subtype.ext
    apply Prod.ext
    · change ((y-x)⁻¹)*(1*x+-x)+0=0
      rw [one_mul,add_neg_cancel,mul_zero,add_zero]
    · change ((y-x)⁻¹)*(1*y+-x)+0=1
      rw [one_mul,← sub_eq_add_neg,add_zero,inv_mul_cancel₀ ne]
  exact ⟨scale*translate,(mul_smul _ _ _).trans e⟩

theorem exercise11PairActionTransitive :
    MulAction.IsPretransitive (SemiNamedAffine F) (Exercise11OrderedPairs F) where
  exists_smul_eq p q := by
    obtain ⟨a,ha⟩ := exercise11PairSentToZeroOne p
    obtain ⟨b,hb⟩ := exercise11PairSentToZeroOne q
    exact ⟨b⁻¹*a,by rw [mul_smul,ha,← hb,inv_smul_smul]⟩

variable [Fintype F]

omit [Field F] in
theorem exercise11PairCard : Nat.card (Exercise11OrderedPairs F)=Nat.card F*(Nat.card F-1) := by
  classical
  let e : Exercise11OrderedPairs F ≃ (Σ x : F, {y : F // y≠x}) :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property.symm⟩,fun p => ⟨(p.1,p.2.val),p.2.property.symm⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  have term (x : F) : Fintype.card {y : F // y≠x}=Nat.card F-1 := by
    rw [Fintype.card_subtype_compl (· = x),Nat.card_eq_fintype_card,Fintype.card_subtype_eq]
  simp_rw [term]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul]
  rfl

theorem exercise11AffineCountFromAction (p q : Exercise11OrderedPairs F) :
    ∃! f : SemiNamedAffine F, f • p=q := by
  let : MulAction.IsPretransitive (SemiNamedAffine F) (Exercise11OrderedPairs F) :=
    exercise11PairActionTransitive
  let H := MulAction.stabilizer (SemiNamedAffine F) p
  have groupCard : Nat.card (SemiNamedAffine F)=Nat.card F*(Nat.card F-1) := by
    rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,Nat.card_units]
    rfl
  have idx : H.index=Nat.card (Exercise11OrderedPairs F) := by
    rw [MulAction.index_stabilizer_of_transitive]
  have fin := H.card_mul_index
  rw [idx,exercise11PairCard,groupCard] at fin
  have positive : 0 < Nat.card F*(Nat.card F-1) :=
    Nat.mul_pos Nat.card_pos (by have := Finite.one_lt_card (α := F); omega)
  have hc : Nat.card H=1 := Nat.eq_of_mul_eq_mul_right positive (fin.trans (one_mul _).symm)
  have trivial : H=⊥ := Subgroup.card_eq_one.mp hc
  obtain ⟨f,hf⟩ := MulAction.exists_smul_eq (SemiNamedAffine F) p q
  refine ⟨f,hf,fun g hg => ?_⟩
  have diff : f⁻¹*g∈H := by
    change (f⁻¹*g) • p=p
    rw [mul_smul,hg,← hf,inv_smul_smul]
  rw [trivial,Subgroup.mem_bot] at diff
  exact (eq_of_inv_mul_eq_one diff).symm

end SharpDoubleTransitivity

end

section

section PairingsOfFour

open Subgroup Equiv
open Arche.Lessons.Homomorphisms.SimpleGroups

private abbrev FamilyEx12S4 := Perm (Fin 4)
private abbrev FamilyEx12S3 := Perm (Fin 3)

private def familyEx12Pairing (i : Fin 3) : FamilyEx12S4 :=
  ![Equiv.swap 0 3*Equiv.swap 1 2,Equiv.swap 1 3*Equiv.swap 0 2,
    Equiv.swap 2 3*Equiv.swap 0 1] i

private theorem familyEx12PairingConjNoFixedFour :
    ∀ (σ : FamilyEx12S4) (i : Fin 3), (σ*familyEx12Pairing i*σ⁻¹) 3≠3 := by decide

private def familyEx12Partner (σ : FamilyEx12S4) (i : Fin 3) : Fin 3 :=
  ⟨((σ*familyEx12Pairing i*σ⁻¹) 3).val,by
    have e := familyEx12PairingConjNoFixedFour σ i
    have b := ((σ*familyEx12Pairing i*σ⁻¹) 3).isLt
    by_contra! h
    exact e (Fin.ext (by omega))⟩

private theorem familyEx12ConjugatesLabel :
    ∀ (σ : FamilyEx12S4) (i : Fin 3),
      familyEx12Pairing (familyEx12Partner σ i)=σ*familyEx12Pairing i*σ⁻¹ := by decide

private theorem familyEx12LabelInjective : Function.Injective familyEx12Pairing :=
  (by decide : ∀ i j, familyEx12Pairing i=familyEx12Pairing j → i=j)

private theorem familyEx12PartnerComposition (σ τ : FamilyEx12S4) (i : Fin 3) :
    familyEx12Partner (σ*τ) i=familyEx12Partner σ (familyEx12Partner τ i) := by
  apply familyEx12LabelInjective
  simp only [familyEx12ConjugatesLabel]
  group

private theorem familyEx12PartnerOne : ∀ i, familyEx12Partner 1 i=i := by decide

def exercise12PairingActionHom : FamilyEx12S4 →* FamilyEx12S3 where
  toFun σ :=
    { toFun := familyEx12Partner σ
      invFun := familyEx12Partner σ⁻¹
      left_inv := fun i => by rw [← familyEx12PartnerComposition,inv_mul_cancel]; exact familyEx12PartnerOne i
      right_inv := fun i => by rw [← familyEx12PartnerComposition,mul_inv_cancel]; exact familyEx12PartnerOne i }
  map_one' := by ext i; exact congrArg Fin.val (familyEx12PartnerOne i)
  map_mul' σ τ := by ext i; exact congrArg Fin.val (familyEx12PartnerComposition σ τ i)

private abbrev familyEx12Stab := MulAction.stabilizer FamilyEx12S4 (3 : Fin 4)
private instance (σ : FamilyEx12S4) : Decidable (σ∈familyEx12Stab) :=
  inferInstanceAs (Decidable (σ 3=3))

theorem exercise12PairingHomOnFourthStabilizer (σ : FamilyEx12S4) (fix : σ 3=3) (i : Fin 3) :
    (exercise12PairingActionHom σ i).castSucc=σ i.castSucc := by
  exact (by decide : ∀ σ : FamilyEx12S4, σ 3=3 → ∀ i : Fin 3,
    (familyEx12Partner σ i).castSucc=σ i.castSucc) σ fix i

theorem exercise12PairingHomOnto : Function.Surjective exercise12PairingActionHom := by
  let f := exercise12PairingActionHom.comp familyEx12Stab.subtype
  have inj : Function.Injective f := by
    intro σ τ e
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro i
    by_cases h : i=3
    · subst i
      exact σ.property.trans τ.property.symm
    · let j : Fin 3 := ⟨i.val,by have ilt := i.isLt; by_contra! n; exact h (Fin.ext (by omega))⟩
      have jEq : j.castSucc=i := Fin.ext rfl
      have eq := congrArg (fun w : FamilyEx12S3 => (w j).castSucc) e
      change (exercise12PairingActionHom σ.val j).castSucc=
        (exercise12PairingActionHom τ.val j).castSucc at eq
      rw [exercise12PairingHomOnFourthStabilizer σ.val σ.property,
        exercise12PairingHomOnFourthStabilizer τ.val τ.property,jEq] at eq
      exact eq
  have card : Nat.card familyEx12Stab=Nat.card FamilyEx12S3 := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    decide
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2
  intro τ
  obtain ⟨σ,rfl⟩ := surj τ
  exact ⟨σ.val,rfl⟩

theorem exercise12PairingKernelCard : Nat.card exercise12PairingActionHom.ker=4 := by
  have eq := (exercise12PairingActionHom.ker).card_mul_index
  rw [Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective exercise12PairingActionHom
      exercise12PairingHomOnto).toEquiv] at eq
  have s4 : Nat.card FamilyEx12S4=24 := Nat.card_eq_fintype_card.trans (by decide)
  have s3 : Nat.card FamilyEx12S3=6 := Nat.card_eq_fintype_card.trans (by decide)
  rw [s4,s3] at eq
  omega

private def familyEx12KleinSet : Finset FamilyEx12S4 :=
  {1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,Equiv.swap 0 3*Equiv.swap 1 2}

theorem exercise12PairingKernelKlein : exercise12PairingActionHom.ker=simpleExamplesS4Klein := by
  have incl : simpleExamplesS4Klein ≤ exercise12PairingActionHom.ker := by
    intro x h
    have h' : x∈familyEx12KleinSet := h
    exact (by decide : ∀ x : FamilyEx12S4, x∈familyEx12KleinSet → exercise12PairingActionHom x=1) x h'
  have card : Nat.card simpleExamplesS4Klein=4 := (Nat.card_eq_finsetCard familyEx12KleinSet).trans (by decide)
  exact (eq_of_le_of_card_ge incl (by rw [card,exercise12PairingKernelCard])).symm

theorem exercise12KleinNormal : simpleExamplesS4Klein.Normal :=
  exercise12PairingKernelKlein ▸ inferInstanceAs exercise12PairingActionHom.ker.Normal

private local instance : simpleExamplesS4Klein.Normal := exercise12KleinNormal

noncomputable def exercise12QuotientByPairings :
    (FamilyEx12S4 ⧸ simpleExamplesS4Klein) ≃* FamilyEx12S3 :=
  (QuotientGroup.quotientMulEquivOfEq exercise12PairingKernelKlein.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective exercise12PairingActionHom exercise12PairingHomOnto)

theorem exercise12SwapMovesFirstPairing : exercise12PairingActionHom (Equiv.swap 0 1) 0=1 := by decide

theorem exercise12KleinAbelianButQuotientNot :
    IsMulCommutative simpleExamplesS4Klein ∧
      ¬ IsMulCommutative (FamilyEx12S4 ⧸ simpleExamplesS4Klein) := by
  constructor
  · exact ⟨⟨fun x y => Subtype.ext
      ((by decide : ∀ x y : FamilyEx12S4, x∈familyEx12KleinSet → y∈familyEx12KleinSet → x*y=y*x)
        x.val y.val x.property y.property)⟩⟩
  · intro h
    let : IsMulCommutative (FamilyEx12S4 ⧸ simpleExamplesS4Klein) := h
    let a : FamilyEx12S3 := Equiv.swap 0 1
    let b : FamilyEx12S3 := Equiv.swap 1 2
    have e : a*b=b*a := exercise12QuotientByPairings.symm.injective (by rw [map_mul,map_mul,mul_comm'])
    exact (by decide : a*b≠b*a) e

end PairingsOfFour

end

section

open Subgroup DihedralGroup
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.InternalDirectProduct

section EvenRotationsAndCentralOverlap

private abbrev FamilyEx13C2 := Multiplicative (ZMod 2)
private abbrev famEx13K := characteristicD4K₁
private abbrev famEx13Z := characteristicD4Centre

theorem exercise13HalfTurnEvenPower (m : ℕ) :
    (r (1 : ZMod (2*m)))^m∈zpowers ((r (1 : ZMod (2*m)))^2) ↔ Even m := by
  constructor
  · intro hm
    obtain ⟨k,e⟩ := mem_zpowers_iff.mp hm
    change ((r (1 : ZMod (2*m)))^2)^k=(r (1 : ZMod (2*m)))^m at e
    rw [← zpow_natCast,← zpow_mul,r_one_zpow,r_one_pow] at e
    have eCast : ((2*k : ℤ) : ZMod (2*m))=m := r.inj e
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub (2*k) (m : ℤ) (2*m)).mp
      (by simpa only [Int.cast_natCast] using eCast)
    obtain ⟨j,hj⟩ := d
    apply (Int.even_natCast m).mp
    refine ⟨k+(m : ℤ)*j,?_⟩
    push_cast at hj
    linear_combination hj
  · rintro ⟨k,rfl⟩
    rw [← two_mul,pow_mul]
    exact (zpowers _).pow_mem (mem_zpowers _) _

private def familyEx13EvenImage : DihedralGroup 2 → AutomorphismsD4
  | r i => r (2*i.val)
  | sr i => sr (2*i.val)

private def familyEx13EvenFourHom : DihedralGroup 2 →* famEx13K where
  toFun x := ⟨familyEx13EvenImage x,(by decide : ∀ x, familyEx13EvenImage x∈
    ({1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4)) x⟩
  map_one' := rfl
  map_mul' x y := Subtype.ext ((by decide : ∀ x y, familyEx13EvenImage (x*y)=familyEx13EvenImage x*familyEx13EvenImage y) x y)

noncomputable def exercise13EvenSubgroupIsD2 : DihedralGroup 2 ≃* famEx13K := by
  let f := familyEx13EvenFourHom
  have inj : Function.Injective f := by
    intro x y e
    exact (by decide : ∀ x y, familyEx13EvenImage x=familyEx13EvenImage y → x=y) x y (congrArg Subtype.val e)
  have surj : Function.Surjective f := by
    intro k
    obtain ⟨x,e⟩ := (by decide : ∀ k : AutomorphismsD4, k∈
      ({1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4) →
      ∃ x, familyEx13EvenImage x=k) k.val k.property
    exact ⟨x,Subtype.ext e⟩
  exact MulEquiv.ofBijective f ⟨inj,surj⟩

theorem exercise13SquareStepFourFails :
    famEx13K.index=2 ∧ famEx13K.Normal ∧
    (famEx13Z : Set AutomorphismsD4) ⊆ center AutomorphismsD4 ∧
    famEx13Z=zpowers (automorphismsD4r^2) ∧ Nat.card famEx13Z=2 ∧
    famEx13K ⊓ famEx13Z=famEx13Z := by
  have zmem : automorphismsD4r^2∈famEx13Z := by
    change automorphismsD4r^2∈({1,automorphismsD4r^2} : Finset AutomorphismsD4)
    decide
  have zs : Nat.card famEx13Z=2 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4r^2} : Finset AutomorphismsD4)).trans (by decide)
  have oz : orderOf (automorphismsD4r^2)=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have left := characteristicD4K₁AndK₂NormalNotCharacteristic
  refine ⟨left.1,left.2.2.1,?_,(eq_of_le_of_card_ge (zpowers_le.mpr zmem)
    (by rw [Nat.card_zpowers,zs,oz])).symm,zs,?_⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    exact (by decide : ∀ x : AutomorphismsD4, x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4) →
      ∀ y : AutomorphismsD4, y*x=x*y) x hx
  · apply inf_eq_right.mpr
    change ∀ x : AutomorphismsD4, x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4) →
      x∈({1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4)
    decide

theorem exercise13SquareNotDihedralTwoTimesTwo :
    ¬ Nonempty (AutomorphismsD4 ≃* (DihedralGroup 2 × FamilyEx13C2)) := by
  rintro ⟨e⟩
  have d2 : IsMulCommutative (DihedralGroup 2) := ⟨⟨by decide⟩⟩
  let : IsMulCommutative (DihedralGroup 2) := d2
  have same : automorphismsD4r*automorphismsD4s=automorphismsD4s*automorphismsD4r := by
    apply e.injective
    rw [map_mul,map_mul,mul_comm']
  exact (by decide : automorphismsD4r*automorphismsD4s≠automorphismsD4s*automorphismsD4r) same

theorem exercise13HexagonStepFourHolds :
    internalHexagonCentralFactor ⊓ internalHexagonTriangleFactor=⊥ ∧
    (r (1 : ZMod 6))^3∉internalHexagonTriangleFactor :=
  ⟨internalHexagonCentreAndTriangleProducts.2.2.2.2.1,internalHexagonCentreAndTriangleProducts.2.2.2.2.2.2.2.2⟩

noncomputable def exercise13HexagonCorrectSplit :
    DihedralGroup 6 ≃* (FamilyEx13C2 × Equiv.Perm (Fin 3)) :=
  internalHexagonSplitsByNamedFactors

end EvenRotationsAndCentralOverlap

end

section

section SymmetricIndecomposability

open Subgroup
open Arche.Lessons.Homomorphisms.SimpleGroups

theorem exercise14LargeSymmetricNormalList (n : ℕ) (large : 5≤n)
    (N : Subgroup (Equiv.Perm (Fin n))) [N.Normal] :
    N=⊥ ∨ N=alternatingGroup (Fin n) ∨ N=⊤ := by
  by_cases b : N=⊥
  · exact Or.inl b
  have nb : Nontrivial N := (nontrivial_iff_ne_bot N).mpr b
  let : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => by simp at e⟩⟩
  have a : alternatingGroup (Fin n)≤N := Equiv.Perm.alternatingGroup_le_of_normal
    (by simpa using large) nb
  have pin : (alternatingGroup (Fin n)).index.Prime := by rw [alternatingGroup.index_eq_two]; exact Nat.prime_two
  have := isCoatom_of_index_prime pin
  rcases a.eq_or_lt with h|h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (this.2 _ h))

theorem exercise14SymmetricNormalsComparable (n : ℕ) (large : 2≤n)
    (N K : Subgroup (Equiv.Perm (Fin n))) [N.Normal] [K.Normal] : N≤K ∨ K≤N := by
  by_cases h : 5≤n
  · rcases exercise14LargeSymmetricNormalList n h N with rfl|e|rfl
    · exact Or.inl bot_le
    · subst N
      rcases exercise14LargeSymmetricNormalList n h K with rfl|rfl|rfl
      · exact Or.inr bot_le
      · exact Or.inl le_rfl
      · exact Or.inl le_top
    · exact Or.inr le_top
  interval_cases n
  · let : Fact (Nat.card (Equiv.Perm (Fin 2))).Prime := ⟨by
      have c : Nat.card (Equiv.Perm (Fin 2))=2 := Nat.card_eq_fintype_card.trans (by decide)
      rw [c]; exact Nat.prime_two⟩
    rcases eq_bot_or_eq_top_of_prime_card N with rfl|rfl
    · exact Or.inl bot_le
    · exact Or.inr le_top
  · rcases (simpleExamplesS3NormalsAndMaximal N).1.mp inferInstance with rfl|rfl|rfl
    · exact Or.inl bot_le
    · rcases (simpleExamplesS3NormalsAndMaximal K).1.mp inferInstance with rfl|rfl|rfl
      · exact Or.inr bot_le
      · exact Or.inl le_rfl
      · exact Or.inl le_top
    · exact Or.inr le_top
  · have kleinEven : simpleExamplesS4Klein≤alternatingGroup (Fin 4) :=
      ((simpleExamplesS4UpperNormals _ (inferInstance : (alternatingGroup (Fin 4)).Normal)).1).mpr
        (Or.inr (Or.inl rfl))
    rcases (simpleExamplesS4NormalList N).mp inferInstance with rfl|rfl|rfl|rfl
    · exact Or.inl bot_le
    · rcases (simpleExamplesS4NormalList K).mp inferInstance with rfl|rfl|rfl|rfl
      · exact Or.inr bot_le
      · exact Or.inl le_rfl
      · exact Or.inl kleinEven
      · exact Or.inl le_top
    · rcases (simpleExamplesS4NormalList K).mp inferInstance with rfl|rfl|rfl|rfl
      · exact Or.inr bot_le
      · exact Or.inr kleinEven
      · exact Or.inl le_rfl
      · exact Or.inl le_top
    · exact Or.inr le_top

theorem exercise14SymmetricMeetNontrivial (n : ℕ) (large : 2≤n)
    (N K : Subgroup (Equiv.Perm (Fin n))) [N.Normal] [K.Normal]
    (hn : N≠⊥) (hk : K≠⊥) : N ⊓ K≠⊥ := by
  rcases exercise14SymmetricNormalsComparable n large N K with incl|incl
  · rwa [inf_eq_left.mpr incl]
  · rwa [inf_eq_right.mpr incl]

theorem exercise14SymmetricNoExternalProduct (n : ℕ) (large : 2≤n)
    (A B : Type*) [Group A] [Group B] [Nontrivial A] [Nontrivial B] :
    ¬ Nonempty ((A × B) ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  let p := (MonoidHom.fst A B).comp e.symm.toMonoidHom
  let q := (MonoidHom.snd A B).comp e.symm.toMonoidHom
  have hp : p.ker≠⊥ := by
    obtain ⟨b,hb⟩ := exists_ne (1 : B)
    intro bot
    have mem : e (1,b)∈p.ker := by
      change (e.symm (e (1,b))).1=1
      rw [e.symm_apply_apply]
    rw [bot,mem_bot] at mem
    have same := e.injective (mem.trans (map_one e).symm)
    exact hb (congrArg Prod.snd same)
  have hq : q.ker≠⊥ := by
    obtain ⟨a,ha⟩ := exists_ne (1 : A)
    intro bot
    have mem : e (a,1)∈q.ker := by
      change (e.symm (e (a,1))).2=1
      rw [e.symm_apply_apply]
    rw [bot,mem_bot] at mem
    have same := e.injective (mem.trans (map_one e).symm)
    exact ha (congrArg Prod.fst same)
  apply exercise14SymmetricMeetNontrivial n large p.ker q.ker hp hq
  apply bot_unique
  intro g h
  have pair : e.symm g=1 := Prod.ext h.1 h.2
  exact mem_bot.mpr (e.symm.injective (pair.trans (map_one e.symm).symm))

end SymmetricIndecomposability

end

section

open Arche.Lessons.Products.SemidirectProducts

section QuarterLattice

def exercise15Translation (b : ℝ) : Equiv.Perm ℝ := semiNamedAffinePerm ℝ b 1
def exercise15Reflection (b : ℝ) : Equiv.Perm ℝ := semiNamedAffinePerm ℝ b (-1)

@[simp] theorem exercise15TranslationApply (b x : ℝ) : exercise15Translation b x=x+b := by
  change (1 : ℝ)*x+b=x+b
  rw [one_mul]

@[simp] theorem exercise15ReflectionApply (b x : ℝ) : exercise15Reflection b x=-x+b := by
  change (-1 : ℝ)*x+b=-x+b
  rw [neg_one_mul]

theorem exercise15TranslationFixedPoint (b x : ℝ) : exercise15Translation b x=x ↔ b=0 := by
  simp only [exercise15TranslationApply,add_eq_left]

theorem exercise15ReflectionFixedPoint (b x : ℝ) : exercise15Reflection b x=x ↔ x=b/2 := by
  rw [exercise15ReflectionApply]
  constructor <;> intro eq <;> linarith

theorem exercise15TranslationPower (b : ℝ) (k : ℕ) (x : ℝ) :
    (exercise15Translation b ^ k) x=x+(k : ℝ)*b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,exercise15TranslationApply,ih,Nat.cast_succ]; ring

theorem exercise15NonzeroTranslationInfiniteOrder {b : ℝ} (hb : b≠0) :
    ¬ IsOfFinOrder (exercise15Translation b) := by
  intro finite
  have pos := orderOf_pos_iff.mpr finite
  have eq := congrArg (fun p : Equiv.Perm ℝ => p 0) (pow_orderOf_eq_one (exercise15Translation b))
  rw [exercise15TranslationPower,zero_add] at eq
  have eq' : (orderOf (exercise15Translation b) : ℝ)*b=0 := eq
  exact (Nat.cast_ne_zero.mpr pos.ne') ((mul_eq_zero.mp eq').resolve_right hb)

theorem exercise15ReflectionOrder (b : ℝ) : orderOf (exercise15Reflection b)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [pow_two]
    ext x
    rw [Equiv.Perm.mul_apply,exercise15ReflectionApply,exercise15ReflectionApply]
    change -(-x+b)+b=x
    ring
  · intro eq
    have e0 := congrArg (fun p : Equiv.Perm ℝ => p 0) eq
    have e1 := congrArg (fun p : Equiv.Perm ℝ => p 1) eq
    rw [exercise15ReflectionApply] at e0 e1
    change -0+b=0 at e0
    change -1+b=1 at e1
    linarith

theorem exercise15TwoReflections (b c : ℝ) :
    exercise15Reflection b * exercise15Reflection c=exercise15Translation (b-c) := by
  ext x
  rw [Equiv.Perm.mul_apply,exercise15ReflectionApply,exercise15ReflectionApply,exercise15TranslationApply]
  ring

theorem exercise15TranslateConjugatesReflection (b d : ℝ) :
    exercise15Translation d * exercise15Reflection b * (exercise15Translation d)⁻¹ =
      exercise15Reflection (b+2*d) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  ext x
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,exercise15TranslationApply,exercise15TranslationApply,
    exercise15ReflectionApply,exercise15ReflectionApply]
  ring

def exercise15QuarterLattice : Set ℝ :=
  {x | (∃ k : ℤ, x=(k : ℝ)) ∨ ∃ k : ℤ, x=(k : ℝ)+1/4}

private theorem exercise15ZeroMem : (0 : ℝ) ∈ exercise15QuarterLattice :=
  Or.inl ⟨0, by norm_num⟩

private theorem exercise15QuarterMem : (1/4 : ℝ) ∈ exercise15QuarterLattice :=
  Or.inr ⟨0, by norm_num⟩

private theorem exercise15HalfOffsetNotInLattice (k : ℤ) :
    (k : ℝ) + 1/2 ∉ exercise15QuarterLattice := by
  rintro (⟨j,h⟩|⟨j,h⟩)
  · have eq : ((2*k+1 : ℤ) : ℝ) = ((2*j : ℤ) : ℝ) := by push_cast; linarith
    have intEq : 2*k+1=2*j := by exact_mod_cast eq
    omega
  · have eq : ((4*k+2 : ℤ) : ℝ) = ((4*j+1 : ℤ) : ℝ) := by push_cast; linarith
    have intEq : 4*k+2=4*j+1 := by exact_mod_cast eq
    omega

private theorem exercise15NegativeQuarterOffsetNotInLattice (k : ℤ) :
    (k : ℝ) - 1/4 ∉ exercise15QuarterLattice := by
  rintro (⟨j,h⟩|⟨j,h⟩)
  · have eq : ((4*k-1 : ℤ) : ℝ) = ((4*j : ℤ) : ℝ) := by push_cast; linarith
    have intEq : 4*k-1=4*j := by exact_mod_cast eq
    omega
  · have eq : ((4*k-1 : ℤ) : ℝ) = ((4*j+1 : ℤ) : ℝ) := by push_cast; linarith
    have intEq : 4*k-1=4*j+1 := by exact_mod_cast eq
    omega

theorem exercise15TranslationPreservesExactly (b : ℝ) :
    (∀ x ∈ exercise15QuarterLattice, exercise15Translation b x ∈ exercise15QuarterLattice) ↔
      ∃ k : ℤ, b=k := by
  constructor
  · intro preserves
    have bIn := preserves 0 exercise15ZeroMem
    rw [exercise15TranslationApply,zero_add] at bIn
    rcases bIn with h | ⟨k,same⟩
    · exact h
    · have value := preserves (1/4) exercise15QuarterMem
      rw [exercise15TranslationApply,same] at value
      have hei : (1/4 : ℝ)+(k+1/4)=k+1/2 := by ring
      rw [hei] at value
      exact False.elim (exercise15HalfOffsetNotInLattice k value)
  · rintro ⟨k,rfl⟩ x (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact Or.inl ⟨j+k,by rw [exercise15TranslationApply,Int.cast_add]⟩
    · exact Or.inr ⟨j+k,by rw [exercise15TranslationApply,Int.cast_add]; ring⟩

theorem exercise15ReflectionPreservesExactly (b : ℝ) :
    (∀ x ∈ exercise15QuarterLattice, exercise15Reflection b x ∈ exercise15QuarterLattice) ↔
      ∃ k : ℤ, b=(k : ℝ)+1/4 := by
  constructor
  · intro preserves
    have bIn := preserves 0 exercise15ZeroMem
    rw [exercise15ReflectionApply,neg_zero,zero_add] at bIn
    rcases bIn with ⟨k,same⟩ | h
    · have value := preserves (1/4) exercise15QuarterMem
      rw [exercise15ReflectionApply,same,add_comm,← sub_eq_add_neg] at value
      exact False.elim (exercise15NegativeQuarterOffsetNotInLattice k value)
    · exact h
  · rintro ⟨k,rfl⟩ x (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact Or.inr ⟨k-j,by rw [exercise15ReflectionApply,Int.cast_sub]; ring⟩
    · exact Or.inl ⟨k-j,by rw [exercise15ReflectionApply,Int.cast_sub]; ring⟩

theorem exercise15ReflectionFixesNoLatticePoint (k : ℤ) (x : ℝ) (hx : x ∈ exercise15QuarterLattice) :
    exercise15Reflection ((k : ℝ)+1/4) x ≠ x := by
  intro fixed
  have eq := (exercise15ReflectionFixedPoint _ _).mp fixed
  rcases hx with ⟨j,hj⟩|⟨j,hj⟩
  · have f : ((8*j : ℤ) : ℝ)=((4*k+1 : ℤ) : ℝ) := by push_cast; linarith
    have eq' : 8*j=4*k+1 := by exact_mod_cast f
    omega
  · have f : ((8*j+2 : ℤ) : ℝ)=((4*k+1 : ℤ) : ℝ) := by push_cast; linarith
    have eq' : 8*j+2=4*k+1 := by exact_mod_cast f
    omega

noncomputable def exercise15QuarterPermutation (k : ℤ) (j : ZMod 2) : Equiv.Perm ℝ :=
  if j=0 then exercise15Translation k else exercise15Reflection ((k : ℝ)+1/4)

private theorem exercise15QuarterPermutationProduct (k l : ℤ) (j m : ZMod 2) :
    exercise15QuarterPermutation (k + (-1 : ℤ)^j.val*l) (j+m) =
      exercise15QuarterPermutation k j * exercise15QuarterPermutation l m := by
  have two (x : ZMod 2) : x=0 ∨ x=1 := (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) x
  have h : (1 : ZMod 2) ≠ 0 := by decide
  have plus : (1 : ZMod 2)+1=0 := by decide
  have val : (1 : ZMod 2).val=1 := by decide
  rcases two j with rfl | rfl <;> rcases two m with rfl | rfl <;> ext x <;>
    simp [exercise15QuarterPermutation,h,plus,val,Equiv.Perm.mul_apply] <;> ring

noncomputable def exercise15QuarterSymmetriesFromDihedral : SemiNamedDihedral ℤ →* Equiv.Perm ℝ where
  toFun p := exercise15QuarterPermutation p.left.toAdd p.right.toAdd
  map_one' := by
    ext x
    change exercise15QuarterPermutation 0 0 x=x
    simp [exercise15QuarterPermutation]
  map_mul' p q := by
    change exercise15QuarterPermutation (p.left.toAdd + (-1 : ℤ)^p.right.toAdd.val*q.left.toAdd)
      (p.right.toAdd+q.right.toAdd) = _
    exact exercise15QuarterPermutationProduct _ _ _ _

theorem exercise15QuarterSymmetriesFromDihedral_injective :
    Function.Injective exercise15QuarterSymmetriesFromDihedral := by
  intro p q eq
  have eq0 := congrArg (fun f : Equiv.Perm ℝ => f 0) eq
  have eq1 := congrArg (fun f : Equiv.Perm ℝ => f 1) eq
  change exercise15QuarterPermutation p.left.toAdd p.right.toAdd 0 =
    exercise15QuarterPermutation q.left.toAdd q.right.toAdd 0 at eq0
  change exercise15QuarterPermutation p.left.toAdd p.right.toAdd 1 =
    exercise15QuarterPermutation q.left.toAdd q.right.toAdd 1 at eq1
  have two (x : ZMod 2) : x=0 ∨ x=1 := (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) x
  have nz : (1 : ZMod 2)≠0 := by decide
  rcases two p.right.toAdd with p0 | p1 <;> rcases two q.right.toAdd with q0 | q1
  · have off : (p.left.toAdd : ℝ)=(q.left.toAdd : ℝ) := by
      simpa only [exercise15QuarterPermutation,p0,q0,ite_true,exercise15TranslationApply,zero_add] using eq0
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by exact_mod_cast off))
      (Multiplicative.toAdd.injective (p0.trans q0.symm))
  · simp [exercise15QuarterPermutation,p0,q1,nz] at eq0 eq1
    linarith
  · simp [exercise15QuarterPermutation,p1,q0,nz] at eq0 eq1
    linarith
  · have off : (p.left.toAdd : ℝ)+1/4=(q.left.toAdd : ℝ)+1/4 := by
      simpa only [exercise15QuarterPermutation,p1,q1,ite_eq_right nz,exercise15ReflectionApply,
        neg_zero,zero_add] using eq0
    have e := add_right_cancel off
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by exact_mod_cast e))
      (Multiplicative.toAdd.injective (p1.trans q1.symm))

theorem exercise15QuarterGroupContainsExactly (f : Equiv.Perm ℝ)
    (form : (∃ b, f=exercise15Translation b) ∨ ∃ b, f=exercise15Reflection b) :
    f ∈ exercise15QuarterSymmetriesFromDihedral.range ↔
      ∀ x ∈ exercise15QuarterLattice, f x ∈ exercise15QuarterLattice := by
  have nz : (1 : ZMod 2)≠0 := by decide
  constructor
  · rintro ⟨p,rfl⟩
    change ∀ x ∈ exercise15QuarterLattice,
      exercise15QuarterPermutation p.left.toAdd p.right.toAdd x ∈ exercise15QuarterLattice
    rcases (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) p.right.toAdd with h | h
    · simp only [h,exercise15QuarterPermutation]
      exact (exercise15TranslationPreservesExactly _).mpr ⟨_,rfl⟩
    · simp only [h,exercise15QuarterPermutation,ite_eq_right nz]
      exact (exercise15ReflectionPreservesExactly _).mpr ⟨_,rfl⟩
  · intro hm
    rcases form with ⟨b,rfl⟩|⟨b,rfl⟩
    · obtain ⟨k,rfl⟩ := (exercise15TranslationPreservesExactly b).mp hm
      exact ⟨semiNamedDihedralPair ℤ k 0,by simp [exercise15QuarterSymmetriesFromDihedral,
        exercise15QuarterPermutation,semiNamedDihedralPair]⟩
    · obtain ⟨k,rfl⟩ := (exercise15ReflectionPreservesExactly b).mp hm
      exact ⟨semiNamedDihedralPair ℤ k 1,by simp [exercise15QuarterSymmetriesFromDihedral,
        exercise15QuarterPermutation,nz,semiNamedDihedralPair]⟩

noncomputable def exercise15QuarterGroupDihedral :
    SemiNamedDihedral ℤ ≃* exercise15QuarterSymmetriesFromDihedral.range :=
  MonoidHom.ofInjective exercise15QuarterSymmetriesFromDihedral_injective

theorem exercise15QuarterSymmetriesOnto (f : Equiv.Perm ℝ)
    (member : f ∈ exercise15QuarterSymmetriesFromDihedral.range) :
    Set.BijOn f exercise15QuarterLattice exercise15QuarterLattice := by
  have mapsInto (g : Equiv.Perm ℝ) (hg : g ∈ exercise15QuarterSymmetriesFromDihedral.range) :
      Set.MapsTo g exercise15QuarterLattice exercise15QuarterLattice := by
    obtain ⟨p,rfl⟩ := hg
    apply (exercise15QuarterGroupContainsExactly _ ?_).mp ⟨p,rfl⟩
    change (∃ b, exercise15QuarterPermutation p.left.toAdd p.right.toAdd=exercise15Translation b) ∨
      ∃ b, exercise15QuarterPermutation p.left.toAdd p.right.toAdd=exercise15Reflection b
    have choices : p.right.toAdd=0 ∨ p.right.toAdd=1 := (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) _
    rcases choices with h | h
    · exact Or.inl ⟨(p.left.toAdd : ℝ),by simp [exercise15QuarterPermutation,h]⟩
    · exact Or.inr ⟨(p.left.toAdd : ℝ)+1/4,by simp [exercise15QuarterPermutation,h,show (1 : ZMod 2)≠0 by decide]⟩
  refine ⟨mapsInto f member,f.injective.injOn,?_⟩
  intro x hx
  exact ⟨f.symm x,mapsInto f⁻¹ ((exercise15QuarterSymmetriesFromDihedral.range).inv_mem member) hx,
    f.apply_symm_apply x⟩

theorem exercise15QuarterOnlyIdentityHasFixedPoint (f : Equiv.Perm ℝ)
    (member : f ∈ exercise15QuarterSymmetriesFromDihedral.range)
    (x : ℝ) (hx : x ∈ exercise15QuarterLattice) (fixed : f x=x) : f=1 := by
  obtain ⟨p,rfl⟩ := member
  change exercise15QuarterPermutation p.left.toAdd p.right.toAdd x=x at fixed
  have choices : p.right.toAdd=0 ∨ p.right.toAdd=1 := (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) _
  rcases choices with h | h
  · rw [exercise15QuarterPermutation,h,ite_eq_left rfl] at fixed
    have off : (p.left.toAdd : ℝ)=0 := (exercise15TranslationFixedPoint _ _).mp fixed
    change exercise15QuarterPermutation p.left.toAdd p.right.toAdd=1
    rw [exercise15QuarterPermutation,h,ite_eq_left rfl]
    have offInt : p.left.toAdd=0 := by exact_mod_cast off
    rw [offInt,Int.cast_zero]
    ext y
    rw [exercise15TranslationApply,add_zero]
    rfl
  · rw [exercise15QuarterPermutation,h,ite_eq_right (by decide : (1 : ZMod 2)≠0)] at fixed
    exact False.elim (exercise15ReflectionFixesNoLatticePoint p.left.toAdd x hx fixed)

end QuarterLattice

end

section

open Matrix

section RotationExercise

noncomputable def exercise16Rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ,-Real.sin θ; Real.sin θ,Real.cos θ]

noncomputable def exercise16RotationAt (θ : ℝ) (c x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  exercise16Rotation θ *ᵥ (x-c)+c

theorem exercise16RotationCompositionLinear (θ φ : ℝ) :
    exercise16Rotation θ * exercise16Rotation φ = exercise16Rotation (θ+φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exercise16Rotation,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_add,Real.sin_add] <;> ring

theorem exercise16RotationDeterminant (θ : ℝ) :
    (1-exercise16Rotation θ).det=2-2*Real.cos θ := by
  rw [Matrix.det_fin_two]
  simp [exercise16Rotation]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem exercise16RotationNontrivialDet (θ : ℝ) (nonperiodic : ¬ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=θ) :
    (1-exercise16Rotation θ).det ≠ 0 := by
  rw [exercise16RotationDeterminant]
  have cos : Real.cos θ ≠ 1 := mt (Real.cos_eq_one_iff θ).mp nonperiodic
  exact fun eq => cos (by linarith)

theorem exercise16AffineFixedPointEquation (θ : ℝ) (b x : Fin 2 → ℝ) :
    exercise16Rotation θ *ᵥ x + b = x ↔ (1-exercise16Rotation θ)*ᵥ x=b := by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  exact ⟨fun h => sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _)),
    fun h => ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _)).symm⟩

theorem exercise16AffineRotationUniqueFixedPoint (θ : ℝ)
    (nonperiodic : ¬ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=θ) (b : Fin 2 → ℝ) :
    ∃! c, exercise16Rotation θ *ᵥ c + b = c := by
  let M := (1-exercise16Rotation θ)
  have nonsing : IsUnit M.det := isUnit_iff_ne_zero.mpr (exercise16RotationNontrivialDet θ nonperiodic)
  refine ⟨M⁻¹ *ᵥ b,(exercise16AffineFixedPointEquation θ b _).mpr ?_,?_⟩
  · change M *ᵥ (M⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M nonsing,Matrix.one_mulVec]
  · intro c hc
    have eq : M *ᵥ c=b := (exercise16AffineFixedPointEquation θ b c).mp hc
    rw [← eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M nonsing,Matrix.one_mulVec]

theorem exercise16RotateAboutCentreByTranslation (θ : ℝ) (b c x : Fin 2 → ℝ)
    (fixed : exercise16Rotation θ *ᵥ c+b=c) :
    exercise16RotationAt θ c x = exercise16Rotation θ *ᵥ x+b := by
  have bEq := (exercise16AffineFixedPointEquation θ b c).mp fixed
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at bEq
  unfold exercise16RotationAt
  rw [Matrix.mulVec_sub,← bEq]
  abel

theorem exercise16CentreIsFixed (θ : ℝ) (c : Fin 2 → ℝ) :
    exercise16RotationAt θ c c=c := by
  unfold exercise16RotationAt
  rw [sub_self, Matrix.mulVec_zero,zero_add]

theorem exercise16RotationAtUniqueFixedPoint (θ : ℝ)
    (nonperiodic : ¬ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=θ) (c x : Fin 2 → ℝ)
    (fixed : exercise16RotationAt θ c x=x) : x=c := by
  let b := c-exercise16Rotation θ*ᵥ c
  have fixC : exercise16Rotation θ*ᵥ c+b=c := by change _+(_-_) = _; abel
  obtain ⟨z,_,unique⟩ := exercise16AffineRotationUniqueFixedPoint θ nonperiodic b
  exact (unique x ((exercise16RotateAboutCentreByTranslation θ b c x fixC).symm.trans fixed)).trans
    (unique c fixC).symm

theorem exercise16RotationProductAffine (θ φ : ℝ) (c d x : Fin 2 → ℝ) :
    exercise16RotationAt θ c (exercise16RotationAt φ d x) =
      exercise16Rotation (θ+φ)*ᵥ x+
        (exercise16Rotation θ*ᵥ (d-exercise16Rotation φ*ᵥ d)+(c-exercise16Rotation θ*ᵥ c)) := by
  unfold exercise16RotationAt
  rw [Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec,exercise16RotationCompositionLinear]
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,exercise16RotationCompositionLinear]
  abel

theorem exercise16NonperiodicProductRotation (θ φ : ℝ) (c d : Fin 2 → ℝ)
    (summed : ¬ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=θ+φ) :
    ∃ z, ∀ x, exercise16RotationAt θ c (exercise16RotationAt φ d x) =
      exercise16RotationAt (θ+φ) z x := by
  let b := exercise16Rotation θ*ᵥ (d-exercise16Rotation φ*ᵥ d)+(c-exercise16Rotation θ*ᵥ c)
  obtain ⟨z,hz,_⟩ := exercise16AffineRotationUniqueFixedPoint (θ+φ) summed b
  exact ⟨z,fun x => (exercise16RotationProductAffine θ φ c d x).trans
    (exercise16RotateAboutCentreByTranslation (θ+φ) b z x hz).symm⟩

theorem exercise16PeriodicRotationIsIdentity (θ : ℝ) (periodic : ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=θ) :
    exercise16Rotation θ=1 := by
  have cos := (Real.cos_eq_one_iff θ).mpr periodic
  have sin : Real.sin θ=0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exercise16Rotation,cos,sin]

private theorem exercise16RotationAtInjective (θ : ℝ) (c : Fin 2 → ℝ) :
    Function.Injective (exercise16RotationAt θ c) := by
  intro x y he
  unfold exercise16RotationAt at he
  have e := add_right_cancel he
  have back := congrArg (fun z => exercise16Rotation (-θ)*ᵥ z) e
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,exercise16RotationCompositionLinear,
    neg_add_cancel,exercise16PeriodicRotationIsIdentity 0 ⟨0,by simp⟩,Matrix.one_mulVec,Matrix.one_mulVec] at back
  exact sub_left_injective back

theorem exercise16PeriodicProductNonzeroTranslation (θ φ : ℝ) (c d : Fin 2 → ℝ)
    (different : c≠d) (phi : ¬ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=φ)
    (summed : ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=θ+φ) :
    ∃ b ≠ 0, ∀ x, exercise16RotationAt θ c (exercise16RotationAt φ d x) = x+b := by
  let b := exercise16Rotation θ*ᵥ (d-exercise16Rotation φ*ᵥ d)+(c-exercise16Rotation θ*ᵥ c)
  have translate (x) : exercise16RotationAt θ c (exercise16RotationAt φ d x)=x+b := by
    rw [exercise16RotationProductAffine,exercise16PeriodicRotationIsIdentity _ summed,Matrix.one_mulVec]
  refine ⟨b,?_ ,translate⟩
  intro bZero
  have e : exercise16RotationAt θ c (exercise16RotationAt φ d c) = exercise16RotationAt θ c c := by
    rw [translate,bZero,add_zero,exercise16CentreIsFixed]
  exact different (exercise16RotationAtUniqueFixedPoint φ phi d c (exercise16RotationAtInjective θ c e))

end RotationExercise

end

section

open Subgroup
open Arche.Lessons.Products.InternalSemidirectProducts
open scoped Pointwise

section TwoInvolutions

variable {G : Type*} [Group G] (a b : G)
local notation "c" => a*b
local notation "N" => zpowers c
local notation "H" => zpowers a

private theorem familyEx17SquareSubgroup (x : G) (sq : x^2=1) (y : G) :
    y∈zpowers x ↔ y=1 ∨ y=x := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [show (fun e : ℤ => x^e) k=x^k from rfl,← zpow_mod_orderOf]
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one sq) with o|o
    · simp [o]
    · rw [o]
      rcases (show k%2=0 ∨ k%2=1 by omega) with e|e
      · exact Or.inl (e ▸ zpow_zero _)
      · exact Or.inr (e ▸ zpow_one _)
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact mem_zpowers _

private theorem familyEx17Involutive (g : G) (ord : orderOf g=2) : g*g=1 := by
  simpa only [ord,pow_two] using pow_orderOf_eq_one g

theorem exercise17GeneratorInverts (oa : orderOf a=2) (ob : orderOf b=2) :
    a*c*a⁻¹=c⁻¹ := by
  have ia : a⁻¹=a := inv_eq_of_mul_eq_one_left (familyEx17Involutive a oa)
  have ib : b⁻¹=b := inv_eq_of_mul_eq_one_left (familyEx17Involutive b ob)
  calc
    _ = b*a := by rw [← mul_assoc,familyEx17Involutive a oa,one_mul,ia]
    _ = _ := by rw [mul_inv_rev,ia,ib]

theorem exercise17TwoInvolutionsInternal (oa : orderOf a=2) (ob : orderOf b=2)
    (generate : closure ({a,b} : Set G)=⊤) :
    (N : Subgroup G).Normal ∧ internalFactorises N H ∧ N ⊓ H=⊥ ∧
      (∀ x∈N, a*x*a⁻¹=x⁻¹) := by
  have ia : a⁻¹=a := inv_eq_of_mul_eq_one_left (familyEx17Involutive a oa)
  have inv := exercise17GeneratorInverts a b oa ob
  have bform : b=a*c := by rw [← mul_assoc,familyEx17Involutive a oa,one_mul]
  have cn : c∈normalizer (N : Set G) := le_normalizer (mem_zpowers _)
  have an : a∈normalizer (N : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change zpowers (a*c*a⁻¹)=N
    rw [inv,zpowers_inv]
  have normal : (N : Subgroup G).Normal := normalizer_eq_top_iff.mp (by
    apply top_unique
    rw [← generate,closure_le]
    have bn : b∈normalizer (N : Set G) :=
      (congrArg (fun x : G => x∈normalizer (N : Set G)) bform).mpr ((normalizer _).mul_mem an cn)
    exact Set.insert_subset_iff.mpr ⟨an,Set.singleton_subset_iff.mpr bn⟩)
  let : (N : Subgroup G).Normal := normal
  have join : H ⊔ N=⊤ := by
    apply top_unique
    rw [← generate,closure_le]
    have am : a∈H ⊔ N := (le_sup_left : H≤H ⊔ N) (mem_zpowers _)
    have cm : c∈H ⊔ N := (le_sup_right : N≤H ⊔ N) (mem_zpowers _)
    have bm := (congrArg (fun x : G => x∈H ⊔ N) bform).mpr ((H ⊔ N).mul_mem am cm)
    exact Set.insert_subset_iff.mpr ⟨am,Set.singleton_subset_iff.mpr bm⟩
  have full : internalFactorises N H := (internalFactorisesIffFullProduct N H).mpr (by
    rw [← set_mul_normal_comm (H : Set G) N,← Subgroup.mul_normal H N,join,coe_top])
  have noA : a∉N := by
    intro am
    obtain ⟨k,ek⟩ := mem_zpowers_iff.mp am
    have commute : Commute a c := (congrArg (fun x : G => Commute x c) ek).mp (Commute.zpow_self c k)
    have contra : c=c⁻¹ := by rw [commute.eq,mul_inv_cancel_right] at inv; exact inv
    have sq : c^2=1 := by
      rw [pow_two]
      exact (congrArg (c*·) contra).trans (mul_inv_cancel c)
    have a1 : a≠1 := fun e => by rw [e,orderOf_one] at oa; omega
    have ac : a=c := ((familyEx17SquareSubgroup c sq a).mp am).resolve_left a1
    have b1 : b=1 := bform.trans ((congrArg (a*·) ac.symm).trans (familyEx17Involutive a oa))
    rw [b1,orderOf_one] at ob
    omega
  have meet : N ⊓ H=⊥ := by
    apply bot_unique
    intro x h
    rcases (familyEx17SquareSubgroup a (by rw [pow_two]; exact familyEx17Involutive a oa) x).mp h.2 with e|e
    · exact mem_bot.mpr e
    · exact (noA (e ▸ h.1)).elim
  exact ⟨normal,full,meet,fun x hx => by
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hx
    have e := map_zpow (MulAut.conj a).toMonoidHom c k
    change a*c^k*a⁻¹=(a*c*a⁻¹)^k at e
    rw [inv,inv_zpow] at e
    exact e⟩

open DihedralGroup

noncomputable def exercise17DihedralFromTwoInvolutions (oa : orderOf a=2) (ob : orderOf b=2)
    (generate : closure ({a,b} : Set G)=⊤) : DihedralGroup (orderOf c) ≃* G := by
  obtain ⟨_,full,meet,inverts⟩ := exercise17TwoInvolutionsInternal a b oa ob generate
  let D := ZMod (orderOf c)
  let gen : N := ⟨c,mem_zpowers _⟩
  have generated (n : N) : n∈zpowers gen := by
    obtain ⟨k,e⟩ := mem_zpowers_iff.mp n.property
    exact ⟨k,Subtype.ext e⟩
  let ρ : Multiplicative D ≃* N := zmodMulEquivOfGenerator generated (Nat.card_zpowers c)
  let rot := (N : Subgroup G).subtype.comp ρ.toMonoidHom
  let x (i : D) := rot (Multiplicative.ofAdd i)
  have xadd (i j : D) : x (i+j)=x i*x j := rot.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)
  have xneg (i : D) : x (-i)=(x i)⁻¹ := rot.map_inv (Multiplicative.ofAdd i)
  have x0 : x 0=1 := rot.map_one
  have xa (i : D) : x i*a=a*x (-i) := by
    have e := inverts (x i) (ρ (Multiplicative.ofAdd i)).property
    rw [xneg]
    calc
      _ = a*(a*x i*a⁻¹)*a*a := by
        simp only [← mul_assoc,familyEx17Involutive a oa,one_mul,inv_mul_cancel_right]
      _ = _ := by rw [e,mul_assoc (a*(x i)⁻¹),familyEx17Involutive a oa,mul_one]
  have xcomm (i j : D) : x i*x j=x j*x i := by rw [← xadd,← xadd,add_comm]
  let f : DihedralGroup (orderOf c) →* G :=
    { toFun := fun g => match g with | r i => x i | sr i => a*x i
      map_one' := x0
      map_mul' := by
        intro g h
        cases g with
        | r i =>
          cases h with
          | r j => exact xadd i j
          | sr j =>
            change a*x (j-i)=x i*(a*x j)
            rw [sub_eq_add_neg,xadd,← mul_assoc (x i) a,xa,mul_assoc a,xcomm j (-i)]
        | sr i =>
          cases h with
          | r j =>
            change a*x (i+j)=(a*x i)*x j
            rw [xadd,mul_assoc]
          | sr j =>
            change x (j-i)=(a*x i)*(a*x j)
            rw [sub_eq_add_neg,xadd,← mul_assoc (a*x i) a,mul_assoc a (x i) a,xa,
              ← mul_assoc a a,familyEx17Involutive a oa,one_mul,xcomm j (-i)] }

  have injRot : Function.Injective x := fun i j eq =>
    Multiplicative.ofAdd.injective (ρ.injective (Subtype.ext eq))
  have an : a∉N := by
    intro mem
    have e : a∈N ⊓ H := ⟨mem,mem_zpowers _⟩
    rw [meet,mem_bot] at e
    rw [e,orderOf_one] at oa
    omega
  have noMixed (i j : D) : x i≠a*x j := by
    intro e
    apply an
    have first : x i∈N := (ρ (Multiplicative.ofAdd i)).property
    have second : x j∈N := (ρ (Multiplicative.ofAdd j)).property
    have mem := (N : Subgroup G).mul_mem first ((N : Subgroup G).inv_mem second)
    rwa [e,mul_inv_cancel_right] at mem
  have inj : Function.Injective f := by
    intro g h eq
    cases g with
    | r i =>
      cases h with
      | r j => exact congrArg r (injRot eq)
      | sr j => exact (noMixed i j eq).elim
    | sr i =>
      cases h with
      | r j => exact (noMixed j i eq.symm).elim
      | sr j => exact congrArg sr (injRot (mul_left_cancel eq))
  have surj : Function.Surjective f := by
    intro g
    obtain ⟨u,v,rfl⟩ := full g
    obtain ⟨i,hi⟩ := ρ.surjective u
    have shift : x i.toAdd=u.val := congrArg Subtype.val hi
    rcases (familyEx17SquareSubgroup a (by rw [pow_two]; exact familyEx17Involutive a oa) v.val).mp v.property with e|e
    · exact ⟨r i.toAdd,by change x i.toAdd=u.val*v.val; rw [shift,e,mul_one]⟩
    · exact ⟨sr (-i.toAdd),by change a*x (-i.toAdd)=u.val*v.val; rw [e,← shift,xa]⟩
  exact MulEquiv.ofBijective f ⟨inj,surj⟩

theorem exercise17InfiniteCase (oa : orderOf a=2) (ob : orderOf b=2)
    (generate : closure ({a,b} : Set G)=⊤) (infinite : ¬ IsOfFinOrder c) :
    Nonempty (DihedralGroup 0 ≃* G) :=
  ⟨(orderOf_eq_zero_iff.mpr infinite) ▸ exercise17DihedralFromTwoInvolutions a b oa ob generate⟩

private def exercise17ReduceInfinite (n : ℕ) : DihedralGroup 0 →* DihedralGroup n :=
  let red := ZMod.castHom (dvd_zero n) (ZMod n)
  { toFun := fun g => match g with
      | r k => r (red k)
      | sr k => sr (red k)
    map_one' := by change r (red 0)=r 0; rw [map_zero]
    map_mul' := by
      intro g h
      cases g with
      | r i =>
        cases h with
        | r j => exact congrArg r (map_add red i j)
        | sr j => exact congrArg sr (map_sub red j i)
      | sr i =>
        cases h with
        | r j => exact congrArg sr (map_add red i j)
        | sr j => exact congrArg r (map_sub red j i) }

theorem exercise17AlwaysAnInfiniteDihedralQuotient (oa : orderOf a=2) (ob : orderOf b=2)
    (generate : closure ({a,b} : Set G)=⊤) :
    ∃ f : DihedralGroup 0 →* G, Function.Surjective f := by
  let e := exercise17DihedralFromTwoInvolutions a b oa ob generate
  let f := exercise17ReduceInfinite (orderOf c)
  have onto : Function.Surjective f := by
    intro g
    cases g with
    | r i =>
      obtain ⟨k,rfl⟩ := ZMod.castHom_surjective (dvd_zero (orderOf c)) i
      exact ⟨r k,rfl⟩
    | sr i =>
      obtain ⟨k,rfl⟩ := ZMod.castHom_surjective (dvd_zero (orderOf c)) i
      exact ⟨sr k,rfl⟩
  exact ⟨e.toMonoidHom.comp f,e.surjective.comp onto⟩

theorem exercise17SmallOrders (oa : orderOf a=2) (ob : orderOf b=2)
    (generate : closure ({a,b} : Set G)=⊤) :
    (orderOf c=1 ↔ a=b) ∧ (orderOf c=1 → Nat.card G=2) ∧
      (orderOf c=2 → a≠b ∧ a*b=b*a ∧ IsKleinFour G) := by
  have invA : a⁻¹=a := inv_eq_of_mul_eq_one_left (familyEx17Involutive a oa)
  have iffOne : orderOf c=1 ↔ a=b := by rw [orderOf_eq_one_iff,mul_eq_one_iff_inv_eq,invA]
  have size := (Nat.card_congr (exercise17DihedralFromTwoInvolutions a b oa ob generate).toEquiv).symm.trans
    DihedralGroup.nat_card
  refine ⟨iffOne,fun h => by rw [size,h],fun h => ⟨fun ne => by
    have e := iffOne.mpr ne
    omega,?_,?_⟩⟩
  · have invC : c⁻¹=c := inv_eq_of_mul_eq_one_left (familyEx17Involutive c h)
    have invB : b⁻¹=b := inv_eq_of_mul_eq_one_left (familyEx17Involutive b ob)
    simpa only [mul_inv_rev,invB,invA] using invC.symm
  · have e : DihedralGroup 2 ≃* G := by
      rw [← h]
      exact exercise17DihedralFromTwoInvolutions a b oa ob generate
    have all (x : G) : x^2=1 := by
      obtain ⟨y,rfl⟩ := e.surjective x
      rw [← map_pow,(by decide : ∀ y : DihedralGroup 2, y^2=1) y,map_one]
    have d := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr all
    have exponent := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left (fun o => by
      have da := Monoid.order_dvd_exponent a
      rw [oa,o] at da
      exact (by decide : ¬ ((2 : ℕ)∣1)) da)
    exact ⟨by rw [size,h],exponent⟩

end TwoInvolutions

end

section

open Subgroup
open scoped commutatorElement

private theorem familyEx18Commutator {G : Type*} [Group G] (x y : G) : ⁅x,y⁆∈commutator G := by
  rw [commutator_def]
  exact commutator_mem_commutator (mem_top x) (mem_top y)

private theorem familyEx18UpperByAbelianQuotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative (G ⧸ N)] : commutator G≤N := by
  rw [← QuotientGroup.ker_mk' N]
  exact Group.Abelianization.commutator_le_ker _

section DerivedDihedral

open DihedralGroup

variable (n : ℕ)

abbrev exercise18EvenRotations := zpowers ((r (1 : ZMod n))^2)

private theorem familyEx18EvenRotationMem (i : ZMod n) :
    r (2*i)∈exercise18EvenRotations n := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
  exact ⟨k,by change ((r (1 : ZMod n))^2 : DihedralGroup n)^k=_; rw [← zpow_natCast,← zpow_mul,r_one_zpow]; push_cast; rfl⟩

theorem exercise18EvenRotationsNormal : (exercise18EvenRotations n).Normal := by
  constructor
  intro x hx g
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hx
  have e : ((r (1 : ZMod n))^2 : DihedralGroup n)^k=r (2*(k : ZMod n)) := by
    rw [← zpow_natCast,← zpow_mul,r_one_zpow]
    push_cast
    rfl
  rw [e]
  cases g with
  | r i =>
    simp only [inv_r,r_mul_r]
    have h : i+2*(k : ZMod n)+(-i)=2*(k : ZMod n) := by ring
    rw [h]
    exact familyEx18EvenRotationMem n _
  | sr i =>
    simp only [inv_sr,sr_mul_r,sr_mul_sr]
    have h : i-(i+2*(k : ZMod n))=2*(-(k : ZMod n)) := by ring
    rw [h]
    exact familyEx18EvenRotationMem n _

private local instance : (exercise18EvenRotations n).Normal := exercise18EvenRotationsNormal n

theorem exercise18DihedralQuotientSize (large : 3≤n) :
    Nat.card (DihedralGroup n ⧸ exercise18EvenRotations n)=2*n.gcd 2 := by
  let : NeZero n := ⟨by omega⟩
  have card : Nat.card (exercise18EvenRotations n)=n/n.gcd 2 := by
    rw [Nat.card_zpowers,orderOf_pow,orderOf_r_one]
  have idx := (exercise18EvenRotations n).card_mul_index
  rw [card,index_eq_card,DihedralGroup.nat_card] at idx
  have dvd := Nat.gcd_dvd_left n 2
  have p := Nat.div_mul_cancel dvd
  exact Nat.eq_of_mul_eq_mul_left (by
    have := Nat.gcd_le_left 2 (show 0<n by omega)
    exact Nat.div_pos this (Nat.gcd_pos_of_pos_left 2 (by omega))) (idx.trans (by
      calc
        _ = 2*((n/n.gcd 2)*n.gcd 2) := congrArg (2*·) p.symm
        _ = (n/n.gcd 2)*(2*n.gcd 2) := by ring))

theorem exercise18DihedralDerived (large : 3≤n) :
    commutator (DihedralGroup n)=exercise18EvenRotations n ∧
    (Odd n → Nat.card (DihedralGroup n ⧸ exercise18EvenRotations n)=2) ∧
    (Even n → Nat.card (DihedralGroup n ⧸ exercise18EvenRotations n)=4) ∧
    (∀ x : DihedralGroup n ⧸ exercise18EvenRotations n, x^2=1) := by
  have order := exercise18DihedralQuotientSize n large
  have sizes : Nat.card (DihedralGroup n ⧸ exercise18EvenRotations n)=2 ∨
      Nat.card (DihedralGroup n ⧸ exercise18EvenRotations n)=4 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right n 2) with g|g <;> simp [order,g]
  have comm : IsMulCommutative (DihedralGroup n ⧸ exercise18EvenRotations n) := by
    rcases sizes with c|c
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (isCyclic_of_prime_card c).isMulCommutative
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) c
  let : IsMulCommutative (DihedralGroup n ⧸ exercise18EvenRotations n) := comm
  have lower : exercise18EvenRotations n≤commutator (DihedralGroup n) := by
    apply zpowers_le.mpr
    have observed := familyEx18Commutator (sr (0 : ZMod n)) (r (1 : ZMod n))
    have calcEq : ⁅sr (0 : ZMod n),r (1 : ZMod n)⁆=((r (1 : ZMod n))^2)⁻¹ := by
      simp only [commutatorElement_def,inv_sr,inv_r,sr_mul_r,sr_mul_sr,r_mul_r,pow_two]
      congr 1
      ring
    rw [calcEq,inv_mem_iff] at observed
    exact observed
  refine ⟨le_antisymm (familyEx18UpperByAbelianQuotient _) lower,?_,?_,?_⟩
  · intro odd
    rw [order,odd.coprime_two_right.gcd_eq_one,mul_one]
  · intro even
    have d : 2∣n := even_iff_two_dvd.mp even
    rw [order,Nat.gcd_eq_right d]
  · intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (exercise18EvenRotations n) q
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    cases g with
    | r i =>
      rw [pow_two,r_mul_r,← two_mul]
      exact familyEx18EvenRotationMem n i
    | sr i =>
      rw [pow_two,sr_mul_sr,sub_self]
      exact one_mem _

theorem exercise18EvenDihedralKleinQuotient (large : 3≤n) (even : Even n) :
    IsKleinFour (DihedralGroup n ⧸ exercise18EvenRotations n) := by
  let G := DihedralGroup n ⧸ exercise18EvenRotations n
  have data := exercise18DihedralDerived n large
  have cf : Nat.card G=4 := data.2.2.1 even
  have d : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr data.2.2.2
  have e := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left (fun h => by
    let : Subsingleton G := Monoid.exp_eq_one_iff.mp h
    have le : Nat.card G≤Nat.card Unit := Nat.card_le_card_of_injective (fun _ : G => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    have one : Nat.card Unit=1 := Nat.card_eq_fintype_card.trans (by decide)
    rw [one] at le
    omega)
  exact ⟨cf,e⟩

end DerivedDihedral

section DerivedAffine

open Arche.Lessons.Products.SemidirectProducts

variable (F : Type*) [Field F]

abbrev exercise18AffineTranslations :=
  (SemidirectProduct.rightHom : SemiNamedAffine F →* Fˣ).ker

theorem exercise18AffineTranslationCommutator (a : Fˣ) (b : F) :
    ⁅semiNamedAffinePair F 0 a,semiNamedAffinePair F b 1⁆=semiNamedAffinePair F (((a : F)-1)*b) 1 := by
  let s := semiNamedAffinePair F 0 a
  let t := semiNamedAffinePair F b 1
  have sInv : s⁻¹=semiNamedAffinePair F 0 a⁻¹ := by
    apply inv_eq_of_mul_eq_one_left
    change semiNamedAffinePair F 0 a⁻¹*semiNamedAffinePair F 0 a=1
    rw [semiNamedAffinePair_mul,mul_zero,add_zero,inv_mul_cancel]
    rfl
  have tInv : t⁻¹=semiNamedAffinePair F (-b) 1 := by
    apply inv_eq_of_mul_eq_one_left
    change semiNamedAffinePair F (-b) 1 * semiNamedAffinePair F b 1=1
    rw [semiNamedAffinePair_mul,Units.val_one,one_mul,neg_add_cancel,one_mul]
    rfl
  change s*t*s⁻¹*t⁻¹=_
  rw [sInv,tInv]
  dsimp only [s,t]
  simp only [semiNamedAffinePair_mul,zero_add,mul_one,mul_zero,add_zero,mul_inv_cancel,one_mul,Units.val_one]
  congr 1
  ring

theorem exercise18AffineDerivedOfNonidentityUnit (a : Fˣ) (ha : a≠1) :
    commutator (SemiNamedAffine F)=exercise18AffineTranslations F := by
  apply le_antisymm (Group.Abelianization.commutator_le_ker _)
  rintro ⟨b,c⟩ hc
  change c=1 at hc
  subst c
  have nz : (a : F)-1≠0 := sub_ne_zero.mpr (fun e => ha (Units.ext e))
  have mem := familyEx18Commutator (semiNamedAffinePair F 0 a)
    (semiNamedAffinePair F (b.toAdd/((a : F)-1)) 1)
  rw [exercise18AffineTranslationCommutator,mul_div_cancel₀ _ nz] at mem
  exact mem

theorem exercise18AffineFiniteQuotient (a : Fˣ) (ha : a≠1) [Finite F] :
    Nat.card (SemiNamedAffine F ⧸ commutator (SemiNamedAffine F))=Nat.card F-1 := by
  have normal := exercise18AffineDerivedOfNonidentityUnit F a ha
  have e : (SemiNamedAffine F ⧸ commutator (SemiNamedAffine F)) ≃* Fˣ :=
    (QuotientGroup.quotientMulEquivOfEq normal).trans (QuotientGroup.quotientKerEquivOfSurjective
      (SemidirectProduct.rightHom : SemiNamedAffine F →* Fˣ) (fun u => ⟨semiNamedAffinePair F 0 u,rfl⟩))
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_units F)

theorem exercise18AffineOrderTwo [Finite F] (size : Nat.card F=2) :
    commutator (SemiNamedAffine F)=⊥ ∧
      Nat.card (SemiNamedAffine F ⧸ commutator (SemiNamedAffine F))=2 := by
  have card : Nat.card (SemiNamedAffine F)=2 := by
    rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
    have units : Nat.card Fˣ=1 := (Nat.card_units F).trans (by rw [size])
    change Nat.card (Multiplicative F)*Nat.card Fˣ=2
    rw [units]
    exact (mul_one _).trans size
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (SemiNamedAffine F) := isCyclic_of_prime_card card
  let : IsMulCommutative (SemiNamedAffine F) := ‹IsCyclic (SemiNamedAffine F)›.isMulCommutative
  have eq : commutator (SemiNamedAffine F)=⊥ := by
    apply bot_unique
    exact (Group.Abelianization.commutator_le_ker (MonoidHom.id _)).trans (MonoidHom.ker_id.le)
  exact ⟨eq,(Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq eq).trans
    QuotientGroup.quotientBot).toEquiv).trans card⟩

theorem exercise18AffineDerivedFiniteAtLeastThree [Finite F] (size : 3≤Nat.card F) :
    commutator (SemiNamedAffine F)=exercise18AffineTranslations F ∧
      Nat.card (SemiNamedAffine F ⧸ commutator (SemiNamedAffine F))=Nat.card F-1 := by
  let : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨a,ha⟩ := exists_ne (1 : Fˣ)
  exact ⟨exercise18AffineDerivedOfNonidentityUnit F a ha,exercise18AffineFiniteQuotient F a ha⟩

end DerivedAffine
section DerivedSymmetric

open Equiv Equiv.Perm

private theorem familyEx18SwapCommutator {X : Type*} [DecidableEq X] (x y z : X)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ⁅swap x y,swap x z⁆=swap x y*swap y z := by
  apply Equiv.Perm.ext
  intro u
  by_cases ux : u=x
  · subst u
    simp [commutatorElement_def,swap_apply_def,xy,xz,Ne.symm xz,Ne.symm yz]
  by_cases uy : u=y
  · subst u
    simp [commutatorElement_def,swap_apply_def,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  by_cases uz : u=z
  · subst u
    simp [commutatorElement_def,swap_apply_def,yz,Ne.symm xy]
  simp [commutatorElement_def,swap_apply_def,ux,uy,uz]

theorem exercise18SymmetricDerived (n : ℕ) (large : 2≤n) :
    commutator (Perm (Fin n))=alternatingGroup (Fin n) ∧
      Nat.card (Perm (Fin n) ⧸ commutator (Perm (Fin n)))=2 := by
  let : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => by simp at e⟩⟩
  have idx : (alternatingGroup (Fin n)).index=2 := alternatingGroup.index_eq_two
  have upper : commutator (Perm (Fin n))≤alternatingGroup (Fin n) :=
    Group.Abelianization.commutator_le_ker Equiv.Perm.sign
  have eq : commutator (Perm (Fin n))=alternatingGroup (Fin n) := by
    apply le_antisymm upper
    by_cases three : 3≤n
    · let x : Fin n := ⟨0,by omega⟩
      let y : Fin n := ⟨1,by omega⟩
      let z : Fin n := ⟨2,by omega⟩
      have xy : x≠y := fun e => by simp [x,y] at e
      have xz : x≠z := fun e => by simp [x,z] at e
      have yz : y≠z := fun e => by simp [y,z] at e
      let σ := ⁅swap x y,swap x z⁆
      have c : σ.IsThreeCycle := by
        change (swap x y*swap x z*(swap x y)⁻¹*(swap x z)⁻¹).IsThreeCycle
        rw [swap_inv,swap_inv,mul_assoc (swap x y * swap x z)]
        exact (isThreeCycle_swap_mul_swap_same xy xz yz).isThreeCycle_sq
      rw [← closure_three_cycles_eq_alternating,closure_le]
      intro τ ht
      have conj : IsConj σ τ := isConj_of_cycleType_eq (c.cycleType.trans ht.cycleType.symm)
      obtain ⟨g,hg⟩ := isConj_iff.mp conj
      exact hg ▸ (inferInstance : (commutator (Perm (Fin n))).Normal).conj_mem _
        (familyEx18Commutator (swap x y) (swap x z)) g
    · have n2 : n=2 := by omega
      subst n
      have size : Nat.card (alternatingGroup (Fin 2))=1 := Nat.card_eq_fintype_card.trans (by decide)
      rw [Subgroup.card_eq_one.mp size]
      exact bot_le
  exact ⟨eq,(Nat.card_congr (QuotientGroup.quotientMulEquivOfEq eq).toEquiv).trans
    ((alternatingGroup (Fin n)).index_eq_card.symm.trans idx)⟩

end DerivedSymmetric

end

section

open Subgroup Equiv
open Arche.Lessons.Products.SemidirectProducts

section PrimeCycleNormalizer

variable (p : ℕ) [Fact (Nat.Prime p)]

def familyEx19TranslationHom : Multiplicative (ZMod p) →* Perm (ZMod p) :=
  (semiNamedToAffinePerm (ZMod p)).comp SemidirectProduct.inl

abbrev familyEx19Step := familyEx19TranslationHom p (Multiplicative.ofAdd 1)
abbrev exercise19Translations := zpowers (familyEx19Step p)

private theorem familyEx19Translation (b x : ZMod p) :
    familyEx19TranslationHom p (Multiplicative.ofAdd b) x=x+b := by
  change (1 : ZMod p)*x+b=x+b
  rw [one_mul]

private theorem familyEx19TranslationInjective : Function.Injective (familyEx19TranslationHom p) := by
  intro a b eq
  have e := congrArg (fun q : Perm (ZMod p) => q 0) eq
  change familyEx19TranslationHom p (Multiplicative.ofAdd a.toAdd) 0=
    familyEx19TranslationHom p (Multiplicative.ofAdd b.toAdd) 0 at e
  rw [familyEx19Translation,familyEx19Translation,zero_add,zero_add] at e
  exact Multiplicative.toAdd.injective e

theorem exercise19CyclicTranslations :
    exercise19Translations p=(familyEx19TranslationHom p).range := by
  have pow (k : ℤ) : (Multiplicative.ofAdd (1 : ZMod p))^k=Multiplicative.ofAdd (k : ZMod p) := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow,zsmul_eq_mul]
  ext g
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,map_zpow _ _ _⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective a.toAdd
    exact ⟨k,by change (familyEx19Step p)^k=familyEx19TranslationHom p a; rw [← map_zpow,pow,hk]; rfl⟩

theorem exercise19TranslationsHavePrimeOrder :
    Nat.card (exercise19Translations p)=p ∧ orderOf (familyEx19Step p)=p := by
  have o : orderOf (familyEx19Step p)=p :=
    (orderOf_injective _ (familyEx19TranslationInjective p) _).trans (ZMod.addOrderOf_one p)
  exact ⟨(Nat.card_zpowers _).trans o,o⟩

theorem exercise19AffineNormalizesTranslations :
    SemiNamedAffineMaps (ZMod p) ≤ Subgroup.normalizer (exercise19Translations p : Set (Perm (ZMod p))) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨f,rfl⟩ _ hg
  rw [exercise19CyclicTranslations] at hg ⊢
  obtain ⟨a,rfl⟩ := hg
  refine ⟨Multiplicative.ofAdd ((f.right : ZMod p)*a.toAdd),?_⟩
  apply Equiv.Perm.ext
  intro x
  change familyEx19TranslationHom p (Multiplicative.ofAdd ((f.right : ZMod p)*a.toAdd)) x =
    (f.right : ZMod p)*(familyEx19TranslationHom p (Multiplicative.ofAdd a.toAdd)
      ((↑f.right⁻¹ : ZMod p)*(x-f.left.toAdd)))+f.left.toAdd
  rw [familyEx19Translation,familyEx19Translation,mul_add,← mul_assoc,Units.mul_inv,one_mul]
  ring

theorem exercise19NormalizerByRecurrence :
    Subgroup.normalizer (exercise19Translations p : Set (Perm (ZMod p))) = SemiNamedAffineMaps (ZMod p) := by
  apply le_antisymm ?_ (exercise19AffineNormalizesTranslations p)
  intro g norm
  have mem : g*familyEx19Step p*g⁻¹∈exercise19Translations p :=
    (Subgroup.mem_normalizer_iff.mp norm _).mp (mem_zpowers _)
  rw [exercise19CyclicTranslations] at mem
  obtain ⟨a,e⟩ := mem
  have nonzero : a.toAdd≠0 := by
    intro e0
    have eA : a=1 := Multiplicative.toAdd.injective e0
    rw [eA,map_one] at e
    have eq1 : familyEx19Step p=1 := by
      have m := congrArg (fun h : Perm (ZMod p) => g⁻¹*h*g) e
      simpa only [one_mul,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using m.symm
    have o := (exercise19TranslationsHavePrimeOrder p).2
    rw [eq1,orderOf_one] at o
    exact (Fact.out : Nat.Prime p).ne_one o.symm
  have advance : g*familyEx19Step p=familyEx19TranslationHom p a*g := by
    rw [e,inv_mul_cancel_right]
  have next (x : ZMod p) : g (x+1)=g x+a.toAdd := by
    have eq := congrArg (fun h : Perm (ZMod p) => h x) advance
    change g (familyEx19Step p x)=familyEx19TranslationHom p (Multiplicative.ofAdd a.toAdd) (g x) at eq
    simpa only [familyEx19Translation] using eq
  have formula (k : ℕ) : g (k : ZMod p)=(k : ZMod p)*a.toAdd+g 0 := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [Nat.cast_succ,next,h]
      ring
  let A := Units.mk0 a.toAdd nonzero
  refine ⟨semiNamedAffinePair (ZMod p) (g 0) A,?_⟩
  apply Equiv.Perm.ext
  intro x
  change a.toAdd*x+g 0=g x
  let k := x.val
  have ke : (k : ZMod p)=x := ZMod.natCast_zmod_val x
  rw [← ke]
  rw [formula,mul_comm]

theorem exercise19NormalizerOrder :
    Nat.card (Subgroup.normalizer (exercise19Translations p : Set (Perm (ZMod p))))=p*(p-1) := by
  rw [exercise19NormalizerByRecurrence,← Nat.card_congr (semiNamedAffineGroupByComposition (ZMod p)).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,Nat.card_units]
  change Nat.card (ZMod p)*(Nat.card (ZMod p)-1)=_
  rw [Nat.card_zmod]

end PrimeCycleNormalizer

end

section

open Subgroup Equiv
open Arche.Lessons.Products.SemidirectProducts
open scoped Pointwise

section CountingPrimeCycles

variable (p : ℕ) [Fact (Nat.Prime p)]

private abbrev FamilyEx19S := Perm (ZMod p)
private abbrev FamilyEx19Cycle := {w : FamilyEx19S p // orderOf w=p}
private abbrev FamilyEx19Subgroup := {H : Subgroup (FamilyEx19S p) // Nat.card H=p}

private theorem familyEx19PermCard : Nat.card (FamilyEx19S p)=p.factorial := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,ZMod.card]

private theorem familyEx19CompareCycleTypes (w : FamilyEx19S p) (ord : orderOf w=p) :
    w.cycleType={p} := by
  have cycle := Equiv.Perm.isCycle_of_prime_order'' (σ := w) (by rw [ZMod.card]; exact Fact.out)
    (by rw [ZMod.card]; exact ord)
  rw [cycle.cycleType,← cycle.orderOf,ord]

private theorem familyEx19AllPrimeCyclesConjugate (w : FamilyEx19S p) (ord : orderOf w=p) :
    ∃ g : FamilyEx19S p, g*familyEx19Step p*g⁻¹=w := by
  apply isConj_iff.mp
  apply Equiv.Perm.isConj_of_cycleType_eq
  rw [familyEx19CompareCycleTypes p w ord,
    familyEx19CompareCycleTypes p (familyEx19Step p) (exercise19TranslationsHavePrimeOrder p).2]

private abbrev FamilyEx19FixOrigin := {w : FamilyEx19S p // w 0=0}

omit [Fact (Nat.Prime p)] in
private theorem familyEx19OrderOfConjugate (g w : FamilyEx19S p) :
    orderOf (g*w*g⁻¹)=orderOf w :=
  MulEquiv.orderOf_eq (MulAut.conj g) w

private theorem familyEx19CommutesStepFixedOriginIdentity (g : FamilyEx19S p)
    (commute : g*familyEx19Step p=familyEx19Step p*g) (fix : g 0=0) : g=1 := by
  have next (x : ZMod p) : g (x+1)=g x+1 := by
    have e := congrArg (fun w : FamilyEx19S p => w x) commute
    change g (familyEx19Step p x)=familyEx19Step p (g x) at e
    simpa only [familyEx19Translation] using e
  have nat (n : ℕ) : g n=n := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using fix
    | succ n ih => rw [Nat.cast_succ,next,ih]
  apply Equiv.Perm.ext
  intro x
  have e := nat x.val
  change g x=x
  rwa [ZMod.natCast_zmod_val] at e

noncomputable def exercise19BasedCycleEnumeration : FamilyEx19FixOrigin p ≃ FamilyEx19Cycle p := by
  let f (g : FamilyEx19FixOrigin p) : FamilyEx19Cycle p :=
    ⟨g.val*familyEx19Step p*g.val⁻¹,(familyEx19OrderOfConjugate p g.val _).trans
      (exercise19TranslationsHavePrimeOrder p).2⟩
  apply Equiv.ofBijective f
  constructor
  · intro g h eq
    have e := congrArg Subtype.val eq
    change g.val*familyEx19Step p*g.val⁻¹=h.val*familyEx19Step p*h.val⁻¹ at e
    have comm : (h.val⁻¹*g.val)*familyEx19Step p=familyEx19Step p*(h.val⁻¹*g.val) := by
      have move := congrArg (fun w : FamilyEx19S p => h.val⁻¹*w*g.val) e
      simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul,inv_mul_cancel_left] using move
    have fix : (h.val⁻¹*g.val) 0=0 := by
      change h.val.symm (g.val 0)=0
      rw [g.property]
      exact h.val.symm_apply_eq.mpr h.property.symm
    exact Subtype.ext (eq_of_inv_mul_eq_one (familyEx19CommutesStepFixedOriginIdentity p _ comm fix)).symm
  · intro w
    obtain ⟨g,e⟩ := familyEx19AllPrimeCyclesConjugate p w.val w.property
    let d := familyEx19TranslationHom p (Multiplicative.ofAdd (g.symm 0))
    let fixed := g*d
    have fix : fixed 0=0 := by
      change g (d 0)=0
      dsimp only [d]
      rw [familyEx19Translation,zero_add,g.apply_symm_apply]
    have comm : d*familyEx19Step p=familyEx19Step p*d := by
      change familyEx19TranslationHom p (Multiplicative.ofAdd (g.symm 0)) *
        familyEx19TranslationHom p (Multiplicative.ofAdd 1) =
        familyEx19TranslationHom p (Multiplicative.ofAdd 1) *
        familyEx19TranslationHom p (Multiplicative.ofAdd (g.symm 0))
      let z := Multiplicative.ofAdd (g.symm 0)
      let o := Multiplicative.ofAdd (1 : ZMod p)
      let h := familyEx19TranslationHom p
      exact ((h.map_mul z o).symm.trans (congrArg h (mul_comm z o))).trans (h.map_mul o z)

    have cent : d*familyEx19Step p*d⁻¹=familyEx19Step p := by rw [comm,mul_inv_cancel_right]
    refine ⟨⟨fixed,fix⟩,Subtype.ext ?_⟩
    change (g*d)*familyEx19Step p*(g*d)⁻¹=w.val
    calc
      _ = g*(d*familyEx19Step p*d⁻¹)*g⁻¹ := by group
      _ = w.val := by rw [cent,e]

theorem exercise19NumberPrimeCycles : Nat.card (FamilyEx19Cycle p)=(p-1).factorial := by
  rw [← Nat.card_congr (exercise19BasedCycleEnumeration p)]
  let e1 : Perm {x : ZMod p // x≠0} ≃ {g : FamilyEx19S p // ∀ x : ZMod p, ¬ x≠0 → g x=x} :=
    Perm.subtypeEquivSubtypePerm (·≠0)
  let e2 : {g : FamilyEx19S p // ∀ x : ZMod p, ¬ x≠0 → g x=x} ≃ FamilyEx19FixOrigin p :=
    Equiv.subtypeEquivProp (funext fun g => propext ⟨fun h => h 0 (by simp),fun h x nx => by
      have := not_ne_iff.mp nx
      subst x
      exact h⟩)
  rw [← Nat.card_congr (e1.trans e2),Nat.card_eq_fintype_card,Fintype.card_perm,
    Fintype.card_subtype_compl (· = (0 : ZMod p)),Fintype.card_subtype_eq,ZMod.card]

private theorem familyEx19GeneratorInPrimeSubgroup (H : FamilyEx19Subgroup p)
    (x : H.val) (ne : x≠1) :
    orderOf (x : FamilyEx19S p)=p ∧ zpowers (x : FamilyEx19S p)=H.val := by
  have d : orderOf (x : FamilyEx19S p)∣p := (H.val.orderOf_dvd_natCard x.property).trans (dvd_of_eq H.property)
  have ord := ((Nat.dvd_prime (Fact.out : Nat.Prime p)).mp d).resolve_left
    (fun h => ne (Subtype.ext (orderOf_eq_one_iff.mp h)))
  exact ⟨ord,eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    (by rw [Nat.card_zpowers,ord,H.property])⟩

noncomputable def exercise19PartitionPrimeCycles :
    (Σ H : FamilyEx19Subgroup p, {x : H.val // x≠1}) ≃ FamilyEx19Cycle p := by
  let f (z : Σ H : FamilyEx19Subgroup p, {x : H.val // x≠1}) : FamilyEx19Cycle p :=
    ⟨z.snd.val.val,(familyEx19GeneratorInPrimeSubgroup p z.fst z.snd.val z.snd.property).1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨A,x⟩ ⟨B,y⟩ e
    have eq : x.val.val=y.val.val := congrArg Subtype.val e
    have same : A=B := Subtype.ext ((familyEx19GeneratorInPrimeSubgroup p A _ x.property).2.symm.trans
      ((congrArg zpowers eq).trans (familyEx19GeneratorInPrimeSubgroup p B _ y.property).2))
    subst B
    exact congrArg (Sigma.mk A) (Subtype.ext (Subtype.ext eq))
  · intro w
    let H : FamilyEx19Subgroup p := ⟨zpowers w.val,(Nat.card_zpowers _).trans w.property⟩
    let x : H.val := ⟨w.val,mem_zpowers _⟩
    have ne : x≠1 := by
      intro e
      have eq : w.val=1 := congrArg Subtype.val e
      have o := w.property
      rw [eq,orderOf_one] at o
      exact (Fact.out : Nat.Prime p).ne_one o.symm
    exact ⟨⟨H,⟨x,ne⟩⟩,rfl⟩

theorem exercise19NumberPrimeSubgroups : Nat.card (FamilyEx19Subgroup p)=(p-2).factorial := by
  classical
  let : Fintype (FamilyEx19Subgroup p) := Fintype.ofFinite _
  let : ∀ H : FamilyEx19Subgroup p, Fintype H.val := fun H => Fintype.ofFinite _
  have fibre (H : FamilyEx19Subgroup p) : Fintype.card {x : H.val // x≠1}=p-1 := by
    rw [Fintype.card_subtype_compl (· = (1 : H.val)),Fintype.card_subtype_eq,← Nat.card_eq_fintype_card,H.property]
  have count := exercise19NumberPrimeCycles p
  rw [← Nat.card_congr (exercise19PartitionPrimeCycles p),Nat.card_eq_fintype_card,Fintype.card_sigma] at count
  simp_rw [fibre] at count
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul] at count
  have ppos := (Fact.out : Nat.Prime p).two_le
  have fact : (p-1).factorial=(p-2).factorial*(p-1) := by
    have eq : p-1=(p-2)+1 := by omega
    rw [eq,Nat.factorial_succ,mul_comm]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1) (count.trans fact)

theorem exercise19NormalizerOrderByCycleCount :
    Nat.card (Subgroup.normalizer (exercise19Translations p : Set (FamilyEx19S p)))=p*(p-1) := by
  let H := exercise19Translations p
  let : MulAction (FamilyEx19S p) (Subgroup (FamilyEx19S p)) := MulAction.compHom _ MulAut.conj
  have stab : MulAction.stabilizer (FamilyEx19S p) H=Subgroup.normalizer (H : Set (FamilyEx19S p)) := by
    ext g
    change H.map (MulAut.conj g).toMonoidHom=H ↔ g∈Subgroup.normalizer (H : Set (FamilyEx19S p))
    exact Subgroup.mem_normalizer_iff_map_conj_eq.symm
  have orb : MulAction.orbit (FamilyEx19S p) H={Q : Subgroup (FamilyEx19S p) | Nat.card Q=p} := by
    ext Q
    constructor
    · rintro ⟨g,rfl⟩
      change Nat.card (H.map (MulAut.conj g).toMonoidHom)=p
      exact (Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj g) H).toEquiv).symm.trans
        (exercise19TranslationsHavePrimeOrder p).1
    · intro size
      change Nat.card Q=p at size
      let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (size.symm ▸ (Fact.out : Nat.Prime p).one_lt)
      obtain ⟨x,xne⟩ := exists_ne (1 : Q)
      obtain ⟨ord,gen⟩ := familyEx19GeneratorInPrimeSubgroup p ⟨Q,size⟩ x xne
      obtain ⟨g,hg⟩ := familyEx19AllPrimeCyclesConjugate p x.val ord
      refine ⟨g,?_⟩
      change H.map (MulAut.conj g).toMonoidHom=Q
      rw [MonoidHom.map_zpowers]
      exact (congrArg zpowers hg).trans gen
  have idx : (Subgroup.normalizer (H : Set (FamilyEx19S p))).index=(p-2).factorial := by
    rw [← stab,MulAction.index_stabilizer,orb,← Nat.card_coe_set_eq]
    exact exercise19NumberPrimeSubgroups p
  have sz := (Subgroup.normalizer (H : Set (FamilyEx19S p))).card_mul_index
  rw [idx,familyEx19PermCard] at sz
  have pos := (Fact.out : Nat.Prime p).two_le
  have fac : p.factorial=p*(p-1)*(p-2).factorial := by
    have ep : p=(p-1)+1 := by omega
    have en : p-1=(p-2)+1 := by omega
    conv_lhs => rw [ep,Nat.factorial_succ,← ep]
    conv_lhs => arg 2; rw [en,Nat.factorial_succ,← en]
    rw [mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (sz.trans fac)

end CountingPrimeCycles

end

section

open Arche.Lessons.Products.InternalSemidirectProducts
open Subgroup

section FiniteDoublyTransitive

variable {G X : Type*} [Group G] [MulAction G X] (x₀ : X) (K : Subgroup G)
local notation "H" => MulAction.stabilizer G x₀

noncomputable def exercise21OrbitCoordinates [MulAction.IsPretransitive G X]
    (full : internalFactorises K H) (meet : K ⊓ H=⊥) : K ≃ X :=
  Equiv.ofBijective (fun k : K => k.val • x₀) (by
    constructor
    · intro a b eq
      change a.val • x₀=b.val • x₀ at eq
      have fixed : b.val⁻¹*a.val∈H := by
        change (b.val⁻¹*a.val) • x₀=x₀
        rw [mul_smul,eq,inv_smul_smul]
      have h : b.val⁻¹*a.val∈K ⊓ H := ⟨K.mul_mem (K.inv_mem b.property) a.property,fixed⟩
      rw [meet,mem_bot] at h
      exact Subtype.ext (eq_of_inv_mul_eq_one h).symm
    · intro x
      obtain ⟨g,gx⟩ := MulAction.exists_smul_eq G x₀ x
      obtain ⟨k,h,rfl⟩ := full g
      have e : h.val • x₀=x₀ := h.property
      rw [mul_smul,e] at gx
      exact ⟨k,gx⟩)

theorem exercise21ConjugatesCorrespondToStabilizer [K.Normal] (h : H) (k : K) :
    (internalConjugationAction K H h k).val • x₀=h.val • (k.val • x₀) := by
  have fix : h.val • x₀=x₀ := h.property
  have invFix : h.val⁻¹ • x₀=x₀ := by
    conv => lhs; arg 2; rw [← fix]
    exact inv_smul_smul h.val x₀
  change (h.val*k.val*h.val⁻¹) • x₀ = _
  rw [mul_smul,invFix,mul_smul]

theorem exercise21RegularComplementElementary [K.Normal] [Finite X] [Nontrivial X]
    [MulAction.IsPretransitive G X]
    (full : internalFactorises K H) (meet : K ⊓ H=⊥)
    (double : ∀ a b : X, a≠x₀ → b≠x₀ → ∃ h : H, h.val • a=b) :
    ∃ p : ℕ, p.Prime ∧ (∀ k : K, k≠1 → orderOf k=p) ∧ IsMulCommutative K ∧
      ∃ n : ℕ, Nat.card X=p^n := by
  let β := exercise21OrbitCoordinates x₀ K full meet
  let : Finite K := Finite.of_injective β β.injective
  let : Nontrivial K := β.nontrivial
  have βone : β 1=x₀ := one_smul G x₀
  have homogeneity (a b : K) (an : a≠1) (bn : b≠1) :
      ∃ h : H, internalConjugationAction K H h a=b := by
    have ne (k : K) (kn : k≠1) : β k≠x₀ := fun eq => kn (β.injective (eq.trans βone.symm))
    obtain ⟨h,hh⟩ := double (β a) (β b) (ne a an) (ne b bn)
    exact ⟨h,β.injective ((exercise21ConjugatesCorrespondToStabilizer x₀ K h a).trans hh)⟩
  have sameOrder (a b : K) (an : a≠1) (bn : b≠1) : orderOf a=orderOf b := by
    obtain ⟨h,rfl⟩ := homogeneity a b an bn
    exact (MulEquiv.orderOf_eq (internalConjugationAction K H h) a).symm
  have size := Finite.one_lt_card (α := K)
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show Nat.card K≠1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' p pd
  have un : u≠1 := fun e => hp.ne_one (hu.symm.trans (e ▸ orderOf_one))
  have uniform (k : K) (kn : k≠1) : orderOf k=p := (sameOrder k u kn un).trans hu
  have power := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := K)).ne' (p := p) (by
    intro q hq qd
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' q qd
    have vn : v≠1 := fun e => hq.ne_one (hv.symm.trans (e ▸ orderOf_one))
    exact hv.symm.trans (uniform v vn))
  have pg : IsPGroup p K := IsPGroup.of_card power
  let : Nontrivial (center K) := pg.center_nontrivial
  obtain ⟨z,zn⟩ := exists_ne (1 : center K)
  have everyCentral (k : K) : k∈center K := by
    by_cases kn : k=1
    · rw [kn]; exact (center K).one_mem
    have zne : (z : K)≠1 := fun e => zn (Subtype.ext e)
    obtain ⟨h,hh⟩ := homogeneity z.val k zne kn
    have image : k∈(center K).map (internalConjugationAction K H h).toMonoidHom :=
      ⟨z.val,z.property,hh⟩
    have mapped : (center K).map (internalConjugationAction K H h).toMonoidHom=center K :=
      Subgroup.map_center_eq (internalConjugationAction K H h)
    rwa [mapped] at image
  exact ⟨p,hp,uniform,⟨⟨fun a b => (Subgroup.mem_center_iff.mp (everyCentral b)) a⟩⟩,
    _,(Nat.card_congr β).symm.trans power⟩

end FiniteDoublyTransitive

end

section

open Subgroup
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.SemidirectProducts

section RegularComplements

variable {G X : Type*} [Group G] [MulAction G X] (x₀ : X) (K : Subgroup G)

theorem exercise20RegularIffFactorises [MulAction.IsPretransitive G X] :
    Function.Bijective (fun k : K => k.val • x₀) ↔
      internalFactorises K (MulAction.stabilizer G x₀) ∧ K ⊓ MulAction.stabilizer G x₀=⊥ := by
  constructor
  · intro regular
    constructor
    · intro g
      obtain ⟨k,hk⟩ := regular.surjective (g • x₀)
      have fixes : k.val⁻¹*g∈MulAction.stabilizer G x₀ := by
        change (k.val⁻¹*g) • x₀=x₀
        rw [mul_smul,← hk,inv_smul_smul]
      exact ⟨k,⟨k.val⁻¹*g,fixes⟩,mul_inv_cancel_left k.val g⟩
    · apply bot_unique
      intro g ht
      have fixed : g • x₀=x₀ := ht.2
      have eq : (⟨g,ht.1⟩ : K)=1 := regular.injective (by simpa only [Subgroup.coe_one,one_smul] using fixed)
      exact mem_bot.mpr (congrArg Subtype.val eq)
  · rintro ⟨full,meet⟩
    exact (exercise21OrbitCoordinates x₀ K full meet).bijective

theorem exercise20RegularOrder (regular : Function.Bijective (fun k : K => k.val • x₀)) :
    Nat.card K=Nat.card X :=
  Nat.card_congr (Equiv.ofBijective _ regular)

end RegularComplements

section NamedRegularComplements

open DihedralGroup

theorem exercise20DihedralRotationsRegular (n : ℕ) [NeZero n] :
    letI : MulAction (DihedralGroup n) (ZMod n) := MulAction.compHom _ (familyDihVertexAction n)
    (familyDihRotationSubgroup n).Normal ∧ Function.Bijective
      (fun k : familyDihRotationSubgroup n => k.val • (0 : ZMod n)) := by
  refine ⟨(familyFiniteDihedralByIndexAndOrder n).1,?_⟩
  constructor
  · rintro ⟨g,hg⟩ ⟨h,hh⟩ e
    cases g with
    | r i =>
      cases h with
      | r j =>
        change (1 : ZMod n)*0+i=1*0+j at e
        simp only [mul_zero,zero_add] at e
        exact Subtype.ext (congrArg r e)
      | sr j =>
        exact (familyDihRotationSubgroup_noReflections n j hh).elim
    | sr i =>
      exact (familyDihRotationSubgroup_noReflections n i hg).elim
  · intro x
    exact ⟨⟨r x,familyDihRotationSubgroup_carrier n x⟩,by
      change (1 : ZMod n)*0+x=x
      rw [mul_zero,zero_add]⟩

theorem exercise20AffineTranslationsRegular (F : Type*) [Field F] :
    letI : MulAction (SemiNamedAffine F) F := MulAction.compHom _ (semiNamedToAffinePerm F)
    let T := (SemidirectProduct.rightHom : SemiNamedAffine F →* Fˣ).ker
    T.Normal ∧ Function.Bijective (fun k : T => k.val • (0 : F)) := by
  refine ⟨inferInstance,?_⟩
  constructor
  · rintro ⟨f,hf⟩ ⟨g,hg⟩ e
    change (f.right : F)*0+f.left.toAdd=(g.right : F)*0+g.left.toAdd at e
    simp only [mul_zero,zero_add] at e
    have slope : f.right=g.right := (show f.right=1 from hf).trans (show g.right=1 from hg).symm
    exact Subtype.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective e) slope)
  · intro b
    exact ⟨⟨semiNamedAffinePair F b 1,rfl⟩,by change (1 : F)*0+b=b; rw [mul_zero,zero_add]⟩

private def familyEx20FourVSet : Finset InternalSemiS4 :=
  {1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,Equiv.swap 0 3*Equiv.swap 1 2}

private local instance (g : InternalSemiA4) : Decidable (g∈InternalSemiA4Klein) :=
  inferInstanceAs (Decidable ((g : InternalSemiS4)∈familyEx20FourVSet))

theorem exercise20AlternatingFourKleinRegular :
    InternalSemiA4Klein.Normal ∧ ∀ x : Fin 4,
      Function.Bijective (fun g : InternalSemiA4Klein => ((g.val : InternalSemiA4) : InternalSemiS4) x) := by
  refine ⟨inferInstance,?_⟩
  intro x
  have inj := (by decide : ∀ (x : Fin 4) (g h : InternalSemiS4),
    g∈familyEx20FourVSet → h∈familyEx20FourVSet → g x=h x → g=h) x
  have onto := (by decide : ∀ x y : Fin 4, ∃ g : InternalSemiS4,
    g∈familyEx20FourVSet ∧ Equiv.Perm.sign g=1 ∧ g x=y) x
  exact ⟨fun g h e => Subtype.ext (Subtype.ext (inj _ _ g.property h.property e)),fun y => by
    obtain ⟨g,gv,sg,e⟩ := onto y
    exact ⟨⟨⟨g,Equiv.Perm.mem_alternatingGroup.mpr sg⟩,gv⟩,e⟩⟩

private def familyEx20ParityHom (m : ℕ) : DihedralGroup (2*m) →* Multiplicative (ZMod 2) :=
  let parity := ZMod.castHom (show 2 ∣ 2*m from dvd_mul_right _ _) (ZMod 2)
  { toFun := fun g => Multiplicative.ofAdd (match g with | r i => parity i | sr i => parity i+1)
    map_one' := by change Multiplicative.ofAdd (parity 0)=1; rw [map_zero]; rfl
    map_mul' := by
      intro g h
      cases g with
      | r i =>
        cases h with
        | r j =>
          apply Multiplicative.toAdd.injective
          change parity (i+j)=parity i+parity j
          exact map_add parity i j
        | sr j =>
          apply Multiplicative.toAdd.injective
          change parity (j-i)+1=parity i+(parity j+1)
          rw [map_sub,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
          ring
      | sr i =>
        cases h with
        | r j =>
          apply Multiplicative.toAdd.injective
          change parity (i+j)+1=parity i+1+parity j
          rw [map_add]
          ring
        | sr j =>
          apply Multiplicative.toAdd.injective
          change parity (j-i)=(parity i+1)+(parity j+1)
          rw [map_sub,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
          have e : (1 : ZMod 2)+1=0 := by decide
          rw [show (parity i+1)+(parity j+1)=parity j+parity i+(1+1) by ring,e,add_zero] }

abbrev exercise20DihedralAlternateRegular (m : ℕ) := (familyEx20ParityHom m).ker

theorem exercise20EvenDihedralAlternateRegular (m : ℕ) :
    letI : MulAction (DihedralGroup (2*m)) (ZMod (2*m)) :=
      MulAction.compHom _ (familyDihVertexAction (2*m))
    (exercise20DihedralAlternateRegular m).Normal ∧ Function.Bijective
      (fun k : exercise20DihedralAlternateRegular m => k.val • (0 : ZMod (2*m))) := by
  let parity := ZMod.castHom (show 2 ∣ 2*m from dvd_mul_right _ _) (ZMod 2)
  have parityCases (x : ZMod (2*m)) : parity x=0 ∨ parity x=1 :=
    (by decide : ∀ i : ZMod 2, i=0 ∨ i=1) (parity x)
  have rot (x : ZMod (2*m)) : r x∈exercise20DihedralAlternateRegular m ↔ parity x=0 := Iff.rfl
  have ref (x : ZMod (2*m)) : sr x∈exercise20DihedralAlternateRegular m ↔ parity x=1 := by
    change parity x+1=0 ↔ parity x=1
    rw [add_eq_zero_iff_eq_neg,ZMod.neg_eq_self_mod_two]
  have rotImage (x : ZMod (2*m)) : familyDihVertexAction (2*m) (r x) 0=x := by
    change (1 : ZMod (2*m))*0+x=x
    rw [mul_zero,zero_add]
  have refImage (x : ZMod (2*m)) : familyDihVertexAction (2*m) (sr x) 0=-x := by
    change (-1 : ZMod (2*m))*0+-x=-x
    rw [mul_zero,zero_add]
  refine ⟨inferInstance,?_⟩
  constructor
  · rintro ⟨g,hg⟩ ⟨h,hh⟩ e
    change familyDihVertexAction (2*m) g 0=familyDihVertexAction (2*m) h 0 at e
    cases g with
    | r i =>
      cases h with
      | r j => exact Subtype.ext (congrArg r ((rotImage i).symm.trans (e.trans (rotImage j))))
      | sr j =>
        have ij := (rotImage i).symm.trans (e.trans (refImage j))
        have he := congrArg parity ij
        rw [map_neg,ZMod.neg_eq_self_mod_two,(rot i).mp hg,(ref j).mp hh] at he
        exact (zero_ne_one he).elim
    | sr i =>
      cases h with
      | r j =>
        have ij := (rotImage j).symm.trans (e.symm.trans (refImage i))
        have he := congrArg parity ij
        rw [map_neg,ZMod.neg_eq_self_mod_two,(rot j).mp hh,(ref i).mp hg] at he
        exact (zero_ne_one he).elim
      | sr j =>
        have ij := (refImage i).symm.trans (e.trans (refImage j))
        exact Subtype.ext (congrArg sr (neg_injective ij))
  · intro x
    rcases parityCases x with even|odd
    · exact ⟨⟨r x,(rot x).mpr even⟩,rotImage x⟩
    · have h : parity (-x)=1 := by rw [map_neg,ZMod.neg_eq_self_mod_two,odd]
      exact ⟨⟨sr (-x),(ref (-x)).mpr h⟩,(refImage (-x)).trans (neg_neg x)⟩

theorem exercise20EvenDihedralAlternateAvoidsReflection (m : ℕ) :
    (sr (0 : ZMod (2*m)))∉exercise20DihedralAlternateRegular m := by
  intro h
  change (ZMod.castHom (show 2 ∣ 2*m from dvd_mul_right _ _) (ZMod 2)) 0+1=0 at h
  rw [map_zero,zero_add] at h
  exact one_ne_zero h

theorem exercise20EvenDihedralAlternateGenerated (m : ℕ) :
    exercise20DihedralAlternateRegular m=
      Subgroup.closure ({(r (1 : ZMod (2*m)))^2,r 1*sr 0} : Set (DihedralGroup (2*m))) := by
  let L := Subgroup.closure ({(r (1 : ZMod (2*m)))^2,r 1*sr 0} : Set (DihedralGroup (2*m)))
  let C := exercise20DihedralAlternateRegular m
  let parity := ZMod.castHom (show 2∣2*m from dvd_mul_right _ _) (ZMod 2)
  have parityTwo : (2 : ZMod 2)=0 := by decide
  have negOne : (-1 : ZMod 2)=1 := by decide
  have rr : (r (1 : ZMod (2*m)))^2∈C := by
    change (r (1 : ZMod (2*m)))^2∈(familyEx20ParityHom m).ker
    rw [r_one_pow]
    change parity 2=0
    rw [map_ofNat,parityTwo]
  have rs : r 1*sr 0∈C := by
    change r (1 : ZMod (2*m))*sr 0∈(familyEx20ParityHom m).ker
    rw [r_mul_sr,zero_sub]
    change parity (-1)+1=0
    rw [map_neg,map_one,neg_add_cancel]
  have L_le : L≤C := by
    dsimp only [L]
    rw [closure_le]
    exact Set.insert_subset_iff.mpr ⟨rr,Set.singleton_subset_iff.mpr rs⟩
  have powers (k : ℤ) : (r (2*(k : ZMod (2*m))))∈L := by
    have rrL : (r (1 : ZMod (2*m)))^2∈L := subset_closure (by simp)
    have mk := L.zpow_mem rrL k
    rw [← zpow_natCast,← zpow_mul,r_one_zpow] at mk
    change r (((2*k : ℤ)) : ZMod (2*m))∈L at mk
    simpa only [Int.cast_mul,Int.cast_ofNat] using mk
  apply le_antisymm ?_ L_le
  intro g hg
  cases g with
  | r i =>
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective i
    have e : parity (z : ZMod (2*m))=0 := hg
    rw [map_intCast] at e
    obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp e
    exact_mod_cast powers k
  | sr i =>
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective i
    have e : parity (z : ZMod (2*m))+1=0 := hg
    rw [map_intCast,add_eq_zero_iff_eq_neg,negOne] at e
    obtain ⟨k,hk⟩ := ZMod.intCast_eq_one_iff_odd.mp e
    have rsL : (r (1 : ZMod (2*m)))*sr 0∈L := subset_closure (by simp)
    have prod := L.mul_mem (powers (-k-1)) rsL
    rw [r_mul_sr,zero_sub,r_mul_sr] at prod
    have yz : -(1 : ZMod (2*m))-2*((-k-1 : ℤ) : ZMod (2*m))=(z : ZMod (2*m)) := by
      push_cast
      rw [hk]
      push_cast
      ring
    rwa [yz] at prod

theorem exercise20EvenDihedralAlternateIndex (m : ℕ) :
    (exercise20DihedralAlternateRegular m).index=2 := by
  let f := familyEx20ParityHom m
  have hf : Function.Surjective f := by
    intro x
    rcases (by decide : ∀ i : Multiplicative (ZMod 2), i=1 ∨ i=Multiplicative.ofAdd 1) x with h|h
    · exact ⟨1,(map_one f).trans h.symm⟩
    · refine ⟨sr 0,?_⟩
      rw [h]
      apply Multiplicative.toAdd.injective
      change ZMod.castHom (show 2∣2*m from dvd_mul_right _ _) (ZMod 2) 0+1=1
      rw [map_zero,zero_add]
  rw [Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  exact Nat.card_zmod 2

theorem exercise20EvenDihedralAlternateIsComplement (m : ℕ) :
    letI : MulAction (DihedralGroup (2*m)) (ZMod (2*m)) :=
      MulAction.compHom _ (familyDihVertexAction (2*m))
    let S := MulAction.stabilizer (DihedralGroup (2*m)) (0 : ZMod (2*m))
    internalFactorises (exercise20DihedralAlternateRegular m) S ∧
      exercise20DihedralAlternateRegular m ⊓ S=⊥ := by
  let : MulAction (DihedralGroup (2*m)) (ZMod (2*m)) :=
    MulAction.compHom _ (familyDihVertexAction (2*m))
  let : MulAction.IsPretransitive (DihedralGroup (2*m)) (ZMod (2*m)) :=
    ⟨fun x y => ⟨r (y-x),by change (1 : ZMod (2*m))*x+(y-x)=y; rw [one_mul]; ring⟩⟩
  exact (exercise20RegularIffFactorises (0 : ZMod (2*m)) _).mp
    (exercise20EvenDihedralAlternateRegular m).2

end NamedRegularComplements

end

section

open Arche.Lessons.Products.InternalSemidirectProducts
open Equiv.Perm

section AlternatingRegularComplements

@[instance_reducible]
private def familyAltThreeDec (g : Equiv.Perm (Fin 3)) :
    Decidable (g ∈ alternatingGroup (Fin 3)) :=
  if h : Equiv.Perm.sign g = 1 then isTrue (Equiv.Perm.mem_alternatingGroup.mpr h)
  else isFalse (fun hg => h (Equiv.Perm.mem_alternatingGroup.mp hg))

attribute [local instance] familyAltThreeDec

theorem familyAlternatingThreeRegular (p : Fin 3) :
    Function.Bijective (fun g : alternatingGroup (Fin 3) => (g.val : Equiv.Perm (Fin 3)) p) := by
  have finiteTable : ∀ (p : Fin 3), (∀ g h : Equiv.Perm (Fin 3),
      g ∈ alternatingGroup (Fin 3) → h ∈ alternatingGroup (Fin 3) → g p=h p → g=h) ∧
      (∀ x : Fin 3, ∃ g : Equiv.Perm (Fin 3), g ∈ alternatingGroup (Fin 3) ∧ g p=x) := by decide
  exact ⟨fun g h he => Subtype.ext ((finiteTable p).1 _ _ g.property h.property he),
    fun x => let ⟨g,hg,e⟩ := (finiteTable p).2 x; ⟨⟨g,hg⟩,e⟩⟩

theorem familyS3PointComplementOnlyEven (K : Subgroup (Equiv.Perm (Fin 3)))
    (card : Nat.card K=3) : K=alternatingGroup (Fin 3) := by
  have inside : K≤alternatingGroup (Fin 3) := by
    intro g hg
    have divides := K.orderOf_dvd_natCard hg
    rw [card] at divides
    have forces : g^3=1 := orderOf_dvd_iff_pow_eq_one.mp divides
    exact Equiv.Perm.mem_alternatingGroup.mpr
      ((by decide : ∀ g : Equiv.Perm (Fin 3), g^3=1 → Equiv.Perm.sign g=1) g forces)
  apply Subgroup.eq_of_le_of_card_ge inside
  rw [card,nat_card_alternatingGroup,Nat.card_fin]
  decide

theorem familyS3PointComplementExists (p : Fin 3) :
    internalFactorises (alternatingGroup (Fin 3)) (MulAction.stabilizer (Equiv.Perm (Fin 3)) p) ∧
      alternatingGroup (Fin 3) ⊓ MulAction.stabilizer (Equiv.Perm (Fin 3)) p=⊥ :=
  (exercise20RegularIffFactorises p (alternatingGroup (Fin 3))).mp (familyAlternatingThreeRegular p)

theorem familyS4PointComplementOnlyKlein (K : Subgroup InternalSemiS4)
    (normal : K.Normal) (card : Nat.card K=4) : K=InternalSemiS4Klein := by
  rcases (Arche.Lessons.Homomorphisms.SimpleGroups.simpleExamplesS4NormalList K).mp normal with
    eq | eq | eq | eq
  · rw [eq,Subgroup.card_bot] at card
    contradiction
  · exact eq
  · change K=alternatingGroup (Fin 4) at eq
    rw [eq,nat_card_alternatingGroup,Nat.card_fin] at card
    contradiction
  · rw [eq,Subgroup.card_top,Nat.card_perm,Nat.card_fin] at card
    contradiction

theorem familyA4StabilizerTransitiveOnRemaining (p x y : Fin 4) (hx : x≠p) (hy : y≠p) :
    ∃ g : InternalSemiA4, (g.val : Equiv.Perm (Fin 4)) p=p ∧ (g.val : Equiv.Perm (Fin 4)) x=y := by
  have enumeration : ∀ (p x y : Fin 4), x≠p → y≠p → ∃ g : Equiv.Perm (Fin 4),
      Equiv.Perm.sign g=1 ∧ g p=p ∧ g x=y := by decide
  obtain ⟨g,even,hp,he⟩ := enumeration p x y hx hy
  exact ⟨⟨g,Equiv.Perm.mem_alternatingGroup.mpr even⟩,hp,he⟩

theorem familyAlternatingLargeHasNoRegularNormalSubgroup {n : ℕ} (size : 5≤n)
    (p : Fin n) (K : Subgroup (alternatingGroup (Fin n))) [K.Normal]
    (regular : Function.Bijective (fun k : K => (k.val.val : Equiv.Perm (Fin n)) p)) : False := by
  have c : Nat.card K=n := (Nat.card_congr (Equiv.ofBijective _ regular)).trans (Nat.card_fin n)
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simpa using size) (N := K) with h | h
  · rw [h,Subgroup.card_bot] at c
    omega
  · rw [h,Subgroup.card_top] at c
    exact (ne_of_gt (familyAlternatingOrderLarger size)) c

theorem familySymmetricStabilizerTransitiveOnRemaining {X : Type*} [DecidableEq X]
    (p x y : X) (hx : x≠p) (hy : y≠p) :
    ∃ g : Equiv.Perm X, g p=p ∧ g x=y :=
  ⟨Equiv.swap x y,Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm,Equiv.swap_apply_left x y⟩

theorem familyDihedralStabilizerMissesCornerTwo (n : ℕ) [NeZero n] (size : 4≤n) :
    ¬ ∃ g : DihedralGroup n, familyDihVertexAction n g 0=0 ∧ familyDihVertexAction n g 1=2 := by
  have oneTwo : (1 : ZMod n) ≠ 2 := by
    intro e
    have z := congrArg ZMod.val e
    have o : (1 : ZMod n).val=1 := (ZMod.val_one_eq_one_mod n).trans (Nat.mod_eq_of_lt (by omega))
    rw [o, show (2 : ZMod n) = (2 : ℕ) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at z
    omega
  have negOneTwo : -(1 : ZMod n) ≠ 2 := by
    intro e
    have e' : (3 : ZMod n)=0 := by linear_combination -e
    have z := congrArg ZMod.val e'
    rw [show (3 : ZMod n) = (3 : ℕ) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at z
    omega
  rintro ⟨g,fix,move⟩
  cases g with
  | r i =>
    change (1 : ZMod n)*0+i=0 at fix
    change (1 : ZMod n)*1+i=2 at move
    simp only [mul_zero,zero_add] at fix
    exact oneTwo (by simpa [fix] using move)
  | sr i =>
    change (-1 : ZMod n)*0+(-i)=0 at fix
    change (-1 : ZMod n)*1+(-i)=2 at move
    simp only [mul_zero,zero_add, neg_eq_zero] at fix
    exact negOneTwo (by simpa [fix] using move)

end AlternatingRegularComplements

end

end Arche.Lessons.Products.SemidirectFamilies
