import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Foundations.MixedSheet
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.MapsFromCyclic
import Arche.Lessons.Products.ComplementsAndSplitting
import Arche.Lessons.Products.Holomorph
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.InternalSemidirectProducts
import Arche.Lessons.Products.ProductHomomorphisms
import Arche.Lessons.Products.SemidirectFamilies
import Arche.Lessons.Products.SemidirectProducts

open scoped Pointwise MatrixGroups

namespace Arche.Lessons.Products.SemidirectIsomorphismCriterion

section

open Arche.Lessons.Products.SemidirectProducts

section Criterion

variable {N H : Type*} [Group N] [Group H]
variable (φ ψ : H →* MulAut N)

def equivalentActions : Prop :=
  ∃ (α : MulAut N) (β : MulAut H), ∀ h n, α (φ h n)=ψ (β h) (α n)

/-- Proof A tests the explicit two-coordinate map against the multiplication rules. -/
def criterionIsoByFormula (α : MulAut N) (β : MulAut H)
    (compatible : ∀ h n, α (φ h n)=ψ (β h) (α n)) :
    (N ⋊[φ] H) ≃* (N ⋊[ψ] H) where
  toFun p := ⟨α p.left,β p.right⟩
  invFun p := ⟨α.symm p.left,β.symm p.right⟩
  left_inv p := SemidirectProduct.ext (α.symm_apply_apply p.left) (β.symm_apply_apply p.right)
  right_inv p := SemidirectProduct.ext (α.apply_symm_apply p.left) (β.apply_symm_apply p.right)
  map_mul' p q := by
    apply SemidirectProduct.ext
    · change α (p.left*φ p.right q.left) = α p.left*ψ (β p.right) (α q.left)
      rw [map_mul,compatible]
    · exact map_mul β p.right q.right

theorem criterionIsoMapsBothFactors (α : MulAut N) (β : MulAut H)
    (compatible : ∀ h n, α (φ h n)=ψ (β h) (α n)) :
    (criterionIsoByFormula φ ψ α β compatible).toMonoidHom.comp SemidirectProduct.inl =
      SemidirectProduct.inl.comp α.toMonoidHom ∧
    (criterionIsoByFormula φ ψ α β compatible).toMonoidHom.comp SemidirectProduct.inr =
      SemidirectProduct.inr.comp β.toMonoidHom := by
  constructor
  · apply MonoidHom.ext
    intro n
    exact SemidirectProduct.ext rfl (map_one β)
  · apply MonoidHom.ext
    intro h
    exact SemidirectProduct.ext (map_one α) rfl

def criterionConjugatedAction (α : MulAut N) : H →* MulAut N :=
  (MulAut.conj α).toMonoidHom.comp φ

def criterionReindexedAction (α : MulAut N) (β : MulAut H) : H →* MulAut N :=
  (criterionConjugatedAction φ α).comp β.symm.toMonoidHom

/-- Proof B transports the product by α × id. -/
def criterionRelabelBase (α : MulAut N) :
    (N ⋊[φ] H) ≃* (N ⋊[criterionConjugatedAction φ α] H) where
  toFun p := ⟨α p.left,p.right⟩
  invFun p := ⟨α.symm p.left,p.right⟩
  left_inv p := SemidirectProduct.ext (α.symm_apply_apply _) rfl
  right_inv p := SemidirectProduct.ext (α.apply_symm_apply _) rfl
  map_mul' p q := by
    apply SemidirectProduct.ext
    · change α (p.left*φ p.right q.left) =
        α p.left*α (φ p.right (α.symm (α q.left)))
      rw [α.symm_apply_apply,map_mul]
    · rfl

/-- Proof B then transports the result by id × β. -/
def criterionRelabelActingGroup (α : MulAut N) (β : MulAut H) :
    (N ⋊[criterionConjugatedAction φ α] H) ≃* (N ⋊[criterionReindexedAction φ α β] H) where
  toFun p := ⟨p.left,β p.right⟩
  invFun p := ⟨p.left,β.symm p.right⟩
  left_inv p := SemidirectProduct.ext rfl (β.symm_apply_apply _)
  right_inv p := SemidirectProduct.ext rfl (β.apply_symm_apply _)
  map_mul' p q := by
    apply SemidirectProduct.ext
    · change p.left * criterionConjugatedAction φ α p.right q.left =
        p.left * criterionConjugatedAction φ α (β.symm (β p.right)) q.left
      rw [β.symm_apply_apply]
    · exact map_mul β p.right q.right

theorem criterionTwiceRelabelledAction (α : MulAut N) (β : MulAut H)
    (compatible : ∀ h n, α (φ h n)=ψ (β h) (α n)) :
    criterionReindexedAction φ α β=ψ := by
  apply MonoidHom.ext
  intro k
  apply MulEquiv.ext
  intro n
  change α (φ (β.symm k) (α.symm n)) = ψ k n
  rw [compatible,β.apply_symm_apply,α.apply_symm_apply]

def criterionIsoByTwoRelabellings (α : MulAut N) (β : MulAut H)
    (compatible : ∀ h n, α (φ h n)=ψ (β h) (α n)) :
    (N ⋊[φ] H) ≃* (N ⋊[ψ] H) :=
  (criterionRelabelBase φ α).trans ((criterionRelabelActingGroup φ α β).trans
    (MulEquiv.cast (criterionTwiceRelabelledAction φ ψ α β compatible)))

section RecoverFactors

local notation "N₁" => (SemidirectProduct.inl : N →* (N ⋊[φ] H))
local notation "N₂" => (SemidirectProduct.inl : N →* (N ⋊[ψ] H))
local notation "H₁" => (SemidirectProduct.inr : H →* (N ⋊[φ] H))
local notation "H₂" => (SemidirectProduct.inr : H →* (N ⋊[ψ] H))

variable (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H))

noncomputable def criterionRecoverBase
    (preserves : (N₁).range.map θ.toMonoidHom=(N₂).range) : MulAut N :=
  (MonoidHom.ofInjective (f := N₁) SemidirectProduct.inl_injective).trans
    ((θ.subgroupMap (N₁).range).trans ((MulEquiv.subgroupCongr preserves).trans
      (MonoidHom.ofInjective (f := N₂) SemidirectProduct.inl_injective).symm))

theorem criterionRecoverBaseApply (preserves : (N₁).range.map θ.toMonoidHom=(N₂).range) (n : N) :
    θ (N₁ n) = N₂ (criterionRecoverBase φ ψ θ preserves n) := by
  let e := MonoidHom.ofInjective (f := N₂) SemidirectProduct.inl_injective
  let w := MulEquiv.subgroupCongr preserves (θ.subgroupMap (N₁).range
    ((MonoidHom.ofInjective (f := N₁) SemidirectProduct.inl_injective) n))
  exact (congrArg Subtype.val (e.apply_symm_apply w)).symm

noncomputable def criterionRecoverComplement
    (preserves : (H₁).range.map θ.toMonoidHom=(H₂).range) : MulAut H :=
  (MonoidHom.ofInjective (f := H₁) SemidirectProduct.inr_injective).trans
    ((θ.subgroupMap (H₁).range).trans ((MulEquiv.subgroupCongr preserves).trans
      (MonoidHom.ofInjective (f := H₂) SemidirectProduct.inr_injective).symm))

theorem criterionRecoverComplementApply (preserves : (H₁).range.map θ.toMonoidHom=(H₂).range) (h : H) :
    θ (H₁ h) = H₂ (criterionRecoverComplement φ ψ θ preserves h) := by
  let e := MonoidHom.ofInjective (f := H₂) SemidirectProduct.inr_injective
  let w := MulEquiv.subgroupCongr preserves (θ.subgroupMap (H₁).range
    ((MonoidHom.ofInjective (f := H₁) SemidirectProduct.inr_injective) h))
  exact (congrArg Subtype.val (e.apply_symm_apply w)).symm

theorem criterionRecoverCoordinates
    (base : (N₁).range.map θ.toMonoidHom=(N₂).range)
    (acting : (H₁).range.map θ.toMonoidHom=(H₂).range) (n : N) (h : H) :
    θ ⟨n,h⟩ = ⟨criterionRecoverBase φ ψ θ base n,criterionRecoverComplement φ ψ θ acting h⟩ := by
  rw [← semidirectFactorCoordinates φ n h,map_mul,criterionRecoverBaseApply φ ψ θ base,
    criterionRecoverComplementApply φ ψ θ acting,semidirectFactorCoordinates]

theorem criterionRecoverCompatibility
    (base : (N₁).range.map θ.toMonoidHom=(N₂).range)
    (acting : (H₁).range.map θ.toMonoidHom=(H₂).range) :
    ∀ h n, criterionRecoverBase φ ψ θ base (φ h n) =
      ψ (criterionRecoverComplement φ ψ θ acting h) (criterionRecoverBase φ ψ θ base n) := by
  intro h n
  have he := congrArg θ (semidirectConjugationByComplement φ h n)
  rw [map_mul,map_mul,map_inv,
    criterionRecoverComplementApply φ ψ θ acting,criterionRecoverBaseApply φ ψ θ base,
    criterionRecoverBaseApply φ ψ θ base,semidirectConjugationByComplement] at he
  exact (SemidirectProduct.inl_injective he).symm

theorem criterionRecoverUnique
    (base : (N₁).range.map θ.toMonoidHom=(N₂).range)
    (acting : (H₁).range.map θ.toMonoidHom=(H₂).range) (α : MulAut N) (β : MulAut H)
    (form : ∀ (n : N) (h : H), θ ⟨n,h⟩ = ⟨α n,β h⟩) :
    α=criterionRecoverBase φ ψ θ base ∧ β=criterionRecoverComplement φ ψ θ acting := by
  exact ⟨MulEquiv.ext (fun n => congrArg SemidirectProduct.left
    ((form n 1).symm.trans (criterionRecoverCoordinates φ ψ θ base acting n 1))),
    MulEquiv.ext (fun h => congrArg SemidirectProduct.right
      ((form 1 h).symm.trans (criterionRecoverCoordinates φ ψ θ base acting 1 h)))⟩

end RecoverFactors

end Criterion

end

section

open scoped BigOperators

/-- Add d times the product of precisely the primes excluded in the written argument. -/
theorem criterionLiftUnitByAddingPrimeProduct (m d : ℕ) (hm : m≠0)
    (k : ℤ) (coprime : Int.gcd k d=1) :
    ∃ k' : ℤ, k ≡ k' [ZMOD (d : ℤ)] ∧ Int.gcd k' m=1 := by
  let primes := m.primeFactors.filter (fun r => ¬r∣d ∧ ¬(r : ℤ)∣k)
  let s := ∏ r ∈ primes, r
  let k' := k+(d : ℤ)*s
  refine ⟨k',?_,?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨s,by dsimp [k']; ring⟩
  have rNotDvd (r : ℕ) (prime : r.Prime) (rm : r∣m) : ¬(r : ℤ)∣k' := by
    intro divides
    by_cases rd : r∣d
    · have rds : (r : ℤ) ∣ (d : ℤ)*s := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr rd) _
      have rk : (r : ℤ)∣k := (Int.dvd_add_left rds).mp divides
      have rOne := Int.dvd_gcd rk (Int.natCast_dvd_natCast.mpr rd)
      rw [coprime] at rOne
      exact prime.not_dvd_one rOne
    · by_cases rk : (r : ℤ)∣k
      · have ns : ¬r∣s := by
          intro rs
          obtain ⟨p,hp,rp⟩ := (prime.prime.dvd_finsetProd_iff _).mp rs
          have hp' := Finset.mem_filter.mp hp
          have pp := Nat.prime_of_mem_primeFactors hp'.1
          rcases (Nat.dvd_prime pp).mp rp with rOne | eq
          · exact prime.ne_one rOne
          · exact hp'.2.2 (eq ▸ rk)
        have rds : (r : ℤ)∣(d : ℤ)*s := (Int.dvd_add_right rk).mp divides
        have hn : r∣d*s := by exact_mod_cast rds
        exact (prime.dvd_mul.mp hn).elim rd ns
      · have mem : r∈primes := Finset.mem_filter.mpr ⟨prime.mem_primeFactors rm hm,rd,rk⟩
        have rs : r∣s := Finset.dvd_prod_of_mem _ mem
        have rds : (r : ℤ)∣(d : ℤ)*s := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr rs) _
        exact rk ((Int.dvd_add_left rds).mp divides)
  by_contra notOne
  obtain ⟨r,prime,hr⟩ := Nat.exists_prime_and_dvd notOne
  have rm : r∣m := Int.natCast_dvd_natCast.mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr hr) (Int.gcd_dvd_right k' m))
  exact rNotDvd r prime rm (dvd_trans (Int.natCast_dvd_natCast.mpr hr) (Int.gcd_dvd_left k' m))

end

section

open Arche.Lessons.Homomorphisms.AutOfCyclic

section CyclicActions

variable {N H : Type*} [Group N] [CommGroup H] (φ ψ : H →* MulAut N)

private theorem criterionGeneratorDeterminesAction (x : H) (gen : Subgroup.zpowers x=⊤)
    (a b : H →* MulAut N) (agree : a x=b x) : a=b := by
  apply MonoidHom.ext
  intro h
  have within : h ∈ Subgroup.zpowers x := by rw [gen]; exact Subgroup.mem_top _
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp within
  rw [map_zpow,map_zpow,agree]

theorem criterionEquivalentActionsConjugateImages :
    equivalentActions φ ψ → ∃ α : MulAut N, φ.range.map (MulAut.conj α).toMonoidHom=ψ.range := by
  rintro ⟨α,β,e⟩
  refine ⟨α,?_⟩
  have he (h : H) : MulAut.conj α (φ h)=ψ (β h) := by
    apply MulEquiv.ext
    intro n
    change α (φ h (α.symm n)) = ψ (β h) n
    rw [e,α.apply_symm_apply]
  ext a
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨β h,(he h).symm⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨k,rfl⟩ := β.surjective h
    exact ⟨φ k,⟨k,rfl⟩,he k⟩

theorem criterionCyclicActionRange (x : H) (gen : Subgroup.zpowers x=⊤) :
    φ.range=Subgroup.zpowers (φ x) := by
  rw [← φ.map_zpowers,gen,Subgroup.map_top]

/-- Lift the exponent that compares the two generators of the image to a unit modulo |H|. -/
theorem criterionFiniteCyclicByChangingGenerator [Finite H] (x : H) (gen : Subgroup.zpowers x=⊤)
    (α : MulAut N) (images : φ.range.map (MulAut.conj α).toMonoidHom=ψ.range) :
    equivalentActions φ ψ := by
  let c := (MulAut.conj α).toMonoidHom
  let a := c.comp φ
  have generators : Subgroup.zpowers (a x)=Subgroup.zpowers (ψ x) := by
    unfold a c
    rw [← criterionCyclicActionRange (c.comp φ) x gen,← criterionCyclicActionRange ψ x gen,
      ← MonoidHom.map_range,images]
  have first : a x ∈ Subgroup.zpowers (ψ x) := generators ▸ Subgroup.mem_zpowers _
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp first
  have second : ψ x ∈ Subgroup.zpowers ((ψ x)^k) := by
    rw [hk,generators]
    exact Subgroup.mem_zpowers _
  have small : k.gcd (orderOf (ψ x))=1 := mem_zpowers_zpow_iff.mp second
  have hp : 0 < orderOf x := orderOf_pos x
  obtain ⟨k',mod,coprime⟩ := criterionLiftUnitByAddingPrimeProduct (orderOf x)
    (orderOf (ψ x)) hp.ne' k small
  have changed : (ψ x)^k' = (ψ x)^k := zpow_eq_zpow_iff_modEq.mpr mod.symm
  let β := MulEquiv.ofBijective (cyclicPowerHom H k')
    ((powerHomBijectiveIffByBezout x gen k' hp).mpr coprime)
  have agree : (ψ.comp β.toMonoidHom) x=a x := by
    change ψ (x^k')=a x
    rw [map_zpow,changed,hk]
  have every := criterionGeneratorDeterminesAction x gen _ _ agree
  refine ⟨α,β,fun h n => ?_⟩
  have eq := congrArg (fun f : H →* MulAut N => f h (α n)) every
  change ψ (β h) (α n)=α (φ h (α.symm (α n))) at eq
  rwa [α.symm_apply_apply,eq_comm] at eq

theorem criterionInfiniteCyclicEquivalenceIff (x : H) (gen : Subgroup.zpowers x=⊤)
    (infinite : orderOf x=0) :
    equivalentActions φ ψ ↔ ∃ α : MulAut N,
      ψ x=MulAut.conj α (φ x) ∨ ψ x=MulAut.conj α ((φ x)⁻¹) := by
  constructor
  · rintro ⟨α,β,h⟩
    refine ⟨α,?_⟩
    have comp : ψ (β x)=MulAut.conj α (φ x) := by
      apply MulEquiv.ext
      intro n
      change ψ (β x) n=α (φ x (α.symm n))
      rw [h,α.apply_symm_apply]
    rcases infiniteCyclicAutomorphismsAreSigns x gen infinite β with keep | invert
    · have value : β x=x := (congrArg (fun f : H →* H => f x) keep).trans (zpow_one x)
      exact Or.inl (by simpa only [value] using comp)
    · have value : β x=x⁻¹ := (congrArg (fun f : H →* H => f x) invert).trans (zpow_neg_one x)
      rw [value,map_inv] at comp
      right
      have eq := congrArg Inv.inv comp
      rwa [inv_inv,← map_inv] at eq
  · rintro ⟨α,eq | eq⟩
    · have a := criterionGeneratorDeterminesAction x gen ψ
        ((MulAut.conj α).toMonoidHom.comp φ) eq
      refine ⟨α,MulEquiv.refl _,fun h n => ?_⟩
      have he := congrArg (fun u : H →* MulAut N => u h (α n)) a
      change ψ h (α n)=α (φ h (α.symm (α n))) at he
      rwa [α.symm_apply_apply,eq_comm] at he
    · let β : MulAut H :=
        { toFun := Inv.inv
          invFun := Inv.inv
          left_inv := inv_inv
          right_inv := inv_inv
          map_mul' := fun a b => by rw [mul_inv_rev,mul_comm] }
      have a : (ψ.comp β.toMonoidHom) x=((MulAut.conj α).toMonoidHom.comp φ) x := by
        change ψ x⁻¹=MulAut.conj α (φ x)
        rw [map_inv,eq,← map_inv,inv_inv]
      have every := criterionGeneratorDeterminesAction x gen _ _ a
      refine ⟨α,β,fun h n => ?_⟩
      have he := congrArg (fun u : H →* MulAut N => u h (α n)) every
      change ψ (β h) (α n)=α (φ h (α.symm (α n))) at he
      rwa [α.symm_apply_apply,eq_comm] at he

end CyclicActions

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms

section Inner

variable {N H : Type*} [Group N] [Group H]
variable (φ : H →* MulAut N) (t : H →* N)
variable (inner : ∀ h n, φ h n=t h*n*(t h)⁻¹)

local notation "S" => N ⋊[φ] H
local notation "ι" => (SemidirectProduct.inl : N →* S)

/-- Proof A modifies the complement by multiplying its elements by the inverse of the lift. -/
def criterionShearedComplement : H →* S where
  toFun h := ⟨(t h)⁻¹,h⟩
  map_one' := SemidirectProduct.ext (by change (t 1)⁻¹=1; rw [map_one,inv_one]) rfl
  map_mul' h k := by
    apply SemidirectProduct.ext
    · change (t (h*k))⁻¹=(t h)⁻¹*φ h (t k)⁻¹
      rw [inner,map_mul,mul_inv_rev]
      group
    · rfl

theorem criterionShearedComplementCommutes (n : N) (h : H) :
    Commute (criterionShearedComplement φ t inner h) (ι n) := by
  show criterionShearedComplement φ t inner h*ι n=ι n*criterionShearedComplement φ t inner h
  apply SemidirectProduct.ext
  · change (t h)⁻¹*φ h n=n*φ 1 (t h)⁻¹
    rw [inner,map_one]
    change (t h)⁻¹*(t h*n*(t h)⁻¹)=n*(t h)⁻¹
    group
  · change h*1=1*h
    rw [mul_one,one_mul]

theorem criterionShearedFactors (p : S) :
    ι (p.left*t p.right) * criterionShearedComplement φ t inner p.right = p := by
  apply SemidirectProduct.ext
  · change p.left*t p.right*φ 1 (t p.right)⁻¹=p.left
    rw [map_one]
    exact mul_inv_cancel_right _ _
  · exact one_mul _

theorem criterionShearedComplementNormal :
    (criterionShearedComplement φ t inner).range.Normal := by
  constructor
  rintro _ ⟨h,rfl⟩ p
  let s := criterionShearedComplement φ t inner
  let a := ι (p.left*t p.right)
  let k := s p.right
  have he : a*k=p := criterionShearedFactors φ t inner p
  have comm := (criterionShearedComplementCommutes φ t inner (p.left*t p.right)
    (p.right*h*p.right⁻¹)).eq
  change s (p.right*h*p.right⁻¹)*a=a*s (p.right*h*p.right⁻¹) at comm
  refine ⟨p.right*h*p.right⁻¹,?_⟩
  calc
    s (p.right*h*p.right⁻¹) = a*s (p.right*h*p.right⁻¹)*a⁻¹ := by
      rw [← comm,mul_inv_cancel_right]
    _ = (a*k)*s h*(a*k)⁻¹ := by
      dsimp [k]
      rw [map_mul,map_mul,map_inv]
      group
    _ = p*s h*p⁻¹ := by rw [he]

noncomputable def criterionInnerByShearing : S ≃* N × H := by
  let K := (criterionShearedComplement φ t inner).range
  let : K.Normal := criterionShearedComplementNormal φ t inner
  let : ((ι).range).Normal := semidirectBaseNormal φ
  have meet : (ι).range ⊓ K=⊥ := by
    apply bot_unique
    rintro _ ⟨hb,⟨h,rfl⟩⟩
    have hh := (semidirectMemBase φ _).mp hb
    change h=1 at hh
    exact Subgroup.mem_bot.mpr (hh ▸ map_one _)
  have full : internalFactorises (ι).range K := fun p =>
    ⟨⟨_,⟨p.left*t p.right,rfl⟩⟩,⟨_,⟨p.right,rfl⟩⟩,criterionShearedFactors φ t inner p⟩
  let e := internalIsoByMultiplication (ι).range K meet
    ((internalFactorisesIffFullProduct (ι).range K).mp full)
  let a := MonoidHom.ofInjective (f := ι) SemidirectProduct.inl_injective
  let b := MonoidHom.ofInjective (f := criterionShearedComplement φ t inner)
    (fun _ _ h => congrArg SemidirectProduct.right h)
  exact (a.prodCongr b |>.trans e).symm

/-- Proof B sends the original complement to the graph of its lift in the direct product. -/
def criterionInnerByUniversalProperty : S ≃* N × H := by
  let a : N →* N × H := MonoidHom.inl N H
  let b : H →* N × H := t.prod (MonoidHom.id H)
  have compatible : semidirectCompatible φ a b := by
    intro h n
    apply Prod.ext
    · exact inner h n
    · change (1 : H)=h*1*h⁻¹
      rw [mul_one,mul_inv_cancel]
  let f := semidirectMapFromFactors φ a b compatible
  exact
    { f with
      invFun := fun p => ⟨p.1*(t p.2)⁻¹,p.2⟩
      left_inv := fun p =>
        SemidirectProduct.ext (by change p.left*t p.right*(t (1*p.right))⁻¹=p.left; rw [one_mul]; group) (one_mul _)
      right_inv := fun p => Prod.ext
        (by change p.1*(t p.2)⁻¹*t p.2=p.1; group) (one_mul _) }

theorem criterionInnerUniversalFormula (p : S) :
    criterionInnerByUniversalProperty φ t inner p = (p.left*t p.right,p.right) := by
  change (p.left*t p.right,1*p.right)=(p.left*t p.right,p.right)
  rw [one_mul]

theorem criterionShearedComplementExactlyPreimage (p : S) :
    p ∈ (criterionShearedComplement φ t inner).range ↔
      (criterionInnerByUniversalProperty φ t inner p).1=1 := by
  rw [criterionInnerUniversalFormula]
  constructor
  · rintro ⟨h,rfl⟩
    exact inv_mul_cancel _
  · intro he
    exact ⟨p.right,SemidirectProduct.ext (eq_inv_of_mul_eq_one_left he).symm rfl⟩

theorem criterionInnerShearingInverseFormula (p : N × H) :
    (criterionInnerByShearing φ t inner).symm p =
      (⟨p.1*(t p.2)⁻¹,p.2⟩ : S) := by
  change (ι p.1) * criterionShearedComplement φ t inner p.2 = _
  apply SemidirectProduct.ext
  · change p.1 * φ 1 (t p.2)⁻¹ = p.1*(t p.2)⁻¹
    rw [map_one]
    rfl
  · exact one_mul _

theorem criterionInnerShearingFormula (p : S) :
    criterionInnerByShearing φ t inner p=(p.left*t p.right,p.right) := by
  apply (criterionInnerByShearing φ t inner).symm.injective
  rw [MulEquiv.symm_apply_apply,criterionInnerShearingInverseFormula]
  apply SemidirectProduct.ext
  · change p.left = p.left * t p.right * (t p.right)⁻¹
    exact (mul_inv_cancel_right _ _).symm
  · rfl

noncomputable def criterionCentrelessInnerLift (centreless : Subgroup.center N=⊥)
    (allInner : ∀ h : H, φ h ∈ innerAutomorphisms N) : H →* N :=
  (innerIsoOnCentrelessGroup centreless).symm.toMonoidHom.comp
    (φ.codRestrict (innerAutomorphisms N) allInner)

theorem criterionCentrelessInnerLiftRule (centreless : Subgroup.center N=⊥)
    (allInner : ∀ h : H, φ h ∈ innerAutomorphisms N) (h : H) (n : N) :
    φ h n=criterionCentrelessInnerLift φ centreless allInner h*n*
      (criterionCentrelessInnerLift φ centreless allInner h)⁻¹ := by
  let e := innerIsoOnCentrelessGroup centreless
  let a : innerAutomorphisms N := ⟨φ h,allInner h⟩
  have he := congrArg (fun y : innerAutomorphisms N => y.val n) (e.apply_symm_apply a)
  exact he.symm

end Inner

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts

section Converse

variable {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N)

local notation "N₁" => (SemidirectProduct.inl : N →* (N ⋊[φ] H))
local notation "N₂" => (SemidirectProduct.inl : N →* (N ⋊[ψ] H))
local notation "H₁" => (SemidirectProduct.inr : H →* (N ⋊[φ] H))
local notation "H₂" => (SemidirectProduct.inr : H →* (N ⋊[ψ] H))

theorem criterionConverseMoveComplement (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H))
    (base : (N₁).range.map θ.toMonoidHom=(N₂).range)
    (g : N ⋊[ψ] H)
    (moves : ((H₁).range.map θ.toMonoidHom).map (MulAut.conj g).toMonoidHom=(H₂).range) :
    equivalentActions φ ψ := by
  let t := θ.trans (MulAut.conj g)
  have heN : (N₁).range.map t.toMonoidHom=(N₂).range := by
    change (N₁).range.map ((MulAut.conj g).toMonoidHom.comp θ.toMonoidHom)=(N₂).range
    rw [← Subgroup.map_map,base]
    let : (N₂).range.Normal := semidirectBaseNormal ψ
    exact Subgroup.Normal.map_conj_eq (N₂).range g
  have heH : (H₁).range.map t.toMonoidHom=(H₂).range := by
    change (H₁).range.map ((MulAut.conj g).toMonoidHom.comp θ.toMonoidHom)=(H₂).range
    rwa [← Subgroup.map_map]
  exact ⟨criterionRecoverBase φ ψ t heN,criterionRecoverComplement φ ψ t heH,
    criterionRecoverCompatibility φ ψ t heN heH⟩

private theorem criterionPowerOfCoprimePowers {U : Type*} [Group U] (u : U) (n m : ℕ)
    (cop : n.Coprime m) (un : u^n=1) (um : u^m=1) : u=1 := by
  let a := Int.gcdA n m
  let b := Int.gcdB n m
  have he : (1 : ℤ)=n*a+m*b := by
    have eq := Int.gcd_eq_gcd_ab (n : ℤ) (m : ℤ)
    rw [Int.gcd_natCast_natCast, cop.gcd_eq_one] at eq
    exact eq
  calc
    u = u^(1 : ℤ) := (zpow_one _).symm
    _ = (u^n)^a*(u^m)^b := by rw [he,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    _ = 1 := by rw [un,um,one_zpow,one_zpow,mul_one]

theorem criterionBaseExactlyPowerSolutions [Finite N] [Finite H]
    (cop : (Nat.card N).Coprime (Nat.card H)) (u : N ⋊[φ] H) :
    u ∈ (N₁).range ↔ u^Nat.card N=1 := by
  constructor
  · rintro ⟨n,rfl⟩
    rw [← map_pow,pow_card_eq_one',map_one]
  · intro hu
    apply (semidirectMemBase φ u).mpr
    let π : (N ⋊[φ] H) →* H := SemidirectProduct.rightHom
    have hr : u.right ^ Nat.card N = 1 := by
      change π u ^ Nat.card N=1
      rw [← map_pow,hu,map_one]
    exact criterionPowerOfCoprimePowers u.right (Nat.card N) (Nat.card H)
      cop hr (pow_card_eq_one' (x := u.right))

theorem criterionCoprimeBasePreserved [Finite N] [Finite H]
    (cop : (Nat.card N).Coprime (Nat.card H)) (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H)) :
    (N₁).range.map θ.toMonoidHom=(N₂).range := by
  ext u
  obtain ⟨v,rfl⟩ := θ.surjective u
  rw [Subgroup.mem_map_equiv,θ.symm_apply_apply,criterionBaseExactlyPowerSolutions φ cop,
    criterionBaseExactlyPowerSolutions ψ cop, ← map_pow, ← θ.map_one, θ.injective.eq_iff]

theorem criterionImageComplement (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H))
    (base : (N₁).range.map θ.toMonoidHom=(N₂).range) :
    let K := (H₁).range.map θ.toMonoidHom
    (N₂).range ⊓ K=⊥ ∧ internalFactorises (N₂).range K := by
  have split := internalTransportExternal φ θ
  rw [← MonoidHom.map_range,← MonoidHom.map_range,base] at split
  exact split.2

theorem criterionConverseWithConjugateComplements [Finite N] [Finite H]
    (cop : (Nat.card N).Coprime (Nat.card H))
    (conjugate : ∀ K : Subgroup (N ⋊[ψ] H), (N₂).range ⊓ K=⊥ →
      internalFactorises (N₂).range K →
      ∃ g : N ⋊[ψ] H, K.map (MulAut.conj g).toMonoidHom=(H₂).range) :
    Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) ↔ equivalentActions φ ψ := by
  constructor
  · rintro ⟨θ⟩
    have base := criterionCoprimeBasePreserved φ ψ cop θ
    have c := criterionImageComplement φ ψ θ base
    obtain ⟨g,he⟩ := conjugate _ c.1 c.2
    exact criterionConverseMoveComplement φ ψ θ base g he
  · rintro ⟨α,β,e⟩
    exact ⟨criterionIsoByFormula φ ψ α β e⟩

open scoped Pointwise

theorem criterionPrimePowerComplementsConjugate [Finite N] [Finite H]
    (p k : ℕ) [Fact p.Prime] (cardH : Nat.card H=p^k)
    (cop : (Nat.card N).Coprime (Nat.card H))
    (K : Subgroup (N ⋊[ψ] H)) (meet : (N₂).range ⊓ K=⊥)
    (full : internalFactorises (N₂).range K) :
    ∃ g : N ⋊[ψ] H, K.map (MulAut.conj g).toMonoidHom=(H₂).range := by
  let : (N₂).range.Normal := semidirectBaseNormal ψ
  let : Finite (N ⋊[ψ] H) := Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm
  let e := (internalComplementBySecondIso (N₂).range K full meet).trans (semidirectQuotientByBase ψ)
  have sizeK : Nat.card K=p^k := (Nat.card_congr e.toEquiv).trans cardH
  have sizeH : Nat.card (H₂).range=p^k :=
    (Nat.card_congr (MonoidHom.ofInjective (f := H₂) SemidirectProduct.inr_injective).toEquiv).symm.trans cardH
  cases k with
  | zero =>
    rw [pow_zero] at sizeK sizeH
    rw [(Subgroup.eq_bot_iff_card K).mpr sizeK,(Subgroup.eq_bot_iff_card _).mpr sizeH]
    exact ⟨1,Subgroup.map_bot _⟩
  | succ k =>
    have prime : p.Prime := Fact.out
    have divH : p∣Nat.card H := by rw [cardH,pow_succ']; exact dvd_mul_right p _
    have ndvdN : ¬ p∣Nat.card N := by
      intro d
      have hh := Nat.dvd_gcd d divH
      rw [cop.gcd_eq_one] at hh
      exact prime.not_dvd_one hh
    have fullSize : Nat.card (N ⋊[ψ] H)=Nat.card N*p^(k+1) := by
      rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,cardH]
    have multiplicity : (Nat.card (N ⋊[ψ] H)).factorization p=k+1 := by
      rw [fullSize,Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ prime.ne_zero),
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd ndvdN,
        Nat.factorization_pow_self prime,zero_add]
    let P := Sylow.ofCard K (by rw [multiplicity,sizeK])
    let Q := Sylow.ofCard (H₂).range (by rw [multiplicity,sizeH])
    obtain ⟨g,eq⟩ := MulAction.exists_smul_eq (N ⋊[ψ] H) P Q
    exact ⟨g,congrArg Sylow.toSubgroup eq⟩

theorem criterionCoprimeWithPrimePowerActor [Finite N] [Finite H]
    (p k : ℕ) [Fact p.Prime] (cardH : Nat.card H=p^k)
    (cop : (Nat.card N).Coprime (Nat.card H)) :
    Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) ↔ equivalentActions φ ψ :=
  criterionConverseWithConjugateComplements φ ψ cop
    (criterionPrimePowerComplementsConjugate ψ p k cardH cop)

end Converse

end

section

open Arche.Lessons.Homomorphisms.MapsFromCyclic

section Counting

variable {N H : Type*} [Group N] [Group H]

local notation "Actions" => H →* MulAut N

theorem criterionEquivalentActionsReflexive (φ : Actions) : equivalentActions φ φ :=
  ⟨1,1,fun _ _ => rfl⟩

theorem criterionEquivalentActionsSymmetric {φ ψ : Actions}
    (h : equivalentActions φ ψ) : equivalentActions ψ φ := by
  obtain ⟨α,β,e⟩ := h
  refine ⟨α.symm,β.symm,fun k n => ?_⟩
  apply α.injective
  rw [α.apply_symm_apply,e,β.apply_symm_apply,α.apply_symm_apply]

theorem criterionEquivalentActionsTransitive {φ ψ ω : Actions}
    (h : equivalentActions φ ψ) (k : equivalentActions ψ ω) : equivalentActions φ ω := by
  obtain ⟨α,β,a⟩ := h
  obtain ⟨γ,δ,b⟩ := k
  refine ⟨γ*α,δ*β,fun h n => ?_⟩
  change γ (α (φ h n))=ω (δ (β h)) (γ (α n))
  rw [a,b]

def criterionActionOrbitSetoid : Setoid Actions where
  r := equivalentActions
  iseqv := ⟨criterionEquivalentActionsReflexive,criterionEquivalentActionsSymmetric,
    criterionEquivalentActionsTransitive⟩

def criterionProductIsoSetoid : Setoid Actions where
  r φ ψ := Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H))
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

local notation "Orbits" => Quotient (criterionActionOrbitSetoid (N := N) (H := H))
local notation "Classes" => Quotient (criterionProductIsoSetoid (N := N) (H := H))

def criterionOrbitToIsoClass : Orbits → Classes :=
  Quotient.map' id fun _ _ h => by
    obtain ⟨α,β,e⟩ := h
    exact ⟨criterionIsoByFormula _ _ α β e⟩

theorem criterionOrbitToIsoClassSurjective :
    Function.Surjective (criterionOrbitToIsoClass (N := N) (H := H)) := by
  intro y
  refine Quotient.inductionOn' y ?_
  intro φ
  exact ⟨Quotient.mk'' φ,rfl⟩

theorem criterionOrbitToIsoClassInjective
    (converse : ∀ φ ψ : Actions,
      Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) → equivalentActions φ ψ) :
    Function.Injective (criterionOrbitToIsoClass (N := N) (H := H)) := by
  intro x y he
  induction x using Quotient.inductionOn' with
  | _ φ =>
    induction y using Quotient.inductionOn' with
    | _ ψ =>
      apply Quotient.sound
      exact converse φ ψ (Quotient.exact he)

noncomputable def criterionOrbitsClassifyProducts
    (converse : ∀ φ ψ : Actions,
      Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) → equivalentActions φ ψ) :
    Orbits ≃ Classes :=
  Equiv.ofBijective criterionOrbitToIsoClass
    ⟨criterionOrbitToIsoClassInjective converse,criterionOrbitToIsoClassSurjective⟩

end Counting

section CyclicImages

variable {N H : Type*} [Group N] [CommGroup H] (x : H) (gen : Subgroup.zpowers x=⊤)

include gen in
theorem criterionCyclicActionImageDividesOrder (φ : H →* MulAut N) :
    Nat.card φ.range ∣ orderOf x := by
  rw [criterionCyclicActionRange φ x gen, Nat.card_zpowers]
  exact orderOf_dvd_iff_pow_eq_one.mpr (generatorImageCondition x φ)

include gen in
theorem criterionCyclicSubgroupAsImage (C : Subgroup (MulAut N)) [IsCyclic C]
    (divides : Nat.card C ∣ orderOf x) :
    ∃ φ : H →* MulAut N, φ.range=C := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := C)
  have genC : Subgroup.zpowers g=⊤ := (Subgroup.eq_top_iff' _).mpr hg
  have order : orderOf (g.val : MulAut N) ∣ orderOf x := by
    rw [Subgroup.orderOf_coe,orderOf_eq_card_of_zpowers_eq_top genC]
    exact divides
  let root : {a : MulAut N // a ^ orderOf x=1} :=
    ⟨g,orderOf_dvd_iff_pow_eq_one.mp order⟩
  let φ := (generatorImageEquiv x gen).symm root
  have atX : φ x=g.val :=
    congrArg Subtype.val ((generatorImageEquiv x gen).apply_symm_apply root)
  refine ⟨φ,?_⟩
  rw [criterionCyclicActionRange φ x gen,atX]
  exact (MonoidHom.map_zpowers C.subtype g).symm.trans (by rw [genC,Subgroup.map_top,C.range_subtype])

theorem criterionPrimeOrderNontrivialActionIsInjective [Finite H]
    (p : ℕ) (prime : p.Prime) (card : Nat.card H=p) (φ : H →* MulAut N) (nontrivial : φ≠1) :
    Function.Injective φ := by
  have d : Nat.card φ.ker ∣ p := card ▸ φ.ker.card_subgroup_dvd_card
  rcases (Nat.dvd_prime prime).mp d with size | size
  · exact (MonoidHom.ker_eq_bot_iff φ).mp ((Subgroup.eq_bot_iff_card _).mpr size)
  · have eq : φ.ker=⊤ := (Subgroup.card_eq_iff_eq_top _).mp (size.trans card.symm)
    exact (nontrivial (MonoidHom.ker_eq_top_iff.mp eq)).elim

theorem criterionPrimeOrderActionImageHasOrder [Finite H]
    (p : ℕ) (prime : p.Prime) (card : Nat.card H=p) (φ : H →* MulAut N) (nontrivial : φ≠1) :
    Nat.card φ.range=p :=
  (Nat.card_congr (MonoidHom.ofInjective
    (criterionPrimeOrderNontrivialActionIsInjective p prime card φ nontrivial)).toEquiv).symm.trans card

include x gen in
theorem criterionFiniteCyclicOrbitIffConjugateImage [Finite H]
    (φ ψ : H →* MulAut N) :
    equivalentActions φ ψ ↔
      ∃ α : MulAut N, φ.range.map (MulAut.conj α).toMonoidHom=ψ.range :=
  ⟨criterionEquivalentActionsConjugateImages φ ψ,
    fun ⟨α,h⟩ => criterionFiniteCyclicByChangingGenerator φ ψ x gen α h⟩

include x gen in
theorem criterionPrimeOrderSubgroupRealized [Finite H]
    (p : ℕ) (prime : p.Prime) (card : Nat.card H = p)
    (P : Subgroup (MulAut N)) (cardP : Nat.card P = p) :
    ∃ φ : H →* MulAut N, φ ≠ 1 ∧ φ.range = P := by
  let : Fact p.Prime := ⟨prime⟩
  let : IsCyclic P := isCyclic_of_prime_card cardP
  obtain ⟨φ, rangeφ⟩ := criterionCyclicSubgroupAsImage x gen P (by
    rw [orderOf_eq_card_of_zpowers_eq_top gen, cardP, card])
  refine ⟨φ, ?_, rangeφ⟩
  intro trivial
  have Pbot : P = ⊥ := by simpa [trivial] using rangeφ.symm
  have hp : p = 1 := by rw [← cardP, Pbot, Subgroup.card_bot]
  exact prime.ne_one hp

include x gen in
theorem criterionPrimeOrderActionsOneIsoClass [Finite H]
    (p : ℕ) (prime : p.Prime) (card : Nat.card H=p)
    (conjugate : ∀ A B : Subgroup (MulAut N), Nat.card A=p → Nat.card B=p →
      ∃ α : MulAut N, A.map (MulAut.conj α).toMonoidHom=B)
    (φ ψ : H →* MulAut N) (nontrivialφ : φ≠1) (nontrivialψ : ψ≠1) :
    Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) := by
  obtain ⟨α,he⟩ := conjugate φ.range ψ.range
    (criterionPrimeOrderActionImageHasOrder p prime card φ nontrivialφ)
    (criterionPrimeOrderActionImageHasOrder p prime card ψ nontrivialψ)
  obtain ⟨a,b,compatible⟩ := (criterionFiniteCyclicOrbitIffConjugateImage x gen φ ψ).mpr ⟨α,he⟩
  exact ⟨criterionIsoByFormula φ ψ a b compatible⟩

def criterionSmallCyclicImages (N : Type*) [Group N] (m : ℕ) :=
  {S : Subgroup (MulAut N) // IsCyclic S ∧ Nat.card S ∣ m}

private theorem criterionConjComposition {G : Type*} [Group G] (a b : G) :
    (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom = (MulAut.conj (a*b)).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  rw [map_mul]
  rfl

def criterionConjugateCyclicImagesSetoid (m : ℕ) : Setoid (criterionSmallCyclicImages N m) where
  r A B := ∃ a : MulAut N, A.val.map (MulAut.conj a).toMonoidHom=B.val
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro A
      exact ⟨1,by rw [map_one]; exact Subgroup.map_id _⟩
    · intro A B he
      obtain ⟨a,ha⟩ := he
      refine ⟨a⁻¹,?_⟩
      rw [← ha,Subgroup.map_map,criterionConjComposition,inv_mul_cancel,map_one]
      exact Subgroup.map_id _
    · intro A B C ab bc
      obtain ⟨a,ha⟩ := ab
      obtain ⟨b,hb⟩ := bc
      refine ⟨b*a,?_⟩
      rw [← criterionConjComposition,← Subgroup.map_map,ha,hb]

include gen in
private def criterionRangeInCyclicImages (φ : H →* MulAut N) :
    criterionSmallCyclicImages N (orderOf x) :=
  let : IsCyclic H := ⟨⟨x, (Subgroup.eq_top_iff' _).mp gen⟩⟩
  ⟨φ.range,isCyclic_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective,
    criterionCyclicActionImageDividesOrder x gen φ⟩

/-- Quotienting the image assignment by the two equivalence relations yields the written bijection. -/
noncomputable def criterionFiniteCyclicOrbitsByImages [Finite H] :
    Quotient (criterionActionOrbitSetoid (N := N) (H := H)) ≃
      Quotient (criterionConjugateCyclicImagesSetoid (N := N) (orderOf x)) := by
  let f : Quotient (criterionActionOrbitSetoid (N := N) (H := H)) →
      Quotient (criterionConjugateCyclicImagesSetoid (N := N) (orderOf x)) :=
    Quotient.map' (criterionRangeInCyclicImages x gen) (fun φ ψ relates =>
    (criterionFiniteCyclicOrbitIffConjugateImage x gen φ ψ).mp relates)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    induction a using Quotient.inductionOn' with
    | _ φ =>
      induction b using Quotient.inductionOn' with
      | _ ψ =>
        exact Quotient.sound ((criterionFiniteCyclicOrbitIffConjugateImage x gen φ ψ).mpr
          (Quotient.exact he))
  · intro y
    induction y using Quotient.inductionOn' with
    | _ S =>
      let : IsCyclic S.val := S.property.1
      obtain ⟨φ,image⟩ := criterionCyclicSubgroupAsImage x gen S.val S.property.2
      refine ⟨Quotient.mk'' φ,?_⟩
      exact congrArg Quotient.mk'' (Subtype.ext image)

end CyclicImages

section CyclicPrimeSubgroups

variable {A : Type*} [Group A] [IsCyclic A] {p : ℕ}

theorem criterionInfiniteCyclicHasNoPrimeOrderSubgroup [Infinite A] (prime : p.Prime)
    (P : Subgroup A) : Nat.card P ≠ p := by
  intro card
  have nonbot : P ≠ ⊥ := by
    intro h
    exact prime.ne_one (by rw [← card, h, Subgroup.card_bot])
  let : Infinite P := IsCyclic.infinite_of_ne_bot nonbot
  exact prime.ne_zero (card.symm.trans Nat.card_eq_zero_of_infinite)

theorem criterionCyclicPrimeSubgroupsUnique (prime : p.Prime)
    (P Q : Subgroup A) (cardP : Nat.card P = p) (cardQ : Nat.card Q = p) : P = Q := by
  cases finite_or_infinite A with
  | inl h => exact IsCyclic.subgroup_eq_iff_card_eq.mpr (cardP.trans cardQ.symm)
  | inr h => exact (criterionInfiniteCyclicHasNoPrimeOrderSubgroup prime P cardP).elim

end CyclicPrimeSubgroups

section SylowContainment

open scoped Pointwise

variable {A : Type*} [Group A] [Finite A] (p : ℕ) [Fact p.Prime]

/-- Put the prime-order subgroups in Sylow subgroups, conjugate, and use uniqueness by order. -/
theorem criterionPrimeSubgroupsConjugateWithCyclicSylow
    (cyclic : ∀ S : Sylow p A, IsCyclic S)
    (P Q : Subgroup A) (pP : Nat.card P=p) (pQ : Nat.card Q=p) :
    ∃ a : A, P.map (MulAut.conj a).toMonoidHom=Q := by
  obtain ⟨S,hS⟩ := (IsPGroup.of_card (pP.trans (pow_one p).symm)).exists_le_sylow
  obtain ⟨T,hT⟩ := (IsPGroup.of_card (pQ.trans (pow_one p).symm)).exists_le_sylow
  obtain ⟨a,hST⟩ := MulAction.exists_smul_eq A S T
  have hST' : (S : Subgroup A).map (MulAut.conj a).toMonoidHom=T := congrArg Sylow.toSubgroup hST
  let R := P.map (MulAut.conj a).toMonoidHom
  have hR : R≤ T := hST' ▸ Subgroup.map_mono hS
  have pR : Nat.card R=p := (Nat.card_congr ((MulAut.conj a).subgroupMap P).toEquiv).symm.trans pP
  let : IsCyclic T := cyclic T
  have he : R.subgroupOf T = Q.subgroupOf T := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hT).toEquiv,pR,pQ]
  exact ⟨a,by
    have mapped := congrArg (Subgroup.map T.toSubgroup.subtype) he
    rwa [Subgroup.map_subgroupOf_eq_of_le hR,Subgroup.map_subgroupOf_eq_of_le hT] at mapped⟩

theorem criterionSylowIsCyclicWhenOnePrimeFactor
    (divides : p ∣ Nat.card A) (notSquare : ¬ p ^ 2 ∣ Nat.card A)
    (P : Sylow p A) : IsCyclic P := by
  have hp : p.Prime := Fact.out
  have pos := hp.factorization_pos_of_dvd Nat.card_pos.ne' divides
  have small : ¬ 2 ≤ Nat.factorization (Nat.card A) p :=
    fun h => notSquare ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
  have he : Nat.factorization (Nat.card A) p = 1 := by omega
  have card : Nat.card P = p := by rw [P.card_eq_multiplicity, he, pow_one]
  exact isCyclic_of_prime_card card

end SylowContainment

end

section

open Polynomial Module

section DiagonalizeByMinimalPolynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private theorem criterionNonzeroLinearFactor (A : End F V) (two : (minpoly F A).natDegree=2) (c : F) :
    aeval A (X-C c) ≠ 0 := by
  intro zero
  have bound := natDegree_le_of_dvd (minpoly.dvd F A zero) (X_sub_C_ne_zero c)
  rw [two,natDegree_X_sub_C] at bound
  omega

omit [FiniteDimensional F V] in
private theorem criterionEigenvectorFromSecondFactor
    (A : End F V) (two : (minpoly F A).natDegree=2) (c d : F)
    (factor : minpoly F A=(X-C c)*(X-C d)) :
    ∃ v : V, A.HasEigenvector c v := by
  obtain ⟨x,hx⟩ : ∃ x : V, aeval A (X-C d) x≠0 := by
    by_contra! h
    exact criterionNonzeroLinearFactor A two d (LinearMap.ext h)
  let v := aeval A (X-C d) x
  have evaluated : aeval A (X-C c) * aeval A (X-C d) = 0 := by
    rw [← map_mul,← factor,minpoly.aeval]
  refine ⟨v, Module.End.hasEigenvector_iff.mpr ⟨?_,hx⟩⟩
  have h := congrArg (fun T : End F V => T x) evaluated
  change aeval A (X-C c) v=0 at h
  apply Module.End.mem_eigenspace_iff.mpr
  simpa only [map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply,sub_eq_zero] using h

/-- Cayley–Hamilton bounds the minimal polynomial by two. Distinct linear factors
give two eigenvectors, while a single linear factor makes the operator scalar. -/
theorem criterionRankTwoEigenbasisOfRootPower [Nontrivial V] (rank : finrank F V=2)
    (q : ℕ) (positive : 0<q) (nonzero : (q : F)≠0) (ζ : F) (primitive : IsPrimitiveRoot ζ q)
    (A : End F V) (power : A^q=1) :
    ∃ B : Basis (Fin 2) F V, ∃ d : Fin 2 → F, ∀ i, A (B i)=d i • B i := by
  classical
  let f := minpoly F A
  have integrable : IsIntegral F A := LinearMap.isIntegral A
  have monic : f.Monic := minpoly.monic integrable
  have annihilates : aeval A ((X : F[X])^q-C 1)=0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,map_one,power,sub_self]
  have dvdF : f ∣ X^q-C 1 := minpoly.dvd _ _ annihilates
  have sep : f.Separable :=
    (separable_X_pow_sub_C 1 nonzero one_ne_zero).of_dvd dvdF
  have splitsP : (X^q-(C 1 : F[X])).Splits := by
    rw [map_one,X_pow_sub_one_eq_prod positive primitive]
    exact Splits.prod (fun _ _ => Splits.X_sub_C _)
  have fSplit : f.Splits := splitsP.of_dvd
    (monic_X_pow_sub_C 1 positive.ne').ne_zero dvdF
  have low : 0 < f.natDegree := minpoly.natDegree_pos integrable
  have hi : f.natDegree ≤ 2 := by
    simpa only [A.charpoly_natDegree,rank] using
      natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly A) A.charpoly_monic.ne_zero
  have count := fSplit.natDegree_eq_card_roots
  rcases (show f.natDegree=1 ∨ f.natDegree=2 by omega) with single | double
  · obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp (count ▸ single)
    have linear : f=X-C c := by
      rw [fSplit.eq_X_sub_C_of_single_root hc, monic.leadingCoeff, map_one,one_mul]
    have eval := minpoly.aeval F A
    change aeval A f=0 at eval
    rw [linear,map_sub,aeval_X,aeval_C,sub_eq_zero] at eval
    let B : Basis (Fin 2) F V := Module.finBasisOfFinrankEq F V rank
    refine ⟨B,fun _ => c, fun i => ?_⟩
    exact congrArg (fun T : End F V => T (B i)) eval
  · obtain ⟨c,d,hcd⟩ := Multiset.card_eq_two.mp (count ▸ double)
    have neq : c≠d := by
      have nd := nodup_roots sep
      rw [hcd] at nd
      simpa using nd
    have fact : f=(X-C c)*(X-C d) := by
      rw [fSplit.eq_prod_roots_of_monic monic,hcd]
      simp
    obtain ⟨u,hu⟩ := criterionEigenvectorFromSecondFactor A double c d fact
    obtain ⟨v,hv⟩ := criterionEigenvectorFromSecondFactor A double d c (fact.trans (mul_comm _ _))
    let μ : Fin 2 → F := ![c,d]
    let w : Fin 2 → V := ![u,v]
    have injective : Function.Injective μ := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all [μ]
    have eig (i : Fin 2) : A.HasEigenvector (μ i) (w i) := by
      fin_cases i
      · exact hu
      · exact hv
    let B := basisOfLinearIndependentOfCardEqFinrank
      (A.eigenvectors_linearIndependent' μ injective w eig) (by rw [Fintype.card_fin,rank])
    refine ⟨B,μ,fun i => ?_⟩
    have point : B i=w i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
    rw [point]
    exact Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp (eig i)).1

end DiagonalizeByMinimalPolynomial

section FiniteField

open scoped MatrixGroups

theorem criterionPrimitiveRootModPrime (p q : ℕ) [Fact p.Prime]
    (divides : q∣p-1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ q := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have gen : Subgroup.zpowers g=⊤ := (Subgroup.eq_top_iff' _).mpr hg
  have count : orderOf g=p-1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top gen,Nat.card_eq_fintype_card,ZMod.card_units]
  obtain ⟨d,hd⟩ := divides
  have hdiv : orderOf g=q*d := count.trans hd
  have hp : 0 < orderOf g := orderOf_pos g
  let root := g^d
  have prim : IsPrimitiveRoot root q := (IsPrimitiveRoot.orderOf g).pow hp
    (hdiv.trans (mul_comm q d))
  refine ⟨(root : ZMod p),?_⟩
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [orderOf_units,← prim.eq_orderOf]

theorem criterionOrderQMatrixConjugatesToDiagonal (p q : ℕ) [Fact p.Prime] (positive : 0<q)
    (divides : q∣p-1) (A : GL (Fin 2) (ZMod p)) (power : A^q=1) :
    ∃ (P : GL (Fin 2) (ZMod p)) (d : Fin 2 → ZMod p),
      (↑(P*A*P⁻¹) : Matrix (Fin 2) (Fin 2) (ZMod p))=Matrix.diagonal d := by
  let F := ZMod p
  let V := Fin 2 → F
  let lin := Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F V)
  let A' : V ≃ₗ[F] V := lin A
  have powA : (A'.toLinearMap : End F V)^q=1 := by
    change ((Matrix.GeneralLinearGroup.toLin A).val : End F V)^q=1
    rw [← Units.val_pow_eq_pow_val,← map_pow,power,map_one]
    rfl
  have pPrime : p.Prime := Fact.out
  have two := pPrime.two_le
  have less : q<p := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0<p-1) divides) (by omega)
  have nonzero : (q : F)≠0 := by
    intro he
    have d := (ZMod.natCast_eq_zero_iff q p).mp he
    exact (Nat.not_dvd_of_pos_of_lt positive less) d
  obtain ⟨ζ,root⟩ := criterionPrimitiveRootModPrime p q divides
  have rank : finrank F V=2 := (Module.finrank_fintype_fun_eq_card F).trans (Fintype.card_fin 2)
  obtain ⟨B,d,hB⟩ := criterionRankTwoEigenbasisOfRootPower rank q positive nonzero ζ root A'.toLinearMap powA
  let std := Pi.basisFun F (Fin 2)
  let s := B.equiv std (Equiv.refl _)
  let P := lin.symm s
  refine ⟨P,d,?_⟩
  apply (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) F ≃ₐ[F] End F V).injective
  change ((lin (P*A*P⁻¹)).toLinearMap : End F V)=Matrix.toLin' (Matrix.diagonal d)
  rw [map_mul,map_mul,map_inv,lin.apply_symm_apply]
  apply std.ext
  intro i
  have atBasis : s (B i)=std i := Basis.equiv_apply _ _ _ _
  have sInv : s.symm (std i)=B i := s.symm_apply_eq.mpr atBasis.symm
  change s (A' (s.symm (std i)))=(Matrix.toLin' (Matrix.diagonal d)) (std i)
  rw [sInv]
  have eq := hB i
  change A' (B i)=d i • B i at eq
  rw [eq,map_smul,atBasis]
  simp [std, Matrix.toLin'_apply]
  ext j
  by_cases hj : j=i
  · subst j; simp
  · simp [hj]

end FiniteField

end

section

open Polynomial
open scoped MatrixGroups

section DiagonalPairs

variable {F : Type*} [Field F]

private theorem criterionDiagonalPairRoots (d : Fin 2 → F) :
    (Matrix.diagonal d).charpoly.roots = {d 0,d 1} := by
  rw [Matrix.charpoly_diagonal,Fin.prod_univ_two,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,roots_X_sub_C]
  rfl

theorem criterionConjugateDiagonalsMatchEigenvalues (d e : Fin 2 → F) (P : GL (Fin 2) F)
    (conj : P.val * Matrix.diagonal d * (P⁻¹).val = Matrix.diagonal e) :
    (d 0=e 0 ∧ d 1=e 1) ∨ (d 0=e 1 ∧ d 1=e 0) := by
  have sides := congrArg (Matrix.charpoly (n := Fin 2) (R := F)) conj
  have invariant := Matrix.charpoly_units_conj P (Matrix.diagonal d)
  rw [← Matrix.GeneralLinearGroup.coe_inv] at invariant
  have he : (Matrix.diagonal d).charpoly=(Matrix.diagonal e).charpoly :=
    invariant.symm.trans sides
  have roots : ({d 0,d 1} : Multiset F)={e 0,e 1} :=
    (criterionDiagonalPairRoots d).symm.trans
      ((congrArg Polynomial.roots he).trans (criterionDiagonalPairRoots e))
  rcases Multiset.cons_eq_cons.mp roots with ⟨eq₀,eq₁⟩ | ⟨_,cs,first,second⟩
  · exact Or.inl ⟨eq₀,by simpa using eq₁⟩
  · exact Or.inr ⟨(Multiset.singleton_eq_cons_iff cs).mp second |>.1.symm,
      (Multiset.singleton_eq_cons_iff cs).mp first |>.1⟩

private def criterionSwapTwoMatrix (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F :=
  !![0,1;1,0]

private theorem criterionSwapTwoSquare (F : Type*) [Field F] :
    criterionSwapTwoMatrix F * criterionSwapTwoMatrix F=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [criterionSwapTwoMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]

def criterionSwapTwoMatrixUnit (F : Type*) [Field F] : GL (Fin 2) F :=
  ⟨criterionSwapTwoMatrix F,criterionSwapTwoMatrix F,criterionSwapTwoSquare F,criterionSwapTwoSquare F⟩

theorem criterionSwapTwoConjugatesDiagonal (d : Fin 2 → F) :
    (criterionSwapTwoMatrixUnit F).val * Matrix.diagonal d * ((criterionSwapTwoMatrixUnit F)⁻¹).val =
      Matrix.diagonal ![d 1,d 0] := by
  change criterionSwapTwoMatrix F * Matrix.diagonal d * criterionSwapTwoMatrix F = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [criterionSwapTwoMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

end DiagonalPairs

end

section

section NamedCyclicOpening

open Arche.Lessons.Products.SemidirectProducts

private def criterionNamedReverseCyclicFactor {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (t u : R) (ht : t^m=1) (hu : u^m=1)
    (compatible : ∀ j : ZMod m, t^j.val=u^(-j).val) :
    ResidueTwistProduct m t ht ≃* ResidueTwistProduct m u hu where
  toFun p := residueTwistPair m u hu p.left.toAdd (-p.right.toAdd)
  invFun p := residueTwistPair m t ht p.left.toAdd (-p.right.toAdd)
  left_inv p := SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (neg_neg _))
  right_inv p := SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (neg_neg _))
  map_mul' := by
    rintro ⟨a,j⟩ ⟨b,k⟩
    change residueTwistPair m u hu
      (residueTwistPair m t ht a.toAdd j.toAdd * residueTwistPair m t ht b.toAdd k.toAdd).left.toAdd
      (-(residueTwistPair m t ht a.toAdd j.toAdd * residueTwistPair m t ht b.toAdd k.toAdd).right.toAdd) =
      residueTwistPair m u hu a.toAdd (-j.toAdd) * residueTwistPair m u hu b.toAdd (-k.toAdd)
    rw [residueTwistPairMul,residueTwistPairMul]
    change residueTwistPair m u hu (a.toAdd+t^j.toAdd.val*b.toAdd) (-(j.toAdd+k.toAdd)) =
      residueTwistPair m u hu (a.toAdd+u^(-j.toAdd).val*b.toAdd) (-j.toAdd+-k.toAdd)
    rw [compatible,neg_add]

private theorem criterionNamedSevenTwoPeriod : (2 : ZMod 7)^3=1 := by decide
private theorem criterionNamedSevenFourPeriod : (4 : ZMod 7)^3=1 := by decide

abbrev CriterionC7ByC3Two := ResidueTwistProduct 3 2 criterionNamedSevenTwoPeriod
abbrev CriterionC7ByC3Four := ResidueTwistProduct 3 4 criterionNamedSevenFourPeriod

def criterionNamedC7C3ChangesGenerator : CriterionC7ByC3Two ≃* CriterionC7ByC3Four :=
  criterionNamedReverseCyclicFactor 3 2 4 criterionNamedSevenTwoPeriod criterionNamedSevenFourPeriod (by decide)

theorem criterionNamedC7C3Opening (x : ZMod 7) (j : ZMod 3) :
    criterionNamedC7C3ChangesGenerator (residueTwistPair 3 2 criterionNamedSevenTwoPeriod x j) =
      residueTwistPair 3 4 criterionNamedSevenFourPeriod x (-j) ∧
    residueTwistPair 3 2 criterionNamedSevenTwoPeriod 0 1 * residueTwistPair 3 2 criterionNamedSevenTwoPeriod 1 0 =
      residueTwistPair 3 2 criterionNamedSevenTwoPeriod 2 1 ∧
    residueTwistPair 3 4 criterionNamedSevenFourPeriod 0 1 * residueTwistPair 3 4 criterionNamedSevenFourPeriod 1 0 =
      residueTwistPair 3 4 criterionNamedSevenFourPeriod 4 1 ∧
    (Finset.univ.image fun j : ZMod 3 => (2 : ZMod 7)^j.val) = {1,2,4} ∧
    (Finset.univ.image fun j : ZMod 3 => (4 : ZMod 7)^j.val) = {1,2,4} := by
  refine ⟨rfl,?_,?_,by decide,by decide⟩ <;> rw [residueTwistPairMul] <;> decide

theorem criterionNamedC8OutsideTwistSquare (t x : ZMod 8) (sq : t^2=1) :
    (involutiveTwistPair t sq x 1)^2=involutiveTwistPair t sq ((1+t)*x) 0 := by
  rw [pow_two,involutiveTwistPairMul1]
  rw [show (1+1 : ZMod 2)=0 by decide,add_mul,one_mul]

theorem criterionNamedC8OutsideSquareSolutions :
    (∀ x : ZMod 8, (1+3)*x=0 ↔ x=0 ∨ x=2 ∨ x=4 ∨ x=6) ∧
    (∀ x : ZMod 8, (1+5)*x=0 ↔ x=0 ∨ x=4) ∧
    (∀ x : ZMod 8, (1+7)*x=0) ∧
    (∀ x : ZMod 8, x+x=0 ↔ x=0 ∨ x=4) := by decide

theorem criterionNamedC8ImagesAndNonisomorphism (t u : ZMod 8) (ts : t^2=1) (us : u^2=1)
    (ht : t∈({3,5,7} : Finset (ZMod 8))) (hu : u∈({3,5,7} : Finset (ZMod 8))) (diff : t≠u) :
    (Finset.univ.image fun j : ZMod 2 => t^j.val)={1,t} ∧
    (Finset.univ.image fun j : ZMod 2 => u^j.val)={1,u} ∧
    ({1,t} : Finset (ZMod 8))≠{1,u} ∧
    ¬ Nonempty (InvolutiveTwist t ts ≃* InvolutiveTwist u us) := by
  have two : ∀ t : ZMod 8, (Finset.univ.image fun j : ZMod 2 => t^j.val)={1,t} := by decide
  have distinct : ∀ t u : ZMod 8, t≠1 → u≠1 → t≠u → ({1,t} : Finset (ZMod 8))≠{1,u} := by decide
  have hn : ∀ t∈({3,5,7} : Finset (ZMod 8)), t≠1 := by decide
  exact ⟨two t,two u,distinct t u (hn t ht) (hn u hu) diff,
    exercise18TwistEightDistinguished t u ts us ht hu diff⟩

abbrev CriterionC5ByC4Two := ResidueTwistProduct 4 (2 : ZMod 5) (by decide)
abbrev CriterionC5ByC4Three := ResidueTwistProduct 4 (3 : ZMod 5) (by decide)

def criterionNamedC5C4ChangesGenerator : CriterionC5ByC4Two ≃* CriterionC5ByC4Three :=
  criterionNamedReverseCyclicFactor 4 2 3 (by decide) (by decide) (by decide)

theorem criterionNamedC5C4Reindex (x : ZMod 5) (j : ZMod 4) :
    criterionNamedC5C4ChangesGenerator (residueTwistPair 4 2 (by decide) x j) =
      residueTwistPair 4 3 (by decide) x (3*j) := by
  change residueTwistPair 4 (3 : ZMod 5) (by decide) x (-j) =
    residueTwistPair 4 3 (by decide) x (3*j)
  rw [(by decide : ∀ j : ZMod 4, -j=3*j) j]

theorem criterionNamedC5C4ActionOrbits :
    (∀ t : (ZMod 5)ˣ, t^4=1) ∧ (1 : ZMod 5)^3=1 ∧ (2 : ZMod 5)^3=3 ∧
      (3 : ZMod 5)^3=2 ∧ (4 : ZMod 5)^3=4 := by decide

end NamedCyclicOpening

end

section

section NamedCyclicDicyclicExamples

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

private theorem criterionNamedNegFourth {R : Type*} [CommRing R] : (-1 : R)^4=1 := by norm_num

abbrev CriterionCyclicByInversionFour (n : ℕ) :=
  ResidueTwistProduct 4 (-1 : ZMod n) criterionNamedNegFourth

private def criterionNamedDicyclicMap (n : ℕ) : QuaternionGroup n → CriterionCyclicByInversionFour n
  | .a i => residueTwistPair 4 (-1 : ZMod n) criterionNamedNegFourth (i.val : ZMod n) ((2*i.val : ℕ) : ZMod 4)
  | .xa i => residueTwistPair 4 (-1 : ZMod n) criterionNamedNegFourth (-(i.val : ZMod n)) (1+((2*i.val : ℕ) : ZMod 4))

private def criterionNamedDicyclicInverse (n : ℕ) (p : CriterionCyclicByInversionFour n) :
    QuaternionGroup n :=
  let j := p.right.toAdd.val
  let x := if j%2=0 then p.left.toAdd else -p.left.toAdd
  let i := x.val + if x.val%2=j/2 then 0 else n
  if j%2=0 then QuaternionGroup.a (i : ZMod (2*n)) else QuaternionGroup.xa (i : ZMod (2*n))

def criterionNamedDic3ByWords : QuaternionGroup 3 ≃* CriterionCyclicByInversionFour 3 where
  toFun := criterionNamedDicyclicMap 3
  invFun := criterionNamedDicyclicInverse 3
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

def criterionNamedDic5ByWords : QuaternionGroup 5 ≃* CriterionCyclicByInversionFour 5 where
  toFun := criterionNamedDicyclicMap 5
  invFun := criterionNamedDicyclicInverse 5
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

private def criterionNamedDicyclicA (n : ℕ) : CriterionCyclicByInversionFour n :=
  residueTwistPair 4 (-1 : ZMod n) criterionNamedNegFourth 1 2
private def criterionNamedDicyclicB (n : ℕ) : CriterionCyclicByInversionFour n :=
  residueTwistPair 4 (-1 : ZMod n) criterionNamedNegFourth 0 1

theorem criterionNamedDic3Identities :
    orderOf (criterionNamedDicyclicA 3)=6 ∧
    criterionNamedDicyclicB 3^2=(criterionNamedDicyclicA 3)^3 ∧
    criterionNamedDicyclicB 3*criterionNamedDicyclicA 3*(criterionNamedDicyclicB 3)⁻¹ =
      (criterionNamedDicyclicA 3)⁻¹ := by
  refine ⟨?_,by decide,by decide⟩
  have eq := criterionNamedDic3ByWords.orderOf_eq (QuaternionGroup.a 1)
  exact eq.trans QuaternionGroup.orderOf_a_one

theorem criterionNamedDic5Identities :
    orderOf (criterionNamedDicyclicA 5)=10 ∧
    criterionNamedDicyclicB 5^2=(criterionNamedDicyclicA 5)^5 ∧
    criterionNamedDicyclicB 5*criterionNamedDicyclicA 5*(criterionNamedDicyclicB 5)⁻¹ =
      (criterionNamedDicyclicA 5)⁻¹ := by
  refine ⟨?_,by decide,by decide⟩
  have eq := criterionNamedDic5ByWords.orderOf_eq (QuaternionGroup.a 1)
  exact eq.trans QuaternionGroup.orderOf_a_one

theorem criterionNamedDic3KernelAndSpectrum :
    (Finset.univ.filter fun j : ZMod 4 => (-1 : ZMod 3)^j.val=1)={0,2} ∧
    (Finset.univ.filter fun x : CriterionCyclicByInversionFour 3 => x^2=1 ∧ x≠1).card=1 ∧
    (Finset.univ.filter fun x : CriterionCyclicByInversionFour 3 => x^4=1 ∧ x^2≠1).card=6 := by decide

theorem criterionNamedCentreCyclicTwist {R : Type*} [CommRing R] (t : R) (period : t^4=1)
    (x : R) (j : ZMod 4) :
    residueTwistPair 4 t period x j ∈ center (ResidueTwistProduct 4 t period) ↔ t*x=x ∧ t^j.val=1 := by
  let z := residueTwistPair 4 t period x j
  change z ∈ center (ResidueTwistProduct 4 t period) ↔ _
  constructor
  · intro central
    have hc := mem_center_iff.mp central
    have atAct := hc (residueTwistPair 4 t period 0 1)
    change residueTwistPair 4 t period 0 1 * residueTwistPair 4 t period x j =
      residueTwistPair 4 t period x j * residueTwistPair 4 t period 0 1 at atAct
    rw [residueTwistPairMul,residueTwistPairMul,mul_zero,add_zero,zero_add,show (1 : ZMod 4).val=1 by decide,pow_one] at atAct
    have atBase := hc (residueTwistPair 4 t period 1 0)
    change residueTwistPair 4 t period 1 0 * residueTwistPair 4 t period x j =
      residueTwistPair 4 t period x j * residueTwistPair 4 t period 1 0 at atBase
    rw [residueTwistPairMul,residueTwistPairMul,show (0 : ZMod 4).val=0 by rfl,pow_zero,one_mul,mul_one] at atBase
    have eq := (twistPairInjective atBase).1
    rw [add_comm 1] at eq
    exact ⟨(twistPairInjective atAct).1,(add_left_cancel eq).symm⟩
  · rintro ⟨fixed,periodJ⟩
    apply mem_center_iff.mpr
    rintro ⟨y,k⟩
    change residueTwistPair 4 t period y.toAdd k.toAdd * residueTwistPair 4 t period x j =
      residueTwistPair 4 t period x j * residueTwistPair 4 t period y.toAdd k.toAdd
    have powered (i : ℕ) : t^i*x=x := by
      induction i with
      | zero => rw [pow_zero,one_mul]
      | succ i ih => rw [pow_succ',mul_assoc,ih,fixed]
    rw [residueTwistPairMul,residueTwistPairMul,powered,periodJ,one_mul,add_comm y.toAdd,add_comm k.toAdd]

private theorem criterionNamedCentreCyclicTwistCount (t : ZMod 5) (period : t^4=1) :
    Nat.card (center (ResidueTwistProduct 4 t period)) =
      (Finset.univ.filter fun p : ZMod 5 × ZMod 4 => t*p.1=p.1 ∧ t^p.2.val=1).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply (cyclicTwistPairEquiv 4 (twistUnitOfPeriod 4 t period) (twistUnitOfPeriodPow 4 t period)).subtypeEquiv
  rintro ⟨x,j⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact criterionNamedCentreCyclicTwist t period x.toAdd j.toAdd

theorem criterionNamedFiveByFourCentreOrders :
    Nat.card (center (ResidueTwistProduct 4 (1 : ZMod 5) (by decide)))=20 ∧
    Nat.card (center CriterionC5ByC4Two)=1 ∧
    Nat.card (center CriterionC5ByC4Three)=1 ∧
    Nat.card (center (CriterionCyclicByInversionFour 5))=2 := by
  simp only [CriterionC5ByC4Two,CriterionC5ByC4Three,CriterionCyclicByInversionFour,criterionNamedCentreCyclicTwistCount]
  decide

end NamedCyclicDicyclicExamples

end

section

section NamedInfiniteCyclicImage

open Subgroup SemidirectProduct
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

variable {N : Type*} [Group N] [Finite N]
local notation "I" => Multiplicative ℤ

private abbrev criterionNamedProjection (φ : I →* MulAut N) : (N ⋊[φ] I) →* I := rightHom

private theorem criterionNamedFiniteOrderIffBase (φ : I →* MulAut N) (p : N ⋊[φ] I) :
    IsOfFinOrder p ↔ p ∈ (criterionNamedProjection φ).ker := by
  constructor
  · intro order
    obtain ⟨k,hk,eq⟩ := order.exists_pow_eq_one
    have hr := congrArg (criterionNamedProjection φ) eq
    rw [map_pow,map_one] at hr
    have r := congrArg Multiplicative.toAdd hr
    change (k : ℤ)*p.right.toAdd=0 at r
    have zero := (mul_eq_zero.mp r).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact Multiplicative.toAdd.injective zero
  · intro hp
    have eq : p = inl (φ:=φ) p.left := SemidirectProduct.ext rfl hp
    obtain ⟨k,pos,h⟩ := (isOfFinOrder_of_finite p.left).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,by rw [eq,← map_pow,h,map_one]⟩

private theorem criterionNamedIsomorphismPreservesBase (φ ψ : I →* MulAut N)
    (e : (N ⋊[φ] I) ≃* (N ⋊[ψ] I)) :
    (criterionNamedProjection φ).ker.map e.toMonoidHom=(criterionNamedProjection ψ).ker := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change q ∈ (criterionNamedProjection φ).ker at hq
    change e q ∈ (criterionNamedProjection ψ).ker
    have old := (criterionNamedFiniteOrderIffBase φ q).mpr hq
    rw [← criterionNamedFiniteOrderIffBase,← orderOf_pos_iff,e.orderOf_eq,orderOf_pos_iff]
    exact old
  · intro hp
    rw [← criterionNamedFiniteOrderIffBase] at hp
    refine ⟨e.symm p,(criterionNamedFiniteOrderIffBase φ _).mp ?_,e.apply_symm_apply _⟩
    rwa [← orderOf_pos_iff,e.symm.orderOf_eq,orderOf_pos_iff]

private noncomputable def criterionNamedBaseInclusion (φ : I →* MulAut N) :
    N ≃* (criterionNamedProjection φ).ker :=
  (MonoidHom.ofInjective (inl_injective (φ:=φ))).trans
    (MulEquiv.subgroupCongr (range_inl_eq_ker_rightHom (φ:=φ)))

private noncomputable def criterionNamedRestrictBase (φ ψ : I →* MulAut N)
    (e : (N ⋊[φ] I) ≃* (N ⋊[ψ] I)) : MulAut N :=
  (criterionNamedBaseInclusion φ).trans ((e.subgroupMap (criterionNamedProjection φ).ker).trans
    ((MulEquiv.subgroupCongr (criterionNamedIsomorphismPreservesBase φ ψ e)).trans
      (criterionNamedBaseInclusion ψ).symm))

private theorem criterionNamedRestrictBaseApply (φ ψ : I →* MulAut N)
    (e : (N ⋊[φ] I) ≃* (N ⋊[ψ] I)) (x : N) :
    e (inl x)=inl (criterionNamedRestrictBase φ ψ e x) := by
  let β := criterionNamedBaseInclusion ψ
  exact congrArg Subtype.val (β.apply_symm_apply
    ((MulEquiv.subgroupCongr (criterionNamedIsomorphismPreservesBase φ ψ e))
      ((e.subgroupMap (criterionNamedProjection φ).ker) (criterionNamedBaseInclusion φ x)))).symm

private def criterionNamedProjectionQuotient (φ : I →* MulAut N) :
    ((N ⋊[φ] I) ⧸ (criterionNamedProjection φ).ker) ≃* I :=
  QuotientGroup.quotientKerEquivOfRightInverse _ inr rightHom_inr

private def criterionNamedInducedQuotient (φ ψ : I →* MulAut N)
    (e : (N ⋊[φ] I) ≃* (N ⋊[ψ] I)) : MulAut I :=
  (criterionNamedProjectionQuotient φ).symm.trans
    ((QuotientGroup.congr _ _ e (criterionNamedIsomorphismPreservesBase φ ψ e)).trans
      (criterionNamedProjectionQuotient ψ))

private theorem criterionNamedInducedQuotientApply (φ ψ : I →* MulAut N)
    (e : (N ⋊[φ] I) ≃* (N ⋊[ψ] I)) (h : I) :
    (e (inr h)).right=criterionNamedInducedQuotient φ ψ e h := rfl

theorem criterionNamedInfiniteActionCompatibility {N : Type*} [CommGroup N] [Finite N]
    (φ ψ : I →* MulAut N) (e : (N ⋊[φ] I) ≃* (N ⋊[ψ] I)) (x : N) (h : I) :
    (criterionNamedRestrictBase φ ψ e) (φ h x) =
      ψ (criterionNamedInducedQuotient φ ψ e h) ((criterionNamedRestrictBase φ ψ e) x) := by
  let α := criterionNamedRestrictBase φ ψ e
  have move : (inr h : N ⋊[φ] I) * inl x = inl (φ h x)*inr h := by
    rw [inl_aut,mul_assoc (inr h * inl x),← map_mul,inv_mul_cancel,map_one,mul_one]
  have transported := congrArg e move
  simp only [map_mul,criterionNamedRestrictBaseApply φ ψ e] at transported
  have eq := congrArg SemidirectProduct.left transported
  change (e (inr h)).left * ψ (e (inr h)).right (α x) =
    α (φ h x) * ψ 1 (e (inr h)).left at eq
  rw [map_one,MulAut.one_apply,mul_comm (α (φ h x)),
    criterionNamedInducedQuotientApply φ ψ e] at eq
  exact (mul_left_cancel eq).symm

def criterionNamedIntegerUnitPowers {R : Type*} [CommRing R] (u : Rˣ) : I →* Rˣ where
  toFun j := u^j.toAdd
  map_one' := zpow_zero _
  map_mul' j k := zpow_add _ j.toAdd k.toAdd

def criterionNamedInfiniteScalarAction {R : Type*} [CommRing R] (u : Rˣ) :
    I →* MulAut (Multiplicative R) := (semiNamedScalarAction R).comp (criterionNamedIntegerUnitPowers u)

private def criterionNamedElevenFour : (ZMod 11)ˣ := ⟨4,3,by decide,by decide⟩
private def criterionNamedElevenFive : (ZMod 11)ˣ := ⟨5,9,by decide,by decide⟩

abbrev CriterionInfiniteFour := Multiplicative (ZMod 11) ⋊[criterionNamedInfiniteScalarAction criterionNamedElevenFour] I
abbrev CriterionInfiniteFive := Multiplicative (ZMod 11) ⋊[criterionNamedInfiniteScalarAction criterionNamedElevenFive] I

theorem criterionNamedInfiniteGeneratorsHaveSameImage :
    (criterionNamedInfiniteScalarAction criterionNamedElevenFour).range =
      (criterionNamedInfiniteScalarAction criterionNamedElevenFive).range := by
  have twice : criterionNamedElevenFour^2=criterionNamedElevenFive := by decide
  have thrice : criterionNamedElevenFive^3=criterionNamedElevenFour := by decide
  apply le_antisymm
  · rintro _ ⟨j,rfl⟩
    refine ⟨Multiplicative.ofAdd (3*j.toAdd),?_⟩
    apply congrArg (semiNamedScalarAction (ZMod 11))
    change criterionNamedElevenFive^(3*j.toAdd)=criterionNamedElevenFour^j.toAdd
    rw [zpow_mul,show (criterionNamedElevenFive ^ (3 : ℤ)) = criterionNamedElevenFive^3 by rfl,thrice]
  · rintro _ ⟨j,rfl⟩
    refine ⟨Multiplicative.ofAdd (2*j.toAdd),?_⟩
    apply congrArg (semiNamedScalarAction (ZMod 11))
    change criterionNamedElevenFour^(2*j.toAdd)=criterionNamedElevenFive^j.toAdd
    rw [zpow_mul,show (criterionNamedElevenFour ^ (2 : ℤ)) = criterionNamedElevenFour^2 by rfl,twice]

theorem criterionNamedInfiniteNotIsomorphic : ¬ Nonempty (CriterionInfiniteFour ≃* CriterionInfiniteFive) := by
  rintro ⟨e⟩
  let φ := criterionNamedInfiniteScalarAction criterionNamedElevenFour
  let ψ := criterionNamedInfiniteScalarAction criterionNamedElevenFive
  let α := criterionNamedRestrictBase φ ψ e
  let β := criterionNamedInducedQuotient φ ψ e
  let one : I := Multiplicative.ofAdd 1
  let n : Multiplicative (ZMod 11) := Multiplicative.ofAdd 1
  have scalar (j : I) (x : Multiplicative (ZMod 11)) :
      (ψ j x).toAdd=((criterionNamedElevenFive^j.toAdd : (ZMod 11)ˣ) : ZMod 11)*x.toAdd := rfl
  have chosen : (φ one n)=n^4 := by decide
  have t := criterionNamedInfiniteActionCompatibility φ ψ e n one
  change α (φ one n)=ψ (β one) (α n) at t
  rw [chosen,map_pow] at t
  have eq := congrArg Multiplicative.toAdd t
  rw [scalar] at eq
  change (4 : ℕ) • (α n).toAdd=((criterionNamedElevenFive^(β one).toAdd : (ZMod 11)ˣ) : ZMod 11)*(α n).toAdd at eq
  rw [nsmul_eq_mul] at eq
  have nonzero : (α n).toAdd≠0 := by
    intro zero
    have αn : α n=1 := Multiplicative.toAdd.injective zero
    exact (by decide : n≠1) (α.injective (αn.trans (map_one α).symm))
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have multiplier := mul_right_cancel₀ nonzero eq
  rcases (automorphismsIntegersExactlySigns β).2.1 with h|h
  · rw [show (β one).toAdd=1 from h] at multiplier
    exact (by decide : (4 : ZMod 11)≠5) multiplier
  · rw [show (β one).toAdd=-1 from h] at multiplier
    exact (by decide : (4 : ZMod 11)≠9) multiplier

end NamedInfiniteCyclicImage

end

section

section NamedPlaneInvolutions

open scoped BigOperators

abbrev CriterionPlane := Fin 2 → ZMod 3

private def criterionNamedPlaneDiagonal (v : CriterionPlane) : CriterionPlane := ![v 0,-v 1]

theorem criterionNamedPlaneEigenProjections (A : CriterionPlane ≃ₗ[ZMod 3] CriterionPlane)
    (sq : ∀ v, A (A v)=v) (v : CriterionPlane) :
    let plus := (2 : ZMod 3) • (v+A v)
    let minus := (2 : ZMod 3) • (v-A v)
    plus+minus=v ∧ A plus=plus ∧ A minus=-minus := by
  dsimp only
  constructor
  · ext i
    change 2*(v i+A v i)+2*(v i-A v i)=v i
    exact (by decide : ∀ a b : ZMod 3, 2*(a+b)+2*(a-b)=a) _ _
  · constructor
    · rw [map_smul,map_add,sq,add_comm]
    · rw [map_smul,map_sub,sq,← smul_neg,neg_sub]

theorem criterionNamedPlaneEigenIntersection (A : CriterionPlane ≃ₗ[ZMod 3] CriterionPlane)
    (v : CriterionPlane) (plus : A v=v) (minus : A v=-v) : v=0 := by
  ext i
  have eq := congrFun (plus.symm.trans minus) i
  exact (by decide : ∀ x : ZMod 3, x=-x → x=0) _ eq

theorem criterionNamedPlaneInvolutionNormalForms (A : CriterionPlane ≃ₗ[ZMod 3] CriterionPlane)
    (sq : ∀ v, A (A v)=v) :
    (∀ v, A v=v) ∨ (∀ v, A v=-v) ∨
      ∃ e : CriterionPlane ≃ₗ[ZMod 3] CriterionPlane, ∀ v, A (e v)=e (criterionNamedPlaneDiagonal v) := by
  classical
  by_cases positive : ∀ v, A v=v
  · exact Or.inl positive
  by_cases negative : ∀ v, A v=-v
  · exact Or.inr (Or.inl negative)
  push Not at positive negative
  obtain ⟨x,hx⟩ := negative
  obtain ⟨y,hy⟩ := positive
  let v : CriterionPlane := (2 : ZMod 3) • (x+A x)
  let w : CriterionPlane := (2 : ZMod 3) • (y-A y)
  have plus : A v=v := (criterionNamedPlaneEigenProjections A sq x).2.1
  have minus : A w=-w := (criterionNamedPlaneEigenProjections A sq y).2.2
  have hv : v≠0 := by
    intro hv
    have eq := (smul_eq_zero.mp hv).resolve_left (by decide : (2 : ZMod 3)≠0)
    exact hx (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq))
  have hw : w≠0 := by
    intro hw
    have eq := (smul_eq_zero.mp hw).resolve_left (by decide : (2 : ZMod 3)≠0)
    exact hy (sub_eq_zero.mp eq).symm
  have ind : LinearIndependent (ZMod 3) ![v,w] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have flipped := congrArg A h
    change A (a • v + b • w) = A 0 at flipped
    rw [map_add,map_smul,plus,map_smul,minus,map_zero,smul_neg] at flipped
    have twice : (2 : ZMod 3) • (a • v)=0 := by
      rw [two_smul]
      calc
        a • v + a • v = (a • v+b • w)+(a • v+-(b • w)) := by abel
        _ = 0 := by rw [h,flipped,add_zero]
    have av := (smul_eq_zero.mp twice).resolve_left (by decide : (2 : ZMod 3)≠0)
    have a0 := (smul_eq_zero.mp av).resolve_right hv
    have bw : b • w=0 := by rwa [a0,zero_smul,zero_add] at h
    exact ⟨a0,(smul_eq_zero.mp bw).resolve_right hw⟩
  let basis : Module.Basis (Fin 2) (ZMod 3) CriterionPlane :=
    basisOfLinearIndependentOfCardEqFinrank ind (Module.finrank_fintype_fun_eq_card _).symm
  have b0 : basis 0=v := by
    change (basisOfLinearIndependentOfCardEqFinrank _ _) 0=v
    rw [show (⇑(basisOfLinearIndependentOfCardEqFinrank ind (Module.finrank_fintype_fun_eq_card _).symm)) =
      ![v,w] from coe_basisOfLinearIndependentOfCardEqFinrank ind _]
    rfl
  have b1 : basis 1=w := by
    change (basisOfLinearIndependentOfCardEqFinrank _ _) 1=w
    rw [show (⇑(basisOfLinearIndependentOfCardEqFinrank ind (Module.finrank_fintype_fun_eq_card _).symm)) =
      ![v,w] from coe_basisOfLinearIndependentOfCardEqFinrank ind _]
    rfl
  have basisEval (c : CriterionPlane) : basis.equivFun.symm c = c 0 • v+c 1 • w := by
    rw [basis.equivFun_symm_apply,Fin.sum_univ_two,b0,b1]
  refine Or.inr (Or.inr ⟨basis.equivFun.symm,fun c => ?_⟩)
  rw [basisEval,basisEval,map_add,map_smul,plus,map_smul,minus,smul_neg,← neg_smul]
  rfl

theorem criterionNamedPlaneMatricesOfOrderTwo :
    (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A*A=1 ∧ A≠1).card=13 := by decide

end NamedPlaneInvolutions

end

section

section NamedInnerExamples

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev CriterionNamedQ8 := QuaternionGroup 2
private def criterionNamedI : CriterionNamedQ8 := QuaternionGroup.a 1
private def criterionNamedOdd : SemiNamedC 2 := Multiplicative.ofAdd 1

private theorem criterionNamedIConjugationSq : (MulAut.conj criterionNamedI)^2=1 := by
  apply MulEquiv.ext
  exact (by decide : ∀ q : CriterionNamedQ8,
    criterionNamedI * (criterionNamedI*q*criterionNamedI⁻¹) *criterionNamedI⁻¹=q)

def criterionNamedQ8InnerAction : SemiNamedC 2 →* MulAut CriterionNamedQ8 :=
  semiNamedCyclicPowers 2 (MulAut.conj criterionNamedI) criterionNamedIConjugationSq

abbrev CriterionQ8ByInnerC2 := CriterionNamedQ8 ⋊[criterionNamedQ8InnerAction] SemiNamedC 2

private theorem criterionNamedQ8ActionAtOdd :
    criterionNamedQ8InnerAction criterionNamedOdd=MulAut.conj criterionNamedI := by
  change (MulAut.conj criterionNamedI)^(1 : ZMod 2).val = _
  rw [show (1 : ZMod 2).val=1 by decide,pow_one]

theorem criterionNamedQ8InnerActionHasNoLift :
    (∀ h : SemiNamedC 2, ∃ q : CriterionNamedQ8, criterionNamedQ8InnerAction h=MulAut.conj q) ∧
    ¬ ∃ t : SemiNamedC 2 →* CriterionNamedQ8, ∀ h, criterionNamedQ8InnerAction h=MulAut.conj (t h) := by
  have two : ∀ h : SemiNamedC 2, h=1 ∨ h=criterionNamedOdd := by decide
  constructor
  · intro h
    rcases two h with rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨criterionNamedI,criterionNamedQ8ActionAtOdd⟩
  · rintro ⟨t,ht⟩
    have q := ht criterionNamedOdd
    rw [criterionNamedQ8ActionAtOdd] at q
    have sq : (t criterionNamedOdd)^2=1 := by
      rw [← map_pow,show criterionNamedOdd^2=1 by decide,map_one]
    exact (by decide : ∀ q : CriterionNamedQ8, q^2=1 →
      ¬ (∀ w : CriterionNamedQ8, criterionNamedI*w*criterionNamedI⁻¹=q*w*q⁻¹))
      (t criterionNamedOdd) sq (fun w => congrArg (fun f : MulAut CriterionNamedQ8 => f w) q)

theorem criterionNamedQ8OddSquareAndSolutions (q : CriterionNamedQ8) :
    (⟨q,criterionNamedOdd⟩ : CriterionQ8ByInnerC2)^2=
      (⟨q*(criterionNamedI*q*criterionNamedI⁻¹),1⟩ : CriterionQ8ByInnerC2) ∧
    ((⟨q,criterionNamedOdd⟩ : CriterionQ8ByInnerC2)^2=1 ↔
      criterionNamedI*q*criterionNamedI⁻¹=q⁻¹) := by
  have eq : (⟨q,criterionNamedOdd⟩ : CriterionQ8ByInnerC2)^2=
      (⟨q*(criterionNamedI*q*criterionNamedI⁻¹),1⟩ : CriterionQ8ByInnerC2) := by
    rw [pow_two]
    refine SemidirectProduct.ext ?_ (by change criterionNamedOdd*criterionNamedOdd=1; decide)
    change q*criterionNamedQ8InnerAction criterionNamedOdd q=_
    rw [criterionNamedQ8ActionAtOdd,MulAut.conj_apply]
  refine ⟨eq,?_⟩
  rw [eq]
  constructor
  · intro h
    exact (mul_eq_one_iff_inv_eq.mp (congrArg SemidirectProduct.left h)).symm
  · intro h
    exact SemidirectProduct.ext (by change q*(criterionNamedI*q*criterionNamedI⁻¹)=1; rw [h,mul_inv_cancel]) rfl

private theorem criterionNamedCardInvolutions {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card {p : G // orderOf p=2}=(Finset.univ.filter fun p : G => p^2=1 ∧ p≠1).card := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun p => orderOf_eq_prime_iff.trans (by simp)))

theorem criterionNamedQ8InvolutionCountsAndNonisomorphism :
    Nat.card {p : CriterionQ8ByInnerC2 // orderOf p=2}=7 ∧
    Nat.card {p : CriterionNamedQ8 × SemiNamedC 2 // orderOf p=2}=3 ∧
    ¬ Nonempty (CriterionQ8ByInnerC2 ≃* CriterionNamedQ8 × SemiNamedC 2) := by
  have twist : Nat.card {p : CriterionQ8ByInnerC2 // orderOf p=2}=7 := by
    rw [criterionNamedCardInvolutions]
    decide
  have direct : Nat.card {p : CriterionNamedQ8 × SemiNamedC 2 // orderOf p=2}=3 := by
    rw [criterionNamedCardInvolutions]
    decide
  refine ⟨twist,direct,?_⟩
  rintro ⟨e⟩
  have order (p : CriterionQ8ByInnerC2) : orderOf p=2 ↔ orderOf (e.toEquiv p)=2 := by
    change orderOf p=2 ↔ orderOf (e p)=2
    rw [MulEquiv.orderOf_eq]
  have eq : Nat.card {p : CriterionQ8ByInnerC2 // orderOf p=2} =
      Nat.card {p : CriterionNamedQ8 × SemiNamedC 2 // orderOf p=2} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv order)
  rw [twist,direct] at eq
  omega

theorem criterionNamedQ8ShearedElement (q : CriterionNamedQ8) :
    (⟨criterionNamedI⁻¹,criterionNamedOdd⟩ : CriterionQ8ByInnerC2) * ⟨q,1⟩ =
      ⟨q,1⟩ * ⟨criterionNamedI⁻¹,criterionNamedOdd⟩ ∧
    (⟨criterionNamedI⁻¹,criterionNamedOdd⟩ : CriterionQ8ByInnerC2)^2=⟨QuaternionGroup.a 2,1⟩ := by
  constructor
  · refine SemidirectProduct.ext ?_ rfl
    change criterionNamedI⁻¹ * criterionNamedQ8InnerAction criterionNamedOdd q =
      q * criterionNamedQ8InnerAction 1 criterionNamedI⁻¹
    rw [criterionNamedQ8ActionAtOdd,map_one,MulAut.one_apply,MulAut.conj_apply]
    group
  · decide

def criterionNamedS3SignLift : SemiNamedC 2 →* AutomorphismsS3 :=
  semiNamedCyclicPowers 2 automorphismsS3t12 (by decide)

def criterionNamedS3InnerAction := (MulAut.conj : AutomorphismsS3 →* MulAut AutomorphismsS3).comp criterionNamedS3SignLift

theorem criterionNamedS3InnerVersusTrivial :
    Nonempty ((AutomorphismsS3 ⋊[criterionNamedS3InnerAction] SemiNamedC 2) ≃*
      (AutomorphismsS3 ⋊[(1 : SemiNamedC 2 →* MulAut AutomorphismsS3)] SemiNamedC 2)) ∧
    ¬ equivalentActions criterionNamedS3InnerAction (1 : SemiNamedC 2 →* MulAut AutomorphismsS3) := by
  refine ⟨⟨(criterionInnerByUniversalProperty criterionNamedS3InnerAction criterionNamedS3SignLift (fun _ _ => rfl)).trans
    SemidirectProduct.mulEquivProd.symm⟩,?_⟩
  rintro ⟨α,β,e⟩
  have h := e criterionNamedOdd automorphismsS3cycle
  change α (criterionNamedS3InnerAction criterionNamedOdd automorphismsS3cycle)=α automorphismsS3cycle at h
  have eq := α.injective h
  exact (by decide : criterionNamedS3InnerAction criterionNamedOdd automorphismsS3cycle≠automorphismsS3cycle) eq

end NamedInnerExamples

end

section

section NamedEqualImages

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev CriterionNamedC3 := SemiNamedC 3
private abbrev CriterionNamedC4C2 := SemiNamedC 4 × SemiNamedC 2

private theorem criterionNamedNegSquare : (-1 : ZMod 3)^2=1 := by decide

private def criterionNamedOnC4 := cyclicTwistAction 4 (twistUnitOfPeriod 4 (-1 : ZMod 3) criterionNamedNegFourth)
  (twistUnitOfPeriodPow 4 (-1 : ZMod 3) criterionNamedNegFourth)
private def criterionNamedOnC2 := cyclicTwistAction 2 (twistUnitOfPeriod 2 (-1 : ZMod 3) criterionNamedNegSquare)
  (twistUnitOfPeriodPow 2 (-1 : ZMod 3) criterionNamedNegSquare)

def criterionNamedFirstAction : CriterionNamedC4C2 →* MulAut CriterionNamedC3 :=
  criterionNamedOnC4.comp (MonoidHom.fst _ _)
def criterionNamedSecondAction : CriterionNamedC4C2 →* MulAut CriterionNamedC3 :=
  criterionNamedOnC2.comp (MonoidHom.snd _ _)

abbrev CriterionSameImageFirst := CriterionNamedC3 ⋊[criterionNamedFirstAction] CriterionNamedC4C2
abbrev CriterionSameImageSecond := CriterionNamedC3 ⋊[criterionNamedSecondAction] CriterionNamedC4C2

private def criterionNamedNegationC3 : MulAut CriterionNamedC3 :=
  semiNamedScalarAction (ZMod 3) (-1)

private theorem criterionNamedFirstSecondParities (i : SemiNamedC 4) (j : SemiNamedC 2) :
    criterionNamedFirstAction (i,j) =
      (if i.toAdd.val%2=0 then (1 : MulAut CriterionNamedC3) else criterionNamedNegationC3) ∧
    criterionNamedSecondAction (i,j) =
      (if j.toAdd.val=0 then (1 : MulAut CriterionNamedC3) else criterionNamedNegationC3) := by
  constructor
  · apply MulEquiv.ext
    have eq : ∀ (i : SemiNamedC 4) (j : SemiNamedC 2) (x : CriterionNamedC3),
        criterionNamedFirstAction (i,j) x =
          (if i.toAdd.val%2=0 then (1 : MulAut CriterionNamedC3) else criterionNamedNegationC3) x := by decide
    exact eq i j
  · apply MulEquiv.ext
    have eq : ∀ (i : SemiNamedC 4) (j : SemiNamedC 2) (x : CriterionNamedC3),
        criterionNamedSecondAction (i,j) x =
          (if j.toAdd.val=0 then (1 : MulAut CriterionNamedC3) else criterionNamedNegationC3) x := by decide
    exact eq i j

theorem criterionNamedSameImage :
    criterionNamedFirstAction.range=criterionNamedSecondAction.range := by
  have first : criterionNamedFirstAction (Multiplicative.ofAdd 1,1)=criterionNamedNegationC3 :=
    (criterionNamedFirstSecondParities _ _).1
  have second : criterionNamedSecondAction (1,Multiplicative.ofAdd 1)=criterionNamedNegationC3 :=
    (criterionNamedFirstSecondParities _ _).2
  apply le_antisymm
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    rw [(criterionNamedFirstSecondParities i j).1]
    split
    · exact ⟨1,map_one _⟩
    · exact ⟨_,second⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    rw [(criterionNamedFirstSecondParities i j).2]
    split
    · exact ⟨1,map_one _⟩
    · exact ⟨_,first⟩

theorem criterionNamedSameImageSquaresFirst (x : ZMod 3) (i : ZMod 4) (j : ZMod 2) :
    (⟨Multiplicative.ofAdd x,(Multiplicative.ofAdd i,Multiplicative.ofAdd j)⟩ : CriterionSameImageFirst)^2 =
      ⟨Multiplicative.ofAdd (x+(-1)^i.val*x),(Multiplicative.ofAdd (i+i),1)⟩ := by
  exact (by decide : ∀ (x : ZMod 3) (i : ZMod 4) (j : ZMod 2),
    (⟨Multiplicative.ofAdd x,(Multiplicative.ofAdd i,Multiplicative.ofAdd j)⟩ : CriterionSameImageFirst)^2 =
      ⟨Multiplicative.ofAdd (x+(-1)^i.val*x),(Multiplicative.ofAdd (i+i),1)⟩) x i j

theorem criterionNamedSameImageSquaresSecond (x : ZMod 3) (i : ZMod 4) (j : ZMod 2) :
    (⟨Multiplicative.ofAdd x,(Multiplicative.ofAdd i,Multiplicative.ofAdd j)⟩ : CriterionSameImageSecond)^2 =
      ⟨Multiplicative.ofAdd (x+(-1)^j.val*x),(Multiplicative.ofAdd (i+i),1)⟩ := by
  exact (by decide : ∀ (x : ZMod 3) (i : ZMod 4) (j : ZMod 2),
    (⟨Multiplicative.ofAdd x,(Multiplicative.ofAdd i,Multiplicative.ofAdd j)⟩ : CriterionSameImageSecond)^2 =
      ⟨Multiplicative.ofAdd (x+(-1)^j.val*x),(Multiplicative.ofAdd (i+i),1)⟩) x i j

theorem criterionNamedSameImageInvolutionCounts :
    Nat.card {p : CriterionSameImageFirst // orderOf p=2}=3 ∧
    Nat.card {p : CriterionSameImageSecond // orderOf p=2}=7 ∧
    ¬ Nonempty (CriterionSameImageFirst ≃* CriterionSameImageSecond) := by
  have first : Nat.card {p : CriterionSameImageFirst // orderOf p=2}=3 := by
    rw [criterionNamedCardInvolutions]
    decide
  have second : Nat.card {p : CriterionSameImageSecond // orderOf p=2}=7 := by
    rw [criterionNamedCardInvolutions]
    decide
  refine ⟨first,second,?_⟩
  rintro ⟨e⟩
  have order (p : CriterionSameImageFirst) : orderOf p=2 ↔ orderOf (e.toEquiv p)=2 := by
    change orderOf p=2 ↔ orderOf (e p)=2
    rw [MulEquiv.orderOf_eq]
  have eq : Nat.card {p : CriterionSameImageFirst // orderOf p=2} =
      Nat.card {p : CriterionSameImageSecond // orderOf p=2} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv order)
  rw [first,second] at eq
  omega

private def criterionNamedSplitOffLast {N H K : Type*} [Group N] [Group H] [Group K] (φ : H →* MulAut N) :
    (N ⋊[φ.comp (MonoidHom.fst H K)] (H × K)) ≃* (N ⋊[φ] H) × K where
  toFun p := (⟨p.left,p.right.1⟩,p.right.2)
  invFun p := ⟨p.1.left,(p.1.right,p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def criterionNamedSplitOffFirst {N H K : Type*} [Group N] [Group H] [Group K] (φ : K →* MulAut N) :
    (N ⋊[φ.comp (MonoidHom.snd H K)] (H × K)) ≃* (N ⋊[φ] K) × H where
  toFun p := (⟨p.left,p.right.2⟩,p.right.1)
  invFun p := ⟨p.1.left,(p.2,p.1.right)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def criterionNamedSameImageFirstAsDic3 : CriterionSameImageFirst ≃* QuaternionGroup 3 × SemiNamedC 2 :=
  (criterionNamedSplitOffLast criterionNamedOnC4).trans (criterionNamedDic3ByWords.symm.prodCongr (MulEquiv.refl _))

private noncomputable def criterionNamedNegativeOnThree : InvolutiveTwist (-1 : ZMod 3) criterionNamedNegSquare ≃* AutomorphismsS3 :=
  (exercise18DihedralIsNegativeTwist 3).symm.trans ((semiNamedMathlibDihedralIso 3).symm.trans semiNamedTriangleIso)

noncomputable def criterionNamedSameImageSecondAsS3 : CriterionSameImageSecond ≃* AutomorphismsS3 × SemiNamedC 4 :=
  (criterionNamedSplitOffFirst criterionNamedOnC2).trans (criterionNamedNegativeOnThree.prodCongr (MulEquiv.refl _))

end NamedEqualImages

end

section

section NamedOtherGroups

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private def criterionNamedSwapV4 : MulAut AutomorphismsV4 where
  toFun x := Multiplicative.ofAdd (x.toAdd.2,x.toAdd.1)
  invFun x := Multiplicative.ofAdd (x.toAdd.2,x.toAdd.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem criterionNamedSwapV4Sq : criterionNamedSwapV4^2=1 := MulEquiv.ext (fun _ => rfl)

def criterionNamedSwapV4Action : SemiNamedC 2 →* MulAut AutomorphismsV4 :=
  semiNamedCyclicPowers 2 criterionNamedSwapV4 criterionNamedSwapV4Sq

abbrev CriterionV4BySwap := AutomorphismsV4 ⋊[criterionNamedSwapV4Action] SemiNamedC 2

private def criterionNamedD4RotationWord : CriterionV4BySwap := ⟨automorphismsV4a,criterionNamedOdd⟩
private def criterionNamedD4ReflectionWord : CriterionV4BySwap := ⟨1,criterionNamedOdd⟩

private def criterionNamedD4Words : DihedralGroup 4 →* CriterionV4BySwap where
  toFun
    | .r i => criterionNamedD4RotationWord^i.val
    | .sr i => criterionNamedD4ReflectionWord*criterionNamedD4RotationWord^i.val
  map_one' := by decide
  map_mul' := by decide

noncomputable def criterionNamedD4WithTwoNormalFactors :
    SemiNamedDihedral (ZMod 4) ≃* CriterionV4BySwap :=
  (semiNamedMathlibDihedralIso 4).trans (MulEquiv.ofBijective criterionNamedD4Words
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide,by decide⟩))

theorem criterionNamedD4RotationAndReflection :
    criterionNamedD4WithTwoNormalFactors (semiNamedDihedralPair (ZMod 4) 1 0)=criterionNamedD4RotationWord ∧
    criterionNamedD4WithTwoNormalFactors (semiNamedDihedralPair (ZMod 4) 0 1)=criterionNamedD4ReflectionWord ∧
    criterionNamedD4RotationWord^2=⟨automorphismsV4c,1⟩ ∧
    criterionNamedD4RotationWord^4=1 ∧ criterionNamedD4RotationWord^2≠1 ∧
    criterionNamedD4ReflectionWord*criterionNamedD4RotationWord*criterionNamedD4ReflectionWord⁻¹ =
      criterionNamedD4RotationWord⁻¹ := by decide

def criterionNamedConjugationSemidirect (G : Type*) [Group G] :
    (G ⋊[(MulAut.conj : G →* MulAut G)] G) ≃* G × G :=
  criterionInnerByUniversalProperty _ (MonoidHom.id _) (fun _ _ => rfl)

theorem criterionNamedConjugationComplements (G : Type*) [Group G] (h : G) :
    criterionNamedConjugationSemidirect G ⟨1,h⟩=(h,h) ∧
    criterionNamedConjugationSemidirect G ⟨h⁻¹,h⟩=(1,h) := by
  have form (p : G ⋊[(MulAut.conj : G →* MulAut G)] G) :
      criterionNamedConjugationSemidirect G p=(p.left*p.right,p.right) :=
    criterionInnerUniversalFormula _ (MonoidHom.id _) (fun _ _ => rfl) p
  rw [form,form]
  simp

private def criterionNamedFiveFourPowers := cyclicTwistUnitPower 4
  (twistUnitOfPeriod 4 (2 : ZMod 5) semidirectPeriodTwenty) (twistUnitOfPeriodPow 4 _ semidirectPeriodTwenty)

noncomputable def criterionNamedF20Group : CriterionC5ByC4Two ≃* SemiNamedAffineMaps (ZMod 5) :=
  (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.ofBijective criterionNamedFiveFourPowers
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide,by decide⟩)) (fun _ => rfl)).trans
    (semiNamedAffineGroupByComposition _)

noncomputable def criterionNamedF20Alternative : CriterionC5ByC4Three ≃* SemiNamedAffineMaps (ZMod 5) :=
  criterionNamedC5C4ChangesGenerator.symm.trans criterionNamedF20Group

private theorem criterionNamedV4AlternatingBase : IsKleinFour semiNamedA4Klein := by
  have sq : ∀ x : semiNamedA4Klein, x^2=1 := by decide
  have ex : ∃ x : semiNamedA4Klein, x≠1 := by decide
  refine ⟨Nat.card_eq_fintype_card.trans (by decide),?_⟩
  have dvd := Monoid.exponent_dvd_of_forall_pow_eq_one sq
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with one|two
  · obtain ⟨x,hx⟩ := ex
    exact (hx (by simpa only [one,pow_one] using Monoid.pow_exponent_eq_one x)).elim
  · exact two

private noncomputable def criterionNamedV4Model : AutomorphismsV4 ≃* semiNamedA4Klein := by
  let : IsKleinFour semiNamedA4Klein := criterionNamedV4AlternatingBase
  exact Classical.choice IsKleinFour.nonempty_mulEquiv

noncomputable def criterionNamedV4AlternatingAction : SemiNamedC 3 →* MulAut AutomorphismsV4 :=
  (MulAut.congr criterionNamedV4Model).symm.toMonoidHom.comp semiNamedA4Twist

noncomputable def criterionNamedV4ByC3IsA4 :
    (AutomorphismsV4 ⋊[criterionNamedV4AlternatingAction] SemiNamedC 3) ≃* alternatingGroup (Fin 4) :=
  (SemidirectProduct.congr criterionNamedV4Model (MulEquiv.refl _) (fun j => MulEquiv.ext (fun x => by
    change criterionNamedV4Model ((MulAut.congr criterionNamedV4Model).symm (semiNamedA4Twist j) x) =
      semiNamedA4Twist j (criterionNamedV4Model x)
    change criterionNamedV4Model (criterionNamedV4Model.symm (semiNamedA4Twist j (criterionNamedV4Model x))) = _
    rw [MulEquiv.apply_symm_apply]))).trans semiNamedA4Iso

end NamedOtherGroups

end

section

section NamedPlaneGroupModels

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.SemidirectFamilies
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev CriterionPlaneC3 := SemiNamedC 3 × SemiNamedC 3

private def criterionNamedPlaneInverse : MulAut CriterionPlaneC3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := (mul_inv_rev x y).trans (mul_comm _ _)

private def criterionNamedPlaneMixed : MulAut CriterionPlaneC3 :=
  (MulEquiv.refl (SemiNamedC 3)).prodCongr criterionNamedNegationC3

private theorem criterionNamedPlaneInverseSq : criterionNamedPlaneInverse^2=1 :=
  MulEquiv.ext inv_inv
private theorem criterionNamedPlaneMixedSq : criterionNamedPlaneMixed^2=1 := by
  apply MulEquiv.ext
  exact (by decide : ∀ x : CriterionPlaneC3, criterionNamedPlaneMixed (criterionNamedPlaneMixed x)=x)

def criterionNamedPlaneInverseAction :=
  semiNamedCyclicPowers 2 criterionNamedPlaneInverse criterionNamedPlaneInverseSq
def criterionNamedPlaneMixedAction :=
  semiNamedCyclicPowers 2 criterionNamedPlaneMixed criterionNamedPlaneMixedSq

abbrev CriterionPlaneFullInversion := CriterionPlaneC3 ⋊[criterionNamedPlaneInverseAction] SemiNamedC 2
abbrev CriterionPlaneOneInversion := CriterionPlaneC3 ⋊[criterionNamedPlaneMixedAction] SemiNamedC 2

def criterionNamedPlaneGeneralisedDihedral : CriterionPlaneFullInversion ≃* FamilyDihedral CriterionPlaneC3 :=
  SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun j => MulEquiv.ext (fun x => by
    change criterionNamedPlaneInverseAction j x=familyInversionAction CriterionPlaneC3 j x
    rcases familySignTwoElements j with h|h
    · simp [h]
    · rw [h]
      change (criterionNamedPlaneInverse^familyReflectionSign.toAdd.val) x =
        ((familyInversion CriterionPlaneC3)^familyReflectionSign.toAdd.val) x
      rw [show familyReflectionSign.toAdd.val=1 by decide,pow_one,pow_one]
      rfl))

private def criterionNamedPlaneMixedSplit :
    CriterionPlaneOneInversion ≃* SemiNamedC 3 × InvolutiveTwist (-1 : ZMod 3) criterionNamedNegSquare where
  toFun p := (p.left.1,⟨p.left.2,p.right⟩)
  invFun p := ⟨(p.1,p.2.left),p.2.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := by decide

noncomputable def criterionNamedPlaneMixedIsC3TimesS3 : CriterionPlaneOneInversion ≃* SemiNamedC 3 × AutomorphismsS3 :=
  criterionNamedPlaneMixedSplit.trans ((MulEquiv.refl _).prodCongr criterionNamedNegativeOnThree)

private theorem criterionNamedPlaneCentreCount {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (center G) = (Finset.univ.filter fun p : G => ∀ q : G, q*p=p*q).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => mem_center_iff.trans (by simp)))

theorem criterionNamedPlaneInvolutionAndCentreCounts :
    Nat.card {p : CriterionPlaneFullInversion // orderOf p=2}=9 ∧
    Nat.card (center CriterionPlaneFullInversion)=1 ∧
    Nat.card {p : CriterionPlaneOneInversion // orderOf p=2}=3 ∧
    Nat.card (center CriterionPlaneOneInversion)=3 := by
  simp only [criterionNamedCardInvolutions,criterionNamedPlaneCentreCount]
  decide

end NamedPlaneGroupModels

end

section

section NamedLeastOrders

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Foundations.MixedSheet
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem criterionNamedSmallGroupModels (G : Type*) [Group G] [Finite G] (size : Nat.card G ≤ 7) :
    IsCyclic G ∨ Nonempty (G ≃* AutomorphismsV4) ∨ Nonempty (G ≃* AutomorphismsS3) := by
  have pos : 0 < Nat.card G := Nat.card_pos
  interval_cases eq : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp eq).1
    exact Or.inl isCyclic_of_subsingleton
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Or.inl (isCyclic_of_prime_card eq)
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Or.inl (isCyclic_of_prime_card eq)
  · rcases exercise11GroupsOfOrderFour eq with h|h
    · obtain ⟨e⟩ := h
      exact Or.inl (e.symm.isCyclic.mp inferInstance)
    · obtain ⟨e⟩ := h
      refine Or.inr (Or.inl ⟨e.trans ?_⟩)
      exact
        { toFun := fun p => Multiplicative.ofAdd (p.1.toAdd,p.2.toAdd)
          invFun := fun x => (Multiplicative.ofAdd x.toAdd.1,Multiplicative.ofAdd x.toAdd.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact Or.inl (isCyclic_of_prime_card eq)
  · rcases exerciseGroupsOfOrderSix eq with cyclic | iso
    · exact Or.inl cyclic
    · exact Or.inr (Or.inr iso)
  · let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    exact Or.inl (isCyclic_of_prime_card eq)

private theorem criterionNamedSmallCyclicAutomorphisms (n : ℕ) (pos : 0<n) (bound : n≤7) :
    IsCyclic (ZMod n)ˣ := by
  interval_cases n
  · exact isCyclic_of_subsingleton
  · have : Subsingleton (ZMod 2)ˣ :=
      (Nat.card_eq_one_iff_unique.mp (Nat.card_eq_fintype_card.trans (by decide))).1
    exact isCyclic_of_subsingleton
  · exact isCyclic_of_prime_card (p:=2) (Nat.card_eq_fintype_card.trans (by decide))
  · exact isCyclic_of_prime_card (p:=2) (Nat.card_eq_fintype_card.trans (by decide))
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    infer_instance
  · exact isCyclic_of_prime_card (p:=2) (Nat.card_eq_fintype_card.trans (by decide))
  · let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    infer_instance

private theorem criterionNamedAutSmallCyclicOrS3 (N : Type*) [Group N] [Finite N] (size : Nat.card N≤7) :
    IsCyclic (MulAut N) ∨ Nonempty (MulAut N ≃* AutomorphismsS3) := by
  rcases criterionNamedSmallGroupModels N size with cyc | v4 | s3
  · left
    let : IsCyclic N := cyc
    have hc := criterionNamedSmallCyclicAutomorphisms (Nat.card N) Nat.card_pos size
    exact (IsCyclic.mulAutMulEquiv N).isCyclic.mpr hc
  · obtain ⟨e⟩ := v4
    exact Or.inr ⟨(MulAut.congr e).trans automorphismsV4ByTable⟩
  · obtain ⟨e⟩ := s3
    exact Or.inr ⟨(MulAut.congr e).trans automorphismsS3AllConjugations.symm⟩

private theorem criterionNamedEqualOrderCyclicSubgroupsConjugate {N : Type*} [Group N] [Finite N]
    (size : Nat.card N ≤ 7) (A B : Subgroup (MulAut N)) [IsCyclic A] [IsCyclic B]
    (orders : Nat.card A=Nat.card B) :
    ∃ α : MulAut N, A.map (MulAut.conj α).toMonoidHom=B := by
  rcases criterionNamedAutSmallCyclicOrS3 N size with hc | sym3
  · let : IsCyclic (MulAut N) := hc
    let : Finite (MulAut N) := Finite.of_injective (MulAut.toPerm N)
      (fun _ _ h => MulEquiv.ext (fun x => congrArg (fun p : Equiv.Perm N => p x) h))
    have h : A=B := le_antisymm
      (IsCyclic.subgroup_le_iff_card_dvd.mpr (orders ▸ dvd_rfl))
      (IsCyclic.subgroup_le_iff_card_dvd.mpr (orders.symm ▸ dvd_rfl))
    refine ⟨1,?_⟩
    rw [map_one]
    change A.map (MonoidHom.id _) = B
    rwa [Subgroup.map_id]
  · obtain ⟨e⟩ := sym3
    obtain ⟨a,rfl⟩ := A.isCyclic_iff_exists_zpowers_eq.mp (inferInstance : IsCyclic A)
    obtain ⟨b,rfl⟩ := B.isCyclic_iff_exists_zpowers_eq.mp (inferInstance : IsCyclic B)
    rw [Nat.card_zpowers,Nat.card_zpowers] at orders
    have order : orderOf (e a)=orderOf (e b) := by rw [e.orderOf_eq,e.orderOf_eq,orders]
    rw [← Equiv.Perm.lcm_cycleType,← Equiv.Perm.lcm_cycleType] at order
    obtain ⟨g,eg⟩ := (by decide : ∀ a b : AutomorphismsS3,
      a.cycleType.lcm=b.cycleType.lcm → ∃ g : AutomorphismsS3, g*a*g⁻¹=b) _ _ order
    obtain ⟨α,rfl⟩ := e.surjective g
    refine ⟨α,?_⟩
    rw [MonoidHom.map_zpowers]
    congr 1
    apply e.injective
    simpa only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv] using eg

theorem criterionNamedNoIsomorphicImagesCounterexampleBelowSixteen
    {N H : Type*} [Group N] [Group H] [Finite N] [Finite H] [IsCyclic H]
    (baseSmall : Nat.card N ≤ 7) (φ ψ : H →* MulAut N)
    (images : Nonempty (φ.range ≃* ψ.range)) :
    equivalentActions φ ψ := by
  obtain ⟨x,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  let : IsCyclic φ.range := isCyclic_of_surjective (φ.rangeRestrict) φ.rangeRestrict_surjective
  let : IsCyclic ψ.range := isCyclic_of_surjective (ψ.rangeRestrict) ψ.rangeRestrict_surjective
  obtain ⟨e⟩ := images
  obtain ⟨α,conj⟩ := criterionNamedEqualOrderCyclicSubgroupsConjugate baseSmall φ.range ψ.range
    (Nat.card_congr e.toEquiv)
  let : CommGroup H :=
    { toGroup := (inferInstance : Group H)
      mul_comm := (inferInstance : IsCyclic H).isMulCommutative.is_comm.comm }
  exact criterionFiniteCyclicByChangingGenerator φ ψ x gen α conj


private theorem criterionNamedTinyBaseTrivial {N H : Type*} [Group N] [Finite N] [Group H]
    (small : Nat.card N≤2) (φ : H →* MulAut N) : φ=1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have pos : 0 < Nat.card N := Nat.card_pos
  have dv : Nat.card N ∣ 2 := by interval_cases Nat.card N <;> decide
  let : IsCyclic N := isCyclic_of_card_dvd_prime dv
  have tot : (Nat.card N).totient=1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp dv with h|h <;> rw [h] <;> decide
  have card : Nat.card (MulAut N)=1 := (IsCyclic.card_mulAut N).trans tot
  let : Subsingleton (MulAut N) := (Nat.card_eq_one_iff_unique.mp card).1
  exact MonoidHom.ext fun _ => Subsingleton.elim _ _

private theorem criterionNamedActorOneTrivial {N H : Type*} [Group N] [Group H]
    (size : Nat.card H=1) (φ : H →* MulAut N) : φ=1 := by
  let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp size).1
  exact MonoidHom.ext fun h => by rw [show h=1 from Subsingleton.elim _ _,map_one,map_one]

private theorem criterionNamedBaseSmallAbelian (N : Type*) [Group N] [Finite N] (size : Nat.card N≤5) :
    semidirectPairwiseCommutes N := by
  rcases criterionNamedSmallGroupModels N (by omega) with cyc|v4|s3
  · exact cyc.isMulCommutative.is_comm.comm
  · obtain ⟨e⟩ := v4
    intro x y
    exact e.injective (by rw [map_mul,map_mul,mul_comm])
  · obtain ⟨e⟩ := s3
    have eq := Nat.card_congr e.toEquiv
    have s3 : Nat.card AutomorphismsS3=6 := Nat.card_eq_fintype_card.trans (by decide)
    omega

private theorem criterionNamedTrivialityAgreeUnderIso {N H : Type*} [Group N] [Group H]
    (base : semidirectPairwiseCommutes N) (actor : semidirectPairwiseCommutes H)
    (φ ψ : H →* MulAut N) (e : (N ⋊[φ] H) ≃* (N ⋊[ψ] H)) (triv : φ=1) : ψ=1 := by
  subst φ
  have comm := (semidirectAbelianByDirectProduct (1 : H →* MulAut N)).mpr ⟨base,actor,fun _ _ => rfl⟩
  have comm' : semidirectPairwiseCommutes (N ⋊[ψ] H) := by
    intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [← map_mul,← map_mul,comm a b]
  exact MonoidHom.ext fun h => MulEquiv.ext (fun n => ((semidirectAbelianByDirectProduct ψ).mp comm').2.2 h n)

theorem criterionNamedNoConverseCounterexampleBelowTwelve
    {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (size : Nat.card N * Nat.card H ≤ 11) (φ ψ : H →* MulAut N)
    (e : (N ⋊[φ] H) ≃* (N ⋊[ψ] H)) : equivalentActions φ ψ := by
  by_cases baseTiny : Nat.card N≤2
  · rw [criterionNamedTinyBaseTrivial baseTiny φ,criterionNamedTinyBaseTrivial baseTiny ψ]
    exact ⟨1,1,fun _ _ => rfl⟩
  by_cases actorTiny : Nat.card H=1
  · rw [criterionNamedActorOneTrivial actorTiny φ,criterionNamedActorOneTrivial actorTiny ψ]
    exact ⟨1,1,fun _ _ => rfl⟩
  have pos : 0 < Nat.card H := Nat.card_pos
  have nBase : Nat.card N≤5 := by
    have le := Nat.mul_le_mul_left (Nat.card N) (show 2≤Nat.card H by omega)
    omega
  have nActor : Nat.card H≤3 := by
    have le := Nat.mul_le_mul_right (Nat.card H) (show 3≤Nat.card N by omega)
    omega
  have prime : (Nat.card H).Prime := by
    have cases : Nat.card H=2 ∨ Nat.card H=3 := by omega
    rcases cases with h|h <;> rw [h] <;> decide
  let : Fact (Nat.card H).Prime := ⟨prime⟩
  let : IsCyclic H := isCyclic_of_prime_card (p:=Nat.card H) rfl
  have base := criterionNamedBaseSmallAbelian N nBase
  have actor : semidirectPairwiseCommutes H := (inferInstance : IsCyclic H).isMulCommutative.is_comm.comm
  by_cases zero : φ=1
  · have other := criterionNamedTrivialityAgreeUnderIso base actor φ ψ e zero
    rw [zero,other]
    exact ⟨1,1,fun _ _ => rfl⟩
  have nonzero : ψ≠1 := fun h =>
    zero (criterionNamedTrivialityAgreeUnderIso base actor ψ φ e.symm h)
  let : IsCyclic φ.range := isCyclic_of_surjective (φ.rangeRestrict) φ.rangeRestrict_surjective
  let : IsCyclic ψ.range := isCyclic_of_surjective (ψ.rangeRestrict) ψ.rangeRestrict_surjective
  have sized (a : H →* MulAut N) (non : a≠1) : Nat.card a.range=Nat.card H := by
    have d := a.ker.card_subgroup_dvd_card
    rcases (Nat.dvd_prime prime).mp d with h|h
    · have inj := (MonoidHom.ker_eq_bot_iff a).mp ((Subgroup.eq_bot_iff_card _).mpr h)
      exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
    · exact (non (MonoidHom.ker_eq_top_iff.mp ((Subgroup.card_eq_iff_eq_top _).mp h))).elim
  obtain ⟨α,conj⟩ := criterionNamedEqualOrderCyclicSubgroupsConjugate (by omega : Nat.card N≤7)
    φ.range ψ.range ((sized φ zero).trans (sized ψ nonzero).symm)
  obtain ⟨x,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  let : CommGroup H :=
    { toGroup := (inferInstance : Group H)
      mul_comm := (inferInstance : IsCyclic H).isMulCommutative.is_comm.comm }
  exact criterionFiniteCyclicByChangingGenerator φ ψ x gen α conj

end NamedLeastOrders

end

section

section NamedLeastOrderForEqualImages

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem criterionNamedKernelCardTimesImage {H K : Type*} [Group H] [Group K] (f : H →* K) :
    Nat.card f.ker * Nat.card f.range=Nat.card H := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact f.ker.card_mul_index

private theorem criterionNamedSubgroupPrimeGenerator {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) (card : Nat.card K=p) : ∃ g, zpowers g=K ∧ orderOf g=p := by
  let : IsCyclic K := isCyclic_of_prime_card card
  obtain ⟨g,eq⟩ := K.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  exact ⟨g,eq,(Nat.card_zpowers g).symm.trans (eq ▸ card)⟩

private theorem criterionNamedTwoSubgroupHasOnlyTwo {G : Type*} [Group G] (K : Subgroup G)
    (card : Nat.card K=2) : ∃ g : G, g≠1 ∧ ∀ x : G, x∈K ↔ x=1 ∨ x=g := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g,gen,order⟩ := criterionNamedSubgroupPrimeGenerator K card
  have ne : g≠1 := fun h => by rw [h,orderOf_one] at order; omega
  have fin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
  refine ⟨g,ne,fun x => ?_⟩
  rw [← gen,fin.mem_zpowers_iff_mem_range_orderOf,order]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have bound := Finset.mem_range.mp hi
    interval_cases i <;> simp
  · rintro (rfl|rfl)
    · exact Finset.mem_image.mpr ⟨0,by simp,pow_zero _⟩
    · exact Finset.mem_image.mpr ⟨1,by simp,pow_one _⟩

private theorem criterionNamedEqualImageInjective {N H : Type*} [Group N] [Group H]
    (φ ψ : H →* MulAut N) (ihφ : Function.Injective φ) (ihψ : Function.Injective ψ)
    (images : φ.range=ψ.range) : equivalentActions φ ψ := by
  let φ' := MonoidHom.ofInjective ihφ
  let ψ' := MonoidHom.ofInjective ihψ
  let s := MulEquiv.subgroupCongr images
  let β := φ'.trans (s.trans ψ'.symm)
  refine ⟨1,β,fun h n => ?_⟩
  have eq := congrArg Subtype.val (ψ'.apply_symm_apply (s (φ' h)))
  exact (congrArg (fun a : MulAut N => a n) eq).symm

private theorem criterionNamedEqualImageTwoWithKernelTransport {N H : Type*} [Group N] [Group H]
    (φ ψ : H →* MulAut N) (images : φ.range=ψ.range) (card : Nat.card φ.range=2)
    (β : MulAut H) (kernel : ∀ h, h∈φ.ker ↔ β h∈ψ.ker) : equivalentActions φ ψ := by
  obtain ⟨g,ne,only⟩ := criterionNamedTwoSubgroupHasOnlyTwo φ.range card
  refine ⟨1,β,fun h n => ?_⟩
  have k : φ h=1 ↔ ψ (β h)=1 := kernel h
  have first := (only (φ h)).mp ⟨h,rfl⟩
  have second := (only (ψ (β h))).mp (images ▸ (show ψ (β h)∈ψ.range from ⟨β h,rfl⟩))
  by_cases id : φ h=1
  · rw [id,k.mp id]
  · rw [first.resolve_left id, second.resolve_left (fun h => id (k.mpr h))]
    rfl

private theorem criterionNamedEqualImageTwoV4 {N : Type*} [Group N]
    (φ ψ : AutomorphismsV4 →* MulAut N) (images : φ.range=ψ.range) (card : Nat.card φ.range=2) :
    equivalentActions φ ψ := by
  classical
  have size : Nat.card AutomorphismsV4=4 := IsKleinFour.card_four
  have kφ := criterionNamedKernelCardTimesImage φ
  have kψ := criterionNamedKernelCardTimesImage ψ
  rw [card,size] at kφ
  rw [← images,card,size] at kψ
  obtain ⟨a,ha,ka⟩ := criterionNamedTwoSubgroupHasOnlyTwo φ.ker (by omega)
  obtain ⟨b,hb,kb⟩ := criterionNamedTwoSubgroupHasOnlyTwo ψ.ker (by omega)
  let β := IsKleinFour.mulEquiv (Equiv.swap a b) (Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm)
  have bab : β a=b := Equiv.swap_apply_left a b
  apply criterionNamedEqualImageTwoWithKernelTransport φ ψ images card β
  intro h
  rw [ka,kb,← bab]
  have atOne : β h=1 ↔ h=1 := by
    constructor
    · intro eq
      exact β.injective (eq.trans (map_one β).symm)
    · rintro rfl
      exact map_one β
  exact or_congr atOne.symm β.injective.eq_iff.symm

private theorem criterionNamedS3HasNoNormalTwo (K : Subgroup AutomorphismsS3) (normal : K.Normal) :
    Nat.card K≠2 := by
  intro ord
  obtain ⟨g,ne,only⟩ := criterionNamedTwoSubgroupHasOnlyTwo K ord
  have mem := (only g).mpr (Or.inr rfl)
  have sq : g*g=1 := by
    rcases (only (g*g)).mp (mul_mem mem mem) with h|h
    · exact h
    · exact (ne (mul_left_cancel (h.trans (mul_one g).symm))).elim
  obtain ⟨s,nonid,other⟩ := (by decide : ∀ g : AutomorphismsS3, g≠1 → g*g=1 →
    ∃ s : AutomorphismsS3, s*g*s⁻¹≠1 ∧ s*g*s⁻¹≠g) g ne sq
  exact other (((only _).mp (normal.conj_mem _ mem _)).resolve_left nonid)

private theorem criterionNamedS3UniqueThree (K L : Subgroup AutomorphismsS3)
    (kc : Nat.card K=3) (lc : Nat.card L=3) : K=L := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,rfl,oa⟩ := criterionNamedSubgroupPrimeGenerator K kc
  obtain ⟨b,rfl,ob⟩ := criterionNamedSubgroupPrimeGenerator L lc
  have a3 : a^3=1 := by simpa only [oa] using pow_orderOf_eq_one a
  have b3 : b^3=1 := by simpa only [ob] using pow_orderOf_eq_one b
  have a1 : a≠1 := fun h => by rw [h,orderOf_one] at oa; omega
  have b1 : b≠1 := fun h => by rw [h,orderOf_one] at ob; omega
  have rel := (by decide : ∀ a b : AutomorphismsS3, a^3=1 → b^3=1 → a≠1 → b≠1 → a=b ∨ a=b⁻¹)
    a b a3 b3 a1 b1
  rcases rel with rfl|rfl
  · rfl
  · exact zpowers_inv

private theorem criterionNamedEqualImageTwoS3 {N : Type*} [Group N]
    (φ ψ : AutomorphismsS3 →* MulAut N) (images : φ.range=ψ.range) (card : Nat.card φ.range=2) :
    equivalentActions φ ψ := by
  have size : Nat.card AutomorphismsS3=6 := Nat.card_eq_fintype_card.trans (by decide)
  have kφ := criterionNamedKernelCardTimesImage φ
  have kψ := criterionNamedKernelCardTimesImage ψ
  rw [card,size] at kφ
  rw [← images,card,size] at kψ
  have eq := criterionNamedS3UniqueThree φ.ker ψ.ker (by omega) (by omega)
  exact criterionNamedEqualImageTwoWithKernelTransport φ ψ images card 1 (fun h => by rw [eq,MulAut.one_apply])

private theorem criterionNamedEqualImageClassifiedActor {N H : Type*} [Group N] [Group H] [Finite H]
    (φ ψ : H →* MulAut N) (images : φ.range=ψ.range)
    (models : Nonempty (H ≃* AutomorphismsV4) ∨ Nonempty (H ≃* AutomorphismsS3)) :
    equivalentActions φ ψ := by
  classical
  have imageFinite : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have size := criterionNamedKernelCardTimesImage φ
  have size' := criterionNamedKernelCardTimesImage ψ
  rw [← images] at size'
  by_cases trivial : Nat.card φ.range=1
  · have : Subsingleton φ.range := (Nat.card_eq_one_iff_unique.mp trivial).1
    have ht (h : H) : φ h=ψ h :=
      congrArg Subtype.val (Subsingleton.elim (⟨φ h,⟨h,rfl⟩⟩ : φ.range)
        (⟨ψ h,images ▸ (show ψ h∈ψ.range from ⟨h,rfl⟩)⟩ : φ.range))
    exact ⟨1,1,fun h n => congrArg (fun f : MulAut N => f n) (ht h)⟩
  by_cases full : Nat.card φ.range=Nat.card H
  · have k : Nat.card φ.ker=1 := by
      exact mul_right_cancel₀ Nat.card_pos.ne' (size.trans (by rw [full,one_mul]))
    have k' : Nat.card ψ.ker=1 := by
      exact mul_right_cancel₀ Nat.card_pos.ne' (size'.trans (by rw [full,one_mul]))
    exact criterionNamedEqualImageInjective φ ψ
      ((MonoidHom.ker_eq_bot_iff φ).mp ((Subgroup.eq_bot_iff_card _).mpr k))
      ((MonoidHom.ker_eq_bot_iff ψ).mp ((Subgroup.eq_bot_iff_card _).mpr k')) images
  have transport {K : Type} [Group K] (e : H ≃* K)
      (classify : ∀ f g : K →* MulAut N, f.range=g.range → Nat.card f.range=2 → equivalentActions f g)
      (card : Nat.card φ.range=2) : equivalentActions φ ψ := by
    have mapped (f : H →* MulAut N) : (f.comp e.symm.toMonoidHom).range=f.range := by
      rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.symm.surjective,Subgroup.map_top]
    obtain ⟨α,β,h⟩ := classify (φ.comp e.symm.toMonoidHom) (ψ.comp e.symm.toMonoidHom)
      ((mapped φ).trans (images.trans (mapped ψ).symm)) ((congrArg (fun K : Subgroup (MulAut N) => Nat.card K) (mapped φ)).trans card)
    refine ⟨α,e.trans (β.trans e.symm),fun k n => ?_⟩
    simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,MulEquiv.trans_apply] using h (e k) n
  rcases models with v4|s3
  · obtain ⟨e⟩ := v4
    have hsize : Nat.card H=4 := (Nat.card_congr e.toEquiv).trans IsKleinFour.card_four
    have dvd : Nat.card φ.range ∣ 4 := ⟨Nat.card φ.ker,by rw [mul_comm,size,hsize]⟩
    have card : Nat.card φ.range=2 := by
      have bound := Nat.le_of_dvd (by decide : (0 : ℕ)<4) dvd
      exact (by decide : ∀ k : Fin 5, k.val ∣ 4 → k.val≠1 → k.val≠4 → k.val=2)
        ⟨_,Nat.lt_succ_of_le bound⟩ dvd trivial (fun eq => full (eq.trans hsize.symm))
    exact transport e criterionNamedEqualImageTwoV4 card
  · obtain ⟨e⟩ := s3
    have hsize : Nat.card H=6 := (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
    have dvd : Nat.card φ.range ∣ 6 := ⟨Nat.card φ.ker,by rw [mul_comm,size,hsize]⟩
    have card : Nat.card φ.range=2 ∨ Nat.card φ.range=3 := by
      have bound := Nat.le_of_dvd (by decide : (0 : ℕ)<6) dvd
      exact (by decide : ∀ k : Fin 7, k.val ∣ 6 → k.val≠1 → k.val≠6 → k.val=2 ∨ k.val=3)
        ⟨_,Nat.lt_succ_of_le bound⟩ dvd trivial (fun eq => full (eq.trans hsize.symm))
    rcases card with h|h
    · exact transport e criterionNamedEqualImageTwoS3 h
    · rw [h,hsize] at size
      have kernel : Nat.card (φ.ker.map e.toMonoidHom)=2 :=
        (Nat.card_congr (e.subgroupMap φ.ker).symm.toEquiv).trans (by omega)
      exact (criterionNamedS3HasNoNormalTwo _ (Subgroup.Normal.map inferInstance _ e.surjective) kernel).elim

theorem criterionNamedNoEqualImagesCounterexampleBelowTwentyFour
    {N H : Type*} [Group N] [Group H] [Finite N] [Finite H] (size : Nat.card N*Nat.card H ≤ 23)
    (φ ψ : H →* MulAut N) (images : φ.range=ψ.range) : equivalentActions φ ψ := by
  by_cases tiny : Nat.card N≤2
  · rw [criterionNamedTinyBaseTrivial tiny φ,criterionNamedTinyBaseTrivial tiny ψ]
    exact ⟨1,1,fun _ _ => rfl⟩
  have small : Nat.card H≤7 := by
    have le := Nat.mul_le_mul_right (Nat.card H) (show 3≤Nat.card N by omega)
    omega
  rcases criterionNamedSmallGroupModels H small with cyclic | noncyclic
  · let : IsCyclic H := cyclic
    let : CommGroup H :=
      { toGroup := (inferInstance : Group H)
        mul_comm := cyclic.isMulCommutative.is_comm.comm }
    obtain ⟨x,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    apply criterionFiniteCyclicByChangingGenerator φ ψ x gen 1
    rw [map_one]
    change φ.range.map (MonoidHom.id _) = ψ.range
    rwa [Subgroup.map_id]
  · exact criterionNamedEqualImageClassifiedActor φ ψ images noncyclic

end NamedLeastOrderForEqualImages

end

section

section NamedExamplesLinks

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private def criterionNamedParityShear : MulAut CriterionNamedC4C2 where
  toFun p := (p.1,Multiplicative.ofAdd (p.2.toAdd+(p.1.toAdd.val : ZMod 2)))
  invFun p := (p.1,Multiplicative.ofAdd (p.2.toAdd+(p.1.toAdd.val : ZMod 2)))
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

def criterionNamedThirdAction : CriterionNamedC4C2 →* MulAut CriterionNamedC3 :=
  criterionNamedSecondAction.comp criterionNamedParityShear.toMonoidHom

theorem criterionNamedThirdActionShearsToSecond :
    equivalentActions criterionNamedThirdAction criterionNamedSecondAction :=
  ⟨1,criterionNamedParityShear,fun _ _ => rfl⟩

private theorem criterionNamedNegationC3NotOne : criterionNamedNegationC3≠1 := by
  intro eq
  have wrong := congrArg (fun f : MulAut CriterionNamedC3 => f (Multiplicative.ofAdd 1)) eq
  exact (by decide : criterionNamedNegationC3 (Multiplicative.ofAdd 1)≠Multiplicative.ofAdd 1) wrong

theorem criterionNamedSameImageKernels (i : SemiNamedC 4) (j : SemiNamedC 2) :
    ((i,j) ∈ criterionNamedFirstAction.ker ↔ i.toAdd.val%2=0) ∧
    ((i,j) ∈ criterionNamedSecondAction.ker ↔ j=1) := by
  change (criterionNamedFirstAction (i,j)=1 ↔ _) ∧ (criterionNamedSecondAction (i,j)=1 ↔ _)
  rw [(criterionNamedFirstSecondParities i j).1,(criterionNamedFirstSecondParities i j).2]
  have zero : j.toAdd.val=0 ↔ j=1 := (by decide : ∀ j : SemiNamedC 2, j.toAdd.val=0 ↔ j=1) j
  rw [← zero]
  constructor <;> (split <;> simp_all [criterionNamedNegationC3NotOne])

theorem criterionNamedSameImageKernelOrdersDiffer :
    (∀ x : criterionNamedFirstAction.ker, x^2=1) ∧ ∃ x : criterionNamedSecondAction.ker, x^2≠1 := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    apply Subtype.ext
    have parity := (criterionNamedSameImageKernels i j).1.mp h
    exact (by decide : ∀ i : SemiNamedC 4, i.toAdd.val%2=0 → ∀ j : SemiNamedC 2,
      ((i,j) : CriterionNamedC4C2)^2=1) i parity j
  · refine ⟨⟨(Multiplicative.ofAdd 1,1),(criterionNamedSameImageKernels _ _).2.mpr rfl⟩,?_⟩
    intro eq
    exact (by decide : ((Multiplicative.ofAdd 1,1) : CriterionNamedC4C2)^2≠1)
      (congrArg Subtype.val eq)

theorem criterionNamedBelowSixteenImageProof
    {N H : Type*} [Group N] [Group H] [Finite N] [Finite H] [IsCyclic H]
    (size : Nat.card N*Nat.card H≤15) (φ ψ : H →* MulAut N)
    (images : Nonempty (φ.range ≃* ψ.range)) : equivalentActions φ ψ := by
  by_cases actor : Nat.card H=1
  · rw [criterionNamedActorOneTrivial actor φ,criterionNamedActorOneTrivial actor ψ]
    exact ⟨1,1,fun _ _ => rfl⟩
  have pos : 0 < Nat.card H := Nat.card_pos
  have le := Nat.mul_le_mul_left (Nat.card N) (show 2≤Nat.card H by omega)
  exact criterionNamedNoIsomorphicImagesCounterexampleBelowSixteen (by omega) φ ψ images

theorem criterionNamedV4C3NontrivialActionsEquivalent
    (φ ψ : SemiNamedC 3 →* MulAut AutomorphismsV4) (hφ : φ≠1) (hψ : ψ≠1) :
    equivalentActions φ ψ := by
  let : IsCyclic (SemiNamedC 3) := inferInstance
  let : IsCyclic φ.range := isCyclic_of_surjective (φ.rangeRestrict) φ.rangeRestrict_surjective
  let : IsCyclic ψ.range := isCyclic_of_surjective (ψ.rangeRestrict) ψ.rangeRestrict_surjective
  have v4 : Nat.card AutomorphismsV4=4 := IsKleinFour.card_four
  have c3 : Nat.card (SemiNamedC 3)=3 := Nat.card_zmod 3
  have c (f : SemiNamedC 3 →* MulAut AutomorphismsV4) (non : f≠1) : Nat.card f.range=3 := by
    have d := f.ker.card_subgroup_dvd_card
    nth_rw 1 [c3] at d
    rcases (Nat.dvd_prime Nat.prime_three).mp d with size|size
    · have inj := (MonoidHom.ker_eq_bot_iff f).mp ((Subgroup.eq_bot_iff_card _).mpr size)
      exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm.trans c3
    · exact (non (MonoidHom.ker_eq_top_iff.mp ((Subgroup.card_eq_iff_eq_top _).mp (size.trans c3.symm)))).elim
  obtain ⟨a,conj⟩ := criterionNamedEqualOrderCyclicSubgroupsConjugate (by omega : Nat.card AutomorphismsV4≤7)
    φ.range ψ.range ((c φ hφ).trans (c ψ hψ).symm)
  obtain ⟨x,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (SemiNamedC 3))
  exact criterionFiniteCyclicByChangingGenerator φ ψ x gen a conj


private def criterionNamedCyclicCRT (m n : ℕ) (coprime : m.Coprime n) :
    SemiNamedC m × SemiNamedC n ≃* SemiNamedC (m*n) :=
  ({ toFun := fun p => Multiplicative.ofAdd (p.1.toAdd,p.2.toAdd)
     invFun := fun p => (Multiplicative.ofAdd p.toAdd.1,Multiplicative.ofAdd p.toAdd.2)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl } : SemiNamedC m × SemiNamedC n ≃* Multiplicative (ZMod m × ZMod n)).trans
    (ZMod.chineseRemainder coprime).toAddEquiv.toMultiplicative.symm

def criterionNamedPlaneTrivialIsC3TimesC6 :
    (CriterionPlaneC3 ⋊[(1 : SemiNamedC 2 →* MulAut CriterionPlaneC3)] SemiNamedC 2) ≃*
      SemiNamedC 3 × SemiNamedC 6 :=
  SemidirectProduct.mulEquivProd.trans
    ((MulEquiv.prodAssoc : (SemiNamedC 3 × SemiNamedC 3) × SemiNamedC 2 ≃* _).trans
      ((MulEquiv.refl _).prodCongr (criterionNamedCyclicCRT 3 2 (by decide))))

private theorem criterionNamedOneFourth : (1 : ZMod 5)^4=1 := one_pow _
def criterionNamedFiveByTrivialFourIsC20 :
    ResidueTwistProduct 4 1 criterionNamedOneFourth ≃* SemiNamedC 20 := by
  apply MulEquiv.trans ?_ (criterionNamedCyclicCRT 5 4 (by decide))
  apply semidirectAsDirectProduct
  change ∀ (h : SemiNamedC 4) (x : SemiNamedC 5),
    Multiplicative.ofAdd ((1 : ZMod 5)^h.toAdd.val*x.toAdd)=x
  intro h x
  simp only [one_pow,one_mul]
  rfl

end NamedExamplesLinks

end

section

section SemidirectIsoCyclicExerciseCore

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

private theorem criterionExerciseCyclicGenerator (m : ℕ) :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod m))=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective x.toAdd
  refine ⟨j, Multiplicative.toAdd.injective ?_⟩
  change j • (1 : ZMod m)=x.toAdd
  rwa [zsmul_eq_mul,mul_one]

private theorem criterionExerciseActionGenerator {m : ℕ} [NeZero m] {H : Type*} [Group H]
    (a b : Multiplicative (ZMod m) →* H) (h : a (Multiplicative.ofAdd 1)=b (Multiplicative.ofAdd 1)) :
    a=b := by
  apply MonoidHom.ext
  intro x
  have hx : x∈Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod m)) := by
    rw [criterionExerciseCyclicGenerator]
    exact Subgroup.mem_top _
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [map_zpow,map_zpow,h]

noncomputable def criterionExerciseChangeMultiplier {R : Type*} [CommRing R] {m : ℕ}
    [NeZero m] [Fact (1 < m)] (a b : R) (ha : a^m=1) (hb : b^m=1) (k : (ZMod m)ˣ)
    (compatible : b^(k : ZMod m).val=a) :
    ResidueTwistProduct m a ha ≃* ResidueTwistProduct m b hb := by
  let α : MulAut (Multiplicative R) := 1
  let β := semiNamedScalarAction (ZMod m) k
  let φ := cyclicTwistAction m (twistUnitOfPeriod m a ha) (twistUnitOfPeriodPow m a ha)
  let ψ := cyclicTwistAction m (twistUnitOfPeriod m b hb) (twistUnitOfPeriodPow m b hb)
  have he : φ=ψ.comp β.toMonoidHom := by
    apply criterionExerciseActionGenerator
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    change (↑((twistUnitOfPeriod m a ha)^((1 : ZMod m).val)) : R)*x.toAdd =
      (↑((twistUnitOfPeriod m b hb)^(((k : ZMod m)*1).val)) : R)*x.toAdd
    rw [ZMod.val_one,pow_one,mul_one,Units.val_pow_eq_pow_val,twistUnitOfPeriodVal,twistUnitOfPeriodVal,compatible]
  exact criterionIsoByFormula φ ψ α β (fun h x => by
    change φ h x=ψ (β h) x
    rw [he]
    rfl)

theorem criterionExerciseChangeMultiplierApply {R : Type*} [CommRing R] {m : ℕ}
    [NeZero m] [Fact (1 < m)] (a b : R) (ha : a^m=1) (hb : b^m=1) (k : (ZMod m)ˣ)
    (compatible : b^(k : ZMod m).val=a) (x : R) (j : ZMod m) :
    criterionExerciseChangeMultiplier a b ha hb k compatible (residueTwistPair m a ha x j)=
    residueTwistPair m b hb x ((k : ZMod m)*j) := rfl

theorem criterionExerciseTwistCentreMembership {R : Type*} [CommRing R] {m : ℕ}
    [NeZero m] [Fact (1 < m)] (t : R) (period : t^m=1) (x : R) (j : ZMod m) :
    residueTwistPair m t period x j ∈ center (ResidueTwistProduct m t period) ↔
      t*x=x ∧ t^j.val=1 := by
  rw [semidirectCentreWhenBaseAbelian]
  constructor
  · rintro ⟨-,fixed,identity⟩
    have fixes := congrArg Multiplicative.toAdd (fixed (Multiplicative.ofAdd 1))
    have eval := congrArg Multiplicative.toAdd (DFunLike.congr_fun identity (Multiplicative.ofAdd 1))
    change (↑((twistUnitOfPeriod m t period)^((1 : ZMod m).val)) : R)*x=x at fixes
    change (↑((twistUnitOfPeriod m t period)^j.val) : R)*1=1 at eval
    rw [ZMod.val_one,pow_one,twistUnitOfPeriodVal] at fixes
    rw [Units.val_pow_eq_pow_val,twistUnitOfPeriodVal,mul_one] at eval
    exact ⟨fixes,eval⟩
  · rintro ⟨fixed,identity⟩
    refine ⟨Subgroup.mem_center_iff.mpr (fun z => mul_comm z _),?_,?_⟩
    · intro k
      apply Multiplicative.toAdd.injective
      change (↑((twistUnitOfPeriod m t period)^k.toAdd.val) : R)*x=x
      rw [Units.val_pow_eq_pow_val,twistUnitOfPeriodVal]
      induction k.toAdd.val with
      | zero => rw [pow_zero,one_mul]
      | succ l ih => rw [pow_succ,mul_assoc,fixed,ih]
    · apply MulEquiv.ext
      intro y
      apply Multiplicative.toAdd.injective
      change (↑((twistUnitOfPeriod m t period)^j.val) : R)*y.toAdd=y.toAdd
      rw [Units.val_pow_eq_pow_val,twistUnitOfPeriodVal,identity,one_mul]

private theorem criterionExerciseTwistCentreCard {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {m : ℕ} [NeZero m] [Fact (1 < m)] (t : R) (period : t^m=1) :
    Nat.card (center (ResidueTwistProduct m t period)) =
      Fintype.card {p : R × ZMod m // t*p.1=p.1 ∧ t^p.2.val=1} := by
  let e := cyclicTwistPairEquiv m (twistUnitOfPeriod m t period) (twistUnitOfPeriodPow m t period)
  exact (Nat.card_congr (e.subtypeEquiv (fun x => criterionExerciseTwistCentreMembership t period x.left.toAdd x.right.toAdd))).trans
    Nat.card_eq_fintype_card

private theorem criterionExerciseCentreCardInvariant {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (center A)=Nat.card (center B) := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  constructor
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    change e a*e x=e x*e a
    rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp h)]
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply e.injective
    rw [map_mul,map_mul]
    exact (Subgroup.mem_center_iff.mp h) (e a)

private theorem criterionExerciseTwistNonabelian {R : Type*} [CommRing R]
    {m : ℕ} [NeZero m] [Fact (1 < m)] (t : R) (period : t^m=1) (nt : t≠1) :
    ¬ semidirectPairwiseCommutes (ResidueTwistProduct m t period) := by
  intro h
  have trivial := (semidirectAbelianByDirectProduct _).mp h |>.2.2
  have eq := congrArg Multiplicative.toAdd (trivial (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
  change (↑((twistUnitOfPeriod m t period)^((1 : ZMod m).val)) : R)*1=1 at eq
  rw [ZMod.val_one,pow_one,twistUnitOfPeriodVal,mul_one] at eq
  exact nt eq

end SemidirectIsoCyclicExerciseCore

end

section

section SemidirectIsoInvolutiveArithmetic

private theorem criterionExercisePrimeInt (p : ℕ) (hp : p.Prime) : Prime (p : ℤ) := by
  apply Int.prime_iff_natAbs_prime.mpr
  simpa only [Int.natAbs_natCast] using hp

private theorem criterionExerciseTwoPowerDividesDifference (k : ℕ) (a b : ℤ)
    (partA : (2 : ℤ)^k∣a) (partB : (2 : ℤ)^k∣b)
    (whole : (2 : ℤ)^(k+1)∣a ↔ (2 : ℤ)^(k+1)∣b) :
    (2 : ℤ)^(k+1)∣a-b := by
  obtain ⟨A,rfl⟩ := partA
  obtain ⟨B,rfl⟩ := partB
  have ne : (2 : ℤ)^k≠0 := pow_ne_zero _ (by decide)
  rw [pow_succ,mul_dvd_mul_iff_left ne,mul_dvd_mul_iff_left ne] at whole
  rw [pow_succ,← mul_sub,mul_dvd_mul_iff_left ne]
  omega

private theorem criterionExerciseAtLeastOneHighTwoValuation (a : ℤ) (k : ℕ)
    (root : (2 : ℤ)^(k+2)∣(a-1)*(a+1)) :
    (2 : ℤ)^(k+1)∣a-1 ∨ (2 : ℤ)^(k+1)∣a+1 := by
  have prime : Prime (2 : ℤ) := criterionExercisePrimeInt 2 Nat.prime_two
  have even : (2 : ℤ)∣a-1 := by
    have pe : (2 : ℤ)∣2^(k+2) := (pow_one (2 : ℤ)).symm ▸ pow_dvd_pow _ (by omega : 1≤k+2)
    have h := prime.dvd_mul.mp (dvd_trans pe root)
    omega
  obtain ⟨c,hc⟩ := even
  have plus : a+1=2*(c+1) := by omega
  have prod : (a-1)*(a+1) = 2^2*(c*(c+1)) := by rw [hc,plus]; ring
  have remaining : (2 : ℤ)^k∣ c*(c+1) := by
    have h := root
    rwa [prod,add_comm k 2,pow_add,mul_dvd_mul_iff_left (by decide : (2 : ℤ)^2≠0)] at h
  by_cases evenC : (2 : ℤ)∣c
  · have oddD : ¬(2 : ℤ)∣c+1 := by omega
    have divisible := prime.pow_dvd_of_dvd_mul_right k oddD remaining
    left
    rw [hc,pow_succ,mul_comm ((2 : ℤ)^k) 2,mul_dvd_mul_iff_left (by decide : (2 : ℤ)≠0)]
    exact divisible
  · have divisible := prime.pow_dvd_of_dvd_mul_left k evenC remaining
    right
    rw [plus,pow_succ,mul_comm ((2 : ℤ)^k) 2,mul_dvd_mul_iff_left (by decide : (2 : ℤ)≠0)]
    exact divisible

theorem criterionExercise10PrimePowerRootPair (p : ℕ) (hp : p.Prime) (e : ℕ) (a b : ℤ)
    (root : (p : ℤ)^e∣(a-1)*(a+1))
    (minus : ∀ k≤e, (p : ℤ)^k∣a-1 ↔ (p : ℤ)^k∣b-1)
    (plus : ∀ k≤e, (p : ℤ)^k∣a+1 ↔ (p : ℤ)^k∣b+1) :
    (p : ℤ)^e∣a-b := by
  have prime := criterionExercisePrimeInt p hp
  by_cases two : p=2
  · subst p
    rcases e with _|(_|e)
    · rw [pow_zero]
      exact one_dvd _
    · have h0 : (2 : ℤ)∣(a-1)*(a+1) := by
        simpa using root
      have h := (criterionExercisePrimeInt 2 Nat.prime_two).dvd_mul.mp h0
      have hd : (2 : ℤ)∣a-1 := by omega
      have hb : (2 : ℤ)∣b-1 := by
        have h := minus 1 (by omega)
        simpa using h.mp (by simpa using hd)
      have differ := dvd_sub hd hb
      rw [show (a-1)-(b-1)=a-b by ring] at differ
      simpa using differ
    · have high := criterionExerciseAtLeastOneHighTwoValuation a e root
      rcases high with h|h
      · have d := criterionExerciseTwoPowerDividesDifference (e+1) (a-1) (b-1) h
          ((minus _ (by omega)).mp h) (minus _ (by omega))
        rwa [show a-1-(b-1)=a-b by ring] at d
      · have d := criterionExerciseTwoPowerDividesDifference (e+1) (a+1) (b+1) h
          ((plus _ (by omega)).mp h) (plus _ (by omega))
        rwa [show a+1-(b+1)=a-b by ring] at d
  · by_cases d : (p : ℤ)∣a-1
    · have oddPlus : ¬(p : ℤ)∣a+1 := by
        intro h
        have twice := dvd_sub h d
        rw [show (a+1)-(a-1)=2 by ring] at twice
        have bound := Nat.le_of_dvd (by decide : 0 < 2) (Int.ofNat_dvd.mp twice)
        have lower := hp.two_le
        omega
      have h := prime.pow_dvd_of_dvd_mul_right e oddPlus root
      have res := dvd_sub h ((minus _ le_rfl).mp h)
      rwa [show a-1-(b-1)=a-b by ring] at res
    · have h := prime.pow_dvd_of_dvd_mul_left e d root
      have res := dvd_sub h ((plus _ le_rfl).mp h)
      rwa [show a+1-(b+1)=a-b by ring] at res

private theorem criterionExercise10RelativeDvd (n d : ℕ) [NeZero n] (hd : d∣n) (x : ZMod n) (z : ℤ)
    (rep : (z : ZMod n)=x) :
    d∣Nat.gcd n x.val ↔ (d : ℤ)∣z := by
  let f : ZMod n →+* ZMod d := ZMod.castHom hd _
  have hx : f x=(x.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast _ _
  have both : (x.val : ZMod d)=(z : ZMod d) := by rw [← hx,← rep,map_intCast]
  rw [Nat.dvd_gcd_iff,and_iff_right hd,← ZMod.natCast_eq_zero_iff, both, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem criterionExercise10RootsDeterminedByGCDs {n : ℕ} [NeZero n] (a b : ZMod n)
    (ar : a^2=1)
    (minus : Nat.gcd n (a-1).val=Nat.gcd n (b-1).val)
    (plus : Nat.gcd n (a+1).val=Nat.gcd n (b+1).val) : a=b := by
  let A : ℤ := a.val
  let B : ℤ := b.val
  have ra : (A : ZMod n)=a := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have rb : (B : ZMod n)=b := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have eq : (n : ℤ)∣(A-1)*(A+1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_one,ra]
    linear_combination ar
  have divided : n∣(A-B).natAbs := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp pe
    have root : ((p : ℤ)^e)∣(A-1)*(A+1) := by
      exact dvd_trans (by exact_mod_cast pe) eq
    have perMinus (k : ℕ) (hk : k≤e) :
        (p : ℤ)^k∣A-1 ↔ (p : ℤ)^k∣B-1 := by
      have hd := dvd_trans (pow_dvd_pow p hk) pe
      rw [← Int.natCast_pow,← (criterionExercise10RelativeDvd n (p^k) hd (a-1) (A-1)
        (by rw [Int.cast_sub, Int.cast_one,ra])),minus,
        criterionExercise10RelativeDvd n (p^k) hd (b-1) (B-1) (by rw [Int.cast_sub, Int.cast_one,rb])]
    have perPlus (k : ℕ) (hk : k≤e) :
        (p : ℤ)^k∣A+1 ↔ (p : ℤ)^k∣B+1 := by
      have hd := dvd_trans (pow_dvd_pow p hk) pe
      rw [← Int.natCast_pow,← (criterionExercise10RelativeDvd n (p^k) hd (a+1) (A+1)
        (by rw [Int.cast_add, Int.cast_one,ra])),plus,
        criterionExercise10RelativeDvd n (p^k) hd (b+1) (B+1) (by rw [Int.cast_add, Int.cast_one,rb])]
    exact Int.natCast_dvd.mp (by
      rw [Int.natCast_pow]
      exact criterionExercise10PrimePowerRootPair p hp e A B root perMinus perPlus)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (A-B) n).mpr (Int.natCast_dvd.mpr divided)
  rw [Int.cast_sub,ra,rb,sub_eq_zero] at he
  exact he

end SemidirectIsoInvolutiveArithmetic

end

section

section SemidirectIsoInvolutiveInvariants

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

private local instance : Fact (1 < 2) := ⟨by decide⟩

private def criterionExerciseMultiplyZMod {n : ℕ} (a : ZMod n) : ZMod n →+ ZMod n where
  toFun x := a*x
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private theorem criterionExerciseMultiplyZModRange {n : ℕ} (a : ZMod n) :
    (criterionExerciseMultiplyZMod a).range=AddSubgroup.zmultiples a := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective u
    exact ⟨k,by change k • a=a*(k : ZMod n); rw [zsmul_eq_mul,mul_comm]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨(k : ZMod n),by change a*(k : ZMod n)=k • a; rw [zsmul_eq_mul,mul_comm]⟩

theorem criterionExerciseZModRootCount {n : ℕ} [NeZero n] (a : ZMod n) :
    Nat.card {x : ZMod n // a*x=0} = Nat.gcd n a.val := by
  let f := criterionExerciseMultiplyZMod a
  let d := Nat.gcd n a.val
  have idx : f.ker.index=n/d := by
    rw [AddSubgroup.index_ker,criterionExerciseMultiplyZModRange,Nat.card_zmultiples]
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact ZMod.addOrderOf_coe _ (NeZero.ne n)
  have both := f.ker.index_mul_card
  rw [idx,Nat.card_zmod] at both
  have dd : d∣n := Nat.gcd_dvd_left _ _
  have pos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) dd) (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
  exact Nat.eq_of_mul_eq_mul_left pos (both.trans (Nat.div_mul_cancel dd).symm)

private theorem criterionExerciseCentreSquareRoot {n : ℕ} [NeZero n] (a : ZMod n) (ha : a^2=1)
    (nontrivial : a≠1) :
    Nat.card (center (ResidueTwistProduct 2 a ha))=Nat.gcd n (a-1).val := by
  classical
  let e : center (ResidueTwistProduct 2 a ha) ≃ {x : ZMod n // (a-1)*x=0} := by
    let f (z : center (ResidueTwistProduct 2 a ha)) : {x : ZMod n // (a-1)*x=0} :=
      ⟨z.val.left.toAdd,by
        have prop := (criterionExerciseTwistCentreMembership a ha _ _).mp z.property
        rw [sub_mul,one_mul,sub_eq_zero]
        exact prop.1⟩
    apply Equiv.ofBijective f
    constructor
    · intro x y he
      have proj (z : center (ResidueTwistProduct 2 a ha)) : z.val.right=1 := by
        have hz := ((criterionExerciseTwistCentreMembership a ha _ _).mp z.property).2
        rcases (by decide : ∀ j : Multiplicative (ZMod 2), j=1 ∨ j=Multiplicative.ofAdd 1) z.val.right with h|h
        · exact h
        · change a^z.val.right.toAdd.val=1 at hz
          rw [h] at hz
          change a^1=1 at hz
          exact (nontrivial (by rwa [pow_one] at hz)).elim
      exact Subtype.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective
        (congrArg Subtype.val he)) ((proj x).trans (proj y).symm))
    · rintro ⟨x,hx⟩
      refine ⟨⟨residueTwistPair 2 a ha x 0,(criterionExerciseTwistCentreMembership a ha x 0).mpr
          ⟨?_,by change a^0=1; rw [pow_zero]⟩⟩,Subtype.ext rfl⟩
      rwa [sub_mul,one_mul,sub_eq_zero] at hx
  exact (Nat.card_congr e).trans (criterionExerciseZModRootCount (a-1))

private theorem criterionExerciseCentreTrivialRoot (n : ℕ) [NeZero n] :
    Nat.card (center (ResidueTwistProduct 2 (1 : ZMod n) (one_pow 2)))=2*n := by
  have full : center (ResidueTwistProduct 2 (1 : ZMod n) (one_pow 2))=⊤ := by
    apply top_unique
    intro x _
    rcases x with ⟨u,j⟩
    exact (criterionExerciseTwistCentreMembership 1 _ u.toAdd j.toAdd).mpr ⟨one_mul _,one_pow _⟩
  rw [full,Subgroup.card_top,Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
  change Nat.card (ZMod n)*Nat.card (ZMod 2)=2*n
  rw [Nat.card_zmod,Nat.card_zmod,mul_comm]

private theorem criterionExerciseSquarePairCriterion {n : ℕ} (a : ZMod n) (ha : a^2=1)
    (x : ZMod n) (j : ZMod 2) :
    (residueTwistPair 2 a ha x j)^2=1 ∧ residueTwistPair 2 a ha x j≠1 ↔
      (j=0 ∧ (2 : ZMod n)*x=0 ∧ x≠0) ∨ (j=1 ∧ (a+1)*x=0) := by
  rcases (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) j with rfl|rfl
  · rw [pow_two,residueTwistPairMul]
    change (residueTwistPair 2 a ha (x+a^0*x) 0=residueTwistPair 2 a ha 0 0) ∧
      (residueTwistPair 2 a ha x 0≠residueTwistPair 2 a ha 0 0) ↔ _
    rw [pow_zero,one_mul,← two_mul]
    have eq (b : ZMod n) : residueTwistPair 2 a ha b 0=residueTwistPair 2 a ha 0 0 ↔ b=0 :=
      ⟨fun h => (twistPairInjective h).1,fun h => by rw [h]⟩
    simp [eq,show (0 : ZMod 2)≠1 by decide]
  · rw [pow_two,residueTwistPairMul]
    change (residueTwistPair 2 a ha (x+a^1*x) (1+1)=residueTwistPair 2 a ha 0 0) ∧
      (residueTwistPair 2 a ha x 1≠residueTwistPair 2 a ha 0 0) ↔ _
    rw [pow_one,show (1+1 : ZMod 2)=0 by decide,show x+a*x=(a+1)*x by ring]
    have out : residueTwistPair 2 a ha x 1≠residueTwistPair 2 a ha 0 0 :=
      fun h => (by decide : (1 : ZMod 2)≠0) (twistPairInjective h).2
    have eq (b : ZMod n) : residueTwistPair 2 a ha b 0=residueTwistPair 2 a ha 0 0 ↔ b=0 :=
      ⟨fun h => (twistPairInjective h).1,fun h => by rw [h]⟩
    simp [eq,out,show (1 : ZMod 2)≠0 by decide]

theorem criterionExercise10InvolutionCount {n : ℕ} [NeZero n] (a : ZMod n) (ha : a^2=1) :
    Nat.card {g : ResidueTwistProduct 2 a ha // orderOf g=2} =
      Nat.card {x : ZMod n // (2 : ZMod n)*x=0 ∧ x≠0}+Nat.gcd n (a+1).val := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let X := {x : ZMod n // (2 : ZMod n)*x=0 ∧ x≠0}
  let Y := {x : ZMod n // (a+1)*x=0}
  let f : X ⊕ Y → {g : ResidueTwistProduct 2 a ha // orderOf g=2} :=
    fun s => match s with
    | .inl x => ⟨residueTwistPair 2 a ha x.val 0,orderOf_eq_prime_iff.mpr
      ((criterionExerciseSquarePairCriterion a ha x.val 0).mpr (.inl ⟨rfl,x.property⟩))⟩
    | .inr y => ⟨residueTwistPair 2 a ha y.val 1,orderOf_eq_prime_iff.mpr
      ((criterionExerciseSquarePairCriterion a ha y.val 1).mpr (.inr ⟨rfl,y.property⟩))⟩
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (twistPairInjective (congrArg Subtype.val h)).1)
    · exact ((by decide : (0 : ZMod 2)≠1) (twistPairInjective (congrArg Subtype.val h)).2).elim
    · exact ((by decide : (1 : ZMod 2)≠0) (twistPairInjective (congrArg Subtype.val h)).2).elim
    · exact congrArg Sum.inr (Subtype.ext (twistPairInjective (congrArg Subtype.val h)).1)
  have onto : Function.Surjective f := by
    rintro ⟨⟨x,j⟩,h⟩
    have pair := (criterionExerciseSquarePairCriterion a ha x.toAdd j.toAdd).mp
      (orderOf_eq_prime_iff.mp h)
    rcases pair with ⟨hj,hx,hx₀⟩|⟨hj,hx⟩
    · exact ⟨.inl ⟨x.toAdd,hx,hx₀⟩,Subtype.ext (SemidirectProduct.ext rfl (Multiplicative.toAdd.injective hj.symm))⟩
    · exact ⟨.inr ⟨x.toAdd,hx⟩,Subtype.ext (SemidirectProduct.ext rfl (Multiplicative.toAdd.injective hj.symm))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),Nat.card_sum]
  exact congrArg (Nat.card X + ·) (criterionExerciseZModRootCount (a+1))

theorem criterionExercise10IsomorphismDeterminesMultiplier {n : ℕ} [NeZero n]
    (a b : ZMod n) (ha : a^2=1) (hb : b^2=1)
    (e : ResidueTwistProduct 2 a ha ≃* ResidueTwistProduct 2 b hb) : a=b := by
  have minus : Nat.gcd n (a-1).val=Nat.gcd n (b-1).val := by
    have cards := criterionExerciseCentreCardInvariant e
    by_cases hA : a=1 <;> by_cases hB : b=1
    · rw [hA,hB]
    · subst a
      rw [criterionExerciseCentreTrivialRoot,criterionExerciseCentreSquareRoot b hb hB] at cards
      have bound := Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n (b-1).val)
      have pos := NeZero.pos n
      omega
    · subst b
      rw [criterionExerciseCentreSquareRoot a ha hA,criterionExerciseCentreTrivialRoot] at cards
      have bound := Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n (a-1).val)
      have pos := NeZero.pos n
      omega
    · rwa [criterionExerciseCentreSquareRoot a ha hA,criterionExerciseCentreSquareRoot b hb hB] at cards
  have changeOrder : {g : ResidueTwistProduct 2 a ha // orderOf g=2} ≃
      {g : ResidueTwistProduct 2 b hb // orderOf g=2} :=
    e.toEquiv.subtypeEquiv (fun g => show orderOf g=2 ↔ orderOf (e g)=2 by rw [e.orderOf_eq])
  have invcount := Nat.card_congr changeOrder
  rw [criterionExercise10InvolutionCount,criterionExercise10InvolutionCount] at invcount
  exact criterionExercise10RootsDeterminedByGCDs a b ha minus (Nat.add_left_cancel invcount)

end SemidirectIsoInvolutiveInvariants

end

section

section SemidirectIsoExerciseNamedRelabellings

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private local instance : Fact (1 < 3) := ⟨by decide⟩
private local instance : Fact (1 < 6) := ⟨by decide⟩

noncomputable def criterionExercise03NineIso :
    ResidueTwistProduct 3 (4 : ZMod 9) (by decide) ≃* ResidueTwistProduct 3 (7 : ZMod 9) (by decide) :=
  criterionExerciseChangeMultiplier _ _ _ _ (ZMod.unitOfCoprime 2 (by decide)) (by decide)

theorem criterionExercise03NineIsoApply (x : ZMod 9) (j : ZMod 3) :
    criterionExercise03NineIso (residueTwistPair 3 (4 : ZMod 9) (by decide) x j)=
    residueTwistPair 3 (7 : ZMod 9) (by decide) x (2*j) := by
  rw [criterionExercise03NineIso,criterionExerciseChangeMultiplierApply]
  rfl

theorem criterionExercise03FifteenCentreDistinguishes :
    Nat.card (center (ResidueTwistProduct 2 (4 : ZMod 15) (by decide)))=3 ∧
    Nat.card (center (ResidueTwistProduct 2 (11 : ZMod 15) (by decide)))=5 ∧
    ¬Nonempty (ResidueTwistProduct 2 (4 : ZMod 15) (by decide) ≃*
      ResidueTwistProduct 2 (11 : ZMod 15) (by decide)) := by
  have a : Nat.card (center (ResidueTwistProduct 2 (4 : ZMod 15) (by decide)))=3 := by
    rw [criterionExerciseCentreSquareRoot _ _ (by decide)]
    decide
  have b : Nat.card (center (ResidueTwistProduct 2 (11 : ZMod 15) (by decide)))=5 := by
    rw [criterionExerciseCentreSquareRoot _ _ (by decide)]
    decide
  exact ⟨a,b,fun ⟨e⟩ => (by decide : (3 : ℕ)≠5) (a.symm.trans ((criterionExerciseCentreCardInvariant e).trans b))⟩

theorem criterionExercise03SixteenInvolutionsDistinguish :
    Nat.card {x : ResidueTwistProduct 2 (7 : ZMod 16) (by decide) // orderOf x=2}=9 ∧
    Nat.card {x : ResidueTwistProduct 2 (9 : ZMod 16) (by decide) // orderOf x=2}=3 ∧
    ¬Nonempty (ResidueTwistProduct 2 (7 : ZMod 16) (by decide) ≃*
      ResidueTwistProduct 2 (9 : ZMod 16) (by decide)) := by
  have a : Nat.card {x : ResidueTwistProduct 2 (7 : ZMod 16) (by decide) // orderOf x=2}=9 := by
    rw [criterionExercise10InvolutionCount,Nat.card_eq_fintype_card]
    decide
  have b : Nat.card {x : ResidueTwistProduct 2 (9 : ZMod 16) (by decide) // orderOf x=2}=3 := by
    rw [criterionExercise10InvolutionCount,Nat.card_eq_fintype_card]
    decide
  refine ⟨a,b,fun ⟨e⟩ => ?_⟩
  have eq : {x : ResidueTwistProduct 2 (7 : ZMod 16) (by decide) // orderOf x=2} ≃
      {x : ResidueTwistProduct 2 (9 : ZMod 16) (by decide) // orderOf x=2} :=
    e.toEquiv.subtypeEquiv (fun g => show orderOf g=2 ↔ orderOf (e g)=2 by rw [e.orderOf_eq])
  have same := Nat.card_congr eq
  exact (by decide : (9 : ℕ)≠3) (a.symm.trans (same.trans b))

noncomputable def criterionExercise03SevenIso :
    ResidueTwistProduct 6 (2 : ZMod 7) (by decide) ≃* ResidueTwistProduct 6 (4 : ZMod 7) (by decide) :=
  criterionExerciseChangeMultiplier _ _ _ _ (-1) (by decide)

theorem criterionExercise03SevenIsoApply (x : ZMod 7) (j : ZMod 6) :
    criterionExercise03SevenIso (residueTwistPair 6 (2 : ZMod 7) (by decide) x j)=
    residueTwistPair 6 (4 : ZMod 7) (by decide) x (5*j) := by
  rw [criterionExercise03SevenIso,criterionExerciseChangeMultiplierApply]
  rfl

private abbrev CriterionExerciseS3Product := AutomorphismsS3 ⋊[criterionNamedS3InnerAction] SemiNamedC 2
private def criterionExercise05C : SemiNamedC 2 := Multiplicative.ofAdd 1

noncomputable def criterionExercise05Shear :
    CriterionExerciseS3Product ≃* AutomorphismsS3 × SemiNamedC 2 :=
  criterionInnerByUniversalProperty criterionNamedS3InnerAction criterionNamedS3SignLift (fun _ _ => rfl)

theorem criterionExercise05Orders :
    orderOf (⟨automorphismsS3cycle,criterionExercise05C⟩ : CriterionExerciseS3Product)=2 ∧
    orderOf (automorphismsS3cycle,criterionExercise05C)=6 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨orderOf_eq_prime (by decide) (by decide),?_⟩
  have cOrder : orderOf criterionExercise05C=2 := orderOf_eq_prime (by decide) (by decide)
  have cycleOrder : orderOf automorphismsS3cycle=3 := orderOf_eq_prime (by decide) (by decide)
  rw [Arche.Lessons.Products.DirectProduct.orderByKillingBoth,cycleOrder,cOrder]
  decide

theorem criterionExercise05ShearValues :
    criterionExercise05Shear ⟨1,criterionExercise05C⟩=(automorphismsS3t12,criterionExercise05C) ∧
    criterionExercise05Shear ⟨automorphismsS3t12,criterionExercise05C⟩=(1,criterionExercise05C) ∧
    criterionExercise05Shear ⟨automorphismsS3cycle,criterionExercise05C⟩=(Equiv.swap 0 2,criterionExercise05C) := by
  simp only [criterionExercise05Shear]
  decide

theorem criterionExercise05Centre (g : CriterionExerciseS3Product) :
    g∈center CriterionExerciseS3Product ↔
      g=1 ∨ g=⟨automorphismsS3t12,criterionExercise05C⟩ := by
  let e := criterionExercise05Shear
  have transport : g∈center CriterionExerciseS3Product ↔ e g∈center (AutomorphismsS3 × SemiNamedC 2) := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h p
      obtain ⟨q,rfl⟩ := e.surjective p
      rw [← map_mul,← map_mul,h q]
    · intro h p
      apply e.injective
      rw [map_mul,map_mul]
      exact h (e p)
  have prodCentre (p : AutomorphismsS3 × SemiNamedC 2) :
      p∈center (AutomorphismsS3 × SemiNamedC 2) ↔ p.1=1 := by
    constructor
    · intro h
      have central : p.1∈center AutomorphismsS3 :=
        Subgroup.mem_center_iff.mpr (fun x => congrArg Prod.fst ((Subgroup.mem_center_iff.mp h) (x,1)))
      rwa [automorphismsS3CentreTrivial,Subgroup.mem_bot] at central
    · intro h
      apply Subgroup.mem_center_iff.mpr
      intro q
      exact Prod.ext (by change q.1*p.1=p.1*q.1; rw [h,one_mul,mul_one]) (mul_comm q.2 p.2)
  rw [transport,prodCentre]
  constructor
  · intro h
    rcases (by decide : ∀ j : SemiNamedC 2, j=1 ∨ j=criterionExercise05C) (e g).2 with one|other
    · exact .inl (e.injective ((Prod.ext h one).trans (map_one e).symm))
    · exact .inr (e.injective ((Prod.ext h other).trans criterionExercise05ShearValues.2.1.symm))
  · rintro (rfl|rfl)
    · rw [map_one]; rfl
    · rw [show e ⟨automorphismsS3t12,criterionExercise05C⟩=(1,criterionExercise05C)
        from criterionExercise05ShearValues.2.1]

theorem criterionExercise06CorrectLines {N H : Type*} [Group N] [Group H]
    (φ ψ : H →* MulAut N) (α : MulAut N) (β : MulAut H)
    (compatible : ∀ h n, α (φ h n)=ψ (β h) (α n))
    (n₁ n₂ : N) (h₁ h₂ : H) :
    let θ := criterionIsoByFormula φ ψ α β compatible
    θ ((⟨n₁,h₁⟩ : N ⋊[φ] H)*⟨n₂,h₂⟩)=θ ⟨n₁,h₁⟩*θ ⟨n₂,h₂⟩ := by
  intro θ
  calc
    θ ((⟨n₁,h₁⟩ : N ⋊[φ] H)*⟨n₂,h₂⟩) = θ ⟨n₁*φ h₁ n₂,h₁*h₂⟩ := rfl
    _ = ⟨α (n₁*φ h₁ n₂),β (h₁*h₂)⟩ := rfl
    _ = ⟨α n₁*α (φ h₁ n₂),β h₁*β h₂⟩ := SemidirectProduct.ext (map_mul _ _ _) (map_mul _ _ _)
    _ = ⟨α n₁*ψ (β h₁) (α n₂),β h₁*β h₂⟩ := by rw [compatible]
    _ = θ ⟨n₁,h₁⟩*θ ⟨n₂,h₂⟩ := rfl

private def criterionExercise06Action : SemiNamedC 2 →* MulAut (SemiNamedC 3) :=
  cyclicTwistAction 2 (-1 : (ZMod 3)ˣ) (by decide)

theorem criterionExercise06WrongLinesWitnesses :
    (Multiplicative.ofAdd (1 : ZMod 3))*criterionExercise06Action 1 1 ≠
      criterionExercise06Action criterionExercise05C (Multiplicative.ofAdd 1)*1 ∧
    (Multiplicative.ofAdd (1 : ZMod 3))*criterionExercise06Action criterionExercise05C 1 ≠
      criterionExercise06Action criterionExercise05C ((Multiplicative.ofAdd 1)*1) := by decide

end SemidirectIsoExerciseNamedRelabellings

end

section

section SemidirectIsoExerciseTrueFalse

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem criterionExerciseActionTwoKernel {N : Type*} [Group N]
    (φ : SemiNamedC 2 →* MulAut N) (nontrivial : φ (Multiplicative.ofAdd 1)≠1) :
    φ.ker=⊥ := by
  apply bot_unique
  intro j hj
  rcases (by decide : ∀ j : SemiNamedC 2, j=1 ∨ j=Multiplicative.ofAdd 1) j with rfl|rfl
  · exact Subgroup.one_mem _
  · exact (nontrivial hj).elim

private theorem criterionExerciseAction08Nontrivial {t : ZMod 8} (period : t^2=1) (ht : t≠1) :
    cyclicTwistAction 2 (twistUnitOfPeriod 2 t period) (twistUnitOfPeriodPow 2 t period)
      (Multiplicative.ofAdd 1)≠1 := by
  intro h
  have eq := congrArg (fun f : MulAut (SemiNamedC 8) => (f (Multiplicative.ofAdd 1)).toAdd) h
  change (↑((twistUnitOfPeriod 2 t period)^1) : ZMod 8)*1=1 at eq
  rw [pow_one,twistUnitOfPeriodVal,mul_one] at eq
  exact ht eq

theorem criterionExercise07EqualKernelWitness :
    let a := (3 : ZMod 8)
    let b := (5 : ZMod 8)
    let φ := cyclicTwistAction 2 (twistUnitOfPeriod 2 a (by decide)) (twistUnitOfPeriodPow 2 a (by decide))
    let ψ := cyclicTwistAction 2 (twistUnitOfPeriod 2 b (by decide)) (twistUnitOfPeriodPow 2 b (by decide))
    φ.ker=ψ.ker ∧ ¬Nonempty (ResidueTwistProduct 2 a (by decide) ≃* ResidueTwistProduct 2 b (by decide)) := by
  intro a b φ ψ
  refine ⟨?_,?_⟩
  · rw [criterionExerciseActionTwoKernel φ (criterionExerciseAction08Nontrivial _ (by decide)),
      criterionExerciseActionTwoKernel ψ (criterionExerciseAction08Nontrivial _ (by decide))]
  · rintro ⟨e⟩
    exact (by decide : a≠b) (criterionExercise10IsomorphismDeterminesMultiplier a b (by decide) (by decide) e)

theorem criterionExercise07CyclicSameImage {N H : Type*} [Group N] [CommGroup H] [Finite H] [IsCyclic H]
    (φ ψ : H →* MulAut N) (image : φ.range=ψ.range) : Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) := by
  obtain ⟨h,hh⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (show IsCyclic H from inferInstance)
  have he : φ.range.map (MulAut.conj (1 : MulAut N)).toMonoidHom=ψ.range := by
    rw [map_one]
    exact (Subgroup.map_id _).trans image
  obtain ⟨α,β,e⟩ := criterionFiniteCyclicByChangingGenerator φ ψ h hh 1 he
  exact ⟨criterionIsoByFormula φ ψ α β e⟩

theorem criterionExercise07NoncyclicSameImageWitness :
    criterionNamedFirstAction.range=criterionNamedSecondAction.range ∧
    ¬Nonempty (CriterionSameImageFirst ≃* CriterionSameImageSecond) :=
  ⟨criterionNamedSameImage,criterionNamedSameImageInvolutionCounts.2.2⟩

theorem criterionExercise07IsomorphicDifferentKernels :
    Nonempty ((AutomorphismsS3 ⋊[criterionNamedS3InnerAction] SemiNamedC 2) ≃*
      (AutomorphismsS3 ⋊[(1 : SemiNamedC 2 →* MulAut AutomorphismsS3)] SemiNamedC 2)) ∧
    Nat.card criterionNamedS3InnerAction.ker=1 ∧
    Nat.card (1 : SemiNamedC 2 →* MulAut AutomorphismsS3).ker=2 := by
  refine ⟨criterionNamedS3InnerVersusTrivial.1,?_,?_⟩
  · rw [criterionExerciseActionTwoKernel _ (by
      intro h
      have hh := DFunLike.congr_fun h automorphismsS3cycle
      exact (by decide : criterionNamedS3InnerAction (Multiplicative.ofAdd 1) automorphismsS3cycle≠
        automorphismsS3cycle) hh),Subgroup.card_bot]
  · rw [MonoidHom.ker_one,Subgroup.card_top]
    exact Nat.card_zmod 2

theorem criterionExercise07KernelUnderEquivalence {N H : Type*} [Group N] [Group H]
    (φ ψ : H →* MulAut N) (e : equivalentActions φ ψ) :
    ∃ β : MulAut H, φ.ker.map β.toMonoidHom=ψ.ker := by
  obtain ⟨α,β,compatible⟩ := e
  have mem (h : H) : h∈φ.ker ↔ β h∈ψ.ker := by
    change φ h=1 ↔ ψ (β h)=1
    constructor
    · intro one
      apply MulEquiv.ext
      intro n
      obtain ⟨x,rfl⟩ := α.surjective n
      rw [← compatible,one]
      rfl
    · intro one
      apply MulEquiv.ext
      intro n
      apply α.injective
      rw [compatible,one]
      rfl
  refine ⟨β,?_⟩
  ext h
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem x).mp hx
  · intro hx
    obtain ⟨x,rfl⟩ := β.surjective h
    exact ⟨x,(mem x).mpr hx,rfl⟩

theorem criterionExercise07CoprimeKernels {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ ψ : H →* MulAut N) (p k : ℕ) [Fact p.Prime] (cardH : Nat.card H=p^k)
    (coprime : (Nat.card N).Coprime (Nat.card H))
    (iso : Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H))) : Nat.card φ.ker=Nat.card ψ.ker := by
  obtain ⟨β,hβ⟩ := criterionExercise07KernelUnderEquivalence φ ψ
    ((criterionCoprimeWithPrimePowerActor φ ψ p k cardH coprime).mp iso)
  exact (Nat.card_congr (β.subgroupMap φ.ker).toEquiv).trans (congrArg (fun S : Subgroup H => Nat.card S) hβ)

end SemidirectIsoExerciseTrueFalse

end

section

section SemidirectIsoPrimeActorExercises

open Subgroup
open Arche.Lessons.Products.Holomorph
open Arche.Lessons.Products.SemidirectProducts

private theorem criterionExerciseCyclicGenPower (m : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod m))^m=1 := by
  apply Multiplicative.toAdd.injective
  change m • (1 : ZMod m)=0
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_self]

noncomputable def criterionExerciseCyclicActionsByMultiplier (n m : ℕ)
    [NeZero m] [Fact (1 < m)] :
    (SemiNamedC m →* MulAut (SemiNamedC n)) ≃ {t : ZMod n // t^m=1} := by
  let e := holCyclicMultipliersAreAutomorphisms n
  let gen := Multiplicative.ofAdd (1 : ZMod m)
  let eval (φ : SemiNamedC m →* MulAut (SemiNamedC n)) := e.symm (φ gen)
  have he (φ : SemiNamedC m →* MulAut (SemiNamedC n)) : (eval φ)^m=1 := by
    change (e.symm (φ gen))^m=1
    rw [← map_pow,← map_pow,criterionExerciseCyclicGenPower,map_one,map_one]
  let make (t : {t : ZMod n // t^m=1}) :=
      cyclicTwistAction m (twistUnitOfPeriod m t.val t.property)
        (twistUnitOfPeriodPow m t.val t.property)
  have evalFrom (t : {t : ZMod n // t^m=1}) : eval (make t)=twistUnitOfPeriod m t.val t.property := by
    apply e.injective
    rw [show e (eval (make t))=make t gen from e.apply_symm_apply _]
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    change (↑((twistUnitOfPeriod m t.val t.property)^((1 : ZMod m).val)) : ZMod n)*x.toAdd =
      (t.val : ZMod n)*x.toAdd
    rw [ZMod.val_one,pow_one,twistUnitOfPeriodVal]
  refine { toFun := fun φ => ⟨(eval φ).val,((Units.coeHom (ZMod n)).map_pow _ _).symm.trans
      (congrArg Units.val (he φ))⟩
           invFun := make
           left_inv := ?_
           right_inv := fun t => Subtype.ext (congrArg Units.val (evalFrom t)) }
  intro φ
  apply criterionExerciseActionGenerator
  apply e.symm.injective
  exact (evalFrom ⟨(eval φ).val,((Units.coeHom (ZMod n)).map_pow _ _).symm.trans
    (congrArg Units.val (he φ))⟩).trans (Units.ext rfl)

private theorem criterionExercise08UnitRoots {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (dvd : p∣(q-1)) :
    ∃ K : Subgroup (ZMod q)ˣ, Nat.card K=p ∧ ∀ x : (ZMod q)ˣ, x∈K ↔ x^p=1 := by
  have units : Nat.card (ZMod q)ˣ=q-1 := by rw [Nat.card_units,Nat.card_zmod]
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' p (units.symm ▸ dvd)
  let K := Subgroup.zpowers g
  have size : Nat.card K=p := (Nat.card_zpowers g).trans ord
  refine ⟨K,size,fun x => ?_⟩
  constructor
  · intro hx
    have period := pow_card_eq_one' (x := (⟨x,hx⟩ : K))
    rw [size] at period
    exact congrArg Subtype.val period
  · intro hx
    by_cases one : x=1
    · rw [one]; exact K.one_mem
    · have ex : orderOf x=p := orderOf_eq_prime hx one
      have eq : Subgroup.zpowers x=K := IsCyclic.subgroup_eq_iff_card_eq.mpr
        ((Nat.card_zpowers x).trans (ex.trans size.symm))
      exact eq ▸ Subgroup.mem_zpowers _

theorem criterionExercise08ExactlyPrimeActions (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (dvd : p∣(q-1)) :
    Nat.card (SemiNamedC p →* MulAut (SemiNamedC q))=p := by
  let : Fact (1 < p) := ⟨(Fact.out : Nat.Prime p).one_lt⟩
  obtain ⟨K,size,mem⟩ := criterionExercise08UnitRoots (p:=p) (q:=q) dvd
  let E : K ≃ {t : ZMod q // t^p=1} :=
    { toFun := fun x => ⟨x.val.val,by rw [← Units.val_pow_eq_pow_val,(mem x.val).mp x.property]; rfl⟩
      invFun := fun t => ⟨twistUnitOfPeriod p t.val t.property,(mem _).mpr (twistUnitOfPeriodPow _ _ _)⟩
      left_inv := fun x => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact (Nat.card_congr (criterionExerciseCyclicActionsByMultiplier q p)).trans
    ((Nat.card_congr E.symm).trans size)

theorem criterionExercise08NontrivialSameImage {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (φ ψ : SemiNamedC p →* MulAut (SemiNamedC q)) (hφ : φ≠1) (hψ : ψ≠1) :
    Nonempty ((SemiNamedC q ⋊[φ] SemiNamedC p) ≃* (SemiNamedC q ⋊[ψ] SemiNamedC p)) := by
  let g : SemiNamedC p := Multiplicative.ofAdd 1
  have ggen := criterionExerciseCyclicGenerator p
  have ord (f : SemiNamedC p →* MulAut (SemiNamedC q)) (non : f≠1) : orderOf (f g)=p := by
    apply orderOf_eq_prime
    · rw [← map_pow,criterionExerciseCyclicGenPower,map_one]
    · intro ho
      exact non (criterionExerciseActionGenerator f 1 ho)
  have card (f : SemiNamedC p →* MulAut (SemiNamedC q)) (non : f≠1) : Nat.card f.range=p := by
    rw [criterionCyclicActionRange _ g ggen,Nat.card_zpowers,ord f non]
  let : IsCyclic (MulAut (SemiNamedC q)) :=
    isCyclic_of_surjective (holCyclicMultipliersAreAutomorphisms q) (holCyclicMultipliersAreAutomorphisms q).surjective
  let : IsCyclic (SemiNamedC p) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,ggen⟩
  exact criterionExercise07CyclicSameImage φ ψ (IsCyclic.subgroup_eq_iff_card_eq.mpr
    ((card φ hφ).trans (card ψ hψ).symm))

private local instance : Fact (1 < 5) := ⟨by decide⟩

noncomputable def criterionExercise08ElevenExplicit :
    ResidueTwistProduct 5 (3 : ZMod 11) (by decide) ≃* ResidueTwistProduct 5 (4 : ZMod 11) (by decide) :=
  criterionExerciseChangeMultiplier _ _ _ _ (-1) (by decide)

theorem criterionExercise08ElevenExplicitApply (x : ZMod 11) (j : ZMod 5) :
    criterionExercise08ElevenExplicit (residueTwistPair 5 (3 : ZMod 11) (by decide) x j)=
    residueTwistPair 5 (4 : ZMod 11) (by decide) x (4*j) := by
  rw [criterionExercise08ElevenExplicit,criterionExerciseChangeMultiplierApply]
  rfl

end SemidirectIsoPrimeActorExercises

end

section

section SemidirectIsoCyclicClassTables

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.Holomorph

private local instance (n : ℕ) [NeZero n] (m : ℕ) [NeZero m] (t : ZMod n) (ht : t^m=1) :
    Fintype (ResidueTwistProduct m t ht) := Fintype.ofEquiv _ (cyclicTwistPairEquiv m _ _).symm

private theorem criterionExerciseRepresentedBy {n m k : ℕ} [NeZero n] [NeZero m] [Fact (1 < m)]
    (representative : Fin k → ZMod n) (period : ∀ i, representative i^m=1)
    (covers : ∀ t : ZMod n, t^m=1 → ∃ (i : Fin k) (v : (ZMod m)ˣ), representative i^(v : ZMod m).val=t)
    (t : ZMod n) (ht : t^m=1) :
    ∃ i : Fin k, Nonempty (ResidueTwistProduct m t ht ≃* ResidueTwistProduct m (representative i) (period i)) := by
  obtain ⟨i,u,compat⟩ := covers t ht
  exact ⟨i,⟨criterionExerciseChangeMultiplier t (representative i) ht (period i) u compat⟩⟩

private theorem criterionExerciseCentresSeparate {n m k : ℕ} [NeZero n] [NeZero m] [Fact (1 < m)]
    (representative : Fin k → ZMod n) (period : ∀ i, representative i^m=1)
    (sizes : Fin k → ℕ) (different : Function.Injective sizes)
    (card : ∀ i : Fin k, Nat.card (center (ResidueTwistProduct m (representative i) (period i)))=sizes i)
    (i j : Fin k) (iso : Nonempty (ResidueTwistProduct m (representative i) (period i) ≃*
      ResidueTwistProduct m (representative j) (period j))) : i=j := by
  obtain ⟨e⟩ := iso
  exact different ((card i).symm.trans ((criterionExerciseCentreCardInvariant e).trans (card j)))

private theorem criterionExerciseTwistOneAbelian {n m : ℕ} [NeZero m] (period : (1 : ZMod n)^m=1) :
    semidirectPairwiseCommutes (ResidueTwistProduct m (1 : ZMod n) period) := by
  intro x y
  rcases x with ⟨a,j⟩
  rcases y with ⟨b,k⟩
  change residueTwistPair m 1 period a.toAdd j.toAdd * residueTwistPair m 1 period b.toAdd k.toAdd =
    residueTwistPair m 1 period b.toAdd k.toAdd * residueTwistPair m 1 period a.toAdd j.toAdd
  rw [residueTwistPairMul,residueTwistPairMul,one_pow,one_mul,one_pow,one_mul,add_comm a.toAdd b.toAdd,
    add_comm j.toAdd k.toAdd]

private theorem criterionExercise01Separate {n m : ℕ} [NeZero m] [Fact (1 < m)]
    (t : ZMod n) (period : t^m=1) (nontrivial : t≠1) :
    ¬Nonempty (ResidueTwistProduct m (1 : ZMod n) (one_pow m) ≃* ResidueTwistProduct m t period) := by
  rintro ⟨e⟩
  apply criterionExerciseTwistNonabelian t period nontrivial
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  rw [← map_mul,← map_mul,criterionExerciseTwistOneAbelian _ a b]

theorem criterionExercise01MultiplierLists :
    (∀ t : ZMod 7, t^3=1 ↔ t=1 ∨ t=2 ∨ t=4) ∧
    (∀ t : ZMod 13, t^3=1 ↔ t=1 ∨ t=3 ∨ t=9) ∧
    (∀ t : ZMod 9, t^3=1 ↔ t=1 ∨ t=4 ∨ t=7) ∧
    (∀ t : ZMod 4, t^4=1 ↔ t=1 ∨ t=3) := by decide

private local instance : Fact (1 < 3) := ⟨by decide⟩
private local instance : Fact (1 < 4) := ⟨by decide⟩
private local instance : Fact (1 < 5) := ⟨by decide⟩
private local instance : Fact (1 < 6) := ⟨by decide⟩
private local instance : Fact (1 < 2) := ⟨by decide⟩

theorem criterionExercise01SevenClasses (t : ZMod 7) (h : t^3=1) :
    (Nonempty (ResidueTwistProduct 3 t h ≃* ResidueTwistProduct 3 (1 : ZMod 7) (by decide)) ∨
      Nonempty (ResidueTwistProduct 3 t h ≃* ResidueTwistProduct 3 (2 : ZMod 7) (by decide))) ∧
    ¬Nonempty (ResidueTwistProduct 3 (1 : ZMod 7) (by decide) ≃*
      ResidueTwistProduct 3 (2 : ZMod 7) (by decide)) := by
  refine ⟨?_,criterionExercise01Separate 2 (by decide) (by decide)⟩
  rcases (criterionExercise01MultiplierLists.1 t).mp h with rfl|rfl|rfl
  · exact .inl ⟨MulEquiv.refl _⟩
  · exact .inr ⟨MulEquiv.refl _⟩
  · exact .inr ⟨criterionExerciseChangeMultiplier 4 2 h (by decide) (-1) (by decide)⟩

theorem criterionExercise01ThirteenClasses (t : ZMod 13) (h : t^3=1) :
    (Nonempty (ResidueTwistProduct 3 t h ≃* ResidueTwistProduct 3 (1 : ZMod 13) (by decide)) ∨
      Nonempty (ResidueTwistProduct 3 t h ≃* ResidueTwistProduct 3 (3 : ZMod 13) (by decide))) ∧
    ¬Nonempty (ResidueTwistProduct 3 (1 : ZMod 13) (by decide) ≃*
      ResidueTwistProduct 3 (3 : ZMod 13) (by decide)) := by
  refine ⟨?_,criterionExercise01Separate 3 (by decide) (by decide)⟩
  rcases (criterionExercise01MultiplierLists.2.1 t).mp h with rfl|rfl|rfl
  · exact .inl ⟨MulEquiv.refl _⟩
  · exact .inr ⟨MulEquiv.refl _⟩
  · exact .inr ⟨criterionExerciseChangeMultiplier 9 3 h (by decide) (-1) (by decide)⟩

theorem criterionExercise01NineClasses (t : ZMod 9) (h : t^3=1) :
    (Nonempty (ResidueTwistProduct 3 t h ≃* ResidueTwistProduct 3 (1 : ZMod 9) (by decide)) ∨
      Nonempty (ResidueTwistProduct 3 t h ≃* ResidueTwistProduct 3 (4 : ZMod 9) (by decide))) ∧
    ¬Nonempty (ResidueTwistProduct 3 (1 : ZMod 9) (by decide) ≃*
      ResidueTwistProduct 3 (4 : ZMod 9) (by decide)) := by
  refine ⟨?_,criterionExercise01Separate 4 (by decide) (by decide)⟩
  rcases (criterionExercise01MultiplierLists.2.2.1 t).mp h with rfl|rfl|rfl
  · exact .inl ⟨MulEquiv.refl _⟩
  · exact .inr ⟨MulEquiv.refl _⟩
  · exact .inr ⟨criterionExerciseChangeMultiplier 7 4 h (by decide) (-1) (by decide)⟩

theorem criterionExercise01FourClasses (t : ZMod 4) (h : t^4=1) :
    (Nonempty (ResidueTwistProduct 4 t h ≃* ResidueTwistProduct 4 (1 : ZMod 4) (by decide)) ∨
      Nonempty (ResidueTwistProduct 4 t h ≃* ResidueTwistProduct 4 (3 : ZMod 4) (by decide))) ∧
    ¬Nonempty (ResidueTwistProduct 4 (1 : ZMod 4) (by decide) ≃*
      ResidueTwistProduct 4 (3 : ZMod 4) (by decide)) := by
  refine ⟨?_,criterionExercise01Separate 3 (by decide) (by decide)⟩
  rcases (criterionExercise01MultiplierLists.2.2.2 t).mp h with rfl|rfl
  · exact .inl ⟨MulEquiv.refl _⟩
  · exact .inr ⟨MulEquiv.refl _⟩

theorem criterionExercise02Roots : ∀ t : ZMod 13, t^4=1 ↔ t=1 ∨ t=5 ∨ t=8 ∨ t=12 := by decide

private def criterionExercise02Representatives : Fin 3 → ZMod 13 := ![1,12,5]
private theorem criterionExercise02Period : ∀ i : Fin 3, criterionExercise02Representatives i^4=1 := by decide
private def criterionExercise02CentreSizes : Fin 3 → ℕ := ![52,2,1]

theorem criterionExercise02ThreeClasses (t : ZMod 13) (ht : t^4=1) :
    (∃ i : Fin 3, Nonempty (ResidueTwistProduct 4 t ht ≃*
      ResidueTwistProduct 4 (criterionExercise02Representatives i) (criterionExercise02Period i))) ∧
    ∀ i j : Fin 3, Nonempty (ResidueTwistProduct 4 (criterionExercise02Representatives i) (criterionExercise02Period i) ≃*
      ResidueTwistProduct 4 (criterionExercise02Representatives j) (criterionExercise02Period j)) → i=j := by
  refine ⟨criterionExerciseRepresentedBy criterionExercise02Representatives criterionExercise02Period
    (by decide) t ht,?_⟩
  apply criterionExerciseCentresSeparate _ _ criterionExercise02CentreSizes (by decide)
  intro i
  rw [criterionExerciseTwistCentreCard]
  decide +revert

noncomputable def criterionExercise02Relabel :
    ResidueTwistProduct 4 (5 : ZMod 13) (by decide) ≃* ResidueTwistProduct 4 (8 : ZMod 13) (by decide) :=
  criterionExerciseChangeMultiplier _ _ _ _ (-1) (by decide)

theorem criterionExercise02RelabelApply (x : ZMod 13) (j : ZMod 4) :
    criterionExercise02Relabel (residueTwistPair 4 (5 : ZMod 13) (by decide) x j)=
      residueTwistPair 4 (8 : ZMod 13) (by decide) x (-j) := by
  rw [criterionExercise02Relabel,criterionExerciseChangeMultiplierApply,Units.val_neg,Units.val_one,neg_one_mul]

private def criterionExercise04Representatives : Fin 6 → ZMod 15 := ![1,2,4,7,11,14]
private theorem criterionExercise04Period : ∀ i : Fin 6, criterionExercise04Representatives i^4=1 := by decide
private def criterionExercise04CentreSizes : Fin 6 → ℕ := ![60,1,6,3,10,2]

theorem criterionExercise04EightActions :
    Nat.card {t : ZMod 15 // t^4=1}=8 :=
  Nat.card_eq_fintype_card.trans (by decide)

theorem criterionExercise04SixClasses (t : ZMod 15) (ht : t^4=1) :
    (∃ i : Fin 6, Nonempty (ResidueTwistProduct 4 t ht ≃*
      ResidueTwistProduct 4 (criterionExercise04Representatives i) (criterionExercise04Period i))) ∧
    ∀ i j : Fin 6, Nonempty (ResidueTwistProduct 4 (criterionExercise04Representatives i) (criterionExercise04Period i) ≃*
      ResidueTwistProduct 4 (criterionExercise04Representatives j) (criterionExercise04Period j)) → i=j := by
  refine ⟨criterionExerciseRepresentedBy criterionExercise04Representatives criterionExercise04Period
    (by decide) t ht,?_⟩
  apply criterionExerciseCentresSeparate _ _ criterionExercise04CentreSizes (by decide)
  intro i
  rw [criterionExerciseTwistCentreCard]
  decide +revert

end SemidirectIsoCyclicClassTables

end

section

section SemidirectIsoPlaneClassificationExercises

open Module
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.ProductHomomorphisms

private abbrev CriterionExercisePlane (p : ℕ) := Fin 2 → ZMod p
private abbrev CriterionExercisePlaneGroup (p : ℕ) := Multiplicative (CriterionExercisePlane p)

private def criterionExercisePlaneDiag (p q : ℕ) [NeZero q] (d : Fin 2 → ZMod p)
    (period : ∀ i, d i^q=1) : CriterionExercisePlane p ≃ₗ[ZMod p] CriterionExercisePlane p where
  toFun x i := d i*x i
  invFun x i := (↑((twistUnitOfPeriod q (d i) (period i))⁻¹) : ZMod p)*x i
  left_inv x := by
    funext i
    change (↑((twistUnitOfPeriod q (d i) (period i))⁻¹) : ZMod p)*(d i*x i)=x i
    change (↑((twistUnitOfPeriod q (d i) (period i))⁻¹) : ZMod p)*
      ((twistUnitOfPeriod q (d i) (period i) : ZMod p)*x i)=x i
    rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by
    funext i
    change d i*((↑((twistUnitOfPeriod q (d i) (period i))⁻¹) : ZMod p)*x i)=x i
    change (twistUnitOfPeriod q (d i) (period i) : ZMod p)*
      ((↑((twistUnitOfPeriod q (d i) (period i))⁻¹) : ZMod p)*x i)=x i
    rw [← mul_assoc,Units.mul_inv,one_mul]
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by funext i; exact mul_left_comm _ _ _

private def criterionExercisePlaneAut (p q : ℕ) [NeZero q] (d : Fin 2 → ZMod p)
    (period : ∀ i, d i^q=1) : MulAut (CriterionExercisePlaneGroup p) :=
  (criterionExercisePlaneDiag p q d period).toAddEquiv.toMultiplicative

private theorem criterionExercisePlaneAutPow (p q : ℕ) [NeZero q] (d : Fin 2 → ZMod p)
    (period : ∀ i, d i^q=1) (k : ℕ) (x : CriterionExercisePlaneGroup p) (i : Fin 2) :
    (((criterionExercisePlaneAut p q d period)^k) x).toAdd i=(d i)^k*x.toAdd i := by
  induction k with
  | zero => change x.toAdd i=d i^0*x.toAdd i; rw [pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ']
    change d i*(((criterionExercisePlaneAut p q d period)^k) x).toAdd i=d i^(k+1)*x.toAdd i
    rw [ih,pow_succ',mul_assoc]

private theorem criterionExercisePlaneAutPeriod (p q : ℕ) [NeZero q] (d : Fin 2 → ZMod p)
    (period : ∀ i, d i^q=1) : (criterionExercisePlaneAut p q d period)^q=1 := by
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  funext i
  change (((criterionExercisePlaneAut p q d period)^q) x).toAdd i=x.toAdd i
  rw [criterionExercisePlaneAutPow,period,one_mul]

private def criterionExercisePlaneAction (p q : ℕ) [NeZero q] (d : Fin 2 → ZMod p)
    (period : ∀ i, d i^q=1) : SemiNamedC q →* MulAut (CriterionExercisePlaneGroup p) :=
  semiNamedCyclicPowers q (criterionExercisePlaneAut p q d period) (criterionExercisePlaneAutPeriod p q d period)

private theorem criterionExercisePlaneEigenPowers {p : ℕ} [Fact p.Prime] (A : CriterionExercisePlane p ≃ₗ[ZMod p] CriterionExercisePlane p)
    (q : ℕ) (power : A^q=1) (B : Basis (Fin 2) (ZMod p) (CriterionExercisePlane p))
    (d : Fin 2 → ZMod p) (eigen : ∀ i, A (B i)=d i • B i) :
    ∀ i, d i^q=1 := by
  intro i
  have iter (k : ℕ) : (A^k) (B i)=(d i)^k • B i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change A ((A^k) (B i))=(d i)^(k+1) • B i
      rw [ih,map_smul,eigen,smul_smul,pow_succ]
  have atQ := iter q
  rw [power] at atQ
  have res : (d i)^q • B i=(1 : ZMod p) • B i := atQ.symm.trans (one_smul _ _).symm
  have annihilates : ((d i)^q-1) • B i=0 := by rw [sub_smul,res,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp annihilates).resolve_right (B.ne_zero i))

private theorem criterionExercisePlaneDiagonalRelabel (p q : ℕ) [Fact p.Prime] [NeZero q] [Fact (1 < q)]
    (φ : SemiNamedC q →* MulAut (CriterionExercisePlaneGroup p))
    (B : Basis (Fin 2) (ZMod p) (CriterionExercisePlane p)) (d : Fin 2 → ZMod p)
    (eigen : ∀ i, (elementaryLinearAutomorphismIso p 2 (φ (Multiplicative.ofAdd 1))) (B i) = d i • B i)
    (s : Fin 2 → ZMod p) (period : ∀ i, s i^q=1)
    (σ : Equiv.Perm (Fin 2)) (k : (ZMod q)ˣ) (coordinatesAgree : ∀ i, (s (σ i))^(k : ZMod q).val=d i) :
    Nonempty ((CriterionExercisePlaneGroup p ⋊[φ] SemiNamedC q) ≃*
      (CriterionExercisePlaneGroup p ⋊[criterionExercisePlaneAction p q s period] SemiNamedC q)) := by
  let std := Pi.basisFun (ZMod p) (Fin 2)
  let u := B.equiv std σ
  let α : MulAut (CriterionExercisePlaneGroup p) := u.toAddEquiv.toMultiplicative
  let β := semiNamedScalarAction (ZMod q) k
  let ψ := criterionExercisePlaneAction p q s period
  let gen := Multiplicative.ofAdd (1 : ZMod q)
  let A := elementaryLinearAutomorphismIso p 2 (φ gen)
  let D := (criterionExercisePlaneDiag p q s period)^((k : ZMod q).val)
  have liftPow (r : ℕ) :
      ((criterionExercisePlaneDiag p q s period)^r).toAddEquiv.toMultiplicative =
        (criterionExercisePlaneAut p q s period)^r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ',pow_succ',← ih]
      rfl
  have actPow (x : CriterionExercisePlane p) :
      (((criterionExercisePlaneAut p q s period)^((k : ZMod q).val)) (Multiplicative.ofAdd x)).toAdd=D x := by
    rw [← liftPow]
    rfl
  have relation : u.toLinearMap.comp A.toLinearMap=D.toLinearMap.comp u.toLinearMap := by
    apply B.ext
    intro i
    change u (A (B i))=D (u (B i))
    rw [eigen,map_smul,Basis.equiv_apply]
    funext j
    have dApply := criterionExercisePlaneAutPow p q s period (k : ZMod q).val (Multiplicative.ofAdd (std (σ i))) j
    change d i*(std (σ i) j)=D (std (σ i)) j
    rw [actPow] at dApply
    change D (std (σ i)) j=(s j)^((k : ZMod q).val)*(std (σ i) j) at dApply
    rw [dApply]
    by_cases h : j=σ i
    · subst j
      rw [coordinatesAgree]
    · have off : std (σ i) j=0 := by
        simp [std,Pi.basisFun_apply,Pi.single_eq_of_ne h]
      rw [off,mul_zero,mul_zero]
  have genEq : ((MulAut.conj α).toMonoidHom.comp φ) gen = (ψ.comp β.toMonoidHom) gen := by
    apply MulEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := α.surjective x
    change α (φ gen (α.symm (α y)))=ψ (β gen) (α y)
    rw [α.symm_apply_apply]
    apply Multiplicative.toAdd.injective
    have eq := LinearMap.congr_fun relation y.toAdd
    change u (A y.toAdd)=D (u y.toAdd) at eq
    change u (A y.toAdd)=
      (((criterionExercisePlaneAut p q s period)^(((k : ZMod q)*1).val)) (α y)).toAdd
    rw [mul_one]
    change u (A y.toAdd)=(((criterionExercisePlaneAut p q s period)^((k : ZMod q).val))
      (Multiplicative.ofAdd (u y.toAdd))).toAdd
    rw [actPow]
    exact eq
  have actionEq := criterionExerciseActionGenerator ((MulAut.conj α).toMonoidHom.comp φ) (ψ.comp β.toMonoidHom) genEq
  have compatibility (h : SemiNamedC q) (x : CriterionExercisePlaneGroup p) :
      α (φ h x)=ψ (β h) (α x) := by
    have eval := DFunLike.congr_fun (DFunLike.congr_fun actionEq h) (α x)
    change α (φ h (α.symm (α x)))=ψ (β h) (α x) at eval
    rwa [α.symm_apply_apply] at eval
  exact ⟨criterionIsoByFormula φ ψ α β compatibility⟩

private theorem criterionExercise09FiveEigenProjections (A : CriterionExercisePlane 5 ≃ₗ[ZMod 5] CriterionExercisePlane 5)
    (square : A^2=1) (v : CriterionExercisePlane 5) :
    let plus := (3 : ZMod 5) • (v+A v)
    let minus := (3 : ZMod 5) • (v-A v)
    v=plus+minus ∧ A plus=plus ∧ A minus= -minus := by
  intro plus minus
  have aa : A (A v)=v := by
    rw [pow_two] at square
    exact DFunLike.congr_fun square v
  refine ⟨?_,?_,?_⟩
  · change v=(3 : ZMod 5) • (v+A v)+(3 : ZMod 5) • (v-A v)
    rw [← smul_add,show v+A v+(v-A v)=((2 : ZMod 5) • v) by module,
      smul_smul,show (3 : ZMod 5)*2=1 by decide,one_smul]
  · change A ((3 : ZMod 5) • (v+A v))=(3 : ZMod 5) • (v+A v)
    rw [map_smul,map_add,aa,add_comm]
  · change A ((3 : ZMod 5) • (v-A v))= -((3 : ZMod 5) • (v-A v))
    rw [map_smul,map_sub,aa,← smul_neg,neg_sub]

private theorem criterionExercise09FiveEigenbasis (A : CriterionExercisePlane 5 ≃ₗ[ZMod 5] CriterionExercisePlane 5)
    (square : A^2=1) :
    ∃ B : Basis (Fin 2) (ZMod 5) (CriterionExercisePlane 5),
      ∃ d : Fin 2 → ZMod 5, ∀ i, A (B i)=d i • B i := by
  by_cases pos : ∃ v, v≠0 ∧ A v=v <;> by_cases neg : ∃ v, v≠0 ∧ A v= -v
  · obtain ⟨u,hu,Au⟩ := pos
    obtain ⟨v,hv,Av⟩ := neg
    have indep : LinearIndependent (ZMod 5) ![u,v] := by
      apply (LinearIndependent.pair_iff' hu).mpr
      intro c hc
      have coincide : v= -v := by rw [← Av,← hc,map_smul,Au]
      have sum : v+v=0 := add_eq_zero_iff_eq_neg.mpr coincide
      rw [← two_smul (ZMod 5)] at sum
      exact hv ((smul_eq_zero.mp sum).resolve_left (by decide : (2 : ZMod 5)≠0))
    let B := basisOfLinearIndependentOfCardEqFinrank indep (by
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
    refine ⟨B,![1,-1],fun i => ?_⟩
    have eval : B i=(![u,v] : Fin 2 → CriterionExercisePlane 5) i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
    rw [eval]
    fin_cases i
    · change A u=(1 : ZMod 5) • u; simpa
    · change A v=(-1 : ZMod 5) • v; simpa
  · push Not at neg
    let B := Pi.basisFun (ZMod 5) (Fin 2)
    refine ⟨B,fun _ => 1,?_⟩
    intro i
    obtain ⟨sum,positive,negative⟩ := criterionExercise09FiveEigenProjections A square (B i)
    have z : (3 : ZMod 5) • (B i-A (B i))=0 := by
      by_contra h
      exact neg _ h negative
    rw [z,add_zero] at sum
    rw [one_smul]
    exact (congrArg A sum).trans (positive.trans sum.symm)
  · push Not at pos
    let B := Pi.basisFun (ZMod 5) (Fin 2)
    refine ⟨B,fun _ => -1,?_⟩
    intro i
    obtain ⟨sum,positive,negative⟩ := criterionExercise09FiveEigenProjections A square (B i)
    have z : (3 : ZMod 5) • (B i+A (B i))=0 := by
      by_contra h
      exact pos _ h positive
    rw [z,zero_add] at sum
    rw [neg_one_smul]
    exact (congrArg A sum).trans (negative.trans (congrArg Neg.neg sum.symm))
  · push Not at pos neg
    obtain ⟨sum,positive,negative⟩ := criterionExercise09FiveEigenProjections A square (Pi.single 0 1)
    have z₁ : (3 : ZMod 5) • ((Pi.single 0 1 : CriterionExercisePlane 5)+A (Pi.single 0 1))=0 := by
      by_contra h
      exact pos _ h positive
    have z₂ : (3 : ZMod 5) • ((Pi.single 0 1 : CriterionExercisePlane 5)-A (Pi.single 0 1))=0 := by
      by_contra h
      exact neg _ h negative
    rw [z₁,z₂,add_zero] at sum
    exact ((by decide : (Pi.single 0 1 : CriterionExercisePlane 5)≠0) sum).elim

end SemidirectIsoPlaneClassificationExercises

end

section

section SemidirectIsoExercisePlaneRepresentatives

open Module
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.ProductHomomorphisms

private def criterionExercise09FiveRep (i : Fin 3) : Fin 2 → ZMod 5 :=
  ![![1,1],![-1,-1],![1,-1]] i

private def criterionExercise09SevenRep (i : Fin 4) : Fin 2 → ZMod 7 :=
  ![![1,1],![1,2],![2,2],![2,4]] i

private theorem criterionExercise09FivePeriod (i : Fin 3) (j : Fin 2) :
    criterionExercise09FiveRep i j^2=1 :=
  (by decide : ∀ i j, criterionExercise09FiveRep i j^2=1) i j

private theorem criterionExercise09SevenPeriod (i : Fin 4) (j : Fin 2) :
    criterionExercise09SevenRep i j^3=1 :=
  (by decide : ∀ i j, criterionExercise09SevenRep i j^3=1) i j

private def criterionExercise09FiveAction (i : Fin 3) :=
  criterionExercisePlaneAction 5 2 (criterionExercise09FiveRep i) (criterionExercise09FivePeriod i)

private def criterionExercise09SevenAction (i : Fin 4) :=
  criterionExercisePlaneAction 7 3 (criterionExercise09SevenRep i) (criterionExercise09SevenPeriod i)

private abbrev CriterionExercise09FiveGroup (i : Fin 3) :=
  CriterionExercisePlaneGroup 5 ⋊[criterionExercise09FiveAction i] SemiNamedC 2

private abbrev CriterionExercise09SevenGroup (i : Fin 4) :=
  CriterionExercisePlaneGroup 7 ⋊[criterionExercise09SevenAction i] SemiNamedC 3

private theorem criterionExercise09PowerOnGenerator {G : Type*} [Group G] {q : ℕ} [NeZero q]
    (φ : SemiNamedC q →* MulAut G) : (φ (Multiplicative.ofAdd 1))^q=1 := by
  rw [← map_pow,criterionExerciseCyclicGenPower,map_one]

theorem criterionExercise09FiveRepresentatives (φ : SemiNamedC 2 →* MulAut (CriterionExercisePlaneGroup 5)) :
    ∃ i : Fin 3, Nonempty ((CriterionExercisePlaneGroup 5 ⋊[φ] SemiNamedC 2) ≃* CriterionExercise09FiveGroup i) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (1 < 2) := ⟨by decide⟩
  let A := elementaryLinearAutomorphismIso 5 2 (φ (Multiplicative.ofAdd 1))
  have square : A^2=1 := by
    dsimp [A]
    rw [← map_pow,criterionExercise09PowerOnGenerator,map_one]
  obtain ⟨B,d,hB⟩ := criterionExercise09FiveEigenbasis A square
  have roots := criterionExercisePlaneEigenPowers A 2 square B d hB
  have orbit : ∀ d : Fin 2 → ZMod 5, (∀ i, d i^2=1) →
      ∃ (i : Fin 3) (σ : Equiv.Perm (Fin 2)), ∀ j, criterionExercise09FiveRep i (σ j)=d j := by decide
  obtain ⟨i,σ,coords⟩ := orbit d roots
  refine ⟨i,criterionExercisePlaneDiagonalRelabel 5 2 φ B d hB _ (criterionExercise09FivePeriod i) σ 1 ?_⟩
  intro j
  change criterionExercise09FiveRep i (σ j)^1=d j
  rw [pow_one,coords]

theorem criterionExercise09SevenRepresentatives (φ : SemiNamedC 3 →* MulAut (CriterionExercisePlaneGroup 7)) :
    ∃ i : Fin 4, Nonempty ((CriterionExercisePlaneGroup 7 ⋊[φ] SemiNamedC 3) ≃* CriterionExercise09SevenGroup i) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (1 < 3) := ⟨by decide⟩
  let A := elementaryLinearAutomorphismIso 7 2 (φ (Multiplicative.ofAdd 1))
  have cube : A^3=1 := by
    dsimp [A]
    rw [← map_pow,criterionExercise09PowerOnGenerator,map_one]
  have cubeEnd : (A.toLinearMap : End (ZMod 7) (CriterionExercisePlane 7))^3=1 := by
    exact (congrArg (fun e : CriterionExercisePlane 7 ≃ₗ[ZMod 7] CriterionExercisePlane 7 =>
      e.toLinearMap) cube)
  have ζ : IsPrimitiveRoot (2 : ZMod 7) 3 := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  have rank : finrank (ZMod 7) (CriterionExercisePlane 7)=2 := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨B,d,hB⟩ := criterionRankTwoEigenbasisOfRootPower rank 3 (by decide) (by decide) 2 ζ A.toLinearMap cubeEnd
  have roots := criterionExercisePlaneEigenPowers A 3 cube B d hB
  have orbit : ∀ d : Fin 2 → ZMod 7, (∀ i, d i^3=1) →
      ∃ (i : Fin 4) (σ : Equiv.Perm (Fin 2)) (k : (ZMod 3)ˣ),
      ∀ j, criterionExercise09SevenRep i (σ j)^(k : ZMod 3).val=d j := by decide
  obtain ⟨i,σ,k,coords⟩ := orbit d roots
  exact ⟨i,criterionExercisePlaneDiagonalRelabel 7 3 φ B d hB _ (criterionExercise09SevenPeriod i) σ k coords⟩

private theorem criterionExercisePlaneCentre {p q : ℕ} [NeZero q] [Fact (1 < q)]
    (d : Fin 2 → ZMod p) (period : ∀ i, d i^q=1)
    (x : CriterionExercisePlaneGroup p) (j : SemiNamedC q) :
    (⟨x,j⟩ : CriterionExercisePlaneGroup p ⋊[criterionExercisePlaneAction p q d period] SemiNamedC q)
      ∈ Subgroup.center _ ↔ (∀ i, d i*x.toAdd i=x.toAdd i) ∧ (∀ i, d i^j.toAdd.val=1) := by
  rw [semidirectCentreWhenBaseAbelian]
  constructor
  · rintro ⟨-,fixed,identity⟩
    refine ⟨fun i => ?_,fun i => ?_⟩
    · have h := congrArg (fun g : CriterionExercisePlaneGroup p => g.toAdd i) (fixed (Multiplicative.ofAdd 1))
      change (((criterionExercisePlaneAut p q d period)^((1 : ZMod q).val)) x).toAdd i=x.toAdd i at h
      rwa [criterionExercisePlaneAutPow,ZMod.val_one,pow_one] at h
    · let u : CriterionExercisePlaneGroup p := Multiplicative.ofAdd (Pi.single i 1)
      have h := congrArg (fun g : CriterionExercisePlaneGroup p => g.toAdd i) (DFunLike.congr_fun identity u)
      change (((criterionExercisePlaneAut p q d period)^j.toAdd.val) u).toAdd i=u.toAdd i at h
      rwa [criterionExercisePlaneAutPow,show u.toAdd i=1 from Pi.single_eq_same i 1,mul_one] at h
  · rintro ⟨fixed,identity⟩
    refine ⟨Subgroup.mem_center_iff.mpr (fun z => mul_comm z _),?_,?_⟩
    · intro k
      apply Multiplicative.toAdd.injective
      funext i
      change (((criterionExercisePlaneAut p q d period)^k.toAdd.val) x).toAdd i=x.toAdd i
      rw [criterionExercisePlaneAutPow]
      induction k.toAdd.val with
      | zero => rw [pow_zero,one_mul]
      | succ l ih => rw [pow_succ,mul_assoc,fixed,ih]
    · apply MulEquiv.ext
      intro y
      apply Multiplicative.toAdd.injective
      funext i
      change (((criterionExercisePlaneAut p q d period)^j.toAdd.val) y).toAdd i=y.toAdd i
      rw [criterionExercisePlaneAutPow,identity,one_mul]

private theorem criterionExercisePlaneCentreCount {p q : ℕ} [NeZero q] [NeZero p] [Fact (1 < q)]
    (d : Fin 2 → ZMod p) (period : ∀ i, d i^q=1) :
    Nat.card (Subgroup.center (CriterionExercisePlaneGroup p ⋊[criterionExercisePlaneAction p q d period] SemiNamedC q)) =
      Fintype.card {u : CriterionExercisePlaneGroup p × SemiNamedC q //
        (∀ i, d i*u.1.toAdd i=u.1.toAdd i) ∧ (∀ i, d i^u.2.toAdd.val=1)} := by
  exact (Nat.card_congr (SemidirectProduct.equivProd.subtypeEquiv
    (fun g => criterionExercisePlaneCentre d period g.left g.right))).trans Nat.card_eq_fintype_card

private def criterionExercise09FiveCentres : Fin 3 → ℕ := ![50,1,5]
private def criterionExercise09SevenCentres : Fin 4 → ℕ := ![147,7,1,1]

theorem criterionExercise09FiveCentreTable (i : Fin 3) :
    Nat.card (Subgroup.center (CriterionExercise09FiveGroup i))=criterionExercise09FiveCentres i := by
  let : Fact (1 < 2) := ⟨by decide⟩
  change Nat.card (Subgroup.center
    (CriterionExercisePlaneGroup 5 ⋊[criterionExercisePlaneAction 5 2 (criterionExercise09FiveRep i)
      (criterionExercise09FivePeriod i)] SemiNamedC 2))=_
  rw [criterionExercisePlaneCentreCount]
  decide +revert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem criterionExercise09SevenCentreTable (i : Fin 4) :
    Nat.card (Subgroup.center (CriterionExercise09SevenGroup i))=criterionExercise09SevenCentres i := by
  let : Fact (1 < 3) := ⟨by decide⟩
  change Nat.card (Subgroup.center
    (CriterionExercisePlaneGroup 7 ⋊[criterionExercisePlaneAction 7 3 (criterionExercise09SevenRep i)
      (criterionExercise09SevenPeriod i)] SemiNamedC 3))=_
  rw [criterionExercisePlaneCentreCount]
  decide +revert

theorem criterionExercise09FiveGroupsDistinct (i j : Fin 3)
    (iso : Nonempty (CriterionExercise09FiveGroup i ≃* CriterionExercise09FiveGroup j)) : i=j := by
  obtain ⟨e⟩ := iso
  have count := criterionExerciseCentreCardInvariant e
  rw [criterionExercise09FiveCentreTable,criterionExercise09FiveCentreTable] at count
  exact (by decide : Function.Injective criterionExercise09FiveCentres) count

end SemidirectIsoExercisePlaneRepresentatives

end

section

section SemidirectIsoExerciseSevenNormalLines

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

private abbrev CriterionExerciseDirection := Option (ZMod 7)

private def criterionExerciseDirectionPoint : CriterionExerciseDirection → CriterionExercisePlane 7
  | none => ![0,1]
  | some t => ![1,t]

private theorem criterionExerciseDirectionNonzero (s : CriterionExerciseDirection) :
    criterionExerciseDirectionPoint s≠0 :=
  (by decide : ∀ s, criterionExerciseDirectionPoint s≠0) s

private def criterionExercisePlaneInclusion (i : Fin 4) :
    CriterionExercisePlaneGroup 7 →* CriterionExercise09SevenGroup i :=
  SemidirectProduct.inl

private def criterionExerciseLineGenerator (i : Fin 4) (s : CriterionExerciseDirection) : CriterionExercise09SevenGroup i :=
  criterionExercisePlaneInclusion i (Multiplicative.ofAdd (criterionExerciseDirectionPoint s))

private def criterionExerciseSevenLine (i : Fin 4) (s : CriterionExerciseDirection) :
    Subgroup (CriterionExercise09SevenGroup i) :=
  Subgroup.zpowers (criterionExerciseLineGenerator i s)

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem criterionExerciseLineOrder (i : Fin 4) (s : CriterionExerciseDirection) :
    Nat.card (criterionExerciseSevenLine i s)=7 := by
  rw [criterionExerciseSevenLine,Nat.card_zpowers,criterionExerciseLineGenerator]
  rw [orderOf_injective (criterionExercisePlaneInclusion i) SemidirectProduct.inl_injective]
  apply orderOf_eq_prime
  · exact (by decide : ∀ x : CriterionExercisePlaneGroup 7, x^7=1) _
  · exact criterionExerciseDirectionNonzero s

private theorem criterionExerciseLinePower (i : Fin 4) (s : CriterionExerciseDirection) (z : ℤ) :
    (criterionExerciseLineGenerator i s)^z =
      criterionExercisePlaneInclusion i (Multiplicative.ofAdd ((z : ZMod 7) • criterionExerciseDirectionPoint s)) := by
  rw [criterionExerciseLineGenerator,← map_zpow]
  apply congrArg (criterionExercisePlaneInclusion i)
  apply Multiplicative.toAdd.injective
  change z • criterionExerciseDirectionPoint s=(z : ZMod 7) • criterionExerciseDirectionPoint s
  funext j
  change z • (criterionExerciseDirectionPoint s j)=(z : ZMod 7)*(criterionExerciseDirectionPoint s j)
  exact zsmul_eq_mul _ _

private theorem criterionExerciseLineMembership (i : Fin 4) (s : CriterionExerciseDirection)
    (x : CriterionExercisePlaneGroup 7) :
    criterionExercisePlaneInclusion i x ∈ criterionExerciseSevenLine i s ↔
      ∃ c : ZMod 7, c • criterionExerciseDirectionPoint s=x.toAdd := by
  constructor
  · rintro ⟨z,hz⟩
    change (criterionExerciseLineGenerator i s)^z=criterionExercisePlaneInclusion i x at hz
    rw [criterionExerciseLinePower] at hz
    exact ⟨(z : ZMod 7),congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective hz)⟩
  · rintro ⟨c,hc⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
    refine ⟨z,?_⟩
    change (criterionExerciseLineGenerator i s)^z=criterionExercisePlaneInclusion i x
    rw [criterionExerciseLinePower,hc]
    rfl

private theorem criterionExerciseLineSetComplete (i : Fin 4) (K : Subgroup (CriterionExercise09SevenGroup i))
    (size : Nat.card K=7) : ∃ s, K=criterionExerciseSevenLine i s := by
  have large : 1 < Nat.card K := by omega
  let : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp large
  obtain ⟨g,gNe⟩ := exists_ne (1 : K)
  have gp : g^7=1 := by
    have h := pow_card_eq_one' (x := g)
    rwa [size] at h
  have ord : orderOf g=7 := orderOf_eq_prime gp gNe
  have gen : Subgroup.zpowers g=⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,ord,size]
  have gOrd : orderOf (g.val : CriterionExercise09SevenGroup i)=7 :=
    (orderOf_injective K.subtype K.subtype_injective g).trans ord
  have proj : g.val.right=1 := by
    have hg := pow_orderOf_eq_one g.val
    rw [gOrd] at hg
    have h := congrArg (SemidirectProduct.rightHom : CriterionExercise09SevenGroup i →* SemiNamedC 3) hg
    rw [map_pow,map_one] at h
    exact (by decide : ∀ j : SemiNamedC 3, j^7=1 → j=1) _ h
  have coord : g.val=criterionExercisePlaneInclusion i g.val.left :=
    SemidirectProduct.ext rfl proj
  have nonzero : g.val.left.toAdd≠0 := by
    intro h
    have left : g.val.left=1 := h
    apply gNe
    apply Subtype.ext
    change g.val=1
    rw [coord,left,map_one]
  obtain ⟨s,c,hc⟩ :=
    (by decide : ∀ x : CriterionExercisePlane 7, x≠0 →
      ∃ (s : CriterionExerciseDirection) (c : ZMod 7), c • criterionExerciseDirectionPoint s=x) g.val.left.toAdd nonzero
  refine ⟨s,Subgroup.eq_of_le_of_card_ge ?_ (by rw [criterionExerciseLineOrder,size])⟩
  have child : g.val∈criterionExerciseSevenLine i s := by
    rw [coord]
    exact (criterionExerciseLineMembership _ _ _).mpr ⟨c,hc⟩
  intro x hx
  have within : (⟨x,hx⟩ : K)∈Subgroup.zpowers g := by rw [gen]; exact Subgroup.mem_top _
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp within
  have val := congrArg (Subtype.val : K → CriterionExercise09SevenGroup i) hz
  change g.val^z=x at val
  exact val ▸ (criterionExerciseSevenLine i s).zpow_mem child z

private theorem criterionExerciseLineSetInjective (i : Fin 4) :
    Function.Injective (criterionExerciseSevenLine i) := by
  intro s t h
  have hd : criterionExerciseLineGenerator i s ∈ criterionExerciseSevenLine i t :=
    h ▸ Subgroup.mem_zpowers _
  have hx := (criterionExerciseLineMembership i t (Multiplicative.ofAdd (criterionExerciseDirectionPoint s))).mp hd
  exact (by decide : ∀ s t : CriterionExerciseDirection,
    (∃ c : ZMod 7, c • criterionExerciseDirectionPoint t=criterionExerciseDirectionPoint s) → s=t) s t hx

private theorem criterionExerciseAbelianBaseConjugate {N H : Type*} [CommGroup N] [Group H]
    (φ : H →* MulAut N) (g : N ⋊[φ] H) (n : N) :
    MulAut.conj g (SemidirectProduct.inl n) =
      (SemidirectProduct.inl (φ g.right n) : N ⋊[φ] H) := by
  rcases g with ⟨w,j⟩
  change (⟨w,j⟩ : N ⋊[φ] H)*⟨n,1⟩*(⟨w,j⟩ : N ⋊[φ] H)⁻¹=⟨φ j n,1⟩
  rw [semidirectEx09DirectConjugation φ,mul_comm w (φ j n),mul_inv_cancel_right]

set_option maxHeartbeats 3000000 in
private theorem criterionExerciseLineNormal (i : Fin 4) (s : CriterionExerciseDirection) :
    (criterionExerciseSevenLine i s).Normal ↔ ∃ c : ZMod 7,
      ∀ j : Fin 2, criterionExercise09SevenRep i j*criterionExerciseDirectionPoint s j=
        c*criterionExerciseDirectionPoint s j := by
  let K := criterionExerciseSevenLine i s
  let x := criterionExerciseLineGenerator i s
  let ver := criterionExerciseDirectionPoint s
  let φ := criterionExercise09SevenAction i
  constructor
  · intro hn
    let j : SemiNamedC 3 := Multiplicative.ofAdd 1
    have xMem : x∈K := Subgroup.mem_zpowers _
    let u : CriterionExercise09SevenGroup i := ⟨1,j⟩
    have hu := hn.conj_mem x xMem u
    have move := criterionExerciseAbelianBaseConjugate φ u (Multiplicative.ofAdd ver)
    have conjugate : criterionExercisePlaneInclusion i (φ j (Multiplicative.ofAdd ver))∈K :=
      move ▸ hu
    have he := (criterionExerciseLineMembership i s (φ j (Multiplicative.ofAdd ver))).mp conjugate
    obtain ⟨c,hc⟩ := he
    refine ⟨c,fun a => ?_⟩
    have coord := congrFun hc a
    change c*ver a = (((criterionExercisePlaneAut 7 3 (criterionExercise09SevenRep i)
      (criterionExercise09SevenPeriod i))^1) (Multiplicative.ofAdd ver)).toAdd a at coord
    rw [criterionExercisePlaneAutPow,pow_one] at coord
    exact coord.symm
  · rintro ⟨c,hc⟩
    constructor
    intro g hg u
    obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change MulAut.conj u (x^z)∈K
    rw [map_zpow]
    apply K.zpow_mem
    have move := criterionExerciseAbelianBaseConjugate φ u (Multiplicative.ofAdd ver)
    change MulAut.conj u (SemidirectProduct.inl (Multiplicative.ofAdd ver))∈K
    rw [move]
    let j := u.right
    change criterionExercisePlaneInclusion i (φ j (Multiplicative.ofAdd ver))∈K
    apply (criterionExerciseLineMembership _ _ _).mpr
    refine ⟨c^j.toAdd.val,?_⟩
    funext a
    change c^j.toAdd.val*ver a = (((criterionExercisePlaneAut 7 3 (criterionExercise09SevenRep i)
      (criterionExercise09SevenPeriod i))^j.toAdd.val) (Multiplicative.ofAdd ver)).toAdd a
    rw [criterionExercisePlaneAutPow]
    change c^j.toAdd.val*ver a = (criterionExercise09SevenRep i a)^j.toAdd.val * ver a
    induction j.toAdd.val with
    | zero => rw [pow_zero,pow_zero]
    | succ k ih =>
      calc
        c^(k+1)*ver a = c^k*(c*ver a) := by rw [pow_succ,mul_assoc]
        _ = c^k*(criterionExercise09SevenRep i a*ver a) := by rw [hc]
        _ = criterionExercise09SevenRep i a*(c^k*ver a) := by ring
        _ = (criterionExercise09SevenRep i a)^(k+1)*ver a := by rw [ih,pow_succ']; ring

private theorem criterionExerciseNormalLineCount (i : Fin 4) :
    Nat.card {K : Subgroup (CriterionExercise09SevenGroup i) // Nat.card K=7 ∧ K.Normal} =
      Fintype.card {s : CriterionExerciseDirection // ∃ c : ZMod 7,
        ∀ j : Fin 2, criterionExercise09SevenRep i j*criterionExerciseDirectionPoint s j=
          c*criterionExerciseDirectionPoint s j} := by
  let f (s : {s : CriterionExerciseDirection // ∃ c : ZMod 7,
        ∀ j : Fin 2, criterionExercise09SevenRep i j*criterionExerciseDirectionPoint s j=
          c*criterionExerciseDirectionPoint s j}) :
      {K : Subgroup (CriterionExercise09SevenGroup i) // Nat.card K=7 ∧ K.Normal} :=
    ⟨criterionExerciseSevenLine i s.val,criterionExerciseLineOrder _ _,(criterionExerciseLineNormal _ _).mpr s.property⟩
  apply (Nat.card_congr (Equiv.ofBijective f ?_).symm).trans Nat.card_eq_fintype_card
  constructor
  · intro a b h
    exact Subtype.ext (criterionExerciseLineSetInjective i (congrArg Subtype.val h))
  · rintro ⟨K,size,norm⟩
    obtain ⟨s,rfl⟩ := criterionExerciseLineSetComplete i K size
    exact ⟨⟨s,(criterionExerciseLineNormal _ _).mp norm⟩,Subtype.ext rfl⟩

theorem criterionExercise09SevenNormalLines (i : Fin 4) :
    Nat.card {K : Subgroup (CriterionExercise09SevenGroup i) // Nat.card K=7 ∧ K.Normal}=
      (![8,2,8,2] : Fin 4 → ℕ) i := by
  rw [criterionExerciseNormalLineCount]
  decide +revert

private theorem criterionExerciseNormalSubgroupCountPreserved {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (k : ℕ) :
    Nat.card {K : Subgroup A // Nat.card K=k ∧ K.Normal}=
      Nat.card {K : Subgroup B // Nat.card K=k ∧ K.Normal} := by
  apply Nat.card_congr (e.mapSubgroup.toEquiv.subtypeEquiv (fun K => ?_))
  change Nat.card K=k ∧ K.Normal ↔ Nat.card (K.map e.toMonoidHom)=k ∧ (K.map e.toMonoidHom).Normal
  have eq := Nat.card_congr (e.subgroupMap K).toEquiv
  rw [eq]
  constructor
  · rintro ⟨card,normal⟩
    exact ⟨card,normal.map _ e.surjective⟩
  · rintro ⟨card,normal⟩
    have back := normal.map e.symm.toMonoidHom e.symm.surjective
    have h : (K.map e.toMonoidHom).map e.symm.toMonoidHom=K := by
      have comp : e.symm.toMonoidHom.comp e.toMonoidHom=(MonoidHom.id A) :=
        MonoidHom.ext e.symm_apply_apply
      rw [Subgroup.map_map,comp,Subgroup.map_id]
    exact ⟨card,h ▸ back⟩

theorem criterionExercise09SevenGroupsDistinct (i j : Fin 4)
    (iso : Nonempty (CriterionExercise09SevenGroup i ≃* CriterionExercise09SevenGroup j)) : i=j := by
  obtain ⟨e⟩ := iso
  have centres := criterionExerciseCentreCardInvariant e
  have normal := criterionExerciseNormalSubgroupCountPreserved e 7
  rw [criterionExercise09SevenCentreTable,criterionExercise09SevenCentreTable] at centres
  rw [criterionExercise09SevenNormalLines,criterionExercise09SevenNormalLines] at normal
  exact (by decide : ∀ i j : Fin 4, criterionExercise09SevenCentres i=criterionExercise09SevenCentres j →
    (![8,2,8,2] : Fin 4 → ℕ) i=(![8,2,8,2] : Fin 4 → ℕ) j → i=j) i j centres normal

end SemidirectIsoExerciseSevenNormalLines

end

section

section SemidirectIsoExerciseBinaryPlane

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private def criterionExercise09BinaryThreeAction : SemiNamedC 3 →* MulAut AutomorphismsV4 :=
  semiNamedCyclicPowers 3 automorphismsV4ThreeCycle (by decide)
private def criterionExercise09BinaryTwoAction : SemiNamedC 2 →* MulAut AutomorphismsV4 :=
  semiNamedCyclicPowers 2 automorphismsV4SwapAB (by decide)

private abbrev CriterionExercise09BinaryThree := AutomorphismsV4 ⋊[criterionExercise09BinaryThreeAction] SemiNamedC 3
private abbrev CriterionExercise09BinaryTwo := AutomorphismsV4 ⋊[criterionExercise09BinaryTwoAction] SemiNamedC 2

private theorem criterionExercise09BinaryRangePrime (q : ℕ) [Fact q.Prime]
    (φ : SemiNamedC q →* MulAut AutomorphismsV4) (nontrivial : φ≠1) : Nat.card φ.range=q := by
  let g : SemiNamedC q := Multiplicative.ofAdd 1
  have gOrd : orderOf (φ g)=q := by
    apply orderOf_eq_prime (criterionExercise09PowerOnGenerator φ)
    exact fun h => nontrivial (criterionExerciseActionGenerator φ 1 h)
  rw [criterionCyclicActionRange φ g (criterionExerciseCyclicGenerator q),Nat.card_zpowers,gOrd]

private theorem criterionExercise09BinaryNontrivial {q : ℕ} [NeZero q] (φ : SemiNamedC q →* MulAut AutomorphismsV4)
    (nontrivial : φ≠1) : ¬semidirectPairwiseCommutes (AutomorphismsV4 ⋊[φ] SemiNamedC q) := by
  intro comm
  have t := (semidirectAbelianByDirectProduct φ).mp comm |>.2.2
  exact nontrivial (MonoidHom.ext (fun j => MulEquiv.ext (t j)))

private theorem criterionExercise09DistinguishBinary {q : ℕ} [NeZero q]
    (φ : SemiNamedC q →* MulAut AutomorphismsV4) (nontrivial : φ≠1) :
    ¬Nonempty ((AutomorphismsV4 × SemiNamedC q) ≃* (AutomorphismsV4 ⋊[φ] SemiNamedC q)) := by
  rintro ⟨e⟩
  apply criterionExercise09BinaryNontrivial φ nontrivial
  intro a b
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  rw [← map_mul,← map_mul,mul_comm a b]

private theorem criterionExercise09BinaryThreeNontrivial : criterionExercise09BinaryThreeAction≠1 := by
  intro eq
  have he := DFunLike.congr_fun (DFunLike.congr_fun eq (Multiplicative.ofAdd 1)) automorphismsV4a
  exact (by decide : criterionExercise09BinaryThreeAction (Multiplicative.ofAdd 1) automorphismsV4a≠automorphismsV4a) he

private theorem criterionExercise09BinaryTwoNontrivial : criterionExercise09BinaryTwoAction≠1 := by
  intro eq
  have he := DFunLike.congr_fun (DFunLike.congr_fun eq (Multiplicative.ofAdd 1)) automorphismsV4a
  exact (by decide : criterionExercise09BinaryTwoAction (Multiplicative.ofAdd 1) automorphismsV4a≠automorphismsV4a) he

theorem criterionExercise09BinaryThreeClasses (φ : SemiNamedC 3 →* MulAut AutomorphismsV4) :
    (Nonempty ((AutomorphismsV4 ⋊[φ] SemiNamedC 3) ≃* (AutomorphismsV4 × SemiNamedC 3)) ∨
      Nonempty ((AutomorphismsV4 ⋊[φ] SemiNamedC 3) ≃* CriterionExercise09BinaryThree)) ∧
    ¬Nonempty ((AutomorphismsV4 × SemiNamedC 3) ≃* CriterionExercise09BinaryThree) := by
  refine ⟨?_,criterionExercise09DistinguishBinary _ criterionExercise09BinaryThreeNontrivial⟩
  by_cases trivial : φ=1
  · subst φ
    exact .inl ⟨SemidirectProduct.mulEquivProd⟩
  · right
    let ψ := criterionExercise09BinaryThreeAction
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have card : Nat.card (MulAut AutomorphismsV4)=6 := by
      exact (Nat.card_congr automorphismsV4ByTable.toEquiv).trans (by rw [Nat.card_perm,Nat.card_fin]; decide)
    have primePart : (Nat.card (MulAut AutomorphismsV4)).factorization 3=1 := by
      rw [card,show (6 : ℕ)=2*3 by decide,Nat.factorization_mul (by decide : (2 : ℕ)≠0)
        (by decide : (3 : ℕ)≠0),Finsupp.add_apply,Nat.prime_three.factorization_self]
      simp [Nat.prime_two.factorization]
    let P : Sylow 3 (MulAut AutomorphismsV4) := Sylow.ofCard φ.range
      (by rw [primePart,criterionExercise09BinaryRangePrime 3 φ trivial,pow_one])
    let Q : Sylow 3 (MulAut AutomorphismsV4) := Sylow.ofCard ψ.range
      (by rw [primePart,criterionExercise09BinaryRangePrime 3 ψ criterionExercise09BinaryThreeNontrivial,pow_one])
    obtain ⟨α,h⟩ := MulAction.exists_smul_eq (MulAut AutomorphismsV4) P Q
    have mapped : φ.range.map (MulAut.conj α).toMonoidHom=ψ.range := congrArg Sylow.toSubgroup h
    obtain ⟨a,b,c⟩ := criterionFiniteCyclicByChangingGenerator φ ψ _ (criterionExerciseCyclicGenerator 3) α mapped
    exact ⟨criterionIsoByFormula φ ψ a b c⟩

theorem criterionExercise09BinaryTwoClasses (φ : SemiNamedC 2 →* MulAut AutomorphismsV4) :
    (Nonempty ((AutomorphismsV4 ⋊[φ] SemiNamedC 2) ≃* (AutomorphismsV4 × SemiNamedC 2)) ∨
      Nonempty ((AutomorphismsV4 ⋊[φ] SemiNamedC 2) ≃* CriterionExercise09BinaryTwo)) ∧
    ¬Nonempty ((AutomorphismsV4 × SemiNamedC 2) ≃* CriterionExercise09BinaryTwo) := by
  refine ⟨?_,criterionExercise09DistinguishBinary _ criterionExercise09BinaryTwoNontrivial⟩
  by_cases trivial : φ=1
  · subst φ
    exact .inl ⟨SemidirectProduct.mulEquivProd⟩
  · right
    let ψ := criterionExercise09BinaryTwoAction
    let g : SemiNamedC 2 := Multiplicative.ofAdd 1
    let e := automorphismsV4ByTable
    have w (f : SemiNamedC 2 →* MulAut AutomorphismsV4) (nontrivial : f≠1) :
        (e (f g))^2=1 ∧ e (f g)≠1 := by
      rw [← map_pow,criterionExercise09PowerOnGenerator,map_one]
      exact ⟨rfl,fun one => nontrivial (criterionExerciseActionGenerator f 1
        (e.injective (one.trans (map_one e).symm)))⟩
    have table : ∀ a b : Equiv.Perm (Fin 3), a^2=1 → a≠1 → b^2=1 → b≠1 →
        ∃ x : Equiv.Perm (Fin 3), x*a*x⁻¹=b := by decide
    obtain ⟨x,star⟩ := table _ _ (w φ trivial).1 (w φ trivial).2
      (w ψ criterionExercise09BinaryTwoNontrivial).1 (w ψ criterionExercise09BinaryTwoNontrivial).2
    let α := e.symm x
    have genEq : MulAut.conj α (φ g)=ψ g := by
      apply e.injective
      change e (α*φ g*α⁻¹)=e (ψ g)
      rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
      exact star
    have mapped : φ.range.map (MulAut.conj α).toMonoidHom=ψ.range := by
      rw [criterionCyclicActionRange φ _ (criterionExerciseCyclicGenerator 2),
        criterionCyclicActionRange ψ _ (criterionExerciseCyclicGenerator 2),MonoidHom.map_zpowers]
      exact congrArg Subgroup.zpowers genEq
    obtain ⟨a,b,c⟩ := criterionFiniteCyclicByChangingGenerator φ ψ _ (criterionExerciseCyclicGenerator 2) α mapped
    exact ⟨criterionIsoByFormula φ ψ a b c⟩

end SemidirectIsoExerciseBinaryPlane

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise11

private abbrev CriterionEx11R := ZMod 8

private def criterionExercise11TranslationOrder (x : CriterionEx11R) : ℕ :=
  if x=0 then 1 else if x=4 then 2 else if x=2 ∨ x=6 then 4 else 8

private theorem criterionExercise11TranslationOrderValid (x : CriterionEx11R) :
    addOrderOf x = criterionExercise11TranslationOrder x := by
  have formula : addOrderOf x=8/(8:ℕ).gcd x.val :=
    (congrArg addOrderOf (ZMod.natCast_zmod_val x).symm).trans
      (ZMod.addOrderOf_coe x.val (by decide))
  exact formula.trans ((by decide : ∀ x : CriterionEx11R, 8/(8:ℕ).gcd x.val=criterionExercise11TranslationOrder x) x)

private def criterionExercise11OrderDisplay (t : CriterionEx11R) (x : CriterionEx11R × ZMod 2) : ℕ :=
  if x.2=0 then criterionExercise11TranslationOrder x.1
    else 2 * criterionExercise11TranslationOrder ((1+t)*x.1)

theorem criterionExercise11OrderBySquare (t : CriterionEx11R) (sq : t^2=1) (x : CriterionEx11R) (j : ZMod 2) :
    orderOf (involutiveTwistPair t sq x j) = criterionExercise11OrderDisplay t (x,j) := by
  have base (x : CriterionEx11R) : orderOf (involutiveTwistPair t sq x 0)=criterionExercise11TranslationOrder x := by
    change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd x) : InvolutiveTwist t sq) = _
    rw [orderOf_injective _ SemidirectProduct.inl_injective]
    exact criterionExercise11TranslationOrderValid x
  rcases (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) j with rfl|rfl
  · exact (base x).trans (by simp [criterionExercise11OrderDisplay])
  · let g := involutiveTwistPair t sq x 1
    have d : 2 ∣ orderOf g := by
      have h := orderOf_map_dvd (SemidirectProduct.rightHom :
        InvolutiveTwist t sq →* Multiplicative (ZMod 2)) g
      have exact : orderOf (Multiplicative.ofAdd (1 : ZMod 2))=2 := ZMod.addOrderOf_one _
      change orderOf (Multiplicative.ofAdd (1 : ZMod 2)) ∣ orderOf g at h
      rwa [exact] at h
    have square : g^2=involutiveTwistPair t sq ((1+t)*x) 0 := by
      rw [pow_two, show g=involutiveTwistPair t sq x 1 from rfl, involutiveTwistPairMul1,
        show (1 : ZMod 2)+1=0 by decide, add_mul, one_mul]
    have equation := orderOf_pow g (n:=2)
    rw [square, base, Nat.gcd_eq_right d] at equation
    change orderOf g = _
    rw [show criterionExercise11OrderDisplay t (x,1)=
      2 * criterionExercise11TranslationOrder ((1+t)*x) by simp [criterionExercise11OrderDisplay]]
    rw [equation,mul_comm,Nat.div_mul_cancel d]

private theorem criterionExercise11CardByOrders (t : CriterionEx11R) (sq : t^2=1) (k : ℕ) :
    Nat.card {g : InvolutiveTwist t sq // orderOf g=k} =
      (Finset.univ.filter fun p : CriterionEx11R × ZMod 2 => criterionExercise11OrderDisplay t p=k).card := by
  let e : InvolutiveTwist t sq ≃ CriterionEx11R × ZMod 2 := cyclicTwistPairEquiv 2 _ _
  let sub : {g : InvolutiveTwist t sq // orderOf g=k} ≃
      {p : CriterionEx11R × ZMod 2 // criterionExercise11OrderDisplay t p=k} := e.subtypeEquiv (fun g => by
    change orderOf (involutiveTwistPair t sq g.left.toAdd g.right.toAdd)=k ↔ _
    rw [criterionExercise11OrderBySquare]
    rfl)
  let subtypeToFilter :
      {p : CriterionEx11R × ZMod 2 // criterionExercise11OrderDisplay t p=k} ≃
        (Finset.univ.filter fun p : CriterionEx11R × ZMod 2 => criterionExercise11OrderDisplay t p=k) :=
    Equiv.subtypeEquivProp (funext fun p => propext (by simp))
  exact (Nat.card_congr (sub.trans subtypeToFilter)).trans (Nat.card_eq_finsetCard _)

theorem criterionExercise11OrderTables :
    (∀ k : Fin 9, Nat.card {g : InvolutiveTwist (1:CriterionEx11R) (by decide) // orderOf g=k.val} =
      (![0,1,3,0,4,0,0,0,8] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {g : InvolutiveTwist (3:CriterionEx11R) (by decide) // orderOf g=k.val} =
      (![0,1,5,0,6,0,0,0,4] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {g : InvolutiveTwist (5:CriterionEx11R) (by decide) // orderOf g=k.val} =
      (![0,1,3,0,4,0,0,0,8] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {g : InvolutiveTwist (7:CriterionEx11R) (by decide) // orderOf g=k.val} =
      (![0,1,9,0,2,0,0,0,4] : Fin 9 → ℕ) k) := by
  simp only [criterionExercise11CardByOrders]
  decide

private theorem criterionExercise11OneSq : (1:CriterionEx11R)^2=1 := by decide
private theorem criterionExercise11FiveSq : (5:CriterionEx11R)^2=1 := by decide

theorem criterionExercise11OneAndFiveDistinct :
    ¬Nonempty (InvolutiveTwist (1:CriterionEx11R) criterionExercise11OneSq ≃* InvolutiveTwist (5:CriterionEx11R) criterionExercise11FiveSq) := by
  intro h
  obtain ⟨e⟩ := h
  have ab : ∀ x y : InvolutiveTwist (1:CriterionEx11R) criterionExercise11OneSq, x*y=y*x := by
    intro x y
    obtain ⟨⟨a,j⟩,rfl⟩ := (cyclicTwistPairEquiv 2 _ _ :
      InvolutiveTwist (1:CriterionEx11R) criterionExercise11OneSq ≃ CriterionEx11R × ZMod 2).symm.surjective x
    obtain ⟨⟨b,k⟩,rfl⟩ := (cyclicTwistPairEquiv 2 _ _ :
      InvolutiveTwist (1:CriterionEx11R) criterionExercise11OneSq ≃ CriterionEx11R × ZMod 2).symm.surjective y
    exact (by decide : ∀ a b : CriterionEx11R, ∀ j k : ZMod 2,
      involutiveTwistPair (1:CriterionEx11R) criterionExercise11OneSq a j * involutiveTwistPair (1:CriterionEx11R) criterionExercise11OneSq b k =
      involutiveTwistPair (1:CriterionEx11R) criterionExercise11OneSq b k * involutiveTwistPair (1:CriterionEx11R) criterionExercise11OneSq a j) a b j k
  let x := involutiveTwistPair (5:CriterionEx11R) criterionExercise11FiveSq 1 0
  let y := involutiveTwistPair (5:CriterionEx11R) criterionExercise11FiveSq 0 1
  have neq : x*y≠y*x := by decide
  apply neq
  apply e.symm.injective
  rw [map_mul, map_mul, ab]

private theorem criterionExercise11SymmNoniso {G H : Type*} [Group G] [Group H]
    (h : ¬Nonempty (G ≃* H)) : ¬Nonempty (H ≃* G) :=
  fun ⟨e⟩ => h ⟨e.symm⟩

theorem criterionExercise11AllFourDistinct
    (t u : CriterionEx11R) (ts : t^2=1) (us : u^2=1) (ne : t≠u) :
    ¬Nonempty (InvolutiveTwist t ts ≃* InvolutiveTwist u us) := by
  have roots : ∀ a : CriterionEx11R, a^2=1 → a=1 ∨ a=3 ∨ a=5 ∨ a=7 := by decide
  rintro ⟨e⟩
  have count := Nat.card_congr (e.toEquiv.subtypeEquiv
    (p:=fun x => orderOf x=2) (q:=fun x => orderOf x=2) (fun x => by
      change orderOf x=2 ↔ orderOf (e x)=2
      rw [e.orderOf_eq]))
  obtain ⟨one,three,five,seven⟩ := criterionExercise11OrderTables
  have h1 : Nat.card {g : InvolutiveTwist (1:CriterionEx11R) (by decide) // orderOf g=2}=3 := one 2
  have h3 : Nat.card {g : InvolutiveTwist (3:CriterionEx11R) (by decide) // orderOf g=2}=5 := three 2
  have h5 : Nat.card {g : InvolutiveTwist (5:CriterionEx11R) (by decide) // orderOf g=2}=3 := five 2
  have h7 : Nat.card {g : InvolutiveTwist (7:CriterionEx11R) (by decide) // orderOf g=2}=9 := seven 2
  rcases roots t ts with rfl|rfl|rfl|rfl <;> rcases roots u us with rfl|rfl|rfl|rfl
  all_goals first
    | exact ne rfl
    | exact criterionExercise11OneAndFiveDistinct ⟨e⟩
    | exact criterionExercise11SymmNoniso criterionExercise11OneAndFiveDistinct ⟨e⟩
    | simp only [h1,h3,h5,h7] at count; omega

end Exercise11

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.AutOfCyclic
open Arche.Lessons.Homomorphisms.MapsFromCyclic

section IntegerActions

local notation "Z" => Multiplicative ℤ
private def criterionIntegerOne : Z := Multiplicative.ofAdd 1

private theorem criterionIntegerGenerator : Subgroup.zpowers criterionIntegerOne=⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  exact ⟨x.toAdd,by change Multiplicative.ofAdd (x.toAdd*1)=x; rw [mul_one]; rfl⟩

private theorem criterionIntegerGeneratorInfinite : orderOf criterionIntegerOne=0 := by
  rw [orderOf_eq_zero_iff']
  intro n pos eq
  change (n : ℤ)*1=0 at eq
  omega

def criterionIntegerNegation : MulAut Z where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev,mul_comm]

theorem criterionIntegerNegationNonidentity : criterionIntegerNegation≠1 := by
  intro h
  have he := congrArg (fun a : MulAut Z => (a criterionIntegerOne).toAdd) h
  exact (by decide : (-1 : ℤ)≠1) he

theorem criterionIntegerAutomorphismsSigns (a : MulAut Z) :
    a=1 ∨ a=criterionIntegerNegation := by
  rcases infiniteCyclicAutomorphismsAreSigns criterionIntegerOne criterionIntegerGenerator
    criterionIntegerGeneratorInfinite a with pos | neg
  · exact Or.inl (MulEquiv.ext (fun x =>
      (congrArg (fun b : Z →* Z => b x) pos).trans (zpow_one x)))
  · exact Or.inr (MulEquiv.ext (fun x =>
      (congrArg (fun b : Z →* Z => b x) neg).trans (zpow_neg_one x)))

private theorem criterionIntegerNegationOrder : orderOf criterionIntegerNegation=2 := by
  have power : criterionIntegerNegation^2=1 := by
    apply MulEquiv.ext
    intro x
    rw [pow_two]
    exact inv_inv x
  have div : orderOf criterionIntegerNegation ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr power
  exact ((Nat.dvd_prime Nat.prime_two).mp div).resolve_left
    (fun h => criterionIntegerNegationNonidentity (orderOf_eq_one_iff.mp h))

variable {H : Type*} [Group H] (x : H) (gen : Subgroup.zpowers x=⊤)

theorem criterionIntegerActionsOnlyTwoGeneratorValues (φ : H →* MulAut Z) :
    φ x=1 ∨ φ x=criterionIntegerNegation :=
  criterionIntegerAutomorphismsSigns (φ x)

noncomputable def criterionIntegerNegativeAction (available : 2 ∣ orderOf x) : H →* MulAut Z :=
  (generatorImageEquiv x gen).symm ⟨criterionIntegerNegation,
    orderOf_dvd_iff_pow_eq_one.mp (criterionIntegerNegationOrder.symm ▸ available)⟩

theorem criterionIntegerNegativeActionGenerator (available : 2 ∣ orderOf x) :
    criterionIntegerNegativeAction x gen available x=criterionIntegerNegation :=
  congrArg Subtype.val ((generatorImageEquiv x gen).apply_symm_apply _)

include gen in
theorem criterionIntegerActionsOdd (odd : ¬2∣orderOf x) (φ : H →* MulAut Z) :
    φ=1 := by
  rcases criterionIntegerActionsOnlyTwoGeneratorValues x φ with he | he
  · exact homDeterminedByGenerator x gen _ _ he
  · have power := generatorImageCondition x φ
    rw [he,← orderOf_dvd_iff_pow_eq_one,criterionIntegerNegationOrder] at power
    exact (odd power).elim

theorem criterionIntegerActionsEven (available : 2∣orderOf x) (φ : H →* MulAut Z) :
    φ=1 ∨ φ=criterionIntegerNegativeAction x gen available := by
  rcases criterionIntegerActionsOnlyTwoGeneratorValues x φ with he | he
  · exact Or.inl (homDeterminedByGenerator x gen _ _ he)
  · exact Or.inr (homDeterminedByGenerator x gen _ _
      (he.trans (criterionIntegerNegativeActionGenerator x gen available).symm))

theorem criterionIntegerNegativeGroupNonabelian (available : 2∣orderOf x) :
    ¬ ∀ a b : Z ⋊[criterionIntegerNegativeAction x gen available] H, a*b=b*a := by
  intro commutes
  let φ := criterionIntegerNegativeAction x gen available
  have a : φ x=1 := MulEquiv.ext ((semidirectAbelianByDirectProduct φ).mp commutes |>.2.2 x)
  rw [criterionIntegerNegativeActionGenerator] at a
  exact criterionIntegerNegationNonidentity a

theorem criterionIntegerInfiniteActions (φ : Z →* MulAut Z) :
    φ=1 ∨ φ=criterionIntegerNegativeAction criterionIntegerOne criterionIntegerGenerator
      (criterionIntegerGeneratorInfinite.symm ▸ dvd_zero 2) :=
  criterionIntegerActionsEven criterionIntegerOne criterionIntegerGenerator _ φ

private theorem criterionResidueGenerator (n : ℕ) :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n))=⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective x.toAdd
  refine ⟨k,Multiplicative.toAdd.injective ?_⟩
  change k • (1 : ZMod n)=x.toAdd
  rw [zsmul_one,hk]

private theorem criterionResidueOrder (n : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n))=n := ZMod.addOrderOf_one n

private theorem criterionResidueOrderEven (n : ℕ) (even : Even n) :
    2∣orderOf (Multiplicative.ofAdd (1 : ZMod n)) := by
  rw [criterionResidueOrder]
  exact even_iff_two_dvd.mp even

theorem criterionIntegerFiniteActionsOdd (n : ℕ) (odd : Odd n) (φ : SemiNamedC n →* MulAut Z) :
    φ=1 :=
  criterionIntegerActionsOdd _ (criterionResidueGenerator n)
    (fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (criterionResidueOrder n ▸ h))) φ

theorem criterionIntegerFiniteActionsEven (n : ℕ) (even : Even n) (φ : SemiNamedC n →* MulAut Z) :
    φ=1 ∨ φ=criterionIntegerNegativeAction (Multiplicative.ofAdd (1 : ZMod n))
      (criterionResidueGenerator n) (criterionResidueOrderEven n even) :=
  criterionIntegerActionsEven _ (criterionResidueGenerator n) _ φ

def criterionIntegerTrivialActionProduct (H : Type*) [Group H] :
    (Z ⋊[(1 : H →* MulAut Z)] H) ≃* (Z × H) :=
  semidirectAsDirectProduct _ (fun _ _ => rfl)

theorem criterionIntegerOrderTwoActionIsReflection :
    criterionIntegerNegativeAction (Multiplicative.ofAdd (1 : ZMod 2))
      (criterionResidueGenerator 2) (criterionResidueOrderEven 2 (by decide))=semiNamedReflection ℤ := by
  apply homDeterminedByGenerator _ (criterionResidueGenerator 2)
  rw [criterionIntegerNegativeActionGenerator]
  apply MulEquiv.ext
  intro x
  change -(x.toAdd) = (-1 : ℤ)^((1 : ZMod 2).val)*x.toAdd
  rw [show (1 : ZMod 2).val=1 by decide,pow_one,neg_one_mul]

end IntegerActions

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise12Lattice

private abbrev CriterionEx12LatticeV := ℤ × ℤ
private abbrev CriterionEx12LatticeBase := Multiplicative CriterionEx12LatticeV
private abbrev CriterionEx12LatticeC2 := SemiNamedC 2

def criterionExercise12Lift (A : CriterionEx12LatticeV ≃+ CriterionEx12LatticeV) : MulAut CriterionEx12LatticeBase where
  toEquiv := A.toEquiv
  map_mul' := A.map_add

def criterionExercise12Action (A : CriterionEx12LatticeV ≃+ CriterionEx12LatticeV) (square : ∀ v, A (A v)=v) : CriterionEx12LatticeC2 →* MulAut CriterionEx12LatticeBase :=
  semiNamedCyclicPowers 2 (criterionExercise12Lift A) (MulEquiv.ext fun v => square v)

abbrev CriterionExercise12Group (A : CriterionEx12LatticeV ≃+ CriterionEx12LatticeV) (square : ∀ v, A (A v)=v) :=
  CriterionEx12LatticeBase ⋊[criterionExercise12Action A square] CriterionEx12LatticeC2

private theorem criterionExercise12C2Cases (j : CriterionEx12LatticeC2) : j=1 ∨ j=semiNamedGen 2 :=
  (by decide : ∀ j : CriterionEx12LatticeC2, j=1 ∨ j=semiNamedGen 2) j

private theorem criterionExercise12C2Sq : (semiNamedGen 2 : CriterionEx12LatticeC2)^2=1 := by decide
private theorem criterionExercise12C2Ne : (semiNamedGen 2 : CriterionEx12LatticeC2)≠1 := by decide
private theorem criterionExercise12C2Val : (semiNamedGen 2).toAdd.val=1 := by decide

private theorem criterionExercise12ActionGenerator (A : CriterionEx12LatticeV ≃+ CriterionEx12LatticeV) (square : ∀ v, A (A v)=v) :
    criterionExercise12Action A square (semiNamedGen 2) = criterionExercise12Lift A := by
  rw [criterionExercise12Action, semiNamedCyclicPowers_apply, criterionExercise12C2Val,pow_one]

variable (A : CriterionEx12LatticeV ≃+ CriterionEx12LatticeV) (square : ∀ v, A (A v)=v)

abbrev criterionExercise12Point (v : CriterionEx12LatticeV) : CriterionExercise12Group A square :=
  ⟨Multiplicative.ofAdd v,semiNamedGen 2⟩

private abbrev criterionExercise12Translation (v : CriterionEx12LatticeV) : CriterionExercise12Group A square :=
  ⟨Multiplicative.ofAdd v,1⟩

theorem criterionExercise12Involutions (x : CriterionExercise12Group A square) :
    orderOf x=2 ↔ ∃ v : CriterionEx12LatticeV, v+A v=0 ∧ x=criterionExercise12Point A square v := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have translations (v : CriterionEx12LatticeV) :
      (criterionExercise12Translation A square v)^2=1 ↔ v=0 := by
    constructor
    · intro h
      rw [pow_two] at h
      have h := congrArg (fun x : CriterionExercise12Group A square => x.left.toAdd) h
      change v + (criterionExercise12Action A square 1 (Multiplicative.ofAdd v)).toAdd=0 at h
      rw [map_one] at h
      exact add_eq_zero_iff_eq_neg.mp h |> fun hv => by
        apply Prod.ext
        · have e := congrArg Prod.fst hv
          change v.1 = -v.1 at e
          change v.1 = 0
          omega
        · have e := congrArg Prod.snd hv
          change v.2 = -v.2 at e
          change v.2 = 0
          omega
    · rintro rfl
      rfl
  have outsider (v : CriterionEx12LatticeV) : (criterionExercise12Point A square v)^2=1 ↔ v+A v=0 := by
    have e : (criterionExercise12Point A square v)^2 =
        criterionExercise12Translation A square (v+A v) := by
      rw [pow_two]
      exact SemidirectProduct.ext
        (by change Multiplicative.ofAdd (v +
          (criterionExercise12Action A square (semiNamedGen 2) (Multiplicative.ofAdd v)).toAdd)
          = Multiplicative.ofAdd (v+A v)
            rw [criterionExercise12ActionGenerator]
            rfl) (by rw [← pow_two]; exact criterionExercise12C2Sq)
    rw [e]
    constructor
    · exact congrArg (fun x : CriterionExercise12Group A square => x.left.toAdd)
    · rintro h
      rw [h]
      rfl
  have right (v : CriterionEx12LatticeV) : criterionExercise12Point A square v ≠ 1 :=
    fun h => criterionExercise12C2Ne
      (congrArg (fun x : CriterionExercise12Group A square => x.right) h)
  obtain ⟨v,j⟩ := x
  rcases criterionExercise12C2Cases j with rfl|rfl
  · rw [orderOf_eq_prime_iff]
    constructor
    · rintro ⟨h,ne⟩
      change (criterionExercise12Translation A square v.toAdd)^2=1 at h
      exact (ne (SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd ((translations v.toAdd).mp h)) rfl)).elim
    · rintro ⟨a,_,he⟩
      exact (criterionExercise12C2Ne
        (congrArg (fun x : CriterionExercise12Group A square => x.right) he).symm).elim
  · rw [orderOf_eq_prime_iff]
    exact ⟨fun h => ⟨v.toAdd,(outsider v.toAdd).mp h.1,rfl⟩, fun ⟨a,ha,he⟩ =>
      he.symm ▸ ⟨(outsider a).mpr ha, right a⟩⟩

private theorem criterionExercise12TranslationConjugation (m v : CriterionEx12LatticeV) :
    criterionExercise12Translation A square m * criterionExercise12Point A square v *
        (criterionExercise12Translation A square m)⁻¹ =
      criterionExercise12Point A square (v+(m-A m)) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (m +
      (criterionExercise12Action A square 1 (Multiplicative.ofAdd v)).toAdd)
      = Multiplicative.ofAdd (v+(m-A m) +
        (criterionExercise12Action A square (semiNamedGen 2) (Multiplicative.ofAdd m)).toAdd)
    rw [map_one, criterionExercise12ActionGenerator]
    apply congrArg Multiplicative.ofAdd
    change m+v=v+(m-A m)+A m
    abel
  · change 1*semiNamedGen 2=semiNamedGen 2*1
    rw [one_mul,mul_one]

private theorem criterionExercise12ComplementConjugation (v : CriterionEx12LatticeV) :
    criterionExercise12Point A square 0 * criterionExercise12Point A square v *
        (criterionExercise12Point A square 0)⁻¹ =
      criterionExercise12Point A square (A v) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (0 +
      (criterionExercise12Action A square (semiNamedGen 2) (Multiplicative.ofAdd v)).toAdd) =
      Multiplicative.ofAdd (A v +
        (criterionExercise12Action A square (semiNamedGen 2) (Multiplicative.ofAdd 0)).toAdd)
    rw [criterionExercise12ActionGenerator]
    change Multiplicative.ofAdd (0+A v)=Multiplicative.ofAdd (A v+A 0)
    rw [map_zero,add_zero,zero_add]
  · rfl

/-- All conjugates of an involution are exactly its translates by the image of I - A. -/
theorem criterionExercise12ConjugationLattice (v w : CriterionEx12LatticeV) (hv : v+A v=0) :
    IsConj (criterionExercise12Point A square v) (criterionExercise12Point A square w) ↔
      ∃ m : CriterionEx12LatticeV, w=v+(m-A m) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨⟨m,j⟩,h⟩
    rcases criterionExercise12C2Cases j with rfl|rfl
    · change criterionExercise12Translation A square m.toAdd * criterionExercise12Point A square v *
        (criterionExercise12Translation A square m.toAdd)⁻¹ = _ at h
      rw [criterionExercise12TranslationConjugation] at h
      exact ⟨m.toAdd,(congrArg (fun x : CriterionExercise12Group A square => x.left.toAdd) h).symm⟩
    · have factor : (⟨m,semiNamedGen 2⟩ : CriterionExercise12Group A square) =
          criterionExercise12Translation A square m.toAdd * criterionExercise12Point A square 0 := by
        apply SemidirectProduct.ext
        · change m = m * criterionExercise12Action A square 1 1
          simp
        · exact (one_mul _).symm
      rw [factor] at h
      rw [show (criterionExercise12Translation A square m.toAdd * criterionExercise12Point A square 0) *
          criterionExercise12Point A square v *
          (criterionExercise12Translation A square m.toAdd * criterionExercise12Point A square 0)⁻¹ =
          criterionExercise12Translation A square m.toAdd *
            (criterionExercise12Point A square 0 * criterionExercise12Point A square v *
              (criterionExercise12Point A square 0)⁻¹) *
            (criterionExercise12Translation A square m.toAdd)⁻¹ by group,
        criterionExercise12ComplementConjugation, criterionExercise12TranslationConjugation] at h
      refine ⟨m.toAdd-v, ?_⟩
      have he := (congrArg (fun x : CriterionExercise12Group A square => x.left.toAdd) h).symm
      change w=A v+(m.toAdd-A m.toAdd) at he
      have av : A v = -v := add_left_cancel (hv.trans (add_neg_cancel v).symm)
      rw [he, map_sub, av]
      abel
  · rintro ⟨m,rfl⟩
    exact ⟨criterionExercise12Translation A square m,criterionExercise12TranslationConjugation A square m v⟩

end Exercise12Lattice

end

section

section Exercise12LatticeCounts

private abbrev CriterionEx12CountsV := ℤ × ℤ

def criterionExercise12Diag : CriterionEx12CountsV ≃+ CriterionEx12CountsV where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv _ := Prod.ext rfl (neg_neg _)
  right_inv _ := Prod.ext rfl (neg_neg _)
  map_add' _ _ := Prod.ext rfl (neg_add _ _)

def criterionExercise12Swap : CriterionEx12CountsV ≃+ CriterionEx12CountsV where
  toFun p := (p.2,p.1)
  invFun p := (p.2,p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def criterionExercise12Neg : CriterionEx12CountsV ≃+ CriterionEx12CountsV where
  toFun p := (-p.1,-p.2)
  invFun p := (-p.1,-p.2)
  left_inv _ := Prod.ext (neg_neg _) (neg_neg _)
  right_inv _ := Prod.ext (neg_neg _) (neg_neg _)
  map_add' _ _ := Prod.ext (neg_add _ _) (neg_add _ _)

private theorem criterionExercise12DiagSq (x : CriterionEx12CountsV) :
    criterionExercise12Diag (criterionExercise12Diag x)=x :=
  Prod.ext rfl (neg_neg _)
private theorem criterionExercise12SwapSq (x : CriterionEx12CountsV) :
    criterionExercise12Swap (criterionExercise12Swap x)=x := rfl
private theorem criterionExercise12NegSq (x : CriterionEx12CountsV) :
    criterionExercise12Neg (criterionExercise12Neg x)=x :=
  Prod.ext (neg_neg _) (neg_neg _)

private abbrev CriterionEx12Diag := CriterionExercise12Group criterionExercise12Diag criterionExercise12DiagSq
private abbrev CriterionEx12Swap := CriterionExercise12Group criterionExercise12Swap criterionExercise12SwapSq
private abbrev CriterionEx12Neg := CriterionExercise12Group criterionExercise12Neg criterionExercise12NegSq

abbrev criterionExercise12InvolutionClasses (G : Type*) [Group G] :=
  {c : ConjClasses G // ∃ g : G, orderOf g=2 ∧ ConjClasses.mk g=c}

private noncomputable def criterionExercise12RepEquiv
    (A : CriterionEx12CountsV ≃+ CriterionEx12CountsV) (square : ∀ v, A (A v)=v) {I : Type*} (rep : I → CriterionEx12CountsV)
    (ker : ∀ i, rep i + A (rep i)=0)
    (separate : ∀ i j, (∃ m, rep j=rep i+(m-A m)) → i=j)
    (cover : ∀ v, v+A v=0 → ∃ i m, v=rep i+(m-A m)) :
    I ≃ criterionExercise12InvolutionClasses (CriterionExercise12Group A square) := by
  let f (i : I) : criterionExercise12InvolutionClasses (CriterionExercise12Group A square) :=
    ⟨ConjClasses.mk (criterionExercise12Point A square (rep i)),⟨_,(criterionExercise12Involutions A
      square _).mpr ⟨rep i,ker i,rfl⟩,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply separate i j
    apply (criterionExercise12ConjugationLattice A square _ _ (ker i)).mp
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg (fun c : criterionExercise12InvolutionClasses (CriterionExercise12Group A square) =>
      (c : ConjClasses (CriterionExercise12Group A square))) h)
  · rintro ⟨c, g, hg, rfl⟩
    obtain ⟨v,hv,rfl⟩ := (criterionExercise12Involutions A square g).mp hg
    obtain ⟨i,m,hm⟩ := cover v hv
    refine ⟨i,Subtype.ext ?_⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr <|
      (criterionExercise12ConjugationLattice A square _ _ (ker i)).mpr ⟨m,hm⟩

private def criterionExercise12Parity (x : ℤ) : Fin 2 := ⟨(x%2).toNat,by omega⟩
private theorem criterionExercise12ParityRep (x : ℤ) :
    x = (criterionExercise12Parity x).val+2*(x/2) := by
  change x = ((x % 2).toNat : ℤ)+2*(x/2)
  have h := Int.emod_add_mul_ediv x 2
  omega

private noncomputable def criterionExercise12DiagReps :
    Fin 2 ≃ criterionExercise12InvolutionClasses CriterionEx12Diag := by
  let rep (i : Fin 2) : CriterionEx12CountsV := (0, i.val)
  apply criterionExercise12RepEquiv criterionExercise12Diag criterionExercise12DiagSq rep
  · intro i
    exact Prod.ext rfl (add_neg_cancel _)
  · intro i j
    rintro ⟨m,he⟩
    have e := congrArg Prod.snd he
    change (j.val : ℤ)=i.val+(m.2-(-m.2)) at e
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · rintro ⟨x,y⟩ h
    have z := congrArg Prod.fst h
    change x+x=0 at z
    have hx : x=0 := by omega
    refine ⟨criterionExercise12Parity y,(0,y/2),Prod.ext hx ?_⟩
    change y=(criterionExercise12Parity y).val+(y/2-(-(y/2)))
    have hy := criterionExercise12ParityRep y
    omega


private noncomputable def criterionExercise12SwapReps :
    Unit ≃ criterionExercise12InvolutionClasses CriterionEx12Swap := by
  apply criterionExercise12RepEquiv criterionExercise12Swap criterionExercise12SwapSq
    (fun _ : Unit => ((0,0) : CriterionEx12CountsV))
  · intro i
    rfl
  · intro i j _
    exact Subsingleton.elim i j
  · rintro ⟨x,y⟩ h
    have z := congrArg Prod.fst h
    change x+y=0 at z
    exact ⟨(),(x,0),Prod.ext (by change x=0+(x-0); omega)
      (by change y=0+(0-x); omega)⟩

private noncomputable def criterionExercise12NegReps :
    Fin 2 × Fin 2 ≃ criterionExercise12InvolutionClasses CriterionEx12Neg := by
  let rep (i : Fin 2 × Fin 2) : CriterionEx12CountsV := (i.1.val,i.2.val)
  apply criterionExercise12RepEquiv criterionExercise12Neg criterionExercise12NegSq rep
  · intro i
    exact Prod.ext (add_neg_cancel _) (add_neg_cancel _)
  · intro i j
    rintro ⟨m,he⟩
    have p := congrArg Prod.fst he
    have q := congrArg Prod.snd he
    change (j.1.val : ℤ)=i.1.val+(m.1-(-m.1)) at p
    change (j.2.val : ℤ)=i.2.val+(m.2-(-m.2)) at q
    apply Prod.ext <;> apply Fin.ext
    · have h := i.1.isLt
      have h' := j.1.isLt
      omega
    · have h := i.2.isLt
      have h' := j.2.isLt
      omega
  · rintro ⟨x,y⟩ _
    refine ⟨(criterionExercise12Parity x,criterionExercise12Parity y),(x/2,y/2),Prod.ext ?_ ?_⟩
    · change x=(criterionExercise12Parity x).val+(x/2-(-(x/2)))
      have hx := criterionExercise12ParityRep x
      omega
    · change y=(criterionExercise12Parity y).val+(y/2-(-(y/2)))
      have hy := criterionExercise12ParityRep y
      omega

theorem criterionExercise12IntegerMatrixCounts :
    Nat.card (criterionExercise12InvolutionClasses CriterionEx12Diag)=2 ∧
    Nat.card (criterionExercise12InvolutionClasses CriterionEx12Swap)=1 ∧
    Nat.card (criterionExercise12InvolutionClasses CriterionEx12Neg)=4 := by
  rw [← Nat.card_congr criterionExercise12DiagReps, ← Nat.card_congr criterionExercise12SwapReps,
    ← Nat.card_congr criterionExercise12NegReps]
  simp

private def criterionExercise12MapConjClasses {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    ConjClasses G ≃ ConjClasses K where
  toFun := Quotient.map e (fun _ _ h => e.toMonoidHom.map_isConj h)
  invFun := Quotient.map e.symm (fun _ _ h => e.symm.toMonoidHom.map_isConj h)
  left_inv c := Quotient.inductionOn c (fun x => congrArg ConjClasses.mk (e.symm_apply_apply x))
  right_inv c := Quotient.inductionOn c (fun x => congrArg ConjClasses.mk (e.apply_symm_apply x))

private theorem criterionExercise12InvolutionClassesInvariant {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) :
    Nat.card (criterionExercise12InvolutionClasses G)=Nat.card (criterionExercise12InvolutionClasses K) := by
  apply Nat.card_congr
  exact (criterionExercise12MapConjClasses e).subtypeEquiv
    (fun c => ⟨fun ⟨g,hg,hc⟩ => ⟨e g,(e.orderOf_eq g).trans hg,
        congrArg (criterionExercise12MapConjClasses e) hc⟩,
      fun ⟨k,hk,hc⟩ => ⟨e.symm k,(e.symm.orderOf_eq k).trans hk,
        (criterionExercise12MapConjClasses e).injective
          (show ConjClasses.mk (e (e.symm k)) = _ by rwa [e.apply_symm_apply])⟩⟩)

theorem criterionExercise12IntegerMatrixDistinctions :
    ¬Nonempty (CriterionEx12Diag ≃* CriterionEx12Swap) ∧ ¬Nonempty (CriterionEx12Diag ≃* CriterionEx12Neg) ∧ ¬Nonempty (CriterionEx12Swap ≃* CriterionEx12Neg) := by
  obtain ⟨a,b,c⟩ := criterionExercise12IntegerMatrixCounts
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨e⟩ <;>
    have h := criterionExercise12InvolutionClassesInvariant e <;> omega

end Exercise12LatticeCounts

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise17

variable {N H : Type*} [Group N] [Group H]

abbrev CriterionExercise17Hol (N : Type*) [Group N] :=
  N ⋊[MonoidHom.id (MulAut N)] MulAut N

/-- Part (a) preserves the first coordinate and applies the action to the second. -/
def criterionExercise17HolMap (φ : H →* MulAut N) :
    (N ⋊[φ] H) →* CriterionExercise17Hol N where
  toFun x := ⟨x.left,φ x.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one φ)
  map_mul' x y := SemidirectProduct.ext rfl (map_mul φ x.right y.right)

theorem criterionExercise17HolKernel (φ : H →* MulAut N) :
    (criterionExercise17HolMap φ).ker =
      φ.ker.map (SemidirectProduct.inr (φ := φ)) := by
  ext x
  constructor
  · intro hx
    have hl := congrArg (fun z : CriterionExercise17Hol N => z.left) (MonoidHom.mem_ker.mp hx)
    have hr := congrArg (fun z : CriterionExercise17Hol N => z.right) (MonoidHom.mem_ker.mp hx)
    exact ⟨x.right,hr,SemidirectProduct.ext hl.symm rfl⟩
  · rintro ⟨h,hh,rfl⟩
    exact MonoidHom.mem_ker.mpr (SemidirectProduct.ext rfl hh)

theorem criterionExercise17HolImage (φ : H →* MulAut N) :
    (criterionExercise17HolMap φ).range =
      φ.range.comap (SemidirectProduct.rightHom : CriterionExercise17Hol N →* MulAut N) := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.right,rfl⟩
  · rintro ⟨h,hh⟩
    exact ⟨⟨x.left,h⟩,SemidirectProduct.ext rfl hh⟩

noncomputable def criterionExercise17ImageAsSemidirect (φ : H →* MulAut N) :
    (N ⋊[φ.range.subtype] φ.range) ≃* (criterionExercise17HolMap φ).range :=
  { toFun := fun x => ⟨⟨x.left,x.right.val⟩, by
      rw [criterionExercise17HolImage]
      exact x.right.property⟩
    invFun := fun x => ⟨x.val.left,⟨x.val.right,by
      have h := congrArg (fun K : Subgroup (CriterionExercise17Hol N) => x.val ∈ K)
        (criterionExercise17HolImage φ)
      exact h.mp x.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

theorem criterionExercise17ImageContainsBase (φ : H →* MulAut N) :
    (SemidirectProduct.inl : N →* CriterionExercise17Hol N).range ≤
      (criterionExercise17HolMap φ).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x,1⟩,SemidirectProduct.ext rfl (map_one φ)⟩

noncomputable def criterionExercise17FaithfulOntoImage (φ : H →* MulAut N)
    (injective : Function.Injective φ) : (N ⋊[φ] H) ≃* (criterionExercise17HolMap φ).range :=
  MulEquiv.ofBijective (criterionExercise17HolMap φ).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (fun _ _ h =>
      SemidirectProduct.ext (congrArg (fun z : CriterionExercise17Hol N => z.left) h)
        (injective (congrArg (fun z : CriterionExercise17Hol N => z.right) h))), MonoidHom.rangeRestrict_surjective _⟩

noncomputable def criterionExercise17SameFaithfulImage
    (φ ψ : H →* MulAut N) (f : Function.Injective φ) (g : Function.Injective ψ)
    (same : φ.range=ψ.range) : (N ⋊[φ] H) ≃* (N ⋊[ψ] H) :=
  (criterionExercise17FaithfulOntoImage φ f).trans <|
    (MulEquiv.subgroupCongr (by rw [criterionExercise17HolImage, criterionExercise17HolImage, same])).trans
    (criterionExercise17FaithfulOntoImage ψ g).symm

end Exercise17

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

section Exercise17Witness

private abbrev CriterionEx17C2 := SemiNamedC 2

def criterionExerciseC2ConjugationPower {N : Type*} [Group N] (w : N)
    (period : (MulAut.conj w)^2=1) : CriterionEx17C2 →* MulAut N :=
  semiNamedCyclicPowers 2 (MulAut.conj w) period

private theorem criterionExerciseC2GeneratorVal : (semiNamedGen 2).toAdd.val=1 := by decide

theorem criterionExerciseC2ConjugationPowerGenerator {N : Type*} [Group N]
    (w : N) (period : (MulAut.conj w)^2=1) :
    criterionExerciseC2ConjugationPower w period (semiNamedGen 2) = MulAut.conj w := by
  rw [criterionExerciseC2ConjugationPower, semiNamedCyclicPowers_apply,
    criterionExerciseC2GeneratorVal, pow_one]

theorem criterionExerciseC2ConjugationFaithful {N : Type*} [Group N] (w : N)
    (period : (MulAut.conj w)^2=1) (nontrivial : MulAut.conj w ≠ 1) :
    Function.Injective (criterionExerciseC2ConjugationPower w period) := by
  intro x y he
  have two : ∀ a : CriterionEx17C2, a=1 ∨ a=semiNamedGen 2 := by decide
  rcases two x with rfl|rfl <;> rcases two y with rfl|rfl
  · rfl
  · rw [map_one, criterionExerciseC2ConjugationPowerGenerator] at he
    exact (nontrivial he.symm).elim
  · rw [map_one, criterionExerciseC2ConjugationPowerGenerator] at he
    exact (nontrivial he).elim
  · rfl

theorem criterionExerciseConjugationPeriod {N : Type*} [Group N] (w : N) (sq : w^2=1) :
    (MulAut.conj w)^2=1 := by rw [← map_pow, sq, map_one]

def criterionExerciseC2InnerLift {N : Type*} [Group N] (w : N) (sq : w^2=1) : CriterionEx17C2 →* N :=
  semiNamedCyclicPowers 2 w sq

theorem criterionExerciseC2InnerLiftActs {N : Type*} [Group N] (w : N) (sq : w^2=1)
    (h : CriterionEx17C2) (n : N) :
    criterionExerciseC2ConjugationPower w (criterionExerciseConjugationPeriod w sq) h n =
      criterionExerciseC2InnerLift w sq h * n * (criterionExerciseC2InnerLift w sq h)⁻¹ := by
  change ((MulAut.conj w)^h.toAdd.val) n =
    w^h.toAdd.val * n * (w^h.toAdd.val)⁻¹
  rw [← map_pow, MulAut.conj_apply]

private abbrev CriterionEx17S3 := AutomorphismsS3
private def criterionExercise17Tau : CriterionEx17S3 := Equiv.swap 0 1
private theorem criterionExercise17TauSq : criterionExercise17Tau^2=1 := by decide
private def criterionExercise17InnerAction : CriterionEx17C2 →* MulAut CriterionEx17S3 :=
  criterionExerciseC2ConjugationPower criterionExercise17Tau
    (criterionExerciseConjugationPeriod _ criterionExercise17TauSq)

private theorem criterionExercise17InnerFaithful : Function.Injective criterionExercise17InnerAction := by
  apply criterionExerciseC2ConjugationFaithful
  intro h
  have he := congrArg (fun a : MulAut CriterionEx17S3 => a (Equiv.swap 1 2)) h
  exact (by decide : criterionExercise17Tau * Equiv.swap 1 2 * criterionExercise17Tau⁻¹ ≠
    (Equiv.swap 1 2 : CriterionEx17S3)) he

/-- Part (c) realizes the trivial-action product through the image of the faithful inner action. -/
theorem criterionExercise17ConverseFails :
    let φ : CriterionEx17C2 →* MulAut CriterionEx17S3 := 1
    ¬Function.Injective φ ∧
      ∃ U : Subgroup (CriterionExercise17Hol CriterionEx17S3),
        (SemidirectProduct.inl : CriterionEx17S3 →* CriterionExercise17Hol CriterionEx17S3).range ≤ U ∧
        Nonempty ((CriterionEx17S3 ⋊[φ] CriterionEx17C2) ≃* U) := by
  let φ : CriterionEx17C2 →* MulAut CriterionEx17S3 := 1
  constructor
  · intro inj
    have eq : φ (semiNamedGen 2)=φ 1 := rfl
    exact (by decide : (semiNamedGen 2 : CriterionEx17C2)≠1) (inj eq)
  · let U := (criterionExercise17HolMap criterionExercise17InnerAction).range
    let shear := criterionInnerByUniversalProperty criterionExercise17InnerAction
      (criterionExerciseC2InnerLift criterionExercise17Tau criterionExercise17TauSq)
      (criterionExerciseC2InnerLiftActs _ _)
    refine ⟨U, criterionExercise17ImageContainsBase _, ⟨?_⟩⟩
    exact (semidirectAsDirectProduct φ (fun _ _ => rfl)).trans <|
      shear.symm.trans (criterionExercise17FaithfulOntoImage _ criterionExercise17InnerFaithful)

end Exercise17Witness

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Cosets.CentreAndCentralisers

section Exercise13

private abbrev CriterionEx13C2 := SemiNamedC 2

private theorem criterionExercise13CentSize {N : Type*} [Group N] (α : MulAut N) (x : N) :
    Nat.card {y : N // y*x=x*y} = Nat.card {y : N // y*α x=α x*y} := by
  apply Nat.card_congr
  exact α.toEquiv.subtypeEquiv (fun y => by
    change y*x=x*y ↔ α y*α x=α x*α y
    rw [← map_mul, ← map_mul, α.injective.eq_iff])

private theorem criterionExercise13CentralizersDiffer {N : Type*} [Group N]
    (x y : N) (xSq : x^2=1) (ySq : y^2=1) (centre : Subgroup.center N=⊥)
    (card : Nat.card {z : N // z*x=x*z} ≠ Nat.card {z : N // z*y=y*z}) :
    ¬equivalentActions (criterionExerciseC2ConjugationPower x (criterionExerciseConjugationPeriod x xSq))
      (criterionExerciseC2ConjugationPower y (criterionExerciseConjugationPeriod y ySq)) := by
  rintro ⟨α,β,equiv⟩
  let c := semiNamedGen 2
  have hc : β c=c := by
    have parts : ∀ a : CriterionEx13C2, a=1 ∨ a=c := by decide
    rcases parts (β c) with one|c
    · have h : β (semiNamedGen 2)=β 1 := one.trans (map_one β).symm
      exact ((by decide : (semiNamedGen 2 : CriterionEx13C2)≠1) (β.injective h)).elim
    · exact c
  have inn : MulAut.conj (α x) = MulAut.conj y := by
    apply MulEquiv.ext
    intro m
    obtain ⟨n,rfl⟩ := α.surjective m
    have he := equiv c n
    rw [hc, criterionExerciseC2ConjugationPowerGenerator,
      criterionExerciseC2ConjugationPowerGenerator] at he
    simpa only [MulAut.conj_apply, map_mul, map_inv] using he
  have injective : Function.Injective (MulAut.conj : N →* MulAut N) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    have hc : w ∈ Subgroup.center N := by
      apply Subgroup.mem_center_iff.mpr
      intro z
      exact ((mul_inv_eq_iff_eq_mul).mp (congrArg (fun a : MulAut N => a z)
        (MonoidHom.mem_ker.mp hw))).symm
    rwa [centre] at hc
  exact card (injective inn ▸ criterionExercise13CentSize α x)

private abbrev CriterionEx13S4 := Equiv.Perm (Fin 4)
private def criterionExercise13Sigma : CriterionEx13S4 := Equiv.swap 0 1
private def criterionExercise13Rho : CriterionEx13S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private theorem criterionExercise13SigmaSq : criterionExercise13Sigma^2=1 := by decide
private theorem criterionExercise13RhoSq : criterionExercise13Rho^2=1 := by decide

private def criterionExercise13Phi : CriterionEx13C2 →* MulAut CriterionEx13S4 :=
  criterionExerciseC2ConjugationPower _ (criterionExerciseConjugationPeriod _ criterionExercise13SigmaSq)
private def criterionExercise13Psi : CriterionEx13C2 →* MulAut CriterionEx13S4 :=
  criterionExerciseC2ConjugationPower _ (criterionExerciseConjugationPeriod _ criterionExercise13RhoSq)

private theorem criterionExercise13S4Centre : Subgroup.center CriterionEx13S4=⊥ := by
  apply SetLike.coe_injective
  exact centreEx01S4Centre.2.2

private theorem criterionExercise13S4ConjInjective :
    Function.Injective (MulAut.conj : CriterionEx13S4 →* MulAut CriterionEx13S4) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  exact (conjugationKernel CriterionEx13S4).trans criterionExercise13S4Centre

theorem criterionExercise13Centralizers :
    Nat.card {z : CriterionEx13S4 // z*criterionExercise13Sigma=criterionExercise13Sigma*z}=4 ∧
    Nat.card {z : CriterionEx13S4 // z*criterionExercise13Rho=criterionExercise13Rho*z}=8 := by
  have count (x : CriterionEx13S4) :
      Nat.card {z : CriterionEx13S4 // z*x=x*z}=(Finset.univ.filter fun z : CriterionEx13S4 => z*x=x*z).card := by
    let i : {z : CriterionEx13S4 // z*x=x*z} ≃ (Finset.univ.filter fun z : CriterionEx13S4 => z*x=x*z) :=
      Equiv.subtypeEquivProp (funext fun z => propext (by simp))
    exact (Nat.card_congr i).trans (Nat.card_eq_finsetCard _)
  simp only [count]
  decide

/-- The two S4 inner actions are faithful, give direct products by shearing, and differ by
the centralizer order of their respective involution. -/
theorem criterionExercise13FaithfulCounterexample :
    Function.Injective criterionExercise13Phi ∧ Function.Injective criterionExercise13Psi ∧
    Nonempty ((CriterionEx13S4 ⋊[criterionExercise13Phi] CriterionEx13C2) ≃* CriterionEx13S4 × CriterionEx13C2) ∧
    Nonempty ((CriterionEx13S4 ⋊[criterionExercise13Psi] CriterionEx13C2) ≃* CriterionEx13S4 × CriterionEx13C2) ∧
    ¬equivalentActions criterionExercise13Phi criterionExercise13Psi := by
  have nontrivial (w : CriterionEx13S4) (ne : w ≠ 1) : MulAut.conj w ≠ 1 := fun h =>
    ne (criterionExercise13S4ConjInjective (h.trans (map_one MulAut.conj).symm))
  refine ⟨criterionExerciseC2ConjugationFaithful _ _ (nontrivial _ (by decide)),
    criterionExerciseC2ConjugationFaithful _ _ (nontrivial _ (by decide)), ?_, ?_, ?_⟩
  · exact ⟨criterionInnerByUniversalProperty criterionExercise13Phi
      (criterionExerciseC2InnerLift _ criterionExercise13SigmaSq)
      (criterionExerciseC2InnerLiftActs _ _)⟩
  · exact ⟨criterionInnerByUniversalProperty criterionExercise13Psi
      (criterionExerciseC2InnerLift _ criterionExercise13RhoSq)
      (criterionExerciseC2InnerLiftActs _ _)⟩
  · apply criterionExercise13CentralizersDiffer _ _ criterionExercise13SigmaSq
      criterionExercise13RhoSq criterionExercise13S4Centre
    rw [criterionExercise13Centralizers.1, criterionExercise13Centralizers.2]
    decide

end Exercise13

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise14

private abbrev CriterionEx14H := SemiNamedC 4 × SemiNamedC 2
private abbrev CriterionEx14N := SemiNamedC 3
private def criterionExercise14U : CriterionEx14H := (semiNamedGen 4,1)
private def criterionExercise14V : CriterionEx14H := (1,semiNamedGen 2)
private def criterionExercise14Neg : MulAut CriterionEx14N := semiNamedScalarAction (ZMod 3) (-1)

private theorem criterionExercise14DeterminedByGenerators {K : Type*} [Group K]
    (f g : CriterionEx14H →* K) (u : f criterionExercise14U=g criterionExercise14U)
    (v : f criterionExercise14V=g criterionExercise14V) : f=g := by
  apply MonoidHom.ext
  rintro ⟨a,b⟩
  have ha : (criterionExercise14U^(a.toAdd.val) * criterionExercise14V^(b.toAdd.val)) = (a,b) :=
    (by decide : ∀ a : SemiNamedC 4, ∀ b : SemiNamedC 2,
      criterionExercise14U^(a.toAdd.val) * criterionExercise14V^(b.toAdd.val)=(a,b)) a b
  rw [← ha,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,u,v]

private theorem criterionExercise14AutC3 (f : MulAut CriterionEx14N) :
    f=1 ∨ f=criterionExercise14Neg := by
  let e := ZMod.AddAutEquivUnits 3
  let x := (e f.toAdditive).toMul
  have cases : x=1 ∨ x=(-1 : (ZMod 3)ˣ) :=
    (by decide : ∀ x : (ZMod 3)ˣ, x=1 ∨ x=-1) x
  have h (z : ZMod 3) : (f (Multiplicative.ofAdd z)).toAdd=(x : ZMod 3)*z := by
    exact (congrArg (fun a : AddAut (ZMod 3) => a z) (e.symm_apply_apply f.toAdditive)).symm
  rcases cases with hp|hn
  · left
    apply MulEquiv.ext
    intro z
    apply Multiplicative.toAdd.injective
    change (f (Multiplicative.ofAdd z.toAdd)).toAdd=z.toAdd
    rw [h,hp,Units.val_one,one_mul]
  · right
    apply MulEquiv.ext
    intro z
    apply Multiplicative.toAdd.injective
    change (f (Multiplicative.ofAdd z.toAdd)).toAdd =
      ((-1 : (ZMod 3)ˣ) : ZMod 3)*z.toAdd
    rw [h,hn]

private def criterionExercise14Shear : MulAut CriterionEx14H where
  toFun p := (p.1,Multiplicative.ofAdd (p.2.toAdd + ZMod.cast p.1.toAdd))
  invFun p := (p.1,Multiplicative.ofAdd (p.2.toAdd + ZMod.cast p.1.toAdd))
  left_inv p := by
    exact (by decide : ∀ p : CriterionEx14H,
      (p.1,Multiplicative.ofAdd
        ((p.2.toAdd + ZMod.cast p.1.toAdd) + ZMod.cast p.1.toAdd))=p) p
  right_inv p := by
    exact (by decide : ∀ p : CriterionEx14H,
      (p.1,Multiplicative.ofAdd
        ((p.2.toAdd + ZMod.cast p.1.toAdd) + ZMod.cast p.1.toAdd))=p) p
  map_mul' x y :=
    (by decide : ∀ x y : CriterionEx14H,
      ((x*y).1,Multiplicative.ofAdd ((x*y).2.toAdd + ZMod.cast (x*y).1.toAdd)) =
      (x.1,Multiplicative.ofAdd (x.2.toAdd + ZMod.cast x.1.toAdd)) *
      (y.1,Multiplicative.ofAdd (y.2.toAdd + ZMod.cast y.1.toAdd))) x y

private abbrev criterionExercise14Both : CriterionEx14H →* MulAut CriterionEx14N :=
  criterionNamedSecondAction.comp criterionExercise14Shear.toMonoidHom

private theorem criterionExercise14NamedGenerators :
    criterionNamedFirstAction criterionExercise14U=criterionExercise14Neg ∧
    criterionNamedFirstAction criterionExercise14V=1 ∧
    criterionNamedSecondAction criterionExercise14U=1 ∧
    criterionNamedSecondAction criterionExercise14V=criterionExercise14Neg ∧
    criterionExercise14Both criterionExercise14U=criterionExercise14Neg ∧
    criterionExercise14Both criterionExercise14V=criterionExercise14Neg :=
  ⟨MulEquiv.ext (by decide),MulEquiv.ext (by decide),MulEquiv.ext (by decide),
    MulEquiv.ext (by decide),MulEquiv.ext (by decide),MulEquiv.ext (by decide)⟩

theorem criterionExercise14AllActions (φ : CriterionEx14H →* MulAut CriterionEx14N) :
    φ=1 ∨ φ=criterionNamedFirstAction ∨ φ=criterionNamedSecondAction ∨ φ=criterionExercise14Both := by
  obtain ⟨fU,fV,sU,sV,bU,bV⟩ := criterionExercise14NamedGenerators
  rcases criterionExercise14AutC3 (φ criterionExercise14U) with hU|hU <;>
    rcases criterionExercise14AutC3 (φ criterionExercise14V) with hV|hV
  · exact Or.inl (criterionExercise14DeterminedByGenerators _ _ hU hV)
  · exact Or.inr (Or.inr (Or.inl
      (criterionExercise14DeterminedByGenerators _ _ (hU.trans sU.symm) (hV.trans sV.symm))))
  · exact Or.inr (Or.inl
      (criterionExercise14DeterminedByGenerators _ _ (hU.trans fU.symm) (hV.trans fV.symm)))
  · exact Or.inr (Or.inr (Or.inr
      (criterionExercise14DeterminedByGenerators _ _ (hU.trans bU.symm) (hV.trans bV.symm))))

theorem criterionExercise14ShearExchangesCyclicKernels :
    equivalentActions criterionExercise14Both criterionNamedSecondAction := by
  refine ⟨1,criterionExercise14Shear,fun _ _ => rfl⟩

theorem criterionExercise14Kernels :
    (∀ x : CriterionEx14H, x ∈ criterionNamedSecondAction.ker ↔ x.2=1) ∧
    (∀ x : CriterionEx14H, x ∈ criterionExercise14Both.ker ↔ x.2.toAdd=-(ZMod.cast x.1.toAdd : ZMod 2)) ∧
    (∀ x : CriterionEx14H, x ∈ criterionNamedFirstAction.ker ↔
      x.1.toAdd=0 ∨ x.1.toAdd=2) := by
  have distinguish (φ : CriterionEx14H →* MulAut CriterionEx14N) (x : CriterionEx14H) :
      φ x=1 ↔ φ x (semiNamedGen 3)=semiNamedGen 3 := by
    rcases criterionExercise14AutC3 (φ x) with h|h
    · simp [h]
    · have h' : criterionExercise14Neg (semiNamedGen 3)≠semiNamedGen 3 := by decide
      have ne : criterionExercise14Neg ≠ 1 :=
        fun e => h' (congrArg (fun a : MulAut CriterionEx14N => a (semiNamedGen 3)) e)
      rw [h]
      exact ⟨fun h => (ne h).elim,fun h => (h' h).elim⟩
  simp only [MonoidHom.mem_ker, distinguish]
  decide

/-- Count candidate actions by their two signs, merge the cyclic-kernel pair by the shear,
and distinguish the remaining products by their involution counts. -/
theorem criterionExercise14ExactlyTwoNonabelian :
    (∀ φ : CriterionEx14H →* MulAut CriterionEx14N,
      ¬semidirectPairwiseCommutes (CriterionEx14N ⋊[φ] CriterionEx14H) →
      Nonempty ((CriterionEx14N ⋊[φ] CriterionEx14H) ≃* CriterionSameImageFirst) ∨
      Nonempty ((CriterionEx14N ⋊[φ] CriterionEx14H) ≃* CriterionSameImageSecond)) ∧
    ¬Nonempty (CriterionSameImageFirst ≃* CriterionSameImageSecond) := by
  refine ⟨?_,criterionNamedSameImageInvolutionCounts.2.2⟩
  intro φ nonab
  rcases criterionExercise14AllActions φ with rfl|rfl|rfl|rfl
  · exact (nonab ((semidirectAbelianByDirectProduct _).mpr ⟨mul_comm,mul_comm,fun _ _ => rfl⟩)).elim
  · exact Or.inl ⟨MulEquiv.refl _⟩
  · exact Or.inr ⟨MulEquiv.refl _⟩
  · obtain ⟨a,b,h⟩ := criterionExercise14ShearExchangesCyclicKernels
    exact Or.inr ⟨criterionIsoByFormula _ _ a b h⟩

end Exercise14

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.MapsFromCyclic
open Arche.Lessons.Homomorphisms.AutOfCyclic
open Subgroup

section Exercise15

private theorem criterionExercise15Gen (m : ℕ) [NeZero m] :
    zpowers (semiNamedGen m)=⊤ := by
  apply top_unique
  intro x _
  refine ⟨x.toAdd.val, ?_⟩
  change (semiNamedGen m)^((x.toAdd.val : ℕ) : ℤ)=x
  rw [zpow_natCast]
  change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod m)) = x
  simp

private theorem criterionExercise15GenOrder (m : ℕ) :
    orderOf (semiNamedGen m)=m := ZMod.addOrderOf_one m

private theorem criterionExercise15Card (m : ℕ) [NeZero m] : Nat.card (SemiNamedC m)=m := by
  change Nat.card (ZMod m)=m
  rw [Nat.card_eq_fintype_card,ZMod.card]

private noncomputable def criterionExercise15AutUnits (m : ℕ) [NeZero m] :
    (ZMod m)ˣ ≃* MulAut (SemiNamedC m) := by
  let e := cyclicAutomorphismUnitsIso (semiNamedGen m) (criterionExercise15Gen m)
    (by rw [criterionExercise15GenOrder]; exact Nat.pos_of_ne_zero (NeZero.ne m))
  exact ((Units.mapEquiv (ZMod.ringEquivCongr (criterionExercise15GenOrder m).symm).toMulEquiv)).trans e

private theorem criterionExercise15AutPrime (p : ℕ) [Fact p.Prime] :
    IsCyclic (MulAut (SemiNamedC p)) ∧ Nat.card (MulAut (SemiNamedC p))=p-1 := by
  have pp : p.Prime := Fact.out
  let : NeZero p := ⟨pp.ne_zero⟩
  let e := criterionExercise15AutUnits p
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime pp
  exact ⟨isCyclic_of_surjective e e.surjective,
    (Nat.card_congr e.toEquiv).symm.trans (by rw [Nat.card_eq_fintype_card,ZMod.card_units])⟩

private theorem criterionExercise15AutPrimeSquare (p : ℕ) [Fact p.Prime] :
    IsCyclic (MulAut (SemiNamedC (p^2))) ∧ Nat.card (MulAut (SemiNamedC (p^2)))=p*(p-1) := by
  have pp : p.Prime := Fact.out
  let : NeZero (p^2) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let e := criterionExercise15AutUnits (p^2)
  have admissible : admissiblePrimitiveRootModulus (p^2) := by
    rcases pp.eq_two_or_odd with h|h
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; decide)))
    · exact Or.inr (Or.inr (Or.inr ⟨p,2,pp,Nat.odd_iff.mpr h,by decide,Or.inl rfl⟩))
  let : IsCyclic (ZMod (p^2))ˣ :=
    (cyclicUnitsCriterionByInvolutions (p^2) (pow_pos pp.pos _)).mpr admissible
  refine ⟨isCyclic_of_surjective e e.surjective,?_⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow pp (by decide : 0<2),show 2-1=1 by decide,pow_one]

variable {N : Type*} [Group N] (m : ℕ) [NeZero m]

private theorem criterionExercise15OrbitIffImageCard [Finite (MulAut N)] [IsCyclic (MulAut N)]
    (φ ψ : SemiNamedC m →* MulAut N) :
    equivalentActions φ ψ ↔ Nat.card φ.range=Nat.card ψ.range := by
  have eq := criterionFiniteCyclicOrbitIffConjugateImage (semiNamedGen m) (criterionExercise15Gen m) φ ψ
  rw [eq]
  constructor
  · rintro ⟨α,h⟩
    exact (Nat.card_congr ((MulAut.conj α).subgroupMap φ.range).toEquiv).trans
      (congrArg (fun S : Subgroup (MulAut N) => Nat.card S) h)
  · intro h
    exact ⟨1,by
      have hh := IsCyclic.subgroup_eq_iff_card_eq.mpr h
      rw [← hh]
      have hOne : (MulAut.conj (1 : MulAut N)).toMonoidHom=MonoidHom.id _ := by
        apply MonoidHom.ext
        intro x
        simp
      rw [hOne,map_id]⟩

private noncomputable def criterionExercise15ActionDivisors
    [Finite (MulAut N)] [IsCyclic (MulAut N)] :
    Quotient (criterionActionOrbitSetoid (N:=N) (H:=SemiNamedC m)) ≃
      (m.gcd (Nat.card (MulAut N))).divisors := by
  let target := (m.gcd (Nat.card (MulAut N))).divisors
  have dvd (φ : SemiNamedC m →* MulAut N) : Nat.card φ.range ∈ target := by
    apply Nat.mem_divisors.mpr
    refine ⟨Nat.dvd_gcd ?_ φ.range.card_subgroup_dvd_card,?_⟩
    · have h := criterionCyclicActionImageDividesOrder (semiNamedGen m) (criterionExercise15Gen m) φ
      rwa [criterionExercise15GenOrder] at h
    · exact Nat.gcd_ne_zero_left (NeZero.ne m)
  let f : Quotient (criterionActionOrbitSetoid (N:=N) (H:=SemiNamedC m)) → target :=
    Quotient.lift (fun φ => ⟨Nat.card φ.range,dvd φ⟩)
      (fun φ ψ h => Subtype.ext ((criterionExercise15OrbitIffImageCard m φ ψ).mp h))
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    induction x using Quotient.inductionOn' with
    | _ φ =>
      induction y using Quotient.inductionOn' with
      | _ ψ =>
        exact Quotient.sound ((criterionExercise15OrbitIffImageCard m φ ψ).mpr
          (congrArg (fun d : target => d.val) he))
  · rintro ⟨d,h⟩
    have dd := Nat.dvd_of_mem_divisors h
    obtain ⟨C,hC,_⟩ := cyclicHasUniqueSubgroupOfDivisorOrder (H:=MulAut N)
      (dd.trans (Nat.gcd_dvd_right _ _))
    have div : Nat.card C ∣ orderOf (semiNamedGen m) := by
      rw [hC,criterionExercise15GenOrder]
      exact dd.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨φ,hφ⟩ := criterionCyclicSubgroupAsImage (semiNamedGen m)
      (criterionExercise15Gen m) C div
    exact ⟨Quotient.mk'' φ,Subtype.ext ((congrArg (fun S : Subgroup (MulAut N) => Nat.card S) hφ).trans hC)⟩

private theorem criterionExercise15ProductCount
    [Finite (MulAut N)] [IsCyclic (MulAut N)]
    (converse : ∀ φ ψ : SemiNamedC m →* MulAut N,
      Nonempty ((N ⋊[φ] SemiNamedC m) ≃* (N ⋊[ψ] SemiNamedC m)) → equivalentActions φ ψ) :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=N) (H:=SemiNamedC m))) =
      (m.gcd (Nat.card (MulAut N))).divisors.card :=
  (Nat.card_congr ((criterionOrbitsClassifyProducts converse).symm.trans
      (criterionExercise15ActionDivisors m))).trans (Nat.card_eq_finsetCard _)

private theorem criterionExercise15PrimeActorConverse [IsMulCommutative N]
    [Finite (MulAut N)] [IsCyclic (MulAut N)] (q : ℕ) [Fact q.Prime]
    (φ ψ : SemiNamedC q →* MulAut N)
    (iso : Nonempty ((N ⋊[φ] SemiNamedC q) ≃* (N ⋊[ψ] SemiNamedC q))) :
    equivalentActions φ ψ := by
  have qq : q.Prime := Fact.out
  let : NeZero q := ⟨qq.ne_zero⟩
  let card := criterionExercise15Card q
  obtain ⟨e⟩ := iso
  have preserves (h : φ=1) : ψ=1 := by
    have comm : semidirectPairwiseCommutes (N ⋊[φ] SemiNamedC q) :=
      (semidirectAbelianByDirectProduct φ).mpr ⟨fun _ _ => mul_comm' _ _,fun _ _ => mul_comm _ _, by rw [h]; exact fun _ _ => rfl⟩
    have comm' : semidirectPairwiseCommutes (N ⋊[ψ] SemiNamedC q) := fun x y => by
      obtain ⟨a,rfl⟩ := e.surjective x
      obtain ⟨b,rfl⟩ := e.surjective y
      rw [← map_mul,← map_mul,comm]
    exact MonoidHom.ext fun h => MulEquiv.ext (fun n => ((semidirectAbelianByDirectProduct ψ).mp comm').2.2 h n)
  by_cases f : φ=1
  · rw [f,preserves f]
    exact criterionEquivalentActionsReflexive _
  · have g : ψ≠1 := fun h =>
      f (by
        have comm : semidirectPairwiseCommutes (N ⋊[ψ] SemiNamedC q) :=
          (semidirectAbelianByDirectProduct ψ).mpr ⟨fun _ _ => mul_comm' _ _,fun _ _ => mul_comm _ _,by rw [h]; exact fun _ _ => rfl⟩
        have comm' : semidirectPairwiseCommutes (N ⋊[φ] SemiNamedC q) := fun x y => by
          apply e.injective
          rw [map_mul,map_mul,comm]
        exact MonoidHom.ext fun h => MulEquiv.ext (fun n => ((semidirectAbelianByDirectProduct φ).mp comm').2.2 h n))
    apply (criterionExercise15OrbitIffImageCard q φ ψ).mpr
    exact (criterionPrimeOrderActionImageHasOrder q qq card φ f).trans
      (criterionPrimeOrderActionImageHasOrder q qq card ψ g).symm

theorem criterionExercise15PrimeSquareBase (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=SemiNamedC (p^2)) (H:=SemiNamedC q))) =
      (q.gcd (p*(p-1))).divisors.card := by
  have qq : q.Prime := Fact.out
  let : NeZero q := ⟨qq.ne_zero⟩
  let : Finite (MulAut (SemiNamedC (p^2))) :=
    Finite.of_equiv _ (criterionExercise15AutUnits (p^2)).toEquiv
  have ⟨cyclic,size⟩ := criterionExercise15AutPrimeSquare p
  let _ := cyclic
  rw [criterionExercise15ProductCount q (criterionExercise15PrimeActorConverse q),size]

theorem criterionExercise15PrimeBase (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=SemiNamedC p) (H:=SemiNamedC (q^2)))) =
      ((q^2).gcd (p-1)).divisors.card := by
  have pp : p.Prime := Fact.out
  have qq : q.Prime := Fact.out
  let : NeZero p := ⟨pp.ne_zero⟩
  let : NeZero (q^2) := ⟨pow_ne_zero _ qq.ne_zero⟩
  let : Finite (MulAut (SemiNamedC p)) := Finite.of_equiv _ (criterionExercise15AutUnits p).toEquiv
  have ⟨cyclic,size⟩ := criterionExercise15AutPrime p
  let _ := cyclic
  rw [criterionExercise15ProductCount (q^2) ?_,size]
  intro φ ψ iso
  by_cases equal : p=q
  · have cop : p.Coprime (p-1) := (Nat.coprime_self_sub_right (Nat.one_le_of_lt pp.pos)).mpr (by simp)
    have gcdOne : (q^2).gcd (p-1)=1 := by
      rw [← equal]
      exact (cop.pow_left 2).gcd_eq_one
    apply (criterionExercise15OrbitIffImageCard (q^2) φ ψ).mpr
    have div (χ : SemiNamedC (q^2) →* MulAut (SemiNamedC p)) : Nat.card χ.range ∣ 1 := by
      have d := criterionCyclicActionImageDividesOrder (semiNamedGen (q^2)) (criterionExercise15Gen _) χ
      rw [criterionExercise15GenOrder] at d
      have h := Nat.dvd_gcd d χ.range.card_subgroup_dvd_card
      rwa [size,gcdOne] at h
    exact (Nat.dvd_one.mp (div φ)).trans (Nat.dvd_one.mp (div ψ)).symm
  · have cop : (Nat.card (SemiNamedC p)).Coprime (Nat.card (SemiNamedC (q^2))) := by
      rw [criterionExercise15Card,criterionExercise15Card]
      exact ((Nat.coprime_primes pp qq).mpr equal).pow_right 2
    exact (criterionCoprimeWithPrimePowerActor φ ψ q 2 (criterionExercise15Card _) cop).mp iso

private theorem criterionExercise15DivisorsPrimeSq (q M : ℕ) (qq : q.Prime) :
    ((q^2).gcd M).divisors.card =
      if q^2 ∣ M then 3 else if q ∣ M then 2 else 1 := by
  obtain ⟨j,hj,h⟩ := (Nat.dvd_prime_pow qq).mp (Nat.gcd_dvd_left (q^2) M)
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  by_cases full : q^2 ∣ M
  · have eq := Nat.gcd_eq_left_iff_dvd.mpr full
    rw [eq, Nat.divisors_prime_pow qq, Finset.card_map, Finset.card_range, ite_eq_left full]
  · have notTwo : j≠2 := fun ij => full (by rw [← ij, ← h]; exact Nat.gcd_dvd_right _ _)
    by_cases some : q ∣ M
    · have notZero : j≠0 := by
        intro hz
        have d := Nat.dvd_gcd (show q ∣ q^2 by exact dvd_pow_self q (by decide)) some
        rw [h,hz,pow_zero] at d
        exact qq.not_dvd_one d
      have jOne : j=1 := by omega
      rw [h,jOne,Nat.divisors_prime_pow qq,Finset.card_map,Finset.card_range,ite_eq_right full,ite_eq_left some]
    · have notOne : j≠1 := fun ho => some (by rw [← pow_one q,← ho,← h]; exact Nat.gcd_dvd_right _ _)
      have jZero : j=0 := by omega
      rw [h,jZero,Nat.divisors_prime_pow qq,Finset.card_map,Finset.card_range,ite_eq_right full,ite_eq_right some]

private theorem criterionExercise15DivisorsPrime (q M : ℕ) (qq : q.Prime) :
    (q.gcd M).divisors.card = if q ∣ M then 2 else 1 := by
  by_cases d : q ∣ M
  · rw [Nat.gcd_eq_left_iff_dvd.mpr d, qq.divisors, ite_eq_left d]
    exact Finset.card_pair qq.ne_one.symm
  · rcases (Nat.dvd_prime qq).mp (Nat.gcd_dvd_left q M) with one|whole
    · simp [one,d]
    · exact (d (whole ▸ Nat.gcd_dvd_right q M)).elim

theorem criterionExercise15PrimeBaseFormula (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=SemiNamedC p) (H:=SemiNamedC (q^2)))) =
      if q^2 ∣ p-1 then 3 else if q ∣ p-1 then 2 else 1 :=
  (criterionExercise15PrimeBase p q).trans (criterionExercise15DivisorsPrimeSq q (p-1) Fact.out)

theorem criterionExercise15PrimeSquareBaseFormula (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=SemiNamedC (p^2)) (H:=SemiNamedC q))) =
      if q ∣ p*(p-1) then 2 else 1 :=
  (criterionExercise15PrimeSquareBase p q).trans (criterionExercise15DivisorsPrime q _ Fact.out)

theorem criterionExercise15NumericalTables :
    ([(3,2),(5,2),(7,2),(13,2),(7,3),(19,3)].map
      (fun p : ℕ × ℕ => (((p.2^2).gcd (p.1-1)).divisors.card))) = [2,3,2,3,2,3] ∧
    ([(3,2),(5,3),(7,3),(3,3),(2,2),(2,3)].map
      (fun p : ℕ × ℕ => ((p.2.gcd (p.1*(p.1-1))).divisors.card))) = [2,1,2,2,2,1] := by decide

end Exercise15

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise16

variable {N : Type*} [Group N] [Finite N] (p : ℕ) [Fact p.Prime]
variable (φ ψ : SemiNamedC p →* MulAut N)

private theorem criterionExercise16CardCyclic : Nat.card (SemiNamedC p)=p :=
  by
    let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    change Nat.card (ZMod p)=p
    rw [Nat.card_eq_fintype_card, ZMod.card]

/-- Step 3 identifies the image and target complements as Sylow subgroups of order p. -/
theorem criterionExercise16MoveBySylow (ndvd : ¬ p ∣ Nat.card N)
    (θ : (N ⋊[φ] SemiNamedC p) ≃* (N ⋊[ψ] SemiNamedC p)) :
    let source := (SemidirectProduct.inr (φ := φ)).range
    let target := (SemidirectProduct.inr (φ := ψ)).range
    ∃ g : N ⋊[ψ] SemiNamedC p,
      (source.map θ.toMonoidHom).map (MulAut.conj g).toMonoidHom=target := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have cop : (Nat.card N).Coprime (Nat.card (SemiNamedC p)) := by
    rw [criterionExercise16CardCyclic]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr ndvd).symm
  have base := criterionCoprimeBasePreserved φ ψ cop θ
  have splitting := criterionImageComplement φ ψ θ base
  exact criterionPrimePowerComplementsConjugate ψ p 1
    ((criterionExercise16CardCyclic p).trans (pow_one p).symm) cop _ splitting.1 splitting.2

theorem criterionExercise16CompleteMissingStep (ndvd : ¬ p ∣ Nat.card N)
    (θ : (N ⋊[φ] SemiNamedC p) ≃* (N ⋊[ψ] SemiNamedC p)) :
    equivalentActions φ ψ := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have cop : (Nat.card N).Coprime (Nat.card (SemiNamedC p)) := by
    rw [criterionExercise16CardCyclic]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr ndvd).symm
  obtain ⟨g,move⟩ := criterionExercise16MoveBySylow p φ ψ ndvd θ
  exact criterionConverseMoveComplement φ ψ θ (criterionCoprimeBasePreserved φ ψ cop θ) g move

end Exercise16

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise18

private abbrev CriterionEx18D := DihedralGroup 4
private abbrev CriterionEx18C2 := SemiNamedC 2
private def criterionExercise18R : CriterionEx18D := DihedralGroup.r 1
private def criterionExercise18S : CriterionEx18D := DihedralGroup.sr 0

private theorem criterionExercise18Ssq : criterionExercise18S^2=1 := by decide

private theorem criterionExercise18RsqCentral :
    ∀ x : CriterionEx18D, criterionExercise18R^2*x=x*criterionExercise18R^2 := by decide

private theorem criterionExercise18Rperiod : (MulAut.conj criterionExercise18R)^2=1 := by
  rw [← map_pow]
  apply MulEquiv.ext
  intro x
  rw [MulAut.conj_apply, criterionExercise18RsqCentral, mul_inv_cancel_right]
  rfl

private def criterionExercise18SAction : CriterionEx18C2 →* MulAut CriterionEx18D :=
  criterionExerciseC2ConjugationPower _ (criterionExerciseConjugationPeriod _ criterionExercise18Ssq)

private def criterionExercise18RAction : CriterionEx18C2 →* MulAut CriterionEx18D :=
  criterionExerciseC2ConjugationPower _ criterionExercise18Rperiod

private theorem criterionExercise18CountInvolutions {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card {x : G // orderOf x=2}=(Finset.univ.filter fun x : G => x^2=1 ∧ x≠1).card := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : {x : G // orderOf x=2} ≃ (Finset.univ.filter fun x : G => x^2=1 ∧ x≠1) :=
    (Equiv.refl G).subtypeEquiv (fun _ => by simp [orderOf_eq_prime_iff])
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard _)

private def criterionExercise18Outer (w : CriterionEx18D) (n : CriterionEx18D) : Prop := w*n*w⁻¹=n⁻¹
private instance (w n : CriterionEx18D) : Decidable (criterionExercise18Outer w n) :=
  inferInstanceAs (Decidable (w*n*w⁻¹=n⁻¹))

theorem criterionExercise18OuterTable :
    (∀ i : ZMod 4, criterionExercise18Outer criterionExercise18S (DihedralGroup.r i)) ∧
    (∀ i : ZMod 4, criterionExercise18Outer criterionExercise18S (DihedralGroup.sr i) ↔ i=0 ∨ i=2) ∧
    (∀ i : ZMod 4, criterionExercise18Outer criterionExercise18R (DihedralGroup.r i) ↔ i=0 ∨ i=2) ∧
    (∀ i : ZMod 4, ¬criterionExercise18Outer criterionExercise18R (DihedralGroup.sr i)) := by decide

private theorem criterionExercise18InvolutionSplit (w : CriterionEx18D) (period : (MulAut.conj w)^2=1) :
    Nat.card {x : CriterionEx18D ⋊[criterionExerciseC2ConjugationPower w period] CriterionEx18C2 // orderOf x=2}
      = Nat.card {n : CriterionEx18D // orderOf n=2} +
        (Finset.univ.filter (criterionExercise18Outer w)).card := by
  let φ := criterionExerciseC2ConjugationPower w period
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have two : ∀ a : CriterionEx18C2, a=1 ∨ a=semiNamedGen 2 := by decide
  have one (n : CriterionEx18D) : orderOf (⟨n,1⟩ : CriterionEx18D ⋊[φ] CriterionEx18C2)=orderOf n := by
    exact orderOf_injective _ SemidirectProduct.inl_injective n
  have other (n : CriterionEx18D) :
      orderOf (⟨n,semiNamedGen 2⟩ : CriterionEx18D ⋊[φ] CriterionEx18C2)=2 ↔ criterionExercise18Outer w n := by
    have ne : (⟨n,semiNamedGen 2⟩ : CriterionEx18D ⋊[φ] CriterionEx18C2) ≠ 1 :=
      fun h => (by decide : (semiNamedGen 2 : CriterionEx18C2)≠1) (congrArg SemidirectProduct.right h)
    rw [orderOf_eq_prime_iff, and_iff_left ne, pow_two]
    have right : (semiNamedGen 2 : CriterionEx18C2)*semiNamedGen 2=1 := by decide
    have sq : (⟨n,semiNamedGen 2⟩ : CriterionEx18D ⋊[φ] CriterionEx18C2) * ⟨n,semiNamedGen 2⟩ =
      ⟨n*(w*n*w⁻¹),1⟩ := by
      apply SemidirectProduct.ext _ right
      change n*φ (semiNamedGen 2) n = n*(w*n*w⁻¹)
      rw [criterionExerciseC2ConjugationPowerGenerator, MulAut.conj_apply]
    rw [sq]
    constructor
    · intro h
      exact eq_inv_of_mul_eq_one_right (congrArg SemidirectProduct.left h)
    · intro h
      exact SemidirectProduct.ext (show n*(w*n*w⁻¹)=1 by
        rw [show w*n*w⁻¹=n⁻¹ from h, mul_inv_cancel]) rfl
  let e : {x : CriterionEx18D ⋊[φ] CriterionEx18C2 // orderOf x=2} ≃
      {n : CriterionEx18D // orderOf n=2} ⊕ {n : CriterionEx18D // criterionExercise18Outer w n} :=
    { toFun := fun x => if ht : x.val.right=1 then .inl ⟨x.val.left, by
          have he : x.val = ⟨x.val.left,1⟩ := SemidirectProduct.ext rfl ht
          have hx := x.property
          rwa [he, one] at hx⟩ else .inr ⟨x.val.left, by
          have he : x.val=⟨x.val.left,semiNamedGen 2⟩ :=
            SemidirectProduct.ext rfl ((two x.val.right).resolve_left ht)
          have hx := x.property
          rwa [he, other] at hx⟩
      invFun := fun x => match x with
        | .inl n => ⟨⟨n.val,1⟩,(one n.val).trans n.property⟩
        | .inr n => ⟨⟨n.val,semiNamedGen 2⟩,(other n.val).mpr n.property⟩
      left_inv := fun ⟨⟨n,j⟩,hj⟩ => by
        rcases two j with rfl|rfl
        · simp
        · simp [show (semiNamedGen 2 : CriterionEx18C2)≠1 by decide]
      right_inv := by
        rintro (n|n)
        · simp
        · simp [show (semiNamedGen 2 : CriterionEx18C2)≠1 by decide] }
  rw [Nat.card_congr e, Nat.card_sum]
  congr 1
  let i : {n : CriterionEx18D // criterionExercise18Outer w n} ≃ (Finset.univ.filter (criterionExercise18Outer w)) :=
    Equiv.subtypeEquivProp (funext fun n => propext (by simp))
  exact (Nat.card_congr i).trans (Nat.card_eq_finsetCard _)

theorem criterionExercise18InvolutionTables :
    Nat.card {x : CriterionEx18D ⋊[criterionExercise18SAction] CriterionEx18C2 // orderOf x=2}=11 ∧
    Nat.card {x : CriterionEx18D ⋊[criterionExercise18RAction] CriterionEx18C2 // orderOf x=2}=7 ∧
    Nat.card {x : CriterionEx18D × CriterionEx18C2 // orderOf x=2}=11 := by
  have base : Nat.card {x : CriterionEx18D // orderOf x=2}=5 := by
    rw [criterionExercise18CountInvolutions]
    decide
  refine ⟨?_,?_,?_⟩
  · rw [criterionExercise18SAction, criterionExercise18InvolutionSplit, base]
    decide
  · rw [criterionExercise18RAction, criterionExercise18InvolutionSplit, base]
    decide
  · rw [criterionExercise18CountInvolutions]
    decide

noncomputable def criterionExercise18ReflectionIsDirect :
    (CriterionEx18D ⋊[criterionExercise18SAction] CriterionEx18C2) ≃* CriterionEx18D × CriterionEx18C2 :=
  criterionInnerByUniversalProperty criterionExercise18SAction
    (criterionExerciseC2InnerLift _ criterionExercise18Ssq)
    (criterionExerciseC2InnerLiftActs _ _)

theorem criterionExercise18RotationNotDirect :
    ¬Nonempty ((CriterionEx18D ⋊[criterionExercise18RAction] CriterionEx18C2) ≃* CriterionEx18D × CriterionEx18C2) := by
  rintro ⟨e⟩
  have counts := criterionExercise18InvolutionTables
  have h := Nat.card_congr (e.toEquiv.subtypeEquiv
    (p:=fun x => orderOf x=2) (q:=fun x => orderOf x=2)
    (fun x => by change orderOf x = 2 ↔ orderOf (e x) = 2; rw [e.orderOf_eq]))
  omega

theorem criterionExercise18RotationConjugatorFibre (w : CriterionEx18D) :
    MulAut.conj w = MulAut.conj criterionExercise18R ↔
      w=criterionExercise18R ∨ w=criterionExercise18R^3 := by
  have eu : MulAut.conj w = MulAut.conj criterionExercise18R ↔
      ∀ x : CriterionEx18D, w*x*w⁻¹=criterionExercise18R*x*criterionExercise18R⁻¹ :=
    ⟨fun h x => congrArg (fun e : MulAut CriterionEx18D => e x) h, fun h => MulEquiv.ext h⟩
  rw [eu]
  exact (by decide : ∀ w : CriterionEx18D,
    (∀ x : CriterionEx18D, w*x*w⁻¹=criterionExercise18R*x*criterionExercise18R⁻¹) ↔
    w=criterionExercise18R ∨ w=criterionExercise18R^3) w

theorem criterionExercise18RotationHasNoLift :
    ¬∃ t : CriterionEx18C2 →* CriterionEx18D, ∀ h : CriterionEx18C2, criterionExercise18RAction h = MulAut.conj (t h) := by
  rintro ⟨t,acts⟩
  have h := acts (semiNamedGen 2)
  rw [criterionExercise18RAction, criterionExerciseC2ConjugationPowerGenerator] at h
  have sq : (t (semiNamedGen 2))^2=1 := by
    rw [← map_pow, show (semiNamedGen 2 : CriterionEx18C2)^2=1 by decide, map_one]
  have opts := (criterionExercise18RotationConjugatorFibre _).mp h.symm
  exact (by decide : ∀ w : CriterionEx18D, (w=criterionExercise18R ∨ w=criterionExercise18R^3) → w^2≠1)
    _ opts sq

end Exercise18

end

section

open Arche.Lessons.Products.ComplementsAndSplitting
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct

section Exercise19

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

local notation "S" => N ⋊[φ] H
local notation "ι" => (SemidirectProduct.inl : N →* S)
local notation "π" => (SemidirectProduct.rightHom : S →* H)

/-- Each element of the complement is the unique element over its right coordinate.
Commutation with the base reverses the order in the left-coordinate product. -/
theorem criterionExercise19NormalComplementIffInnerLift :
    (∃ K : Subgroup S, K.Normal ∧
        (let : (ι).range.Normal := semidirectBaseNormal φ; complementCondition (ι).range K)) ↔
      ∃ t : H →* N, ∀ h n, φ h n=t h*n*(t h)⁻¹ := by
  let : (ι).range.Normal := semidirectBaseNormal φ
  constructor
  · rintro ⟨K,nK,comp⟩
    let _ : K.Normal := nK
    let e := MulEquiv.ofBijective ((π).comp K.subtype)
      ((externalComplementIffUniqueProjection φ K).mp comp)
    let d (h : H) := (e.symm h).val.left
    have right (h : H) : (e.symm h).val.right=h := e.apply_symm_apply h
    have eq (h : H) : (e.symm h).val = (⟨d h,h⟩ : S) :=
      SemidirectProduct.ext rfl (right h)
    have fixes (h : H) (n : N) : φ h n = (d h)⁻¹*n*d h := by
      have comm := (normalFactorsCommuteByCommutator (ι).range K comp.2
        (ι n) ⟨n,rfl⟩ (e.symm h).val (e.symm h).property).symm.eq
      change (e.symm h).val * ι n = ι n * (e.symm h).val at comm
      rw [eq] at comm
      have left := congrArg (fun x : S => x.left) comm
      change d h * φ h n = n * φ 1 (d h) at left
      rw [map_one] at left
      change d h * φ h n = n * d h at left
      rw [mul_assoc, ← left, inv_mul_cancel_left]
    have multiply (h k : H) : d (h*k)=d k*d h := by
      have prod := congrArg (fun x : K => x.val) (map_mul e.symm h k)
      change (e.symm (h*k)).val=(e.symm h).val*(e.symm k).val at prod
      rw [eq,eq,eq] at prod
      have eqL := congrArg (fun x : S => x.left) prod
      change d (h*k)=d h * φ h (d k) at eqL
      rw [eqL, fixes]
      group
    refine ⟨{ toFun := fun h => (d h)⁻¹
              map_one' := ?_
              map_mul' := fun h k => by rw [multiply, mul_inv_rev] }, ?_⟩
    · have h := congrArg (fun x : K => x.val.left) (map_one e.symm)
      change d 1=1 at h
      rw [h, inv_one]
    · intro h n
      change φ h n=(d h)⁻¹*n*((d h)⁻¹)⁻¹
      rw [inv_inv]
      exact fixes h n
  · rintro ⟨t,inner⟩
    let s := criterionShearedComplement φ t inner
    refine ⟨s.range,criterionShearedComplementNormal φ t inner,?_⟩
    apply (externalComplementIffUniqueProjection φ _).mpr
    constructor
    · rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩ h
      change a=b at h
      cases h
      rfl
    · intro h
      exact ⟨⟨s h,⟨h,rfl⟩⟩,rfl⟩

end Exercise19

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise20Lines

variable (q : ℕ) [Fact q.Prime]

def criterionExercise20Line (i j : ZMod q) : Option (ZMod q) :=
  if i=0 then none else some (j/i)

/-- Normalize projective coordinates to `[1 : z]` or the vertical line. -/
theorem criterionExercise20LineEquality (i j k l : ZMod q)
    (hi : i≠0 ∨ j≠0) (hk : k≠0 ∨ l≠0) :
    criterionExercise20Line q i j = criterionExercise20Line q k l ↔
      ∃ c : ZMod q, c≠0 ∧ k=c*i ∧ l=c*j := by
  by_cases iz : i=0 <;> by_cases kz : k=0
  · have jz := hi.resolve_left (not_not.mpr iz)
    have lz := hk.resolve_left (not_not.mpr kz)
    constructor
    · intro _
      exact ⟨l/j,div_ne_zero lz jz,(by simp [iz,kz]),((div_mul_cancel₀ _ jz).symm)⟩
    · intro _; simp [criterionExercise20Line,iz,kz]
  · constructor
    · simp [criterionExercise20Line,iz,kz]
    · rintro ⟨c,_,he,_⟩
      exact False.elim (kz (by simpa [iz] using he))
  · constructor
    · simp [criterionExercise20Line,iz,kz]
    · rintro ⟨c,hc,he,_⟩
      exact False.elim (mul_ne_zero hc iz (he.symm.trans kz))
  · simp only [criterionExercise20Line,iz,kz,ite_false,Option.some.injEq]
    constructor
    · intro same
      refine ⟨k/i,div_ne_zero kz iz,(div_mul_cancel₀ _ iz).symm,?_⟩
      have hh := (div_eq_div_iff iz kz).mp same
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff iz).mpr (by simpa only [mul_comm j k] using hh.symm)
    · rintro ⟨c,hc,he,he'⟩
      rw [he,he']
      field_simp [iz,hc]

private def criterionExercise20SwapFn : Option (ZMod q) → Option (ZMod q)
  | none => some 0
  | some z => if z=0 then none else some z⁻¹

private theorem criterionExercise20SwapInv : Function.Involutive (criterionExercise20SwapFn q) := by
  rintro (_|z)
  · simp [criterionExercise20SwapFn]
  · by_cases h : z=0
    · simp [criterionExercise20SwapFn,h]
    · simp [criterionExercise20SwapFn,h,inv_ne_zero h]

def criterionExercise20LineSwap : Equiv.Perm (Option (ZMod q)) :=
  (criterionExercise20SwapInv q).toPerm _

theorem criterionExercise20LineSwapsCoordinates (i j : ZMod q) (nonzero : i≠0 ∨ j≠0) :
    criterionExercise20LineSwap q (criterionExercise20Line q i j) =
      criterionExercise20Line q j i := by
  by_cases iz : i=0 <;> by_cases jz : j=0
  · exact (nonzero.elim (fun h => h iz) (fun h => h jz)).elim
  · change criterionExercise20SwapFn q (criterionExercise20Line q i j) = _
    simp [criterionExercise20SwapFn,criterionExercise20Line,iz,jz]
  · change criterionExercise20SwapFn q (criterionExercise20Line q i j) = _
    simp [criterionExercise20SwapFn,criterionExercise20Line,iz,jz]
  · change criterionExercise20SwapFn q (criterionExercise20Line q i j) = _
    simp [criterionExercise20SwapFn,criterionExercise20Line,iz,jz,div_ne_zero jz iz,inv_div]

def criterionExercise20LineAction : SemiNamedC 2 →* Equiv.Perm (Option (ZMod q)) :=
  semiNamedCyclicPowers 2 (criterionExercise20LineSwap q)
    (Equiv.ext fun x => criterionExercise20SwapInv q x)

local instance criterionExercise20MulAction : MulAction (SemiNamedC 2) (Option (ZMod q)) :=
  MulAction.compHom _ (criterionExercise20LineAction q)

theorem criterionExercise20SwapOrbit (x y : Option (ZMod q)) :
    MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q)) x y ↔
      y=x ∨ y=criterionExercise20LineSwap q x := by
  have two : ∀ a : SemiNamedC 2, a=1 ∨ a=semiNamedGen 2 := by decide
  have gen : criterionExercise20LineAction q (semiNamedGen 2)=criterionExercise20LineSwap q := by
    rw [criterionExercise20LineAction,semiNamedCyclicPowers_apply,
      show (semiNamedGen 2).toAdd.val=1 by decide,pow_one]
  change (∃ g : SemiNamedC 2, criterionExercise20LineAction q g y=x) ↔ _
  constructor
  · rintro ⟨g,hg⟩
    rcases two g with rfl|rfl
    · rw [map_one] at hg
      exact Or.inl hg
    · rw [gen] at hg
      exact Or.inr ((criterionExercise20SwapInv q y).symm.trans (congrArg (criterionExercise20LineSwap q) hg))
  · rintro (rfl|rfl)
    · exact ⟨1,by rw [map_one]; rfl⟩
    · exact ⟨semiNamedGen 2,by rw [gen]; exact criterionExercise20SwapInv q x⟩

private theorem criterionExercise20Fixed (z : Option (ZMod q)) :
    criterionExercise20LineSwap q z=z ↔ z=some 1 ∨ z=some (-1) := by
  rcases z with _|z
  · change some (0 : ZMod q)=none ↔ _
    simp
  by_cases zz : z=0
  · subst z
    change criterionExercise20SwapFn q (some 0)=some (0 : ZMod q) ↔ _
    simp [criterionExercise20SwapFn, zero_ne_one]
  · change criterionExercise20SwapFn q (some z) = some z ↔ _
    simp only [criterionExercise20SwapFn,zz,ite_false,Option.some.injEq]
    have h : z⁻¹=z ↔ z*z=1 := by
      constructor
      · intro he
        exact (congrArg (fun x => x*z) he).symm.trans (inv_mul_cancel₀ zz)
      · intro he
        exact (eq_inv_of_mul_eq_one_left he).symm
    rw [h, ← pow_two]
    exact sq_eq_one_iff

private theorem criterionExercise20LineClassEquation :
    (q+1) + Nat.card {z : Option (ZMod q) // criterionExercise20LineSwap q z=z} =
      Nat.card (Quotient (MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q))))*2 := by
  classical
  let G := SemiNamedC 2
  let X := Option (ZMod q)
  let O := Quotient (MulAction.orbitRel G X)
  let _ : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ => Fintype.ofFinite _
  let _ : Fintype O := Fintype.ofFinite _
  have univ : (Finset.univ : Finset G) = {1,semiNamedGen 2} := by decide
  have non : (1 : G) ≠ semiNamedGen 2 := by decide
  have nX : Fintype.card X=q+1 := by
    have _: NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    simp [X, ZMod.card]
  have atOne : Fintype.card (MulAction.fixedBy X (1 : G)) = q+1 := by
    rw [← nX]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun z : X => by simp))
  have atGen : Fintype.card (MulAction.fixedBy X (semiNamedGen 2)) =
      Nat.card {z : X // criterionExercise20LineSwap q z=z} := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivProp
    funext z
    apply propext
    change criterionExercise20LineAction q (semiNamedGen 2) z=z ↔ _
    rw [criterionExercise20LineAction, semiNamedCyclicPowers_apply,
      show (semiNamedGen 2).toAdd.val=1 by decide, pow_one]
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [univ, Finset.sum_pair non, atOne, atGen, ← Nat.card_eq_fintype_card (α := O)] at burn
  exact burn

theorem criterionExercise20ProjectiveOrbitCountOdd (odd : Odd q) :
    Nat.card (Quotient (MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q)))) = (q+3)/2 := by
  have qPrime : q.Prime := Fact.out
  let : NeZero q := ⟨qPrime.ne_zero⟩
  have distinct : (1 : ZMod q)≠-1 := by
    intro he
    have e : (2 : ZMod q)=0 := by linear_combination he
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp e
    have lt : 2<q := by
      have le := qPrime.two_le
      obtain ⟨k,hk⟩ := odd
      omega
    exact (Nat.not_dvd_of_pos_of_lt (by decide) lt) d
  have h : Nat.card {z : Option (ZMod q) // criterionExercise20LineSwap q z=z}=2 := by
    let i : {z : Option (ZMod q) // criterionExercise20LineSwap q z=z} ≃
        ({some (1 : ZMod q), some (-1)} : Finset (Option (ZMod q))) :=
      Equiv.subtypeEquivProp (funext fun z => propext (by simpa using criterionExercise20Fixed q z))
    rw [Nat.card_congr i, Nat.card_eq_finsetCard, Finset.card_pair]
    exact fun h => distinct (Option.some.inj h)
  have he := criterionExercise20LineClassEquation q
  rw [h] at he
  omega

theorem criterionExercise20ProjectiveOrbitCountTwo :
    Nat.card (Quotient (MulAction.orbitRel (SemiNamedC 2) (Option (ZMod 2))))=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Nat.card {z : Option (ZMod 2) // criterionExercise20LineSwap 2 z=z}=1 := by
    let i : {z : Option (ZMod 2) // criterionExercise20LineSwap 2 z=z} ≃
        ({some (1 : ZMod 2)} : Finset (Option (ZMod 2))) :=
      Equiv.subtypeEquivProp (funext fun z => propext (by
        have h := criterionExercise20Fixed 2 z
        rw [show (-1 : ZMod 2)=1 by decide, or_self] at h
        simpa using h))
    rw [Nat.card_congr i, Nat.card_eq_finsetCard, Finset.card_singleton]
  have he := criterionExercise20LineClassEquation 2
  rw [h] at he
  omega

end Exercise20Lines

end

section

open Arche.Lessons.Products.SemidirectProducts
open Subgroup
open scoped MatrixGroups

section Exercise20Diagonal

variable {F : Type*} [Field F] (q : ℕ) [Fact q.Prime]

private abbrev CriterionEx20Plane (q : ℕ) := Multiplicative (ZMod q × ZMod q)

private def criterionExercise20DiagUnit (u v : Fˣ) : GL (Fin 2) F :=
  Units.map (Matrix.diagonalRingHom (n := Fin 2) (α := F)).toMonoidHom
    (Units.mkOfMulEqOne ![u.val,v.val] ![(u⁻¹).val,(v⁻¹).val] (by
      funext i
      fin_cases i <;> simp [Pi.mul_apply]))

@[simp] theorem criterionExercise20DiagUnitMatrix (u v : Fˣ) :
    (↑(criterionExercise20DiagUnit u v) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![u.val,v.val] := rfl

private theorem criterionExercise20DiagUnitMul (u v u' v' : Fˣ) :
    criterionExercise20DiagUnit (u*u') (v*v') =
      criterionExercise20DiagUnit u v * criterionExercise20DiagUnit u' v' := by
  apply Units.ext
  rw [Units.val_mul, criterionExercise20DiagUnitMatrix, criterionExercise20DiagUnitMatrix,
    criterionExercise20DiagUnitMatrix, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext k
  fin_cases k <;> rfl

def criterionExercise20DiagonalMap (ω : Fˣ) (period : ω^q=1) :
    CriterionEx20Plane q →* GL (Fin 2) F := by
  let : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let f := semiNamedCyclicPowers q ω period
  exact
    { toFun := fun x => criterionExercise20DiagUnit (f (Multiplicative.ofAdd x.toAdd.1))
        (f (Multiplicative.ofAdd x.toAdd.2))
      map_one' := by
        apply Units.ext
        change (↑(criterionExercise20DiagUnit (f 1) (f 1)) : Matrix (Fin 2) (Fin 2) F)=1
        rw [map_one, criterionExercise20DiagUnitMatrix]
        change Matrix.diagonal ![1,1] = _
        rw [← Matrix.diagonal_one]
        congr 1
        funext k
        fin_cases k <;> rfl
      map_mul' := fun x y => by
        change criterionExercise20DiagUnit (f (Multiplicative.ofAdd x.toAdd.1 * Multiplicative.ofAdd y.toAdd.1))
          (f (Multiplicative.ofAdd x.toAdd.2 * Multiplicative.ofAdd y.toAdd.2)) = _
        rw [map_mul,map_mul,criterionExercise20DiagUnitMul] }

theorem criterionExercise20DiagonalCoordinates (ω : Fˣ) (period : ω^q=1) (i j : ZMod q) :
    (↑(criterionExercise20DiagonalMap q ω period (Multiplicative.ofAdd (i,j))) :
      Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![(ω : F)^i.val,(ω : F)^j.val] := by
  change Matrix.diagonal ![(↑(ω^i.val) : F),(↑(ω^j.val) : F)] = _
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

theorem criterionExercise20DiagonalInjective (ω : Fˣ) (primitive : IsPrimitiveRoot ω q) :
    Function.Injective (criterionExercise20DiagonalMap q ω primitive.pow_eq_one) := by
  let : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have root : IsPrimitiveRoot (ω : F) q := IsPrimitiveRoot.coe_units_iff.mpr primitive
  intro x y he
  have matrix := congrArg (fun z : GL (Fin 2) F => (z : Matrix (Fin 2) (Fin 2) F)) he
  change (↑(criterionExercise20DiagonalMap q ω primitive.pow_eq_one
      (Multiplicative.ofAdd (x.toAdd.1,x.toAdd.2))) : Matrix (Fin 2) (Fin 2) F) =
    ↑(criterionExercise20DiagonalMap q ω primitive.pow_eq_one
      (Multiplicative.ofAdd (y.toAdd.1,y.toAdd.2))) at matrix
  rw [criterionExercise20DiagonalCoordinates, criterionExercise20DiagonalCoordinates] at matrix
  have d := Matrix.diagonal_injective matrix
  have left := congrFun d 0
  have right := congrFun d 1
  apply Multiplicative.toAdd.injective
  apply Prod.ext <;> apply ZMod.val_injective q
  · exact root.pow_inj x.toAdd.1.val_lt y.toAdd.1.val_lt left
  · exact root.pow_inj x.toAdd.2.val_lt y.toAdd.2.val_lt right

def criterionExercise20DiagonalSubgroup (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (i j : ZMod q) : Subgroup (GL (Fin 2) F) :=
  zpowers (criterionExercise20DiagonalMap q ω primitive.pow_eq_one (Multiplicative.ofAdd (i,j)))

theorem criterionExercise20DiagonalPower (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (i j : ZMod q) (k : ℤ) :
    criterionExercise20DiagonalMap q ω primitive.pow_eq_one (Multiplicative.ofAdd (i,j)) ^ k =
      criterionExercise20DiagonalMap q ω primitive.pow_eq_one
        (Multiplicative.ofAdd ((k : ZMod q)*i,(k : ZMod q)*j)) := by
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow,zsmul_eq_mul]

theorem criterionExercise20DiagonalOrder (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (i j : ZMod q) (nonzero : i≠0 ∨ j≠0) :
    Nat.card (criterionExercise20DiagonalSubgroup q ω primitive i j) = q := by
  let x : CriterionEx20Plane q := Multiplicative.ofAdd (i,j)
  have he : x^q=1 := by
    apply Multiplicative.toAdd.injective
    simp [x,toAdd_pow,nsmul_eq_mul]
  have ne : x≠1 := fun h =>
    nonzero.elim (fun a => a (congrArg (fun y : CriterionEx20Plane q => y.toAdd.1) h))
      (fun a => a (congrArg (fun y : CriterionEx20Plane q => y.toAdd.2) h))
  rw [criterionExercise20DiagonalSubgroup,Nat.card_zpowers,
    orderOf_injective _ (criterionExercise20DiagonalInjective q ω primitive)]
  exact orderOf_eq_prime he ne

theorem criterionExercise20DiagonalEquality (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (i j k l : ZMod q) (hi : i≠0 ∨ j≠0) (hk : k≠0 ∨ l≠0) :
    criterionExercise20DiagonalSubgroup q ω primitive i j =
      criterionExercise20DiagonalSubgroup q ω primitive k l ↔
      criterionExercise20Line q i j = criterionExercise20Line q k l := by
  let f := criterionExercise20DiagonalMap q ω primitive.pow_eq_one
  rw [criterionExercise20LineEquality q i j k l hi hk]
  constructor
  · intro eq
    have mem : f (Multiplicative.ofAdd (k,l)) ∈ criterionExercise20DiagonalSubgroup q ω primitive i j :=
      eq.symm ▸ mem_zpowers _
    obtain ⟨m,hm⟩ := mem
    change f (Multiplicative.ofAdd (i,j))^m=f (Multiplicative.ofAdd (k,l)) at hm
    rw [criterionExercise20DiagonalPower q ω primitive] at hm
    have coord := congrArg Multiplicative.toAdd
      (criterionExercise20DiagonalInjective q ω primitive hm)
    refine ⟨(m : ZMod q),?_,(congrArg Prod.fst coord).symm,(congrArg Prod.snd coord).symm⟩
    intro z
    rw [z,zero_mul,zero_mul] at coord
    exact hk.elim (fun h => h (congrArg Prod.fst coord).symm)
      (fun h => h (congrArg Prod.snd coord).symm)
  · rintro ⟨c,_,rfl,rfl⟩
    symm
    let : Finite (criterionExercise20DiagonalSubgroup q ω primitive i j) :=
      Nat.finite_of_card_ne_zero (by rw [criterionExercise20DiagonalOrder q ω primitive i j hi]; exact (Fact.out : q.Prime).ne_zero)
    apply Subgroup.eq_of_le_of_card_ge
    · apply zpowers_le.mpr
      refine ⟨(ZMod.cast c : ℤ),?_⟩
      change f (Multiplicative.ofAdd (i,j))^(ZMod.cast c : ℤ)=f (Multiplicative.ofAdd (c*i,c*j))
      rw [criterionExercise20DiagonalPower q ω primitive, ZMod.intCast_zmod_cast]
    · rw [criterionExercise20DiagonalOrder q ω primitive i j hi,
        criterionExercise20DiagonalOrder q ω primitive _ _ hk]

end Exercise20Diagonal

end

section

open Arche.Lessons.Products.SemidirectProducts
open Subgroup
open scoped MatrixGroups Pointwise

section Exercise20Orbits

variable {F : Type*} [Field F] (q : ℕ) [Fact q.Prime]

abbrev criterionExercise20GLSubgroups (F : Type*) [Field F] (q : ℕ) :=
  {S : Subgroup (GL (Fin 2) F) // Nat.card S=q}

local instance criterionExercise20SubgroupAction :
    MulAction (GL (Fin 2) F) (criterionExercise20GLSubgroups F q) where
  smul P S := ⟨S.val.map (MulAut.conj P).toMonoidHom,
    (Nat.card_congr ((MulAut.conj P).subgroupMap S.val).toEquiv).symm.trans S.property⟩
  one_smul S := Subtype.ext (by
    change S.val.map (MulAut.conj (1 : GL (Fin 2) F)).toMonoidHom = S.val
    have e : (MulAut.conj (1 : GL (Fin 2) F)).toMonoidHom=MonoidHom.id _ := by
      apply MonoidHom.ext
      intro x
      simp
    rw [e,Subgroup.map_id])
  mul_smul P Q S := Subtype.ext (by
    change S.val.map (MulAut.conj (P*Q)).toMonoidHom =
      (S.val.map (MulAut.conj Q).toMonoidHom).map (MulAut.conj P).toMonoidHom
    rw [Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro x
    simp [MulAut.conj_apply,mul_assoc])

local instance : MulAction (SemiNamedC 2) (Option (ZMod q)) :=
  MulAction.compHom _ (criterionExercise20LineAction q)

private theorem criterionExercise20ConjugacyOfCoordinates (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (i j k l : ZMod q) (hi : i≠0 ∨ j≠0) (hk : k≠0 ∨ l≠0) :
    (∃ P : GL (Fin 2) F, (criterionExercise20DiagonalSubgroup q ω primitive i j).map
      (MulAut.conj P).toMonoidHom = criterionExercise20DiagonalSubgroup q ω primitive k l) ↔
      (criterionExercise20Line q i j = criterionExercise20Line q k l ∨
        criterionExercise20Line q j i = criterionExercise20Line q k l) := by
  let : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let f := criterionExercise20DiagonalMap q ω primitive.pow_eq_one
  have root : IsPrimitiveRoot (ω : F) q := IsPrimitiveRoot.coe_units_iff.mpr primitive
  constructor
  · rintro ⟨P,conj⟩
    have mem : MulAut.conj P (f (Multiplicative.ofAdd (i,j))) ∈
        criterionExercise20DiagonalSubgroup q ω primitive k l :=
      conj ▸ ⟨_,mem_zpowers _,rfl⟩
    obtain ⟨n,he⟩ := mem
    change f (Multiplicative.ofAdd (k,l))^n = P * f (Multiplicative.ofAdd (i,j)) * P⁻¹ at he
    rw [criterionExercise20DiagonalPower q ω primitive] at he
    let a := (n : ZMod q)
    have nonzero : a≠0 := by
      intro ha
      have hh := he
      change f (Multiplicative.ofAdd (a*k,a*l)) = _ at hh
      rw [ha,zero_mul,zero_mul] at hh
      have he1 : f (Multiplicative.ofAdd (i,j))=1 := by
        have h1 : (MulAut.conj P) (f (Multiplicative.ofAdd (i,j)))=MulAut.conj P 1 := by
          rw [map_one]
          exact hh.symm.trans (map_one f)
        exact (MulAut.conj P).injective h1
      have bad := criterionExercise20DiagonalInjective q ω primitive (he1.trans (map_one f).symm)
      exact hi.elim (fun h => h (congrArg (fun x => Multiplicative.toAdd x |>.1) bad))
        (fun h => h (congrArg (fun x => Multiplicative.toAdd x |>.2) bad))
    have coe := congrArg (fun x : GL (Fin 2) F => (x : Matrix (Fin 2) (Fin 2) F)) he.symm
    simp only [Units.val_mul, criterionExercise20DiagonalCoordinates] at coe
    have cases := criterionConjugateDiagonalsMatchEigenvalues _ _ P coe
    rcases cases with ⟨left,right⟩|⟨left,right⟩
    · left
      apply (criterionExercise20LineEquality q _ _ _ _ hi hk).mpr
      have e₁ : i=a*k := ZMod.val_injective q (root.pow_inj i.val_lt (a*k).val_lt left)
      have e₂ : j=a*l := ZMod.val_injective q (root.pow_inj j.val_lt (a*l).val_lt right)
      exact ⟨a⁻¹, inv_ne_zero nonzero, by rw [e₁,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul],
        by rw [e₂,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]⟩
    · right
      apply (criterionExercise20LineEquality q _ _ _ _ hi.symm hk).mpr
      have e₁ : i=a*l := ZMod.val_injective q (root.pow_inj i.val_lt (a*l).val_lt left)
      have e₂ : j=a*k := ZMod.val_injective q (root.pow_inj j.val_lt (a*k).val_lt right)
      exact ⟨a⁻¹, inv_ne_zero nonzero, by rw [e₂,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul],
        by rw [e₁,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]⟩
  · rintro (same|swap)
    · refine ⟨1,?_⟩
      have hh : (MulAut.conj (1 : GL (Fin 2) F)).toMonoidHom=MonoidHom.id _ := by
        apply MonoidHom.ext
        intro x
        simp
      rw [hh,map_id]
      exact (criterionExercise20DiagonalEquality q ω primitive i j k l hi hk).mpr same
    · let P := criterionSwapTwoMatrixUnit F
      refine ⟨P,?_⟩
      have oneGen : MulAut.conj P (f (Multiplicative.ofAdd (i,j)))=
          f (Multiplicative.ofAdd (j,i)) := by
        apply Units.ext
        change P.val * (f (Multiplicative.ofAdd (i,j))).val * P⁻¹.val =
          (f (Multiplicative.ofAdd (j,i))).val
        rw [criterionExercise20DiagonalCoordinates q ω primitive.pow_eq_one,
          criterionExercise20DiagonalCoordinates q ω primitive.pow_eq_one]
        exact criterionSwapTwoConjugatesDiagonal ![(ω : F)^i.val,(ω : F)^j.val]
      change (zpowers (f (Multiplicative.ofAdd (i,j)))).map (MulAut.conj P).toMonoidHom = _
      rw [MonoidHom.map_zpowers]
      change zpowers (MulAut.conj P (f (Multiplicative.ofAdd (i,j)))) = _
      rw [oneGen]
      exact (criterionExercise20DiagonalEquality q ω primitive j i k l hi.symm hk).mpr swap

private def criterionExercise20LineCoords : Option (ZMod q) → ZMod q × ZMod q
  | none => (0,1)
  | some z => (1,z)

private theorem criterionExercise20CoordsNonzero (z : Option (ZMod q)) :
    (criterionExercise20LineCoords q z).1≠0 ∨ (criterionExercise20LineCoords q z).2≠0 := by
  cases z with
  | none => exact Or.inr one_ne_zero
  | some z => exact Or.inl one_ne_zero

private theorem criterionExercise20CoordsRoundtrip (z : Option (ZMod q)) :
    criterionExercise20Line q (criterionExercise20LineCoords q z).1
      (criterionExercise20LineCoords q z).2 = z := by
  cases z <;> simp [criterionExercise20LineCoords,criterionExercise20Line,one_ne_zero]

private def criterionExercise20RecognizeLineSubgroup (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (z : Option (ZMod q)) : criterionExercise20GLSubgroups F q :=
  ⟨criterionExercise20DiagonalSubgroup q ω primitive (criterionExercise20LineCoords q z).1
    (criterionExercise20LineCoords q z).2,
    criterionExercise20DiagonalOrder q ω primitive _ _ (criterionExercise20CoordsNonzero q z)⟩

private theorem criterionExercise20LineMapExact (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (x y : Option (ZMod q)) :
    MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q)) x y ↔
      MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q)
        (criterionExercise20RecognizeLineSubgroup q ω primitive x)
        (criterionExercise20RecognizeLineSubgroup q ω primitive y) := by
  rw [Setoid.comm' (s:=MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q))]
  change _ ↔ ∃ P : GL (Fin 2) F, P • criterionExercise20RecognizeLineSubgroup q ω primitive x =
    criterionExercise20RecognizeLineSubgroup q ω primitive y
  have hh : (∃ P : GL (Fin 2) F, P • criterionExercise20RecognizeLineSubgroup q ω primitive x =
      criterionExercise20RecognizeLineSubgroup q ω primitive y) ↔
    ∃ P : GL (Fin 2) F, (criterionExercise20DiagonalSubgroup q ω primitive
      (criterionExercise20LineCoords q x).1 (criterionExercise20LineCoords q x).2).map
      (MulAut.conj P).toMonoidHom =
      criterionExercise20DiagonalSubgroup q ω primitive (criterionExercise20LineCoords q y).1
        (criterionExercise20LineCoords q y).2 := by
    exact ⟨fun ⟨P,h⟩ => ⟨P,congrArg (fun z : criterionExercise20GLSubgroups F q => Subtype.val z) h⟩,
      fun ⟨P,h⟩ => ⟨P,Subtype.ext h⟩⟩
  rw [hh, criterionExercise20ConjugacyOfCoordinates q ω primitive _ _ _ _
    (criterionExercise20CoordsNonzero q x) (criterionExercise20CoordsNonzero q y),
    ← criterionExercise20LineSwapsCoordinates q _ _ (criterionExercise20CoordsNonzero q x),
    criterionExercise20CoordsRoundtrip, criterionExercise20CoordsRoundtrip, criterionExercise20SwapOrbit]
  exact or_congr eq_comm eq_comm

abbrev CriterionExercise20Orbit (F : Type*) [Field F] (q : ℕ) :=
  Quotient (MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q))

omit [Fact q.Prime] in
theorem criterionExercise20OrbitRepresentativesEqual (S T : criterionExercise20GLSubgroups F q) :
    (Quotient.mk'' S : CriterionExercise20Orbit F q) = Quotient.mk'' T ↔
      ∃ P : GL (Fin 2) F, S.val.map (MulAut.conj P).toMonoidHom=T.val := by
  constructor
  · intro equality
    have h := Quotient.exact equality
    change MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q) S T at h
    rw [Setoid.comm' (s:=MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q))] at h
    obtain ⟨P,hP⟩ := h
    exact ⟨P,congrArg (fun x : criterionExercise20GLSubgroups F q => x.val) hP⟩
  · rintro ⟨P,hP⟩
    apply Quotient.sound
    change MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q) S T
    rw [Setoid.comm' (s:=MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q))]
    exact ⟨P,Subtype.ext hP⟩

private theorem criterionExercise20GLOrbitsHaveLine (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (diag : ∀ A : GL (Fin 2) F, A^q=1 →
      ∃ (P : GL (Fin 2) F) (d : Fin 2 → F),
        (↑(P*A*P⁻¹) : Matrix (Fin 2) (Fin 2) F)=Matrix.diagonal d)
    (S : criterionExercise20GLSubgroups F q) :
    ∃ z, MulAction.orbitRel (GL (Fin 2) F) (criterionExercise20GLSubgroups F q)
      (criterionExercise20RecognizeLineSubgroup q ω primitive z) S := by
  let : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let : IsCyclic S.val := isCyclic_of_prime_card S.property
  have root : IsPrimitiveRoot (ω : F) q := IsPrimitiveRoot.coe_units_iff.mpr primitive
  obtain ⟨s,hs⟩ := IsCyclic.exists_generator (α := S.val)
  have gen : zpowers s=⊤ := (Subgroup.eq_top_iff' _).mpr hs
  have order : orderOf s.val=q := (Subgroup.orderOf_coe s).trans
    ((orderOf_eq_card_of_zpowers_eq_top gen).trans S.property)
  have zp : zpowers s.val=S.val := by
    rw [← show S.val.subtype s=s.val from rfl, ← MonoidHom.map_zpowers, gen,
      Subgroup.map_top, S.val.range_subtype]
  have sPow : s.val^q=1 :=
    (congrArg (fun k : ℕ => s.val^k=1) order).mp (pow_orderOf_eq_one s.val)
  obtain ⟨P,d,hd⟩ := diag s.val sPow
  let A := P*s.val*P⁻¹
  have Aord : orderOf A=q := ((MulAut.conj P).orderOf_eq s.val).trans order
  have Apow : A^q=1 :=
    (congrArg (fun k : ℕ => A^k=1) Aord).mp (pow_orderOf_eq_one A)
  have dPower (t : Fin 2) : (d t)^q=1 := by
    have e := congrArg (fun x : GL (Fin 2) F => (x : Matrix (Fin 2) (Fin 2) F)) Apow
    rw [Units.val_pow_eq_pow_val, show A.val=Matrix.diagonal d from hd, Matrix.diagonal_pow] at e
    have eq := Matrix.diagonal_injective (e.trans Matrix.diagonal_one.symm)
    exact congrFun eq t
  obtain ⟨i,hi,di⟩ := root.eq_pow_of_pow_eq_one (dPower 0)
  obtain ⟨j,hj,dj⟩ := root.eq_pow_of_pow_eq_one (dPower 1)
  let u := (i : ZMod q)
  let v := (j : ZMod q)
  let f := criterionExercise20DiagonalMap q ω primitive.pow_eq_one
  have hA : A=f (Multiplicative.ofAdd (u,v)) := by
    apply Units.ext
    rw [show A.val=Matrix.diagonal d from hd, criterionExercise20DiagonalCoordinates q ω primitive.pow_eq_one]
    apply congrArg Matrix.diagonal
    funext k
    fin_cases k
    · change d 0=(ω : F)^u.val
      rw [show u.val=i from ZMod.val_natCast_of_lt hi]
      exact di.symm
    · change d 1=(ω : F)^v.val
      rw [show v.val=j from ZMod.val_natCast_of_lt hj]
      exact dj.symm
  have nv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    have eq : A=1 := hA.trans (by rw [h.1,h.2]; exact map_one f)
    rw [eq,orderOf_one] at Aord
    exact (Fact.out : q.Prime).ne_one Aord.symm
  let z := criterionExercise20Line q u v
  refine ⟨z,P,Subtype.ext ?_⟩
  change S.val.map (MulAut.conj P).toMonoidHom =
      criterionExercise20DiagonalSubgroup q ω primitive (criterionExercise20LineCoords q z).1
        (criterionExercise20LineCoords q z).2
  rw [← zp,MonoidHom.map_zpowers]
  change zpowers A = _
  rw [hA]
  exact (criterionExercise20DiagonalEquality q ω primitive u v _ _ nv
    (criterionExercise20CoordsNonzero q z)).mpr (criterionExercise20CoordsRoundtrip q z).symm

/-- Each conjugacy class of order-q subgroups corresponds to a swap orbit of projective lines. -/
noncomputable def criterionExercise20MatrixOrbitsByProjectiveLines
    (ω : Fˣ) (primitive : IsPrimitiveRoot ω q)
    (diag : ∀ A : GL (Fin 2) F, A^q=1 →
      ∃ (P : GL (Fin 2) F) (d : Fin 2 → F),
        (↑(P*A*P⁻¹) : Matrix (Fin 2) (Fin 2) F)=Matrix.diagonal d) :
    Quotient (MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q))) ≃
      CriterionExercise20Orbit F q := by
  let f : Quotient (MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q))) →
      CriterionExercise20Orbit F q :=
    Quotient.map' (criterionExercise20RecognizeLineSubgroup q ω primitive) fun _ _ h =>
      (criterionExercise20LineMapExact q ω primitive _ _).mp h
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    induction x using Quotient.inductionOn' with
    | _ s =>
      induction y using Quotient.inductionOn' with
      | _ t =>
        exact Quotient.sound ((criterionExercise20LineMapExact q ω primitive _ _).mpr
          (Quotient.exact he))
  · intro y
    induction y using Quotient.inductionOn' with
    | _ S =>
      obtain ⟨z,hz⟩ := criterionExercise20GLOrbitsHaveLine q ω primitive diag S
      exact ⟨Quotient.mk'' z, Quotient.sound hz⟩

end Exercise20Orbits

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.ProductHomomorphisms
open Subgroup
open scoped MatrixGroups

section Exercise20ProductCounts

private abbrev CriterionEx20Base (p : ℕ) := Multiplicative (Fin 2 → ZMod p)

private noncomputable def criterionExercise20ImagesAsMatrixOrbits
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Unit ⊕ CriterionExercise20Orbit (ZMod p) q ≃
      Quotient (criterionConjugateCyclicImagesSetoid (N:=CriterionEx20Base p) q) := by
  let G := MulAut (CriterionEx20Base p)
  let A := GL (Fin 2) (ZMod p)
  let Cyclic := criterionSmallCyclicImages (CriterionEx20Base p) q
  let ImageClass := Quotient (criterionConjugateCyclicImagesSetoid (N:=CriterionEx20Base p) q)
  let aut : G ≃* A := elementaryAutomorphismsByMatrices p 2
  let atS (S : criterionExercise20GLSubgroups (ZMod p) q) : Cyclic :=
    ⟨S.val.map aut.symm.toMonoidHom, isCyclic_of_prime_card
      ((Nat.card_congr (aut.symm.subgroupMap S.val).toEquiv).symm.trans S.property),
      dvd_of_eq ((Nat.card_congr (aut.symm.subgroupMap S.val).toEquiv).symm.trans S.property)⟩
  let zero : Cyclic := ⟨⊥,inferInstance, by rw [card_bot]; exact one_dvd _⟩
  have move {B C : Type} [Group B] [Group C] (e : B ≃* C) (P : B) (S : Subgroup B) :
      (S.map (MulAut.conj P).toMonoidHom).map e.toMonoidHom =
      (S.map e.toMonoidHom).map (MulAut.conj (e P)).toMonoidHom := by
    rw [Subgroup.map_map,Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro x
    simp [MulAut.conj_apply,map_mul,map_inv]
  let g : CriterionExercise20Orbit (ZMod p) q → ImageClass :=
    Quotient.map' atS (fun S T h => by
      have hh := (criterionExercise20OrbitRepresentativesEqual q S T).mp (Quotient.sound h)
      obtain ⟨P,hP⟩ := hh
      refine ⟨aut.symm P,?_⟩
      change (S.val.map aut.symm.toMonoidHom).map (MulAut.conj (aut.symm P)).toMonoidHom =
        T.val.map aut.symm.toMonoidHom
      rw [← move aut.symm P S.val, hP])
  let map : Unit ⊕ CriterionExercise20Orbit (ZMod p) q → ImageClass :=
    Sum.elim (fun _ => Quotient.mk'' zero) g
  have noBot (S : criterionExercise20GLSubgroups (ZMod p) q) :
      (Quotient.mk'' zero : ImageClass) ≠ Quotient.mk'' (atS S) := by
    intro bad
    obtain ⟨a,ha⟩ := Quotient.exact bad
    change (⊥ : Subgroup G).map (MulAut.conj a).toMonoidHom =
      S.val.map aut.symm.toMonoidHom at ha
    rw [Subgroup.map_bot] at ha
    have card := (Nat.card_congr (aut.symm.subgroupMap S.val).toEquiv).symm.trans S.property
    change Nat.card (S.val.map aut.symm.toMonoidHom)=q at card
    rw [← ha,card_bot] at card
    exact (Fact.out : q.Prime).ne_one card.symm
  have injective : Function.Injective g := by
    intro X Y h
    induction X using Quotient.inductionOn' with
    | _ S =>
      induction Y using Quotient.inductionOn' with
      | _ T =>
        obtain ⟨a,ha⟩ := Quotient.exact h
        apply (criterionExercise20OrbitRepresentativesEqual q S T).mpr
        refine ⟨aut a,?_⟩
        have eq := congrArg (fun U : Subgroup G => U.map aut.toMonoidHom) ha
        change ((S.val.map aut.symm.toMonoidHom).map (MulAut.conj a).toMonoidHom).map
          aut.toMonoidHom = (T.val.map aut.symm.toMonoidHom).map aut.toMonoidHom at eq
        rw [move aut a (S.val.map aut.symm.toMonoidHom)] at eq
        have inverse : aut.toMonoidHom.comp aut.symm.toMonoidHom = MonoidHom.id A :=
          MonoidHom.ext fun x => aut.apply_symm_apply x
        have back (U : Subgroup A) : (U.map aut.symm.toMonoidHom).map aut.toMonoidHom=U := by
          rw [Subgroup.map_map,inverse,Subgroup.map_id]
        rw [back S.val,back T.val] at eq
        exact eq
  apply Equiv.ofBijective map
  constructor
  · intro x y he
    rcases x with a|X <;> rcases y with b|Y
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · induction Y using Quotient.inductionOn' with
      | _ S => exact (noBot S he).elim
    · induction X using Quotient.inductionOn' with
      | _ S => exact (noBot S he.symm).elim
    · exact congrArg Sum.inr (injective he)
  · intro y
    induction y using Quotient.inductionOn' with
    | _ S =>
      rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp S.property.2 with one|eq
      · have hb := (Subgroup.eq_bot_iff_card S.val).mpr one
        exact ⟨.inl (),congrArg Quotient.mk'' (Subtype.ext hb.symm)⟩
      · let T : criterionExercise20GLSubgroups (ZMod p) q :=
          ⟨S.val.map aut.toMonoidHom,(Nat.card_congr (aut.subgroupMap S.val).toEquiv).symm.trans eq⟩
        refine ⟨.inr (Quotient.mk'' T),congrArg Quotient.mk'' (Subtype.ext ?_)⟩
        change (S.val.map aut.toMonoidHom).map aut.symm.toMonoidHom=S.val
        rw [Subgroup.map_map]
        have inverse : aut.symm.toMonoidHom.comp aut.toMonoidHom=MonoidHom.id G :=
          MonoidHom.ext fun x => aut.symm_apply_apply x
        rw [inverse,Subgroup.map_id]

private local instance (q : ℕ) [Fact q.Prime] :
    MulAction (SemiNamedC 2) (Option (ZMod q)) :=
  MulAction.compHom _ (criterionExercise20LineAction q)

theorem criterionExercise20MatrixOrbitCount (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (divides : q ∣ p-1) :
    Nat.card (CriterionExercise20Orbit (ZMod p) q) =
      Nat.card (Quotient (MulAction.orbitRel (SemiNamedC 2) (Option (ZMod q)))) := by
  obtain ⟨ω,root⟩ := criterionPrimitiveRootModPrime p q divides
  have qq : q.Prime := Fact.out
  let u := (root.isUnit qq.ne_zero).unit
  have prim : IsPrimitiveRoot u q := root.isUnit_unit qq.ne_zero
  exact (Nat.card_congr (criterionExercise20MatrixOrbitsByProjectiveLines q u prim
    (criterionOrderQMatrixConjugatesToDiagonal p q qq.pos divides))).symm

/-- Part (c) counts the semidirect products from the prime-order images and the trivial image. -/
theorem criterionExercise20ProductCountByMatrixForDistinctPrimes
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (ne : p ≠ q) :
    Nat.card (Quotient
      (criterionProductIsoSetoid (N:=CriterionEx20Base p) (H:=SemiNamedC q))) =
      1 + Nat.card (CriterionExercise20Orbit (ZMod p) q) := by
  have pp : p.Prime := Fact.out
  have qq : q.Prime := Fact.out
  let : NeZero p := ⟨pp.ne_zero⟩
  let : NeZero q := ⟨qq.ne_zero⟩
  have base : Nat.card (CriterionEx20Base p)=p^2 := by
    change Nat.card (Fin 2 → ZMod p)=p^2
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have actor : Nat.card (SemiNamedC q)=q := by
    change Nat.card (ZMod q)=q
    rw [Nat.card_eq_fintype_card,ZMod.card]
  have cop : (Nat.card (CriterionEx20Base p)).Coprime (Nat.card (SemiNamedC q)) := by
    rw [base,actor]
    exact ((Nat.coprime_primes pp qq).mpr ne).pow_left 2
  let iso := criterionOrbitsClassifyProducts
    (fun φ ψ => (criterionCoprimeWithPrimePowerActor φ ψ q 1 (actor.trans (pow_one q).symm) cop).mp)
  have gen : zpowers (semiNamedGen q)=⊤ := by
    apply top_unique
    intro x _
    refine ⟨x.toAdd.val,?_⟩
    change (semiNamedGen q)^((x.toAdd.val : ℕ) : ℤ)=x
    rw [zpow_natCast]
    change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod q))=x
    simp
  have order : orderOf (semiNamedGen q)=q := ZMod.addOrderOf_one q
  have images := criterionFiniteCyclicOrbitsByImages (N:=CriterionEx20Base p) (semiNamedGen q) gen
  rw [order] at images
  rw [← Nat.card_congr iso, Nat.card_congr images,
    ← Nat.card_congr (criterionExercise20ImagesAsMatrixOrbits p q),Nat.card_sum]
  simp

theorem criterionExercise20ProductCountByMatrix (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (divides : q ∣ p - 1) :
    Nat.card (Quotient
      (criterionProductIsoSetoid (N := CriterionEx20Base p) (H := SemiNamedC q))) =
      1 + Nat.card (CriterionExercise20Orbit (ZMod p) q) := by
  apply criterionExercise20ProductCountByMatrixForDistinctPrimes
  intro h
  rw [← h] at divides
  have hp := (Fact.out : p.Prime).two_le
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega : p - 1 < p)) divides

theorem criterionExercise20OddProductCount (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (divides : q ∣ p-1) (odd : Odd q) :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=CriterionEx20Base p) (H:=SemiNamedC q))) =
      (q+5)/2 := by
  rw [criterionExercise20ProductCountByMatrix p q divides, criterionExercise20MatrixOrbitCount p q divides,
    criterionExercise20ProjectiveOrbitCountOdd q odd]
  omega

theorem criterionExercise20TwoProductCount (p : ℕ) [Fact p.Prime] (odd : Odd p) :
    Nat.card (Quotient (criterionProductIsoSetoid (N:=CriterionEx20Base p) (H:=SemiNamedC 2)))=3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have divides : 2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k,by omega⟩
  rw [criterionExercise20ProductCountByMatrix p 2 divides,criterionExercise20MatrixOrbitCount p 2 divides,
    criterionExercise20ProjectiveOrbitCountTwo]

end Exercise20ProductCounts

end

section

open Subgroup
open Arche.Lessons.Products.ProductHomomorphisms
open Arche.Lessons.Products.SemidirectFamilies
open scoped MatrixGroups Pointwise

section NonsplitTorus

variable (p : ℕ) [Fact p.Prime]

/-- Multiplication by a nonzero element of the quadratic field, in a basis over the prime field. -/
noncomputable def criterionQuadraticFieldUnitMatrices :
    (GaloisField p 2)ˣ →* GL (Fin 2) (ZMod p) :=
  Units.map ((LinearMap.toMatrixAlgEquiv
    (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2)
      (GaloisField.finrank p (by decide : (2 : ℕ) ≠ 0)))).toMonoidHom.comp
    (Algebra.lmul (ZMod p) (GaloisField p 2)).toMonoidHom)

theorem criterionQuadraticFieldUnitMatricesInjective :
    Function.Injective (criterionQuadraticFieldUnitMatrices p) := by
  apply Units.map_injective
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2)
    (GaloisField.finrank p (by decide : (2 : ℕ) ≠ 0))
  intro a c h
  change LinearMap.toMatrixAlgEquiv b (Algebra.lmul (ZMod p) (GaloisField p 2) a) =
    LinearMap.toMatrixAlgEquiv b (Algebra.lmul (ZMod p) (GaloisField p 2) c) at h
  exact Algebra.lmul_injective ((LinearMap.toMatrixAlgEquiv b).injective h)

theorem criterionQuadraticFieldCyclicMatrixSubgroup :
    IsCyclic (criterionQuadraticFieldUnitMatrices p).range ∧
      Nat.card (criterionQuadraticFieldUnitMatrices p).range = p ^ 2 - 1 := by
  let e := MonoidHom.ofInjective (criterionQuadraticFieldUnitMatricesInjective p)
  refine ⟨e.isCyclic.mp inferInstance, (Nat.card_congr e.toEquiv).symm.trans ?_⟩
  rw [Nat.card_units, GaloisField.card p 2 (by decide)]

theorem criterionGLTwoFactorCard :
    Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p * (p - 1)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Matrix.card_GL_field 2, Fin.prod_univ_two, ZMod.card]
  change (p ^ 2 - p ^ 0) * (p ^ 2 - p ^ 1) = _
  rw [pow_zero, pow_one, pow_two]
  congr 1
  rw [Nat.mul_sub_left_distrib, mul_one]

variable (q : ℕ) [Fact q.Prime]

theorem criterionOddPrimeDividingPlusOne (h : q ∣ p + 1) (odd : Odd q) :
    ¬ q ∣ p ∧ ¬ q ∣ p - 1 ∧ q ∣ p ^ 2 - 1 := by
  have pp : p.Prime := Fact.out
  have qq : q.Prime := Fact.out
  have hp := pp.two_le
  have notp : ¬q ∣ p := by
    intro hpq
    have d := Nat.dvd_sub h hpq
    exact qq.not_dvd_one (by simpa using d)
  have notpred : ¬q ∣ p - 1 := by
    intro hd
    have d := Nat.dvd_sub h hd
    have two : p + 1 - (p - 1) = 2 := by omega
    rw [two] at d
    rcases (Nat.dvd_prime Nat.prime_two).mp d with eq | eq
    · exact qq.ne_one eq
    · rw [eq] at odd
      exact (by decide : ¬ Odd (2 : ℕ)) odd
  have factor : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
    have hmul : (p + 1) * p = p * p + p := by ring
    rw [hmul]
    omega
  exact ⟨notp, notpred, factor ▸ dvd_mul_of_dvd_left h (p - 1)⟩

theorem criterionQuadraticSubgroupContainsSylow (h : q ∣ p + 1) (odd : Odd q) :
    ∃ S : Sylow q (GL (Fin 2) (ZMod p)),
      (S : Subgroup _) ≤ (criterionQuadraticFieldUnitMatrices p).range ∧ IsCyclic S := by
  let T := (criterionQuadraticFieldUnitMatrices p).range
  let : IsCyclic T := (criterionQuadraticFieldCyclicMatrixSubgroup p).1
  have cardT : Nat.card T = p ^ 2 - 1 := (criterionQuadraticFieldCyclicMatrixSubgroup p).2
  obtain ⟨np, nm, _⟩ := criterionOddPrimeDividingPlusOne p q h odd
  let V : Sylow q T := Classical.choice inferInstance
  let S := (V : Subgroup T).map T.subtype
  have cardS : Nat.card S = Nat.card V := by
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective (V : Subgroup T) T.subtype Subtype.val_injective).toEquiv).symm
  have factor : (Nat.card (GL (Fin 2) (ZMod p))).factorization q = (Nat.card T).factorization q := by
    have qq : q.Prime := Fact.out
    have nonzero : p * (p - 1) ≠ 0 := by
      have hp := (Fact.out : p.Prime).two_le
      exact mul_ne_zero (by omega) (by omega)
    rw [criterionGLTwoFactorCard, ← cardT, Nat.factorization_mul Nat.card_pos.ne' nonzero,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (mt qq.dvd_mul.mp (not_or.mpr ⟨np,nm⟩)),
      add_zero]
  let W := Sylow.ofCard S (by rw [cardS, V.card_eq_multiplicity, ← factor])
  refine ⟨W, ?_, ?_⟩
  · exact (Subgroup.map_le_iff_le_comap.mpr fun x _ => x.property)
  · change IsCyclic S
    exact isCyclic_of_surjective (Subgroup.equivMapOfInjective
      (V : Subgroup T) T.subtype Subtype.val_injective) (MulEquiv.surjective _)

theorem criterionQuadraticCaseCyclicSylow (h : q ∣ p + 1) (odd : Odd q)
    (S : Sylow q (GL (Fin 2) (ZMod p))) : IsCyclic S := by
  obtain ⟨T, _, cyclic⟩ := criterionQuadraticSubgroupContainsSylow p q h odd
  let : IsCyclic T := cyclic
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin 2) (ZMod p)) T S
  have equiv := (MulAut.conj g).subgroupMap (T : Subgroup _)
  have same := congrArg Sylow.toSubgroup hg
  exact same ▸ equiv.isCyclic.mp inferInstance

theorem criterionQuadraticCasePrimeSubgroupClassCount
    (divides : q ∣ p + 1) (odd : Odd q) :
    Nat.card (CriterionExercise20Orbit (ZMod p) q) = 1 := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let A := GL (Fin 2) (ZMod p)
  have dvd : q ∣ Nat.card A := by
    change q ∣ Nat.card (GL (Fin 2) (ZMod p))
    rw [criterionGLTwoFactorCard]
    exact dvd_mul_of_dvd_left (criterionOddPrimeDividingPlusOne p q divides odd).2.2 _
  obtain ⟨P, hp⟩ := Sylow.exists_subgroup_card_pow_prime (G := A) q (n := 1) (by simpa using dvd)
  let x : CriterionExercise20Orbit (ZMod p) q := Quotient.mk'' ⟨P, by simpa using hp⟩
  let f : Unit → CriterionExercise20Orbit (ZMod p) q := fun _ => x
  have onto : Function.Surjective f := by
    intro S
    induction S using Quotient.inductionOn' with
    | _ S =>
      refine ⟨(), (criterionExercise20OrbitRepresentativesEqual q _ _).mpr ?_⟩
      exact criterionPrimeSubgroupsConjugateWithCyclicSylow q
        (criterionQuadraticCaseCyclicSylow p q divides odd) P S.val (by simpa using hp) S.property
  have e := Equiv.ofBijective f ⟨fun _ _ _ => Subsingleton.elim _ _, onto⟩
  exact (Nat.card_congr e).symm.trans (by simp)

theorem criterionExercise20PlusOneProductCount
    (divides : q ∣ p + 1) (odd : Odd q) :
    Nat.card (Quotient
      (criterionProductIsoSetoid (N := CriterionEx20Base p) (H := Multiplicative (ZMod q)))) = 2 := by
  have ne : p ≠ q := by
    intro h
    exact (criterionOddPrimeDividingPlusOne p q divides odd).1 (h ▸ dvd_rfl)
  rw [criterionExercise20ProductCountByMatrixForDistinctPrimes p q ne,
    criterionQuadraticCasePrimeSubgroupClassCount p q divides odd]

end NonsplitTorus

end

end Arche.Lessons.Products.SemidirectIsomorphismCriterion
