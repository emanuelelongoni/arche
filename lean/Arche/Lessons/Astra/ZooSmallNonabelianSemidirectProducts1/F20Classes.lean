import Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Classes

open Arche.Lessons.Linear.AffineLineSubgroups SemidirectProduct Subgroup
open Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine (f)
open scoped commutatorElement

noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5

def translations : Set (G 5) := tr '' ({0} : Set F)ᶜ

lemma translation (s : F) (hs : s ≠ 0) : conjugatesOf (tr s) = translations := by
  ext g
  change IsConj (tr s) g ↔ _
  rw [isConj_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,mul_ne_zero x.right.ne_zero hs,(Affine.trans x.right x.left.toAdd s).symm⟩
  · rintro ⟨t,ht,rfl⟩
    let u := Units.mk0 (t/s) (div_ne_zero (show t ≠ 0 from ht) hs)
    refine ⟨f u 0,?_⟩
    rw [Affine.trans,show u.val = t/s by rfl,div_mul_cancel₀ _ hs]

lemma translationSize : translations.ncard = 4 := by
  have inj : Function.Injective (tr (p := 5)) :=
    fun _ _ e => congrArg (fun x : G 5 => x.left.toAdd) e
  rw [translations,Set.ncard_image_of_injective _ inj,Set.ncard_compl,Set.ncard_singleton,
    Nat.card_zmod]

lemma other (c : Fˣ) (k : F) (hc : c ≠ 1) :
    conjugatesOf (f c k) = Set.range (f c) := by
  ext g
  change IsConj (f c k) g ↔ _
  rw [isConj_iff]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(x*f c k*x⁻¹).left.toAdd,SemidirectProduct.ext rfl ?_⟩
    change c = mult (x*f c k*x⁻¹)
    rw [map_mul,map_mul,map_inv,show mult (f c k) = c by rfl,mul_comm (mult x),
      mul_inv_cancel_right]
  · rintro ⟨l,rfl⟩
    have hn : 1 - c.val ≠ 0 := sub_ne_zero.mpr (fun e => hc (Units.ext e.symm))
    refine ⟨tr ((l-k)/(1-c.val)),?_⟩
    rw [Affine.shift,mul_div_cancel₀ _ hn,add_sub_cancel]

lemma otherSize (c : Fˣ) : (Set.range (f c)).ncard = 5 := by
  have inj : Function.Injective (f c) := fun _ _ e =>
    congrArg (fun x : G 5 => x.left.toAdd) e
  rw [Set.ncard_range_of_injective inj,Nat.card_zmod]

lemma singleton (x : G 5) (hx : x ∈ center (G 5)) : conjugatesOf x = {x} := by
  ext g
  change IsConj x g ↔ g = x
  rw [isConj_iff]
  constructor
  · rintro ⟨y,rfl⟩
    rw [mem_center_iff.mp hx y,mul_inv_cancel_right]
  · rintro rfl
    exact ⟨1,by simp⟩

lemma centre : center (G 5) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro ⟨k,c⟩ h
  have e : (conjugatesOf (f c k.toAdd)).ncard = 1 := by
    rw [singleton (f c k.toAdd) h,Set.ncard_singleton]
  by_cases hc : c = 1
  · subst c
    change (conjugatesOf (tr k.toAdd)).ncard = 1 at e
    by_cases hk : k.toAdd = 0
    · exact mem_bot.mpr (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hk) rfl)
    rw [translation _ hk,translationSize] at e
    contradiction
  rw [other _ _ hc,otherSize] at e
  contradiction

def two : Fˣ := ⟨2,3,by decide,by decide⟩

lemma derived : commutator (G 5) = T 5 := by
  apply le_antisymm
  · exact (Group.Abelianization.commutator_le_ker mult)
  · have eq : ⁅f two 0,tr (1 : F)⁆ = tr 1 := by
      rw [commutatorElement_def,Affine.trans,mul_one]
      change tr (2 : F) * (tr 1)⁻¹ = tr 1
      rw [mul_inv_eq_iff_eq_mul]
      unfold tr
      rw [← map_mul, ← ofAdd_add,one_add_one_eq_two]
    have h : tr (1 : F) ∈ commutator (G 5) := eq ▸
      (commutator_mem_commutator (mem_top (f two 0)) (mem_top (tr (1 : F))))
    intro g hg
    have e : tr (1 : F)^g.left.toAdd.val = g := by
      unfold tr
      rw [← map_pow,← ofAdd_nsmul,nsmul_one,ZMod.natCast_zmod_val]
      exact SemidirectProduct.ext rfl (show g.right = 1 from hg).symm
    exact e ▸ Subgroup.pow_mem _ h _

lemma identity : conjugatesOf (1 : G 5) = {1} := singleton _ (one_mem _)

lemma five : (Set.range (conjugatesOf : G 5 → Set (G 5))).ncard = 5 := by
  let u := fun c : Fˣ => Set.range (f c)
  let U := u '' ({1} : Set Fˣ)ᶜ
  have eq : Set.range (conjugatesOf : G 5 → Set (G 5)) = insert {1} (insert translations U) := by
    ext B
    constructor
    · rintro ⟨⟨k,c⟩,rfl⟩
      by_cases hc : c = 1
      · subst c
        change conjugatesOf (tr k.toAdd) ∈ _
        by_cases hk : k.toAdd = 0
        · rw [hk]
          exact .inl identity
        exact .inr (.inl (translation _ hk))
      change conjugatesOf (f c k.toAdd) ∈ _
      exact .inr (.inr ⟨c,hc,(other c _ hc).symm⟩)
    · rintro (rfl|rfl|⟨c,hc,rfl⟩)
      · exact ⟨_,identity⟩
      · exact ⟨_,translation 1 one_ne_zero⟩
      · exact ⟨_,other c 0 hc⟩
  have count : U.ncard = 3 := by
    have hi : Function.Injective u := by
      intro c d e
      have h : f c 0 ∈ u c := ⟨_,rfl⟩
      rw [e] at h
      obtain ⟨k,he⟩ := h
      exact congrArg mult he.symm
    unfold U
    rw [Set.ncard_image_of_injective _ hi,Set.ncard_compl,Set.ncard_singleton,
      Affine.units]
  have ne : translations ∉ U := by
    rintro ⟨c,_,e⟩
    have h := translationSize
    rw [← e,show (u c).ncard = 5 from otherSize c] at h
    contradiction
  have one : ({1} : Set (G 5)) ∉ insert translations U := by
    rintro (e|⟨c,_,e⟩)
    · have h := translationSize
      rw [← e,Set.ncard_singleton] at h
      contradiction
    · have h : (u c).ncard = 5 := otherSize c
      rw [e,Set.ncard_singleton] at h
      contradiction
  have hu : U.Finite := Set.toFinite _
  rw [eq,Set.ncard_insert_of_notMem one (hu.insert _),Set.ncard_insert_of_notMem ne hu,count]

def Claim : Prop :=
  conjugatesOf (1 : G 5) = {1} ∧
  (∀ s : F, s ≠ 0 → conjugatesOf (tr s) = translations) ∧ translations.ncard = 4 ∧
  (∀ c : Fˣ, c ≠ 1 ↔ c.val = 2 ∨ c.val = 3 ∨ c.val = 4) ∧
  (∀ c : Fˣ, c ≠ 1 → ∀ k, conjugatesOf (f c k) = Set.range (f c) ∧
    (Set.range (f c)).ncard = 5) ∧
  (Set.range (conjugatesOf : G 5 → Set (G 5))).ncard = 5 ∧
  Nat.card (G 5) = 1+4+5+5+5 ∧ center (G 5) = ⊥ ∧ commutator (G 5) = T 5 ∧
  Nonempty ((G 5 ⧸ T 5) ≃* Fˣ) ∧ IsCyclic (G 5 ⧸ T 5) ∧ Nat.card (G 5 ⧸ T 5) = 4

theorem certificate : Claim := by
  let e : (G 5 ⧸ T 5) ≃* Fˣ := QuotientGroup.quotientKerEquivOfSurjective mult rightHom_surjective
  exact ⟨identity,translation,translationSize,by decide,fun c hc k => ⟨other c k hc,otherSize c⟩,
    five,Affine.allSize,centre,derived,⟨e⟩,isCyclic_of_surjective e.symm e.symm.surjective,
    (Nat.card_congr e.toEquiv).trans Affine.units⟩

end
end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Classes
