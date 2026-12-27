import Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings

namespace Arche.Lessons.Astra.ProductsSemidirectFamilies1.Four

open Equiv Subgroup Arche.Lessons.CertFour.PermSmall
open Shared KleinFour S4ModV
open Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings
open scoped Pointwise

abbrev C := zpowers c123
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def Result : Prop :=
  V.Normal ∧ V ≤ A 4 ∧ VA.Normal ∧ V.IsComplement' S ∧ VA.IsComplement' C ∧
  Nonempty ((Perm (Fin 4) ⧸ V) ≃* Perm (Fin 3)) ∧
  Nonempty ((A 4 ⧸ VA) ≃* Multiplicative (ZMod 3))

lemma cardC : Nat.card C = 3 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

lemma inS : C ≤ S.subgroupOf (A 4) :=
  zpowers_le.mpr (show c123.val 3 = 3 from c123_apply.2.2.2)

lemma misses (h : Disjoint V S) : Disjoint VA C := by
  apply disjoint_iff.mpr
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have m : g.val ∈ V ⊓ S := ⟨hg.1,inS hg.2⟩
  rw [disjoint_iff.mp h] at m
  exact Subtype.ext (Subgroup.mem_bot.mp m)

/-- The finite criterion, since a nonidentity double transposition moves the fourth point. -/
theorem stabiliser : Result := by
  obtain ⟨W,_,rfl,hw,_,_,_,norm,ev,_,_⟩ := byWholeClass
  have disj : Disjoint V S := disjoint_iff.mpr ((inf_comm V S).trans S_inf_V)
  have s : V.IsComplement' S := isComplement'_of_card_mul_and_disjoint
    (by rw [hw,card_S,card_S4]) disj
  have a : VA.IsComplement' C := isComplement'_of_card_mul_and_disjoint
    (by rw [card_VA,cardC,card_A4]) (misses disj)
  obtain ⟨e⟩ := S_copy
  exact ⟨norm,ev,Subgroup.normal_subgroupOf,s,a,⟨s.symm.QuotientMulEquiv.trans e.symm⟩,
    ⟨a.symm.QuotientMulEquiv.trans (mulEquivOfPrimeCardEq cardC (Nat.card_zmod 3))⟩⟩

/-- On the stabiliser, the partner of 4 simply moves by the original permutation. -/
lemma partner_moves (g : S) (p : Pairing) : v (φ g.val p) 3 = g.val (v p 3) := by
  have h : g.val⁻¹ 3 = 3 := MulAction.mem_stabilizer_iff.mp (S.inv_mem g.property)
  rw [ZooSymmetricGroupS41.Pairings.conj,Perm.mul_apply,Perm.mul_apply,h]

lemma restriction : Function.Bijective (φ.comp S.subtype) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [card_S,card_symPairing]⟩
  intro g h e
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i = 3
  · subst i
    exact (show g.val 3 = 3 from g.property).trans (show h.val 3 = 3 from h.property).symm
  have all : ∀ j : Fin 4, j ≠ 3 → ∃ p : Pairing, v p 3 = j := by decide +kernel
  obtain ⟨p,rfl⟩ := all i hi
  rw [← partner_moves,← partner_moves]
  exact congrArg (fun t : Perm Pairing => v (t p) 3) e

lemma even_part : S.subgroupOf (A 4) = C := by
  refine (Subgroup.eq_of_le_of_card_ge inS ?_).symm
  rw [cardC, Nat.card_eq_fintype_card]
  decide +kernel

lemma kernel (onto : Function.Surjective φ) : φ.ker = V := by
  have h := φ.ker.card_mul_index
  rw [Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ onto).toEquiv,
    card_S4,card_symPairing] at h
  exact (Subgroup.eq_of_le_of_card_ge V_le_ker (by rw [card_V]; omega)).symm

/-- Lift the permutation of the three pairings by a permutation fixing 4.
The residual factor lies in the kernel, and the lift is even for even inputs. -/
theorem pairings : Result := by
  have onto : Function.Surjective φ := by
    intro t
    obtain ⟨g,rfl⟩ := restriction.surjective t
    exact ⟨g.val,rfl⟩
  have ker := kernel onto
  have dj : Disjoint V S := by
    apply disjoint_iff.mpr
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g hg
    have hv := hg.1
    rw [← ker] at hv
    have e : (φ.comp S.subtype) ⟨g,hg.2⟩ = (φ.comp S.subtype) 1 :=
      (MonoidHom.mem_ker.mp hv).trans (map_one _).symm
    exact congrArg Subtype.val (restriction.injective e)
  have split (g : Perm (Fin 4)) : ∃ b ∈ V, ∃ t ∈ S, b * t = g := by
    obtain ⟨t,ht⟩ := restriction.surjective (φ g)
    change φ t.val = φ g at ht
    refine ⟨g * t.val⁻¹,?_,t.val,t.property,inv_mul_cancel_right _ _⟩
    rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ht,mul_inv_cancel]
  have s : V.IsComplement' S :=
    isComplement'_of_disjoint_and_mul_eq_univ dj (Set.eq_univ_iff_forall.mpr split)
  have alt (g : A 4) : ∃ b ∈ VA, ∃ t ∈ C, b * t = g := by
    obtain ⟨b,hb,t,ht,e⟩ := split g.val
    have h : t ∈ A 4 := by
      rw [show t = b⁻¹ * g.val by rw [← e,inv_mul_cancel_left]]
      exact mul_mem (inv_mem (V_le hb)) g.property
    refine ⟨⟨b,V_le hb⟩,hb,⟨t,h⟩,?_,Subtype.ext e⟩
    rw [← even_part]; exact ht
  have a : VA.IsComplement' C :=
    isComplement'_of_disjoint_and_mul_eq_univ (misses dj) (Set.eq_univ_iff_forall.mpr alt)
  obtain ⟨p⟩ := symPairing
  let f := φ.comp (A 4).subtype
  have k : f.ker = VA := by
    ext g
    change g.val ∈ φ.ker ↔ g.val ∈ V
    rw [ker]
  have r : (f.comp C.subtype).range = f.range := by
    refine le_antisymm (fun _ ⟨t,ht⟩ => ⟨t.val,ht⟩) ?_
    rintro _ ⟨g,rfl⟩
    obtain ⟨b,hb,t,ht,rfl⟩ := alt g
    have z : f b = 1 := MonoidHom.mem_ker.mp (k.symm ▸ hb)
    exact ⟨⟨t,ht⟩,by rw [map_mul,z,one_mul]; rfl⟩
  have inj : Function.Injective (f.comp C.subtype) := by
    rw [injective_iff_map_eq_one]
    intro t ht
    have mt : t.val ∈ f.ker := ht
    rw [k] at mt
    have m : t.val ∈ VA ⊓ C := ⟨mt,t.property⟩
    rw [disjoint_iff.mp (misses dj)] at m
    exact Subtype.ext (Subgroup.mem_bot.mp m)
  have card : Nat.card f.range = 3 := by
    rw [← r,← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,cardC]
  have norm : V.Normal := ker ▸ MonoidHom.normal_ker φ
  exact ⟨norm,V_le,Subgroup.normal_subgroupOf,s,a,
    ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      ((QuotientGroup.quotientKerEquivOfSurjective φ onto).trans p)⟩,
    ⟨(QuotientGroup.quotientMulEquivOfEq k.symm).trans
      ((QuotientGroup.quotientKerEquivRange f).trans
        (mulEquivOfPrimeCardEq card (Nat.card_zmod 3)))⟩⟩

end Arche.Lessons.Astra.ProductsSemidirectFamilies1.Four
