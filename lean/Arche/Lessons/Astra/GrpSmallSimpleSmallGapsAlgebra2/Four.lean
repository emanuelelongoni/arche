import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Enlargement
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Normalizer

/-! Step 4 and grp.small-simple.four-group.proof. The normalizer image acts freely on t and has the order of the set of nonidentity elements. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Four

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared Normalizer


variable {G : Type*} [Group G] [Finite G] {t : G}

theorem transitive (ht : orderOf t = 2) (sz : Nat.card (C t) = 4)
    (three : Nat.card (imageAut (C t)) = 3) :
    ∀ x ∈ C t, x ≠ 1 → IsConj t x := by
  let S := C t
  let a : S := ⟨t,memC t⟩
  let A := imageAut S
  let f (m : A) := m.val a
  have fix (m : A) (h : f m = a) : m = 1 := by
    rcases m with ⟨m,⟨g,rfl⟩⟩
    have e : g.val * t * g.val⁻¹ = t := congrArg Subtype.val h
    have mem : g.val ∈ C t := mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp e)
    apply Subtype.ext
    change S.normalizerMonoidHom g = 1
    rw [← MonoidHom.mem_ker, normalizerMonoidHom_ker]
    have se : Subgroup.centralizer (S : Set G) = S := self_c sz
    rw [se]
    exact mem
  have inj : Injective f := by
    intro x y e
    symm
    apply inv_mul_eq_one.mp
    apply fix
    change y.val.symm (x.val a) = a
    change x.val a = y.val a at e
    rw [e,MulEquiv.symm_apply_apply]
  have sub : range f ⊆ {x : S | x ≠ 1} := by
    rintro _ ⟨x,rfl⟩ h
    have e : a = 1 := x.val.injective (h.trans (map_one x.val).symm)
    exact (orderOf_eq_prime_iff.mp ht).2 (congrArg Subtype.val e)
  have covers := eq_of_subset_of_ncard_le sub (by
    rw [ncard_range_of_injective inj,nonidentity (G := S) sz]; exact three.ge)
  intro x hx ne
  obtain ⟨⟨m,g,rfl⟩,eq⟩ := covers.symm.subset (show (⟨x,hx⟩ : S) ∈ {x : S | x ≠ 1} from
    fun h => ne (congrArg Subtype.val h))
  exact isConj_iff.mpr ⟨g.val,congrArg Subtype.val eq⟩

theorem all_involutions (T : Sylow 2 G) (eq : T.toSubgroup = C t)
    (act : ∀ x ∈ C t, x ≠ 1 → IsConj t x) (x : G) (hx : orderOf x = 2) :
    IsConj t x := by
  have p : IsPGroup 2 (zpowers x) := IsPGroup.of_card (n := 1) ((Nat.card_zpowers x).trans hx)
  obtain ⟨U,le⟩ := p.exists_le_sylow
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G U T
  have mem : g*x*g⁻¹ ∈ C t := by
    rw [← eq,← hg]
    exact ⟨x,le (mem_zpowers x),rfl⟩
  have c := isConj_iff.mpr (show ∃ u : G, u*x*u⁻¹ = g*x*g⁻¹ from ⟨g,rfl⟩)
  have ne : g*x*g⁻¹ ≠ 1 := fun e => (orderOf_eq_prime_iff.mp hx).2
    (isConj_one_left.mp (e ▸ c))
  exact (act _ mem ne).trans c.symm

theorem certificate [IsSimpleGroup G] (na : ¬ IsMulCommutative G) (ht : orderOf t = 2)
    (sz : Nat.card (C t) = 4) :
    (∃ T : Sylow 2 G, T.toSubgroup = C t) ∧ Nonempty (C t ≃* Klein) ∧
    (∀ x y : G, orderOf x = 2 → orderOf y = 2 → IsConj x y) ∧
    (∀ x ∈ C t, x ≠ 1 → C x = C t) ∧ Nat.card (normalizer (C t : Set G)) = 12 := by
  have syl := Enlargement.sylow na ht sz
  obtain ⟨k,iso,n,ord⟩ := Normalizer.action na sz syl
  have act := transitive ht sz n
  obtain ⟨T,eq⟩ := syl
  have all := all_involutions T eq act
  refine ⟨⟨T,eq⟩,iso,fun x y hx hy => (all x hx).symm.trans (all y hy),?_,ord⟩
  intro x hx ne
  symm
  apply eq_of_le_of_card_ge _ (cardC (act x hx ne)).symm.le
  intro y hy
  exact mem_centralizer_singleton_iff.mpr
    (((self_c sz).symm.le hy) x hx).symm

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Four
