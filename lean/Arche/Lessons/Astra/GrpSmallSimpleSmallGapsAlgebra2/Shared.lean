import Mathlib
import Arche.Lessons.PGroups.PCentre
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Abelian

/-! Centralisers and conjugacy, in the group and in an arbitrary subgroup. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2


abbrev Klein := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

variable {G H : Type*} [Group G] [Group H] {x y : G}

abbrev C (x : G) := Subgroup.centralizer ({x} : Set G)

theorem memC (x : G) : x ∈ C x := mem_centralizer_singleton_iff.mpr rfl

theorem order_conj (h : IsConj x y) : orderOf x = orderOf y := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact ((MulAut.conj g).orderOf_eq x).symm

theorem order_val {K : Subgroup G} (a : K) : orderOf a.val = orderOf a :=
  orderOf_injective K.subtype K.subtype_injective a

theorem conj_map (f : G →* H) (h : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f g,by rw [map_mul,map_mul,map_inv]⟩

theorem orbit (x : G) : (conjugatesOf x).ncard * Nat.card (C x) = Nat.card G := by
  rw [← index_centralizer_eq_ncard]
  exact (C x).index_mul_card

theorem cardC [Finite G] (h : IsConj x y) : Nat.card (C x) = Nat.card (C y) := by
  have e := orbit x
  rw [h.conjugatesOf_eq] at e
  apply Nat.eq_of_mul_eq_mul_left ((ncard_pos (toFinite _)).mpr
    (show (conjugatesOf y).Nonempty from ⟨y,IsConj.refl y⟩))
  exact e.trans (orbit y).symm

theorem local_le [Finite G] {K : Subgroup G} (a : K) : Nat.card (C a) ≤ Nat.card (C a.val) := by
  let f : C a → C a.val := fun b =>
    ⟨b.val.val, mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mem_centralizer_singleton_iff.mp b.property).eq)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun b : C a.val => b.val) h)))

theorem invol {x : G} (h : orderOf x = 2) : x * x = 1 := by
  rw [← sq,← h,pow_orderOf_eq_one]

theorem inv_self {x : G} (h : orderOf x = 2) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (invol h)

theorem comm_of_mul {x y : G} (a : orderOf x = 2) (b : orderOf y = 2)
    (d : orderOf (x * y) = 2) : y * x = x * y := by
  have e := inv_self d
  rwa [mul_inv_rev, inv_self a, inv_self b] at e

theorem klein [Finite G] (size : Nat.card G = 4) (all : ∀ x : G, x ≠ 1 → orderOf x = 2) :
    IsKleinFour G ∧ Nonempty (G ≃* Klein) := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  have ex : Monoid.exponent G = 2 := by
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr ?_)
      ((all a ha) ▸ Monoid.order_dvd_exponent a)
    intro x
    by_cases h : x = 1
    · simp [h]
    · rw [← all x h,pow_orderOf_eq_one]
  refine ⟨⟨size,ex⟩,(PgroupsOrderPSquared1.Abelian.two_normal
    (p := 2) (G := G) size).2 ?_⟩
  intro x
  by_cases h : x = 1
  · simp [h]
  · rw [all _ h]; decide

theorem nonidentity [Finite G] (size : Nat.card G = 4) :
    {x : G | x ≠ 1}.ncard = 3 := by
  have eq : {x : G | x ≠ 1} = univ \ {1} := by ext; simp
  rw [eq,ncard_sdiff_singleton_of_mem (mem_univ _),ncard_univ,size]

theorem other_element [Finite G] (size : Nat.card G = 4) {a : G} (ha : a ≠ 1) :
    ∃ b : G, b ≠ 1 ∧ b ≠ a := by
  have h := ncard_sdiff_singleton_of_mem (show a ∈ {x : G | x ≠ 1} from ha)
  rw [nonidentity size] at h
  obtain ⟨b,b1,b2⟩ := (ncard_pos (toFinite _)).mp (show 0 < ({x : G | x ≠ 1} \ {a}).ncard by omega)
  exact ⟨b,b1,b2⟩

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared
