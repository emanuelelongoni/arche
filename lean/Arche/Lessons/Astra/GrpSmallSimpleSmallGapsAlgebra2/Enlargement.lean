import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Cosets
import Arche.Lessons.Astra.GrpFusionSmallGapsAlgebra1.Transfer

/-! Step 2. Pull back every order-two subgroup of the derived quotient and apply the simple-group clause of Thompson transfer. This treats both of the other cosets at once. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Enlargement

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared Cosets


variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {t : G}

omit [Finite G] [IsSimpleGroup G] in
theorem rel {T : Subgroup G} (M : Subgroup T) :
    (M.map T.subtype).relIndex T = M.index := by
  change ((M.map T.subtype).comap T.subtype).index = _
  rw [comap_map_eq_self_of_injective T.subtype_injective]

omit [IsSimpleGroup G] in
theorem two_points (t : G) (ht : orderOf t = 2) : (zpowers t : Set G) = {1,t} := by
  have ne := (orderOf_eq_prime_iff.mp ht).2
  symm
  apply eq_of_subset_of_ncard_le (insert_subset (one_mem _)
    (singleton_subset_iff.mpr (mem_zpowers _)))
  rw [ncard_pair ne.symm, ← Nat.card_coe_set_eq]
  exact (Nat.card_zpowers t).trans ht |>.le

theorem reached (na : ¬ IsMulCommutative G) (ht : orderOf t = 2) (sz : Nat.card (C t) = 4)
    (T : Sylow 2 G) (big : 8 ≤ Nat.card T) (four : (D T).index = 4)
    (u : T) (ne : proj u ≠ 1) : IsConj t (u : G) := by
  have k := (Cosets.quotient T.isPGroup big four).1
  have ord : orderOf (proj u) = 2 := (orderOf_eq_two_iff k.exponent_two).mpr ne
  let H := zpowers (proj u)
  have hi : H.index = 2 := by
    have e := H.card_mul_index.trans k.card_four
    rw [show Nat.card H = 2 from (Nat.card_zpowers _).trans ord] at e
    omega
  let M := H.comap proj
  have mi : (M.map T.toSubgroup.subtype).relIndex T.toSubgroup = 2 :=
    (rel M).trans ((index_comap_of_surjective H proj_onto).trans hi)
  obtain ⟨g,y,hy,eq⟩ := (GrpFusionSmallGapsAlgebra1.Transfer.certificate
    T _ (map_subtype_le M) mi t ht).2 inferInstance na
  have c : IsConj t (y : G) := isConj_iff.mpr ⟨g⁻¹,by rw [inv_inv]; exact eq.symm⟩
  have small : Nat.card (C y) ≤ 4 :=
    (local_le y).trans_eq ((cardC c).symm.trans sz)
  have n : y ≠ 1 := by
    intro e
    have bad : t = 1 := isConj_one_left.mp (by simpa only [e, coe_one] using c)
    exact (orderOf_eq_prime_iff.mp ht).2 bad
  have exist := outside T.isPGroup big small n
  change proj y ∈ (zpowers (proj u) : Set (Ab T)) at hy
  rw [two_points _ ord] at hy
  have same : proj y = proj u := (mem_insert_iff.mp hy).resolve_left exist
  apply c.trans
  apply conj_map T.toSubgroup.subtype
  change u ∈ conjugatesOf y
  rw [(full T.isPGroup big small).2.2]
  exact same.symm

omit [IsSimpleGroup G] in
theorem four_cosets (h : IsPGroup 2 G) (big : 8 ≤ Nat.card G) (four : (D G).index = 4)
    (x : G) (nx : proj x ≠ 1) (cx : Nat.card (C x) ≤ 4)
    (invols : ∀ u : G, proj u ≠ 1 → orderOf u = 2) : False := by
  have k := (Cosets.quotient h big four).1
  obtain ⟨a,ha,ax⟩ := other_element k.card_four nx
  obtain ⟨y,rfl⟩ := proj_onto a
  have nxy : proj (x*y) ≠ 1 := by
    rw [map_mul]
    intro e
    exact ax ((inv_eq_of_mul_eq_one_right e).symm.trans (IsKleinFour.inv_eq_self _))
  have nx' : x ≠ 1 := fun e => nx (by rw [e,map_one])
  have ny' : y ≠ 1 := fun e => ha (by rw [e,map_one])
  have xny : x ≠ y := fun e => ax (congrArg proj e.symm)
  have d : x*y ≠ 1 := fun e => nxy (by rw [e,map_one])
  have yd : y ∈ C x := mem_centralizer_singleton_iff.mpr
    (comm_of_mul (invols _ nx) (invols _ ha) (invols _ nxy))
  have incl : ({1,x,y,x*y} : Set G) ⊆ C x :=
    insert_subset (one_mem _) (insert_subset (memC x)
      (insert_subset yd (singleton_subset_iff.mpr ((C x).mul_mem (memC x) yd))))
  have exactC : ({1,x,y,x*y} : Set G) = C x := by
    apply eq_of_subset_of_ncard_le incl
    have size : ({1,x,y,x*y} : Set G).ncard = 4 := ncard_eq_four.mpr
      ⟨1,x,y,x*y,nx'.symm,ny'.symm,d.symm,xny,by simp [ny'],by simp [nx'],rfl⟩
    rw [size,← Nat.card_coe_set_eq]
    exact cx
  obtain ⟨n,hs⟩ := IsPGroup.iff_card.mp h
  have diff := (PCentre.normalFixed hs (D G) (Cosets.nonzero big four)).2.2
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr diff)
  have cent : z ∈ (C x : Set G) := mem_centralizer_singleton_iff.mpr
    (mem_center_iff.mp hz.2 x).symm
  have one := kernel.mpr hz.1
  rw [← exactC] at cent
  simp only [mem_insert_iff,mem_singleton_iff] at cent
  rcases cent with rfl|rfl|rfl|rfl
  · exact nz (one_mem _)
  · exact nx one
  · exact ha one
  · exact nxy one

theorem sylow (na : ¬ IsMulCommutative G) (ht : orderOf t = 2) (sz : Nat.card (C t) = 4) :
    ∃ T : Sylow 2 G, T.toSubgroup = C t := by
  have cp : IsPGroup 2 (C t) := IsPGroup.of_card (n := 2) sz
  obtain ⟨T,le⟩ := cp.exists_le_sylow
  refine ⟨T,(eq_of_le_of_card_ge le ?_).symm⟩
  rw [sz]
  by_contra! e
  have big : 8 ≤ Nat.card T := by
    have dvd := card_dvd_of_le le
    rw [sz] at dvd
    omega
  let x : T := ⟨t,le (memC t)⟩
  have small : Nat.card (C x) ≤ 4 := (local_le x).trans_eq sz
  have four := (full T.isPGroup big small).1
  have n : x ≠ 1 := fun e => (orderOf_eq_prime_iff.mp ht).2 (congrArg Subtype.val e)
  apply four_cosets T.isPGroup big four x (outside T.isPGroup big small n) small
  intro u hu
  rw [← order_val u, ← order_conj (reached na ht sz T big four u hu)]
  exact ht

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Enlargement
