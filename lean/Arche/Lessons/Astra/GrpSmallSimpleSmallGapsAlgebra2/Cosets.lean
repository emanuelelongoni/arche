import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared
import Arche.Lessons.PGroups.BurnsideBasis
import Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Generators

/-! Step 1. In a larger 2-group an element with centraliser of order at most four fills a coset of the derived subgroup. The resulting quotient cannot be cyclic. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Cosets

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


abbrev Ab (G : Type*) [Group G] := Group.Abelianization G
abbrev D (G : Type*) [Group G] := _root_.commutator G
abbrev proj {G : Type*} [Group G] : G →* Ab G := Group.Abelianization.of

variable {G : Type*} [Group G] [Finite G] {y : G}

omit [Finite G] in
theorem proj_onto : Surjective (proj : G →* Ab G) := QuotientGroup.mk'_surjective (D G)

omit [Finite G] in
theorem kernel {x : G} : proj x = 1 ↔ x ∈ D G := by
  rw [← MonoidHom.mem_ker,Group.Abelianization.ker_of]

theorem lower (h : IsPGroup 2 G) (big : 8 ≤ Nat.card G) : 4 ≤ (D G).index := by
  obtain ⟨n,hg⟩ := IsPGroup.iff_card.mp h
  have two : 2 ≤ n := by
    by_contra! e
    interval_cases n <;> norm_num at hg <;> omega
  obtain ⟨N,hn,sz⟩ := (PgroupsSubgroupsOfEveryOrder1.Generators.alongChain
    Nat.prime_two hg).1 2 two
  have incl : D G ≤ N := Normal.quotient_commutative_iff_commutator_le.mp
    (PgroupsOrderPSquared1.Abelian.quotient (p := 2) sz)
  have dvd := index_dvd_of_le incl
  rw [index_eq_card N,sz] at dvd
  exact Nat.le_of_dvd index_pos dvd

def fibre (y : G) := {x : G | proj x = proj y}

omit [Finite G] in
theorem size_fibre (y : G) : (fibre y).ncard = Nat.card (D G) := by
  have eq : fibre y = (y * ·) '' (D G : Set G) := by
    ext x
    constructor
    · intro h
      exact ⟨y⁻¹ * x,kernel.mp (by rw [map_mul,map_inv,(show proj x = proj y from h),
        inv_mul_cancel]),mul_inv_cancel_left _ _⟩
    · rintro ⟨u,hu,rfl⟩
      change proj (y*u) = proj y
      rw [map_mul,kernel.mpr hu,mul_one]
  rw [eq,ncard_image_of_injective _ (mul_right_injective y),← Nat.card_coe_set_eq]
  rfl

theorem full (h : IsPGroup 2 G) (big : 8 ≤ Nat.card G) (small : Nat.card (C y) ≤ 4) :
    (D G).index = 4 ∧ Nat.card (C y) = 4 ∧ conjugatesOf y = fibre y := by
  have sub : conjugatesOf y ⊆ fibre y :=
    fun _ m => (isConj_iff_eq.mp (conj_map proj (show IsConj y _ from m))).symm
  have a := ncard_le_ncard sub
  rw [size_fibre] at a
  have b := lower h big
  have u := orbit y
  have v := (D G).card_mul_index
  have c : (D G).index ≤ Nat.card (C y) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := D G))
    rw [v,← u]
    exact Nat.mul_le_mul_right _ a
  have r : Nat.card (C y) = 4 := by omega
  have l : (D G).index = 4 := by omega
  refine ⟨l,r,Set.eq_of_subset_of_ncard_le sub ?_⟩
  rw [size_fibre]
  rw [r] at u
  rw [l] at v
  omega

theorem outside (h : IsPGroup 2 G) (big : 8 ≤ Nat.card G) (small : Nat.card (C y) ≤ 4)
    (ne : y ≠ 1) : proj y ≠ 1 := by
  intro e
  apply ne
  rw [← isConj_one_left]
  change 1 ∈ conjugatesOf y
  rw [(full h big small).2.2]
  exact (map_one proj).trans e.symm

omit [Finite G] in
theorem nonzero (big : 8 ≤ Nat.card G) (order : (D G).index = 4) : D G ≠ ⊥ := by
  intro e
  have u := (D G).card_mul_index
  rw [order,e,card_bot] at u
  omega

/-- A generator modulo G' would generate modulo the Frattini subgroup,
and hence generate G by the nongenerator form of Burnside's basis theorem. -/
theorem not_cyclic (h : IsPGroup 2 G) (big : 8 ≤ Nat.card G) (order : (D G).index = 4) :
    ¬ IsCyclic (Ab G) := by
  intro cyc
  obtain ⟨a,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  obtain ⟨x,rfl⟩ := proj_onto a
  have lift := congrArg (Subgroup.comap proj) gen
  rw [← MonoidHom.map_zpowers, comap_map_eq, Group.Abelianization.ker_of,comap_top] at lift
  have genG : zpowers x = ⊤ := frattini_nongenerating (top_unique
    (lift.ge.trans (sup_le_sup_left (FrattiniQuotient.commutator_le_frattini h) _)))
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,genG⟩
  exact nonzero big order ((commutator_eq_bot_iff G).mpr IsCyclic.isMulCommutative)

theorem quotient (h : IsPGroup 2 G) (big : 8 ≤ Nat.card G) (order : (D G).index = 4) :
    IsKleinFour (Ab G) ∧ Nonempty (Ab G ≃* Klein) := by
  have sz : Nat.card (Ab G) = 4 := order
  apply klein sz
  intro x ne
  have d := orderOf_dvd_natCard x
  rw [sz] at d
  rcases PgroupsOrderPSquared1.Abelian.sizes (p := 2) d with e|e|e
  · exact (ne (orderOf_eq_one_iff.mp e)).elim
  · exact e
  · exact (not_cyclic h big order (isCyclic_of_orderOf_eq_card x (e.trans sz.symm))).elim

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Cosets
