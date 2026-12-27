import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Special
import Arche.Lessons.Astra.ZooQuaternionGroup1.Generators

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Quaternion

open ZooMatrixGroupsOverSmallFields1.Special ZooQuaternionGroup1.Generators
open GroupProofs.FreePresentations1.Dicyclic GroupProofs.FreePresentations2.Shared
open Subgroup

def Result : Prop :=
  ∃ H : Subgroup G, (∀ x : G, x ∈ H ↔ orderOf x ∣ 4) ∧ Nat.card H = 8 ∧
    (∀ K : Subgroup G, Nat.card K = 8 → K = H) ∧ H.Normal ∧ Nonempty (Q ≃* H)

lemma liftPair {L : Type*} [Group L] (x y : L)
    (hx : x ^ 4 = 1) (hy : y ^ 2 = x ^ 2) (hc : y*x*y⁻¹ = x⁻¹) :
    ∃ f : Q →* L, f iA = x ∧ f iB = y := by
  obtain ⟨e,ea,eb⟩ := presentation.2
  let φ : Fin 2 → L := ![x,y]
  have ok : ∀ r ∈ dic 2, val φ r = 1 := (relators_dic φ).mpr ⟨hx,hy,hc⟩
  refine ⟨(dyck φ ok).comp e.symm.toMonoidHom, ?_, ?_⟩
  · rw [← ea, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
    exact dyck_gen φ ok 0
  · rw [← eb, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
    exact dyck_gen φ ok 1

def eight : Finset G := insert 1 (insert (-1) four)

lemma count : (eight : Set G).ncard = 8 := by
  rw [Set.ncard_coe_finset]
  decide

lemma eligible (x : G) : x ∈ eight ↔ orderOf x ∣ 4 := by
  have two : x = -1 ↔ orderOf x = 2 := by
    change x ∈ ({-1} : Set G) ↔ x ∈ ByOrder 2
    rw [sets.2.1]
  have fourth : x ∈ four ↔ orderOf x = 4 := by
    change x ∈ (four : Set G) ↔ x ∈ ByOrder 4
    rw [sets.2.2.2.1]
  rw [eight, Finset.mem_insert, Finset.mem_insert, ← orderOf_eq_one_iff, two, fourth]
  rcases orderCases x with h|h|h|h|h <;> rw [h.2] <;> decide

lemma exhaust (H : Subgroup G) (hc : Nat.card H = 8) : (H : Set G) = ↑eight := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro x hx
    have hd : orderOf x ∣ 8 := by
      rw [← hc]
      simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨x,hx⟩ : H)
    apply (eligible x).mpr
    rcases orderCases x with h|h|h|h|h <;> rw [h.2] at hd ⊢ <;> first | decide | contradiction
  · rw [count, ← Nat.card_coe_set_eq]
    exact hc.ge

lemma uniqueEight {H : Subgroup G} (hc : Nat.card H = 8) (K : Subgroup G)
    (hk : Nat.card K = 8) : K = H :=
  SetLike.coe_injective ((exhaust K hk).trans (exhaust H hc).symm)

lemma orderSet {H : Subgroup G} (hc : Nat.card H = 8) (x : G) : x ∈ H ↔ orderOf x ∣ 4 := by
  change x ∈ (H : Set G) ↔ _
  rw [exhaust H hc]
  exact eligible x

theorem direct : Result := by
  have rel : a^2 = -1 ∧ b^2 = -1 ∧ a*b = c ∧ b*a = -c ∧ b*a*b⁻¹ = a⁻¹ := by decide +kernel
  obtain ⟨f,fa,fb⟩ := liftPair a b (by decide +kernel) (rel.2.1.trans rel.1.symm) rel.2.2.2.2
  let H := f.range
  have ha : a ∈ H := ⟨_,fa⟩
  have hb : b ∈ H := ⟨_,fb⟩
  have hc : c ∈ H := rel.2.2.1 ▸ H.mul_mem ha hb
  have neg : (-1 : G) ∈ H := rel.1 ▸ H.pow_mem ha 2
  have minus (x : G) (hx : x ∈ H) : -x ∈ H := by
    rw [show -x = -1*x by simp]
    exact H.mul_mem neg hx
  have incl : (eight : Set G) ⊆ (H : Set G) := by
    intro x hx
    simp only [eight, four, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [H.one_mem, neg, ha, minus _ ha, hb, minus _ hb, hc, minus _ hc]
  have h : Nat.card H = 8 := by
    refine le_antisymm ((Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective).trans_eq size) ?_
    rw [← count]
    exact (Set.ncard_le_ncard incl).trans_eq (Nat.card_coe_set_eq _).symm
  refine ⟨H, orderSet h, h, uniqueEight h, ?_, ⟨MulEquiv.ofBijective f.rangeRestrict
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨f.rangeRestrict_surjective, size.trans h.symm⟩)⟩⟩
  constructor
  intro x hx g
  apply (orderSet h _).mpr
  rw [show g*x*g⁻¹ = MulAut.conj g x by rfl, MulEquiv.orderOf_eq]
  exact (orderSet h x).mp hx

lemma force {L : Type*} [Group L] [Finite L] (hL : Nat.card L = 8)
    (small : ∀ z : L, orderOf z ∣ 4) (single : ∀ u v : L, orderOf u = 2 → orderOf v = 2 → u = v)
    (x : L) (hx : orderOf x = 4) : Nonempty (Q ≃* L) := by
  classical
  have idx : (zpowers x).index = 2 := by
    rw [index_eq_card_div, hL, Nat.card_zpowers, hx]
  have normal := normal_of_index_eq_two idx
  have proper : ∃ y : L, y ∉ zpowers x := by
    by_contra! h
    exact (by decide : 2 ≠ 1) (idx.symm.trans (index_eq_one.mpr (top_unique fun z _ => h z)))
  obtain ⟨y,hy⟩ := proper
  have sq (a : L) (ha : orderOf a = 4) : orderOf (a^2) = 2 := by
    rw [orderOf_pow,ha]
    rfl
  have inside (z : L) (hz : z^2 = 1) : z ∈ zpowers x := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hz) with h|h
    · rw [orderOf_eq_one_iff.mp h]
      exact one_mem _
    · rw [single z _ h (sq x hx)]
      exact (zpowers x).pow_mem (mem_zpowers x) _
  have hy4 : orderOf y = 4 := by
    have h := small y
    have hn : ¬ orderOf y ∣ 2 := fun h => hy (inside y (orderOf_dvd_iff_pow_eq_one.mp h))
    have h' := Nat.le_of_dvd (by decide : 0 < 4) h
    interval_cases e : orderOf y <;> first | rfl | contradiction
  have squares := single _ _ (sq y hy4) (sq x hx)
  have x4 : x^4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hx.dvd
  have conj : y*x*y⁻¹ = x⁻¹ := by
    have mem := normal.conj_mem x (mem_zpowers x) y
    have ord : orderOf (y*x*y⁻¹) = 4 := ((MulAut.conj y).orderOf_eq x).trans hx
    rw [mem_zpowers_iff_mem_range_orderOf,hx] at mem
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp mem
    have kl := Finset.mem_range.mp hk
    rw [← eq] at ord ⊢
    interval_cases k
    · simp at ord
    · rw [pow_one] at eq
      have com : Commute x y := (eq_mul_inv_iff_mul_eq.mp eq)
      have h := inside (x*y⁻¹) (by rw [com.inv_right.mul_pow, inv_pow, squares, mul_inv_cancel])
      exact (hy ((zpowers x).inv_mem_iff.mp
        ((zpowers x).mul_mem_cancel_left (mem_zpowers x) |>.mp h))).elim
    · rw [sq x hx] at ord
      contradiction
    · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, x4])
  obtain ⟨f,hfx,hfy⟩ := liftPair x y x4 squares conj
  have gt : 4 < Nat.card f.range := by
    rw [← hx, ← Nat.card_zpowers]
    exact card_lt_of_lt (lt_of_le_not_ge (zpowers_le.mpr ⟨_,hfx⟩)
      (fun le => hy (le (show y ∈ f.range from ⟨_,hfy⟩))))
  have full : f.range = ⊤ := by
    have hd := f.range.card_subgroup_dvd_card
    rw [hL] at hd
    have hl := Nat.le_of_dvd (by decide : 0 < 8) hd
    rw [← card_eq_iff_eq_top, hL]
    interval_cases e : Nat.card f.range <;> first | rfl | contradiction
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨MonoidHom.range_eq_top.mp full,size.trans hL.symm⟩)⟩

theorem counting : Result := by
  have cardS (P : Sylow 2 G) : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, ZooMatrixGroupsOverSmallFields1.Special.card]
    decide +kernel
  let P : Sylow 2 G := Classical.arbitrary _
  have all : Subsingleton (Sylow 2 G) :=
    ⟨fun R S => Sylow.ext (uniqueEight (cardS S) _ (cardS R))⟩
  have h := cardS P
  refine ⟨P,orderSet h,h,uniqueEight h,P.normal_of_subsingleton,?_⟩
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (s := ByOrder 4)
    (by rw [orderCounts.2.2.2.1]; decide)
  change orderOf x = 4 at hx
  have z (y : P) (hy : orderOf y = 2) : y.val = -1 := by
    change y.val ∈ ({-1} : Set G)
    rw [← sets.2.1]
    exact (Subgroup.orderOf_coe y).trans hy
  exact force h (fun y => (Subgroup.orderOf_coe y) ▸ (orderSet h y.val).mp y.property)
    (fun u v hu hv => Subtype.ext ((z u hu).trans (z v hv).symm))
    ⟨x,(orderSet h x).mpr hx.dvd⟩ ((Subgroup.orderOf_coe _).symm.trans hx)

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Quaternion
