import Mathlib

namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Six
open Equiv Equiv.Perm MulAction Subgroup
abbrev G := Perm (Fin 4)
abbrev stab (x : Fin 4) := stabilizer G x

/-- Extend complement permutations, then invert to obtain restriction. -/
noncomputable def iso (j : Fin 4) : stab j ≃* Perm (Fin 3) := by
  let f : Perm {a : Fin 4 // a ≠ j} →* G := ofSubtype
  have he : f.range = MulAction.stabilizer G j := by
    ext g
    constructor
    · rintro ⟨g, rfl⟩
      exact ofSubtype_apply_of_not_mem g (not_not_intro rfl)
    · intro hg
      change g j = j at hg
      have hpres (x : Fin 4) : g x ≠ j ↔ x ≠ j :=
        not_congr ⟨fun h => g.injective (h.trans hg.symm), fun h => h ▸ hg⟩
      refine ⟨g.subtypePerm hpres, ofSubtype_subtypePerm hpres (fun x hx e => ?_)⟩
      exact hx (e.symm ▸ hg)
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr ofSubtype_injective,
      MonoidHom.rangeRestrict_surjective _⟩
  let d : {a : Fin 4 // a ≠ j} ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by simp [Ne, Fintype.card_subtype_compl])
  exact (MulEquiv.subgroupCongr he.symm).trans (e.symm.trans d.permCongrHom)


theorem size (x : Fin 4) : Nat.card (stab x) = 6 := by
  rw [Nat.card_congr (iso x).toEquiv,Nat.card_perm,Nat.card_fin]
  decide

theorem stab_inj : Function.Injective stab := by
  intro x y he
  by_contra hn
  obtain ⟨z,hx,hy⟩ : ∃ z : Fin 4, z ≠ x ∧ z ≠ y := by clear he hn; revert x y; decide
  have h : swap y z ∈ stab x := swap_apply_of_ne_of_ne hn hx.symm
  rw [he] at h
  change swap y z y = y at h
  exact hy ((swap_apply_left y z).symm.trans h)

lemma three (H : Subgroup G) (hh : Nat.card H = 6) :
    ∃ c : H, orderOf c = 3 ∧ ∃ x : Fin 4, (∀ y, c.val y = y ↔ y = x) ∧
      ∀ a b, a ≠ x → b ≠ x → b = a ∨ b = c.val a ∨ b = c.val (c.val a) := by
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hh]; decide)
  refine ⟨c,hc,?_⟩
  have h : c.val ^ 3 = 1 := by rw [← hc,← Subgroup.orderOf_coe,pow_orderOf_eq_one]
  have ne : c.val ≠ 1 := fun e => by rw [← Subgroup.orderOf_coe,e,orderOf_one] at hc; contradiction
  generalize c.val = g at *
  revert g
  decide +kernel

theorem normal_fixed (H : Subgroup G) (hh : Nat.card H = 6) : ∃ x, H ≤ stab x := by
  obtain ⟨c,hc,x,hx,_⟩ := three H hh
  have hn : (zpowers c).Normal := by
    apply normal_of_index_eq_two
    have e := (zpowers c).index_mul_card
    rw [Nat.card_zpowers,hc,hh] at e
    omega
  refine ⟨x,?_⟩
  intro g hg
  let k : H := ⟨g,hg⟩
  have h := hn.conj_mem c (mem_zpowers c) k⁻¹
  have sub : zpowers c ≤ (stab x).subgroupOf H :=
    zpowers_le.mpr ((hx x).mpr rfl)
  have he : g⁻¹ (c.val (g x)) = x := by
    rw [inv_inv] at h
    exact sub h
  exact (hx _).mp ((inv_eq_iff_eq.mp he))

theorem order_iff_of_fixed (fixed : ∀ H : Subgroup G, Nat.card H = 6 → ∃ x, H ≤ stab x)
    (H : Subgroup G) : Nat.card H = 6 ↔ ∃ x, H = stab x := by
  constructor
  · intro hh
    obtain ⟨x,hx⟩ := fixed H hh
    exact ⟨x,Subgroup.eq_of_le_of_card_ge hx ((size x).trans hh.symm).le⟩
  · rintro ⟨x,rfl⟩
    exact size x

theorem order_iff (H : Subgroup G) : Nat.card H = 6 ↔ ∃ x, H = stab x :=
  order_iff_of_fixed normal_fixed H

/-- The three moving points lie in a single orbit. If that orbit reached
the fourth point, its order would be four, which does not divide six. -/
theorem orbit_fixed (H : Subgroup G) (hh : Nat.card H = 6) : ∃ x, H ≤ stab x := by
  obtain ⟨c,_,x,_,cover⟩ := three H hh
  refine ⟨x,?_⟩
  intro g hg
  change g x = x
  by_contra moved
  have full : orbit H (g x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    by_cases bx : b = x
    · subst b
      exact ⟨(⟨g,hg⟩ : H)⁻¹, g.symm_apply_apply x⟩
    rcases cover _ _ moved bx with e|e|e
    · exact ⟨1,(one_smul H _).trans e.symm⟩
    · exact ⟨c,e.symm⟩
    · exact ⟨c*c,e.symm⟩
  have div := (stabilizer H (g x)).index_dvd_card
  rw [index_stabilizer,full,Set.ncard_univ,Nat.card_fin,hh] at div
  exact absurd div (by decide)

lemma not_cyclic (x : Fin 4) : ¬ IsCyclic (stab x) := by
  intro h
  obtain ⟨g,hg⟩ := h.exists_ofOrder_eq_natCard
  rw [size,← Subgroup.orderOf_coe] at hg
  have test : ∀ t : G, t ^ 6 = 1 → t ^ 2 = 1 ∨ t ^ 3 = 1 := by decide +kernel
  rcases test g.val (by rw [← hg,pow_orderOf_eq_one]) with e | e <;>
    have hdiv := orderOf_dvd_of_pow_eq_one e <;> rw [hg] at hdiv <;>
    exact absurd hdiv (by decide)

def Claim : Prop :=
  (∀ H : Subgroup G, Nat.card H = 6 ↔ ∃ x, H = stab x) ∧
  Function.Injective stab ∧ Nat.card {H : Subgroup G // Nat.card H = 6} = 4 ∧
  (∀ x, Nonempty (stab x ≃* Perm (Fin 3))) ∧
  (∀ (τ : G) x, (stab x).map (MulAut.conj τ).toMonoidHom = stab (τ x)) ∧
  (∀ x y, ∃ τ : G, (stab x).map (MulAut.conj τ).toMonoidHom = stab y) ∧
  ∀ x, ¬ IsCyclic (stab x)

theorem finish (fixed : ∀ H : Subgroup G, Nat.card H = 6 → ∃ x, H ≤ stab x) : Claim := by
  have classification := order_iff_of_fixed fixed
  have conj (τ : G) (x : Fin 4) :
      (stab x).map (MulAut.conj τ).toMonoidHom = stab (τ x) :=
    (stabilizer_smul_eq_stabilizer_map_conj τ x).symm
  refine ⟨classification,stab_inj,?_,fun x => ⟨iso x⟩,conj,?_,not_cyclic⟩
  · let f : Fin 4 → {H : Subgroup G // Nat.card H = 6} := fun x => ⟨stab x,size x⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => stab_inj (congrArg Subtype.val h),?_⟩
      rintro ⟨H,hh⟩
      obtain ⟨x,rfl⟩ := (classification H).mp hh
      exact ⟨x,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin 4)
  · intro x y
    exact ⟨swap x y, by rw [conj,swap_apply_left]⟩

theorem by_normality : Claim := finish normal_fixed
theorem by_orbits : Claim := finish orbit_fixed

end Arche.Lessons.Astra.ZooSymmetricGroupS41.Six
