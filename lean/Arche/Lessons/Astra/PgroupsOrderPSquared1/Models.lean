import Arche.Lessons.CertFour.AbFinite.OrderPSquared
import Arche.Lessons.PGroups.ElementaryAbelianClassification


namespace Arche.Lessons.Astra.PgroupsOrderPSquared1.Models

open Subgroup Arche.Lessons.CertFour.AbFinite.OrderPSquared
open Arche.Lessons.PGroups.ElementaryAbelianClassification
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

noncomputable def count (G : Type*) [Group G] (p : ℕ) := Nat.card {x : G // orderOf x = p}

def result (G : Type*) [Group G] (p : ℕ) : Prop :=
  let A := Nonempty (G ≃* C (p^2))
  let B := Nonempty (G ≃* C p × C p)
  Nat.card (C (p^2)) = p^2 ∧ Nat.card (C p × C p) = p^2 ∧
  (A ∨ B) ∧ ¬ (A ∧ B) ∧ (A ↔ ∃ x : G, orderOf x = p^2) ∧
  (A ↔ count G p = p-1) ∧
  (B ↔ count G p = p^2-1) ∧ (¬ A → ∀ x : G, x ≠ 1 → orderOf x = p)

lemma by_subgroup [Finite G] (H : Subgroup G) (h : ∀ x, x ∈ H ↔ x ^ p = 1) :
    count G p = Nat.card H - 1 := by
  classical
  let e : {x : G // orderOf x = p} ≃ {x : H // x ≠ 1} :=
    { toFun := fun x => ⟨⟨x.val,(h _).mpr (orderOf_eq_prime_iff.mp x.property).1⟩,
        fun he => (orderOf_eq_prime_iff.mp x.property).2 (congrArg Subtype.val he)⟩
      invFun := fun x => ⟨x.val.val, orderOf_eq_prime ((h _).mp x.val.property)
        (fun he => x.property (Subtype.ext he))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite H
  unfold count
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl]

lemma cyclic_count [Finite G] (g : G) (hg : orderOf g = p^2) (size : Nat.card G = p^2) :
    count G p = p-1 := by
  have full : zpowers g = ⊤ := eq_top_of_card_eq _ (by rw [Nat.card_zpowers,hg,size])
  have ord : orderOf (g ^ p) = p := by
    rw [orderOf_pow',hg,Nat.gcd_eq_right (dvd_pow_self _ (by decide : 2 ≠ 0)),
      sq,Nat.mul_div_cancel _ hp.out.pos]
    exact hp.out.ne_zero
  have iff (x : G) : x ∈ zpowers (g ^ p) ↔ x ^ p = 1 := by
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hx
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        (orderOf_eq_prime_iff.mp ord).1, one_zpow]
    · intro hx
      obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp (show x ∈ zpowers g by simp [full])
      rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one,hg,sq,
        Nat.cast_mul,mul_comm i] at hx
      obtain ⟨j,hj⟩ := (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)).mp hx
      exact mem_zpowers_iff.mpr ⟨j, by rw [← zpow_natCast, ← zpow_mul, hj]⟩
  rw [by_subgroup _ iff,Nat.card_zpowers,ord]

omit hp in
lemma model [Finite G] (size : Nat.card G = p^2) :
    Nonempty (G ≃* C (p^2)) ↔ ∃ x : G, orderOf x = p^2 := by
  constructor
  · rintro ⟨e⟩
    have : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
    rw [← size]
    exact IsCyclic.exists_ofOrder_eq_natCard
  · rintro ⟨g,hg⟩
    have : IsCyclic G := isCyclic_of_orderOf_eq_card g (hg.trans size.symm)
    have e := (zmodCyclicMulEquiv (G := G) this).symm
    rw [size] at e
    exact ⟨e⟩

lemma conclude [Finite G] (size : Nat.card G = p^2)
    (cases : Nonempty (G ≃* C (p^2)) ∨ Nonempty (G ≃* C p × C p)) :
    result G p := by
  have cmp : p < p^2 := by nlinarith [hp.out.two_le]
  have diff : p-1 ≠ p^2-1 := by have := hp.out.pos; omega
  have left (h : Nonempty (G ≃* C (p^2))) : count G p = p-1 := by
    obtain ⟨g,hg⟩ := (model size).mp h
    exact cyclic_count g hg size
  have killed (h : Nonempty (G ≃* C p × C p)) (x : G) : x ^ p = 1 := by
    obtain ⟨e⟩ := h
    apply e.injective
    rw [map_pow, square_killed, map_one]
  have right (h : Nonempty (G ≃* C p × C p)) : count G p = p^2-1 := by
    rw [by_subgroup (⊤ : Subgroup G) (fun x => iff_of_true (mem_top _) (killed h x)),
      Subgroup.card_top,size]
  refine ⟨by simp [C], by simp [C,sq], cases,
    fun h => diff ((left h.1).symm.trans (right h.2)), model size,
    ⟨left,fun h => cases.resolve_right fun b => diff (h.symm.trans (right b))⟩,
    ⟨right,fun h => cases.resolve_left fun a => diff ((left a).symm.trans h)⟩,
    fun ha x hx => orderOf_eq_prime (killed (cases.resolve_left ha) x) hx⟩

theorem largest (size : Nat.card G = p^2) : result G p := by
  let _ : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq size
  have : Finite G := Nat.finite_of_card_ne_zero (size ▸ pow_ne_zero _ hp.out.ne_zero)
  apply conclude size
  by_cases big : ∃ g : G, orderOf g = p^2
  · exact .inl ((model size).mpr big)
  · right
    apply (by_two_subgroups G p hp.out size).1.resolve_left
    intro cyc
    obtain ⟨x,hx⟩ := cyc.exists_ofOrder_eq_natCard
    exact big ⟨x,hx.trans size⟩

end Arche.Lessons.Astra.PgroupsOrderPSquared1.Models
