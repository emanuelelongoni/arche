import Arche.Drills.Items.TwentyEightGroups


namespace Arche.Lessons.Astra.ClassificationOrder1.Shared

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [Group G]

def Core (G : Type*) [Group G] : Prop :=
  (∃ a : G, orderOf a = 4) ∧ ∀ a : G, orderOf a = 4 → ∀ b : G, b ∉ zpowers a →
    b*a*b⁻¹ = a⁻¹ ∧ (b^2 = 1 ∨ b^2 = a^2) ∧ ∀ c : G, c ∉ zpowers a → c^2 = b^2

def Nonabelian (G : Type*) [Group G] : Prop :=
  (∃ a : G, orderOf a = 4) ∧ ∀ a : G, orderOf a = 4 →
    (zpowers a).Normal ∧ (zpowers a).index = 2 ∧ {b : G | b ∉ zpowers a}.ncard = 4 ∧
    a^3 = a⁻¹ ∧ (∀ b : G, b ∉ zpowers a → b*a*b⁻¹ = a^3) ∧
    ((Nonempty (G ≃* DihedralGroup 4) ∧ ∀ b : G, b ∉ zpowers a → b^2 = 1 ∧ orderOf b = 2) ∨
     (Nonempty (G ≃* QuaternionGroup 2) ∧ ∀ b : G, b ∉ zpowers a → b^2 = a^2 ∧ orderOf b = 4))

lemma splitOrders (n : Nat.card G = 8) :
    (∃ a : G, orderOf a = 8) ∨ (∀ a : G, a^2 = 1) ∨
      ((∀ a : G, orderOf a ≠ 8) ∧ ∃ a : G, orderOf a = 4) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_cases h : ∃ a : G, orderOf a = 8
  · exact .inl h
  push Not at h
  by_cases k : ∀ a : G, a^2 = 1
  · exact .inr (.inl k)
  push Not at k
  obtain ⟨a,ha⟩ := k
  refine .inr (.inr ⟨h,a,orderOf_eq_prime_pow (p := 2) (n := 1) ha ?_⟩)
  by_contra e
  exact h a (orderOf_eq_prime_pow (p := 2) (n := 2) e (by change a^8 = 1; rw [← n]; exact pow_card_eq_one'))

lemma elementary (k : ∀ a : G, a^2 = 1) : Comm G := by
  have h (a : G) : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← sq,k])
  intro x y
  rw [← h (x*y),mul_inv_rev,h,h]

lemma inverted (n : Nat.card G = 8) (nc : ¬ Comm G) (h : ∀ g : G, orderOf g ≠ 8)
    (a : G) (ha : orderOf a = 4) (b : G) (hb : b ∉ zpowers a) :
    b*a*b⁻¹ = a⁻¹ ∧ (b^2 = 1 ∨ b^2 = a^2) ∧ ∀ c : G, c ∉ zpowers a → c^2 = b^2 := by
  have hi := index_half (n := 4) (by decide) n ha
  obtain ⟨t,s⟩ := two_facts (b := b) n ha h
  have i := t.resolve_left (fun e => nc (comm_of_half hi hb (mul_inv_eq_iff_eq_mul.mp e)))
  refine ⟨i,s,?_⟩
  intro c hc
  have mem : c*b⁻¹ ∈ zpowers a := (mul_mem_iff_of_index_two hi).mpr (by simp [hc,hb])
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp mem
  have k : b*a^j*b⁻¹ = (a^j)⁻¹ := by
    change MulAut.conj b (a^j) = _
    rw [map_zpow,MulAut.conj_apply,i,inv_zpow]
  rw [mul_inv_eq_iff_eq_mul.mp hj.symm]
  calc
    _ = a^j * (b*a^j*b⁻¹) * b^2 := by rw [sq]; group
    _ = _ := by rw [k,mul_inv_cancel,one_mul]

lemma treeCore (n : Nat.card G = 8) (nc : ¬ Comm G) : Core G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases splitOrders n with ⟨a,ha⟩|h|⟨h,k⟩
  · exact (nc (cyclic_comm (isCyclic_of_orderOf_eq_card a (ha.trans n.symm)))).elim
  · exact (nc (elementary h)).elim
  exact ⟨k,inverted n nc h⟩

end Arche.Lessons.Astra.ClassificationOrder1.Shared
