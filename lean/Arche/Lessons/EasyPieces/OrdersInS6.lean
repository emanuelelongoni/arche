import Mathlib

/-! Certificate of `x.grp.permutations.order-and-cycle-type.04.solution`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.OrdersInS6

open Equiv Equiv.Perm

lemma two_mul_card_le_sum {m : Multiset ℕ} (h : ∀ a ∈ m, 2 ≤ a) :
    2 * m.card ≤ m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    have ha : 2 ≤ a := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have hm : ∀ b ∈ m, 2 ≤ b := fun b hb => h b (Multiset.mem_cons.2 (Or.inr hb))
    have := ih hm
    simp only [Multiset.card_cons, Multiset.sum_cons, mul_add, mul_one]
    omega

lemma pair_sum (a b : ℕ) : ({a, b} : Multiset ℕ).sum = a + b := by
  rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]

lemma triple_sum (a b c : ℕ) : ({a, b, c} : Multiset ℕ).sum = a + b + c := by
  rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton, add_assoc]

lemma pair_comm (a b : ℕ) : ({a, b} : Multiset ℕ) = {b, a} := by
  change a ::ₘ b ::ₘ (0 : Multiset ℕ) = b ::ₘ a ::ₘ 0
  exact Multiset.cons_swap a b 0

/-- Every cycle type in `S₆` is one of the eleven partitions of 6 (1-cycles omitted). -/
lemma cycleType_classification (σ : Perm (Fin 6)) :
    σ.cycleType = 0 ∨
      σ.cycleType = {2} ∨
      σ.cycleType = {3} ∨
      σ.cycleType = {4} ∨
      σ.cycleType = {5} ∨
      σ.cycleType = {6} ∨
      σ.cycleType = {2, 2} ∨
      σ.cycleType = {2, 3} ∨
      σ.cycleType = {2, 4} ∨
      σ.cycleType = {3, 3} ∨
      σ.cycleType = {2, 2, 2} := by
  have hsum : σ.cycleType.sum ≤ 6 := by
    simpa [Fintype.card_fin] using σ.sum_cycleType_le
  have hparts : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => two_le_of_mem_cycleType ha
  have h2 := two_mul_card_le_sum hparts
  have hcard : σ.cycleType.card ≤ 3 := by omega
  have hcard' : σ.cycleType.card = 0 ∨ σ.cycleType.card = 1 ∨ σ.cycleType.card = 2 ∨
      σ.cycleType.card = 3 := by omega
  rcases hcard' with h0 | h1 | h2c | h3
  · left
    exact Multiset.card_eq_zero.mp h0
  · obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp h1
    have hk2 : 2 ≤ k := hparts k (by simp [hk])
    have hk6 : k ≤ 6 := by
      have : ({k} : Multiset ℕ).sum = k := by simp
      rw [hk] at hsum
      omega
    have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2c
    have ha : 2 ≤ a := hparts a (by simp [hab])
    have hb : 2 ≤ b := hparts b (by simp [hab])
    have habsum : a + b ≤ 6 := by
      have := pair_sum a b
      rw [hab] at hsum
      omega
    have : (a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 3 ∨ b = 4) := by omega
    rcases this with ⟨haeq, hbeq⟩
    rcases haeq with rfl | rfl | rfl <;> rcases hbeq with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hab))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hab)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hab))))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
      rwa [pair_comm] at hab
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hab)))))))))
    · omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
      rwa [pair_comm] at hab
    · omega
    · omega
  · obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp h3
    have ha : 2 ≤ a := hparts a (by simp [habc])
    have hb : 2 ≤ b := hparts b (by simp [habc])
    have hc : 2 ≤ c := hparts c (by simp [habc])
    have hsum3 : a + b + c ≤ 6 := by
      have := triple_sum a b c
      rw [habc] at hsum
      omega
    have : a = 2 ∧ b = 2 ∧ c = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr habc)))))))))

lemma card_id :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = (0 : Multiset ℕ)).card = 1 := by
  rw [card_of_cycleType (Fin 6) (0 : Multiset ℕ)]
  decide

lemma card_2 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2} : Multiset ℕ)).card = 15 := by
  rw [card_of_cycleType (Fin 6) {2}]
  decide

lemma card_3 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({3} : Multiset ℕ)).card = 40 := by
  rw [card_of_cycleType (Fin 6) {3}]
  decide

lemma card_4 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({4} : Multiset ℕ)).card = 90 := by
  rw [card_of_cycleType (Fin 6) {4}]
  decide

lemma card_5 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({5} : Multiset ℕ)).card = 144 := by
  rw [card_of_cycleType (Fin 6) {5}]
  decide

lemma card_6 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({6} : Multiset ℕ)).card = 120 := by
  rw [card_of_cycleType (Fin 6) {6}]
  decide

lemma card_22 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2, 2} : Multiset ℕ)).card = 45 := by
  rw [card_of_cycleType (Fin 6) {2, 2}]
  decide

lemma card_222 :
    (Finset.univ.filter fun g : Perm (Fin 6) =>
      g.cycleType = ({2, 2, 2} : Multiset ℕ)).card = 15 := by
  rw [card_of_cycleType (Fin 6) {2, 2, 2}]
  decide

lemma card_33 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({3, 3} : Multiset ℕ)).card = 40 := by
  rw [card_of_cycleType (Fin 6) {3, 3}]
  decide

lemma card_24 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2, 4} : Multiset ℕ)).card = 90 := by
  rw [card_of_cycleType (Fin 6) {2, 4}]
  decide

lemma card_23 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2, 3} : Multiset ℕ)).card = 120 := by
  rw [card_of_cycleType (Fin 6) {2, 3}]
  decide

lemma lcm_id : (0 : Multiset ℕ).lcm = 1 := Multiset.lcm_zero
lemma lcm_2 : ({2} : Multiset ℕ).lcm = 2 := by decide
lemma lcm_22 : ({2, 2} : Multiset ℕ).lcm = 2 := by decide
lemma lcm_222 : ({2, 2, 2} : Multiset ℕ).lcm = 2 := by decide
lemma lcm_3 : ({3} : Multiset ℕ).lcm = 3 := by decide
lemma lcm_33 : ({3, 3} : Multiset ℕ).lcm = 3 := by decide
lemma lcm_4 : ({4} : Multiset ℕ).lcm = 4 := by decide
lemma lcm_24 : ({2, 4} : Multiset ℕ).lcm = 4 := by decide
lemma lcm_5 : ({5} : Multiset ℕ).lcm = 5 := by decide
lemma lcm_23 : ({2, 3} : Multiset ℕ).lcm = 6 := by decide
lemma lcm_6 : ({6} : Multiset ℕ).lcm = 6 := by decide

lemma orderOf_eq_lcm (σ : Perm (Fin 6)) : orderOf σ = σ.cycleType.lcm :=
  (lcm_cycleType σ).symm

lemma orderOf_id_eq : ∀ σ : Perm (Fin 6), σ.cycleType = 0 → orderOf σ = 1 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_id]

lemma orderOf_2_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {2} → orderOf σ = 2 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_2]

lemma orderOf_22_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {2, 2} → orderOf σ = 2 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_22]

lemma orderOf_222_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {2, 2, 2} → orderOf σ = 2 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_222]

lemma orderOf_3_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {3} → orderOf σ = 3 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_3]

lemma orderOf_33_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {3, 3} → orderOf σ = 3 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_33]

lemma orderOf_4_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {4} → orderOf σ = 4 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_4]

lemma orderOf_24_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {2, 4} → orderOf σ = 4 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_24]

lemma orderOf_5_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {5} → orderOf σ = 5 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_5]

lemma orderOf_23_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {2, 3} → orderOf σ = 6 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_23]

lemma orderOf_6_eq : ∀ σ : Perm (Fin 6), σ.cycleType = {6} → orderOf σ = 6 := by
  intro σ h; rw [orderOf_eq_lcm, h, lcm_6]

lemma orderOf_mem (σ : Perm (Fin 6)) :
    orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 ∨
      orderOf σ = 5 ∨ orderOf σ = 6 := by
  rcases cycleType_classification σ with
    h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (orderOf_id_eq σ h)
  · exact Or.inr (Or.inl (orderOf_2_eq σ h))
  · exact Or.inr (Or.inr (Or.inl (orderOf_3_eq σ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (orderOf_4_eq σ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (orderOf_5_eq σ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (orderOf_6_eq σ h)))))
  · exact Or.inr (Or.inl (orderOf_22_eq σ h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (orderOf_23_eq σ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (orderOf_24_eq σ h))))
  · exact Or.inr (Or.inr (Or.inl (orderOf_33_eq σ h)))
  · exact Or.inr (Or.inl (orderOf_222_eq σ h))

lemma card_filter_or_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q x → False) :
    (Finset.univ.filter fun x => p x ∨ q x).card =
      (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 fun x _ hp hq => h x hp hq

lemma card_filter_or3 {α : Type*} [Fintype α] [DecidableEq α]
    {p q r : α → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ x, p x → q x → False) (hpr : ∀ x, p x → r x → False)
    (hqr : ∀ x, q x → r x → False) :
    (Finset.univ.filter fun x => p x ∨ q x ∨ r x).card =
      (Finset.univ.filter p).card + (Finset.univ.filter q).card +
        (Finset.univ.filter r).card := by
  have h1 : ∀ x, p x → (q x ∨ r x) → False := fun x hp hqr' =>
    hqr'.elim (hpq x hp) (hpr x hp)
  rw [card_filter_or_disjoint h1, card_filter_or_disjoint hqr]
  ac_rfl

lemma orderOf_eq_one_iff (g : Perm (Fin 6)) :
    orderOf g = 1 ↔ g.cycleType = 0 := by
  constructor
  · intro hg
    rcases cycleType_classification g with
      h | h | h | h | h | h | h | h | h | h | h
    · exact h
    · have := orderOf_2_eq g h; omega
    · have := orderOf_3_eq g h; omega
    · have := orderOf_4_eq g h; omega
    · have := orderOf_5_eq g h; omega
    · have := orderOf_6_eq g h; omega
    · have := orderOf_22_eq g h; omega
    · have := orderOf_23_eq g h; omega
    · have := orderOf_24_eq g h; omega
    · have := orderOf_33_eq g h; omega
    · have := orderOf_222_eq g h; omega
  · exact orderOf_id_eq g

lemma orderOf_eq_two_iff (g : Perm (Fin 6)) :
    orderOf g = 2 ↔ g.cycleType = {2} ∨ g.cycleType = {2, 2} ∨ g.cycleType = {2, 2, 2} := by
  constructor
  · intro hg
    rcases cycleType_classification g with
      h | h | h | h | h | h | h | h | h | h | h
    · have := orderOf_id_eq g h; omega
    · exact Or.inl h
    · have := orderOf_3_eq g h; omega
    · have := orderOf_4_eq g h; omega
    · have := orderOf_5_eq g h; omega
    · have := orderOf_6_eq g h; omega
    · exact Or.inr (Or.inl h)
    · have := orderOf_23_eq g h; omega
    · have := orderOf_24_eq g h; omega
    · have := orderOf_33_eq g h; omega
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact orderOf_2_eq g h
    · exact orderOf_22_eq g h
    · exact orderOf_222_eq g h

lemma orderOf_eq_three_iff (g : Perm (Fin 6)) :
    orderOf g = 3 ↔ g.cycleType = {3} ∨ g.cycleType = {3, 3} := by
  constructor
  · intro hg
    rcases cycleType_classification g with
      h | h | h | h | h | h | h | h | h | h | h
    · have := orderOf_id_eq g h; omega
    · have := orderOf_2_eq g h; omega
    · exact Or.inl h
    · have := orderOf_4_eq g h; omega
    · have := orderOf_5_eq g h; omega
    · have := orderOf_6_eq g h; omega
    · have := orderOf_22_eq g h; omega
    · have := orderOf_23_eq g h; omega
    · have := orderOf_24_eq g h; omega
    · exact Or.inr h
    · have := orderOf_222_eq g h; omega
  · rintro (h | h)
    · exact orderOf_3_eq g h
    · exact orderOf_33_eq g h

lemma orderOf_eq_four_iff (g : Perm (Fin 6)) :
    orderOf g = 4 ↔ g.cycleType = {4} ∨ g.cycleType = {2, 4} := by
  constructor
  · intro hg
    rcases cycleType_classification g with
      h | h | h | h | h | h | h | h | h | h | h
    · have := orderOf_id_eq g h; omega
    · have := orderOf_2_eq g h; omega
    · have := orderOf_3_eq g h; omega
    · exact Or.inl h
    · have := orderOf_5_eq g h; omega
    · have := orderOf_6_eq g h; omega
    · have := orderOf_22_eq g h; omega
    · have := orderOf_23_eq g h; omega
    · exact Or.inr h
    · have := orderOf_33_eq g h; omega
    · have := orderOf_222_eq g h; omega
  · rintro (h | h)
    · exact orderOf_4_eq g h
    · exact orderOf_24_eq g h

lemma orderOf_eq_five_iff (g : Perm (Fin 6)) :
    orderOf g = 5 ↔ g.cycleType = {5} := by
  constructor
  · intro hg
    rcases cycleType_classification g with
      h | h | h | h | h | h | h | h | h | h | h
    · have := orderOf_id_eq g h; omega
    · have := orderOf_2_eq g h; omega
    · have := orderOf_3_eq g h; omega
    · have := orderOf_4_eq g h; omega
    · exact h
    · have := orderOf_6_eq g h; omega
    · have := orderOf_22_eq g h; omega
    · have := orderOf_23_eq g h; omega
    · have := orderOf_24_eq g h; omega
    · have := orderOf_33_eq g h; omega
    · have := orderOf_222_eq g h; omega
  · exact orderOf_5_eq g

lemma orderOf_eq_six_iff (g : Perm (Fin 6)) :
    orderOf g = 6 ↔ g.cycleType = {2, 3} ∨ g.cycleType = {6} := by
  constructor
  · intro hg
    rcases cycleType_classification g with
      h | h | h | h | h | h | h | h | h | h | h
    · have := orderOf_id_eq g h; omega
    · have := orderOf_2_eq g h; omega
    · have := orderOf_3_eq g h; omega
    · have := orderOf_4_eq g h; omega
    · have := orderOf_5_eq g h; omega
    · exact Or.inr h
    · have := orderOf_22_eq g h; omega
    · exact Or.inl h
    · have := orderOf_24_eq g h; omega
    · have := orderOf_33_eq g h; omega
    · have := orderOf_222_eq g h; omega
  · rintro (h | h)
    · exact orderOf_23_eq g h
    · exact orderOf_6_eq g h

lemma card_order_1 :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 1).card = 1 := by
  have h : (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 1) =
      Finset.univ.filter fun g => g.cycleType = (0 : Multiset ℕ) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_one_iff g
  rw [h, card_id]

lemma card_order_2 :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 2).card = 75 := by
  have hne1 : ({2} : Multiset ℕ) ≠ {2, 2} := by decide
  have hne2 : ({2} : Multiset ℕ) ≠ {2, 2, 2} := by decide
  have hne3 : ({2, 2} : Multiset ℕ) ≠ {2, 2, 2} := by decide
  have hc := card_filter_or3
    (p := fun g : Perm (Fin 6) => g.cycleType = ({2} : Multiset ℕ))
    (q := fun g => g.cycleType = ({2, 2} : Multiset ℕ))
    (r := fun g => g.cycleType = ({2, 2, 2} : Multiset ℕ))
    (fun _ h1 h2 => hne1 (h1.symm.trans h2))
    (fun _ h1 h2 => hne2 (h1.symm.trans h2))
    (fun _ h1 h2 => hne3 (h1.symm.trans h2))
  have h : (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 2) =
      Finset.univ.filter fun g => g.cycleType = ({2} : Multiset ℕ) ∨
        g.cycleType = {2, 2} ∨ g.cycleType = {2, 2, 2} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_two_iff g
  rw [h, hc, card_2, card_22, card_222]

lemma card_order_3 :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 3).card = 80 := by
  have hne : ({3} : Multiset ℕ) ≠ {3, 3} := by decide
  have hc := card_filter_or_disjoint
    (p := fun g : Perm (Fin 6) => g.cycleType = ({3} : Multiset ℕ))
    (q := fun g => g.cycleType = ({3, 3} : Multiset ℕ))
    (fun _ h1 h2 => hne (h1.symm.trans h2))
  have h : (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 3) =
      Finset.univ.filter fun g => g.cycleType = ({3} : Multiset ℕ) ∨
        g.cycleType = {3, 3} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_three_iff g
  rw [h, hc, card_3, card_33]

lemma card_order_4 :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 4).card = 180 := by
  have hne : ({4} : Multiset ℕ) ≠ {2, 4} := by decide
  have hc := card_filter_or_disjoint
    (p := fun g : Perm (Fin 6) => g.cycleType = ({4} : Multiset ℕ))
    (q := fun g => g.cycleType = ({2, 4} : Multiset ℕ))
    (fun _ h1 h2 => hne (h1.symm.trans h2))
  have h : (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 4) =
      Finset.univ.filter fun g => g.cycleType = ({4} : Multiset ℕ) ∨
        g.cycleType = {2, 4} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_four_iff g
  rw [h, hc, card_4, card_24]

lemma card_order_5 :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 5).card = 144 := by
  have h : (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 5) =
      Finset.univ.filter fun g => g.cycleType = ({5} : Multiset ℕ) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_five_iff g
  rw [h, card_5]

lemma card_order_6 :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 6).card = 240 := by
  have hne : ({2, 3} : Multiset ℕ) ≠ {6} := by decide
  have hc := card_filter_or_disjoint
    (p := fun g : Perm (Fin 6) => g.cycleType = ({2, 3} : Multiset ℕ))
    (q := fun g => g.cycleType = ({6} : Multiset ℕ))
    (fun _ h1 h2 => hne (h1.symm.trans h2))
  have h : (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = 6) =
      Finset.univ.filter fun g => g.cycleType = ({2, 3} : Multiset ℕ) ∨
        g.cycleType = {6} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_six_iff g
  rw [h, hc, card_23, card_6]

lemma card_order_other {d : ℕ} (hd : d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6) :
    (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _
  intro hg
  have := orderOf_mem g
  omega

lemma card_S6 : Fintype.card (Perm (Fin 6)) = 720 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

/-- Counts of elements of `S₆` by cycle type and by order. -/
theorem main :
    (∀ d : ℕ,
      (Finset.univ.filter fun g : Perm (Fin 6) => orderOf g = d).card =
        if d = 1 then 1 else
        if d = 2 then 75 else
        if d = 3 then 80 else
        if d = 4 then 180 else
        if d = 5 then 144 else
        if d = 6 then 240 else 0) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = (0 : Multiset ℕ)).card = 1 ∧
    (∀ g : Perm (Fin 6), g.cycleType = 0 → orderOf g = 1) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2} : Multiset ℕ)).card = 15 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2} → orderOf g = 2) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2, 2} : Multiset ℕ)).card = 45 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 2} → orderOf g = 2) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) =>
      g.cycleType = ({2, 2, 2} : Multiset ℕ)).card = 15 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 2, 2} → orderOf g = 2) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({3} : Multiset ℕ)).card = 40 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {3} → orderOf g = 3) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({3, 3} : Multiset ℕ)).card = 40 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {3, 3} → orderOf g = 3) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({4} : Multiset ℕ)).card = 90 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {4} → orderOf g = 4) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2, 4} : Multiset ℕ)).card = 90 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 4} → orderOf g = 4) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({5} : Multiset ℕ)).card = 144 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {5} → orderOf g = 5) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({2, 3} : Multiset ℕ)).card = 120 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 3} → orderOf g = 6) ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = ({6} : Multiset ℕ)).card = 120 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {6} → orderOf g = 6) ∧
    (15 + 45 + 15 = 75) ∧ (40 + 40 = 80) ∧ (90 + 90 = 180) ∧
    (120 + 120 = 240) ∧
    (1 + 75 + 80 + 180 + 144 + 240 = 720) ∧
    Fintype.card (Perm (Fin 6)) = 720 := by
  refine ⟨?orders, card_id, orderOf_id_eq, card_2, orderOf_2_eq, card_22, orderOf_22_eq,
    card_222, orderOf_222_eq, card_3, orderOf_3_eq, card_33, orderOf_33_eq,
    card_4, orderOf_4_eq, card_24, orderOf_24_eq, card_5, orderOf_5_eq,
    card_23, orderOf_23_eq, card_6, orderOf_6_eq,
    rfl, rfl, rfl, rfl, rfl, card_S6⟩
  intro d
  by_cases h1 : d = 1
  · subst h1; rw [card_order_1]; simp
  by_cases h2 : d = 2
  · subst h2; rw [card_order_2]; simp
  by_cases h3 : d = 3
  · subst h3; rw [card_order_3]; simp
  by_cases h4 : d = 4
  · subst h4; rw [card_order_4]; simp
  by_cases h5 : d = 5
  · subst h5; rw [card_order_5]; simp
  by_cases h6 : d = 6
  · subst h6; rw [card_order_6]; simp
  rw [card_order_other ⟨h1, h2, h3, h4, h5, h6⟩]
  simp [h1, h2, h3, h4, h5, h6]

end Arche.Lessons.EasyPieces.OrdersInS6
