import Mathlib

namespace Trial

open Equiv Equiv.Perm Finset Multiset

variable {α : Type*}

lemma two_mul_card_le_sum {m : Multiset ℕ} (h : ∀ a ∈ m, 2 ≤ a) :
    2 * m.card ≤ m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    have ha : 2 ≤ a := h a (mem_cons.2 (Or.inl rfl))
    have hm : ∀ b ∈ m, 2 ≤ b := fun b hb => h b (mem_cons.2 (Or.inr hb))
    have := ih hm
    simp only [card_cons, sum_cons, mul_add, mul_one]
    omega

lemma pair_sum (a b : ℕ) : ({a, b} : Multiset ℕ).sum = a + b := by
  rw [insert_eq_cons, sum_cons, sum_singleton]

lemma triple_sum (a b c : ℕ) : ({a, b, c} : Multiset ℕ).sum = a + b + c := by
  rw [insert_eq_cons, sum_cons, insert_eq_cons, sum_cons, sum_singleton, add_assoc]

lemma pair_comm (a b : ℕ) : ({a, b} : Multiset ℕ) = {b, a} := by
  rw [insert_eq_cons, insert_eq_cons, Multiset.cons_swap]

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

lemma card_cycleType_fin6 (m : Multiset ℕ) :
    #({g : Perm (Fin 6) | g.cycleType = m} : Finset _) =
      if m.sum ≤ 6 ∧ ∀ a ∈ m, 2 ≤ a then
        (6).factorial / ((6 - m.sum).factorial * m.prod *
          ∏ n ∈ m.toFinset, (m.count n).factorial)
      else 0 := by
  simpa [Fintype.card_fin] using Equiv.Perm.card_of_cycleType (α := Fin 6) m

lemma card_ct (m : Multiset ℕ)
    (hs : m.sum ≤ 6) (hp : ∀ a ∈ m, 2 ≤ a) :
    #({g : Perm (Fin 6) | g.cycleType = m} : Finset _) =
      (6).factorial / ((6 - m.sum).factorial * m.prod *
        ∏ n ∈ m.toFinset, (m.count n).factorial) := by
  rw [card_cycleType_fin6, ite_eq_left ⟨hs, hp⟩]

lemma fac6 : Nat.factorial 6 = 720 := by
  simp [Nat.factorial]

lemma mem_pair {a b x : ℕ} : x ∈ ({a, b} : Multiset ℕ) → x = a ∨ x = b := by
  simp [insert_eq_cons]

lemma mem_triple {a b c x : ℕ} : x ∈ ({a, b, c} : Multiset ℕ) → x = a ∨ x = b ∨ x = c := by
  simp [insert_eq_cons]

lemma card_formula (m : Multiset ℕ) (hs : m.sum ≤ 6) (hp : ∀ a ∈ m, 2 ≤ a)
    {N : ℕ}
    (hN : Nat.factorial 6 / ((6 - m.sum).factorial * m.prod *
      ∏ n ∈ m.toFinset, (m.count n).factorial) = N) :
    #({g : Perm (Fin 6) | g.cycleType = m} : Finset _) = N := by
  rw [card_ct m hs hp, hN]

lemma card_id :
    #({g : Perm (Fin 6) | g.cycleType = (0 : Multiset ℕ)} : Finset _) = 1 := by
  apply card_formula
  · simp
  · simp
  · simp [Nat.factorial, fac6]

lemma card_2 :
    #({g : Perm (Fin 6) | g.cycleType = ({2} : Multiset ℕ)} : Finset _) = 15 := by
  apply card_formula
  · simp
  · simp
  · simp [Nat.factorial, fac6]

lemma card_22 :
    #({g : Perm (Fin 6) | g.cycleType = ({2, 2} : Multiset ℕ)} : Finset _) = 45 := by
  apply card_formula
  · simp [pair_sum]
  · intro a ha; rcases mem_pair ha with rfl | rfl <;> omega
  · simp [pair_sum, insert_eq_cons, Nat.factorial, fac6]

lemma card_222 :
    #({g : Perm (Fin 6) | g.cycleType = ({2, 2, 2} : Multiset ℕ)} : Finset _) = 15 := by
  apply card_formula
  · simp [triple_sum]
  · intro a ha; rcases mem_triple ha with rfl | rfl | rfl <;> omega
  · simp [triple_sum, insert_eq_cons, Nat.factorial, fac6]

lemma card_3 :
    #({g : Perm (Fin 6) | g.cycleType = ({3} : Multiset ℕ)} : Finset _) = 40 := by
  apply card_formula
  · simp
  · simp
  · simp [Nat.factorial, fac6]

lemma card_33 :
    #({g : Perm (Fin 6) | g.cycleType = ({3, 3} : Multiset ℕ)} : Finset _) = 40 := by
  apply card_formula
  · simp [pair_sum]
  · intro a ha; rcases mem_pair ha with rfl | rfl <;> omega
  · simp [pair_sum, insert_eq_cons, Nat.factorial, fac6]

lemma card_4 :
    #({g : Perm (Fin 6) | g.cycleType = ({4} : Multiset ℕ)} : Finset _) = 90 := by
  apply card_formula
  · simp
  · simp
  · simp [Nat.factorial, fac6]

lemma card_24 :
    #({g : Perm (Fin 6) | g.cycleType = ({2, 4} : Multiset ℕ)} : Finset _) = 90 := by
  apply card_formula
  · simp [pair_sum]
  · intro a ha; rcases mem_pair ha with rfl | rfl <;> omega
  · simp [pair_sum, insert_eq_cons, Nat.factorial, fac6]

lemma card_5 :
    #({g : Perm (Fin 6) | g.cycleType = ({5} : Multiset ℕ)} : Finset _) = 144 := by
  apply card_formula
  · simp
  · simp
  · simp [Nat.factorial, fac6]

lemma card_23 :
    #({g : Perm (Fin 6) | g.cycleType = ({2, 3} : Multiset ℕ)} : Finset _) = 120 := by
  apply card_formula
  · simp [pair_sum]
  · intro a ha; rcases mem_pair ha with rfl | rfl <;> omega
  · simp [pair_sum, insert_eq_cons, Nat.factorial, fac6]

lemma card_6 :
    #({g : Perm (Fin 6) | g.cycleType = ({6} : Multiset ℕ)} : Finset _) = 120 := by
  apply card_formula
  · simp
  · simp
  · simp [Nat.factorial, fac6]

lemma lcm_id : (0 : Multiset ℕ).lcm = 1 := lcm_zero
lemma lcm_2 : ({2} : Multiset ℕ).lcm = 2 := by rw [lcm_singleton, normalize_eq]
lemma lcm_22 : ({2, 2} : Multiset ℕ).lcm = 2 := by
  rw [insert_eq_cons, lcm_cons, lcm_singleton, normalize_eq, lcm_same, normalize_eq]
lemma lcm_222 : ({2, 2, 2} : Multiset ℕ).lcm = 2 := by
  rw [insert_eq_cons, lcm_cons, insert_eq_cons, lcm_cons, lcm_singleton, normalize_eq,
    lcm_same, normalize_eq, lcm_same, normalize_eq]
lemma lcm_3 : ({3} : Multiset ℕ).lcm = 3 := by rw [lcm_singleton, normalize_eq]
lemma lcm_33 : ({3, 3} : Multiset ℕ).lcm = 3 := by
  rw [insert_eq_cons, lcm_cons, lcm_singleton, normalize_eq, lcm_same, normalize_eq]
lemma lcm_4 : ({4} : Multiset ℕ).lcm = 4 := by rw [lcm_singleton, normalize_eq]
lemma lcm_24 : ({2, 4} : Multiset ℕ).lcm = 4 := by
  rw [insert_eq_cons, lcm_cons, lcm_singleton, normalize_eq]
  simp [Nat.lcm]
lemma lcm_5 : ({5} : Multiset ℕ).lcm = 5 := by rw [lcm_singleton, normalize_eq]
lemma lcm_23 : ({2, 3} : Multiset ℕ).lcm = 6 := by
  rw [insert_eq_cons, lcm_cons, lcm_singleton, normalize_eq]
  simp [Nat.lcm]
lemma lcm_6 : ({6} : Multiset ℕ).lcm = 6 := by rw [lcm_singleton, normalize_eq]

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
    #(univ.filter fun x => p x ∨ q x) = #(univ.filter p) + #(univ.filter q) := by
  rw [filter_or, card_union_of_disjoint]
  exact disjoint_filter.2 fun x _ hp hq => h x hp hq

lemma card_filter_or3 {α : Type*} [Fintype α] [DecidableEq α]
    {p q r : α → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ x, p x → q x → False) (hpr : ∀ x, p x → r x → False)
    (hqr : ∀ x, q x → r x → False) :
    #(univ.filter fun x => p x ∨ q x ∨ r x) =
      #(univ.filter p) + #(univ.filter q) + #(univ.filter r) := by
  have h1 : ∀ x, p x → (q x ∨ r x) → False := fun x hp hqr' =>
    hqr'.elim (hpq x hp) (hpr x hp)
  have h2 : ∀ x, q x → r x → False := hqr
  rw [card_filter_or_disjoint h1, card_filter_or_disjoint h2]
  ac_rfl

lemma ne_of_cycleType {m n : Multiset ℕ} (h : m ≠ n) (σ : Perm (Fin 6))
    (hm : σ.cycleType = m) (hn : σ.cycleType = n) : False := by
  exact h (hm.symm.trans hn)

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

lemma ne_of_card {m n : Multiset ℕ} (h : m.card ≠ n.card) : m ≠ n := by
  intro heq; exact h (congrArg card heq)

lemma pair_card (a b : ℕ) : ({a, b} : Multiset ℕ).card = 2 := by
  simp [insert_eq_cons]

lemma triple_card (a b c : ℕ) : ({a, b, c} : Multiset ℕ).card = 3 := by
  simp [insert_eq_cons]

lemma card_order_1 :
    #({g : Perm (Fin 6) | orderOf g = 1} : Finset _) = 1 := by
  trans #({g : Perm (Fin 6) | g.cycleType = (0 : Multiset ℕ)} : Finset _)
  · congr 1
    ext g
    simp [orderOf_eq_one_iff]
  · exact card_id

lemma card_order_2 :
    #({g : Perm (Fin 6) | orderOf g = 2} : Finset _) = 75 := by
  have hne1 : ({2} : Multiset ℕ) ≠ {2, 2} :=
    ne_of_card (by simp [pair_card])
  have hne2 : ({2} : Multiset ℕ) ≠ {2, 2, 2} :=
    ne_of_card (by simp [triple_card])
  have hne3 : ({2, 2} : Multiset ℕ) ≠ {2, 2, 2} :=
    ne_of_card (by simp [pair_card, triple_card])
  have hc := card_filter_or3
    (p := fun g : Perm (Fin 6) => g.cycleType = ({2} : Multiset ℕ))
    (q := fun g => g.cycleType = ({2, 2} : Multiset ℕ))
    (r := fun g => g.cycleType = ({2, 2, 2} : Multiset ℕ))
    (fun g h1 h2 => hne1 (h1.symm.trans h2))
    (fun g h1 h2 => hne2 (h1.symm.trans h2))
    (fun g h1 h2 => hne3 (h1.symm.trans h2))
  trans #({g : Perm (Fin 6) | g.cycleType = ({2} : Multiset ℕ) ∨
      g.cycleType = {2, 2} ∨ g.cycleType = {2, 2, 2}} : Finset _)
  · congr 1
    ext g
    simp [orderOf_eq_two_iff]
  · rw [hc, card_2, card_22, card_222]

lemma card_order_3 :
    #({g : Perm (Fin 6) | orderOf g = 3} : Finset _) = 80 := by
  have hne : ({3} : Multiset ℕ) ≠ {3, 3} :=
    ne_of_card (by simp [pair_card])
  have hc := card_filter_or_disjoint
    (p := fun g : Perm (Fin 6) => g.cycleType = ({3} : Multiset ℕ))
    (q := fun g => g.cycleType = ({3, 3} : Multiset ℕ))
    (fun g h1 h2 => hne (h1.symm.trans h2))
  trans #({g : Perm (Fin 6) | g.cycleType = ({3} : Multiset ℕ) ∨
      g.cycleType = {3, 3}} : Finset _)
  · congr 1
    ext g
    simp [orderOf_eq_three_iff]
  · rw [hc, card_3, card_33]

lemma card_order_4 :
    #({g : Perm (Fin 6) | orderOf g = 4} : Finset _) = 180 := by
  have hne : ({4} : Multiset ℕ) ≠ {2, 4} :=
    ne_of_card (by simp [pair_card])
  have hc := card_filter_or_disjoint
    (p := fun g : Perm (Fin 6) => g.cycleType = ({4} : Multiset ℕ))
    (q := fun g => g.cycleType = ({2, 4} : Multiset ℕ))
    (fun g h1 h2 => hne (h1.symm.trans h2))
  trans #({g : Perm (Fin 6) | g.cycleType = ({4} : Multiset ℕ) ∨
      g.cycleType = {2, 4}} : Finset _)
  · congr 1
    ext g
    simp [orderOf_eq_four_iff]
  · rw [hc, card_4, card_24]

lemma card_order_5 :
    #({g : Perm (Fin 6) | orderOf g = 5} : Finset _) = 144 := by
  trans #({g : Perm (Fin 6) | g.cycleType = ({5} : Multiset ℕ)} : Finset _)
  · congr 1
    ext g
    simp [orderOf_eq_five_iff]
  · exact card_5

lemma card_order_6 :
    #({g : Perm (Fin 6) | orderOf g = 6} : Finset _) = 240 := by
  have hne : ({2, 3} : Multiset ℕ) ≠ {6} :=
    ne_of_card (by simp [pair_card])
  have hc := card_filter_or_disjoint
    (p := fun g : Perm (Fin 6) => g.cycleType = ({2, 3} : Multiset ℕ))
    (q := fun g => g.cycleType = ({6} : Multiset ℕ))
    (fun g h1 h2 => hne (h1.symm.trans h2))
  trans #({g : Perm (Fin 6) | g.cycleType = ({2, 3} : Multiset ℕ) ∨
      g.cycleType = {6}} : Finset _)
  · congr 1
    ext g
    simp [orderOf_eq_six_iff]
  · rw [hc, card_23, card_6]

lemma card_order_other {d : ℕ} (hd : d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6) :
    #({g : Perm (Fin 6) | orderOf g = d} : Finset _) = 0 := by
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
      #({g : Perm (Fin 6) | orderOf g = d} : Finset _) =
        if d = 1 then 1 else
        if d = 2 then 75 else
        if d = 3 then 80 else
        if d = 4 then 180 else
        if d = 5 then 144 else
        if d = 6 then 240 else 0) ∧
    #({g : Perm (Fin 6) | g.cycleType = (0 : Multiset ℕ)} : Finset _) = 1 ∧
    (∀ g : Perm (Fin 6), g.cycleType = 0 → orderOf g = 1) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({2} : Multiset ℕ)} : Finset _) = 15 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2} → orderOf g = 2) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({2, 2} : Multiset ℕ)} : Finset _) = 45 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 2} → orderOf g = 2) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({2, 2, 2} : Multiset ℕ)} : Finset _) = 15 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 2, 2} → orderOf g = 2) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({3} : Multiset ℕ)} : Finset _) = 40 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {3} → orderOf g = 3) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({3, 3} : Multiset ℕ)} : Finset _) = 40 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {3, 3} → orderOf g = 3) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({4} : Multiset ℕ)} : Finset _) = 90 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {4} → orderOf g = 4) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({2, 4} : Multiset ℕ)} : Finset _) = 90 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 4} → orderOf g = 4) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({5} : Multiset ℕ)} : Finset _) = 144 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {5} → orderOf g = 5) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({2, 3} : Multiset ℕ)} : Finset _) = 120 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {2, 3} → orderOf g = 6) ∧
    #({g : Perm (Fin 6) | g.cycleType = ({6} : Multiset ℕ)} : Finset _) = 120 ∧
    (∀ g : Perm (Fin 6), g.cycleType = {6} → orderOf g = 6) ∧
    (15 + 45 + 15 = 75) ∧ (40 + 40 = 80) ∧ (90 + 90 = 180) ∧
    (120 + 120 = 240) ∧
    (1 + 75 + 80 + 180 + 144 + 240 = 720) ∧
    Fintype.card (Perm (Fin 6)) = 720 := by
  refine ⟨?orders, card_id, orderOf_id_eq, card_2, orderOf_2_eq, card_22, orderOf_22_eq,
    card_222, orderOf_222_eq, card_3, orderOf_3_eq, card_33, orderOf_33_eq,
    card_4, orderOf_4_eq, card_24, orderOf_24_eq, card_5, orderOf_5_eq,
    card_23, orderOf_23_eq, card_6, orderOf_6_eq,
    by decide, by decide, by decide, by decide, by decide, card_S6⟩
  intro d
  by_cases h1 : d = 1
  · subst h1; simpa using card_order_1
  by_cases h2 : d = 2
  · subst h2; simpa using card_order_2
  by_cases h3 : d = 3
  · subst h3; simpa using card_order_3
  by_cases h4 : d = 4
  · subst h4; simpa using card_order_4
  by_cases h5 : d = 5
  · subst h5; simpa using card_order_5
  by_cases h6 : d = 6
  · subst h6; simpa using card_order_6
  simp [h1, h2, h3, h4, h5, h6, card_order_other ⟨h1, h2, h3, h4, h5, h6⟩]

end Trial
