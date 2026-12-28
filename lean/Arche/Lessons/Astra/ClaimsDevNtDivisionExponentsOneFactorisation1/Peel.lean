import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Peel

open Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

lemma product_member {m : ℕ} {l : Multiset ℕ} (h : ∀ a ∈ l, atom m a) : member m l.prod := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @cons a t ih =>
    have ha := (h a (Multiset.mem_cons_self _ _)).1
    have ht := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.prod_cons]
    refine ⟨Nat.mul_pos ha.1 ht.1, ?_⟩
    rw [Nat.mul_mod, ha.2, ht.2, ← Nat.mul_mod, one_mul]

lemma peel {m n : ℕ} {l : Multiset ℕ} (h : productOf m n l) (hn : 1 < n) :
    (l = {n} ∧ atom m n) ∨ ∃ d t, l = d ::ₘ t ∧ atom m d ∧ d*d ≤ n ∧ d ∣ n ∧
      productOf m (n/d) t ∧ member m (n/d) ∧ ∀ b ∈ t, d ≤ b := by
  have hl : l ≠ 0 := by
    intro he
    have := h.1
    rw [he, Multiset.prod_zero] at this
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hl
  have hne : l.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨d, hd, hmin⟩ : ∃ d ∈ l, ∀ b ∈ l, d ≤ b :=
    ⟨l.toFinset.min' hne, Multiset.mem_toFinset.mp (Finset.min'_mem _ _),
      fun b hb => Finset.min'_le _ b (Multiset.mem_toFinset.mpr hb)⟩
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hd
  have ha := h.2 d hd
  have he := h.1
  rw [Multiset.prod_cons] at he
  by_cases ht : t = 0
  · subst t
    simp only [Multiset.prod_zero, mul_one] at he
    subst n
    exact Or.inl ⟨rfl, ha⟩
  right
  have rest : ∀ b ∈ t, atom m b := fun b hb => h.2 b (Multiset.mem_cons_of_mem hb)
  have low : ∀ b ∈ t, d ≤ b := fun b hb => hmin b (Multiset.mem_cons_of_mem hb)
  have hp := product_member rest
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ht
  have hle := (low b hb).trans (Nat.le_of_dvd hp.1 (Multiset.dvd_prod hb))
  have eq : n / d = t.prod := by rw [← he, Nat.mul_div_cancel_left _ ha.1.1]
  refine ⟨d, t, rfl, ha, (Nat.mul_le_mul_left d hle).trans_eq he, ⟨t.prod, he.symm⟩,
    ⟨eq.symm, rest⟩, ?_, low⟩
  rw [eq]
  exact hp

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Peel
