import Arche.Lessons.Complexity.Sorting

namespace Arche.Lessons.Astra.ClaimsEntropy1.Sorting

open Arche.Lessons.Complexity.Sorting Finset Real
noncomputable section

variable {n : ℕ}

lemma kraft (t : Tree n) (S : Finset (OrderingOf n))
    (ok : ∀ p ∈ S, (run p t).1 = p) :
    ∑ p ∈ S, ((2 : ℝ) ^ (run p t).2)⁻¹ ≤ 1 := by
  induction t generalizing S with
  | done a =>
    have hc : S.card ≤ 1 :=
      card_le_one.mpr fun x hx y hy => (ok x hx).symm.trans (ok y hy)
    simpa [run] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hc)
  | ask i j y z iy iz =>
    specialize iy (S.filter fun p => p i < p j) (by
      intro p hp
      obtain ⟨h, hi⟩ := mem_filter.mp hp
      simpa [run, hi] using ok p h)
    specialize iz (S.filter fun p => ¬p i < p j) (by
      intro p hp
      obtain ⟨h, hi⟩ := mem_filter.mp hp
      simpa [run, hi] using ok p h)
    rw [← sum_filter_add_sum_filter_not S (fun p => p i < p j)]
    have E (t : Tree n) (p : OrderingOf n) :
        ((2:ℝ) ^ ((run p t).2 + 1))⁻¹ = ((2:ℝ) ^ (run p t).2)⁻¹ * 2⁻¹ := by
      rw [pow_succ, mul_inv]
    refine le_trans (b := (∑ p ∈ S.filter fun p => p i < p j, ((2:ℝ) ^ (run p y).2)⁻¹) * 2⁻¹ +
      (∑ p ∈ S.filter fun p => ¬p i < p j, ((2:ℝ) ^ (run p z).2)⁻¹) * 2⁻¹) ?_ (by linarith)
    rw [sum_mul, sum_mul]
    apply le_of_eq
    congr 1
    · exact sum_congr rfl fun p hp => by simp [run, (mem_filter.mp hp).2, E]
    · exact sum_congr rfl fun p hp => by simp [run, (mem_filter.mp hp).2, E]

theorem average (t : Tree n) (ok : ∀ p, (run p t).1 = p) :
    log n.factorial / log 2 ≤ (∑ p, ((run p t).2 : ℝ)) / n.factorial := by
  have h := kraft t univ (fun p _ => ok p)
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hl : 0 < log 2 := log_pos (by norm_num)
  have H : ∑ p : OrderingOf n, (log n.factorial - ((run p t).2 : ℝ) * log 2 + 1)
      ≤ (n.factorial : ℝ) * ∑ p, ((2 : ℝ) ^ (run p t).2)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    apply (Real.add_one_le_exp _).trans
    rw [exp_sub, exp_log hn, ← log_pow, exp_log (by positivity), div_eq_mul_inv]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at H
  rw [show Fintype.card (OrderingOf n) = n.factorial by simp [OrderingOf, Fintype.card_perm]] at H
  apply (div_le_div_iff₀ hl hn).mpr
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

abbrev C := Fin 5
def ranked (p : OrderingOf 5) (a b c d e : C) : Prop :=
  p.symm 0 = a ∧ p.symm 1 = b ∧ p.symm 2 = c ∧ p.symm 3 = d ∧ p.symm 4 = e

open Classical in
def finish (a b c d e : C) : Tree 5 :=
  .done (if h : ∃ p, ranked p a b c d e then h.choose else 1)

lemma finish_ok (p : OrderingOf 5) (a b c d e : C)
    (ab : p a < p b) (bc : p b < p c) (cd : p c < p d) (de : p d < p e) :
    run p (finish a b c d e) = (p, 0) := by
  have hr : ranked p a b c d e := by
    unfold ranked
    simp only [Equiv.symm_apply_eq]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have h : ∃ q, ranked q a b c d e := ⟨p, hr⟩
  have he : h.choose = p := by
    obtain ⟨a₁,b₁,c₁,d₁,e₁⟩ := hr
    obtain ⟨a₂,b₂,c₂,d₂,e₂⟩ := h.choose_spec
    have hh : h.choose.symm = p.symm := by
      apply Equiv.ext
      intro i
      fin_cases i <;> first | exact a₂.trans a₁.symm | exact b₂.trans b₁.symm | exact c₂.trans c₁.symm | exact d₂.trans d₁.symm | exact e₂.trans e₁.symm
    exact congrArg Equiv.symm hh
  simp [finish, dite_eq_left h, he, run]

def put (a b c d x : C) : Tree 5 :=
  .ask x b (.ask x a (finish x a b c d) (finish a x b c d))
           (.ask x c (finish a b x c d) (finish a b c x d))

lemma put_ok (p : OrderingOf 5) (a b c d x : C)
    (ab : p a < p b) (bc : p b < p c) (cd : p c < p d) (xd : p x < p d)
    (xa : p x ≠ p a) (xb : p x ≠ p b) (xc : p x ≠ p c) :
    run p (put a b c d x) = (p, 2) := by
  simp only [put, run]
  split_ifs <;> rw [finish_ok p _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]

def lastFour (a b c d e : C) : Tree 5 :=
  .ask e b (.ask e a (put e a b d c) (put a e b d c))
           (.ask e d (put a b e d c) (put a b d e c))

lemma lastFour_ok (p : OrderingOf 5) (a b c d e : C)
    (ab : p a < p b) (bd : p b < p d) (cd : p c < p d)
    (ca : p c ≠ p a) (cb : p c ≠ p b) (ce : p c ≠ p e)
    (ea : p e ≠ p a) (eb : p e ≠ p b) (ed : p e ≠ p d) :
    run p (lastFour a b c d e) = (p, 4) := by
  simp only [lastFour, run]
  split_ifs <;> rw [put_ok p _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]

def joinPairs (a b c d : C) : Tree 5 :=
  .ask b d (lastFour a b c d 4) (lastFour c d a b 4)

def five : Tree 5 :=
  .ask 0 1 (.ask 2 3 (joinPairs 0 1 2 3) (joinPairs 0 1 3 2))
           (.ask 2 3 (joinPairs 1 0 2 3) (joinPairs 1 0 3 2))

lemma five_ok (p : OrderingOf 5) : run p five = (p, 7) := by
  have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
  have h23 : p 2 ≠ p 3 := p.injective.ne (by decide)
  have h02 : p 0 ≠ p 2 := p.injective.ne (by decide)
  have h03 : p 0 ≠ p 3 := p.injective.ne (by decide)
  have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
  have h13 : p 1 ≠ p 3 := p.injective.ne (by decide)
  simp only [five, joinPairs, run]
  split_ifs <;> rw [lastFour_ok p _ _ _ _ _ (by omega) (by omega) (by omega)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))]

theorem certificate :
    (∀ (n : ℕ) (t : Tree n), (∀ p, (run p t).1 = p) →
      log n.factorial / log 2 ≤ (∑ p, ((run p t).2 : ℝ)) / n.factorial) ∧
    IsLeast {k : ℕ | ∃ t : Tree 5, ∀ p, (run p t).1 = p ∧ (run p t).2 ≤ k} 7 := by
  refine ⟨fun _ => average, ⟨five, fun p => by simp [five_ok]⟩, ?_⟩
  rintro k ⟨t, ok⟩
  obtain ⟨p, _, h⟩ := adversary t univ univ_nonempty (fun q _ => (ok q).1)
  simp [OrderingOf, Fintype.card_perm] at h
  by_contra! hk
  have hp : (run p t).2 ≤ 6 := by have := (ok p).2; omega
  exact (by decide : ¬ Nat.factorial 5 ≤ 2 ^ 6) (h.trans (Nat.pow_le_pow_right (by decide) hp))

end
end Arche.Lessons.Astra.ClaimsEntropy1.Sorting
