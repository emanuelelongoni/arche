import Mathlib

namespace Arche.Lessons.Counting.Signs
open Finset

variable {α : Type*} (s : Finset α)

def ev := s.powerset.filter fun t => Even #t
def od := s.powerset.filter fun t => Odd #t
def alt (n : ℕ) := ∑ k ∈ range (n+1), (-1 : ℤ)^k * n.choose k
def parity := #(ev s) = 2^(#s-1) ∧ #(od s) = 2^(#s-1) ∧ alt #s = 0

private lemma signs :
    (∑ t ∈ s.powerset, (-1 : ℤ)^#t) = alt #s ∧ alt #s = (#(ev s) : ℤ) - #(od s) := by
  have group : (∑ t ∈ s.powerset, (-1 : ℤ)^#t) = alt #s := by
    rw [sum_powerset, alt]
    apply sum_congr rfl
    intro k _
    simpa [nsmul_eq_mul, mul_comm] using sum_powersetCard k s (fun j => (-1 : ℤ)^j)
  refine ⟨group, ?_⟩
  rw [← group, ev, od, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rcases Nat.even_or_odd #t with h|h
  · simp [h.neg_one_pow, h, ← Nat.not_even_iff_odd]
  · simp [h.neg_one_pow, h, ← Nat.not_odd_iff_even]

private lemma total : #(ev s) + #(od s) = 2^#s := by
  simpa [ev, od, Nat.not_even_iff_odd] using
    card_filter_add_card_filter_not (s := s.powerset) (fun t => Even #t)

private lemma halves (hs : 0 < #s) (e : #(ev s) = #(od s)) (a : alt #s = 0)
    (t : #(ev s) + #(od s) = 2^#s) : parity s := by
  have p : 2^#s = 2^(#s-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hs]
  unfold parity
  omega

/-- comb.count.even-odd.proof-by-a-switch. Toggle one fixed point. -/
theorem switch (hs : 0 < #s) : parity s := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp hs
  let f (t : Finset α) := if a ∈ t then t.erase a else insert a t
  have inv (t) : f (f t) = t := by
    by_cases h : a ∈ t <;> simp [f,h]
  have flip (t) (ht : t ∈ s.powerset) :
      f t ∈ s.powerset ∧ (Even #(f t) ↔ Odd #t) ∧ (Odd #(f t) ↔ Even #t) := by
    have sub := mem_powerset.mp ht
    by_cases h : a ∈ t
    · rw [show f t = t.erase a by simp [f,h], card_erase_of_mem h]
      refine ⟨mem_powerset.mpr ((erase_subset ..).trans sub), ?_⟩
      have := card_pos.mpr (show t.Nonempty from ⟨a,h⟩)
      simp only [Nat.even_iff, Nat.odd_iff]; omega
    · rw [show f t = insert a t by simp [f,h], card_insert_of_notMem h]
      refine ⟨mem_powerset.mpr (insert_subset ha sub), ?_⟩
      simp only [Nat.even_iff, Nat.odd_iff]; omega
  have e : #(ev s) = #(od s) := by
    apply card_bij' (fun t _ => f t) (fun t _ => f t)
    · intro t ht
      obtain ⟨u,v⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(flip t u).1,(flip t u).2.2.mpr v⟩
    · intro t ht
      obtain ⟨u,v⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(flip t u).1,(flip t u).2.1.mpr v⟩
    all_goals exact fun t _ => inv t
  exact halves s hs e (by rw [(signs s).2,e,sub_self]) (total s)

/-- comb.count.even-odd.proof-by-the-binomial-theorem. Evaluate at −1 and 1. -/
theorem specialValues (hs : 0 < #s) : parity s := by
  have a : alt #s = 0 := by
    simpa [alt, hs.ne'] using (add_pow (-1 : ℤ) 1 #s).symm
  have e : #(ev s) = #(od s) := by have := (signs s).2; omega
  have t : #(ev s) + #(od s) = (1+1)^#s := by
    have group : #(ev s) + #(od s) = ∑ k ∈ range (#s+1), (#s).choose k := by
      rw [total, ← card_powerset s]
      calc
        _ = ∑ _t ∈ s.powerset, (1 : ℕ) := by simp
        _ = _ := by rw [sum_powerset]; simp
    rw [group, add_pow]
    simp
  exact halves s hs e a t

variable {ι : Type*} (u : Finset ι) (A : ι → Finset α)
def avoids (x : α) := ∀ i ∈ u, x ∉ A i
def inside (I : Finset ι) (x : α) := ∀ i ∈ I, x ∈ A i
open scoped Classical
def formula : Prop :=
    (#(s.filter (avoids u A)) : ℤ) =
    ∑ I ∈ u.powerset, (-1 : ℤ)^#I * #(s.filter (inside A I))

private lemma collect (point : ∀ x : α, (if avoids u A x then (1:ℤ) else 0) =
    ∑ I ∈ u.powerset, (-1 : ℤ)^#I * (if inside A I x then 1 else 0)) :
    formula s u A := by
  have h := sum_congr (s₁ := s) rfl (fun x _ => point x)
  rw [sum_comm (s := s)] at h
  simpa only [formula, ← mul_sum, sum_boole] using h

/-- comb.count.inclusion-exclusion.proof-by-single-elements. Sum over subsets of the hit indices. -/
theorem singleElements : formula s u A := by
  apply collect
  intro x
  let J := u.filter fun i => x ∈ A i
  have eq : u.powerset.filter (fun I => inside A I x) = J.powerset := by
    ext I
    simp [J, inside, subset_iff]
    grind
  have empty : avoids u A x ↔ J = ∅ := by simp [J, avoids, filter_eq_empty_iff]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, eq, empty]
  by_cases h : J = ∅
  · simp [h]
  · rw [ite_eq_right h, (signs J).1, (specialValues J (card_pos.mpr (ne_empty_iff_nonempty.mp h))).2.2]

/-- comb.count.inclusion-exclusion.proof-by-a-product. Distribute the avoidance indicators. -/
theorem product : formula s u A := by
  classical
  apply collect
  intro x
  let e (i : ι) : ℤ := if x ∈ A i then 1 else 0
  have left : (∏ i ∈ u, (-e i + 1)) = if avoids u A x then 1 else 0 := by
    have c (i) : -e i + 1 = if x ∉ A i then 1 else 0 := by
      by_cases h : x ∈ A i <;> simp [e,h]
    simp only [c, prod_boole, avoids]
    split <;> grind
  rw [← left, prod_add (fun i => -e i) (fun _ => 1)]
  apply sum_congr rfl
  intro I _
  simp [prod_neg, e, prod_boole, inside, mul_ite]
  split <;> grind

end Arche.Lessons.Counting.Signs
