import Arche.Lessons.CertFour.PermSign.Shared

set_option autoImplicit false

/-! `grp.permutations.adjacent-length-is-inversions`: the least number of adjacent transpositions
whose product is a permutation is its number of inversions. -/

namespace Arche.Lessons.CertFour.PermSign.AdjacentLength

open Equiv Equiv.Perm Finset Shared

variable {n : ℕ}

/-- No fewer: each factor adds at most one inversion, and `e` has none. -/
lemma inv_le_length {l : List (Perm (Fin n))} (h : ∀ t ∈ l, Adjacent t) : inv l.prod ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => rw [List.prod_nil, inv_one]; exact Nat.zero_le _
  | append_singleton l t ih =>
    have old := ih fun s hs => h s (by simp [hs])
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    rcases inv_step l.prod (h t (by simp)) with e | e <;> omega

/-- An increasing row of all the points is `1 2 ⋯ n`. -/
lemma eq_id_of_strictMono {f : Fin n → Fin n} (h : StrictMono f) (s : Function.Surjective f)
    (i : Fin n) : f i = i :=
  congrArg (fun e : Fin n ≃o Fin n => e i)
    (Subsingleton.elim (h.orderIsoOfSurjective f s) (OrderIso.refl _))

lemma eq_one_of_strictMono {σ : Perm (Fin n)} (h : StrictMono σ) : σ = 1 :=
  Equiv.ext (eq_id_of_strictMono h σ.surjective)

/-- If `π ≠ e`, two neighbouring entries are out of order. -/
lemma exists_descent {π : Perm (Fin n)} (ne : π ≠ 1) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ π j < π i := by
  by_contra! up
  apply ne
  apply eq_one_of_strictMono
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    exact lt_of_le_of_ne (up i.castSucc i.succ (by simp)) (π.injective.ne (Fin.castSucc_lt_succ).ne)

/-- Enough: remove one inversion at a time. -/
lemma exists_word (σ : Perm (Fin n)) :
    ∃ l : List (Perm (Fin n)), (∀ t ∈ l, Adjacent t) ∧ l.prod = σ ∧ l.length = inv σ := by
  induction m : inv σ generalizing σ with
  | zero =>
    have : σ = 1 := by
      by_contra ne
      obtain ⟨i, j, e, h⟩ := exists_descent ne
      have := (inv_mul_adjacent σ e).2 h
      omega
    exact ⟨[], by simp, by simp [this], rfl⟩
  | succ m ih =>
    have ne : σ ≠ 1 := fun h => by rw [h, inv_one] at m; omega
    obtain ⟨i, j, e, h⟩ := exists_descent ne
    have less := (inv_mul_adjacent σ e).2 h
    obtain ⟨l, h1, h2, h3⟩ := ih (σ * swap i j) (by omega)
    refine ⟨l ++ [swap i j], ?_, ?_, by simp [h3]⟩
    · intro t ht
      rcases List.mem_append.mp ht with k | k
      · exact h1 t k
      · exact ⟨i, j, e, List.mem_singleton.mp k⟩
    · rw [List.prod_append, List.prod_singleton, h2, mul_assoc, swap_mul_self, mul_one]

/-- There are `n(n-1)/2` pairs of positions. -/
lemma card_pairs (n : ℕ) :
    (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n * (n - 1) / 2 := by
  rw [card_filter, Fintype.sum_prod_type_right]
  have : ∀ j : Fin n, ∑ i : Fin n, (if i < j then 1 else 0) = j.val := by
    intro j
    rw [← card_filter, filter_gt_eq_Iio, Fin.card_Iio]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, sum_range_id]

lemma inversions_subset (σ : Perm (Fin n)) :
    inversions σ ⊆ univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
  intro p hp
  simp [(mem_inversions.mp hp).1]

/-- All pairs are inversions exactly for the row `n n-1 ⋯ 1`. -/
lemma inv_eq_max_iff (σ : Perm (Fin n)) : inv σ = n * (n - 1) / 2 ↔ ∀ i, σ i = i.rev := by
  rw [← card_pairs, inv]
  constructor
  · intro h i
    have all := eq_of_subset_of_card_le (inversions_subset σ) h.ge
    have anti : StrictMono (Fin.rev ∘ σ) := by
      intro p q pq
      have : (p, q) ∈ inversions σ := by rw [all]; simp [pq]
      exact Fin.rev_lt_rev.mpr (mem_inversions.mp this).2
    have := eq_id_of_strictMono anti (Fin.rev_surjective.comp σ.surjective) i
    simp only [Function.comp] at this
    rw [← Fin.rev_rev (σ i), this]
  · intro h
    congr 1
    ext p
    simp [mem_inversions, h, Fin.rev_lt_rev]

/-- Source:
grp.permutations.adjacent-length-is-inversions.proof-each-adjacent-swap-moves-the-inversion-count-by-one. -/
theorem leastNumberOfAdjacentTranspositions (n : ℕ) :
    (∀ σ : Perm (Fin n), IsLeast {m : ℕ | ∃ l : List (Perm (Fin n)),
      (∀ t ∈ l, Adjacent t) ∧ l.prod = σ ∧ l.length = m} (inv σ)) ∧
    (∀ σ : Perm (Fin n), inv σ ≤ n * (n - 1) / 2) ∧
    (∀ σ : Perm (Fin n), inv σ = n * (n - 1) / 2 ↔ ∀ i, σ i = i.rev) ∧
    inv (Fin.revPerm : Perm (Fin n)) = n * (n - 1) / 2 := by
  refine ⟨fun σ => ⟨exists_word σ, ?_⟩, fun σ => ?_, inv_eq_max_iff,
    (inv_eq_max_iff _).mpr fun i => rfl⟩
  · rintro m ⟨l, h, rfl, rfl⟩
    exact inv_le_length h
  · rw [← card_pairs]
    exact card_le_card (inversions_subset σ)

end Arche.Lessons.CertFour.PermSign.AdjacentLength
