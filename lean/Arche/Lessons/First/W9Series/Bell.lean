import Arche.Lessons.First.W9Series.Labelled
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The recursion and the series of the Bell numbers

`B n` is the number of partitions of a set with `n` elements. Mathlib's `Nat.bell` is not used.
-/

namespace Arche.Lessons.First.W9Series.Bell

open PowerSeries Finset Labelled

noncomputable section

/-- `comb.genfun.stirling-bell`: the number of partitions of the set of the first `n` numbers. -/
def B (n : ℕ) : ℕ := Nat.card (Finpartition (univ : Finset (Fin n)))

/-! ### Step 1: sort by the elements outside the block of one element -/

section Block

variable {α : Type*} [DecidableEq α] {s : Finset α} {a : α}

/-- From `K ⊆ s` and a partition of `K`: add the block that consists of `a` and of the elements of
`s` outside `K`. -/
def addBlock (ha : a ∉ s) (p : Σ K : {K // K ∈ s.powerset}, Finpartition K.1) :
    Finpartition (insert a s) :=
  p.2.extend (b := insert a (s \ p.1.1)) (insert_nonempty _ _).ne_empty
    (disjoint_insert_right.mpr
      ⟨fun h => ha (mem_powerset.mp p.1.2 h), disjoint_sdiff⟩)
    (by
      change p.1.1 ∪ insert a (s \ p.1.1) = _
      rw [union_insert, union_sdiff_of_subset (mem_powerset.mp p.1.2)])

lemma parts_addBlock (ha : a ∉ s) (p : Σ K : {K // K ∈ s.powerset}, Finpartition K.1) :
    (addBlock ha p).parts = insert (insert a (s \ p.1.1)) p.2.parts := rfl

/-- `K` is the set of the elements that are not in the block of `a`. -/
lemma outside_addBlock (ha : a ∉ s) (p : Σ K : {K // K ∈ s.powerset}, Finpartition K.1) :
    p.1.1 = insert a s \ (addBlock ha p).part a := by
  have h : (addBlock ha p).part a = insert a (s \ p.1.1) :=
    Finpartition.part_eq_of_mem _ (by rw [parts_addBlock]; exact mem_insert_self _ _)
      (mem_insert_self _ _)
  have hK := mem_powerset.mp p.1.2
  rw [h]
  ext x
  simp only [mem_sdiff, mem_insert]
  constructor
  · intro hx
    refine ⟨Or.inr (hK hx), ?_⟩
    rintro (rfl | h')
    · exact ha (hK hx)
    · exact h'.2 hx
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases h1 with rfl | h1
    · exact h2 (Or.inl rfl)
    · exact h2 (Or.inr ⟨h1, hx⟩)

/-- Every `K` and every partition of `K` come from exactly one partition. -/
lemma addBlock_bijective (ha : a ∉ s) : Function.Bijective (addBlock (s := s) ha) := by
  constructor
  · intro p q h
    have hK : p.1 = q.1 := Subtype.ext (by
      rw [outside_addBlock ha p, outside_addBlock ha q, h])
    obtain ⟨⟨K, hKs⟩, P⟩ := p
    obtain ⟨⟨L, hLs⟩, Q⟩ := q
    obtain rfl : K = L := congrArg Subtype.val hK
    have new (P : Finpartition K) : insert a (s \ K) ∉ P.parts := fun h' =>
      ha (mem_powerset.mp hKs (P.le h' (mem_insert_self _ _)))
    have hp : insert (insert a (s \ K)) P.parts = insert (insert a (s \ K)) Q.parts :=
      congrArg Finpartition.parts h
    have : P = Q := Finpartition.ext (by
      rw [← erase_insert (new P), hp, erase_insert (new Q)])
    rw [this]
  · intro P
    have hmem : a ∈ insert a s := mem_insert_self _ _
    have hpart : P.part a ∈ P.parts := P.part_mem.mpr hmem
    have hsub : insert a s \ P.part a ⊆ s := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp h1 with rfl | h1
      · exact absurd (P.mem_part hmem) h2
      · exact h1
    -- the other blocks form a partition of `K`
    let Q : Finpartition (insert a s \ P.part a) :=
      P.ofSubset (parts := P.parts.erase (P.part a)) (erase_subset _ _) (by
        ext x
        simp only [mem_sup, id, mem_erase, mem_sdiff]
        constructor
        · rintro ⟨t, ⟨hne, ht⟩, hx⟩
          exact ⟨P.le ht hx, fun hx' => hne (P.eq_of_mem_parts ht hpart hx hx')⟩
        · rintro ⟨hx, hx'⟩
          obtain ⟨t, ht, hxt⟩ := P.exists_mem hx
          exact ⟨t, ⟨fun h => hx' (h ▸ hxt), ht⟩, hxt⟩)
    refine ⟨⟨⟨_, mem_powerset.mpr hsub⟩, Q⟩, Finpartition.ext ?_⟩
    have hblock : insert a (s \ (insert a s \ P.part a)) = P.part a := by
      ext x
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact P.mem_part hmem
        · by_contra h
          exact h2 ⟨Or.inr h1, h⟩
      · intro hx
        rcases mem_insert.mp (P.part_subset a hx) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, fun h' => h'.2 hx⟩
    rw [parts_addBlock]
    change insert (insert a (s \ (insert a s \ P.part a))) (P.parts.erase (P.part a)) = _
    rw [hblock, insert_erase hpart]

/-- The sets `K` with `k` elements number `n choose k`, and each has `B_k` partitions. -/
lemma card_insert_partitions (ha : a ∉ s)
    (h : ∀ K ⊆ s, Nat.card (Finpartition K) = B K.card) :
    Nat.card (Finpartition (insert a s)) =
      ∑ k ∈ range (s.card + 1), s.card.choose k * B k := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (addBlock_bijective ha)), Nat.card_sigma,
    sum_coe_sort s.powerset fun K => Nat.card (Finpartition K),
    sum_congr rfl fun K hK => h K (mem_powerset.mp hK), sum_powerset_apply_card]
  rfl

end Block

/-- The number of partitions depends only on the number of elements. -/
theorem card_partitions : ∀ (n : ℕ) {α : Type} [DecidableEq α] (s : Finset α), s.card = n →
    Nat.card (Finpartition s) = B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · intro α _ s hs
      obtain rfl := card_eq_zero.mp hs
      have one {β : Type} [DecidableEq β] : Nat.card (Finpartition (∅ : Finset β)) = 1 :=
        Nat.card_unique (α := Finpartition (⊥ : Finset β))
      rw [one, B, univ_eq_empty, one]
    · have key {β : Type} [DecidableEq β] (t : Finset β) (ht : t.card = n + 1) :
          Nat.card (Finpartition t) = ∑ k ∈ range (n + 1), n.choose k * B k := by
        obtain ⟨a, s, ha, rfl, hs⟩ := card_eq_succ.mp ht
        rw [card_insert_partitions ha fun K hK =>
          ih _ (Nat.lt_succ_of_le (hs ▸ card_le_card hK)) K rfl, hs]
      intro α _ s hs
      rw [key s hs, B, key univ (by simp)]

/-- Part (a). The last of the `n + 1` elements is `Fin.last n`. -/
theorem recursion (n : ℕ) : B (n + 1) = ∑ k ∈ range (n + 1), n.choose k * B k := by
  have h : insert (Fin.last n) (univ.erase (Fin.last n)) = univ := insert_erase (mem_univ _)
  have c : (univ.erase (Fin.last n)).card = n := by simp
  rw [B, ← h, card_insert_partitions (notMem_erase _ _) fun K _ => card_partitions _ K rfl, c]

lemma B_zero : B 0 = 1 := by
  rw [B, univ_eq_empty]
  exact Nat.card_unique (α := Finpartition (⊥ : Finset (Fin 0)))

/-! ### Step 2: the equation for the series -/

/-- The series `∑ B_n X^n / n!`. -/
def bellSeries : ℚ⟦X⟧ := egf fun n => (B n : ℚ)

lemma derivative_bellSeries : derivative bellSeries = exp ℚ * bellSeries := by
  rw [bellSeries, derivative_egf, mul_comm, exp_eq_egf, egf_mul]
  congr 1
  funext n
  rw [recursion]
  push_cast
  exact sum_congr rfl fun k _ => (mul_one _).symm

/-! ### Step 3: the right side satisfies the same equation -/

/-- `exp(A)`, the sum of `A^n / n!`, for a series `A` with the constant coefficient `0`. -/
def expo (A : ℚ⟦X⟧) : ℚ⟦X⟧ := (exp ℚ).subst A

/-- The first `N` terms of `∑ A^n / n!`. -/
def partialExp (A : ℚ⟦X⟧) (N : ℕ) : ℚ⟦X⟧ := ∑ n ∈ range N, C (1 / n.factorial : ℚ) * A ^ n

/-- The coefficient of `X^m` in `∑ A^n / n!` is that of a finite sum. -/
lemma coeff_expo {A : ℚ⟦X⟧} (h : constantCoeff A = 0) {m N : ℕ} (hN : m < N) :
    coeff m (expo A) = coeff m (partialExp A N) := by
  have small (n : ℕ) (hn : m < n) : coeff m (A ^ n) = 0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) n) m hn
  rw [expo, coeff_subst' (HasSubst.of_constantCoeff_zero' h), finsum_eq_sum_of_support_subset
    (s := range N), partialExp, map_sum]
  · refine sum_congr rfl fun n _ => ?_
    rw [coeff_exp, coeff_C_mul]
    rfl
  · intro n hn
    by_contra hn'
    exact hn (by
      change coeff n (exp ℚ) • coeff m (A ^ n) = 0
      rw [small n (by simp at hn'; omega), smul_zero])

/-- The equations `(A^n)' = n A^(n-1) A'`, divided by `n!` and added. -/
lemma derivative_partialExp (A : ℚ⟦X⟧) (N : ℕ) :
    derivative (partialExp A (N + 1)) = derivative A * partialExp A N := by
  rw [partialExp, partialExp, sum_range_succ', map_add, map_sum, mul_sum]
  have h0 : derivative (C (1 / (0 : ℕ).factorial : ℚ) * A ^ 0) = 0 := by simp
  rw [h0, add_zero]
  refine sum_congr rfl fun n _ => ?_
  have q : (1 / (n + 1).factorial : ℚ) * (n + 1 : ℕ) = 1 / n.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have power : derivative (A ^ (n + 1)) = C ((n + 1 : ℕ) : ℚ) * A ^ n * derivative A := by
    rw [derivative_pow, Nat.add_sub_cancel, map_natCast]
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, power, ← q, map_mul]
  ring

/-- `exp(A)' = A' exp(A)`. -/
lemma derivative_expo {A : ℚ⟦X⟧} (h : constantCoeff A = 0) :
    derivative (expo A) = derivative A * expo A := by
  ext m
  rw [coeff_derivative, coeff_expo h (Nat.lt_succ_self (m + 1)), ← coeff_derivative,
    derivative_partialExp, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [coeff_expo h (Nat.lt_succ_of_le (HasAntidiagonal.mem_antidiagonal.mp hp ▸
    Nat.le_add_left _ _))]

lemma constantCoeff_expo {A : ℚ⟦X⟧} (h : constantCoeff A = 0) : constantCoeff (expo A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expo h Nat.zero_lt_one]
  simp [partialExp]

lemma constantCoeff_exp_sub_one : constantCoeff (exp ℚ - 1) = 0 := by simp

/-- For `A = exp(X) - 1` we have `A' = exp(X)`. -/
lemma derivative_exp_sub_one : derivative (exp ℚ - 1) = exp ℚ := by
  rw [map_sub, derivative_one, sub_zero, exp_eq_egf, derivative_egf]

/-! ### Step 4: the equation has one solution -/

lemma unique_solution {F G : ℚ⟦X⟧} (hF : derivative F = exp ℚ * F) (hG : derivative G = exp ℚ * G)
    (h : constantCoeff F = constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply] using h
    · have next {H : ℚ⟦X⟧} (hH : derivative H = exp ℚ * H) : coeff (n + 1) H * (n + 1) =
          ∑ p ∈ antidiagonal n, coeff p.1 (exp ℚ) * coeff p.2 H := by
        rw [← coeff_derivative, hH, coeff_mul]
      have e : coeff (n + 1) F * ((n : ℚ) + 1) = coeff (n + 1) G * (n + 1) := by
        rw [next hF, next hG]
        refine sum_congr rfl fun p hp => ?_
        rw [ih p.2 (Nat.lt_succ_of_le (HasAntidiagonal.mem_antidiagonal.mp hp ▸
          Nat.le_add_left _ _))]
      exact mul_right_cancel₀ (by positivity) e

/-- Part (b). -/
theorem series : bellSeries = expo (exp ℚ - 1) := by
  refine unique_solution derivative_bellSeries ?_ ?_
  · rw [derivative_expo constantCoeff_exp_sub_one, derivative_exp_sub_one]
  · rw [constantCoeff_expo constantCoeff_exp_sub_one, ← coeff_zero_eq_constantCoeff_apply,
      bellSeries, coeff_egf, B_zero]
    simp

theorem values : B 0 = 1 ∧ B 1 = 1 ∧ B 2 = 2 ∧ B 3 = 5 ∧ B 4 = 15 ∧ B 5 = 52 ∧ B 6 = 203 := by
  have h0 := B_zero
  have h1 : B 1 = 1 := by rw [recursion]; simp [h0]
  have h2 : B 2 = 2 := by rw [recursion]; simp [sum_range_succ, h0, h1]
  have h3 : B 3 = 5 := by rw [recursion]; simp [sum_range_succ, h0, h1, h2]
  have h4 : B 4 = 15 := by rw [recursion]; simp [sum_range_succ, h0, h1, h2, h3, Nat.choose]
  have h5 : B 5 = 52 := by rw [recursion]; simp [sum_range_succ, h0, h1, h2, h3, h4, Nat.choose]
  have h6 : B 6 = 203 := by
    rw [recursion]; simp [sum_range_succ, h0, h1, h2, h3, h4, h5, Nat.choose]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- `comb.genfun.bell-recursion.proof`. The recursion, by the bijection that takes away the block
of the last element; the series, as the only solution of `F' = exp(X) F` with constant coefficient
`1`; and the first values. The first clause says that `B n` belongs to every set with `n`
elements. -/
theorem bell_recursion :
    (∀ {α : Type} [DecidableEq α] (s : Finset α), Nat.card (Finpartition s) = B s.card) ∧
    (∀ n, B (n + 1) = ∑ k ∈ range (n + 1), n.choose k * B k) ∧
    (egf fun n => (B n : ℚ)) = (exp ℚ).subst (exp ℚ - 1) ∧
    (B 0 = 1 ∧ B 1 = 1 ∧ B 2 = 2 ∧ B 3 = 5 ∧ B 4 = 15 ∧ B 5 = 52 ∧ B 6 = 203) :=
  ⟨fun s => card_partitions _ s rfl, recursion, series, values⟩

end

end Arche.Lessons.First.W9Series.Bell
