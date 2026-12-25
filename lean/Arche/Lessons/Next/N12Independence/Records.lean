import Arche.Lessons.Next.N12Independence.FiniteShared

/-! Records and peaks of a list of different numbers in random order. -/

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Records
open Finset Equiv Arche.Lessons.FiniteChance.Space Arche.Lessons.Next.N12Independence.FiniteShared
open scoped Classical

variable {n : ℕ} (x : Fin n → ℝ)

/-- In the order `σ` the number `x (σ i)` stands at place `i`. Place `i` is a record if its number is
larger than all numbers before it. -/
def Record (i : Fin n) (σ : Perm (Fin n)) : Prop := ∀ k < i, x (σ k) < x (σ i)

/-- Two places are neighbours. -/
def Neighbour (i k : Fin n) : Prop := k.val = i.val + 1 ∨ i.val = k.val + 1

/-- Place `i` is a peak if its number is larger than those of its neighbours. -/
def Peak (i : Fin n) (σ : Perm (Fin n)) : Prop := ∀ k, Neighbour i k → x (σ k) < x (σ i)

/-- Place `i` carries the largest number in the set `M` of places. -/
def Top (M : Finset (Fin n)) (i : Fin n) (σ : Perm (Fin n)) : Prop := ∀ k ∈ M, x (σ k) ≤ x (σ i)

variable {x}

/-- Step 1, for a class `C` of orders which is kept if the numbers in two places of `M` are exchanged:
each place of `M` carries the largest number in `M` in the same part of the class. -/
theorem top_in_class (hx : Function.Injective x) (M : Finset (Fin n)) (C : Perm (Fin n) → Prop)
    (hC : ∀ i ∈ M, ∀ k ∈ M, ∀ σ, C σ → C (σ * swap i k)) {i : Fin n} (hi : i ∈ M) :
    #M * #{σ | C σ ∧ Top x M i σ} = #{σ | C σ} := by
  -- exchanging the numbers in the places `i` and `k` carries one set of orders to the other
  have carry (i k : Fin n) (hi : i ∈ M) (hk : k ∈ M) (σ : Perm (Fin n))
      (h : C σ ∧ Top x M i σ) : C (σ * swap i k) ∧ Top x M k (σ * swap i k) := by
    refine ⟨hC i hi k hk σ h.1, fun l hl => ?_⟩
    simp only [Perm.mul_apply, swap_apply_right]
    apply h.2
    rw [swap_apply_def]
    split_ifs <;> assumption
  have equal (k : Fin n) (hk : k ∈ M) :
      #{σ | C σ ∧ Top x M k σ} = #{σ | C σ ∧ Top x M i σ} := by
    refine card_bij (fun σ _ => σ * swap k i) ?_ ?_ ?_
    · intro σ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      exact carry k i hk hi σ h
    · intro σ _ τ _ h
      exact mul_right_cancel h
    · intro σ h
      simp only [mem_filter, mem_univ, true_and] at h
      refine ⟨σ * swap k i, ?_, by rw [mul_assoc, swap_mul_self, mul_one]⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [swap_comm]
      exact carry i k hi hk σ h
  -- exactly one place carries the largest number, so the numbers of orders add up
  have cover : ({σ | C σ} : Finset (Perm (Fin n))) =
      M.biUnion fun k => {σ | C σ ∧ Top x M k σ} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro h
      obtain ⟨k, hk, top⟩ := exists_max_image M (fun k => x (σ k)) ⟨i, hi⟩
      exact ⟨k, hk, h, top⟩
    · rintro ⟨_, _, h, _⟩
      exact h
  rw [cover, card_biUnion, sum_congr rfl equal, sum_const, smul_eq_mul]
  intro k hk l hl ne
  rw [Function.onFun, disjoint_left]
  intro σ a b
  simp only [mem_filter, mem_univ, true_and] at a b
  exact ne (σ.injective (hx (le_antisymm (b.2 k hk) (a.2 l hl))))

/-- Step 1. Each place of a set `M` of `m` places carries the largest number in `M` with the
chance `1 / m`. -/
theorem top_chance (hx : Function.Injective x) {M : Finset (Fin n)} {i : Fin n} (hi : i ∈ M) :
    P (uniform (Perm (Fin n))) (Top x M i) = 1 / #M := by
  have h := top_in_class hx M (fun _ => True) (fun _ _ _ _ _ _ => trivial) hi
  simp only [true_and, filter_true, card_univ] at h
  have m0 : (#M : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i, hi⟩).ne'
  have c0 : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [P_uniform, div_eq_div_iff c0 m0, one_mul, ← h]
  push_cast
  ring

/-- To be larger than all others means to be the largest. -/
lemma top_iff (hx : Function.Injective x) (M : Finset (Fin n)) (i : Fin n) (σ : Perm (Fin n)) :
    Top x M i σ ↔ ∀ k ∈ M, k ≠ i → x (σ k) < x (σ i) := by
  constructor
  · intro h k hk ne
    exact (h k hk).lt_of_ne fun e => ne (σ.injective (hx e))
  · intro h k hk
    by_cases e : k = i
    · rw [e]
    · exact (h k hk e).le

lemma record_iff (hx : Function.Injective x) (i : Fin n) (σ : Perm (Fin n)) :
    Record x i σ ↔ Top x (Iic i) i σ := by
  rw [top_iff hx]
  constructor
  · intro h k hk ne
    exact h k ((mem_Iic.mp hk).lt_of_ne ne)
  · intro h k hk
    exact h k (mem_Iic.mpr hk.le) hk.ne

/-- Step 2. Place `i`, counted from `0`, is a record with the chance `1 / (i + 1)`. -/
theorem record_chance (hx : Function.Injective x) (i : Fin n) :
    P (uniform (Perm (Fin n))) (Record x i) = 1 / (i.val + 1 : ℝ) := by
  rw [show Record x i = Top x (Iic i) i from funext fun σ => propext (record_iff hx i σ),
    top_chance hx (mem_Iic.mpr le_rfl), Fin.card_Iic]
  push_cast
  rfl

/-- The expected number of events that happen is the sum of the chances. -/
lemma expected_number (A : Fin n → Perm (Fin n) → Prop) :
    E (uniform (Perm (Fin n))) (fun σ => (#{i | A i σ} : ℝ)) =
      ∑ i, P (uniform (Perm (Fin n))) (A i) := by
  unfold P
  rw [← sums]
  congr 1
  ext σ
  simp

/-- Step 2. The average number of records is `1 + 1/2 + ... + 1/n`. -/
theorem records (hx : Function.Injective x) :
    E (uniform (Perm (Fin n))) (fun σ => (#{i | Record x i σ} : ℝ)) =
      ∑ i ∈ range n, 1 / (i + 1 : ℝ) := by
  rw [expected_number]
  simp only [record_chance hx]
  exact Fin.sum_univ_eq_sum_range (fun i => 1 / (i + 1 : ℝ)) n

lemma peak_iff (hx : Function.Injective x) (i : Fin n) (σ : Perm (Fin n)) :
    Peak x i σ ↔ Top x {k | k = i ∨ Neighbour i k} i σ := by
  rw [top_iff hx]
  constructor
  · intro h k hk ne
    simp only [mem_filter, mem_univ, true_and] at hk
    exact h k (hk.resolve_left ne)
  · intro h k hk
    refine h k (by simp [hk]) fun e => ?_
    subst e
    simp [Neighbour] at hk

/-- A place with its neighbours: two places at the ends, and three places elsewhere. -/
lemma neighbourhood (hn : 2 ≤ n) (i : Fin n) :
    #{k : Fin n | k = i ∨ Neighbour i k} = if i.val = 0 ∨ i.val + 1 = n then 2 else 3 := by
  have lt := i.isLt
  split_ifs with h
  · rw [card_eq_two]
    rcases h with h | h
    · refine ⟨i, ⟨1, by omega⟩, by simp [Fin.ext_iff, h], ?_⟩
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Neighbour, Fin.ext_iff]
      omega
    · refine ⟨i, ⟨i.val - 1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega, ?_⟩
      ext k
      have := k.isLt
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Neighbour, Fin.ext_iff]
      omega
  · rw [card_eq_three]
    refine ⟨i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
    · ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Neighbour, Fin.ext_iff]
      omega

/-- Step 3. The first and the last place are peaks with the chance `1/2`, the others with `1/3`. -/
theorem peak_chance (hx : Function.Injective x) (hn : 2 ≤ n) (i : Fin n) :
    P (uniform (Perm (Fin n))) (Peak x i) =
      if i.val = 0 ∨ i.val + 1 = n then 1 / 2 else 1 / 3 := by
  rw [show Peak x i = Top x {k | k = i ∨ Neighbour i k} i from funext fun σ => propext (peak_iff hx i σ),
    top_chance hx (by simp), neighbourhood hn]
  split_ifs <;> norm_num

/-- Step 3. The average number of peaks is `(n + 1) / 3`. -/
theorem peaks (hx : Function.Injective x) (hn : 2 ≤ n) :
    E (uniform (Perm (Fin n))) (fun σ => (#{i | Peak x i σ} : ℝ)) = (n + 1 : ℝ) / 3 := by
  rw [expected_number]
  simp only [peak_chance hx hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have inner (k : Fin m) : ¬ ((k.castSucc.succ).val = 0 ∨ (k.castSucc.succ).val + 1 = m + 2) := by
    have := k.isLt
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  simp only [inner, ite_false]
  simp
  ring

/-- Step 4. For `i < j` the orders in which `j` is a record are sorted by everything that stands at
the places from `j` on; this also fixes the set of the first `j` numbers. In each class place `i` is a
record in the part `1 / (i + 1)`. -/
theorem records_independent (hx : Function.Injective x) {i j : Fin n} (hij : i < j) :
    IndepEvents (uniform (Perm (Fin n))) (Record x i) (Record x j) := by
  let rest (σ : Perm (Fin n)) : {k // j ≤ k} → Fin n := fun k => σ k
  have each (r : {k // j ≤ k} → Fin n) :
      (i.val + 1) * #{σ | (Record x j σ ∧ rest σ = r) ∧ Record x i σ} =
        #{σ | Record x j σ ∧ rest σ = r} := by
    have h := top_in_class hx (Iic i) (fun σ => Record x j σ ∧ rest σ = r) ?_ (mem_Iic.mpr le_rfl)
    · simp only [Fin.card_Iic, ← record_iff hx] at h
      convert h
    -- exchanging two numbers before place `j` keeps the class
    intro a ha b hb σ hσ
    have aj : a < j := (mem_Iic.mp ha).trans_lt hij
    have bj : b < j := (mem_Iic.mp hb).trans_lt hij
    have fixed (k : Fin n) (hk : j ≤ k) : swap a b k = k :=
      swap_apply_of_ne_of_ne (aj.trans_le hk).ne' (bj.trans_le hk).ne'
    constructor
    · intro k hk
      simp only [Perm.mul_apply, fixed j le_rfl]
      apply hσ.1
      rw [swap_apply_def]
      split_ifs <;> assumption
    · rw [← hσ.2]
      ext k
      simp only [rest, Perm.mul_apply, fixed k k.2]
  have total : (i.val + 1) * #{σ | Record x i σ ∧ Record x j σ} = #{σ | Record x j σ} := by
    rw [card_eq_sum_card_fiberwise (f := rest) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _)),
      card_eq_sum_card_fiberwise (s := {σ | Record x j σ}) (f := rest) (t := univ)
        (fun _ _ => mem_coe.mpr (mem_univ _)), mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [filter_filter, filter_filter, ← each r]
    congr 2
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [indepEvents_iff, record_chance hx i, P_uniform, P_uniform, ← total]
  push_cast
  field_simp

/-- Step 5. Neighbouring places cannot both be peaks, and each is one with a positive chance. -/
theorem peaks_dependent (hx : Function.Injective x) (hn : 2 ≤ n) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    (∀ σ, ¬ (Peak x i σ ∧ Peak x j σ)) ∧
      ¬ IndepEvents (uniform (Perm (Fin n))) (Peak x i) (Peak x j) := by
  have apart (σ) : ¬ (Peak x i σ ∧ Peak x j σ) := fun h =>
    lt_asymm (h.1 j (Or.inl hij)) (h.2 i (Or.inr hij))
  have positive (k : Fin n) : 0 < P (uniform (Perm (Fin n))) (Peak x k) := by
    rw [peak_chance hx hn]
    split_ifs <;> norm_num
  refine ⟨apart, ?_⟩
  rw [indepEvents_iff]
  simp only [apart, P_none]
  exact (mul_pos (positive i) (positive j)).ne

/-- x.prob.independence.records.solution. Parts (a), (b), (c), for `n ≥ 2` different real numbers;
the places are counted from `0`. -/
theorem recordsAndPeaks (hx : Function.Injective x) (hn : 2 ≤ n) :
    E (uniform (Perm (Fin n))) (fun σ => (#{i | Record x i σ} : ℝ)) =
      ∑ i ∈ range n, 1 / (i + 1 : ℝ) ∧
    E (uniform (Perm (Fin n))) (fun σ => (#{i | Peak x i σ} : ℝ)) = (n + 1 : ℝ) / 3 ∧
    (∀ i j : Fin n, i < j →
      IndepEvents (uniform (Perm (Fin n))) (Record x i) (Record x j)) ∧
    ∀ i j : Fin n, j.val = i.val + 1 →
      ¬ IndepEvents (uniform (Perm (Fin n))) (Peak x i) (Peak x j) :=
  ⟨records hx, peaks hx hn, fun _ _ h => records_independent hx h,
    fun _ _ h => (peaks_dependent hx hn h).2⟩

end Arche.Lessons.Next.N12Independence.Records
