import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Tables of three rows and three columns with equal line sums: six permutation matrices with
one relation, and stars and bars. -/

namespace Arche.Lessons.LatticePolytopes.Magic
open Finset

/-- A table of natural numbers in which every row and every column has the sum `r`. -/
def Lines {n : ℕ} (M : Fin n → Fin n → ℕ) (r : ℕ) : Prop :=
  (∀ i, ∑ j, M i j = r) ∧ ∀ j, ∑ i, M i j = r

/-- In addition, both diagonals have the sum `r`. -/
def IsMagic (M : Fin 3 → Fin 3 → ℕ) (r : ℕ) : Prop :=
  Lines M r ∧ ∑ i, M i i = r ∧ ∑ i, M i (Fin.rev i) = r

/-! ### Step 1: sums of permutation matrices -/

/-- Hall's theorem finds a permutation all of whose places have positive entries. -/
lemma below {n : ℕ} (M : Fin n → Fin n → ℕ) (r : ℕ) (hr : 1 ≤ r) (hM : Lines M r) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, 1 ≤ M i (σ i) := by
  let t : Fin n → Finset (Fin n) := fun i => univ.filter fun j => 1 ≤ M i j
  have hall : ∀ s : Finset (Fin n), #s ≤ #(s.biUnion t) := by
    intro s
    -- the total sum of the rows in `s` is at most that of the columns that they use
    have : #s * r ≤ #(s.biUnion t) * r := calc
      #s * r = ∑ i ∈ s, ∑ j, M i j := by simp [hM.1]
      _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j := by
          refine sum_congr rfl fun i hi => (sum_subset (subset_univ _) fun j _ hj => ?_).symm
          by_contra h
          exact hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩⟩)
      _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j := sum_comm
      _ ≤ ∑ j ∈ s.biUnion t, ∑ i, M i j :=
          sum_le_sum fun j _ => sum_le_sum_of_subset (subset_univ _)
      _ = #(s.biUnion t) * r := by simp [hM.2]
    exact Nat.le_of_mul_le_mul_right this hr
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun i => ?_⟩
  exact (mem_filter.mp (hf i)).2

/-- The even permutation `i ↦ i + k` and the odd permutation `i ↦ k - i`. -/
def E (k : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight k
def O (k : Fin 3) : Equiv.Perm (Fin 3) := Equiv.subLeft k

/-- These are all permutations, sorted by their sign. -/
lemma six (σ : Equiv.Perm (Fin 3)) :
    (Equiv.Perm.sign σ = 1 ↔ ∃ k, σ = E k) ∧ (Equiv.Perm.sign σ = -1 ↔ ∃ k, σ = O k) := by
  revert σ; decide

/-- The permutation matrix of `σ`. -/
def P (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) : ℕ := if σ i = j then 1 else 0

/-- The sum with the coefficients `c (inl k)` for `E k` and `c (inr k)` for `O k`. -/
def T (c : Fin 3 ⊕ Fin 3 → ℕ) (i j : Fin 3) : ℕ :=
  ∑ k, c (.inl k) * P (E k) i j + ∑ k, c (.inr k) * P (O k) i j

/-- Each place is occupied by exactly one `E a` and exactly one `O b`. -/
lemma entry (c : Fin 3 ⊕ Fin 3 → ℕ) (i j : Fin 3) :
    T c i j = c (.inl (j - i)) + c (.inr (i + j)) := by
  have e (k : Fin 3) : P (E k) i j = if k = j - i then 1 else 0 := by
    revert i j k; decide
  have o (k : Fin 3) : P (O k) i j = if k = i + j then 1 else 0 := by
    revert i j k; decide
  simp [T, e, o]

/-- Each pair of an even and an odd permutation belongs to exactly one place. -/
lemma place (a b : Fin 3) : ∃! p : Fin 3 × Fin 3, E a p.1 = p.2 ∧ O b p.1 = p.2 := by
  change ∃ p : Fin 3 × Fin 3, (E a p.1 = p.2 ∧ O b p.1 = p.2) ∧
    ∀ q : Fin 3 × Fin 3, E a q.1 = q.2 ∧ O b q.1 = q.2 → q = p
  revert a b; decide

lemma place' (a b : Fin 3) : ∃ i j : Fin 3, j - i = a ∧ i + j = b := by
  obtain ⟨p, ⟨h, h'⟩, -⟩ := place a b
  refine ⟨p.1, p.2, ?_⟩
  revert h h'; generalize p.1 = i; generalize p.2 = j
  revert a b i j; decide

lemma T_lines (c : Fin 3 ⊕ Fin 3 → ℕ) : Lines (T c) (∑ k, c k) := by
  have s01 : (0 : Fin 3) - 1 = 2 := rfl
  have s02 : (0 : Fin 3) - 2 = 1 := rfl
  have s12 : (1 : Fin 3) - 2 = 2 := rfl
  have s21 : (2 : Fin 3) - 1 = 1 := rfl
  have a11 : (1 : Fin 3) + 1 = 2 := rfl
  have a12 : (1 : Fin 3) + 2 = 0 := rfl
  have a21 : (2 : Fin 3) + 1 = 0 := rfl
  have a22 : (2 : Fin 3) + 2 = 1 := rfl
  constructor <;> intro i <;> match i with
    | 0 | 1 | 2 =>
      simp only [entry, Fin.sum_univ_three, Fintype.sum_sum_type, sub_self, sub_zero, zero_add,
        add_zero, s01, s02, s12, s21, a11, a12, a21, a22]
      omega

lemma sums (r : ℕ) : ∀ M : Fin 3 → Fin 3 → ℕ, Lines M r →
    ∃ c : Fin 3 ⊕ Fin 3 → ℕ, ∑ k, c k = r ∧ T c = M := by
  induction r with
  | zero =>
    intro M hM
    refine ⟨0, by simp, ?_⟩
    funext i j
    have := (sum_eq_zero_iff.mp (hM.1 i)) j (mem_univ _)
    simp [entry, this]
  | succ r ih =>
    intro M hM
    obtain ⟨σ, hσ⟩ := below M (r + 1) (by omega) hM
    have le (i j) : P σ i j ≤ M i j := by
      unfold P; split_ifs with h
      · exact h ▸ hσ i
      · exact Nat.zero_le _
    have less : Lines (fun i j => M i j - P σ i j) r := by
      constructor
      · intro i
        rw [sum_tsub_distrib _ fun j _ => le i j, hM.1 i]; simp [P]
      · intro j
        rw [sum_tsub_distrib _ fun i _ => le i j, hM.2 j]
        have : ∑ i, P σ i j = 1 := by simp [P, ← Equiv.eq_symm_apply]
        rw [this]; rfl
    obtain ⟨c, hc, hT⟩ := ih _ less
    have sg := six σ
    -- the permutation is one of the six
    obtain ⟨k, hk⟩ : ∃ k : Fin 3 ⊕ Fin 3, σ = Sum.elim E O k := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · obtain ⟨k, hk⟩ := sg.1.mp h; exact ⟨.inl k, hk⟩
      · obtain ⟨k, hk⟩ := sg.2.mp h; exact ⟨.inr k, hk⟩
    refine ⟨c + Pi.single k 1, by simp [sum_add_distrib, hc], ?_⟩
    funext i j
    have h1 := congrFun (congrFun hT i) j
    have h2 := le i j
    have h3 : T (c + Pi.single k 1) i j = T c i j + P σ i j := by
      subst hk
      cases k <;> simp [T, add_mul, sum_add_distrib, Pi.single_apply] <;> ring
    omega

/-! ### Step 2: the relation -/

/-- Two sums with integer coefficients agree exactly if they differ by a multiple of
`E 0 + E 1 + E 2 = O 0 + O 1 + O 2`. -/
lemma relation (a b a' b' : Fin 3 → ℤ) :
    (∀ i j, ∑ k, a k * (P (E k) i j : ℤ) + ∑ k, b k * (P (O k) i j : ℤ)
      = ∑ k, a' k * (P (E k) i j : ℤ) + ∑ k, b' k * (P (O k) i j : ℤ)) ↔
    ∃ m : ℤ, ∀ i, a' i = a i + m ∧ b' i = b i - m := by
  have ent (a b : Fin 3 → ℤ) (i j : Fin 3) : ∑ k, a k * (P (E k) i j : ℤ)
      + ∑ k, b k * (P (O k) i j : ℤ) = a (j - i) + b (i + j) := by
    have e (k : Fin 3) : P (E k) i j = if k = j - i then 1 else 0 := by
      revert i j k; decide
    have o (k : Fin 3) : P (O k) i j = if k = i + j then 1 else 0 := by
      revert i j k; decide
    simp [e, o]
  simp only [ent]
  constructor
  · intro h
    have pair (x y : Fin 3) : a' x - a x = b y - b' y := by
      obtain ⟨i, j, rfl, rfl⟩ := place' x y
      linarith [h i j]
    refine ⟨a' 0 - a 0, fun i => ⟨?_, ?_⟩⟩
    · linarith [pair i 0, pair 0 0]
    · linarith [pair 0 i]
  · rintro ⟨m, h⟩ i j
    rw [(h _).1, (h _).2]; ring

lemma T_eq (c c' : Fin 3 ⊕ Fin 3 → ℕ) : T c = T c' ↔
    ∃ m : ℤ, ∀ i, (c' (.inl i) : ℤ) = c (.inl i) + m ∧ (c' (.inr i) : ℤ) = c (.inr i) - m := by
  rw [← relation (fun i => c (.inl i)) (fun i => c (.inr i))]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    unfold T at this; exact_mod_cast this
  · intro h
    funext i j
    unfold T; exact_mod_cast h i j

/-! ### Step 3: the first count -/

/-- Stars and bars for six numbers. -/
lemma stars (r : ℕ) : #(piAntidiag (univ : Finset (Fin 3 ⊕ Fin 3)) r) = (r + 5).choose 5 := by
  rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [show 3 + 3 + r - 1 = r + 5 by omega, ← Nat.choose_symm_add]

/-- One is added to each `b_i`. -/
def shift : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim 0 1

/-- The choices in which all `b_i` are positive. -/
lemma positive (r : ℕ) : #((piAntidiag (univ : Finset (Fin 3 ⊕ Fin 3)) r).filter
    fun c => ∀ i, 1 ≤ c (.inr i)) = (r + 2).choose 5 := by
  have total (c : Fin 3 ⊕ Fin 3 → ℕ) : ∑ k, c k = c (.inl 0) + c (.inl 1) + c (.inl 2)
      + (c (.inr 0) + c (.inr 1) + c (.inr 2)) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases hr : 3 ≤ r
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [show r + 3 + 2 = r + 5 by omega, ← stars r]
    refine card_nbij' (fun c => c - shift) (fun c => c + shift) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_piAntidiag, Set.mem_ofPred_eq, mem_coe, mem_univ, implies_true,
        and_true, total] at hc ⊢
      have := hc.2 0; have := hc.2 1; have := hc.2 2
      simp only [shift, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply]
      omega
    · intro c hc
      simp only [coe_filter, mem_piAntidiag, Set.mem_ofPred_eq, mem_coe, mem_univ, implies_true,
        and_true, total] at hc ⊢
      simp only [shift, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply]
      exact ⟨by omega, fun i => by omega⟩
    · intro c hc
      have := (mem_filter.mp hc).2
      funext k
      cases k with
      | inl k => simp [shift]
      | inr k => have := this k; simp [shift]; omega
    · intro c _; funext k; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
    intro c hc h
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true, total] at hc
    have := h 0; have := h 1; have := h 2
    omega

/-- Each table comes from exactly one choice in which some `b_i` is `0`. -/
lemma normal (r : ℕ) : Set.BijOn T
    ((piAntidiag (univ : Finset (Fin 3 ⊕ Fin 3)) r).filter fun c => ¬ ∀ i, 1 ≤ c (.inr i))
    {M | Lines M r} := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have := (mem_piAntidiag.mp (mem_filter.mp hc).1).1
    exact this ▸ T_lines c
  · intro c hc c' hc' e
    obtain ⟨m, hm⟩ := (T_eq c c').mp e
    have h := (mem_filter.mp hc).2
    have h' := (mem_filter.mp hc').2
    push Not at h h'
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    have m0 : m = 0 := by have := (hm i).2; have := (hm j).2; omega
    funext k
    cases k with
    | inl k => have := (hm k).1; omega
    | inr k => have := (hm k).2; omega
  · intro M hM
    obtain ⟨c, hc, hT⟩ := sums r M hM
    -- move the minimum of the `b_i` to the `a_i`
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => c (.inr i)
    let c' : Fin 3 ⊕ Fin 3 → ℕ :=
      Sum.elim (fun k => c (.inl k) + c (.inr i)) fun k => c (.inr k) - c (.inr i)
    refine ⟨c', ?_, ?_⟩
    · rw [mem_coe, mem_filter, mem_piAntidiag]
      refine ⟨⟨?_, by simp⟩, fun h => ?_⟩
      · rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three] at hc ⊢
        have := hi 0; have := hi 1; have := hi 2
        simp only [Sum.elim_inl, Sum.elim_inr]
        omega
      · have := h i
        simp [c'] at this
    · rw [← hT, eq_comm, T_eq]
      refine ⟨c (.inr i), fun k => ⟨by simp [c'], ?_⟩⟩
      simp only [c', Sum.elim_inr]
      exact Int.ofNat_sub (hi k)

/-- `geo.lattice-polytopes.magic.proof` (a). -/
theorem lines_count (r : ℕ) : {M : Fin 3 → Fin 3 → ℕ | Lines M r}.ncard
    = (r + 4).choose 4 + (r + 3).choose 4 + (r + 2).choose 4 := by
  rw [← (normal r).image_eq, (normal r).injOn.ncard_image, Set.ncard_coe_finset]
  have split := card_filter_add_card_filter_not (s := piAntidiag (univ : Finset (Fin 3 ⊕ Fin 3)) r)
    fun c => ∀ i, 1 ≤ c (.inr i)
  rw [stars, positive] at split
  -- Pascal's rule, three times
  have p5 : (r + 5).choose 5 = (r + 4).choose 4 + (r + 4).choose 5 := Nat.choose_succ_succ _ _
  have p4 : (r + 4).choose 5 = (r + 3).choose 4 + (r + 3).choose 5 := Nat.choose_succ_succ _ _
  have p3 : (r + 3).choose 5 = (r + 2).choose 4 + (r + 2).choose 5 := Nat.choose_succ_succ _ _
  omega

/-! ### Step 4: the second count -/

lemma magic_iff (M : Fin 3 → Fin 3 → ℕ) (r : ℕ) : IsMagic M r ↔
    (M 0 0 + M 0 1 + M 0 2 = r ∧ M 1 0 + M 1 1 + M 1 2 = r ∧ M 2 0 + M 2 1 + M 2 2 = r) ∧
    (M 0 0 + M 1 0 + M 2 0 = r ∧ M 0 1 + M 1 1 + M 2 1 = r ∧ M 0 2 + M 1 2 + M 2 2 = r) ∧
    M 0 0 + M 1 1 + M 2 2 = r ∧ M 0 2 + M 1 1 + M 2 0 = r := by
  have r0 : Fin.rev (0 : Fin 3) = 2 := rfl
  have r1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have r2 : Fin.rev (2 : Fin 3) = 0 := rfl
  simp only [IsMagic, Lines, Fin.forall_fin_succ, Fin.sum_univ_three, r0, r1, r2]
  simp [and_assoc]

/-- The four lines through the middle give `r = 3e`. -/
lemma middle (M : Fin 3 → Fin 3 → ℕ) (r : ℕ) (h : IsMagic M r) : r = 3 * M 1 1 := by
  rw [magic_iff] at h
  omega

/-- The pairs `(a,b)` with `|a|+|b| ≤ s`, sorted by `a`. -/
def pairs (s : ℕ) : Finset (Σ _ : ℤ, ℤ) :=
  (Icc (-s : ℤ) s).sigma fun a => Icc (-(s - |a|)) (s - |a|)

/-- The table with the middle entry `s`. -/
def table (s : ℕ) (p : Σ _ : ℤ, ℤ) : Fin 3 → Fin 3 → ℕ :=
  ![![(s + p.1).toNat, (s - p.1 - p.2).toNat, (s + p.2).toNat],
    ![(s - p.1 + p.2).toNat, s, (s + p.1 - p.2).toNat],
    ![(s - p.2).toNat, (s + p.1 + p.2).toNat, (s - p.1).toNat]]

lemma table_bij (s : ℕ) : Set.BijOn (table s) (pairs s) {M | IsMagic M (3 * s)} := by
  have mem (p : Σ _ : ℤ, ℤ) : p ∈ pairs s ↔ |p.1| + |p.2| ≤ s := by
    have := abs_nonneg p.2
    simp only [pairs, mem_sigma, mem_Icc, ← abs_le]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_coe, mem] at hp
    rw [Set.mem_ofPred_eq, magic_iff]
    simp only [table, Matrix.cons_val]
    have := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hp)
    have := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hp)
    have := abs_le.mp ((abs_add_le _ _).trans hp)
    have := abs_le.mp ((abs_sub _ _).trans hp)
    omega
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq e
    rw [mem_coe, mem] at hp hq
    have e1 := congrFun (congrFun e 0) 0
    have e2 := congrFun (congrFun e 0) 2
    simp only [table, Matrix.cons_val] at e1 e2 hp hq
    have := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hp)
    have := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hp)
    have := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hq)
    have := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hq)
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    rfl
  · intro M hM
    have mid := middle M _ hM
    rw [Set.mem_ofPred_eq, magic_iff] at hM
    refine ⟨⟨(M 0 0 : ℤ) - s, (M 0 2 : ℤ) - s⟩, ?_, ?_⟩
    · rw [mem_coe, mem]
      rcases abs_cases ((M 0 0 : ℤ) - s) with h | h <;>
        rcases abs_cases ((M 0 2 : ℤ) - s) with h' | h' <;>
        simp only [h.1, h'.1] <;> omega
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [table] <;> omega

/-- A sum over `-s, …, s` of terms that depend on `|a|`: the term for `0` and the others twice. -/
lemma sum_abs (f : ℤ → ℤ) (s : ℕ) :
    ∑ a ∈ Icc (-s : ℤ) s, f |a| = f 0 + 2 * ∑ i ∈ Icc 1 s, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    have : Icc (-(s + 1 : ℕ) : ℤ) (s + 1 : ℕ)
        = insert (-(s + 1 : ℤ)) (insert (s + 1 : ℤ) (Icc (-s : ℤ) s)) := by
      ext a; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp; omega), sum_insert (by simp), ih,
      sum_Icc_succ_top (by omega), abs_neg, abs_of_nonneg (by positivity)]
    push_cast; ring

lemma pairs_card (s : ℕ) : #(pairs s) = 2 * s ^ 2 + 2 * s + 1 := by
  have row (a : ℤ) (ha : a ∈ Icc (-s : ℤ) s) :
      ((#(Icc (-(s - |a|)) (s - |a|)) : ℕ) : ℤ) = 2 * (s - |a|) + 1 := by
    have := abs_le.mpr (mem_Icc.mp ha)
    rw [Int.card_Icc]; omega
  have gauss (n : ℕ) (c : ℤ) :
      ∑ i ∈ Icc 1 n, (2 * (c - (i : ℤ)) + 1) = 2 * n * c - n ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have : ((#(pairs s) : ℕ) : ℤ) = 2 * s ^ 2 + 2 * s + 1 := by
    rw [pairs, card_sigma, Nat.cast_sum, sum_congr rfl row,
      sum_abs (fun x => 2 * (s - x) + 1) s, gauss]
    ring
  exact_mod_cast this

/-- `geo.lattice-polytopes.magic.proof` (b). -/
theorem magic_count (r : ℕ) :
    (∀ s, r = 3 * s → {M | IsMagic M r}.ncard = 2 * s ^ 2 + 2 * s + 1) ∧
    (¬ 3 ∣ r → {M | IsMagic M r}.ncard = 0) := by
  constructor
  · rintro s rfl
    rw [← (table_bij s).image_eq, (table_bij s).injOn.ncard_image,
      Set.ncard_coe_finset, pairs_card]
  · intro h
    have : {M | IsMagic M r} = ∅ := Set.eq_empty_of_forall_notMem fun M hM => h ⟨_, middle M r hM⟩
    rw [this, Set.ncard_empty]

/-- `geo.lattice-polytopes.magic.proof`: parts (a) and (b), and the values for small sums. -/
theorem magic (r : ℕ) :
    {M : Fin 3 → Fin 3 → ℕ | Lines M r}.ncard
      = (r + 4).choose 4 + (r + 3).choose 4 + (r + 2).choose 4 ∧
    (∀ s, r = 3 * s → {M | IsMagic M r}.ncard = 2 * s ^ 2 + 2 * s + 1) ∧
    (¬ 3 ∣ r → {M | IsMagic M r}.ncard = 0) :=
  ⟨lines_count r, magic_count r⟩

example : {M : Fin 3 → Fin 3 → ℕ | Lines M 1}.ncard = 6 ∧
    {M : Fin 3 → Fin 3 → ℕ | Lines M 2}.ncard = 21 ∧ {M | IsMagic M 3}.ncard = 5 :=
  ⟨by rw [lines_count]; rfl, by rw [lines_count]; rfl, (magic_count 3).1 1 rfl⟩

end Arche.Lessons.LatticePolytopes.Magic
