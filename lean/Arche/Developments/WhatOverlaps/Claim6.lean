import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOverlaps.Claim6

open Finset

/-!
Certificate for the claim `m6` of `dev.comb.tally.exactly.what-overlaps`, which collects the statements
in the assignments of `library/inquiries/counting-means.yaml`.
-/

/-! ### The least common multiple of three numbers -/

/-- Each prime occurs equally often on both sides. -/
lemma lcm_three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a.lcm b).lcm c * (a.gcd b * a.gcd c * b.gcd c) = a * b * c * (a.gcd b).gcd c := by
  have a0 := ha.ne'
  have b0 := hb.ne'
  have c0 := hc.ne'
  have ab := Nat.lcm_ne_zero a0 b0
  have abc := Nat.lcm_ne_zero ab c0
  have g1 := Nat.gcd_ne_zero_left (n := b) a0
  have g2 := Nat.gcd_ne_zero_left (n := c) a0
  have g3 := Nat.gcd_ne_zero_left (n := c) b0
  have g := Nat.gcd_ne_zero_left (n := c) g1
  refine Nat.eq_of_factorization_eq (by positivity) (by positivity) fun p => ?_
  rw [Nat.factorization_mul abc (by positivity), Nat.factorization_mul (by positivity) g3,
    Nat.factorization_mul g1 g2, Nat.factorization_mul (by positivity) g,
    Nat.factorization_mul (by positivity) c0, Nat.factorization_mul a0 b0,
    Nat.factorization_lcm ab c0, Nat.factorization_lcm a0 b0, Nat.factorization_gcd g1 c0,
    Nat.factorization_gcd a0 b0, Nat.factorization_gcd a0 c0, Nat.factorization_gcd b0 c0]
  simp only [add_apply, Finsupp.sup_apply, Finsupp.inf_apply]
  omega

/-! ### Friends -/

section Friends

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The slips: all pairs `(v, w)` of friends. The pupil `v` writes the number of friends of `w`. -/
def slips : Finset (V × V) := {p | G.Adj p.1 p.2}

/-- The first average: every pupil is asked for the number of friends. -/
def first : ℚ := (∑ v, (G.degree v : ℚ)) / Fintype.card V

/-- The second average, over all slips. -/
def second : ℚ := (∑ p ∈ slips G, (G.degree p.2 : ℚ)) / #(slips G)

/-- The third average: first over the friends of each pupil, then over all pupils. -/
def third : ℚ :=
  (∑ v, (∑ w ∈ G.neighborFinset v, (G.degree w : ℚ)) / G.degree v) / Fintype.card V

/-- The slips, sorted by the pupil who writes. -/
lemma by_writer (f : V → V → ℚ) :
    ∑ p ∈ slips G, f p.1 p.2 = ∑ v, ∑ w ∈ G.neighborFinset v, f v w := by
  rw [slips, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext w; simp) fun _ _ => rfl

/-- The slips with writer and friend exchanged. -/
lemma turn (f : V → V → ℚ) : ∑ p ∈ slips G, f p.1 p.2 = ∑ p ∈ slips G, f p.2 p.1 :=
  sum_nbij' Prod.swap Prod.swap (by simp [slips, G.adj_comm]) (by simp [slips, G.adj_comm])
    (by simp) (by simp) (by simp)

lemma number_of_slips : (#(slips G) : ℚ) = ∑ v, (G.degree v : ℚ) := by
  have := by_writer G fun _ _ => 1
  simpa using this

/-- The number `d(w)` stands on `d(w)` slips. -/
lemma sum_on_slips : ∑ p ∈ slips G, (G.degree p.2 : ℚ) = ∑ w, (G.degree w : ℚ) ^ 2 := by
  rw [turn G fun _ w => (G.degree w : ℚ), by_writer G fun v _ => (G.degree v : ℚ)]
  simp [sq]

variable [Nonempty V]

omit [DecidableRel G.Adj] in
lemma people : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos

variable {G}

lemma slips_pos (h : ∀ v, ∃ w, G.Adj v w) : (0 : ℚ) < ∑ v, (G.degree v : ℚ) :=
  sum_pos (fun v _ => by exact_mod_cast (G.degree_pos_iff_exists_adj v).2 (h v)) univ_nonempty

/-- The second average exceeds the first by a sum of squares, divided by the number of slips. -/
lemma excess (h : ∀ v, ∃ w, G.Adj v w) :
    second G - first G = (∑ v, ((G.degree v : ℚ) - first G) ^ 2) / ∑ v, (G.degree v : ℚ) := by
  have s := (slips_pos h).ne'
  have N := (people (V := V)).ne'
  have e : ∑ v, ((G.degree v : ℚ) - first G) ^ 2 =
      ∑ v, (G.degree v : ℚ) ^ 2 - 2 * first G * ∑ v, (G.degree v : ℚ) +
        Fintype.card V * first G ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  rw [e, second, sum_on_slips, number_of_slips, first]
  field_simp
  ring

lemma first_le_second (h : ∀ v, ∃ w, G.Adj v w) : first G ≤ second G := by
  rw [← sub_nonneg, excess h]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (slips_pos h).le

lemma equal_iff (h : ∀ v, ∃ w, G.Adj v w) :
    second G = first G ↔ ∀ v w, G.degree v = G.degree w := by
  rw [← sub_eq_zero, excess h, div_eq_zero_iff, or_iff_left (slips_pos h).ne',
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro k v w
    have a := pow_eq_zero_iff two_ne_zero |>.1 (k v (mem_univ v))
    have b := pow_eq_zero_iff two_ne_zero |>.1 (k w (mem_univ w))
    exact_mod_cast (sub_eq_zero.1 a).trans (sub_eq_zero.1 b).symm
  · intro k v _
    have : first G = G.degree v := by
      rw [first, sum_congr rfl fun w _ => by rw [k w v], sum_const, card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (people (V := V)).ne']
    rw [this, sub_self, zero_pow two_ne_zero]

/-- A slip and the same slip turned round carry `x` and `1 / x`, which are at least `2` together. -/
lemma first_le_third (h : ∀ v, ∃ w, G.Adj v w) : first G ≤ third G := by
  refine div_le_div_of_nonneg_right ?_ (people (V := V)).le
  have pos (v : V) : (0 : ℚ) < G.degree v := by
    exact_mod_cast (G.degree_pos_iff_exists_adj v).2 (h v)
  have a : ∑ v, (∑ w ∈ G.neighborFinset v, (G.degree w : ℚ)) / G.degree v =
      ∑ p ∈ slips G, (G.degree p.2 : ℚ) / G.degree p.1 := by
    rw [by_writer G fun v w => (G.degree w : ℚ) / G.degree v]
    exact sum_congr rfl fun v _ => sum_div _ _ _
  have b := turn G fun v w => (G.degree w : ℚ) / G.degree v
  have c : ∑ _p ∈ slips G, (2 : ℚ) ≤ ∑ p ∈ slips G,
      ((G.degree p.2 : ℚ) / G.degree p.1 + (G.degree p.1 : ℚ) / G.degree p.2) := by
    refine sum_le_sum fun p _ => ?_
    have x := pos p.1
    have y := pos p.2
    rw [div_add_div _ _ x.ne' y.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((G.degree p.2 : ℚ) - G.degree p.1)]
  rw [sum_add_distrib, ← b, sum_const, nsmul_eq_mul, number_of_slips] at c
  rw [a]
  linarith

end Friends

/-- The star on `V` with the middle `c`: the friendships are those between `c` and everybody else. -/
def star {V : Type*} (c : V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (v = c ∨ w = c)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {V : Type*} [DecidableEq V] (c : V) : DecidableRel (star c).Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w ∧ (v = c ∨ w = c)))

lemma star_degree {V : Type*} [Fintype V] [DecidableEq V] (c v : V) :
    (star c).degree v = if v = c then Fintype.card V - 1 else 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h
  · subst h
    rw [← card_univ, ← card_erase_of_mem (mem_univ v)]
    congr 1
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp [star, eq_comm]
  · rw [card_eq_one]
    refine ⟨c, ?_⟩
    ext w
    rw [SimpleGraph.mem_neighborFinset, mem_singleton]
    simp only [star, h, false_or]
    exact ⟨fun k => k.2, fun k => ⟨k ▸ h, k⟩⟩

lemma star_averages {V : Type*} [Fintype V] [DecidableEq V] (c : V) {n : ℕ} (hn : 1 ≤ n)
    (hV : Fintype.card V = n + 1) :
    first (star c) = 2 * n / (n + 1) ∧ second (star c) = (n + 1) / 2 := by
  have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have rest : #(univ.erase c) = n := by rw [card_erase_of_mem (mem_univ c), card_univ, hV]; rfl
  have sum (f : ℕ → ℚ) : ∑ v, f ((star c).degree v) = f n + n * f 1 := by
    rw [← add_sum_erase _ _ (mem_univ c), star_degree, ite_eq_left rfl, hV, Nat.add_sub_cancel,
      sum_congr rfl fun v hv => by rw [star_degree, ite_eq_right (ne_of_mem_erase hv)], sum_const, rest,
      nsmul_eq_mul]
  have s1 := sum fun d => d
  have s2 := sum fun d => (d : ℚ) ^ 2
  constructor
  · rw [first, s1, hV]
    push_cast
    ring
  · rw [second, sum_on_slips, number_of_slips, s1, s2]
    push_cast
    field_simp
    ring

/-! ### Five formulas -/

lemma odd_numbers (n : ℕ) : ∑ k ∈ Icc 1 n, (2 * k - 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    ring

lemma chosen_with_leader (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), k * n.choose k = n * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sum_range_succ', zero_mul, add_zero, Nat.add_sub_cancel, ← Nat.sum_range_choose, mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_comm, ← Nat.add_one_mul_choose_eq]

lemma factorials (n : ℕ) : ∑ k ∈ Icc 1 n, k * k.factorial = (n + 1).factorial - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := Nat.factorial_pos (n + 1)
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (n + 1), add_mul (n + 1) 1]
    omega

lemma three_colours (n : ℕ) : ∑ k ∈ range (n + 1), n.choose k * 2 ^ k = 3 ^ n := by
  have := add_pow 2 1 n
  norm_num at this
  rw [this]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma cubes (n : ℕ) : ∑ k ∈ Icc 1 n, k ^ 3 = (∑ k ∈ Icc 1 n, k) ^ 2 := by
  have gauss (n : ℕ) : 2 * ∑ k ∈ Icc 1 n, k = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih]
    have := congrArg (· * (n + 1)) (gauss n)
    nlinarith

/-- The claim `m6`. -/
theorem certificate :
    -- the least common multiple of three numbers
    (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      (a.lcm b).lcm c * (a.gcd b * a.gcd c * b.gcd c) = a * b * c * (a.gcd b).gcd c) ∧
    -- the averages for friends, where everybody has at least one
    (∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, ∃ w, G.Adj v w) →
      first G ≤ second G ∧ (second G = first G ↔ ∀ v w, G.degree v = G.degree w) ∧
        first G ≤ third G) ∧
    -- the star with `n` rays, on any `n + 1` people
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (c : V) (n : ℕ), 1 ≤ n → Fintype.card V = n + 1 →
      first (star c) = 2 * n / (n + 1) ∧ second (star c) = (n + 1) / 2) ∧
    -- the five formulas
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Icc 1 n, (2 * k - 1) = n ^ 2 ∧
      ∑ k ∈ range (n + 1), k * n.choose k = n * 2 ^ (n - 1) ∧
      ∑ k ∈ Icc 1 n, k * k.factorial = (n + 1).factorial - 1 ∧
      ∑ k ∈ range (n + 1), n.choose k * 2 ^ k = 3 ^ n ∧
      ∑ k ∈ Icc 1 n, k ^ 3 = (∑ k ∈ Icc 1 n, k) ^ 2) :=
  ⟨fun _ _ _ => lcm_three,
    fun _ _ _ _ _ h => ⟨first_le_second h, equal_iff h, first_le_third h⟩,
    fun _ _ _ c _ hn hV => star_averages c hn hV,
    fun n hn => ⟨odd_numbers n, chosen_with_leader n hn, factorials n, three_colours n, cubes n⟩⟩

end Arche.Developments.WhatOverlaps.Claim6
