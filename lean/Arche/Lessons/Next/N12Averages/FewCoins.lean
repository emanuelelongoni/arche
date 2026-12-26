import Arche.Lessons.Next.N12Independence.Room
import Arche.Lessons.FiniteChance.Deviations

/-!
# Many answers from few coins

The space of `k` tosses and the parities are those of `N12Independence.Room`: a toss is an element of
`ZMod 2`, `1` is heads, and all `2 ^ k` lists are equally likely.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.FewCoins
open Finset Arche.Lessons.FiniteChance.Space
open Arche.Lessons.Next.N12Independence.Room (Tosses parity parity_eq quarter count)
open scoped Classical

variable {k : ℕ}

/-- The nonempty sets of tosses. -/
abbrev Sets (k : ℕ) := {I : Finset (Fin k) // I.Nonempty}

/-- `X_I` is `1` if the number of heads among the tosses in `I` is odd, and `0` if it is even. -/
def odd (I : Finset (Fin k)) (ω : Tosses k) : ℝ := if Odd #{i ∈ I | ω i = 1} then 1 else 0

/-- The average of the variables `X_I`. -/
def M (k : ℕ) (ω : Tosses k) : ℝ := (∑ I : Sets k, odd I.1 ω) / Fintype.card (Sets k)

/-- The average of `n` independent tosses, `1` for heads and `0` for tails. -/
def A (n : ℕ) (ω : Tosses n) : ℝ := (∑ i, if ω i = 1 then (1 : ℝ) else 0) / n

/-! ## Step 1 -/

/-- If all tosses are tails, all `X_I` are `0`. -/
lemma odd_zero (I : Finset (Fin k)) : odd I 0 = 0 := by simp [odd]

/-- Sets that differ only in the element `h`. -/
def partner (h : Fin k) (I : Finset (Fin k)) : Finset (Fin k) := symmDiff I {h}

lemma partner_partner (h : Fin k) (I : Finset (Fin k)) : partner h (partner h I) = I := by
  simp [partner]

/-- If toss `h` shows heads, exactly one set of each pair contains an odd number of heads. -/
lemma odd_partner {ω : Tosses k} {h : Fin k} (hh : ω h = 1) (I : Finset (Fin k)) :
    odd (partner h I) ω = 1 - odd I ω := by
  by_cases m : h ∈ I
  · have e : partner h I = I.erase h := by
      ext i; simp only [partner, mem_symmDiff, mem_singleton, mem_erase]; grind
    have c : #{i ∈ I | ω i = 1} = #{i ∈ I.erase h | ω i = 1} + 1 := by
      rw [filter_erase, card_erase_add_one (by simp [m, hh])]
    simp only [e, odd, c, Nat.odd_add_one]
    split_ifs <;> simp_all
  · have e : partner h I = insert h I := by
      ext i; simp only [partner, mem_symmDiff, mem_singleton, mem_insert]; grind
    have c : #{i ∈ insert h I | ω i = 1} = #{i ∈ I | ω i = 1} + 1 := by
      rw [filter_insert, ite_eq_left hh, card_insert_of_notMem (by simp [m])]
    simp only [e, odd, c, Nat.odd_add_one]
    split_ifs <;> simp_all

/-- Among all `2 ^ k` sets there are `2 ^ (k-1)` with an odd number of heads. -/
lemma odd_count {ω : Tosses k} {h : Fin k} (hh : ω h = 1) :
    ∑ I : Finset (Fin k), odd I ω = 2 ^ k / 2 := by
  have e : ∑ I : Finset (Fin k), odd I ω = ∑ I : Finset (Fin k), odd (partner h I) ω :=
    (Equiv.sum_comp ⟨partner h, partner h, partner_partner h, partner_partner h⟩
      fun I => odd I ω).symm
  simp_rw [odd_partner hh, sum_sub_distrib] at e
  simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at e
  push_cast at e
  linarith

/-- The empty set is not one of them. -/
lemma drop_empty (ω : Tosses k) : ∑ I : Sets k, odd I.1 ω = ∑ I : Finset (Fin k), odd I ω := by
  have s := sum_subtype_of_mem (s := ({I | I.Nonempty} : Finset (Finset (Fin k))))
    (p := fun I => I.Nonempty) (fun I => odd I ω) (by simp)
  have t : ∑ I : Sets k, odd I.1 ω = ∑ I with I.Nonempty, odd I ω := by
    rw [← s]; exact sum_congr (by ext I; simp [I.2]) fun _ _ => rfl
  rw [t, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  split_ifs with c
  · rfl
  · rw [not_nonempty_iff_eq_empty.mp c]; simp [odd]

lemma M_zero : M k 0 = 0 := by simp [M, odd_zero]

/-- The number `n = 2 ^ k - 1` as a real number. -/
lemma n_eq {n : ℕ} (hn : n = 2 ^ k - 1) : (n : ℝ) + 1 = 2 ^ k := by
  have := Nat.one_le_two_pow (n := k)
  rw [hn]; push_cast [this]; ring

/-- Otherwise `M = 2^(k-1) / n = (n+1) / (2n)`. -/
lemma M_other {n : ℕ} (hn : n = 2 ^ k - 1) {ω : Tosses k} (h : ω ≠ 0) :
    M k ω = (n + 1) / (2 * n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have two : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  rw [M, drop_empty, odd_count (two _ hi), count, ← hn, ← n_eq hn]
  ring

/-- The chance of a single list. -/
lemma one_list (z : Tosses k) : P (uniform (Tosses k)) (fun ω => ω = z) = 1 / 2 ^ k := by
  rw [P, uniformE, sum_eq_single z (fun ω _ h => by simp [h]) (by simp)]
  simp [ZMod.card]

/-- An expectation when `X` has the value `a` at the list of tails and `b` at all others. -/
lemma E_two {n : ℕ} (hn : n = 2 ^ k - 1) (Y : Tosses k → ℝ) (a b : ℝ) (h0 : Y 0 = a)
    (h1 : ∀ ω, ω ≠ 0 → Y ω = b) :
    E (uniform (Tosses k)) Y = 1 / (n + 1) * a + n / (n + 1) * b := by
  have q : Y = fun ω => (a - b) * (if ω = 0 then 1 else 0) + b * 1 := by
    funext ω
    by_cases c : ω = 0
    · subst c; simp [h0]
    · simp [c, h1 ω c]
  have o := one_list (0 : Tosses k)
  have o' : E (uniform (Tosses k)) (fun ω => if ω = 0 then (1 : ℝ) else 0) = 1 / (n + 1) := by
    rw [n_eq hn, ← o]; unfold P; congr!
  rw [q, linear, o', const]
  field_simp
  ring

/-! ## Step 2 -/

lemma M_mean {n : ℕ} (hn : n = 2 ^ k - 1) (n0 : (0 : ℝ) < n) :
    E (uniform (Tosses k)) (M k) = 1 / 2 := by
  rw [E_two hn (M k) 0 ((n + 1) / (2 * n)) M_zero fun ω => M_other hn]
  field_simp
  ring

/-- The distance from the mean is `1/2` in the first case and `1/(2n)` in the second. -/
lemma M_var {n : ℕ} (hn : n = 2 ^ k - 1) (n0 : (0 : ℝ) < n) :
    variance (uniform (Tosses k)) (M k) = 1 / (4 * n) := by
  rw [variance, M_mean hn n0, E_two hn _ (1 / 4) (1 / (4 * n ^ 2)) (by rw [M_zero]; norm_num)
    fun ω h => by rw [M_other hn h]; field_simp; ring]
  field_simp

/-- The variance of an average of `n` variables that are independent in pairs, each `0` or `1` with
the chance `1/2`. -/
lemma average {Ω ι : Type} [Fintype Ω] [Fintype ι] (p : Law Ω) (Y : ι → Ω → ℝ)
    (n0 : (0 : ℝ) < Fintype.card ι)
    (sq : ∀ i ω, Y i ω ^ 2 = Y i ω) (half : ∀ i, E p (Y i) = 1 / 2)
    (ind : Pairwise fun i j => indep p (Y i) (Y j)) :
    E p (fun ω => (∑ i, Y i ω) / Fintype.card ι) = 1 / 2 ∧
    variance p (fun ω => (∑ i, Y i ω) / Fintype.card ι) = 1 / (4 * Fintype.card ι) := by
  have m : E p (fun ω => (∑ i, Y i ω) / Fintype.card ι) =
      (Fintype.card ι : ℝ)⁻¹ * E p (fun ω => ∑ i, Y i ω) := by
    simp_rw [div_eq_inv_mul]
    exact FiniteChance.Expectation.scale p _ _
  have v1 (i) : variance p (Y i) = 1 / 4 := by
    rw [varIdentity]; simp_rw [sq]; rw [half]; norm_num
  refine ⟨?_, ?_⟩
  · rw [m, sums]; simp [half]; field_simp
  · have v : variance p (fun ω => (∑ i, Y i ω) / Fintype.card ι) =
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * variance p (fun ω => ∑ i, Y i ω) := by
      unfold variance
      rw [← FiniteChance.Expectation.scale, m]
      congr 1; funext ω; ring
    rw [v, FiniteChance.Expectation.addVariance p Y ind]
    simp only [v1, sum_const, card_univ, nsmul_eq_mul]
    field_simp

lemma odd_parity (I : Finset (Fin k)) (ω : Tosses k) :
    odd I ω = if parity I ω = 1 then 1 else 0 := by
  unfold odd parity
  by_cases h : Even #{i ∈ I | ω i = 1}
  · simp [h]
  · simp [Nat.not_even_iff_odd.mp h, h]

/-- An indicator of `u = 1` in `ZMod 2` has a value `x` exactly for one `u` or for none. -/
lemma values (x : ℝ) : (∀ u : ZMod 2, ¬ (if u = 1 then (1 : ℝ) else 0) = x) ∨
    ∃ s : ZMod 2, ∀ u : ZMod 2, (if u = 1 then (1 : ℝ) else 0) = x ↔ u = s := by
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_cases x1 : x = 1
  · exact .inr ⟨1, fun u => by rcases two u with rfl | rfl <;> simp [x1]⟩
  by_cases x0 : x = 0
  · exact .inr ⟨0, fun u => by rcases two u with rfl | rfl <;> simp [x0]⟩
  · exact .inl fun u => by rcases two u with rfl | rfl <;> simp [Ne.symm x1, Ne.symm x0]

/-- The variables `X_I` are independent in pairs (`prob.independence.room`). -/
theorem pairs {I J : Finset (Fin k)} (hI : I.Nonempty) (hJ : J.Nonempty) (ne : I ≠ J) :
    indep (uniform (Tosses k)) (odd I) (odd J) := by
  have none : P (uniform (Tosses k)) (fun _ => False) = 0 := by simp [P, E]
  intro x y
  simp only [odd_parity]
  rcases values x with a | ⟨s, a⟩
  · simp only [a, false_and, none, zero_mul]
  rcases values y with b | ⟨t, b⟩
  · simp only [b, and_false, none, mul_zero]
  simp only [a, b]
  rw [quarter hI hJ ne, N12Independence.Room.half hI, N12Independence.Room.half hJ]
  norm_num

lemma odd_mean {I : Finset (Fin k)} (hI : I.Nonempty) : E (uniform (Tosses k)) (odd I) = 1 / 2 := by
  rw [← N12Independence.Room.half hI 1, P]
  congr 1; funext ω; rw [odd_parity]; congr

lemma odd_sq (I : Finset (Fin k)) (ω : Tosses k) : odd I ω ^ 2 = odd I ω := by
  unfold odd; split_ifs <;> norm_num

/-- "This had to be so": the variance of `M` again, from independence in pairs. -/
theorem M_var_again (hk : 1 ≤ k) :
    variance (uniform (Tosses k)) (M k) = 1 / (4 * Fintype.card (Sets k)) := by
  have c : 0 < Fintype.card (Sets k) := by
    rw [count]; have := Nat.one_lt_two_pow (n := k) (by omega); omega
  exact (average _ (fun I : Sets k => odd I.1) (by exact_mod_cast c) (fun I => odd_sq I.1)
    (fun I => odd_mean I.2) fun I J ne => pairs I.2 J.2 fun e => ne (Subtype.ext e)).2

/-- The mean and the variance of the average of `n` independent tosses. A single toss `i` is the
parity of the set `{i}`. -/
theorem A_var (n : ℕ) (hn : 1 ≤ n) :
    E (uniform (Tosses n)) (A n) = 1 / 2 ∧ variance (uniform (Tosses n)) (A n) = 1 / (4 * n) := by
  have single (i : Fin n) (ω : Tosses n) : odd {i} ω = if ω i = 1 then 1 else 0 := by
    rw [odd_parity, parity_eq, sum_singleton]
  have e : A n = fun ω => (∑ i, odd {i} ω) / Fintype.card (Fin n) := by
    funext ω; simp [A, single]
  have r := average (uniform (Tosses n)) (fun i : Fin n => odd {i}) (by simpa using Nat.lt_of_lt_of_le one_pos hn)
    (fun i => odd_sq _) (fun i => odd_mean (singleton_nonempty i))
    fun i j ne => pairs (singleton_nonempty i) (singleton_nonempty j) (by simpa using ne)
  rw [e]
  simpa using r

/-! ## Step 3 -/

/-- The second value of `M` has the distance `1/(2n) < 1/2` from `1/2`, so the event is `M = 0`. -/
lemma far_iff {n : ℕ} (hn : n = 2 ^ k - 1) (n3 : (3 : ℝ) ≤ n) (ω : Tosses k) :
    1 / 2 ≤ |M k ω - 1 / 2| ↔ ω = 0 := by
  by_cases h : ω = 0
  · subst h; simp only [M_zero, iff_true]; rw [abs_of_neg] <;> norm_num
  · simp only [h, iff_false, not_le, M_other hn h]
    have e : ((n : ℝ) + 1) / (2 * n) - 1 / 2 = 1 / (2 * n) := by field_simp; ring
    rw [e, abs_of_pos (by positivity)]
    exact one_div_lt_one_div_of_lt two_pos (by linarith)

/-- For `n` independent tosses the event says that all results are equal. -/
lemma A_far (n : ℕ) (hn : 1 ≤ n) (ω : Tosses n) :
    1 / 2 ≤ |A n ω - 1 / 2| ↔ ω = 0 ∨ ω = 1 := by
  have two : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : A n ω = (#{i | ω i = 1} : ℝ) / n := by rw [A, sum_boole]
  have le : #{i | ω i = 1} ≤ n := (card_filter_le _ _).trans_eq (by simp)
  have zero : #{i | ω i = 1} = 0 ↔ ω = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff, funext_iff]
    simp [two]
  have full : #{i | ω i = 1} = n ↔ ω = 1 := by
    have := card_filter_eq_iff (s := (univ : Finset (Fin n))) (p := fun i => ω i = 1)
    rw [card_univ, Fintype.card_fin] at this
    rw [this, funext_iff]; simp
  rw [← zero, ← full, e, le_abs]
  constructor
  · rintro (h | h)
    · right
      have : (1 : ℝ) ≤ (#{i | ω i = 1} : ℝ) / n := by linarith
      rw [one_le_div n0] at this
      exact le.antisymm (by exact_mod_cast this)
    · left
      have : (#{i | ω i = 1} : ℝ) / n ≤ 0 := by linarith
      rw [div_le_iff₀ n0, zero_mul] at this
      exact Nat.le_zero.mp (by exact_mod_cast this)
  · rintro (h | h)
    · right; rw [h]; norm_num
    · left; rw [h, div_self n0.ne']; norm_num

lemma A_chance (n : ℕ) (hn : 1 ≤ n) :
    P (uniform (Tosses n)) (fun ω => 1 / 2 ≤ |A n ω - 1 / 2|) = 2 * (1 / 2 ^ n) := by
  have ne : (0 : Tosses n) ≠ 1 := fun e => by
    have := congrFun e ⟨0, hn⟩
    exact absurd (show (0 : ZMod 2) = 1 from this) (by decide)
  have s (ω : Tosses n) : (if 1 / 2 ≤ |A n ω - 1 / 2| then (1 : ℝ) else 0) =
      1 * (if ω = 0 then 1 else 0) + 1 * (if ω = 1 then 1 else 0) := by
    simp only [A_far n hn]
    by_cases a : ω = 0
    · subst a; simp [ne]
    · by_cases b : ω = 1 <;> simp [a, b, ne.symm]
  have o (z : Tosses n) : E (uniform (Tosses n)) (fun ω => if ω = z then (1 : ℝ) else 0) =
      1 / 2 ^ n := by
    rw [← one_list z]; unfold P; congr!
  unfold P
  simp_rw [s]
  rw [linear, o, o]
  ring

/-- `x.prob.averages.few-coins.solution`, for `k ≥ 2` tosses and `n = 2 ^ k - 1`. -/
theorem few_coins (k n : ℕ) (hk : 2 ≤ k) (hn : n = 2 ^ k - 1) :
    -- there are `n` variables, `M` is their average, and it takes two values
    (Fintype.card (Sets k) = n ∧ (∀ ω, M k ω = 0 ∨ M k ω = (n + 1) / (2 * n)) ∧
      P (uniform (Tosses k)) (fun ω => M k ω = 0) = 1 / (n + 1) ∧
      P (uniform (Tosses k)) (fun ω => M k ω = (n + 1) / (2 * n)) = n / (n + 1)) ∧
    -- the mean and the variance, and those of `n` independent tosses
    (E (uniform (Tosses k)) (M k) = 1 / 2 ∧
      variance (uniform (Tosses k)) (M k) = 1 / (4 * n) ∧
      E (uniform (Tosses n)) (A n) = 1 / 2 ∧
      variance (uniform (Tosses n)) (A n) = 1 / (4 * n) ∧
      Pairwise fun I J : Sets k => indep (uniform (Tosses k)) (odd I.1) (odd J.1)) ∧
    -- the bound of Chebyshev, the chance, and the chance for `n` independent tosses
    (variance (uniform (Tosses k)) (M k) / (1 / 2) ^ 2 = 1 / n ∧
      P (uniform (Tosses k)) (fun ω => 1 / 2 ≤ |M k ω - 1 / 2|) ≤ 1 / n ∧
      P (uniform (Tosses k)) (fun ω => 1 / 2 ≤ |M k ω - 1 / 2|) = 1 / (n + 1) ∧
      P (uniform (Tosses n)) (fun ω => 1 / 2 ≤ |A n ω - 1 / 2|) = 2 ^ (1 - (n : ℤ))) := by
  have n3 : 3 ≤ n := by
    have := Nat.pow_le_pow_right two_pos hk
    omega
  have n3' : (3 : ℝ) ≤ n := by exact_mod_cast n3
  have n0 : (0 : ℝ) < n := by linarith
  have pos : ((n : ℝ) + 1) / (2 * n) ≠ 0 := by positivity
  have iff0 (ω : Tosses k) : M k ω = 0 ↔ ω = 0 :=
    ⟨fun h => by by_contra c; exact pos ((M_other hn c).symm.trans h), fun h => h ▸ M_zero⟩
  have v := M_var hn n0
  have bound : variance (uniform (Tosses k)) (M k) / (1 / 2) ^ 2 = 1 / n := by
    rw [v]; field_simp; norm_num
  refine ⟨⟨(count k).trans hn.symm, fun ω => ?_, ?_, ?_⟩, ⟨M_mean hn n0, v,
    (A_var n (by omega)).1, (A_var n (by omega)).2,
    fun I J ne => pairs I.2 J.2 fun e => ne (Subtype.ext e)⟩, bound, ?_, ?_, ?_⟩
  · by_cases h : ω = 0
    · exact .inl (h ▸ M_zero)
    · exact .inr (M_other hn h)
  · simp only [iff0]; rw [one_list, n_eq hn]
  · rw [P, E_two hn _ 0 1 (by rw [M_zero]; simp [pos.symm]) fun ω h => by simp [M_other hn h]]
    ring
  · have c := FiniteChance.Deviations.chebyshev (uniform (Tosses k)) (M k)
      (a := 1 / 2) (by norm_num)
    rwa [M_mean hn n0, bound] at c
  · simp only [far_iff hn n3']; rw [one_list, n_eq hn]
  · rw [A_chance n (by omega), zpow_sub₀ two_ne_zero]
    simp [div_eq_mul_inv]

end Arche.Lessons.Next.N12Averages.FewCoins
