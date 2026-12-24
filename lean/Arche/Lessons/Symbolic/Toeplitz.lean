import Mathlib.RingTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Arche.Lessons.Symbolic.Words

namespace Arche.Lessons.Symbolic.Toeplitz

open Arche.Lessons.Symbolic.Words Filter Topology

/-- Every single member is repeated at regular distances. -/
def IsToeplitz {A : Type*} (x : ℕ → A) : Prop := ∀ n, ∃ q ≥ 1, ∀ i, x (n + i * q) = x n

/-- The number `r_q` of the `n < q` with `x_{n+iq} = x_n` for all `i`. -/
noncomputable def r {A : Type*} (x : ℕ → A) (q : ℕ) : ℕ :=
  {n | n < q ∧ ∀ i, x (n + i * q) = x n}.ncard

/-- The condition in (b). -/
def Regular {A : Type*} (x : ℕ → A) : Prop := ∀ ε > (0 : ℝ), ∃ q ≥ 1, (1 - ε) * q ≤ r x q

section General
variable {A : Type*}

/-- Step 1, part (a): the product of the distances repeats the whole word. -/
lemma returns {x : ℕ → A} (hx : IsToeplitz x) {w : List A} (hw : Occurs w x) : Returns w x := by
  obtain ⟨k, hk⟩ := hw
  choose q hq h using hx
  let Q := ∏ n ∈ Finset.Ico k (k + w.length), q n
  have hQ : 0 < Q := Finset.prod_pos fun n _ => hq n
  have rep (i : ℕ) : word x (k + i * Q) w.length = w := by
    conv_rhs => rw [← hk]
    refine word_eq_iff.mpr fun s hs => ?_
    simp only [Nat.cast_id]
    obtain ⟨c, hc⟩ : q (k + s) ∣ Q :=
      Finset.dvd_prod_of_mem q (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [← h (k + s) (i * c)]
    congr 1
    rw [hc]
    ring
  refine ⟨k + Q + w.length, fun s => ?_⟩
  have e := rep (s / Q + 1)
  conv_lhs => rw [← e]
  have a := Nat.lt_div_mul_add (a := s) hQ
  have b := Nat.div_mul_le_self s Q
  exact word_infix x (by rw [add_mul]; omega) (by rw [add_mul]; omega)

variable [DecidableEq A]

lemma count_eq (x : ℕ → A) (a : A) (k n : ℕ) :
    (word x k n).count a = ((Finset.Ico k (k + n)).filter fun m => x m = a).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [word_succ, List.count_append, ih, ← add_assoc,
      ← Finset.insert_Ico_right_eq_Ico_add_one (Nat.le_add_right k n), Finset.filter_insert]
    by_cases h : x (k + n) = a <;> simp [h]

/-- Step 2: in a section of length `q` the letter `a` stands at least `c` and at most
`c + (q - r_q)` times, where `c` is the number of the residues at which the constant is `a`. -/
lemma section_count (x : ℕ → A) (a : A) (q : ℕ) :
    ∃ c, ∀ s, c ≤ (word x s q).count a ∧ (word x s q).count a + r x q ≤ c + q := by
  classical
  let G := (Finset.range q).filter fun n => ∀ i, x (n + i * q) = x n
  have hG : r x q = G.card := by
    rw [r, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [G]
  have val {m : ℕ} (hm : m % q ∈ G) : x m = x (m % q) := by
    have := (Finset.mem_filter.mp hm).2 (m / q)
    rwa [Nat.mod_add_div'] at this
  refine ⟨(G.filter fun n => x n = a).card, fun s => ?_⟩
  rw [count_eq, hG]
  have inj : Set.InjOn (· % q) (Finset.Ico s (s + q) : Set ℕ) := Nat.mod_injOn_Ico s q
  have im := Nat.image_Ico_mod s q
  constructor
  · -- every such residue occurs once in the section
    have sub : (G.filter fun n => x n = a) ⊆
        ((Finset.Ico s (s + q)).filter fun m => x m = a).image (· % q) := by
      intro n hn
      obtain ⟨hn, e⟩ := Finset.mem_filter.mp hn
      have : n ∈ (Finset.Ico s (s + q)).image (· % q) := by
        rw [im]; exact (Finset.mem_filter.mp hn).1
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp this
      exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, (val hn).trans e⟩, rfl⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  · -- the other residues are at most `q - r_q`
    have sub : ((Finset.Ico s (s + q)).filter fun m => x m = a).image (· % q) ⊆
        (G.filter fun n => x n = a) ∪ (Finset.range q \ G) := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hm, e⟩ := Finset.mem_filter.mp hm
      have mem : m % q ∈ Finset.range q := by
        rw [← im]; exact Finset.mem_image_of_mem _ hm
      by_cases g : m % q ∈ G
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨g, (val g).symm.trans e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mem, g⟩)
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have subG : G ⊆ Finset.range q := Finset.filter_subset _ _
    rw [Finset.card_image_of_injOn (inj.mono (Finset.filter_subset _ _)),
      Finset.card_sdiff_of_subset subG, Finset.card_range] at h
    have : G.card ≤ q := by simpa using Finset.card_le_card subG
    omega

/-- Step 2: two words of the same length `n ≥ q/ε` contain numbers of the letters `a` that differ
by at most `2εn`. -/
lemma two_words (x : ℕ → A) (a : A) {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q)
    (h : (1 - ε) * q ≤ r x q) {n : ℕ} (hn : q / ε ≤ n) (k k' : ℕ) :
    |((word x k n).count a : ℝ) - (word x k' n).count a| ≤ 2 * ε * n := by
  obtain ⟨c, hc⟩ := section_count x a q
  -- `m` sections
  have sections (k m : ℕ) : (m * c : ℝ) ≤ (word x k (m * q)).count a ∧
      ((word x k (m * q)).count a : ℝ) ≤ m * (c + ε * q) := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨h1, h2⟩ := hc (k + m * q)
      have h1' : (c : ℝ) ≤ (word x (k + m * q) q).count a := by exact_mod_cast h1
      have h2' : ((word x (k + m * q) q).count a : ℝ) + r x q ≤ c + q := by exact_mod_cast h2
      rw [add_mul, one_mul, word_add, List.count_append, Nat.cast_id]
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  have e : n = n / q * q + n % q := (Nat.div_add_mod' n q).symm
  have q_le : (q : ℝ) ≤ ε * n := by rwa [div_le_iff₀ hε, mul_comm] at hn
  -- the bounds do not depend on the place
  have bound (k : ℕ) : ((n / q : ℕ) * c : ℝ) ≤ (word x k n).count a ∧
      ((word x k n).count a : ℝ) ≤ (n / q : ℕ) * c + 2 * ε * n := by
    obtain ⟨h1, h2⟩ := sections k (n / q)
    have split : (word x k n).count a = (word x k (n / q * q)).count a +
        (word x (k + n / q * q) (n % q)).count a := by
      conv_lhs => rw [e, word_add, List.count_append, Nat.cast_id]
    have rest : ((word x (k + n / q * q) (n % q)).count a : ℝ) ≤ q := by
      exact_mod_cast (List.count_le_length.trans (length_word _ _ _).le).trans
        (Nat.mod_lt n hq).le
    have r0 : (0 : ℝ) ≤ (word x (k + n / q * q) (n % q)).count a := Nat.cast_nonneg _
    have le : ((n / q : ℕ) * q : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
    have := mul_le_mul_of_nonneg_left le hε.le
    rw [split]
    push_cast at *
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith [(bound k).1, (bound k).2, (bound k').1, (bound k').2]

/-- Step 3, part (b). -/
lemma frequency {x : ℕ → A} (hx : Regular x) (a : A) : ∃ ν : ℝ, HasFreq x a ν := by
  let f : ℕ → ℕ → ℝ := fun k n => (word x k n).count a / n
  have near {ε : ℝ} (hε : 0 < ε) : ∃ n₁ ≥ 1, ∀ n ≥ n₁, ∀ k k', |f k n - f k' n| ≤ ε := by
    obtain ⟨q, hq, h⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_ge (q / (ε / 2))
    refine ⟨max N 1, le_max_right _ _, fun n hn k k' => ?_⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1).trans hn
    have := two_words x a (half_pos hε) hq h
      (hN.trans (by exact_mod_cast (le_max_left N 1).trans hn)) k k'
    rw [← sub_div, abs_div, abs_of_pos n0, div_le_iff₀ n0]
    linarith
  -- `f(0,mn)` is the mean of the numbers `f(in,n)`
  have mean {ε : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : ∀ k k', |f k n - f k' n| ≤ ε) {m : ℕ}
      (hm : 1 ≤ m) : |f 0 (m * n) - f 0 n| ≤ ε := by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have sum (m : ℕ) : ((word x 0 (m * n)).count a : ℝ) =
        ∑ i ∈ Finset.range m, ((word x (i * n) n).count a : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, add_mul, one_mul, word_add, List.count_append]
        simp
    have eq : f 0 (m * n) - f 0 n = (∑ i ∈ Finset.range m, (f (i * n) n - f 0 n)) / m := by
      simp only [f, sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div]
      push_cast
      field_simp
    rw [eq, abs_div, abs_of_pos m0, div_le_iff₀ m0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h _ _).trans ?_)
    simp [mul_comm]
  have cauchy : CauchySeq fun n => f 0 n := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n₁, h1, h⟩ := near (show 0 < ε / 3 by linarith)
    refine ⟨n₁, fun m hm n hn => ?_⟩
    have a1 := abs_le.mp (mean (h1.trans hn) (h n hn) (h1.trans hm))
    have a2 := abs_le.mp (mean (h1.trans hm) (h m hm) (h1.trans hn))
    rw [mul_comm] at a2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨ν, hν⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨ν, fun ε hε => ?_⟩
  obtain ⟨n₁, h1, h⟩ := near (half_pos hε)
  obtain ⟨n₂, h2⟩ := Metric.tendsto_atTop.mp hν (ε / 2) (half_pos hε)
  refine ⟨max n₁ n₂, fun n hn k => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast h1.trans ((le_max_left _ _).trans hn)
  have a1 := abs_le.mp (h n ((le_max_left _ _).trans hn) k 0)
  have a2 := h2 n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, abs_lt] at a2
  have e : ((word x k n).count a : ℝ) - n * ν = (f k n - ν) * n := by
    simp only [f]; field_simp
  rw [e, abs_mul, abs_of_pos n0]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) n0.le
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end General

/-! ### Step 4: the example -/

/-- `x_n = 0` if the exponent of the largest power of `2` that divides `n + 1` is even, and
`x_n = 1` otherwise. -/
noncomputable def x (n : ℕ) : Fin 2 := if Even (multiplicity 2 (n + 1)) then 0 else 1

/-- The substitution `0 ↦ 01`, `1 ↦ 00`. -/
def ζ : Fin 2 → List (Fin 2) := ![[0, 1], [0, 0]]

lemma val_eq {e u : ℕ} (hu : Odd u) : multiplicity 2 (2 ^ e * u) = e := by
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun h => ?_
  rw [pow_succ] at h
  exact hu.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)

/-- If `2^e` is the largest power of `2` that divides `n + 1` and `e < m`, then it is also the
largest one that divides `n + 1 + i 2^m`. -/
lemma repeats {n m : ℕ} (h : multiplicity 2 (n + 1) < m) (i : ℕ) : x (n + i * 2 ^ m) = x n := by
  obtain ⟨e, u, hu, eq⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
  rw [eq, val_eq hu] at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have : n + i * 2 ^ (e + d + 1) + 1 = 2 ^ e * (u + 2 * (i * 2 ^ d)) := by
    calc _ = (n + 1) + i * 2 ^ (e + d + 1) := by ring
      _ = _ := by rw [eq]; ring
  rw [x, x, this, eq, val_eq hu, val_eq (hu.add_even (even_two_mul _))]

lemma toeplitz_x : IsToeplitz x := fun n =>
  ⟨2 ^ (multiplicity 2 (n + 1) + 1), Nat.one_le_two_pow, repeats (Nat.lt_succ_self _)⟩

/-- For `q = 2^m` all `n < q - 1` count for `r_q`. -/
lemma r_ge (m : ℕ) : 2 ^ m - 1 ≤ r x (2 ^ m) := by
  have sub : (Finset.range (2 ^ m - 1) : Set ℕ) ⊆
      {n | n < 2 ^ m ∧ ∀ i, x (n + i * 2 ^ m) = x n} := by
    intro n hn
    have hn : n < 2 ^ m - 1 := by simpa using hn
    refine ⟨by omega, repeats ?_⟩
    refine (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
      (lt_of_le_of_lt ?_ (show n + 1 < 2 ^ m by omega))
    exact Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 (n + 1))
  have := Set.ncard_le_ncard sub ((Set.finite_lt_nat (2 ^ m)).subset fun n hn => hn.1)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

lemma regular_x : Regular x := by
  intro ε hε
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 ^ m, Nat.one_le_two_pow, ?_⟩
  have h : ((2 ^ m : ℕ) : ℝ) ≤ r x (2 ^ m) + 1 := by
    exact_mod_cast (show 2 ^ m ≤ r x (2 ^ m) + 1 by have := r_ge m; omega)
  rw [div_lt_iff₀ hε] at hm
  push_cast at *
  linarith

lemma x_even (n : ℕ) : x (2 * n) = 0 := by
  have := val_eq (e := 0) (u := 2 * n + 1) ⟨n, rfl⟩
  rw [pow_zero, one_mul] at this
  simp [x, this]

lemma x_odd (n : ℕ) : x (2 * n + 1) = 1 - x n := by
  have : multiplicity 2 (2 * n + 1 + 1) = multiplicity 2 (n + 1) + 1 := by
    obtain ⟨e, u, hu, eq⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, eq, val_eq hu, ← mul_assoc, ← pow_succ',
      val_eq hu]
  simp only [x, this, Nat.even_add_one]
  by_cases h : Even (multiplicity 2 (n + 1)) <;> simp [h]

lemma zeta_eq (b : Fin 2) : ζ b = [0, 1 - b] := by fin_cases b <;> rfl

lemma fixed : image ζ x = x :=
  fixed_of_doubling (fun b => by simp [zeta_eq]) fun n => by rw [zeta_eq, x_even, x_odd]

/-- Among the first `2n` members there are `n` zeros at the even places and at the odd places as
many as there are ones among the first `n` members. -/
lemma zeros (n : ℕ) : (word x 0 (2 * n)).count 0 = n + (word x 0 n).count 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have flip : ∀ b : Fin 2, List.count 0 [1 - b] = List.count 1 [b] := by decide
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, word_succ, word_succ, word_succ x 0 n]
    simp only [List.count_append, ih, Nat.cast_id, zero_add, x_even, x_odd, flip]
    simp only [List.count_singleton_self]
    ring

lemma zeros_ones (n : ℕ) : (word x 0 n).count 0 + (word x 0 n).count 1 = n := by
  have h : ∀ w : List (Fin 2), w.count 0 + w.count 1 = w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => fin_cases b <;> simp <;> omega
  rw [h, length_word]

/-- The letter `0` has the frequency `2/3`, because `2ν = 1 + (1 - ν)`. -/
lemma two_thirds : HasFreq x 0 (2 / 3) := by
  obtain ⟨ν, hν⟩ := frequency regular_x 0
  have e : |2 - 3 * ν| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hν (ε / 3) (by linarith)
    let n := N + 1
    have n0 : (0 : ℝ) < n := by exact_mod_cast N.succ_pos
    have a := abs_le.mp (hN n (by omega) 0)
    have b := abs_le.mp (hN (2 * n) (by omega) 0)
    have c : ((word x 0 (2 * n)).count 0 : ℝ) = n + (word x 0 n).count 1 := by
      exact_mod_cast zeros n
    have d : ((word x 0 n).count 0 : ℝ) + (word x 0 n).count 1 = n := by
      exact_mod_cast zeros_ones n
    rw [c] at b
    push_cast at b
    have : |2 - 3 * ν| * n ≤ ε * n := by
      rw [← abs_of_pos n0, ← abs_mul, abs_of_pos n0, abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    linarith [le_of_mul_le_mul_right this n0]
  have : ν = 2 / 3 := by linarith [abs_nonpos_iff.mp e]
  rwa [this] at hν

/-- `top.symbolic.toeplitz.proof`: (a) every word that occurs in a Toeplitz sequence occurs in
every word of a certain length; (b) under the condition on `r_q` every letter has a frequency,
uniformly in the place; (c) the sequence through the exponent of `2` in `n + 1` is a Toeplitz
sequence with this condition, it is fixed by `0 ↦ 01`, `1 ↦ 00`, and `0` has the frequency
`2/3`. -/
theorem toeplitz :
    (∀ {A : Type*} (y : ℕ → A), IsToeplitz y → ∀ w, Occurs w y → Returns w y) ∧
    (∀ {A : Type*} [DecidableEq A] (y : ℕ → A),
      (∀ ε > (0 : ℝ), ∃ q ≥ 1, (1 - ε) * q ≤ r y q) → ∀ a, ∃ ν : ℝ, HasFreq y a ν) ∧
    IsToeplitz x ∧ (∀ ε > (0 : ℝ), ∃ q ≥ 1, (1 - ε) * q ≤ r x q) ∧
    (ζ 0 = [0, 1] ∧ ζ 1 = [0, 0] ∧ image ζ x = x) ∧ HasFreq x 0 (2 / 3) :=
  ⟨fun _ hy _ hw => returns hy hw, fun _ hy a => frequency hy a, toeplitz_x, regular_x,
    ⟨rfl, rfl, fixed⟩, two_thirds⟩

end Arche.Lessons.Symbolic.Toeplitz
