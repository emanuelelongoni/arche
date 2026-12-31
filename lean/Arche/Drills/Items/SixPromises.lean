import Mathlib
import Arche.Lessons.RealLine.Compact

/-! Certificates for the fixed drills of `dev.ana.line.equivalent-forms.six-promises`. "Converges" is
Mathlib's `Tendsto … atTop (𝓝 s)`, which for the fractions and for the real numbers is the usual
definition with `ε`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.SixPromises

open Set Filter Topology
open Arche.Lessons.RealLine

/-! ### The decimals of a root -/

/-- `√2`, cut off after `n` decimal places. This is a fraction. -/
noncomputable def cut (n : ℕ) : ℚ := (⌊√2 * 10 ^ n⌋ : ℚ) / 10 ^ n

private lemma cut_le (n : ℕ) : (cut n : ℝ) ≤ √2 := by
  unfold cut
  push_cast
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

private lemma lt_cut (n : ℕ) : √2 < cut n + 1 / 10 ^ n := by
  unfold cut
  push_cast
  rw [← add_div, lt_div_iff₀ (by positivity)]
  exact Int.lt_floor_add_one _

private lemma cut_mono : Monotone cut := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold cut
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  have h : ⌊√2 * 10 ^ n⌋ * 10 ≤ ⌊√2 * 10 ^ (n + 1)⌋ := by
    rw [Int.le_floor]
    push_cast
    rw [pow_succ]
    nlinarith [Int.floor_le (√2 * 10 ^ n)]
  have h' : (⌊√2 * 10 ^ n⌋ : ℚ) * 10 ≤ ⌊√2 * 10 ^ (n + 1)⌋ := by exact_mod_cast h
  have p : (0 : ℚ) < 10 ^ n := by positivity
  calc (⌊√2 * 10 ^ n⌋ : ℚ) * (10 ^ n * 10) = (⌊√2 * 10 ^ n⌋ : ℚ) * 10 * 10 ^ n := by ring
    _ ≤ _ := by gcongr

private lemma cut_lim : Tendsto (fun n => (cut n : ℝ)) atTop (𝓝 √2) := by
  have t : Tendsto (fun n : ℕ => √2 - (1 / 10 : ℝ) ^ n) atTop (𝓝 (√2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun n => ?_) cut_le
  have := lt_cut n
  simp only [one_div, inv_pow] at this ⊢
  linarith

private lemma cut_val (n m : ℕ) (h : (m : ℝ) ^ 2 ≤ 2 * (10 ^ n) ^ 2)
    (h' : 2 * (10 ^ n) ^ 2 < ((m : ℝ) + 1) ^ 2) : cut n = m / 10 ^ n := by
  have sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : ⌊√2 * 10 ^ n⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · exact le_of_sq_le_sq (by rw [mul_pow, sq]; exact h) (by positivity)
    · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, sq]; exact h')
  unfold cut
  rw [e]
  norm_num

private lemma cut_close {n m k : ℕ} (hm : n ≤ m) (hk : n ≤ k) : |cut m - cut k| < 1 / 10 ^ n := by
  have a := lt_cut n
  have b : (cut n : ℝ) ≤ cut m := by exact_mod_cast cut_mono hm
  have c : (cut n : ℝ) ≤ cut k := by exact_mod_cast cut_mono hk
  have : |(cut m : ℝ) - cut k| < 1 / 10 ^ n := by
    rw [abs_lt]
    constructor <;> linarith [cut_le m, cut_le k]
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact this

/-- `…/decimals-of-a-root`: the cut-off decimals of `√2` are fractions that rise (from one to the next
they may also stay equal, and those with 12 and with 13 places are equal) and are less than `2`. Those
with at least `n` places differ by less than `1/10^n`. Neither they nor any selected part of them
converges to a fraction, and they have no least upper bound among the fractions. In the real numbers
a limit of a selected part, and the least upper bound, have the square `2`. -/
theorem decimals_of_a_root :
    (cut 0 = 1 ∧ cut 1 = 1.4 ∧ cut 2 = 1.41 ∧ cut 3 = 1.414) ∧
    -- right: they rise and have an upper bound
    (Monotone cut ∧ (∀ n, cut n < 2) ∧ cut 12 = cut 13) ∧
    -- right: from some place on they are as close to each other as one likes
    ((∀ n, ∀ m ≥ n, ∀ k ≥ n, |cut m - cut k| < 1 / 10 ^ n) ∧
      ∀ ε : ℚ, 0 < ε → ∃ n, ∀ m ≥ n, ∀ k ≥ n, |cut m - cut k| < ε) ∧
    -- wrong: they converge
    (¬ ∃ s : ℚ, Tendsto cut atTop (𝓝 s)) ∧
    -- wrong: one can select infinitely many that converge
    (¬ ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ s : ℚ, Tendsto (cut ∘ f) atTop (𝓝 s)) ∧
    -- whatever infinitely many of them converge to has the square 2, and no fraction has
    (∀ f : ℕ → ℕ, StrictMono f → ∀ s : ℝ, Tendsto (fun k => (cut (f k) : ℝ)) atTop (𝓝 s) →
      s ^ 2 = 2) ∧
    (∀ r : ℚ, r ^ 2 ≠ 2) ∧
    -- the same for the least upper bound
    (∀ s : ℝ, IsLUB (range fun n => (cut n : ℝ)) s → s ^ 2 = 2) ∧
    (¬ ∃ s : ℚ, IsLUB (range cut) s) := by
  have sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have limit : ∀ f : ℕ → ℕ, StrictMono f → ∀ s : ℝ,
      Tendsto (fun k => (cut (f k) : ℝ)) atTop (𝓝 s) → s = √2 := fun f hf s hs =>
    tendsto_nhds_unique hs (cut_lim.comp hf.tendsto_atTop)
  have noSel : ¬ ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ s : ℚ, Tendsto (cut ∘ f) atTop (𝓝 s) := by
    rintro ⟨f, hf, s, hs⟩
    exact irrational_sqrt_two ⟨s, limit f hf s ((Rat.continuous_coe_real.tendsto s).comp hs)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨cut_mono, fun n => ?_, ?_⟩, ⟨fun n m hm k hk => cut_close hm hk, ?_⟩,
    fun ⟨s, hs⟩ => noSel ⟨id, strictMono_id, s, hs⟩, noSel,
    fun f hf s hs => by rw [limit f hf s hs, sq], ?_, ?_, ?_⟩
  · rw [cut_val 0 1 (by norm_num) (by norm_num)]; norm_num
  · rw [cut_val 1 14 (by norm_num) (by norm_num)]; norm_num
  · rw [cut_val 2 141 (by norm_num) (by norm_num)]; norm_num
  · rw [cut_val 3 1414 (by norm_num) (by norm_num)]; norm_num
  · have : (cut n : ℝ) < 2 := (cut_le n).trans_lt (by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num)
    exact_mod_cast this
  · rw [cut_val 12 1414213562373 (by norm_num) (by norm_num),
      cut_val 13 14142135623730 (by norm_num) (by norm_num)]
    norm_num
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 10 : ℚ) < 1)
    exact ⟨n, fun m hm k hk => (cut_close hm hk).trans (by simpa using hn)⟩
  · intro r hr
    have h : (r : ℝ) ^ 2 = 2 := by exact_mod_cast hr
    exact irrational_sqrt_two ⟨|r|, by push_cast; rw [← h, Real.sqrt_sq_eq_abs]⟩
  · intro s hs
    have : s = √2 := hs.unique (isLUB_of_tendsto_atTop
      (fun a b h => by simpa using cut_mono h) cut_lim)
    rw [this, sq]
  · rintro ⟨s, hs⟩
    have le : √2 ≤ s := le_of_tendsto' cut_lim fun n => by exact_mod_cast hs.1 ⟨n, rfl⟩
    have lt : √2 < s := lt_of_le_of_ne le fun h => irrational_sqrt_two ⟨s, h.symm⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn lt
    have : s ≤ q := hs.2 (by
      rintro _ ⟨n, rfl⟩
      exact_mod_cast ((cut_le n).trans_lt h1).le)
    exact absurd h2 (not_lt.2 (by exact_mod_cast this))

/-! ### Passed to a half -/

/-- `…/passed-to-a-half`: let the interval from `a` to `b`, with `a < b`, be cut in its middle `m`.
Three of the properties pass to at least one half, for every sequence, every family of sets and every
set `S`. In the last case it is the left half if `m` is an upper bound
of `S`, and the right half if not. In every such
interval there are two points, one in each half and neither of them `m`, so that for the set `S` of
these two no half contains two different points of `S`. -/
theorem passed_to_a_half (a b m : ℝ) (hab : a < b) (hm : m = (a + b) / 2) :
    -- right: infinitely many terms of a sequence
    (∀ x : ℕ → ℝ, {n | x n ∈ Icc a b}.Infinite →
      {n | x n ∈ Icc a m}.Infinite ∨ {n | x n ∈ Icc m b}.Infinite) ∧
    -- wrong: two different points of a set
    (∃ p q : ℝ, a ≤ p ∧ p < m ∧ m < q ∧ q ≤ b ∧
      (({p, q} : Set ℝ) ∩ Icc a b).Nontrivial ∧
      ¬ (({p, q} : Set ℝ) ∩ Icc a m).Nontrivial ∧ ¬ (({p, q} : Set ℝ) ∩ Icc m b).Nontrivial) ∧
    -- right: not covered by finitely many sets of a family
    (∀ 𝒰 : Set (Set ℝ), (¬ ∃ F ⊆ 𝒰, F.Finite ∧ Icc a b ⊆ ⋃₀ F) →
      (¬ ∃ F ⊆ 𝒰, F.Finite ∧ Icc a m ⊆ ⋃₀ F) ∨ ¬ ∃ F ⊆ 𝒰, F.Finite ∧ Icc m b ⊆ ⋃₀ F) ∧
    -- right: the left end is not an upper bound, and the right end is one
    (∀ S : Set ℝ, a ∉ upperBounds S → b ∈ upperBounds S →
      (m ∈ upperBounds S ∧ a ∉ upperBounds S ∧ m ∈ upperBounds S) ∨
      (m ∉ upperBounds S ∧ m ∉ upperBounds S ∧ b ∈ upperBounds S)) := by
  have am : a < m := by linarith
  have mb : m < b := by linarith
  have un : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc am.le mb.le).symm
  refine ⟨fun x h => ?_, ⟨a, b, le_rfl, am, mb, le_rfl, ?_, ?_, ?_⟩, fun 𝒰 h => ?_,
    fun S ha hb => ?_⟩
  · rw [← infinite_union]
    convert h using 1
    ext n
    simp only [un, mem_union, mem_ofPred_eq]
  · exact ⟨a, ⟨by simp, le_rfl, hab.le⟩, b, ⟨by simp, hab.le, le_rfl⟩, hab.ne⟩
  · rintro ⟨x, ⟨hx, h1⟩, y, ⟨hy, h2⟩, ne⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact ne rfl | exact absurd h1.2 (not_le.2 mb) | exact absurd h2.2 (not_le.2 mb)
  · rintro ⟨x, ⟨hx, h1⟩, y, ⟨hy, h2⟩, ne⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact ne rfl | exact absurd h1.1 (not_le.2 am) | exact absurd h2.1 (not_le.2 am)
  · by_contra! c
    obtain ⟨⟨F, hF, fF, cF⟩, G, hG, fG, cG⟩ := c
    refine h ⟨F ∪ G, union_subset hF hG, fF.union fG, ?_⟩
    rw [un, sUnion_union]
    exact union_subset_union cF cG
  · by_cases h : m ∈ upperBounds S
    · exact Or.inl ⟨h, ha, h⟩
    · exact Or.inr ⟨h, h, hb⟩

/-! ### Every tenth term -/

/-- For every place `n ≥ 1` one of the places `n, n + 1, …, n + 9` has the form `10(k+1)`. -/
private lemma next_ten (n : ℕ) (h : 1 ≤ n) :
    ∃ k j, j ≤ 9 ∧ n + j = 10 * (k + 1) ∧ n ≤ 10 * (k + 1) :=
  ⟨(n - 1) / 10, 10 * ((n - 1) / 10 + 1) - n, by omega, by omega, by omega⟩

/-- `…/every-tenth-term`: the terms of the sequence are `x 1, x 2, …` (`x 0` has no influence on the limit), and the
terms `x 10, x 20, …` converge to `7`. If the sequence rises, or if its terms settle among
themselves, or if the distance between neighbours goes to `0`, then all of it converges to `7`. That
all terms lie between two bounds is not enough: with `7` at the places `10, 20, …` and `0` elsewhere
the sequence converges to nothing. -/
theorem every_tenth_term :
    -- wrong: bounds
    (∃ x : ℕ → ℝ, Tendsto (fun k => x (10 * (k + 1))) atTop (𝓝 7) ∧
      (∀ n, x n = if 10 ∣ n then 7 else 0) ∧ (∃ A B, ∀ n ≥ 1, A ≤ x n ∧ x n ≤ B) ∧
      ¬ ∃ s, Tendsto x atTop (𝓝 s)) ∧
    (∀ x : ℕ → ℝ, Tendsto (fun k => x (10 * (k + 1))) atTop (𝓝 7) →
      -- right: the sequence rises
      ((∀ n ≥ 1, x n ≤ x (n + 1)) → Tendsto x atTop (𝓝 7)) ∧
      -- right: the terms settle among themselves
      ((∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε) → Tendsto x atTop (𝓝 7)) ∧
      -- right: the steps go to 0
      (Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0) → Tendsto x atTop (𝓝 7))) := by
  constructor
  · refine ⟨fun n => if 10 ∣ n then 7 else 0, ?_, fun n => rfl, ⟨0, 7, fun n _ => ?_⟩, ?_⟩
    · simp
    · dsimp only; split_ifs <;> norm_num
    · rintro ⟨s, hs⟩
      have grow (c : ℕ) : Tendsto (fun k : ℕ => 10 * k + c) atTop atTop :=
        tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
      have a : Tendsto (fun k : ℕ => (if 10 ∣ 10 * k then 7 else 0 : ℝ)) atTop (𝓝 s) :=
        hs.comp (grow 0)
      have b : Tendsto (fun k : ℕ => (if 10 ∣ 10 * k + 1 then 7 else 0 : ℝ)) atTop (𝓝 s) :=
        hs.comp (grow 1)
      have c : ∀ k : ℕ, ¬ 10 ∣ 10 * k + 1 := fun k => by omega
      simp only [dvd_mul_right, ite_true, c, ite_false] at a b
      have := tendsto_nhds_unique a tendsto_const_nhds
      have := tendsto_nhds_unique b tendsto_const_nhds
      linarith
  · intro x hx
    rw [Metric.tendsto_atTop] at hx
    simp only [Real.dist_eq] at hx
    refine ⟨fun rise => ?_, fun settle => ?_, fun step => ?_⟩
    · have mono : ∀ m n, 1 ≤ m → m ≤ n → x m ≤ x n := fun m n hm hmn => by
        induction n, hmn using Nat.le_induction with
        | base => exact le_rfl
        | succ n hn ih => exact ih.trans (rise n (hm.trans hn))
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hx ε hε
      refine ⟨10 * (N + 1), fun n hn => ?_⟩
      obtain ⟨k, j, -, -, h⟩ := next_ten n (by omega)
      have lo := mono _ _ (by omega) hn
      have up := mono _ _ (by omega) h
      have a := abs_lt.1 (hN N le_rfl)
      have b := abs_lt.1 (hN k (by omega))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [a.1, b.2]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
      obtain ⟨M, hM⟩ := settle (ε / 2) (half_pos hε)
      refine ⟨M, fun n hn => ?_⟩
      have a := abs_lt.1 (hN (max N M) (le_max_left _ _))
      have b := abs_lt.1 (hM n hn (10 * (max N M + 1)) (by have := le_max_right N M; omega))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    · rw [Metric.tendsto_atTop] at step ⊢
      simp only [Real.dist_eq, sub_zero, abs_abs] at step ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
      obtain ⟨M, hM⟩ := step (ε / 20) (by positivity)
      have walk : ∀ n ≥ M, ∀ j : ℕ, |x (n + j) - x n| ≤ j * (ε / 20) := by
        intro n hn j
        induction j with
        | zero => simp
        | succ j ih =>
          have h := hM (n + j) (by omega)
          have := abs_sub_le (x (n + (j + 1))) (x (n + j)) (x n)
          rw [← add_assoc] at this ⊢
          push_cast
          linarith
      refine ⟨max M (10 * (N + 1)), fun n hn => ?_⟩
      have h1 := le_of_max_le_left hn
      have h2 := le_of_max_le_right hn
      obtain ⟨k, j, hj, e, -⟩ := next_ten n (by omega)
      have w := walk n h1 j
      rw [e] at w
      have hj' : (j : ℝ) ≤ 9 := by exact_mod_cast hj
      have w' : |x (10 * (k + 1)) - x n| ≤ 9 * (ε / 20) := w.trans (by gcongr)
      have a := abs_lt.1 (hN k (by omega))
      have b := abs_le.1 w'
      rw [abs_lt]
      constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ### When finitely many are enough -/

/-- The family `𝒰` covers all real numbers from `0` to `1`, ends included. -/
def Covers (𝒰 : Set (Set ℝ)) : Prop := Icc (0 : ℝ) 1 ⊆ ⋃₀ 𝒰

/-- Finitely many members of the family `𝒰` cover the numbers from `0` to `1` already. -/
def FinitelyMany (𝒰 : Set (Set ℝ)) : Prop := ∃ F ⊆ 𝒰, F.Finite ∧ Covers F

/-- For each `x` from `0` to `1` the interval from `x - 1/10` to `x + 1/10`, without its ends. -/
def tenths : Set (Set ℝ) := {U | ∃ x ∈ Icc (0 : ℝ) 1, U = Ioo (x - 1 / 10) (x + 1 / 10)}

/-- The intervals from `1/n` to `2`, without their ends, for `n = 1, 2, 3, …`. -/
def fromTheRight : Set (Set ℝ) := {U | ∃ n : ℕ, 1 ≤ n ∧ U = Ioo (1 / (n : ℝ)) 2}

/-- For each `x` from `0` to `1` the set `{x}`. -/
def points : Set (Set ℝ) := {U | ∃ x ∈ Icc (0 : ℝ) 1, U = {x}}

/-- Finitely many intervals of `fromTheRight` leave out a piece next to `0`. -/
private lemma leaves_out (F : Set (Set ℝ)) (fin : F.Finite) (sub : F ⊆ fromTheRight) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ y ≤ d, ∀ U ∈ F, y ∉ U := by
  induction F, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert _ _ ih =>
    obtain ⟨d, hd, hd1, h⟩ := ih fun U hU => sub (mem_insert_of_mem _ hU)
    obtain ⟨n, hn, rfl⟩ := sub (mem_insert _ _)
    have p : (0 : ℝ) < 1 / n := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    refine ⟨min d (1 / n), lt_min hd p, (min_le_left _ _).trans hd1, fun y hy U hU => ?_⟩
    rcases hU with rfl | hU
    · exact fun c => absurd c.1 (not_lt.2 (hy.trans (min_le_right _ _)))
    · exact h y (hy.trans (min_le_left _ _)) U hU

/-- The intervals from `-n` to `n`, without their ends, for `n = 1, 2, 3, …`. -/
def growing : Set (Set ℝ) := {U | ∃ n : ℕ, 1 ≤ n ∧ U = Ioo (-(n : ℝ)) n}

/-- `…/when-finitely-many`: all four families cover. In the first two all sets are open and finitely
many are enough, by the theorem on closed intervals; in the second the set round `0` and the interval
with `n = 101` do it. In the third `{0}` is not open, and finitely many of the other sets leave out
a piece next to `0`, so finitely many are not enough. In the last they are not enough either. The
interval must be closed and bounded too: the open intervals from `1/n` to `2` cover the numbers
`0 < y ≤ 1`, and those from `-n` to `n` cover the line, but finitely many of them do not. -/
theorem when_finitely_many :
    -- right: the intervals round each point
    (Covers tenths ∧ (∀ U ∈ tenths, IsOpen U) ∧ FinitelyMany tenths) ∧
    -- right: a small open set round 0
    (Covers (insert (Ioo (-(1 / 100)) (1 / 100)) fromTheRight) ∧
      (∀ U ∈ insert (Ioo (-(1 / 100) : ℝ) (1 / 100)) fromTheRight, IsOpen U) ∧
      Covers {Ioo (-(1 / 100)) (1 / 100), Ioo (1 / ((101 : ℕ) : ℝ)) 2} ∧
      FinitelyMany (insert (Ioo (-(1 / 100)) (1 / 100)) fromTheRight)) ∧
    -- wrong: the set {0}
    (Covers (insert {0} fromTheRight) ∧ ¬ IsOpen ({0} : Set ℝ) ∧
      (∀ F ⊆ fromTheRight, F.Finite → ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ y ≤ d, ∀ U ∈ F, y ∉ U) ∧
      ¬ FinitelyMany (insert {0} fromTheRight)) ∧
    -- wrong: the single points
    (Covers points ∧ ¬ FinitelyMany points) ∧
    -- the theorem on closed intervals, which settles the first two
    (∀ 𝒰 : Set (Set ℝ), (∀ U ∈ 𝒰, IsOpen U) → Covers 𝒰 → FinitelyMany 𝒰) ∧
    -- not without the end `0`
    ((∀ U ∈ fromTheRight, IsOpen U) ∧ Ioc (0 : ℝ) 1 ⊆ ⋃₀ fromTheRight ∧
      ¬ ∃ F ⊆ fromTheRight, F.Finite ∧ Ioc (0 : ℝ) 1 ⊆ ⋃₀ F) ∧
    -- not for the whole line, which has no bounds
    ((∀ U ∈ growing, IsOpen U) ∧ ⋃₀ growing = univ ∧
      ¬ ∃ F ⊆ growing, F.Finite ∧ ⋃₀ F = univ) := by
  have hb : ∀ 𝒰 : Set (Set ℝ), (∀ U ∈ 𝒰, IsOpen U) → Covers 𝒰 → FinitelyMany 𝒰 := by
    intro 𝒰 op cov
    obtain ⟨F, hF⟩ := Compact.supremum (fun U : 𝒰 => (U : Set ℝ)) zero_le_one
      (fun U => op U U.2) (fun x hx => by
        obtain ⟨U, hU, h⟩ := cov hx
        exact ⟨⟨U, hU⟩, h⟩)
    refine ⟨Subtype.val '' (F : Set 𝒰), by rintro _ ⟨U, -, rfl⟩; exact U.2,
      F.finite_toSet.image _, fun x hx => ?_⟩
    obtain ⟨U, hU, h⟩ := hF x hx
    exact ⟨U, ⟨U, hU, rfl⟩, h⟩
  have t1 : Covers tenths := fun x hx =>
    ⟨_, ⟨x, hx, rfl⟩, by constructor <;> linarith⟩
  have t2 : ∀ U ∈ tenths, IsOpen U := by rintro _ ⟨x, -, rfl⟩; exact isOpen_Ioo
  have s0 : Covers {Ioo (-(1 / 100)) (1 / 100), Ioo (1 / ((101 : ℕ) : ℝ)) 2} := by
    intro x hx
    rcases lt_or_ge x (1 / 100) with h | h
    · exact ⟨_, mem_insert _ _, by linarith [hx.1], h⟩
    · exact ⟨_, mem_insert_of_mem _ rfl, lt_of_lt_of_le (by norm_num) h, by linarith [hx.2]⟩
  have s1 : ({Ioo (-(1 / 100)) (1 / 100), Ioo (1 / ((101 : ℕ) : ℝ)) 2} : Set (Set ℝ)) ⊆
      insert (Ioo (-(1 / 100)) (1 / 100)) fromTheRight := by
    apply insert_subset_insert
    rintro _ rfl
    exact ⟨101, by norm_num, rfl⟩
  refine ⟨⟨t1, t2, hb _ t2 t1⟩, ⟨s0.trans (sUnion_subset_sUnion s1), ?_, s0,
    ⟨_, s1, by simp, s0⟩⟩, ⟨?_, ?_, fun F hF fin => leaves_out F fin hF, ?_⟩, ⟨?_, ?_⟩, hb,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro _ (rfl | ⟨n, -, rfl⟩) <;> exact isOpen_Ioo
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | h
    · exact ⟨{0}, mem_insert _ _, rfl⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      exact ⟨_, mem_insert_of_mem _ ⟨n + 1, by omega, rfl⟩, by push_cast; exact hn,
        by linarith [hx.2]⟩
  · exact not_isOpen_singleton 0
  · rintro ⟨F, hF, fin, cov⟩
    obtain ⟨d, hd, hd1, h⟩ := leaves_out (F \ {{0}}) (fin.subset sdiff_subset) (by
      rintro U ⟨hU, ne⟩
      exact (hF hU).resolve_left ne)
    obtain ⟨U, hU, hy⟩ := cov ⟨hd.le, hd1⟩
    by_cases e : U = {0}
    · rw [e] at hy
      exact hd.ne' hy
    · exact h d le_rfl U ⟨hU, e⟩ hy
  · exact fun x hx => ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨F, hF, fin, cov⟩
    refine (Icc_infinite (zero_lt_one' ℝ)) ((fin.sUnion fun U hU => ?_).subset cov)
    obtain ⟨x, -, rfl⟩ := hF hU
    exact finite_singleton x
  · rintro _ ⟨n, -, rfl⟩
    exact isOpen_Ioo
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
    exact ⟨_, ⟨n + 1, by omega, rfl⟩, by push_cast; exact hn, by linarith [hx.2]⟩
  · rintro ⟨F, hF, fin, cov⟩
    obtain ⟨d, hd, hd1, h⟩ := leaves_out F fin hF
    obtain ⟨U, hU, hy⟩ := cov ⟨hd, hd1⟩
    exact h d le_rfl U hU hy
  · rintro _ ⟨n, -, rfl⟩
    exact isOpen_Ioo
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have : (0 : ℝ) < n := (abs_nonneg x).trans_lt hn
    exact ⟨_, ⟨n, by exact_mod_cast this, rfl⟩, abs_lt.1 hn⟩
  · rintro ⟨F, hF, fin, cov⟩
    refine NormedSpace.unbounded_univ ℝ ℝ (cov ▸ (Bornology.isBounded_sUnion fin).2 fun U hU => ?_)
    obtain ⟨n, -, rfl⟩ := hF hU
    exact Metric.isBounded_Ioo _ _

/-! ### Covering the irrational numbers -/

/-- The fractions from `0` to `1` fit under a list of open intervals of the total length `d`, however
small `d > 0` is. -/
private lemma fractions_small (d : ℝ) (hd : 0 < d) : ∃ u v : ℕ → ℝ, (∀ i, u i < v i) ∧
    (∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 → ∃ i, (r : ℝ) ∈ Ioo (u i) (v i)) ∧
    HasSum (fun i => v i - u i) d := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have p : ∀ i : ℕ, 0 < d / 4 * (1 / 2) ^ i := fun i => by positivity
  refine ⟨fun i => q i - d / 4 * (1 / 2) ^ i, fun i => q i + d / 4 * (1 / 2) ^ i,
    fun i => by linarith [p i], fun r _ => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hq r
    exact ⟨i, by linarith [p i], by linarith [p i]⟩
  · convert hasSum_geometric_two.mul_left (d / 2) using 1
    · ext i; ring
    · ring

/-- `…/cover-the-others`: open intervals that cover the irrational numbers between `0` and `1` never
have a sum of lengths less than `1`: the sum is infinite or at least `1` (and `1` is enough, with one
interval). The fractions from `0` to `1` can be covered by a list of open intervals of any total
length `d > 0`. Between any two numbers there are both fractions and irrational numbers. -/
theorem cover_the_others :
    (∀ (ι : Type*) (u v : ι → ℝ), (∀ i, u i < v i) →
      (∀ x : ℝ, Irrational x → 0 < x → x < 1 → ∃ i, x ∈ Ioo (u i) (v i)) →
      ¬ Summable (fun i => v i - u i) ∨ 1 ≤ ∑' i, (v i - u i)) ∧
    (∀ d : ℝ, 0 < d → ∃ u v : ℕ → ℝ, (∀ i, u i < v i) ∧
      (∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 → ∃ i, (r : ℝ) ∈ Ioo (u i) (v i)) ∧
      HasSum (fun i => v i - u i) d) ∧
    (∀ x y : ℝ, x < y → (∃ r : ℚ, x < r ∧ (r : ℝ) < y) ∧ ∃ z, Irrational z ∧ x < z ∧ z < y) := by
  refine ⟨fun ι u v pos cov => or_iff_not_imp_left.2 fun sum => ?_, fractions_small,
    fun x y h => ⟨exists_rat_btwn h, exists_irrational_btwn h⟩⟩
  rw [not_not] at sum
  by_contra! lt
  obtain ⟨u', v', pos', cov', sum'⟩ := fractions_small ((1 - ∑' i, (v i - u i)) / 2) (by linarith)
  have total : HasSum (fun i => Sum.elim v v' i - Sum.elim u u' i)
      (∑' i, (v i - u i) + (1 - ∑' i, (v i - u i)) / 2) := HasSum.sum sum.hasSum sum'
  have both : ∀ x ∈ Icc (0 : ℝ) 1, ∃ i, x ∈ Ioo (Sum.elim u u' i) (Sum.elim v v' i) := by
    intro x hx
    by_cases irr : Irrational x
    · obtain ⟨i, hi⟩ := cov x irr (lt_of_le_of_ne hx.1 irr.ne_zero.symm)
        (lt_of_le_of_ne hx.2 irr.ne_one)
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨r, rfl⟩ := not_not.1 irr
      obtain ⟨i, hi⟩ := cov' r hx
      exact ⟨Sum.inr i, hi⟩
  rcases Compact.lengthCover zero_lt_one _ _
    (by rintro (i | i) <;> simp [pos, pos']) both with h | h
  · exact h total.summable
  · rw [total.tsum_eq] at h
    linarith

/-! ### Forced by the order -/

/-- The maps of the drill: they respect sums and the order, and `4` goes to `10`. -/
def Allowed (f : ℝ → ℝ) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, x ≤ y → f x ≤ f y) ∧ f 4 = 10

private lemma allowed_eq {f : ℝ → ℝ} (h : Allowed f) :
    (∀ r : ℚ, f r = 5 / 2 * r) ∧ ∀ x, f x = 5 / 2 * x := by
  obtain ⟨add, mono, four⟩ := h
  have one : f 1 = 5 / 2 := by
    have a := add 1 1
    have b := add 2 2
    norm_num at a b
    linarith
  have rat : ∀ r : ℚ, f r = 5 / 2 * r := by
    intro r
    have := map_rat_smul (AddMonoidHom.mk' f add) r (1 : ℝ)
    simp only [AddMonoidHom.mk'_apply, Rat.smul_def, mul_one, one] at this
    linarith
  refine ⟨rat, fun x => le_antisymm ?_ ?_⟩
  · by_contra! c
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show x < 2 / 5 * f x by linarith)
    have := mono _ _ h1.le
    rw [rat] at this
    linarith
  · by_contra! c
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show 2 / 5 * f x < x by linarith)
    have := mono _ _ h2.le
    rw [rat] at this
    linarith

/-- `…/forced-by-the-order`: for each such map `f 6 = 15`, and there is exactly one such map. It is
`x ↦ 5/2 · x`. -/
theorem forced_by_the_order :
    (∀ f, Allowed f → f 6 = 15) ∧ Nat.card {f : ℝ → ℝ // Allowed f} = 1 ∧
    (∀ f, Allowed f → f 1 = 5 / 2 ∧ (∀ r : ℚ, f r = 5 / 2 * r)) ∧
    (∀ f, Allowed f ↔ f = fun x => 5 / 2 * x) := by
  have key : ∀ f, Allowed f ↔ f = fun x => 5 / 2 * x := fun f =>
    ⟨fun h => funext (allowed_eq h).2, by
      rintro rfl
      exact ⟨fun x y => by ring, fun x y h => by linarith, by norm_num⟩⟩
  refine ⟨fun f h => ?_, ?_, fun f h => ⟨?_, (allowed_eq h).1⟩, key⟩
  · rw [(allowed_eq h).2]; norm_num
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun f g => Subtype.ext (((key _).1 f.2).trans ((key _).1 g.2).symm)⟩,
      ⟨⟨_, (key _).2 rfl⟩⟩⟩
  · rw [(allowed_eq h).2]; norm_num

end Arche.Drills.Items.SixPromises
