import Arche.Developments.KilometreNobodyRan.Claim1
import Arche.Developments.KilometreNobodyRan.Claim2
import Arche.Developments.KilometreNobodyRan.Claim4
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Drills.Items.KilometreNobodyRan

/-!
Certificates for the drills of
`library/drills/dev.ana.cont.universal-chord.kilometre-nobody-ran.yaml`.

A function on an interval is a function `f : ℝ → ℝ` of which only the values in the interval are used;
`ContinuousOn f I` says that it is continuous on the interval `I`. An option that is not certain is
refuted by its negation: it is not true for all functions that the question allows.
-/

open Set Filter Topology
open Arche.Developments.KilometreNobodyRan

/-! ### Find two sides -/

/-- Drill `four-with-sum-twenty`. For every row of four real numbers with the sum `20`, none of them `5`:
one is above `5`, one is below, and two neighbours lie on different sides. That exactly two are
above is not certain: `2, 6, 6, 6` has three. -/
theorem four_with_sum_twenty :
    (∀ a : Fin 4 → ℝ, ∑ i, a i = 20 → (∀ i, a i ≠ 5) →
      (∃ i, 5 < a i) ∧ (∃ i, a i < 5) ∧
      ∃ i : Fin 3, (a i.castSucc < 5 ∧ 5 < a i.succ) ∨ (5 < a i.castSucc ∧ a i.succ < 5)) ∧
    (¬ ∀ a : Fin 4 → ℝ, ∑ i, a i = 20 → (∀ i, a i ≠ 5) → {i | 5 < a i}.ncard = 2) ∧
    (∑ i, (![2, 6, 6, 6] : Fin 4 → ℝ) i = 20 ∧ (∀ i, (![2, 6, 6, 6] : Fin 4 → ℝ) i ≠ 5) ∧
      {i | 5 < (![2, 6, 6, 6] : Fin 4 → ℝ) i}.ncard = 3) := by
  have ex : ∑ i, (![2, 6, 6, 6] : Fin 4 → ℝ) i = 20 ∧ (∀ i, (![2, 6, 6, 6] : Fin 4 → ℝ) i ≠ 5) ∧
      {i | 5 < (![2, 6, 6, 6] : Fin 4 → ℝ) i}.ncard = 3 := by
    refine ⟨by norm_num [Fin.sum_univ_four], by intro i; fin_cases i <;> norm_num, ?_⟩
    have : {i | 5 < (![2, 6, 6, 6] : Fin 4 → ℝ) i} = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext i
      fin_cases i <;> norm_num
    rw [this, ncard_coe_finset]
    decide
  refine ⟨fun a sum ne => ?_, fun h => ?_, ex⟩
  · rw [Fin.sum_univ_four] at sum
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
      show Fin.succ (1 : Fin 2) = (2 : Fin 3) from rfl,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
    rcases (ne 0).lt_or_gt with h0 | h0 <;> rcases (ne 1).lt_or_gt with h1 | h1 <;>
    rcases (ne 2).lt_or_gt with h2 | h2 <;> rcases (ne 3).lt_or_gt with h3 | h3 <;>
    first
      | (exfalso; linarith)
      | simp [h0, h1, h2, h3]
  · exact absurd ((h _ ex.1 ex.2.1).symm.trans ex.2.2) (by norm_num)

/-- Drill `three-and-a-half`. The pace is `6` minutes for a kilometre in the first half of each
kilometre and `4` in the second, so the halves take `3` and `2` minutes. For every such race: the whole
takes `18` minutes, the kilometres that begin at `0.3` and at `2.5` take `5`, and so does every other.
The average for a kilometre is `5 1/7`, and no kilometre takes so long. Such a race exists. -/
theorem three_and_a_half :
    (∃ T, Claim1.Paced (1 / 2) 6 4 3.5 T) ∧
    ∀ T, Claim1.Paced (1 / 2) 6 4 3.5 T →
      ((∀ j : ℕ, j ≤ 3 → T (j + 1 / 2) - T j = 3) ∧
        ∀ j : ℕ, j ≤ 2 → T (j + 1) - T (j + 1 / 2) = 2) ∧
      (T 3.5 - T 0 = 18 ∧ T (0.3 + 1) - T 0.3 = 5 ∧ T (2.5 + 1) - T 2.5 = 5) ∧
      (4 * 3 + 3 * 2 = 18 ∧ (T 3.5 - T 0) / 3.5 = 5 + 1 / 7) ∧
      ∀ x ∈ Icc (0 : ℝ) 2.5, T (x + 1) - T x = 5 ∧ T (x + 1) - T x < (T 3.5 - T 0) / 3.5 := by
  refine ⟨⟨_, Claim1.timeAt_paced (by norm_num) (by norm_num) _ _ _⟩, fun T h => ?_⟩
  obtain ⟨-, -, w, t⟩ := h.facts (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have every : ∀ x ∈ Icc (0 : ℝ) 2.5, T (x + 1) - T x = 5 := fun x hx => by
    rw [w x ⟨hx.1, by linarith [hx.2]⟩]
    norm_num
  have whole : T 3.5 - T 0 = 18 := by
    rw [t 3 (by norm_num), h.1]
    norm_num
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩,
    ⟨whole, every _ (by norm_num), every _ (by norm_num)⟩, ⟨by norm_num, by rw [whole]; norm_num⟩,
    fun x hx => ⟨every x hx, by rw [every x hx, whole]; norm_num⟩⟩
  · have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have := (h.2 j).1 0 (1 / 2) le_rfl (by norm_num) le_rfl (by linarith)
    rw [add_zero] at this
    rw [this]
    norm_num
  · have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    rw [(h.2 j).2 (1 / 2) 1 le_rfl (by norm_num) le_rfl (by linarith)]
    norm_num

/-! ### What the proof finds -/

/-- The polynomial `(x - 1)(x - 3)(x - 4)`. -/
def cubic (x : ℝ) : ℝ := (x - 1) * (x - 3) * (x - 4)

open Classical in
/-- One step of halving, for an interval given by its two ends: if `f ≤ 0` in the middle, the right half,
otherwise the left. -/
noncomputable def halve (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if f ((p.1 + p.2) / 2) ≤ 0 then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)

/-- The interval after `n` steps of halving, beginning with the interval from `0` to `5`. -/
noncomputable def halving (f : ℝ → ℝ) (n : ℕ) : ℝ × ℝ := (halve f)^[n] (0, 5)

theorem cubic_nonpos_iff (x : ℝ) : cubic x ≤ 0 ↔ x ≤ 1 ∨ 3 ≤ x ∧ x ≤ 4 := by
  unfold cubic
  constructor
  · intro h
    by_contra! c
    obtain ⟨c1, c2⟩ := c
    rcases lt_or_ge x 3 with l | l
    · have := mul_pos (mul_pos (sub_pos.2 c1) (sub_pos.2 l)) (show 0 < 4 - x by linarith)
      linarith
    · have l' := c2 l
      have := mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 l)
      have l3 : 0 < x - 3 := by linarith
      have := mul_pos (mul_pos (sub_pos.2 c1) l3) (sub_pos.2 l')
      linarith
  · rintro (h | ⟨h, k⟩)
    · have := mul_nonneg (mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 3 - x by linarith))
        (show 0 ≤ 4 - x by linarith)
      linarith
    · have := mul_nonneg (mul_nonneg (show 0 ≤ x - 1 by linarith) (sub_nonneg.2 h))
        (sub_nonneg.2 k)
      linarith

theorem halving_one : halving cubic 1 = (0, 5 / 2) := by
  have : ¬ cubic ((0 + 5) / 2) ≤ 0 := by rw [cubic_nonpos_iff]; norm_num
  rw [halving, Function.iterate_one, halve, ite_eq_right this]
  norm_num

/-- From the first step on, the interval lies between `0` and `2.5` and contains `1`. -/
theorem halving_inv (n : ℕ) :
    0 ≤ (halving cubic (n + 1)).1 ∧ (halving cubic (n + 1)).1 ≤ 1 ∧ 1 ≤ (halving cubic (n + 1)).2 ∧
      (halving cubic (n + 1)).2 ≤ 5 / 2 ∧
      (halving cubic (n + 1)).2 - (halving cubic (n + 1)).1 = 5 / 2 * (1 / 2) ^ n := by
  induction n with
  | zero =>
    rw [zero_add, halving_one]
    norm_num
  | succ n ih =>
    have e : halving cubic (n + 1 + 1) = halve cubic (halving cubic (n + 1)) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    generalize halving cubic (n + 1) = p at ih ⊢
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    rw [pow_succ]
    unfold halve
    split_ifs with h <;> rw [cubic_nonpos_iff] at h
    · have : (p.1 + p.2) / 2 ≤ 1 := by
        rcases h with h | h
        · exact h
        · linarith [h.1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · push Not at h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith [h.1]

/-- Drill `which-zero`. For `f(x) = (x - 1)(x - 3)(x - 4)` on `[0, 5]` the least upper bound of the `x`
with `f(x) ≤ 0` is `4`. The intervals of the halving shrink to `1`: both ends converge to `1`, and `1`
is the only point that lies in all of them. Both are zeros of `f`, and `4` is the last one. -/
theorem which_zero :
    (cubic 0 < 0 ∧ 0 < cubic 5) ∧
    (∀ s, IsLUB {x ∈ Icc 0 5 | cubic x ≤ 0} s ↔ s = 4) ∧
    (Tendsto (fun n => (halving cubic n).1) atTop (𝓝 1) ∧
      Tendsto (fun n => (halving cubic n).2) atTop (𝓝 1) ∧
      ∀ z, (∀ n, z ∈ Icc (halving cubic n).1 (halving cubic n).2) ↔ z = 1) ∧
    -- the explanation
    ({x ∈ Icc 0 5 | cubic x ≤ 0} = Icc 0 1 ∪ Icc 3 4 ∧
      IsGreatest {x ∈ Icc 0 5 | cubic x = 0} 4 ∧
      cubic 2.5 = 1.5 * (-0.5) * (-1.5) ∧ 0 < cubic 2.5 ∧ halving cubic 1 = (0, 2.5) ∧
      ∀ x ∈ Icc (0 : ℝ) 2.5, cubic x = 0 ↔ x = 1) := by
  have set_eq : {x ∈ Icc 0 5 | cubic x ≤ 0} = Icc 0 1 ∪ Icc 3 4 := by
    ext x
    simp only [mem_ofPred_eq, cubic_nonpos_iff, mem_union, mem_Icc]
    constructor
    · rintro ⟨h, k | k⟩
      · exact .inl ⟨h.1, k⟩
      · exact .inr k
    · rintro (h | h)
      · exact ⟨⟨h.1, by linarith⟩, .inl h.2⟩
      · exact ⟨⟨by linarith, by linarith⟩, .inr h⟩
  have lub : IsLUB {x ∈ Icc 0 5 | cubic x ≤ 0} 4 := by
    rw [set_eq]
    refine IsGreatest.isLUB ⟨.inr (by norm_num), ?_⟩
    rintro x (h | h) <;> linarith [h.2]
  have small : Tendsto (fun n : ℕ => 5 / 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (5 / 2)
  have below : Tendsto (fun n : ℕ => 1 - 5 / 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 1) := by
    have := small.const_sub 1
    rwa [sub_zero] at this
  have above : Tendsto (fun n : ℕ => 1 + 5 / 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 1) := by
    have := small.const_add 1
    rwa [add_zero] at this
  have left : Tendsto (fun n => (halving cubic n).1) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le below
      tendsto_const_nhds (fun n => ?_) fun n => (halving_inv n).2.1
    obtain ⟨-, -, h3, -, h5⟩ := halving_inv n
    dsimp only
    linarith
  have right : Tendsto (fun n => (halving cubic n).2) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      above (fun n => (halving_inv n).2.2.1) fun n => ?_
    obtain ⟨-, h2, -, -, h5⟩ := halving_inv n
    dsimp only
    linarith
  refine ⟨by norm_num [cubic], fun s => ⟨fun h => h.unique lub, fun h => h ▸ lub⟩,
    ⟨left, right, fun z => ⟨fun h => ?_, ?_⟩⟩, set_eq, ⟨by norm_num [cubic], ?_⟩,
    by norm_num [cubic], by norm_num [cubic], ?_, fun x hx => ⟨fun h => ?_, ?_⟩⟩
  · exact le_antisymm (ge_of_tendsto' right fun n => (h n).2) (le_of_tendsto' left fun n => (h n).1)
  · rintro rfl n
    cases n with
    | zero => norm_num [halving]
    | succ n => exact ⟨(halving_inv n).2.1, (halving_inv n).2.2.1⟩
  · exact fun x hx => lub.1 ⟨hx.1, hx.2.le⟩
  · rw [halving_one]
    norm_num
  · unfold cubic at h
    have h2 := hx.2
    norm_num at h2
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h <;> linarith
    · linarith
  · rintro rfl
    norm_num [cubic]

/-- The function that is `0` before `1` and `2` from `1` on. -/
noncomputable def jump (x : ℝ) : ℝ := if x < 1 then 0 else 2

/-- Drill `where-the-jump-hurts`, with `S` the set of all `x` in `[0, 2]` with `f(x) ≤ 1`. The first two
lines are right: `0` is in `S`, `2` is an upper bound, and there is a least upper bound, which lies in
`[0, 2]`. The third line (place 2) is false for this `f` and `s = 1`: `f(s) = 2 > 1`, but as close to
`s` as one likes the value is `0`, and no number below `s` is an upper bound of `S`. For a function that
is continuous at `s` the line would be right. Here `f` is not continuous at `1`, and it never has the value `1`. -/
theorem where_the_jump_hurts :
    -- lines 0 and 1
    ((0 : ℝ) ∈ {x ∈ Icc 0 2 | jump x ≤ 1} ∧ (2 : ℝ) ∈ upperBounds {x ∈ Icc 0 2 | jump x ≤ 1}) ∧
    ((∃ s, IsLUB {x ∈ Icc 0 2 | jump x ≤ 1} s) ∧
      ∀ s, IsLUB {x ∈ Icc 0 2 | jump x ≤ 1} s → 0 ≤ s ∧ s ≤ 2) ∧
    -- line 2: neither of its two conclusions holds
    (∀ s, IsLUB {x ∈ Icc 0 2 | jump x ≤ 1} s →
      1 < jump s ∧ (¬ ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 2, |x - s| < δ → 1 < jump x) ∧
      ¬ ∃ t < s, t ∈ upperBounds {x ∈ Icc 0 2 | jump x ≤ 1}) ∧
    -- the explanation
    ({x ∈ Icc 0 2 | jump x ≤ 1} = Ico 0 1 ∧ IsLUB {x ∈ Icc 0 2 | jump x ≤ 1} 1 ∧ jump 1 = 2 ∧
      (∀ x < 1, jump x = 0) ∧
      (∀ (f : ℝ → ℝ) (s : ℝ), ContinuousWithinAt f (Icc 0 2) s → 1 < f s →
        ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 2, |x - s| < δ → 1 < f x) ∧
      ¬ ContinuousWithinAt jump (Icc 0 2) 1) ∧
    -- the assertion itself is false
    ∀ x, jump x ≠ 1 := by
  have lo : ∀ x < 1, jump x = 0 := fun x hx => ite_eq_left hx
  have hi : ∀ x, 1 ≤ x → jump x = 2 := fun x hx => ite_eq_right hx.not_gt
  have set_eq : {x ∈ Icc 0 2 | jump x ≤ 1} = Ico 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico]
    rcases lt_or_ge x 1 with h | h
    · rw [lo x h]
      constructor
      · exact fun k => ⟨k.1.1, h⟩
      · exact fun k => ⟨⟨k.1, by linarith⟩, zero_le_one⟩
    · rw [hi x h]
      constructor
      · intro k; linarith [k.2]
      · intro k; linarith [k.2]
  have lub : IsLUB {x ∈ Icc 0 2 | jump x ≤ 1} 1 := set_eq ▸ isLUB_Ico zero_lt_one
  have near : ¬ ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 2, |x - 1| < δ → 1 < jump x := by
    rintro ⟨δ, hδ, H⟩
    obtain ⟨x, h1, h2⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num)
      (show 1 - δ < 1 by linarith))
    rw [max_lt_iff] at h1
    have := H x ⟨h1.1.le, by linarith⟩ (abs_lt.2 ⟨by linarith [h1.2], by linarith⟩)
    rw [lo x h2] at this
    linarith
  have stays : ∀ (f : ℝ → ℝ) (s : ℝ), ContinuousWithinAt f (Icc 0 2) s → 1 < f s →
      ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 2, |x - s| < δ → 1 < f x := fun f s h hs =>
    Claim3.stays_above ((Claim3.contAt_iff _ f s).2 h) hs
  refine ⟨⟨?_, fun x hx => hx.1.2⟩, ⟨⟨1, lub⟩, fun s h => ?_⟩, fun s h => ?_,
    ⟨set_eq, lub, hi 1 le_rfl, lo, stays, fun h => near (stays _ _ h ?_)⟩, fun x => ?_⟩
  · rw [set_eq]; norm_num
  · rw [h.unique lub]; norm_num
  · rw [h.unique lub]
    refine ⟨by rw [hi 1 le_rfl]; norm_num, near, ?_⟩
    rintro ⟨t, ht, ub⟩
    exact (lub.2 ub).not_gt ht
  · rw [hi 1 le_rfl]; norm_num
  · rcases lt_or_ge x 1 with h | h
    · rw [lo x h]; norm_num
    · rw [hi x h]; norm_num

/-- What the drill `what-the-ends-tell` assumes about `f`. -/
def OneToThree (f : ℝ → ℝ) : Prop := ContinuousOn f (Icc 0 1) ∧ f 0 = 1 ∧ f 1 = 3

/-- The parabola of the note. -/
def bow (x : ℝ) : ℝ := 1 + 10 * x - 8 * x ^ 2

/-- The graph that goes up in a straight line from `1` to `4`, down to `1`, and up to `3`, with its
corners at `1/3` and `2/3`. -/
noncomputable def zigzag (x : ℝ) : ℝ := max (min (1 + 9 * x) (7 - 9 * x)) (6 * x - 3)

theorem bow_ok : OneToThree bow :=
  ⟨Continuous.continuousOn (by unfold bow; fun_prop), by norm_num [bow], by norm_num [bow]⟩

theorem zigzag_ok : OneToThree zigzag :=
  ⟨Continuous.continuousOn (by unfold zigzag; fun_prop), by norm_num [zigzag], by norm_num [zigzag]⟩

theorem zigzag_two : {x ∈ Icc 0 1 | zigzag x = 2} = {1 / 9, 5 / 9, 5 / 6} := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc, mem_insert_iff, mem_singleton_iff, zigzag]
  constructor
  · rintro ⟨-, h⟩
    rcases max_choice (min (1 + 9 * x) (7 - 9 * x)) (6 * x - 3) with e | e <;> rw [e] at h
    · rcases min_choice (1 + 9 * x) (7 - 9 * x) with e | e <;> rw [e] at h
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Drill `what-the-ends-tell`. For every continuous `f` on `[0, 1]` with `f(0) = 1` and `f(1) = 3`
the value `2` is taken, and so are all numbers from `1` to `3`. The three other options are false for some such `f`:
the value `2` may be taken more than once, values may lie outside of `[1, 3]`, and `f(1/2)` may. The
parabola `1 + 10x - 8x²` has the value `4` at `1/2` and takes the value `2` once; the graph that goes up to
`4`, down to `1` and up to `3` takes it three times. -/
theorem what_the_ends_tell :
    (∀ f, OneToThree f → ∃ x ∈ Icc (0 : ℝ) 1, f x = 2) ∧
    (¬ ∀ f, OneToThree f → ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ f x = 2) ∧
    (¬ ∀ f, OneToThree f → ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (1 : ℝ) 3) ∧
    (∀ f, OneToThree f → ∀ c ∈ Icc (1 : ℝ) 3, ∃ x ∈ Icc (0 : ℝ) 1, f x = c) ∧
    (¬ ∀ f, OneToThree f → f (1 / 2) ∈ Icc (1 : ℝ) 3) ∧
    -- the explanation
    (OneToThree bow ∧ bow (1 / 2) = 4 ∧ ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ bow x = 2) ∧
    (OneToThree zigzag ∧ zigzag (1 / 3) = 4 ∧ zigzag (2 / 3) = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 3), zigzag x = 1 + 9 * x) ∧
      (∀ x ∈ Icc (1 / 3 : ℝ) (2 / 3), zigzag x = 4 - 9 * (x - 1 / 3)) ∧
      (∀ x ∈ Icc (2 / 3 : ℝ) 1, zigzag x = 1 + 6 * (x - 2 / 3)) ∧
      {x ∈ Icc 0 1 | zigzag x = 2}.ncard = 3) := by
  have all : ∀ f, OneToThree f → ∀ c ∈ Icc (1 : ℝ) 3, ∃ x ∈ Icc (0 : ℝ) 1, f x = c := by
    rintro f ⟨cf, f0, f1⟩ c hc
    exact intermediate_value_Icc zero_le_one cf (by rwa [f0, f1])
  have four : bow (1 / 2) = 4 := by norm_num [bow]
  refine ⟨fun f hf => all f hf 2 (by norm_num), fun h => ?_, fun h => ?_, all, fun h => ?_,
    ⟨bow_ok, four, ?_⟩, zigzag_ok, by norm_num [zigzag], by norm_num [zigzag], fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨y, -, u⟩ := h zigzag zigzag_ok
    have m (x : ℝ) (hx : x ∈ ({1 / 9, 5 / 9, 5 / 6} : Set ℝ)) : x = y := by
      rw [← zigzag_two] at hx
      exact u x hx
    have a := m (1 / 9) (by simp)
    have b := m (5 / 9) (by simp)
    linarith
  · have := (h bow bow_ok (1 / 2) (by norm_num)).2
    linarith
  · have := (h bow bow_ok).2
    linarith
  · obtain ⟨x, hx, e⟩ := all bow bow_ok 2 (by norm_num)
    refine ⟨x, ⟨hx, e⟩, fun y ⟨hy, e'⟩ => ?_⟩
    have p : (x - y) * (10 - 8 * (x + y)) = 0 := by unfold bow at e e'; linarith
    rcases mul_eq_zero.1 p with p | p
    · linarith
    · -- the two solutions have the sum `5/4`, so both are at least `1/4`, where the value is more
      exfalso
      have y1 : 1 / 4 ≤ y := by linarith [hx.2]
      unfold bow at e'
      nlinarith [mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 hy.2)]
  · unfold zigzag
    rw [min_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
  · unfold zigzag
    rw [min_eq_right (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
    ring
  · unfold zigzag
    rw [min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.1])]
    ring
  · rw [zigzag_two, ncard_eq_three]
    exact ⟨_, _, _, by norm_num, by norm_num, by norm_num, rfl⟩

/-! ### For which lengths? -/

/-- `T x` is the time in minutes at the point `x` in a race of `L` kilometres in `5 L` minutes, run
without a stop and without turning back: `T` is continuous and strictly increasing on `[0, L]`. -/
def Race (L : ℝ) (T : ℝ → ℝ) : Prop :=
  ContinuousOn T (Icc 0 L) ∧ StrictMonoOn T (Icc 0 L) ∧ T 0 = 0 ∧ T L = 5 * L

/-- In every such race some stretch of exactly one kilometre takes exactly `5` minutes. -/
def Certain (L : ℝ) : Prop :=
  ∀ T, Race L T → ∃ x ∈ Icc (0 : ℝ) (L - 1), T (x + 1) - T x = 5

/-- For a length that is not whole there is a race in which all kilometres take the same time, less
than `5` minutes. In each kilometre the first part, as long as the rest `r` of the length, is slower than
`5` minutes for a kilometre, and the remaining part is faster. -/
theorem race_without {L : ℝ} (hL : 1 ≤ L) (h : ∀ n : ℕ, L ≠ n) :
    ∃ T, Race L T ∧ (∃ a q : ℝ, q < 5 ∧ 5 < a ∧ Claim1.Paced (L - ⌊L⌋₊) a q L T) ∧
      ∃ c < 5, ∀ x ∈ Icc (0 : ℝ) (L - 1), T (x + 1) - T x = c := by
  have k1 : 1 ≤ ⌊L⌋₊ := Nat.one_le_floor_iff _ |>.2 hL
  have f0 := (Nat.floor_le (zero_le_one.trans hL)).lt_of_ne (h _).symm
  have f1 := Nat.lt_floor_add_one L
  have k0 : (0 : ℝ) < ⌊L⌋₊ := by exact_mod_cast k1
  have r0 : 0 < L - ⌊L⌋₊ := by linarith
  have r1 : L - ⌊L⌋₊ < 1 := by linarith
  obtain ⟨d₀, hd₀, small⟩ := Claim1.certificate.2.1 ⌊L⌋₊ (L - ⌊L⌋₊) 5 k1 r0 r1 (by norm_num)
  have d0 : 0 < d₀ / 2 := by linarith
  obtain ⟨⟨T, hT⟩, prop⟩ := Claim1.certificate.1 ⌊L⌋₊ (L - ⌊L⌋₊) 5 (d₀ / 2) _ k1 r0 r1 (by norm_num)
    d0 rfl (small _ d0 (by linarith))
  obtain ⟨c, s, z, e, w, lt⟩ := prop T hT
  rw [add_sub_cancel] at hT c s e w
  refine ⟨T, ⟨c, s, z, e⟩, ⟨_, _, ?_, ?_, hT⟩, _, lt, w⟩
  · have : 0 < (L - ⌊L⌋₊) * (d₀ / 2) * (1 + 1 / ⌊L⌋₊) / (1 - (L - ⌊L⌋₊)) :=
      div_pos (by positivity) (by linarith)
    linarith
  · linarith

/-- For every length of one kilometre or more it is certain exactly if the length is a whole number. -/
theorem certain_iff {L : ℝ} (hL : 1 ≤ L) : Certain L ↔ ∃ n : ℕ, L = n := by
  constructor
  · intro c
    by_contra! h
    obtain ⟨T, hT, -, c', lt, w⟩ := race_without hL h
    obtain ⟨x, hx, e⟩ := c T hT
    rw [w x hx] at e
    exact lt.ne e
  · rintro ⟨n, rfl⟩ T ⟨c, -, z, e⟩
    exact (Claim2.certificate n (by exact_mod_cast hL) 5 T c (by rw [z, e]; ring)).1

/-- Drill `which-lengths`. Of the lengths `1`, `1.5`, `4`, `10`, `10.2` it is certain for `1`, `4` and
`10` only. In general, for `L ≥ 1`, it is certain exactly for the whole numbers. For `L = 1` the stretch
is the whole race. For a whole length one of the whole kilometres takes `5` minutes, or one takes more and
another less. For every other length above `1` there is a race with the same pattern in each kilometre, slow
at first and then fast, in which all kilometres take the same time, less than `5` minutes. -/
theorem which_lengths :
    (Certain 1 ∧ ¬ Certain 1.5 ∧ Certain 4 ∧ Certain 10 ∧ ¬ Certain 10.2) ∧
    (∀ L : ℝ, 1 ≤ L → (Certain L ↔ ∃ n : ℕ, L = n)) ∧
    -- the explanation
    (∀ T, Race 1 T → T (0 + 1) - T 0 = 5) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ T, Race n T → (∃ j < n, T (j + 1) - T j = 5) ∨
      ((∃ i < n, 5 < T (i + 1) - T i) ∧ ∃ j < n, T (j + 1) - T j < 5)) ∧
    (∀ L : ℝ, 1 ≤ L → (∀ n : ℕ, L ≠ n) →
      ∃ T, Race L T ∧ (∃ a q : ℝ, q < 5 ∧ 5 < a ∧ Claim1.Paced (L - ⌊L⌋₊) a q L T) ∧
        ∃ c < 5, ∀ x ∈ Icc (0 : ℝ) (L - 1), T (x + 1) - T x = c) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun L hL => certain_iff hL, fun T h => ?_, fun n hn T h => ?_,
    fun L => race_without⟩
  · exact (certain_iff le_rfl).2 ⟨1, by norm_num⟩
  · rw [certain_iff (by norm_num)]
    rintro ⟨n, hn⟩
    have : (3 : ℝ) = (2 * n : ℕ) := by push_cast; linarith
    have : 3 = 2 * n := by exact_mod_cast this
    omega
  · exact (certain_iff (by norm_num)).2 ⟨4, by norm_num⟩
  · exact (certain_iff (by norm_num)).2 ⟨10, by norm_num⟩
  · rw [certain_iff (by norm_num)]
    rintro ⟨n, hn⟩
    have : (51 : ℝ) = (5 * n : ℕ) := by push_cast; linarith
    have : 51 = 5 * n := by exact_mod_cast this
    omega
  · rw [zero_add, h.2.2.1, h.2.2.2]
    norm_num
  · exact Claim2.account hn (by rw [h.2.2.1, h.2.2.2]; ring)

/-! ### Choose the function -/

/-- If `f - g` is at most `0` at one end and at least `0` at the other, then `f = g` somewhere. -/
theorem meet {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : (g 0 ≤ f 0 ∧ f 1 ≤ g 1) ∨ (f 0 ≤ g 0 ∧ g 1 ≤ f 1)) : ∃ x ∈ Icc (0 : ℝ) 1, f x = g x := by
  have sub : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (f := fun x => f x - g x)
    (sub ▸ hf.sub hg) (show (0 : ℝ) ∈ uIcc (f 0 - g 0) (f 1 - g 1) from mem_uIcc.2 <| by
      rcases h with h | h
      · exact .inr ⟨by linarith [h.2], by linarith [h.1]⟩
      · exact .inl ⟨by linarith [h.1], by linarith [h.2]⟩)
  exact ⟨x, sub ▸ hx, sub_eq_zero.1 e⟩

/-- `f` is a continuous function on `[0, 1]` with values in `[0, 1]`. -/
def SelfMap (f : ℝ → ℝ) : Prop := ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1)

/-- Drill `which-equations`. For every continuous `f` from `[0, 1]` to `[0, 1]` the equations
`f(x) = x`, `f(x) = x²` and `f(x) = 1 - x` have a solution in `[0, 1]`. The equations `f(x) = x/2` and
`f(x) = x(1 - x)` need not have one: the constant function `1` is a counterexample to both. -/
theorem which_equations :
    (∀ f, SelfMap f → ∃ x ∈ Icc (0 : ℝ) 1, f x = x) ∧
    (∀ f, SelfMap f → ∃ x ∈ Icc (0 : ℝ) 1, f x = x ^ 2) ∧
    (∀ f, SelfMap f → ∃ x ∈ Icc (0 : ℝ) 1, f x = 1 - x) ∧
    (¬ ∀ f, SelfMap f → ∃ x ∈ Icc (0 : ℝ) 1, f x = x / 2) ∧
    (¬ ∀ f, SelfMap f → ∃ x ∈ Icc (0 : ℝ) 1, f x = x * (1 - x)) ∧
    -- the explanation: the signs at the ends, and the constant function
    (∀ f, SelfMap f → (0 ≤ f 0 - 0 ∧ f 1 - 1 ≤ 0) ∧ (0 ≤ f 0 - 0 ^ 2 ∧ f 1 - 1 ^ 2 ≤ 0) ∧
      (f 0 - (1 - 0) ≤ 0 ∧ 0 ≤ f 1 - (1 - 1))) ∧
    (SelfMap (fun _ => 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, x / 2 < 1 ∧ x * (1 - x) < 1) := by
  have one : SelfMap (fun _ => 1) := ⟨continuousOn_const, fun _ _ => by norm_num⟩
  have less : ∀ x ∈ Icc (0 : ℝ) 1, x / 2 < 1 ∧ x * (1 - x) < 1 := fun x hx =>
    ⟨by linarith [hx.2], by nlinarith [hx.1, hx.2, sq_nonneg x]⟩
  have ends : ∀ f, SelfMap f → (0 ≤ f 0 - 0 ∧ f 1 - 1 ≤ 0) ∧ (0 ≤ f 0 - 0 ^ 2 ∧ f 1 - 1 ^ 2 ≤ 0) ∧
      (f 0 - (1 - 0) ≤ 0 ∧ 0 ≤ f 1 - (1 - 1)) := fun f h => by
    have a := h.2 (left_mem_Icc.2 zero_le_one)
    have b := h.2 (right_mem_Icc.2 zero_le_one)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨fun f h => ?_, fun f h => ?_, fun f h => ?_, fun h => ?_, fun h => ?_, ends, one, less⟩
  · obtain ⟨e, -, -⟩ := ends f h
    exact meet (g := fun x => x) h.1 (by fun_prop) (.inl ⟨by linarith [e.1], by linarith [e.2]⟩)
  · obtain ⟨-, e, -⟩ := ends f h
    exact meet (g := fun x => x ^ 2) h.1 (by fun_prop)
      (.inl ⟨by linarith [e.1], by linarith [e.2]⟩)
  · obtain ⟨-, -, e⟩ := ends f h
    exact meet (g := fun x => 1 - x) h.1 (by fun_prop)
      (.inr ⟨by linarith [e.1], by linarith [e.2]⟩)
  · obtain ⟨x, hx, e⟩ := h _ one
    exact (less x hx).1.ne e.symm
  · obtain ⟨x, hx, e⟩ := h _ one
    exact (less x hx).2.ne e.symm

/-- Drill `where-a-point-must-stay`. A point with `f(x) = x` must exist for a continuous map of `[0, 1]`
to itself, and for a continuous map of `[0, 1]` to the line with `f(0) ≥ 0` and `f(1) ≤ 1`. It need not
exist for a continuous map of `(0, 1)` to itself (`x²`), for a continuous map of the line to itself (`x + 1`),
or for a map of `[0, 1]` to itself that need not be continuous (`0` to `1`, all others to `0`). -/
theorem where_a_point_must_stay :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → MapsTo f (Icc 0 1) (Icc 0 1) →
      ∃ x ∈ Icc (0 : ℝ) 1, f x = x) ∧
    (¬ ∀ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) → MapsTo f (Ioo 0 1) (Ioo 0 1) →
      ∃ x ∈ Ioo (0 : ℝ) 1, f x = x) ∧
    (¬ ∀ f : ℝ → ℝ, Continuous f → ∃ x, f x = x) ∧
    (¬ ∀ f : ℝ → ℝ, MapsTo f (Icc 0 1) (Icc 0 1) → ∃ x ∈ Icc (0 : ℝ) 1, f x = x) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → 0 ≤ f 0 → f 1 ≤ 1 → ∃ x ∈ Icc (0 : ℝ) 1, f x = x) ∧
    -- the three examples
    (MapsTo (fun x : ℝ => x ^ 2) (Ioo 0 1) (Ioo 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 ≠ x) ∧
    (∀ x : ℝ, x + 1 ≠ x) ∧
    (MapsTo (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) (Icc 0 1) (Icc 0 1) ∧
      ∀ x : ℝ, (if x = 0 then (1 : ℝ) else 0) ≠ x) := by
  have last : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → 0 ≤ f 0 → f 1 ≤ 1 →
      ∃ x ∈ Icc (0 : ℝ) 1, f x = x := fun f c h0 h1 =>
    meet (g := fun x => x) c (by fun_prop) (.inl ⟨h0, h1⟩)
  have sq : MapsTo (fun x : ℝ => x ^ 2) (Ioo 0 1) (Ioo 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 ≠ x := by
    have lt : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 < x := fun x hx => by nlinarith [hx.1, hx.2]
    exact ⟨fun x hx => ⟨pow_pos hx.1 2, (lt x hx).trans hx.2⟩, fun x hx => (lt x hx).ne⟩
  have sw : MapsTo (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) (Icc 0 1) (Icc 0 1) ∧
      ∀ x : ℝ, (if x = 0 then (1 : ℝ) else 0) ≠ x := by
    refine ⟨fun x _ => ?_, fun x => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · split_ifs with h
      · rw [h]; norm_num
      · exact Ne.symm h
  refine ⟨fun f c m => last f c (m (by norm_num)).1 (m (by norm_num)).2, fun h => ?_, fun h => ?_,
    fun h => ?_, last, sq, fun x => by simp, sw⟩
  · obtain ⟨x, hx, e⟩ := h _ (by fun_prop) sq.1
    exact sq.2 x hx e
  · obtain ⟨x, e⟩ := h (fun x => x + 1) (by fun_prop)
    simp at e
  · obtain ⟨x, -, e⟩ := h _ sw.1
    exact sw.2 x e

/-- Drill `even-and-odd`. The first and the third polynomial have a real zero, the second and the fourth have
none. The third is `-1` at `0` and positive at all large `x`. The two others are positive everywhere,
for the reasons that the explanation gives. -/
theorem even_and_odd :
    (∃ x : ℝ, x ^ 7 - 100 * x ^ 6 + 3 = 0) ∧
    (¬ ∃ x : ℝ, x ^ 6 + x + 1 = 0) ∧
    (∃ x : ℝ, x ^ 4 + 5 * x ^ 3 - 1 = 0) ∧
    (¬ ∃ x : ℝ, x ^ 2 - x + 1 = 0) ∧
    -- the explanation
    (((0 : ℝ) ^ 4 + 5 * 0 ^ 3 - 1 = -1) ∧ ∀ x : ℝ, 1 ≤ x → 0 < x ^ 4 + 5 * x ^ 3 - 1) ∧
    (∀ x : ℝ, x ^ 2 - x + 1 = (x - 1 / 2) ^ 2 + 3 / 4 ∧ 0 < (x - 1 / 2) ^ 2 + 3 / 4) ∧
    (∀ x : ℝ, 0 ≤ x ∨ x ≤ -1 → -x ≤ x ^ 6 ∧ 0 < x ^ 6 + x + 1) ∧
    (∀ x : ℝ, -1 < x → x < 0 → 0 < x + 1 ∧ 0 < x ^ 6) := by
  have zero (p : ℝ → ℝ) (cp : Continuous p) (a b : ℝ) (hab : a ≤ b) (ha : p a ≤ 0) (hb : 0 ≤ p b) :
      ∃ x, p x = 0 := by
    obtain ⟨x, -, e⟩ := intermediate_value_Icc hab cp.continuousOn ⟨ha, hb⟩
    exact ⟨x, e⟩
  have outer : ∀ x : ℝ, 0 ≤ x ∨ x ≤ -1 → -x ≤ x ^ 6 ∧ 0 < x ^ 6 + x + 1 := by
    intro x hx
    have : -x ≤ x ^ 6 := by
      rcases hx with h | h
      · linarith [pow_nonneg h 6]
      · have := le_self_pow₀ (show 1 ≤ -x by linarith) (show 6 ≠ 0 by norm_num)
        rwa [Even.neg_pow (by decide)] at this
    exact ⟨this, by linarith⟩
  have inner : ∀ x : ℝ, -1 < x → x < 0 → 0 < x + 1 ∧ 0 < x ^ 6 := fun x h k =>
    ⟨by linarith, Even.pow_pos (by decide) k.ne⟩
  have square : ∀ x : ℝ, x ^ 2 - x + 1 = (x - 1 / 2) ^ 2 + 3 / 4 ∧ 0 < (x - 1 / 2) ^ 2 + 3 / 4 :=
    fun x => ⟨by ring, by positivity⟩
  refine ⟨zero _ (by fun_prop) (-1) 0 (by norm_num) (by norm_num) (by norm_num), ?_,
    zero _ (by fun_prop) 0 1 (by norm_num) (by norm_num) (by norm_num), ?_,
    ⟨by norm_num, fun x hx => ?_⟩, square, outer, inner⟩
  · rintro ⟨x, e⟩
    by_cases h : 0 ≤ x ∨ x ≤ -1
    · exact (outer x h).2.ne' e
    · push Not at h
      obtain ⟨a, b⟩ := inner x h.2 h.1
      linarith
  · rintro ⟨x, e⟩
    have := square x
    linarith
  · have a := one_le_pow₀ hx (n := 4)
    have b := one_le_pow₀ hx (n := 3)
    linarith

/-- The function `2x` for `x ≤ 1/2` and `2x - 1` for `x > 1/2`. -/
noncomputable def twoRamps (x : ℝ) : ℝ := if x ≤ 1 / 2 then 2 * x else 2 * x - 1

/-- Drill `not-continuous-nothing-skipped`. No: a function on `[0, 1]` that is not continuous may take
all values between `f(0)` and `f(1)`. The function `2x` up to `1/2`, `2x - 1` after it, has the value `1`
at `1/2` and the limit `0` from the right, so it is not continuous there. It is `0` at `0` and `1` at `1`,
and all numbers from `0` to `1` are values already on `[0, 1/2]`. -/
theorem not_continuous_nothing_skipped :
    (¬ ∀ f : ℝ → ℝ, ¬ ContinuousOn f (Icc 0 1) →
      ∃ c ∈ uIcc (f 0) (f 1), ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ c) ∧
    (¬ ContinuousOn twoRamps (Icc 0 1) ∧ twoRamps (1 / 2) = 1 ∧
      Tendsto twoRamps (𝓝[>] (1 / 2)) (𝓝 0) ∧ twoRamps 0 = 0 ∧ twoRamps 1 = 1 ∧
      ∀ c ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) (1 / 2), twoRamps x = c) := by
  have half : twoRamps (1 / 2) = 1 := by norm_num [twoRamps]
  have z : twoRamps 0 = 0 := by norm_num [twoRamps]
  have o : twoRamps 1 = 1 := by norm_num [twoRamps]
  have lim : Tendsto twoRamps (𝓝[>] (1 / 2)) (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => 2 * x - 1) (𝓝[>] (1 / 2)) (𝓝 (2 * (1 / 2) - 1)) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] at t
    exact t.congr' (eventually_nhdsWithin_of_forall fun x hx => (ite_eq_right (not_le.2 hx)).symm)
  have nc : ¬ ContinuousOn twoRamps (Icc 0 1) := by
    intro h
    have t := ((h (1 / 2) (by norm_num)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num))
        fun x hx => ⟨by linarith [hx.1], hx.2⟩) : ContinuousWithinAt twoRamps (Ioi (1 / 2)) (1 / 2))
    have := tendsto_nhds_unique t.tendsto lim
    rw [half] at this
    exact one_ne_zero this
  have all : ∀ c ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) (1 / 2), twoRamps x = c := fun c hc => by
    refine ⟨c / 2, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
    rw [twoRamps, ite_eq_left (by linarith [hc.2])]
    ring
  refine ⟨fun h => ?_, nc, half, lim, z, o, all⟩
  obtain ⟨c, hc, miss⟩ := h twoRamps nc
  rw [z, o, uIcc_of_le zero_le_one] at hc
  obtain ⟨x, hx, e⟩ := all c hc
  exact miss x ⟨hx.1, by linarith [hx.2]⟩ e

end Arche.Drills.Items.KilometreNobodyRan
