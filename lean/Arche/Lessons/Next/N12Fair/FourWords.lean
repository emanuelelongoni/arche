import Arche.Lessons.Next.N12Fair.TwoWords

/-!
# No best word

The tosses `ξ 0, ξ 1, …` are independent, and heads (`true`) and tails (`false`) both have the
chance `1/2`. A word is a list of results.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.FourWords
open MeasureTheory ProbabilityTheory
open Arche.Lessons.Martingales.Patterns Arche.Lessons.Next.N12Fair.TwoWords
open scoped ENNReal

/-- The letters of a word. -/
def letter (w : List Bool) (i : ℕ) : Bool := w.getD i false

/-- The number of tosses until the word `w` appears. -/
def time {Ω : Type*} (ξ : ℕ → Ω → Bool) (w : List Bool) : Ω → WithTop ℕ := wait ξ (letter w) w.length

def THH : List Bool := [false, true, true]
def HHT : List Bool := [true, true, false]
def HTT : List Bool := [true, false, false]
def TTH : List Bool := [false, false, true]
def THTH : List Bool := [false, true, false, true]
def HTHH : List Bool := [true, false, true, true]

/-- An overlap of `k` letters counts `2 ^ k`. -/
def score (r s : List Bool) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (min r.length s.length)).filter
    fun k => ∀ i < k, letter r (r.length - k + i) = letter s i, 2 ^ k

lemma meet_score (r s : List Bool) :
    meet (fun _ => (1 / 2 : ℝ)) (letter r) r.length (letter s) s.length = score r s := by
  rw [meet, score, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → Bool}

/-- The chance of `prob.martingales.two-words` for a fair coin. The numbers `a`, `b` are given
without subtraction. -/
lemma duel (hξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i x, μ.real {ω | ξ i ω = x} = 1 / 2) {r s : List Bool} (hr : 1 ≤ r.length)
    (hs : 1 ≤ s.length) (h1 : ¬ Block (letter r) r.length (letter s) s.length)
    (h2 : ¬ Block (letter s) s.length (letter r) r.length) {a b : ℕ}
    (ha : score r r = a + score r s) (hb : score s s = b + score s r) :
    μ.real {ω | time ξ r ω < time ξ s ω} = b / (a + b) := by
  have := (two_words hξ hi hP (fun _ => by norm_num) hr hs h1 h2).2.2.2
  simp only [meet_score, ha, hb, Nat.cast_add, add_sub_cancel_right] at this
  exact this

lemma block_iff (r s : List Bool) : Block (letter r) r.length (letter s) s.length ↔
    ∃ j ∈ Finset.range (s.length + 1), j + r.length ≤ s.length ∧
      ∀ i < r.length, letter s (j + i) = letter r i :=
  ⟨fun ⟨j, h, e⟩ => ⟨j, Finset.mem_range.mpr (by omega), h, e⟩, fun ⟨j, _, h, e⟩ => ⟨j, h, e⟩⟩

/-- The mean waiting time of `prob.martingales.patterns` for a fair coin. -/
lemma mean_time (hξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i x, μ.real {ω | ξ i ω = x} = 1 / 2) {r : List Bool} (hr : 1 ≤ r.length) :
    ∫⁻ ω, ENat.toENNReal (time ξ r ω) ∂μ = score r r := by
  have := waiting (w := letter r) hξ hi hP (fun _ => by norm_num) hr
  have e : ∑ k ∈ overlaps (letter r) r.length, 1 / ∏ i ∈ Finset.range k, (1 / 2 : ℝ) = score r r := by
    rw [← meet_score, meet_self]
    exact Finset.sum_congr rfl fun k _ => by simp [prize]
  rw [e, ENNReal.ofReal_natCast] at this
  exact this

omit [MeasurableSpace Ω] in
/-- If heads and tails are exchanged, `w` appears when the exchanged word appeared before. -/
lemma time_swap (w : List Bool) : time (fun i ω => !ξ i ω) (w.map not) = time ξ w := by
  unfold time wait
  congr 1
  ext n ω
  simp only [appears, List.length_map, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  have : letter (w.map not) i = !letter w i := by simp [letter, List.getD, hi]
  rw [this]
  exact Bool.not_inj_iff

/-- Step 1, the first two duels. -/
lemma two_duels (hξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i x, μ.real {ω | ξ i ω = x} = 1 / 2) :
    μ.real {ω | time ξ THH ω < time ξ HHT ω} = 3 / 4 ∧
    μ.real {ω | time ξ HHT ω < time ξ HTT ω} = 2 / 3 := by
  constructor
  · rw [duel hξ hi hP (r := THH) (s := HHT) (a := 2) (b := 6) (by decide) (by decide)
      (by rw [block_iff]; decide) (by rw [block_iff]; decide) (by decide) (by decide)]
    norm_num
  · rw [duel hξ hi hP (r := HHT) (s := HTT) (a := 4) (b := 8) (by decide) (by decide)
      (by rw [block_iff]; decide) (by rw [block_iff]; decide) (by decide) (by decide)]
    norm_num

/-- x.prob.martingales.four-words.solution. A fair coin is tossed again and again.
(a) THH beats HHT, HHT beats HTT, HTT beats TTH and TTH beats THH, with the chances `3/4`, `2/3`,
`3/4`, `2/3`. (b) The mean waiting times for THTH and HTHH are `20` and `18`, but THTH comes first
with the chance `9/14`. -/
theorem four_words (hξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i x, μ.real {ω | ξ i ω = x} = 1 / 2) :
    (μ.real {ω | time ξ THH ω < time ξ HHT ω} = 3 / 4 ∧
      μ.real {ω | time ξ HHT ω < time ξ HTT ω} = 2 / 3 ∧
      μ.real {ω | time ξ HTT ω < time ξ TTH ω} = 3 / 4 ∧
      μ.real {ω | time ξ TTH ω < time ξ THH ω} = 2 / 3) ∧
    ∫⁻ ω, ENat.toENNReal (time ξ THTH ω) ∂μ = 20 ∧
    ∫⁻ ω, ENat.toENNReal (time ξ HTHH ω) ∂μ = 18 ∧
    μ.real {ω | time ξ THTH ω < time ξ HTHH ω} = 9 / 14 := by
  obtain ⟨d1, d2⟩ := two_duels hξ hi hP
  -- heads and tails exchanged
  have mn : Measurable not := measurable_of_finite _
  obtain ⟨d3, d4⟩ := two_duels (ξ := fun i ω => !ξ i ω) (fun i => mn.comp (hξ i))
    (hi.comp (fun _ => not) fun _ => mn) fun i x => by
      rw [← hP i (!x)]
      congr 1
      ext ω
      exact Bool.not_eq_eq_eq_not
  refine ⟨⟨d1, d2, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← time_swap HTT, ← time_swap TTH]; exact d3
  · rw [← time_swap TTH, ← time_swap THH]; exact d4
  · rw [mean_time hξ hi hP (by decide), show score THTH THTH = 20 by decide]; norm_num
  · rw [mean_time hξ hi hP (by decide), show score HTHH HTHH = 18 by decide]; norm_num
  · rw [duel hξ hi hP (r := THTH) (s := HTHH) (a := 10) (b := 18) (by decide) (by decide)
      (by rw [block_iff]; decide) (by rw [block_iff]; decide) (by decide) (by decide)]
    norm_num

end Arche.Lessons.Next.N12Fair.FourWords
