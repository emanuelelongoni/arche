import Arche.Lessons.Next.N12Entropy.Blocks
import Arche.Lessons.Next.N12Entropy.NineTenths
import Mathlib.Probability.Independence.InfinitePi

/-!
# Everything three times

The tosses are `X 0, X 1, …`, and `true` is the result `1`. The digits of the row are numbered from
`0`, so the digit `j` belongs to the toss `j / 3`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.ThreeTimes
open Finset MeasureTheory ProbabilityTheory Filter Blocks
open Arche.Lessons.FiniteChance.Space (Law E)
open Arche.Lessons.FiniteChance.Entropy (info)
open Arche.Lessons.FiniteChance.SourceCoding (Word code coding cost bits)
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}

/-- The row in which each result is written three times. -/
def digit (X : ℕ → Ω → Bool) (j : ℕ) : Ω → Bool := X (j / 3)

/-- Independent tosses of a coin that shows `1` with the chance `t`. -/
structure Tosses (P : Measure Ω) (X : ℕ → Ω → Bool) (t : ℝ) : Prop extends Letters P X where
  one : P.real (X 0 ⁻¹' {true}) = t

/-! ## The rows of digits and the rows of tosses determine each other -/

/-- Write each result three times. -/
def triple {m : ℕ} (x : Fin m → Bool) (j : Fin (3 * m)) : Bool := x ⟨j / 3, by omega⟩

/-- Read one digit of each three. -/
def thin {m : ℕ} (y : Fin (3 * m) → Bool) (i : Fin m) : Bool := y ⟨3 * i, by omega⟩

lemma thin_triple {m : ℕ} (x : Fin m → Bool) : thin (triple x) = x := by
  funext i; exact congrArg x (Fin.ext (by simp))

omit [MeasurableSpace Ω] in
lemma row_digit (m : ℕ) (ω : Ω) : row (digit X) (3 * m) ω = triple (row X m ω) := rfl

lemma chance_triple (m : ℕ) (x : Fin m → Bool) :
    P.real (row (digit X) (3 * m) ⁻¹' {triple x}) = P.real (row X m ⁻¹' {x}) := by
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, row_digit]
  exact (Function.LeftInverse.injective thin_triple).eq_iff

/-- A row of digits that occurs consists of tripled results. -/
lemma triple_thin {m : ℕ} (y : Occurring P (digit X) (3 * m)) : triple (thin y.1) = y.1 := by
  obtain ⟨ω, h⟩ : (row (digit X) (3 * m) ⁻¹' {y.1}).Nonempty := by
    by_contra! e
    have := y.2
    simp [e] at this
  have h : row (digit X) (3 * m) ω = y.1 := h
  rw [← h, row_digit, thin_triple]

/-- The rows of tosses and the rows of digits that occur. -/
def rows (P : Measure Ω) (X : ℕ → Ω → Bool) (m : ℕ) :
    Occurring P X m ≃ Occurring P (digit X) (3 * m) where
  toFun x := ⟨triple x.1, by rw [chance_triple]; exact x.2⟩
  invFun y := ⟨thin y.1, by rw [← chance_triple, triple_thin]; exact y.2⟩
  left_inv x := Subtype.ext (thin_triple x.1)
  right_inv y := Subtype.ext (triple_thin y)

/-- A code for the rows of digits is the same as a code for the rows of tosses. -/
lemma averages_digit (m : ℕ) : averages P (digit X) (3 * m) = averages P X m := by
  let e := rows P X m
  have ch (x : Occurring P X m) :
      P.real (row (digit X) (3 * m) ⁻¹' {(e x).1}) = P.real (row X m ⁻¹' {x.1}) :=
    chance_triple m x.1
  ext L
  constructor
  · rintro ⟨l, w, c, rfl⟩
    refine ⟨l ∘ e, w ∘ e, ⟨fun x _ => c.1 _ (mem_univ _), fun x _ y _ h =>
      e.injective (c.2 _ (mem_univ _) _ (mem_univ _) h)⟩, ?_⟩
    rw [← e.sum_comp]
    exact sum_congr rfl fun x _ => by rw [ch]; rfl
  · rintro ⟨l, w, c, rfl⟩
    refine ⟨l ∘ e.symm, w ∘ e.symm, ⟨fun x _ => c.1 _ (mem_univ _), fun x _ y _ h =>
      e.symm.injective (c.2 _ (mem_univ _) _ (mem_univ _) h)⟩, ?_⟩
    rw [← e.sum_comp]
    exact sum_congr rfl fun x _ => by rw [ch]; simp

variable [IsProbabilityMeasure P] {t : ℝ}

/-! ## Step 1: one digit -/

lemma zero (h : Tosses P X t) : P.real (X 0 ⁻¹' {false}) = 1 - t := by
  have := (law P (h.measurable 0)).total
  rw [Fintype.sum_bool] at this
  change P.real (X 0 ⁻¹' {true}) + P.real (X 0 ⁻¹' {false}) = 1 at this
  rw [h.one] at this; linarith

lemma entropy_digit (h : Tosses P X t) (j : ℕ) :
    entropy P (digit X j) = info t * t + info (1 - t) * (1 - t) := by
  rw [digit, entropy_letter h.toLetters, entropy, Fintype.sum_bool, h.one, zero h]

lemma one_bit : info (1 / 2) = 1 := by
  simpa [cost] using bits 1

/-! ## Step 2: the rows of a fair coin -/

/-- All `2 ^ m` rows of tosses have the same chance. -/
lemma fair_row (h : Tosses P X (1 / 2)) (m : ℕ) (x : Fin m → Bool) :
    P.real (row X m ⁻¹' {x}) = cost m := by
  have c (i : ℕ) (b : Bool) : P.real (X i ⁻¹' {b}) = 2⁻¹ := by
    have : P.real (X i ⁻¹' {b}) = P.real (X 0 ⁻¹' {b}) :=
      congrArg ENNReal.toReal ((h.same i).measure_mem_eq (measurableSet_singleton b))
    rw [this]
    cases b
    · rw [zero h]; norm_num
    · rw [h.one]; norm_num
  rw [chance_row h.toLetters]
  simp [c, cost]

lemma cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

lemma fair_digits (h : Tosses P X (1 / 2)) (m : ℕ) (y : Occurring P (digit X) (3 * m)) :
    P.real (row (digit X) (3 * m) ⁻¹' {y.1}) = cost m := by
  rw [← triple_thin y, chance_triple, fair_row h]

lemma number (h : Tosses P X (1 / 2)) (m : ℕ) :
    Fintype.card (Occurring P (digit X) (3 * m)) = 2 ^ m := by
  rw [← Fintype.card_congr (rows P X m), Fintype.card_subtype,
    filter_true_of_mem fun x _ => by rw [fair_row h]; exact cost_pos m]
  simp

/-- The chances of the rows of digits that occur. -/
def chances (h : Letters P X) (m : ℕ) : Law (Occurring P (digit X) (3 * m)) where
  w y := P.real (row (digit X) (3 * m) ⁻¹' {y.1})
  pos _ := measureReal_nonneg
  total := by
    have := sum_occurring (P := P) (X := digit X) (3 * m) fun _ => 1
    simp only [one_mul] at this
    exact this.trans (law P (Measurable.of_eval fun j : Fin (3 * m) =>
      h.measurable (j.val / 3) : Measurable (row (digit X) (3 * m)))).total

/-- The mean of a constant over the rows that occur. -/
lemma mean_const (h : Letters P X) (m : ℕ) (c : ℝ) :
    ∑ y : Occurring P (digit X) (3 * m), c * P.real (row (digit X) (3 * m) ⁻¹' {y.1}) = c := by
  rw [← mul_sum]
  exact (congrArg (c * ·) (chances h m).total).trans (mul_one c)

lemma entropy_fair (h : Tosses P X (1 / 2)) (m : ℕ) :
    entropy P (row (digit X) (3 * m)) = m := by
  rw [entropy, ← sum_occurring (P := P) (X := digit X) (3 * m) fun y =>
    info (P.real (row (digit X) (3 * m) ⁻¹' {y})), ← mean_const h.toLetters m m]
  exact sum_congr rfl fun y _ => by simp only [fair_digits h, bits]

/-- The code that writes each toss once. -/
def once (m : ℕ) (y : Occurring P (digit X) (3 * m)) : Word := List.ofFn (thin y.1)

omit [IsProbabilityMeasure P] in
lemma once_code (m : ℕ) : code univ (fun _ => m) (once (P := P) (X := X) m) := by
  refine ⟨fun y _ => by simp [once], fun y _ z _ h => ?_⟩
  have e := List.ofFn_injective (h.eq_of_length (by simp [once]))
  exact Subtype.ext (by rw [← triple_thin y, ← triple_thin z, e])

/-- The entropy `m` is a lower bound, and the code `once` attains it. -/
lemma least_fair (h : Tosses P X (1 / 2)) (m : ℕ) :
    IsLeast (averages P (digit X) (3 * m)) m := by
  refine ⟨⟨_, once m, once_code m, (mean_const h.toLetters m m).symm⟩, ?_⟩
  rintro _ ⟨l, w, c, rfl⟩
  have low := (coding (chances h.toLetters m) fun y => y.2).1 l w c
  have e : E (chances h.toLetters m) (fun y => info ((chances h.toLetters m).w y)) = m := by
    rw [← entropy_fair h m]
    exact sum_occurring (3 * m) fun y => info (P.real (row (digit X) (3 * m) ⁻¹' {y}))
  rw [e] at low
  exact low

/-! ## Step 3: the loaded coin -/

omit [IsProbabilityMeasure P] in
/-- The first two digits are equal, so the digits are not independent. -/
lemma dependent (h : Tosses P X t) (h0 : 0 < t) (h1 : t < 1) : ¬ iIndepFun (digit X) P := by
  intro i
  have k := (i.indepFun (show (0 : ℕ) ≠ 1 by norm_num)).measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton _) (measurableSet_singleton _)
  change P (X 0 ⁻¹' {true} ∩ X 0 ⁻¹' {true}) = P (X 0 ⁻¹' {true}) * P (X 0 ⁻¹' {true}) at k
  have r := congrArg ENNReal.toReal k
  rw [Set.inter_self, ENNReal.toReal_mul] at r
  change P.real _ = P.real _ * P.real _ at r
  rw [h.one] at r
  nlinarith

/-- Such tosses exist, for every chance `t`. -/
theorem tosses_exist (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P), Tosses P (fun i ω => ω i) t := by
  let μ : Measure Bool := ENNReal.ofReal t • Measure.dirac true +
    ENNReal.ofReal (1 - t) • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by
    simp [μ, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]⟩
  have mp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  refine ⟨Measure.infinitePi fun _ => μ, inferInstance,
    { measurable := measurable_pi_apply
      indep := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) fun _ => measurable_id
      same := fun i => ⟨(mp i).aemeasurable, (mp 0).aemeasurable, (mp i).map_eq.trans (mp 0).map_eq.symm⟩
      one := ?_ }⟩
  rw [measureReal_def]
  refine (congrArg ENNReal.toReal ((mp 0).measure_preimage
    (measurableSet_singleton true).nullMeasurableSet)).trans ?_
  simp [μ, h0]

/-- x.prob.entropy.written-three-times.solution.
(a) For a fair coin each digit has the entropy `1`.
(b) For a fair coin `2 ^ m` rows of `3 m` digits occur, all with the chance `2⁻ᵐ`; the entropy of the
row is `m`; the code that writes each toss once is a prefix code; and `m` is the least average length,
which is a third of a bit for each digit.
(c) If `1` has the chance `1 / 10`, let `H` be the entropy of one toss, about `0.469`. A least average
length `L m` exists, `m H ≤ L m < m H + 1`, and `L m / (3 m)` tends to `H / 3`, about `0.156`. Each
digit has the entropy `H`, which is more than `H / 3`, but the digits are not independent. -/
theorem three_times :
    (Tosses P X (1 / 2) →
      (∀ j, entropy P (digit X j) = 1) ∧
      ∀ m : ℕ, Fintype.card (Occurring P (digit X) (3 * m)) = 2 ^ m ∧
        (∀ y : Occurring P (digit X) (3 * m),
          P.real (row (digit X) (3 * m) ⁻¹' {y.1}) = ((2 : ℝ) ^ m)⁻¹) ∧
        entropy P (row (digit X) (3 * m)) = m ∧
        code univ (fun _ => m) (once (P := P) (X := X) m) ∧
        IsLeast (averages P (digit X) (3 * m)) m ∧
        (1 ≤ m → (m : ℝ) / (3 * m : ℕ) = 1 / 3)) ∧
    (Tosses P X (1 / 10) →
      |entropy P (X 0) - 0.469| < 0.0005 ∧ |entropy P (X 0) / 3 - 0.156| < 0.0005 ∧
      (∀ m, 1 ≤ m → ∃ a, IsLeast (averages P (digit X) (3 * m)) a) ∧
      (∀ L : ℕ → ℝ, (∀ m, 1 ≤ m → IsLeast (averages P (digit X) (3 * m)) (L m)) →
        (∀ m : ℕ, 1 ≤ m → m * entropy P (X 0) ≤ L m ∧ L m < m * entropy P (X 0) + 1) ∧
        Tendsto (fun m : ℕ => L m / (3 * m : ℕ)) atTop (𝓝 (entropy P (X 0) / 3))) ∧
      (∀ j, entropy P (digit X j) = entropy P (X 0)) ∧
      entropy P (X 0) / 3 < entropy P (X 0) ∧
      ¬ iIndepFun (digit X) P) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun m => ⟨number h m, fair_digits h m, entropy_fair h m, once_code m,
      least_fair h m, fun hm => ?_⟩⟩
    · rw [entropy_digit h, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_bit]; norm_num
    · have : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
  · intro h
    have d : |entropy P (X 0) - 0.469| < 0.0005 := by
      have := NineTenths.decimal
      rw [show entropy P (X 0) = _ from entropy_digit h 0,
        show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num]
      exact this
    have d' := abs_lt.mp d
    obtain ⟨ex, bl⟩ := blocks h.toLetters
    refine ⟨d, by rw [abs_lt]; constructor <;> linarith [d'.1, d'.2], fun m hm => ?_,
      fun L hL => ?_, fun j => entropy_letter h.toLetters _, by linarith [d'.1],
      dependent h (by norm_num) (by norm_num)⟩
    · rw [averages_digit]; exact ex m hm
    · obtain ⟨b, -, lim⟩ := bl L fun m hm => by rw [← averages_digit]; exact hL m hm
      refine ⟨b, (lim.div_const 3).congr fun m => ?_⟩
      push_cast; rw [div_div, mul_comm]

end Arche.Lessons.Next.N12Entropy.ThreeTimes
