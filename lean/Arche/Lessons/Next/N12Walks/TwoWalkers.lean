import Arche.Lessons.Next.N12Walks.Walkers
import Arche.Lessons.FiniteChance.Polya

/-!
# How many walkers meet again and again?

The walkers have a common start `o`. The step number `n` of the walker `i` is made from the entry
`(n, i)` of a table of independent random elements on any probability space.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.TwoWalkers
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Arche.Lessons.FiniteChance
open Shared (a)
open Walkers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

instance : Countable (Multiplicative (ℤ × ℤ)) := inferInstanceAs (Countable (ℤ × ℤ))
instance : MeasurableSingletonClass (Multiplicative ℤ) := ⟨fun x => measurableSet_singleton x.toAdd⟩
instance : MeasurableSingletonClass (Multiplicative (ℤ × ℤ)) :=
  ⟨fun x => measurableSet_singleton x.toAdd⟩

/-! ## Step 1: the square grid -/

/-- The four neighbours of the origin. -/
def around : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The variables `S p` are independent steps in the square grid, each to one of the four
neighbours with the same chance. -/
structure GridSteps {ι : Type*} (P : Measure Ω) (S : ι → Ω → ℤ × ℤ) : Prop where
  meas : ∀ p, Measurable (S p)
  indep : iIndepFun S P
  law : ∀ p, ∀ v ∈ around, P.real {ω | S p ω = v} = 1 / 4

/-- The place of the walker `i` in the grid after `n` steps. -/
def gridPlace {ι : Type*} (o : ℤ × ℤ) (S : ℕ × ι → Ω → ℤ × ℤ) (i : ι) (n : ℕ) (ω : Ω) : ℤ × ℤ :=
  o + ∑ k ∈ Finset.range n, S (k, i) ω

/-- The steps, written with multiplication. -/
def gstep {ι : Type*} (S : ι → Ω → ℤ × ℤ) (p : ι) (ω : Ω) : Multiplicative (ℤ × ℤ) :=
  Multiplicative.ofAdd (S p ω)

/-- The full law of a step: nothing is left for the other points. -/
lemma point {ι : Type*} {S : ι → Ω → ℤ × ℤ} (h : GridSteps P S) (p : ι) (v : ℤ × ℤ) :
    P {ω | S p ω = v} = if v ∈ around then ENNReal.ofReal (1 / 4) else 0 := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  split_ifs with c
  · rw [← h.law p v c, ofReal_measureReal]
  have m (v) : MeasurableSet {ω | S p ω = v} := h.meas p (measurableSet_singleton v)
  have all : P.real (⋃ v ∈ around, {ω | S p ω = v}) = 1 := by
    have dis : (around : Set (ℤ × ℤ)).PairwiseDisjoint fun v => {ω | S p ω = v} :=
      fun x _ y _ xy => disjoint_left.2 fun ω (a : S p ω = x) b => xy (a.symm.trans b)
    rw [measureReal_biUnion_finset dis fun v _ => m v, Finset.sum_congr rfl (h.law p)]
    norm_num [around]
  have none := (prob_compl_eq_zero_iff (μ := P) (Finset.measurableSet_biUnion around fun v _ => m v)).2
    (by rw [← ofReal_measureReal (measure_ne_top _ _), all, ENNReal.ofReal_one])
  refine measure_mono_null (fun ω a => ?_) none
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq] at a ⊢
  exact fun x hx b => c (by rwa [← a, b])

lemma gteam {ι : Type*} {S : ℕ × ι → Ω → ℤ × ℤ} (h : GridSteps P S) : Team P (gstep S) where
  meas p := (measurable_of_countable Multiplicative.ofAdd).comp (h.meas p)
  indep := h.indep.comp (fun _ => Multiplicative.ofAdd) fun _ => measurable_of_countable _
  law p q := IdentDistrib.comp (u := Multiplicative.ofAdd)
    ⟨(h.meas p).aemeasurable, (h.meas q).aemeasurable, Measure.ext_of_singleton fun v => by
      rw [Measure.map_apply (h.meas p) (measurableSet_singleton v),
        Measure.map_apply (h.meas q) (measurableSet_singleton v)]
      exact (point h p v).trans (point h q v).symm⟩ (measurable_of_countable _)

/-- A step and the opposite step have the same chance. -/
lemma gsym {ι : Type*} {S : ℕ × ι → Ω → ℤ × ℤ} (h : GridSteps P S) (p : ℕ × ι) :
    IdentDistrib (gstep S p) (fun ω => (gstep S p ω)⁻¹) P P := by
  have mn : Measurable fun ω => -S p ω := (measurable_of_countable Neg.neg).comp (h.meas p)
  refine IdentDistrib.comp (u := Multiplicative.ofAdd) (f := S p) (g := fun ω => -S p ω)
    ⟨(h.meas p).aemeasurable, mn.aemeasurable, Measure.ext_of_singleton fun v => ?_⟩
    (measurable_of_countable _)
  rw [Measure.map_apply (h.meas p) (measurableSet_singleton v),
    Measure.map_apply mn (measurableSet_singleton v)]
  have e : (fun ω => -S p ω) ⁻¹' {v} = {ω | S p ω = -v} := by
    ext ω; simp [neg_eq_iff_eq_neg]
  rw [e, point h]
  refine (point h p v).trans (if_congr ?_ rfl rfl)
  simp [around, Prod.ext_iff]; omega

omit [MeasurableSpace Ω] in
lemma gplace {ι : Type*} (S : ℕ × ι → Ω → ℤ × ℤ) (i : ι) (n : ℕ) (ω : Ω) :
    place (gstep S) i n ω = Multiplicative.ofAdd (∑ k ∈ Finset.range n, S (k, i) ω) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ofAdd_add, ← ih]; rfl

omit [MeasurableSpace Ω] in
lemma gtogether {ι : Type*} (o : ℤ × ℤ) (S : ℕ × ι → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) :
    Together (gstep S) n ω ↔ ∀ i j, gridPlace o S i n ω = gridPlace o S j n ω := by
  simp only [Together, gplace, gridPlace, add_right_inj, EmbeddingLike.apply_eq_iff_eq]

/-- The chances of one walker are the path averages of the certificate of `prob.finite.polya`. -/
lemma as_polya {ι : Type*} {S : ℕ × ι → Ω → ℤ × ℤ} (h : GridSteps P S) (i : ι) (n : ℕ)
    (x : ℤ × ℤ) : w P (fun k => gstep S (k, i)) n (Multiplicative.ofAdd x) =
      ENNReal.ofReal (Polya.u Polya.plane n x) := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  induction n generalizing x with
  | zero =>
    by_cases c : x = 0
    · subst c; simp [w, Visits.pos, Polya.u]
    · have : ¬ (1 : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd x :=
        fun e => c (congrArg Multiplicative.toAdd e).symm
      simp [w, Visits.pos, Polya.u, c, this]
  | succ n ih =>
    have one (y : ℤ × ℤ) : w P (fun k => gstep S (k, i)) 1 (Multiplicative.ofAdd y) =
        if y ∈ around then ENNReal.ofReal (1 / 4) else 0 := by
      rw [← point h (0, i) y, w]
      simp only [Visits.pos, one_mul, gstep, EmbeddingLike.apply_eq_iff_eq]
    have nn (y) : 0 ≤ Polya.u Polya.plane n y := (Polya.prob _ n y).1
    rw [split (one_walk (gteam h) i), ← Multiplicative.ofAdd.tsum_eq]
    simp only [← ofAdd_neg, ← ofAdd_add, ih, one]
    rw [tsum_eq_sum (s := around) fun y hy => by simp [hy],
      Finset.sum_congr rfl (g := fun y => ENNReal.ofReal (Polya.u Polya.plane n (x + -y) * (1 / 4)))
        fun y hy => by rw [ite_eq_left hy, ← ENNReal.ofReal_mul (nn _)],
      ← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (nn _) (by norm_num)]
    congr 1
    simp [around, Polya.u, Polya.avg, Polya.plane, Polya.line, Fintype.sum_prod_type,
      Prod.ext_iff, Prod.add_def, sub_eq_add_neg]
    ring

/-- After an odd number of steps the walker is not at the start. -/
lemma odd_zero (n : ℕ) (x : ℤ × ℤ) (hx : (n + x.1 + x.2) % 2 = 1) :
    Polya.u Polya.plane n x = 0 := by
  induction n generalizing x with
  | zero =>
    have : x ≠ 0 := by rintro rfl; simp at hx
    simp [Polya.u, this]
  | succ n ih =>
    rw [Polya.u, Polya.avg, Finset.sum_eq_zero, zero_div]
    rintro ⟨i, j⟩ -
    refine ih _ ?_
    push_cast at hx
    cases i <;> cases j <;> simp [Polya.plane, Polya.line] <;> omega

/-- By `prob.finite.polya` the chances to be home have an infinite sum, and only the even times
count. -/
lemma polya_sum : ∑' n, ENNReal.ofReal (Polya.u Polya.plane (2 * n) 0) = ∞ := by
  by_contra fin
  refine (Polya.criterion Polya.plane).1 Polya.recurrentPlane ?_
  have inj : Function.Injective fun n : ℕ => 2 * n := fun _ _ e => by simpa using e
  refine (inj.summable_iff fun n hn => odd_zero n 0 ?_).1
    ((ENNReal.summable_toReal fin).congr fun n => ENNReal.toReal_ofReal (Polya.prob _ _ _).1)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact absurd ⟨m, rfl⟩ hn
  · simp

/-- Part (a), the equal chances. -/
lemma grid_chance {S : ℕ × Fin 2 → Ω → ℤ × ℤ} (h : GridSteps P S) (i : Fin 2) (n : ℕ) :
    P {ω | Together (gstep S) n ω} = w P (fun k => gstep S (k, i)) (2 * n) 1 := by
  rw [together (gteam h) i, Fintype.card_fin,
    squares (one_walk (gteam h) i) fun k => gsym h (k, i)]

/-! ## Walkers on the line -/

/-- The place of the walker `i` on the line after `n` steps: heads is a step `1`, tails `-1`. -/
def linePlace {ι : Type*} (o : ℤ) (X : ℕ × ι → Ω → Bool) (i : ι) (n : ℕ) (ω : Ω) : ℤ :=
  o + Shared.pos (fun k => X (k, i) ω) n

/-- The step that belongs to a toss. -/
def toss (b : Bool) : Multiplicative ℤ := Multiplicative.ofAdd (if b then 1 else -1)

/-- The steps, written with multiplication. -/
def lstep {ι : Type*} (X : ι → Ω → Bool) (p : ι) (ω : Ω) : Multiplicative ℤ := toss (X p ω)

lemma toss_not (b : Bool) : (toss b)⁻¹ = toss !b := by cases b <;> rfl

lemma fair_same {Y Z : Ω → Bool} (hY : Measurable Y) (hZ : Measurable Z)
    (e : ∀ b, P.real {ω | Y ω = b} = P.real {ω | Z ω = b}) [IsProbabilityMeasure P] :
    IdentDistrib Y Z P P := by
  refine ⟨hY.aemeasurable, hZ.aemeasurable, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply hY (measurableSet_singleton b), Measure.map_apply hZ (measurableSet_singleton b)]
  exact (measureReal_eq_measureReal_iff).1 (e b)

lemma half {ι : Type*} {X : ι → Ω → Bool} (h : FairTosses P X) [IsProbabilityMeasure P] (p : ι)
    (b : Bool) : P.real {ω | X p ω = b} = 1 / 2 := by
  cases b
  · exact N12Averages.Lead.tail p h
  · exact h.heads p

variable [IsProbabilityMeasure P]

lemma lteam {ι : Type*} {X : ℕ × ι → Ω → Bool} (h : FairTosses P X) : Team P (lstep X) where
  meas p := (measurable_of_finite toss).comp (h.meas p)
  indep := h.indep.comp (fun _ => toss) fun _ => measurable_of_finite _
  law p q := (fair_same (h.meas p) (h.meas q) fun b => (half h p b).trans (half h q b).symm).comp
    (measurable_of_finite toss)

lemma lsym {ι : Type*} {X : ℕ × ι → Ω → Bool} (h : FairTosses P X) (p : ℕ × ι) :
    IdentDistrib (lstep X p) (fun ω => (lstep X p ω)⁻¹) P P := by
  have k := (fair_same (h.meas p) ((measurable_of_finite Bool.not).comp (h.meas p)) fun b => by
    rw [half h]
    simpa using (half h p (!b)).symm).comp (measurable_of_finite toss)
  refine (show (fun ω => (lstep X p ω)⁻¹) = toss ∘ (Bool.not ∘ X p) from funext fun ω => toss_not _) ▸ k

omit [MeasurableSpace Ω] in
lemma lplace {ι : Type*} (X : ℕ × ι → Ω → Bool) (i : ι) (n : ℕ) (ω : Ω) :
    place (lstep X) i n ω = Multiplicative.ofAdd (Shared.pos (fun k => X (k, i) ω) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Shared.pos_succ, ofAdd_add, ← ih]; rfl

omit [MeasurableSpace Ω] in
lemma ltogether {ι : Type*} (o : ℤ) (X : ℕ × ι → Ω → Bool) (n : ℕ) (ω : Ω) :
    Together (lstep X) n ω ↔ ∀ i j, linePlace o X i n ω = linePlace o X j n ω := by
  simp only [Together, lplace, linePlace, add_right_inj, EmbeddingLike.apply_eq_iff_eq]

omit [IsProbabilityMeasure P] in
lemma lw {ι : Type*} (X : ℕ × ι → Ω → Bool) (i : ι) (n : ℕ) (x : ℤ) :
    w P (fun k => lstep X (k, i)) n (Multiplicative.ofAdd x) =
      P {ω | Shared.pos (fun k => X (k, i) ω) n = x} := by
  have (ω : Ω) := lplace X i n ω
  simp only [place] at this
  simp only [w, this, EmbeddingLike.apply_eq_iff_eq]

omit [IsProbabilityMeasure P] in
lemma fair_one {ι : Type*} {X : ℕ × ι → Ω → Bool} (h : FairTosses P X) (i : ι) :
    FairTosses P fun k => X (k, i) :=
  ⟨fun _ => h.meas _, h.indep.precomp fun _ _ e => (Prod.ext_iff.1 e).1, fun _ => h.heads _⟩

/-! ## Step 3: two and three walkers -/

/-- `∑_x w_n(x)² = a_n`. -/
lemma line_squares {ι : Type*} {X : ℕ × ι → Ω → Bool} (h : FairTosses P X) (i : ι) (n : ℕ) :
    ∑' x, w P (fun k => lstep X (k, i)) n x ^ 2 = ENNReal.ofReal (a n) := by
  rw [squares (one_walk (lteam h) i) fun k => lsym h (k, i), ← ofAdd_zero, lw,
    ← Shared.home (fair_one h i) n, ofReal_measureReal]

/-- The inequality of Cauchy and Schwarz for the numbers `f^{3/2}` and `f^{1/2}`, first for finite
sums: if `f` has the sum `1`, then `(∑ f²)² ≤ ∑ f³`. -/
lemma cubes {ι : Type*} {f : ι → ℝ≥0∞} (one : ∑' x, f x = 1) :
    (∑' x, f x ^ 2) ^ 2 ≤ ∑' x, f x ^ 3 := by
  have top (x) : f x ≠ ∞ :=
    ne_top_of_le_ne_top (one ▸ ENNReal.one_ne_top) (le_tsum f x)
  have fin (s : Finset ι) : (∑ x ∈ s, f x ^ 2) ^ 2 ≤ ∑' x, f x ^ 3 := by
    have cs : (∑ x ∈ s, f x ^ 2) ^ 2 ≤ (∑ x ∈ s, f x ^ 3) * ∑ x ∈ s, f x := by
      clear one
      lift f to ι → ℝ≥0 using top
      beta_reduce
      have k := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => NNReal.sqrt (f x) ^ 3)
        fun x => NNReal.sqrt (f x)
      have e1 (x) : NNReal.sqrt (f x) ^ 3 * NNReal.sqrt (f x) = f x ^ 2 := by
        rw [← pow_succ, show 3 + 1 = 2 * 2 by rfl, pow_mul, NNReal.sq_sqrt]
      have e2 (x) : (NNReal.sqrt (f x) ^ 3) ^ 2 = f x ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul, NNReal.sq_sqrt]
      simp only [e1, e2, NNReal.sq_sqrt] at k
      exact_mod_cast k
    calc _ ≤ _ := cs
      _ ≤ (∑' x, f x ^ 3) * 1 := mul_le_mul' (sum_le_tsum s) (one ▸ sum_le_tsum s)
      _ = _ := mul_one _
  exact le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp CompleteLattice.summable.hasSum) fin

variable {m : ℕ} {X : ℕ × Fin (m + 1) → Ω → Bool}

lemma few (h : FairTosses P X) (m2 : 2 ≤ m + 1) (m3 : m + 1 ≤ 3) :
    ∑' n, P {ω | Together (lstep X) n ω} = ∞ := by
  simp only [together (lteam h) 0, Fintype.card_fin]
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · -- the sum of the `a_n`
    simp only [Nat.reduceAdd, line_squares h]
    simpa using Diagonal.sum_infinite (d := 1) (by norm_num)
  · -- the chance is at least `a_n²`
    rw [eq_top_iff, ← Diagonal.sum_infinite (d := 2) le_rfl]
    refine tsum_le_tsum fun n => ?_
    rw [ENNReal.ofReal_pow (AtHome.a_pos n).le, ← line_squares h 0]
    exact cubes (mass (fun k => (lteam h).meas _) n)

/-! ## Step 4: four and more walkers -/

/-- By `prob.averages.lead` no place has a chance above `(n+1)^{-1/2}`. -/
lemma small {ι : Type*} {X : ℕ × ι → Ω → Bool} (h : FairTosses P X) (i : ι) (n : ℕ)
    (x : Multiplicative ℤ) :
    w P (fun k => lstep X (k, i)) n x ≤ ENNReal.ofReal (1 / √(n + 1)) := by
  rw [← ofAdd_toAdd x, lw, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have k := N12Averages.Lead.lead_value (Finset.range n) (fair_one h i) x.toAdd
  rw [Finset.card_range] at k
  simpa only [Shared.pos_lead] using k

/-- `a_n ≤ (2n+1)^{-1/2}`, because `(n + 1/2) a_n²` shrinks and is `1/2` at the start. -/
lemma a_le (n : ℕ) : a n ≤ 1 / √(2 * n + 1) := by
  have k := AtHome.down.antitone (Nat.zero_le n)
  simp only [AtHome.a_zero] at k
  push_cast at k
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- The terms are at most `(n+1)^{-3/2}`. -/
lemma term_le (h : FairTosses P X) (m4 : 4 ≤ m + 1) (n : ℕ) :
    P {ω | Together (lstep X) n ω} ≤ ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  set W := w P (fun k => lstep X (k, 0)) n
  have sq2 : ENNReal.ofReal (1 / √(n + 1)) ^ 2 = ENNReal.ofReal (1 / (n + 1)) := by
    rw [← ENNReal.ofReal_pow (by positivity), div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have le (x) : W x ^ (m + 1) ≤ ENNReal.ofReal (1 / (n + 1)) * W x ^ 2 := by
    calc W x ^ (m + 1) ≤ W x ^ 4 := pow_le_pow_right_of_le_one prob_le_one m4
      _ = W x ^ 2 * W x ^ 2 := by rw [← pow_add]
      _ ≤ _ := by rw [← sq2]; gcongr; exact small h 0 n x
  calc P {ω | Together (lstep X) n ω} = ∑' x, W x ^ (m + 1) := by
        rw [together (lteam h) 0, Fintype.card_fin]
    _ ≤ ∑' x, ENNReal.ofReal (1 / (n + 1)) * W x ^ 2 := tsum_le_tsum le
    _ = ENNReal.ofReal (1 / (n + 1) * a n) := by
        rw [ENNReal.tsum_mul_left, line_squares h, ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have r : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (n + 1) * √(n + 1) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one, ← Real.sqrt_eq_rpow]
          push_cast; rfl
        rw [r, ← one_div_mul_one_div]
        gcongr
        refine (a_le n).trans (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_))
        have : (0 : ℝ) ≤ n := by positivity
        linarith

lemma many (h : FairTosses P X) (m4 : 4 ≤ m + 1) :
    ∑' n, P {ω | Together (lstep X) n ω} < ∞ := by
  have s := (summable_nat_add_iff 1).2
    (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
  refine lt_of_le_of_lt (tsum_le_tsum (term_le h m4)) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) s]
  exact ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure P] in
/-- `x.prob.walks.two-walkers.solution`. The first part is (a), for either of the two walkers as the
one walker. In the second part the first two lines are (b) and the others are (c). -/
theorem two_walkers :
    (∀ S : ℕ × Fin 2 → Ω → ℤ × ℤ, GridSteps P S → ∀ o : ℤ × ℤ,
      (∀ n i, P.real {ω | gridPlace o S 0 n ω = gridPlace o S 1 n ω} =
        P.real {ω | gridPlace o S i (2 * n) ω = o}) ∧
      ∀ᵐ ω ∂P, {n | gridPlace o S 0 n ω = gridPlace o S 1 n ω}.Infinite) ∧
    ∀ (m : ℕ) (_ : 2 ≤ m) (X : ℕ × Fin m → Ω → Bool), FairTosses P X → ∀ o : ℤ,
      ((∑' n, P {ω | ∀ i j, linePlace o X i n ω = linePlace o X j n ω} = ∞ →
          ∀ᵐ ω ∂P, {n | ∀ i j, linePlace o X i n ω = linePlace o X j n ω}.Infinite) ∧
        (∑' n, P {ω | ∀ i j, linePlace o X i n ω = linePlace o X j n ω} < ∞ →
          ∀ᵐ ω ∂P, {n | ∀ i j, linePlace o X i n ω = linePlace o X j n ω}.Finite)) ∧
      ((∀ᵐ ω ∂P, {n | ∀ i j, linePlace o X i n ω = linePlace o X j n ω}.Infinite) ↔ m ≤ 3) ∧
      (4 ≤ m → ∀ᵐ ω ∂P, {n | ∀ i j, linePlace o X i n ω = linePlace o X j n ω}.Finite) := by
  constructor
  · intro S h o
    have e (n : ℕ) (ω : Ω) : gridPlace o S 0 n ω = gridPlace o S 1 n ω ↔ Together (gstep S) n ω := by
      rw [gtogether o]
      simp [Fin.forall_fin_two, eq_comm]
    have home (n : ℕ) (i : Fin 2) : P {ω | gridPlace o S i n ω = o} =
        w P (fun k => gstep S (k, i)) n 1 := by
      have (ω : Ω) := gplace S i n ω
      simp only [place] at this
      simp only [w, this, gridPlace, add_eq_left, ofAdd_eq_one]
    simp only [e, measureReal_def, home]
    refine ⟨fun n i => by rw [grid_chance h i], (criterion (gteam h)).1 ?_⟩
    simp only [grid_chance h 0, ← ofAdd_zero, as_polya h]
    exact polya_sum
  · intro m m2 X h o
    have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [← ltogether o]
    have b := criterion (lteam h)
    have fin (m4 : 4 ≤ m + 1) := b.2 (many h m4)
    refine ⟨b, ⟨fun inf => ?_, fun m3 => b.1 (few h m2 m3)⟩, fin⟩
    by_contra c
    obtain ⟨ω, i, f⟩ := (inf.and (fin (by omega))).exists
    exact i f

end Arche.Lessons.Next.N12Walks.TwoWalkers
