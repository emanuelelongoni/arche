import Arche.Lessons.Next.N12Walks.AtHome
import Arche.Lessons.Next.N12Walks.Visits
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Several coins that are level at the same moment

`X (n, i)` is the toss of the `i`-th of `d` coins in the round `n`. All tosses are independent and
fair, on any probability space.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Diagonal
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Shared (a)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {X : ℕ × Fin d → Ω → Bool}

/-- The vector of the leads of the `d` coins after `n` rounds. `Shared.pos` adds `1` for heads and
`-1` for tails. -/
def place (X : ℕ × Fin d → Ω → Bool) (n : ℕ) (ω : Ω) : Fin d → ℤ :=
  fun i => Shared.pos (fun k => X (k, i) ω) n

/-! ## Rounds and coins -/

/-- If all entries of a table are independent, then its rows are independent. -/
lemma rows {ι κ E : Type*} [MeasurableSpace E] {Y : ι × κ → Ω → E} (m : ∀ p, Measurable (Y p))
    (h : iIndepFun Y P) : iIndepFun (fun i ω (j : κ) => Y (i, j) ω) P := by
  have := h.isProbabilityMeasure
  have (p : ι × κ) : IsProbabilityMeasure (P.map (Y p)) :=
    (Measure.isProbabilityMeasure_map_iff (m p).aemeasurable).2 this
  have row (i : ι) : P.map (fun ω (j : κ) => Y (i, j) ω) =
      Measure.infinitePi fun j => P.map (Y (i, j)) :=
    (h.precomp (g := fun j : κ => (i, j)) fun _ _ e => (Prod.ext_iff.1 e).2).map_fun_eq_infinitePi_map
      fun j => m (i, j)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => .of_eval fun j => m (i, j)]
  simp_rw [row]
  rw [← Measure.infinitePi_map_curry fun i j => P.map (Y (i, j)),
    ← h.map_fun_eq_infinitePi_map m,
    Measure.map_map (MeasurableEquiv.curry ι κ E).measurable (.of_eval m)]
  rfl

/-- One coin of the `d` coins. -/
lemma coin (h : FairTosses P X) (i : Fin d) : FairTosses P fun k => X (k, i) where
  meas _ := h.meas _
  indep := h.indep.precomp fun _ _ e => (Prod.ext_iff.1 e).1
  heads _ := h.heads _

/-! ## Step 1 -/

/-- Part (a): the coins are independent, and each is level with the chance `a_n`. -/
theorem level [IsProbabilityMeasure P] (h : FairTosses P X) (n : ℕ) :
    P.real {ω | place X (2 * n) ω = 0} = a n ^ d := by
  have ind := rows (Y := fun p : Fin d × ℕ => X (p.2, p.1)) (fun p => h.meas _)
    (h.indep.precomp (g := Prod.swap) Prod.swap_injective)
  have m : Measurable fun x : ℕ → Bool => Shared.pos x (2 * n) :=
    Finset.measurable_sum _ fun k _ =>
      (measurable_of_finite fun b : Bool => if b then (1 : ℤ) else -1).comp (measurable_pi_apply k)
  have e : {ω | place X (2 * n) ω = 0} =
      ⋂ i ∈ (Finset.univ : Finset (Fin d)), {ω | Shared.pos (fun k => X (k, i) ω) (2 * n) = 0} := by
    ext ω; simp [place, funext_iff]
  have k := (ind.comp (fun _ x => Shared.pos x (2 * n)) fun _ => m).meas_biInter
    (S := Finset.univ) (s := fun i => {ω | Shared.pos (fun k => X (k, i) ω) (2 * n) = 0})
    fun i _ => ⟨{0}, measurableSet_singleton _, rfl⟩
  rw [e, measureReal_def, k, ENNReal.toReal_prod]
  have one (i : Fin d) : (P {ω | Shared.pos (fun k => X (k, i) ω) (2 * n) = 0}).toReal = a n :=
    Shared.home (coin h i) n
  simp [one]

omit [MeasurableSpace Ω] in
/-- After an odd number of rounds no coin is level. -/
lemma odd_round (hd : 1 ≤ d) (n : ℕ) (ω : Ω) : place X (2 * n + 1) ω ≠ 0 := by
  intro e
  have := Shared.even_of_home (congrFun e ⟨0, hd⟩)
  rw [Nat.even_iff] at this; omega

/-! ## The vector is a walk on a group -/

/-- The group `ℤ^d`, written with multiplication as in the file `Visits`. -/
def Lattice (d : ℕ) : Type := Multiplicative (Fin d → ℤ)

instance : CommGroup (Lattice d) := inferInstanceAs (CommGroup (Multiplicative (Fin d → ℤ)))
instance : Countable (Lattice d) := inferInstanceAs (Countable (Fin d → ℤ))
instance : MeasurableSpace (Lattice d) := ⊤
instance : MeasurableSingletonClass (Lattice d) := ⟨fun _ => trivial⟩

/-- The step that belongs to the results of one round. -/
def toStep (x : Fin d → Bool) : Lattice d :=
  Multiplicative.ofAdd fun i => if x i then 1 else -1

/-- The step in the round `n`. -/
def step (X : ℕ × Fin d → Ω → Bool) (n : ℕ) (ω : Ω) : Lattice d := toStep fun i => X (n, i) ω

omit [MeasurableSpace Ω] in
lemma walk_eq (n : ℕ) (ω : Ω) :
    Visits.pos (fun k => step X k ω) n = Multiplicative.ofAdd (place X n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Visits.pos, ih]
    have : place X (n + 1) ω = place X n ω + fun i => if X (n, i) ω then 1 else -1 :=
      funext fun i => Shared.pos_succ _ _
    rw [this]; rfl

omit [MeasurableSpace Ω] in
lemma walk_home (n : ℕ) (ω : Ω) : Visits.pos (fun k => step X k ω) n = 1 ↔ place X n ω = 0 := by
  rw [walk_eq]; exact Iff.rfl

/-- The rounds are independent and have the same law. -/
lemma steps (h : FairTosses P X) : Visits.Steps P (step X) := by
  have m : Measurable (toStep (d := d)) := measurable_of_finite _
  refine ⟨fun n => m.comp (.of_eval fun i => h.meas (n, i)),
    (rows h.meas h.indep).comp (fun _ => toStep) fun _ => m, fun n => ?_⟩
  have := h.indep.isProbabilityMeasure
  have one (p q : ℕ × Fin d) : IdentDistrib (X p) (X q) P P := by
    refine ⟨(h.meas p).aemeasurable, (h.meas q).aemeasurable, ?_⟩
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (h.meas p) (measurableSet_singleton b),
      Measure.map_apply (h.meas q) (measurableSet_singleton b)]
    refine (measureReal_eq_measureReal_iff).1 ?_
    cases b
    · exact (N12Averages.Lead.tail p h).trans (N12Averages.Lead.tail q h).symm
    · exact (h.heads p).trans (h.heads q).symm
  have row (n : ℕ) := h.indep.precomp (g := fun i : Fin d => (n, i)) fun _ _ e => (Prod.ext_iff.1 e).2
  exact (IdentDistrib.pi (fun i => one (n, i) (0, i)) (row n) (row 0)).comp m

/-- The sum of the chances to be level is the sum of the `a_n ^ d`. -/
lemma sum_home [IsProbabilityMeasure P] (h : FairTosses P X) (hd : 1 ≤ d) :
    ∑' n, Visits.u P (step X) n = ∑' n, ENNReal.ofReal (a n ^ d) := by
  have inj : Function.Injective fun n : ℕ => 2 * n := fun _ _ e => by simpa using e
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [← level h, ofReal_measureReal, Visits.u]
    simp only [walk_home]
  · intro n hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨m, rfl⟩
    · refine absurd ?_ hn
      simp [Visits.u, walk_home, odd_round hd]

/-! ## Step 2: one and two coins -/

/-- `a_n² ≥ 1 / (4 n)`, because `n a_n²` grows. -/
lemma sq_ge {n : ℕ} (hn : 1 ≤ n) : 1 / (4 * n : ℝ) ≤ a n ^ 2 := by
  have k := AtHome.up.monotone hn
  have one : a 1 = 1 / 2 := by have := AtHome.a_succ 0; norm_num at this; linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [one] at k
  rw [div_le_iff₀ (by positivity)]
  push_cast at k
  linarith

lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  have k := AtHome.down.antitone (Nat.zero_le n)
  have n0 : (0 : ℝ) ≤ n := by positivity
  simp only [AtHome.a_zero] at k
  push_cast at k
  nlinarith [sq_nonneg (a n)]

/-- The sum of the `a_n ^ d` is infinite for `d ≤ 2`. -/
lemma sum_infinite (hd : d ≤ 2) : ∑' n, ENNReal.ofReal (a n ^ d) = ∞ := by
  by_contra fin
  have s : Summable fun n => a n ^ d := by
    refine (ENNReal.summable_toReal fin).congr fun n => ?_
    exact ENNReal.toReal_ofReal (pow_nonneg (AtHome.a_pos n).le _)
  have harmonic : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (((summable_nat_add_iff 1).2 s).mul_left 4)
    have k := sq_ge (Nat.le_add_left 1 n)
    have l := pow_le_pow_of_le_one (AtHome.a_pos (n + 1)).le (a_le_one (n + 1)) hd
    calc 1 / ((n + 1 : ℕ) : ℝ) = 4 * (1 / (4 * ((n + 1 : ℕ) : ℝ))) := by field_simp
      _ ≤ 4 * a (n + 1) ^ d := by linarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 harmonic)

/-! ## Step 3: three coins -/

/-- `(2x+1)^{-3/2}`, written with a root. -/
def g (x : ℝ) : ℝ := 1 / ((2 * x + 1) * √(2 * x + 1))

lemma g_anti : AntitoneOn g (Ici 0) := by
  intro x hx y hy xy
  have x0 : (0 : ℝ) ≤ x := hx
  have := Real.sqrt_le_sqrt (show 2 * x + 1 ≤ 2 * y + 1 by linarith)
  have : (0 : ℝ) ≤ 2 * y + 1 := by linarith
  unfold g
  gcongr

/-- `a_n ≤ (2n+1)^{-1/2}`, because `(n + 1/2) a_n²` shrinks and is `1/2` at the start. So
`a_n³ ≤ (2n+1)^{-3/2}`. -/
lemma cube_le (n : ℕ) : a n ^ 3 ≤ g n := by
  have k := AtHome.down.antitone (Nat.zero_le n)
  simp only [AtHome.a_zero] at k
  push_cast at k
  have p := AtHome.a_pos n
  have r : a n * √(2 * n + 1) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  rw [g, le_div_iff₀ (by positivity)]
  calc a n ^ 3 * ((2 * n + 1) * √(2 * n + 1)) = (a n ^ 2 * (2 * n + 1)) * (a n * √(2 * n + 1)) := by
        ring
    _ ≤ 1 * 1 := mul_le_mul (by linarith) r (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- `∫_2^b (2x+1)^{-3/2} dx = 1/√5 - 1/√(2b+1)`. -/
lemma integral_g (b : ℝ) (hb : 2 ≤ b) : ∫ x in (2 : ℝ)..b, g x = 1 / √5 - 1 / √(2 * b + 1) := by
  have der (x : ℝ) (hx : x ∈ uIcc 2 b) : HasDerivAt (fun x => -(1 / √(2 * x + 1))) (g x) x := by
    rw [uIcc_of_le hb] at hx
    have p : 0 < 2 * x + 1 := by linarith [hx.1]
    have k := (((((hasDerivAt_id x).const_mul 2).add_const 1).sqrt p.ne').inv
      (Real.sqrt_pos.2 p).ne').neg
    simp only [id, one_div] at k ⊢
    convert k using 1
    rw [g, Real.sq_sqrt p.le]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der]
  · norm_num; ring
  · refine AntitoneOn.intervalIntegrable (g_anti.mono fun x hx => ?_)
    rw [uIcc_of_le hb] at hx
    exact (zero_le_two (α := ℝ)).trans hx.1

/-- Every partial sum of the cubes is below `1 + 1/8 + 27/512 + 1/√5`. -/
lemma partial_le (N : ℕ) :
    ∑ n ∈ Finset.range N, a n ^ 3 ≤ 1 + 1 / 8 + 27 / 512 + 1 / √5 := by
  have a1 : a 1 = 1 / 2 := by have := AtHome.a_succ 0; norm_num at this; linarith
  have a2 : a 2 = 3 / 8 := by have := AtHome.a_succ 1; rw [a1] at this; norm_num at this; linarith
  have tail : ∑ n ∈ Finset.range N, a (n + 3) ^ 3 ≤ 1 / √5 := by
    have k := AntitoneOn.sum_le_integral (x₀ := 2) (a := N) (f := g)
      (g_anti.mono fun x hx => (zero_le_two (α := ℝ)).trans hx.1)
    rw [integral_g _ (by simp)] at k
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (k.trans (sub_le_self _ (by positivity)))
    refine (cube_le (n + 3)).trans (le_of_eq (congrArg g ?_))
    push_cast; ring
  calc ∑ n ∈ Finset.range N, a n ^ 3 ≤ ∑ n ∈ Finset.range (N + 3), a n ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (by simp)
          fun n _ _ => pow_nonneg (AtHome.a_pos n).le _
    _ = ∑ n ∈ Finset.range N, a (n + 3) ^ 3 + (1 + 1 / 8 + 27 / 512) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [zero_add, AtHome.a_zero, Nat.reduceAdd, a1, a2]; norm_num; ring
    _ ≤ _ := by linarith

lemma numbers : 1 + 1 / 8 + 27 / 512 + 1 / √5 < (13 / 8 : ℝ) := by
  have : 1 / √5 < (0.44722 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have : (2.23606 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith
  norm_num at this ⊢; linarith

/-- The sum of the cubes is less than `13/8`. -/
lemma sum_cubes : ∑' n, ENNReal.ofReal (a n ^ 3) < ENNReal.ofReal (13 / 8) := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 numbers)
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => pow_nonneg (AtHome.a_pos n).le _]
  exact ENNReal.ofReal_le_ofReal (partial_le N)

/-- `prob.walks.diagonal.proof`. `F` is the chance that all coins are level at some time `n ≥ 1`. -/
theorem diagonal [IsProbabilityMeasure P] (hd : 1 ≤ d) (h : FairTosses P X) :
    (∀ n, P.real {ω | place X (2 * n) ω = 0} = a n ^ d) ∧
    ((P.real {ω | ∃ n, 1 ≤ n ∧ place X n ω = 0} = 1 ↔ d ≤ 2) ∧
      (d ≤ 2 → ∀ᵐ ω ∂P, {n | 1 ≤ n ∧ place X n ω = 0}.Infinite) ∧
      (3 ≤ d → ∀ᵐ ω ∂P, {n | 1 ≤ n ∧ place X n ω = 0}.Finite)) ∧
    (d = 3 → P.real {ω | ∃ n, 1 ≤ n ∧ place X n ω = 0} < 2 / 5) := by
  obtain ⟨-, ⟨-, -, inf, fin⟩, -, geo, sum⟩ := Visits.visits (steps h)
  have total : (1 - Visits.F P (step X))⁻¹ = ∑' n, ENNReal.ofReal (a n ^ d) := by
    rw [← sum, ← geo, sum_home h hd]
  have eF : Visits.F P (step X) = P {ω | ∃ n, 1 ≤ n ∧ place X n ω = 0} := by
    simp only [Visits.F, Visits.IsReturn, walk_home]
  simp only [Visits.IsReturn, walk_home] at inf fin
  have le : Visits.F P (step X) ≤ 1 := prob_le_one
  -- Step 2
  have two (d2 : d ≤ 2) : Visits.F P (step X) = 1 := by
    rw [sum_infinite d2, ENNReal.inv_eq_top, tsub_eq_zero_iff_le] at total
    exact le_antisymm le total
  -- Step 4
  have more (d3 : 3 ≤ d) : Visits.F P (step X) < 1 := by
    refine lt_of_le_of_ne le fun e => ?_
    rw [e, tsub_self, ENNReal.inv_zero] at total
    refine absurd total.symm (ne_of_lt (lt_of_le_of_lt ?_ (sum_cubes.trans ENNReal.ofReal_lt_top)))
    exact tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one (AtHome.a_pos n).le (a_le_one n) d3)
  refine ⟨level h, ⟨⟨fun e => ?_, fun d2 => ?_⟩, fun d2 => inf (two d2), fun d3 => fin (more d3)⟩, ?_⟩
  · by_contra c
    have := more (by omega)
    rw [eF, ← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top] at this
    exact absurd e (ne_of_lt (by simpa [measureReal_def] using this))
  · rw [measureReal_def, ← eF, two d2, ENNReal.toReal_one]
  · -- Step 3: `1 / (1 - F) < 13/8`, so `F < 5/13`
    rintro rfl
    have l := sum_cubes
    rw [← total, eF, ← ofReal_measureReal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ measureReal_nonneg] at l
    set q := P.real {ω | ∃ n, 1 ≤ n ∧ place X n ω = 0} with hq
    have pos : 0 < 1 - q := by
      by_contra c
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 c), ENNReal.inv_zero] at l
      exact absurd l (not_lt.2 le_top)
    rw [← ENNReal.ofReal_inv_of_pos pos, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      inv_lt_comm₀ pos (by norm_num)] at l
    norm_num at l; linarith

end Arche.Lessons.Next.N12Walks.Diagonal
