import Arche.Lessons.Processes.Clock

/-!
The queue with one server of `prob.processes.queue`: the number of customers is a chain on
`0, 1, 2, …` read at the times of an independent Poisson process. Here are the definitions, and for
every distribution a model that starts with it.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.QueueModel
open Shared Poisson DiscreteChain RateMatrices Clock
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l m : ℝ≥0} {π : ℕ → ℝ}
  {Y : ℕ → Ω → ℕ} {N : ℝ≥0 → Ω → ℕ}

/-- The transition probabilities of `Y`: from `i` to `i + 1` with the probability `l / (l + m)`, and
otherwise to `i - 1`, or to `0` if `i = 0` (here `0 - 1 = 0`). -/
def chance (l m : ℝ≥0) (i j : ℕ) : ℝ :=
  if j = i + 1 then l / (l + m) else if j = i - 1 then m / (l + m) else 0

/-- The model of the queue: `X_t = Y (N_t)` for the chain `Y` and an independent Poisson process `N`
with the rate `l + m`. -/
structure IsQueue (P : Measure Ω) (l m : ℝ≥0) (Y : ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ) : Prop where
  chain : IsChain P (chance l m) Y
  clock : IsPoisson P (l + m) N
  indep : IndepFun (fun ω n => Y n ω) (fun ω t => N t ω) P

/-- `X_t` has the distribution `π`. -/
def HasLaw (P : Measure Ω) (Y : ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ) (π : ℕ → ℝ) (t : ℝ≥0) : Prop :=
  ∀ k, P {ω | Y (N t ω) ω = k} = ENNReal.ofReal (π k)

/-- A probability distribution `π` on `0, 1, 2, …` is stationary if in every model `X_t` has the
distribution `π` for all `t`, provided that `X_0` has it. -/
def Stationary (l m : ℝ≥0) (π : ℕ → ℝ) : Prop :=
  ((∀ k, 0 ≤ π k) ∧ HasSum π 1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ),
      IsQueue P l m Y N → HasLaw P Y N π 0 → ∀ t, HasLaw P Y N π t

/-- `(π P)_k`. -/
def next (l m : ℝ≥0) (π : ℕ → ℝ) (k : ℕ) : ℝ := ∑' i, π i * chance l m i k

lemma chance_nonneg (i j : ℕ) : 0 ≤ chance l m i j := by
  unfold chance; split_ifs <;> positivity

/-! ### Every distribution can be the first one -/

/-- One step of the queue, by the toss of a coin. -/
def move (i : ℕ) (b : Bool) : ℕ := if b then i + 1 else i - 1

/-- The chain that starts at `z.1` and moves by the tosses `z.2`. -/
def walk (n : ℕ) (z : ℕ × (ℕ → Bool)) : ℕ := n.rec z.1 fun n i => move i (z.2 n)

lemma measurable_walk (n : ℕ) : Measurable (walk n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h : Measurable fun x : ℕ × Bool => move x.1 x.2 := measurable_of_countable _
    exact h.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- The coin. -/
def coin (l m : ℝ≥0) : Measure Bool :=
  ENNReal.ofReal (l / (l + m)) • Measure.dirac true + ENNReal.ofReal (m / (l + m)) • Measure.dirac false

lemma prob_coin (hl : 0 < l) : IsProbabilityMeasure (coin l m) := ⟨by
  have : (l : ℝ) / (l + m) + m / (l + m) = 1 := by
    rw [← add_div, div_self (by positivity)]
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), this, ENNReal.ofReal_one]⟩

lemma coin_move (i j : ℕ) : coin l m {b | move i b = j} = ENNReal.ofReal (chance l m i j) := by
  simp only [coin, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, indicator,
    mem_ofPred_eq, move, chance, ite_true, Bool.false_eq_true, ite_false, Pi.one_apply]
  by_cases h1 : j = i + 1
  · have h2 : ¬ i - 1 = j := by omega
    simp [h1, h1 ▸ h2]
  · by_cases h2 : j = i - 1
    · have h3 : i + 1 ≠ i - 1 := by omega
      simp [h2, h3, h3.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- For every distribution `π` there is a model in which `X_0` has the distribution `π`. -/
theorem exists_model (hl : 0 < l) (h0 : ∀ k, 0 ≤ π k) (h1 : HasSum π 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ),
      IsQueue P l m Y N ∧ HasLaw P Y N π 0 := by
  have hr : 0 < l + m := by positivity
  have := prob_seq hr
  have := prob_coin (m := m) hl
  let start : Measure ℕ := Measure.sum fun k => ENNReal.ofReal (π k) • Measure.dirac k
  have hs (k : ℕ) : start {k} = ENNReal.ofReal (π k) := Measure.sum_smul_dirac_singleton
  have : IsProbabilityMeasure start := ⟨by
    rw [Measure.sum_apply _ .univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]⟩
  set C := start.prod (Measure.infinitePi fun _ : ℕ => coin l m) with hC
  set R := C.prod (seqLaw (l + m)) with hR
  have cyl (n : ℕ) (x : ℕ → ℕ) : {z | ∀ k ≤ n, walk k z = x k} =
      {x 0} ×ˢ Set.pi (Finset.range n) fun j => {b | move (x j) b = x (j + 1)} := by
    ext ⟨i, c⟩
    simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, Set.mem_pi, Finset.coe_range]
    refine ⟨fun h => ⟨h 0 (zero_le), fun j hj => ?_⟩, fun ⟨h, h'⟩ k hk => ?_⟩
    · have hj : j < n := hj
      rw [← h j hj.le, ← h (j + 1) hj]; rfl
    · induction k with
      | zero => exact h
      | succ k ih =>
        have := h' k (mem_Iio.2 (by omega))
        rw [← ih (by omega)] at this
        exact this
  have path (n : ℕ) (x : ℕ → ℕ) : C {z | ∀ k ≤ n, walk k z = x k} = ENNReal.ofReal (π (x 0)) *
      ∏ k ∈ Finset.range n, ENNReal.ofReal (chance l m (x k) (x (k + 1))) := by
    rw [cyl, Measure.prod_prod, hs, Measure.infinitePi_pi _ fun _ _ => .of_discrete]
    simp_rw [coin_move]
  have mw (n : ℕ) : Measurable fun z : (ℕ × (ℕ → Bool)) × (ℕ → ℝ) => walk n z.1 :=
    (measurable_walk n).comp measurable_fst
  have fst (A : Set (ℕ × (ℕ → Bool))) : R (Prod.fst ⁻¹' A) = C A := by
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have w : Waiting R (l + m) fun i z => z.2 i :=
    .of_map_eq hr (fun i => (measurable_pi_apply i).comp measurable_snd)
      measurePreserving_snd.map_eq
  refine ⟨_, inferInstance, R, fun n z => walk n z.1, fun t z => count z.2 t,
    ⟨⟨mw, fun n x => ?_⟩, ⟨_, w, ae_of_all _ fun _ _ => rfl⟩, ?_⟩, fun k => ?_⟩
  · refine (fst {z | ∀ k ≤ n, walk k z = x k}).trans ((path n x).trans ?_)
    congr 1
    refine Eq.trans ?_ (fst {z | walk 0 z = x 0}).symm
    simpa using (path 0 x).symm
  · exact indepFun_prod (measurable_pi_iff.2 measurable_walk)
      (measurable_pi_iff.2 fun t : ℝ≥0 => measurable_count t)
  · have e : {z : (ℕ × (ℕ → Bool)) × (ℕ → ℝ) | walk (count z.2 (0 : ℝ≥0)) z.1 = k} =ᵐ[R]
        Prod.fst ⁻¹' {z | walk 0 z = k} := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [w.good hr] with z hz
      rw [show count z.2 (0 : ℝ≥0) = 0 from count_zero hz]
      rfl
    rw [measure_congr e, fst]
    simpa using path 0 fun _ => k

end
end Arche.Lessons.Processes.QueueModel
