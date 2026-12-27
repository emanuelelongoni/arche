import Arche.Lessons.MarkovChains.Steps
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Chains that follow independent instructions

A finite set `ι` of instructions, a rule `f` that says to which state an instruction leads, and a
sequence of independent instructions, each uniform on `ι`, on any probability space. The states that
are visited form the chain with the matrix `matrix f`: every event about the first `t` steps has the
sum of the weights of its paths as its chance (`law`). The mean of a first time is the sum of the
chances that it is not yet reached (`mean_first`).
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chains.Instructions
open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.MarkovChains.Steps (paths)
open scoped ENNReal

variable {Q ι : Type} [Fintype ι]

/-- Independent instructions, each uniform on `ι`. -/
structure Fair {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] (μ : Measure Ω)
    (I : ℕ → Ω → ι) : Prop where
  meas : ∀ t, Measurable (I t)
  indep : iIndepFun I μ
  unif : ∀ t i, μ.real {ω | I t ω = i} = 1 / Fintype.card ι

/-- The share of the instructions that lead from `x` to `y`. -/
def matrix [DecidableEq Q] (f : Q → ι → Q) : Matrix Q Q ℝ := fun x y =>
  (#{i | f x i = y} : ℝ) / Fintype.card ι

/-- The state after `t` instructions of the sequence `u`. -/
def track (f : Q → ι → Q) (q : Q) (u : ℕ → ι) : ℕ → Q
  | 0 => q
  | t + 1 => f (track f q u t) (u t)

/-- The states at the times `0, …, t`. -/
def visited (f : Q → ι → Q) (q : Q) (u : ℕ → ι) (t : ℕ) : List Q :=
  (List.range (t + 1)).map (track f q u)

omit [Fintype ι] in
lemma track_shift (f : Q → ι → Q) (q : Q) (u : ℕ → ι) (t : ℕ) :
    track f q u (t + 1) = track f (f q (u 0)) (fun i => u (i + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [track, ih]; rfl

omit [Fintype ι] in
lemma visited_succ (f : Q → ι → Q) (q : Q) (u : ℕ → ι) (t : ℕ) :
    visited f q u (t + 1) = q :: visited f (f q (u 0)) (fun i => u (i + 1)) t := by
  rw [visited, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  exact track_shift f q u s

omit [Fintype ι] in
lemma visited_congr (f : Q → ι → Q) (q : Q) {u v : ℕ → ι} {t : ℕ} (h : ∀ i < t, u i = v i) :
    visited f q u t = visited f q v t := by
  induction t generalizing q u v with
  | zero => rfl
  | succ t ih =>
    rw [visited_succ, visited_succ, h 0 (by omega)]
    exact congrArg _ (ih _ fun i hi => h (i + 1) (by omega))

omit [Fintype ι] in
/-- An event about the first `t` steps is settled by the first `t` instructions. -/
lemma settled (f : Q → ι → Q) (q : Q) (t : ℕ) (F : Set (List Q)) :
    ∃ G : Set (Fin t → ι), ∀ u : ℕ → ι, visited f q u t ∈ F ↔ (fun i : Fin t => u i) ∈ G := by
  refine ⟨{w | ∃ v : ℕ → ι, (fun i : Fin t => v i) = w ∧ visited f q v t ∈ F}, fun u =>
    ⟨fun h => ⟨u, rfl, h⟩, ?_⟩⟩
  rintro ⟨v, e, h⟩
  rwa [visited_congr f q fun i hi => (congrFun e ⟨i, hi⟩).symm]

/-- A mean over the next state is a mean over the instructions. -/
lemma matrix_mean [Fintype Q] [DecidableEq Q] (f : Q → ι → Q) (x : Q) (g : Q → ℝ) :
    ∑ y, matrix f x y * g y = ∑ i, 1 / (Fintype.card ι : ℝ) * g (f x i) := by
  simp only [matrix, card_filter, Nat.cast_sum, sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (f x i)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {I : ℕ → Ω → ι}

lemma visited_meas (h : Fair μ I) (f : Q → ι → Q) (q : Q) (t : ℕ) (F : Set (List Q)) :
    MeasurableSet {ω | visited f q (fun i => I i ω) t ∈ F} := by
  obtain ⟨G, hG⟩ := settled f q t F
  have e : {ω | visited f q (fun i => I i ω) t ∈ F} = (fun ω (i : Fin t) => I i ω) ⁻¹' G := by
    ext ω; exact hG _
  rw [e]
  exact (Measurable.of_eval fun i : Fin t => h.meas i) (Set.toFinite _).measurableSet

omit [MeasurableSingletonClass ι] in
lemma later (h : Fair μ I) : Fair μ fun i => I (i + 1) where
  meas _ := h.meas _
  indep := h.indep.precomp (add_left_injective 1)
  unif _ := h.unif _

/-- The first instruction is independent of what the later ones bring about. -/
lemma first_step (h : Fair μ I) (f : Q → ι → Q) (q : Q) (t : ℕ) (F : Set (List Q)) (i : ι) :
    μ.real ({ω | I 0 ω = i} ∩ {ω | visited f q (fun j => I (j + 1) ω) t ∈ F}) =
      1 / Fintype.card ι * μ.real {ω | visited f q (fun j => I (j + 1) ω) t ∈ F} := by
  obtain ⟨G, hG⟩ := settled f q t F
  have e : {ω | visited f q (fun j => I (j + 1) ω) t ∈ F} =
      (fun ω (j : Fin t) => I (j + 1) ω) ⁻¹' G := by
    ext ω; exact hG _
  have ind : IndepFun (I 0) (fun ω (j : Fin t) => I (j + 1) ω) μ := by
    have k := h.indep.indepFun_finset {0} (Ico 1 (t + 1))
      (disjoint_left.2 fun i a b => by simp at a b; omega) h.meas
    have m0 : Measurable fun u : ({0} : Finset ℕ) → ι => u ⟨0, by simp⟩ :=
      measurable_pi_apply _
    exact k.comp (φ := fun u => u ⟨0, by simp⟩)
      (ψ := fun u (j : Fin t) => u ⟨j + 1, by simp⟩)
      m0 (Measurable.of_eval fun _ => measurable_pi_apply _)
  have z : {ω | I 0 ω = i} = I 0 ⁻¹' {i} := rfl
  rw [e, ← h.unif 0 i, z, measureReal_def,
    ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton i)
      (Set.toFinite _).measurableSet, ENNReal.toReal_mul]
  rfl

variable [IsProbabilityMeasure μ]

/-- The chance of an event about the first `t` steps is the weight of its paths. -/
theorem law [Fintype Q] [DecidableEq Q] (h : Fair μ I) (f : Q → ι → Q) (q : Q) (t : ℕ)
    (F : Set (List Q)) :
    μ.real {ω | visited f q (fun i => I i ω) t ∈ F} =
      paths (matrix f) t q (F.indicator 1) := by
  induction t generalizing q I F with
  | zero =>
    by_cases k : [q] ∈ F <;> simp [visited, track, paths, k]
  | succ t ih =>
    have e : {ω | visited f q (fun i => I i ω) (t + 1) ∈ F} = ⋃ i ∈ (univ : Finset ι),
        ({ω | I 0 ω = i} ∩
          {ω | visited f (f q i) (fun j => I (j + 1) ω) t ∈ {l | q :: l ∈ F}}) := by
      ext ω
      simp [visited_succ]
    rw [e, measureReal_biUnion_finset, paths, matrix_mean f q]
    · refine sum_congr rfl fun i _ => ?_
      rw [first_step h, ih (later h)]
      rfl
    · intro i _ j _ ne
      exact Set.disjoint_left.2 fun ω a b => ne (a.1.symm.trans b.1)
    · intro i _
      exact (h.meas 0 (measurableSet_singleton i)).inter (visited_meas (later h) _ _ _ _)

/-- The least number in `A`, and `∞` if there is none. -/
def first (A : Set ℕ) : ℕ∞ := sInf ((↑) '' A)

lemma lt_first (A : Set ℕ) (t : ℕ) : (t : ℕ∞) < first A ↔ ∀ s ≤ t, s ∉ A := by
  constructor
  · intro h s hs m
    have : first A ≤ (s : ℕ∞) := sInf_le ⟨s, m, rfl⟩
    exact absurd (h.trans_le this) (by simpa using hs)
  · intro h
    have k : ((t + 1 : ℕ) : ℕ∞) ≤ first A := by
      refine le_sInf ?_
      rintro _ ⟨s, m, rfl⟩
      have : ¬ s ≤ t := fun hs => h s hs m
      exact_mod_cast (by omega : t + 1 ≤ s)
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) k

/-- A number is a column of ones. -/
lemma column (m : ℕ∞) : (m : ℝ≥0∞) = ∑' t : ℕ, if (t : ℕ∞) < m then 1 else 0 := by
  induction m using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [tsum_eq_sum (s := range m) fun t ht => ite_eq_right (by simpa using ht),
      sum_congr rfl fun t ht => ite_eq_left (by simpa using ht)]
    simp

omit [IsProbabilityMeasure μ] in
/-- The mean of a first time is the sum of the chances that it is later than `0, 1, 2, …`. -/
theorem mean_first (A : Ω → Set ℕ) (m : ∀ t : ℕ, MeasurableSet {ω | (t : ℕ∞) < first (A ω)}) :
    ∫⁻ ω, (first (A ω) : ℝ≥0∞) ∂μ = ∑' t : ℕ, μ {ω | (t : ℕ∞) < first (A ω)} := by
  simp_rw [column]
  rw [lintegral_tsum fun t => (measurable_const.ite (m t) measurable_const).aemeasurable]
  refine tsum_congr fun t => ?_
  have := lintegral_indicator_one (μ := μ) (m t)
  rw [← this]
  refine lintegral_congr fun ω => ?_
  simp [Set.indicator_apply]

end Arche.Lessons.Next.N12Chains.Instructions
