import Arche.Lessons.Martingales.FamiliesLaw
import Arche.Lessons.Martingales.Square

open MeasureTheory ProbabilityTheory Filter Finset
open Arche.Lessons.Martingales.SharedDraws Arche.Lessons.Martingales.FamiliesLaw
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Martingales.Families

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → ℕ → Ω → ℕ} {p : ℕ → ℝ}

/-- The size of the generation `n`: `Z 0 = 1`, and `Z (n + 1)` is the sum of the first `Z n` of the
variables `ξ n 0, ξ n 1, …`. -/
def Z (ξ : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun ω => ∑ i ∈ range (Z ξ n ω), ξ n i ω

/-- The numbers of children are independent and take the value `k` with the probability `p k`. -/
structure Children (ξ : ℕ → ℕ → Ω → ℕ) (μ : Measure Ω) (p : ℕ → ℝ) : Prop where
  meas : ∀ n i, Measurable (ξ n i)
  indep : iIndepFun (fun j : ℕ × ℕ => ξ j.1 j.2) μ
  prob : ∀ n i k, μ.real {ω | ξ n i ω = k} = p k

/-- The generating function. -/
def f (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k, p k * s ^ k

/-- The probability that the family dies out. -/
def q (ξ : ℕ → ℕ → Ω → ℕ) (μ : Measure Ω) : ℝ := μ.real {ω | ∃ n, Z ξ n ω = 0}

lemma Z_size (n : ℕ) (ω : Ω) : Z ξ n ω = size 1 (fun j => ξ j.1 j.2 ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Z, size, ih]

lemma dead_stays {n m : ℕ} (h : n ≤ m) {ω : Ω} (h0 : Z ξ n ω = 0) : Z ξ m ω = 0 := by
  induction m, h using Nat.le_induction with
  | base => exact h0
  | succ m _ ih => simp [Z, ih]

namespace Children
variable (C : Children ξ μ p)
include C

/-- The law of the number of children. -/
def π (_ : Children ξ μ p) : Measure ℕ := μ.map (ξ 0 0)

instance : IsProbabilityMeasure C.π :=
  (Measure.isProbabilityMeasure_map_iff (C.meas 0 0).aemeasurable).mpr inferInstance

lemma point (n i k : ℕ) : μ.map (ξ n i) {k} = ENNReal.ofReal (p k) := by
  rw [Measure.map_apply (C.meas n i) (measurableSet_singleton k), ← C.prob n i k, ofReal_measureReal]
  rfl

lemma law (n i : ℕ) : μ.map (ξ n i) = C.π :=
  Measure.ext_of_singleton fun k => (C.point n i k).trans (C.point 0 0 k).symm

lemma π_point (k : ℕ) : C.π {k} = ENNReal.ofReal (p k) := C.point 0 0 k

lemma nonneg (k : ℕ) : 0 ≤ p k := by rw [← C.prob 0 0]; exact measureReal_nonneg

lemma total : HasSum p 1 := by
  have h : ∑' k, ENNReal.ofReal (p k) = 1 := by
    simp_rw [← C.π_point]
    have := lintegral_countable' (μ := C.π) fun _ => 1
    simpa using this.symm
  have s : Summable p := by
    have := ENNReal.summable_toReal (h ▸ ENNReal.one_ne_top : ∑' k, ENNReal.ofReal (p k) ≠ ∞)
    simpa only [ENNReal.toReal_ofReal (C.nonneg _)] using this
  rw [← ENNReal.ofReal_tsum_of_nonneg C.nonneg s, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg C.nonneg) zero_le_one] at h
  exact h ▸ s.hasSum

/-- What is known after `n` generations. -/
def gen (C : Children ξ μ p) : Filtration ℕ mΩ where
  seq n := draws (fun j : ℕ × ℕ => ξ j.1 j.2) {j | j.1 < n}
  mono' n m h := draws_mono (ξ := fun j : ℕ × ℕ => ξ j.1 j.2) (S := {j : ℕ × ℕ | j.1 < n}) (T := {j | j.1 < m})
    fun j (a : j.1 < n) => lt_of_lt_of_le a h
  le' n := draws_le (ξ := fun j : ℕ × ℕ => ξ j.1 j.2) (fun j => C.meas j.1 j.2) {j | j.1 < n}

lemma Z_gen (n : ℕ) : Measurable[C.gen n] (Z ξ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine measurable_select (m := C.gen (n + 1)) (ih.mono (C.gen.mono n.le_succ) le_rfl)
      (f := fun k ω => ∑ i ∈ range k, ξ n i ω) fun k => ?_
    exact Finset.measurable_sum _ fun i _ => draw_measurable
      (ξ := fun j : ℕ × ℕ => ξ j.1 j.2) (S := {j | j.1 < n + 1}) (i := (n, i)) n.lt_succ_self

lemma Z_meas (n : ℕ) : Measurable (Z ξ n) := (C.Z_gen n).mono (C.gen.le n) le_rfl

lemma Z_meas' (n : ℕ) : Measurable fun ω => (Z ξ n ω : ℝ≥0∞) := measurable_from_top.comp (C.Z_meas n)

/-- The next generation is independent of the first `n`. -/
lemma fresh {n : ℕ} {A D : Set Ω} (hA : MeasurableSet[C.gen n] A)
    (hD : MeasurableSet[draws (fun j : ℕ × ℕ => ξ j.1 j.2) {j | j.1 = n}] D) :
    μ (A ∩ D) = μ A * μ D :=
  (Indep_iff _ _ _).mp (indep_draws (fun j : ℕ × ℕ => C.meas j.1 j.2) C.indep (S := {j | j.1 < n})
    (T := {j | j.1 = n}) (Set.disjoint_left.mpr fun j (a : j.1 < n) (b : j.1 = n) => by omega)) _ _ hA hD

/-- Given the first `n` generations, the next size is a sum of `Z n` independent variables. -/
lemma transition {n : ℕ} {A : Set Ω} (hA : MeasurableSet[C.gen n] A) (g : ℕ → ℝ≥0∞) :
    ∫⁻ ω in A, g (Z ξ (n + 1) ω) ∂μ = ∑' k, μ (A ∩ {ω | Z ξ n ω = k}) * ∫⁻ x, g x ∂(κ C.π k) := by
  have piece (k : ℕ) : MeasurableSet[C.gen n] (A ∩ {ω | Z ξ n ω = k}) :=
    hA.inter (C.Z_gen n (measurableSet_singleton k))
  have split : A = ⋃ k, A ∩ {ω | Z ξ n ω = k} := by ext; simp
  conv_lhs => rw [split]
  rw [lintegral_iUnion fun k => C.gen.le n _ (piece k)]
  · refine tsum_congr fun k => ?_
    have m : Measurable[draws (fun j : ℕ × ℕ => ξ j.1 j.2) {j | j.1 = n}]
        fun ω => ∑ i ∈ range k, ξ n i ω :=
      Finset.measurable_sum _ fun i _ => draw_measurable (ξ := fun j : ℕ × ℕ => ξ j.1 j.2)
        (S := {j | j.1 = n}) (i := (n, i)) rfl
    have le := draws_le (fun j : ℕ × ℕ => C.meas j.1 j.2) {j : ℕ × ℕ | j.1 = n}
    have ind := indep_draws (fun j : ℕ × ℕ => C.meas j.1 j.2) C.indep (S := {j | j.1 < n})
      (T := {j | j.1 = n}) (Set.disjoint_left.mpr fun j (a : j.1 < n) (b : j.1 = n) => by omega)
    have h1 : Measurable[C.gen n] ((A ∩ {ω | Z ξ n ω = k}).indicator (1 : Ω → ℝ≥0∞)) :=
      (@measurable_const _ _ _ (C.gen n) (1 : ℝ≥0∞)).indicator (piece k)
    have h2 : Measurable[draws (fun j : ℕ × ℕ => ξ j.1 j.2) {j | j.1 = n}]
        fun ω => g (∑ i ∈ range k, ξ n i ω) := measurable_from_top.comp m
    calc _ = ∫⁻ ω in A ∩ {ω | Z ξ n ω = k}, g (∑ i ∈ range k, ξ n i ω) ∂μ := by
          refine setLIntegral_congr_fun (C.gen.le n _ (piece k)) fun ω h => ?_
          have : Z ξ n ω = k := h.2
          simp only [Z, this]
      _ = ∫⁻ ω, (A ∩ {ω | Z ξ n ω = k}).indicator 1 ω * g (∑ i ∈ range k, ξ n i ω) ∂μ := by
          rw [← lintegral_indicator (C.gen.le n _ (piece k))]
          refine lintegral_congr fun ω => ?_
          by_cases h : ω ∈ A ∩ {ω | Z ξ n ω = k} <;> simp only [Set.indicator, h, ite_true,
            ite_false, Pi.one_apply, one_mul, zero_mul]
      _ = μ (A ∩ {ω | Z ξ n ω = k}) * ∫⁻ ω, g (∑ i ∈ range k, ξ n i ω) ∂μ := by
          rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
            (C.gen.le n) le ind h1 h2,
            lintegral_indicator_one (C.gen.le n _ (piece k))]
      _ = _ := by
          rw [← κ_sum C.π (X := ξ n) (C.meas n)
            (C.indep.precomp (g := fun i : ℕ => (n, i)) fun a b h => by simpa using h) (C.law n) k,
            lintegral_map measurable_from_top (m.mono le le_rfl)]
  · intro a b h
    exact Set.disjoint_left.mpr fun ω x y => h (x.2.symm.trans y.2)

/-! ### Step 1 -/

/-- The law of the sizes is the one of a family with one founder. -/
lemma path : μ.map (fun ω n => Z ξ n ω) = Q C.π 1 := by
  have t := table_unique C.π (X := fun j : ℕ × ℕ => ξ j.1 j.2) (fun j => C.meas j.1 j.2) C.indep
    fun j => C.law j.1 j.2
  have m : Measurable fun ω (j : ℕ × ℕ) => ξ j.1 j.2 ω :=
    measurable_pi_iff.mpr fun j => C.meas j.1 j.2
  rw [Q, ← t, Measure.map_map (size_measurable 1) m]
  congr 1
  funext ω n
  exact Z_size n ω

/-- The descendants of the children of the founder are independent copies of the process: if an
event holds for a family exactly if it holds for the families of all children, then its probability
`u` for the families of the children together is `f u`. -/
lemma copies {E : Set (ℕ → ℕ)} (hE : MeasurableSet E) (h0 : 0 ∈ E)
    (hadd : ∀ x y, x + y ∈ E ↔ x ∈ E ∧ y ∈ E) :
    μ.real {ω | (fun n => Z ξ (n + 1) ω) ∈ E} = f p (μ.real {ω | (fun n => Z ξ n ω) ∈ E}) := by
  have m : Measurable fun ω n => Z ξ n ω := measurable_pi_iff.mpr C.Z_meas
  have b := branch C.π hE h0 hadd
  rw [← C.path, Measure.map_apply m (shift_measurable hE), Measure.map_apply m hE] at b
  have u0 : 0 ≤ μ.real {ω | (fun n => Z ξ n ω) ∈ E} := measureReal_nonneg
  have b' : μ {ω | (fun n => Z ξ (n + 1) ω) ∈ E} =
      ∑' c, ENNReal.ofReal (p c * μ.real {ω | (fun n => Z ξ n ω) ∈ E} ^ c) := by
    refine b.trans (tsum_congr fun c => ?_)
    rw [C.π_point, ENNReal.ofReal_mul (C.nonneg c), ENNReal.ofReal_pow u0, ofReal_measureReal]
    rfl
  rw [measureReal_def, b', ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun c => ENNReal.toReal_ofReal (mul_nonneg (C.nonneg c) (pow_nonneg u0 c))

lemma term_le {s : ℝ} (h : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : p k * s ^ k ≤ p k :=
  mul_le_of_le_one_right (C.nonneg k) (pow_le_one₀ h.1 h.2)

lemma f_summable {s : ℝ} (h : s ∈ Set.Icc (0 : ℝ) 1) : Summable fun k => p k * s ^ k :=
  C.total.summable.of_nonneg_of_le (fun k => mul_nonneg (C.nonneg k) (pow_nonneg h.1 k))
    (C.term_le h)

lemma f_mono {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1) : f p s ≤ f p t :=
  (C.f_summable ⟨h0, h.trans h1⟩).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h k) (C.nonneg k))
    (C.f_summable ⟨h0.trans h, h1⟩)

lemma f_cont : ContinuousOn (f p) (Set.Icc 0 1) := by
  refine continuousOn_tsum (fun k => by fun_prop) C.total.summable fun k s h => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (C.nonneg k) (pow_nonneg h.1 k))]
  exact C.term_le h k

lemma f_one : f p 1 = 1 := by simpa [f] using C.total.tsum_eq

/-- `q_{n+1} = f(q_n)`. -/
lemma recursion (n : ℕ) : μ.real {ω | Z ξ (n + 1) ω = 0} = f p (μ.real {ω | Z ξ n ω = 0}) := by
  refine C.copies (E := {x | x n = 0})
    (measurable_pi_apply (X := fun _ : ℕ => ℕ) n (measurableSet_singleton 0)) rfl fun x y => ?_
  simp

lemma toLimit : Tendsto (fun n => μ.real {ω | Z ξ n ω = 0}) atTop (𝓝 (q ξ μ)) := by
  have e : {ω | ∃ n, Z ξ n ω = 0} = ⋃ n, {ω | Z ξ n ω = 0} := by ext; simp
  rw [q, e]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop fun n m h ω a => dead_stays h a)

/-- Step 1. Part (a). -/
lemma stepOne : IsLeast {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ f p s = s} (q ξ μ) := by
  have q01 : q ξ μ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  refine ⟨⟨q01, ?_⟩, ?_⟩
  · have a := (tendsto_add_atTop_iff_nat 1).mpr (C.toLimit)
    simp_rw [C.recursion] at a
    have b : Tendsto (fun n => μ.real {ω | Z ξ n ω = 0}) atTop (𝓝[Set.Icc 0 1] (q ξ μ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨C.toLimit, .of_forall fun n => ⟨measureReal_nonneg,
        measureReal_le_one⟩⟩
    exact tendsto_nhds_unique ((C.f_cont _ q01).tendsto.comp b) a
  · rintro s ⟨hs, fs⟩
    refine le_of_tendsto' C.toLimit fun n => ?_
    induction n with
    | zero => simpa [Z] using hs.1
    | succ n ih =>
      rw [C.recursion, ← fs]
      exact C.f_mono measureReal_nonneg ih hs.2

/-! ### Step 2 -/

/-- The number of visits to `k` before the time `n`. -/
def visits (_ : Children ξ μ p) (k n : ℕ) (ω : Ω) : ℕ := ∑ m ∈ range n, if Z ξ m ω = k then 1 else 0

lemma visits_gen (k n : ℕ) : Measurable[C.gen n] (C.visits k n) := by
  refine Finset.measurable_sum _ fun m hm => ?_
  exact Measurable.ite (((C.Z_gen m).mono (C.gen.mono (mem_range.mp hm).le) le_rfl)
    (measurableSet_singleton k)) measurable_const measurable_const

/-- The time `n` is the visit to `k` with the number `j`, counted from `0`. -/
def visit (C : Children ξ μ p) (k j n : ℕ) : Set Ω := {ω | Z ξ n ω = k ∧ C.visits k n ω = j}

lemma visit_gen (k j n : ℕ) : MeasurableSet[C.gen n] (C.visit k j n) :=
  MeasurableSet.inter (C.Z_gen n (measurableSet_singleton k))
    (C.visits_gen k n (measurableSet_singleton j))

lemma visit_before {k j n : ℕ} {ω : Ω} (h : j + 1 ≤ C.visits k n ω) :
    ∃ m < n, ω ∈ C.visit k j m := by
  induction n with
  | zero => simp [visits] at h
  | succ n ih =>
    by_cases a : j + 1 ≤ C.visits k n ω
    · obtain ⟨m, hm, e⟩ := ih a
      exact ⟨m, by omega, e⟩
    · have e : C.visits k (n + 1) ω = C.visits k n ω + if Z ξ n ω = k then 1 else 0 :=
        sum_range_succ _ _
      by_cases z : Z ξ n ω = k
      · rw [e, ite_eq_left z] at h
        exact ⟨n, n.lt_succ_self, z, by omega⟩
      · rw [e, ite_eq_right z] at h
        omega

lemma often {k : ℕ} {ω : Ω} (h : ∃ᶠ n in atTop, Z ξ n ω = k) (j : ℕ) : ∃ n, ω ∈ C.visit k j n := by
  have many : ∃ n, j + 1 ≤ C.visits k n ω := by
    generalize j + 1 = i
    induction i with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, z⟩ := frequently_atTop.mp h n
      refine ⟨m + 1, ?_⟩
      have a : C.visits k n ω ≤ C.visits k m ω :=
        sum_le_sum_of_subset (range_mono hm)
      have e : C.visits k (m + 1) ω = C.visits k m ω + if Z ξ m ω = k then 1 else 0 :=
        sum_range_succ _ _
      rw [e, ite_eq_left z]
      omega
  obtain ⟨n, hn⟩ := many
  obtain ⟨m, _, e⟩ := C.visit_before hn
  exact ⟨m, e⟩

/-- If the process, being at `k`, never returns with a probability of at least `a > 0`, whatever
happened before, then it is at `k` only finitely often. -/
lemma no_return {k : ℕ} {a : ℝ} (ha : 0 < a) (D : ℕ → Set Ω)
    (hD : ∀ n, MeasurableSet[draws (fun j : ℕ × ℕ => ξ j.1 j.2) {j | j.1 = n}] (D n))
    (hp : ∀ n, a ≤ μ.real (D n))
    (away : ∀ᵐ ω ∂μ, ∀ n, Z ξ n ω = k → ω ∈ D n → ∀ m > n, Z ξ m ω ≠ k) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z ξ n ω ≠ k := by
  have mD (n) : MeasurableSet (D n) := draws_le (fun j : ℕ × ℕ => C.meas j.1 j.2) _ _ (hD n)
  have a1 : a ≤ 1 := (hp 0).trans measureReal_le_one
  have step (j : ℕ) : μ (⋃ n, C.visit k (j + 1) n) ≤
      ENNReal.ofReal (1 - a) * μ (⋃ n, C.visit k j n) := by
    calc μ (⋃ n, C.visit k (j + 1) n) ≤ μ (⋃ n, C.visit k j n ∩ (D n)ᶜ) := by
          refine measure_mono_ae (away.mono fun ω h hw => ?_)
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hw
          obtain ⟨n, hn, e⟩ := C.visit_before hm.2.ge
          exact Set.mem_iUnion.mpr ⟨n, e, fun d => h n e.1 d m hn hm.1⟩
      _ ≤ ∑' n, μ (C.visit k j n ∩ (D n)ᶜ) := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (1 - a) * μ (C.visit k j n) := by
          refine tsum_le_tsum fun n => ?_
          rw [C.fresh (C.visit_gen k j n) (hD n).compl, mul_comm]
          gcongr
          rw [← ofReal_measureReal, probReal_compl_eq_one_sub (mD n)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hp n])
      _ = _ := by
          rw [ENNReal.tsum_mul_left, measure_iUnion]
          · intro n m h
            refine Set.disjoint_left.mpr fun ω x y => ?_
            have late {n m : ℕ} (l : n < m) (x : ω ∈ C.visit k j n) (y : ω ∈ C.visit k j m) : False := by
              have e : C.visits k (n + 1) ω = C.visits k n ω + if Z ξ n ω = k then 1 else 0 :=
                sum_range_succ _ _
              have a : C.visits k (n + 1) ω ≤ C.visits k m ω :=
                sum_le_sum_of_subset (range_mono l)
              rw [e, ite_eq_left x.1, x.2, y.2] at a
              omega
            rcases lt_or_gt_of_ne h with l | l
            · exact late l x y
            · exact late l y x
          · exact fun n => C.gen.le n _ (C.visit_gen k j n)
  have bound (j : ℕ) : μ (⋃ n, C.visit k j n) ≤ ENNReal.ofReal (1 - a) ^ j := by
    induction j with
    | zero => simpa using prob_le_one
    | succ j ih =>
      rw [pow_succ']
      exact (step j).trans (by gcongr)
  have lim : Tendsto (fun j => ENNReal.ofReal (1 - a) ^ j) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' lim fun j => (measure_mono fun ω h => ?_).trans (bound j)) bot_le
  have h : ∃ᶠ n in atTop, Z ξ n ω = k := by
    have h : ¬ ∀ᶠ n in atTop, Z ξ n ω ≠ k := h
    simpa [Filter.Frequently] using h
  exact Set.mem_iUnion.mpr (C.often h j)

/-- The first `k` members of the generation `n` all have `c` children. -/
def alike (ξ : ℕ → ℕ → Ω → ℕ) (k c n : ℕ) : Set Ω := {ω | ∀ j ∈ (range k).image fun i => (n, i),
  ξ j.1 j.2 ω ∈ ({c} : Set ℕ)}

lemma alike_meas (k c n : ℕ) :
    MeasurableSet[draws (fun j : ℕ × ℕ => ξ j.1 j.2) {j | j.1 = n}] (alike ξ k c n) := by
  have : alike ξ k c n = ⋂ i ∈ range k, ξ n i ⁻¹' {c} := by ext; simp [alike]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => draw_measurable
    (ξ := fun j : ℕ × ℕ => ξ j.1 j.2) (S := {j | j.1 = n}) (i := (n, i)) rfl
    (measurableSet_singleton c)

lemma alike_prob (k c n : ℕ) : μ.real (alike ξ k c n) = p c ^ k := by
  unfold alike
  rw [all_draws C.indep _ (C := fun _ => {c}) fun _ => measurableSet_singleton c]
  simp only [Set.mem_singleton_iff, C.prob, prod_const]
  rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, card_range]

lemma finitely_often (h1 : p 1 ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z ξ n ω ≠ k := by
  rcases (C.nonneg 0).lt_or_eq with h0 | h0
  · -- all `k` members have no children
    refine C.no_return (pow_pos h0 k) (alike ξ k 0) (C.alike_meas k 0)
      (fun n => (C.alike_prob k 0 n).ge) (ae_of_all _ fun ω n z d m hm => ?_)
    have : Z ξ (n + 1) ω = 0 := by
      simp only [Z, z]
      exact sum_eq_zero fun i hi => d (n, i) (by simpa using hi)
    rw [dead_stays (Nat.succ_le_of_lt hm) this]
    omega
  · -- the size never decreases, and it changes in the next step
    have p1 : p 1 < 1 := lt_of_le_of_ne (by rw [← C.prob 0 0]; exact measureReal_le_one) h1
    have q1 : 0 < 1 - p 1 ^ k := sub_pos.mpr (pow_lt_one₀ (C.nonneg 1) p1 (by omega))
    have pos : ∀ᵐ ω ∂μ, ∀ n i, 1 ≤ ξ n i ω := by
      refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
      rw [ae_iff]
      have := C.prob n i 0
      rw [← h0, measureReal_eq_zero_iff] at this
      refine measure_mono_null (fun ω h => ?_) this
      have : ¬ 1 ≤ ξ n i ω := h
      change ξ n i ω = 0
      omega
    refine C.no_return q1 (fun n => (alike ξ k 1 n)ᶜ) (fun n => (C.alike_meas k 1 n).compl)
      (fun n => ?_) (pos.mono fun ω h n z d m hm => ?_)
    · rw [probReal_compl_eq_one_sub (draws_le (fun j : ℕ × ℕ => C.meas j.1 j.2) _ _
        (C.alike_meas k 1 n)), C.alike_prob]
    · have grow (r : ℕ) : Z ξ r ω ≤ Z ξ (r + 1) ω := by
        have := sum_le_sum (s := range (Z ξ r ω)) fun i _ => h r i
        simpa [Z] using this
      have more : k < Z ξ (n + 1) ω := by
        simp only [Z, z]
        have ex : ∃ i ∈ range k, 1 < ξ n i ω := by
          by_contra c
          push Not at c
          refine d fun j hj => ?_
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
          exact le_antisymm (c i hi) (h n i)
        have := sum_lt_sum (s := range k) (f := fun _ => 1) (fun i _ => h n i) ex
        simpa using this
      exact (more.trans_le (monotone_nat_of_le_succ grow (Nat.succ_le_of_lt hm))).ne'

/-- Step 2. Part (b). -/
lemma stepTwo (h1 : p 1 ≠ 1) :
    ∀ᵐ ω ∂μ, (∃ n, Z ξ n ω = 0) ∨ Tendsto (fun n => Z ξ n ω) atTop atTop := by
  have all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, Z ξ n ω ≠ k + 1 :=
    ae_all_iff.mpr fun k => C.finitely_often h1 (Nat.succ_pos k)
  filter_upwards [all] with ω h
  by_cases d : ∃ n, Z ξ n ω = 0
  · exact Or.inl d
  · refine Or.inr (tendsto_atTop.mpr fun r => ?_)
    have : ∀ᶠ n in atTop, ∀ k ∈ range r, Z ξ n ω ≠ k + 1 :=
      (eventually_all_finset _).mpr fun k _ => h k
    filter_upwards [this] with n hn
    by_contra c
    have z : Z ξ n ω ≠ 0 := fun e => d ⟨n, e⟩
    exact hn (Z ξ n ω - 1) (mem_range.mpr (by omega)) (by omega)

/-! ### Step 3 -/

/-- The mean number of children, as a value in `[0, ∞]`. -/
def mean (p : ℕ → ℝ) : ℝ≥0∞ := ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k)

lemma mean_π : ∫⁻ x, (x : ℝ≥0∞) ∂C.π = mean p := by
  rw [lintegral_countable']
  simp_rw [C.π_point]
  rfl

lemma mean_κ (k : ℕ) : ∫⁻ x, (x : ℝ≥0∞) ∂(κ C.π k) = k * mean p := by
  induction k with
  | zero => simp [κ]
  | succ k ih =>
    rw [κ, Measure.lintegral_conv measurable_from_top]
    push_cast
    simp_rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, C.mean_π]
    rw [lintegral_add_right _ measurable_const, ih, lintegral_const, measure_univ, mul_one, add_mul,
      one_mul]

lemma over_values {n : ℕ} (A : Set Ω) (g : ℕ → ℝ≥0∞) :
    ∑' k, μ (A ∩ {ω | Z ξ n ω = k}) * g k = ∫⁻ ω in A, g (Z ξ n ω) ∂μ := by
  rw [← lintegral_map (measurable_from_top (f := g)) (C.Z_meas n), lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply (C.Z_meas n) (measurableSet_singleton k),
    Measure.restrict_apply (C.Z_meas n (measurableSet_singleton k)), mul_comm, Set.inter_comm]
  rfl

/-- Given the first `n` generations, `Z (n + 1)` has the mean `μ Z n`. -/
lemma mean_step {n : ℕ} {A : Set Ω} (hA : MeasurableSet[C.gen n] A) :
    ∫⁻ ω in A, (Z ξ (n + 1) ω : ℝ≥0∞) ∂μ = mean p * ∫⁻ ω in A, (Z ξ n ω : ℝ≥0∞) ∂μ := by
  rw [C.transition hA fun x => (x : ℝ≥0∞)]
  simp_rw [C.mean_κ]
  rw [C.over_values A fun k => k * mean p, lintegral_mul_const _ (C.Z_meas' n),
    mul_comm]

lemma mean_Z (n : ℕ) : ∫⁻ ω, (Z ξ n ω : ℝ≥0∞) ∂μ = mean p ^ n := by
  induction n with
  | zero => simp [Z]
  | succ n ih =>
    have := C.mean_step (n := n) MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this, ih, pow_succ']

/-- If `μ ≤ 1`, the family dies out. -/
lemma small (h1 : p 1 ≠ 1) (hm : mean p ≤ 1) : q ξ μ = 1 := by
  have each (r : ℕ) (hr : 1 ≤ r) : μ {ω | Tendsto (fun n => Z ξ n ω) atTop atTop} ≤ (r : ℝ≥0∞)⁻¹ := by
    have mark (n : ℕ) : μ {ω | r ≤ Z ξ n ω} ≤ (r : ℝ≥0∞)⁻¹ := by
      have a := mul_meas_ge_le_lintegral (μ := μ) (C.Z_meas' n) r
      rw [C.mean_Z] at a
      have b := a.trans (pow_le_one hm n)
      simp only [Nat.cast_le] at b
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]
      exact b
    let G (N : ℕ) : Set Ω := {ω | ∀ n ≥ N, r ≤ Z ξ n ω}
    have mono : Monotone G := fun a b h ω hw n hn => hw n (le_trans h hn)
    have sub : {ω | Tendsto (fun n => Z ξ n ω) atTop atTop} ⊆ ⋃ N, G N := fun ω h => by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h r)
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
    refine (measure_mono sub).trans ?_
    rw [mono.measure_iUnion]
    have sub (N : ℕ) : G N ⊆ {ω | r ≤ Z ξ N ω} := fun ω h => h N le_rfl
    exact iSup_le fun N => (measure_mono (sub N)).trans (mark N)
  have zero : μ {ω | Tendsto (fun n => Z ξ n ω) atTop atTop} = 0 :=
    le_antisymm (ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
      ((eventually_ge_atTop 1).mono fun r hr => each r hr)) bot_le
  have full : ∀ᵐ ω ∂μ, ∃ n, Z ξ n ω = 0 := by
    filter_upwards [C.stepTwo h1, measure_eq_zero_iff_ae_notMem.mp zero] with ω a b
    exact a.resolve_right b
  have : {ω | ∃ n, Z ξ n ω = 0} =ᵐ[μ] (Set.univ : Set Ω) :=
    full.mono fun ω h => by simpa [Set.mem_univ] using h
  rw [q, measureReal_congr this, probReal_univ]

/-- If `μ > 1`, then `f s < s` for some `s < 1`. -/
lemma dips (hm : 1 < mean p) : ∃ s, 0 < s ∧ s < 1 ∧ f p s < s := by
  -- finitely many terms of the mean have a sum above `1`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 < ∑ k ∈ range K, p k * k := by
    have t := ENNReal.tendsto_nat_tsum fun k : ℕ => (k : ℝ≥0∞) * ENNReal.ofReal (p k)
    obtain ⟨K, hK⟩ := (t.eventually (lt_mem_nhds hm)).exists
    refine ⟨K, ?_⟩
    have e : ∑ k ∈ range K, (k : ℝ≥0∞) * ENNReal.ofReal (p k) =
        ENNReal.ofReal (∑ k ∈ range K, p k * k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (C.nonneg k) k.cast_nonneg]
      refine sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_mul (C.nonneg k), ENNReal.ofReal_natCast, mul_comm]
    rw [e, ← ENNReal.ofReal_one] at hK
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hK)
  let h (s : ℝ) : ℝ := ∑ k ∈ range K, p k * ∑ j ∈ range k, s ^ j
  have hc : Continuous h := by unfold h; fun_prop
  have h1 : 1 < h 1 := by simpa [h] using hK
  have near : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 < h s :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h1)
  have pos : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨s, a, s0, s1⟩ := (near.and (pos.and self_mem_nhdsWithin)).exists
  have s1 : s < 1 := s1
  refine ⟨s, s0, s1, ?_⟩
  -- `1 - f s = (1 - s) ∑ p_k (1 + ⋯ + s^{k-1})`
  have sm := C.f_summable ⟨s0.le, s1.le⟩
  have d : 1 - f p s = ∑' k, p k * (1 - s ^ k) := by
    have := C.total.summable.tsum_sub sm
    rw [C.total.tsum_eq] at this
    exact this.symm.trans (tsum_congr fun k => by ring)
  have ds : Summable fun k => p k * (1 - s ^ k) :=
    (C.total.summable.sub sm).congr fun k => by ring
  have le := ds.sum_le_tsum (range K) fun k _ =>
    mul_nonneg (C.nonneg k) (sub_nonneg.mpr (pow_le_one₀ s0.le s1.le))
  have e : ∑ k ∈ range K, p k * (1 - s ^ k) = (1 - s) * h s := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := geom_sum_mul s k
    linear_combination (p k) * this
  rw [← d, e] at le
  have := mul_lt_mul_of_pos_left a (sub_pos.mpr s1)
  linarith

/-- If `μ > 1`, the family survives with positive probability. -/
lemma large (hm : 1 < mean p) : q ξ μ < 1 := by
  obtain ⟨s, s0, s1, hs⟩ := C.dips hm
  have c : ContinuousOn (fun t => f p t - t) (Set.Icc 0 s) :=
    (C.f_cont.mono (Set.Icc_subset_Icc_right s1.le)).sub continuousOn_id
  have f0 : 0 ≤ f p 0 := tsum_nonneg fun k => mul_nonneg (C.nonneg k) (pow_nonneg le_rfl k)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' s0.le c
    (show (0 : ℝ) ∈ Set.Icc (f p s - s) (f p 0 - 0) from ⟨by linarith, by linarith⟩)
  exact (C.stepOne.2 ⟨⟨ht.1, ht.2.trans s1.le⟩, sub_eq_zero.mp e⟩).trans_lt (ht.2.trans_lt s1)

/-- Step 3. Part (c). -/
lemma stepThree (h1 : p 1 ≠ 1) : q ξ μ = 1 ↔ mean p ≤ 1 :=
  ⟨fun h => not_lt.mp fun c => absurd h (C.large c).ne, C.small h1⟩

/-! ### Step 4 -/

/-- The mean number of children as a real number. -/
def m (_ : Children ξ μ p) : ℝ := ∑' k : ℕ, p k * k

/-- The variance of the number of children. -/
def σ2 (C : Children ξ μ p) : ℝ := ∑' k : ℕ, p k * (k - C.m) ^ 2

lemma first_moment (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k) :
    Summable (fun k : ℕ => p k * k) ∧ mean p = ENNReal.ofReal C.m := by
  have s : Summable fun k : ℕ => p k * k := by
    refine h2.of_nonneg_of_le (fun k => mul_nonneg (C.nonneg k) k.cast_nonneg) fun k => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (C.nonneg k)
    exact_mod_cast Nat.le_self_pow two_ne_zero k
  refine ⟨s, ?_⟩
  rw [m, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (C.nonneg k) k.cast_nonneg) s]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (C.nonneg k), ENNReal.ofReal_natCast, mul_comm]

lemma m_nonneg : 0 ≤ C.m := tsum_nonneg fun k => mul_nonneg (C.nonneg k) k.cast_nonneg

lemma σ2_nonneg : 0 ≤ C.σ2 := tsum_nonneg fun k => mul_nonneg (C.nonneg k) (sq_nonneg _)

lemma second_π (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k) :
    ∫⁻ x, (x : ℝ≥0∞) ^ 2 ∂C.π = ENNReal.ofReal (C.σ2 + C.m ^ 2) := by
  have s1 := (C.first_moment h2).1
  have e : C.σ2 + C.m ^ 2 = ∑' k : ℕ, (k : ℝ) ^ 2 * p k := by
    have a := ((h2.hasSum.sub (s1.hasSum.mul_left (2 * C.m))).add (C.total.mul_left (C.m ^ 2))).tsum_eq
    have b : C.σ2 = ∑' k : ℕ, ((k : ℝ) ^ 2 * p k - 2 * C.m * (p k * k) + C.m ^ 2 * p k) :=
      tsum_congr fun k => by ring
    rw [b, a, show ∑' k : ℕ, p k * (k : ℝ) = C.m from rfl]
    ring
  rw [e, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (C.nonneg k)) h2,
    lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [C.π_point, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow k.cast_nonneg,
    ENNReal.ofReal_natCast]

/-- The sum of `k` numbers of children has the mean `k μ` and the variance `k σ²`. -/
lemma second_κ (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k) (k : ℕ) :
    ∫⁻ x, (x : ℝ≥0∞) ^ 2 ∂(κ C.π k) = ENNReal.ofReal (k * C.σ2 + k ^ 2 * C.m ^ 2) := by
  have m0 := C.m_nonneg
  have v0 := C.σ2_nonneg
  have ma (ν : Measure ℕ) (g : ℕ → ℝ≥0∞) : AEMeasurable g ν := measurable_from_top.aemeasurable
  induction k with
  | zero => simp [κ]
  | succ k ih =>
    rw [κ, Measure.lintegral_conv measurable_from_top]
    have inner (x : ℕ) : ∫⁻ y, ((x + y : ℕ) : ℝ≥0∞) ^ 2 ∂C.π =
        (x : ℝ≥0∞) ^ 2 + 2 * ENNReal.ofReal C.m * x + ENNReal.ofReal (C.σ2 + C.m ^ 2) := by
      have e (y : ℕ) : ((x + y : ℕ) : ℝ≥0∞) ^ 2 =
          (x : ℝ≥0∞) ^ 2 + (2 * x * y + (y : ℝ≥0∞) ^ 2) := by push_cast; ring
      simp_rw [e]
      rw [lintegral_add_left measurable_from_top, lintegral_add_left measurable_from_top,
        lintegral_const_mul _ measurable_from_top, C.second_π h2, C.mean_π, (C.first_moment h2).2,
        lintegral_const, measure_univ]
      ring
    simp_rw [inner]
    rw [lintegral_add_left measurable_from_top, lintegral_add_left measurable_from_top,
      lintegral_const_mul _ measurable_from_top, ih, C.mean_κ, (C.first_moment h2).2,
      lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul k.cast_nonneg,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    ring

section growth
variable (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k) (h1 : 1 < C.m)
include h2 h1

lemma real_mean {N : Ω → ℕ} (hN : Measurable N) (ν : Measure Ω) (j : ℕ) :
    ∫ ω, (N ω : ℝ) ^ j ∂ν = (∫⁻ ω, (N ω : ℝ≥0∞) ^ j ∂ν).toReal := by
  have hm : Measurable fun ω => (N ω : ℝ) ^ j :=
    (measurable_from_top (f := fun k : ℕ => (k : ℝ) ^ j)).comp hN
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
    hm.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- `E(Z_{n+1}²) = σ² E(Z_n) + μ² E(Z_n²)`. -/
lemma second_step (n : ℕ) : ∫⁻ ω, (Z ξ (n + 1) ω : ℝ≥0∞) ^ 2 ∂μ =
    ENNReal.ofReal (C.σ2 * C.m ^ n) +
      ENNReal.ofReal (C.m ^ 2) * ∫⁻ ω, (Z ξ n ω : ℝ≥0∞) ^ 2 ∂μ := by
  have m0 := C.m_nonneg
  have v0 := C.σ2_nonneg
  have t := C.transition (n := n) MeasurableSet.univ fun x => (x : ℝ≥0∞) ^ 2
  simp_rw [C.second_κ h2] at t
  rw [C.over_values Set.univ, Measure.restrict_univ] at t
  rw [t]
  have e (k : ℕ) : ENNReal.ofReal (k * C.σ2 + k ^ 2 * C.m ^ 2) =
      ENNReal.ofReal C.σ2 * k + ENNReal.ofReal (C.m ^ 2) * (k : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity) 2,
      ENNReal.ofReal_natCast]
    ring
  simp_rw [e]
  rw [lintegral_add_left ((C.Z_meas' n).const_mul _), lintegral_const_mul _ (C.Z_meas' n),
    lintegral_const_mul _ ((C.Z_meas' n).pow_const 2), C.mean_Z, (C.first_moment h2).2,
    ← ENNReal.ofReal_pow m0, ← ENNReal.ofReal_mul v0]

/-- The normalised size. -/
def W (C : Children ξ μ p) (n : ℕ) (ω : Ω) : ℝ := Z ξ n ω / C.m ^ n

lemma second_finite (n : ℕ) : ∫⁻ ω, (Z ξ n ω : ℝ≥0∞) ^ 2 ∂μ < ∞ := by
  induction n with
  | zero => simp [Z]
  | succ n ih =>
    rw [C.second_step h2 h1]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ih⟩

lemma W_lp (n : ℕ) : MemLp (C.W n) 2 μ := by
  have meas : Measurable (C.W n) := (measurable_from_top.comp (C.Z_meas n)).div_const _
  rw [memLp_two_iff_integrable_sq meas.aestronglyMeasurable]
  have : Integrable (fun ω => (Z ξ n ω : ℝ) ^ 2) μ := by
    refine ⟨((measurable_from_top (f := fun k : ℕ => (k : ℝ) ^ 2)).comp
      (C.Z_meas n)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) (C.second_finite h2 h1 n)
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (this.div_const ((C.m ^ n) ^ 2)).congr (ae_of_all _ fun ω => ?_)
  simp only [W, div_pow]

/-- `(W n)` is a martingale. -/
lemma W_martingale : Martingale C.W C.gen μ := by
  have m0 : 0 < C.m := by linarith
  have int (n) : Integrable (C.W n) μ := (C.W_lp h2 h1 n).integrable one_le_two
  have ad (n) : StronglyMeasurable[C.gen n] (C.W n) :=
    ((measurable_from_top.comp (C.Z_gen n)).div_const _).stronglyMeasurable
  refine martingale_nat ad int fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (C.gen.le n) (int _)
    (fun _ _ _ => (int n).integrableOn) (fun A hA _ => ?_) (ad n).aestronglyMeasurable
  have a := C.real_mean h2 h1 (C.Z_meas (n + 1)) (μ.restrict A) 1
  have b := C.real_mean h2 h1 (C.Z_meas n) (μ.restrict A) 1
  simp only [pow_one] at a b
  rw [C.mean_step hA, ENNReal.toReal_mul, ← b, (C.first_moment h2).2,
    ENNReal.toReal_ofReal m0.le] at a
  simp only [W]
  rw [integral_div, integral_div, a, pow_succ']
  field_simp

/-- `E(W_{n+1}²) = E(W_n²) + σ²/μ^{n+2}`. -/
lemma W_second (n : ℕ) :
    ∫ ω, C.W (n + 1) ω ^ 2 ∂μ = ∫ ω, C.W n ω ^ 2 ∂μ + C.σ2 / C.m ^ (n + 2) := by
  have m0 : 0 < C.m := by linarith
  have v0 := C.σ2_nonneg
  have a := C.real_mean h2 h1 (C.Z_meas (n + 1)) μ 2
  have b := C.real_mean h2 h1 (C.Z_meas n) μ 2
  rw [C.second_step h2 h1, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (C.second_finite h2 h1 n).ne), ENNReal.toReal_mul,
    ← b, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at a
  simp only [W, div_pow]
  rw [integral_div, integral_div, a]
  field_simp
  ring

lemma W_bounded (n : ℕ) : ∫ ω, C.W n ω ^ 2 ∂μ ≤ 1 + C.σ2 * ∑' j : ℕ, (C.m⁻¹) ^ j := by
  have m0 : 0 < C.m := by linarith
  have v0 := C.σ2_nonneg
  have s := summable_geometric_of_lt_one (inv_nonneg.mpr m0.le) (inv_lt_one_of_one_lt₀ h1)
  have e : ∫ ω, C.W n ω ^ 2 ∂μ ≤ 1 + C.σ2 * ∑ j ∈ range n, (C.m⁻¹) ^ j := by
    induction n with
    | zero => simp [W, Z]
    | succ n ih =>
      rw [C.W_second h2 h1, sum_range_succ, mul_add]
      have : C.σ2 / C.m ^ (n + 2) ≤ C.σ2 * (C.m⁻¹) ^ n := by
        rw [div_eq_mul_inv, inv_pow]
        refine mul_le_mul_of_nonneg_left ?_ v0
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1.le (by omega))
      linarith
  refine e.trans ?_
  have := s.sum_le_tsum (range n) fun j _ => by positivity
  gcongr

lemma W_mean (n : ℕ) : ∫ ω, C.W n ω ∂μ = 1 := by
  have := (C.W_martingale h2 h1).setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simp only [setIntegral_univ] at this
  rw [← this]
  simp [W, Z]

/-- `f s = s` has at most one solution below `1`, as `f` is strictly convex. -/
lemma one_solution {s t : ℝ} (hs : 0 ≤ s) (st : s < t) (t1 : t < 1) (fs : f p s = s)
    (ft : f p t = t) : False := by
  -- some `p k` with `k ≥ 2` is positive
  obtain ⟨k, hk, pk⟩ : ∃ k, 2 ≤ k ∧ 0 < p k := by
    by_contra c
    push Not at c
    have : C.m ≤ ∑' k, p k := by
      refine (C.first_moment h2).1.tsum_le_tsum (fun k => ?_) C.total.summable
      by_cases h : 2 ≤ k
      · rw [le_antisymm (c k h) (C.nonneg k), zero_mul]
      · have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        exact mul_le_of_le_one_right (C.nonneg k) this
    rw [C.total.tsum_eq] at this
    linarith
  let a := (1 - t) / (1 - s)
  have s1 : 0 < 1 - s := by linarith
  have a0 : 0 < a := div_pos (by linarith) s1
  have a1 : 0 < 1 - a := by
    have : a < 1 := (div_lt_one s1).mpr (by linarith)
    linarith
  have mix : a * s + (1 - a) * 1 = t := by
    have : a * (1 - s) = 1 - t := div_mul_cancel₀ _ s1.ne'
    linear_combination -this
  have sS := C.f_summable ⟨hs, (st.trans t1).le⟩
  have sT := C.f_summable ⟨(hs.trans_lt st).le, t1.le⟩
  have sum : HasSum (fun k => a * (p k * s ^ k) + (1 - a) * p k) (a * f p s + (1 - a) * 1) :=
    (sS.hasSum.mul_left a).add (C.total.mul_left (1 - a))
  have lt : f p t < a * f p s + (1 - a) * 1 := by
    rw [← sum.tsum_eq]
    have s0 : s ∈ Set.Ici (0 : ℝ) := hs
    have o0 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr zero_le_one
    refine Summable.tsum_lt_tsum (i := k) (fun j => ?_) ?_ sT sum.summable
    · have := (convexOn_pow (𝕜 := ℝ) j).2 s0 o0 a0.le a1.le (by ring)
      simp only [smul_eq_mul, one_pow, mix] at this
      have := mul_le_mul_of_nonneg_left this (C.nonneg j)
      linarith
    · have := (strictConvexOn_pow hk).2 s0 o0 (st.trans t1).ne a0 a1 (by ring)
      simp only [smul_eq_mul, one_pow, mix] at this
      have := mul_lt_mul_of_pos_left this pk
      linarith
  rw [fs, ft, mix] at lt
  exact lt_irrefl _ lt

/-- Step 4. Part (d). -/
lemma stepFour : ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => (Z ξ n ω : ℝ) / C.m ^ n) atTop (𝓝 (Y ω))) ∧
    ∫ ω, Y ω ∂μ = 1 ∧ μ.real {ω | Y ω = 0} = q ξ μ := by
  have m0 : 0 < C.m := by linarith
  obtain ⟨Y, hm, hY, hl, ha⟩ := Square.square (C.W_martingale h2 h1) (C.W_lp h2 h1)
    (C.W_bounded h2 h1)
  have hi := hY.integrable one_le_two
  -- convergence in the mean square gives the mean of the limit
  have one : ∫ ω, Y ω ∂μ = 1 := by
    have le (n : ℕ) : (1 - ∫ ω, Y ω ∂μ) ^ 2 ≤ ∫ ω, (C.W n ω - Y ω) ^ 2 ∂μ := by
      have d := (C.W_lp h2 h1 n).sub hY
      have v := variance_nonneg (C.W n - Y) μ
      rw [variance_eq_sub d] at v
      have e : ∫ ω, (C.W n - Y) ω ∂μ = 1 - ∫ ω, Y ω ∂μ := by
        rw [integral_sub' ((C.W_lp h2 h1 n).integrable one_le_two) hi, C.W_mean h2 h1]
      rw [e] at v
      simpa using v
    have := ge_of_tendsto' hl le
    have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
    linarith
  refine ⟨Y, hm, hi, ha, one, ?_⟩
  let E : Set (ℕ → ℕ) := {x | Tendsto (fun n => (x n : ℝ) / C.m ^ n) atTop (𝓝 0)}
  have hE : MeasurableSet E := measurableSet_tendsto _ fun n =>
    (measurable_from_top (f := fun k : ℕ => (k : ℝ) / C.m ^ n)).comp (measurable_pi_apply n)
  have same : μ.real {ω | Y ω = 0} = μ.real {ω | (fun n => Z ξ n ω) ∈ E} := by
    refine measureReal_congr (ha.mono fun ω h => ⟨fun e => ?_, fun e => ?_⟩)
    · have e : Y ω = 0 := e
      rw [e] at h
      exact h
    · exact tendsto_nhds_unique h e
  -- `W` is `1/μ` times the sum of the variables for the families of the children
  have fixed : f p (μ.real {ω | Y ω = 0}) = μ.real {ω | Y ω = 0} := by
    rw [same, ← C.copies hE (by simp [E]) fun x y => ?_]
    · congr 1
      ext ω
      have e (n : ℕ) : (Z ξ (n + 1) ω : ℝ) / C.m ^ n = C.m * (Z ξ (n + 1) ω / C.m ^ (n + 1)) := by
        rw [pow_succ]; field_simp
      change Tendsto (fun n => (Z ξ (n + 1) ω : ℝ) / C.m ^ n) atTop (𝓝 0) ↔
        Tendsto (fun n => (Z ξ n ω : ℝ) / C.m ^ n) atTop (𝓝 0)
      simp_rw [e]
      rw [← tendsto_add_atTop_iff_nat (f := fun n => (Z ξ n ω : ℝ) / C.m ^ n) 1]
      constructor
      · intro h
        have := h.const_mul (C.m⁻¹)
        simpa [← mul_assoc, inv_mul_cancel₀ m0.ne'] using this
      · intro h
        simpa using h.const_mul C.m
    · have add (n : ℕ) : ((x + y) n : ℝ) / C.m ^ n = x n / C.m ^ n + y n / C.m ^ n := by
        rw [← add_div]; simp
      constructor
      · intro h
        have h : Tendsto (fun n => ((x + y) n : ℝ) / C.m ^ n) atTop (𝓝 0) := h
        simp_rw [add] at h
        exact ⟨squeeze_zero (fun n => by positivity) (fun n => le_add_of_nonneg_right
          (by positivity)) h, squeeze_zero (fun n => by positivity)
          (fun n => le_add_of_nonneg_left (by positivity)) h⟩
      · rintro ⟨a, b⟩
        have := Tendsto.add a b
        rw [add_zero] at this
        exact this.congr fun n => (add n).symm
  have u1 : μ.real {ω | Y ω = 0} < 1 := by
    refine lt_of_le_of_ne measureReal_le_one fun h => ?_
    have ms : MeasurableSet {ω | Y ω = 0} := hm (measurableSet_singleton 0)
    have : ∀ᵐ ω ∂μ, Y ω = 0 := by
      have c := probReal_compl_eq_one_sub (μ := μ) ms
      rw [h, sub_self, measureReal_eq_zero_iff] at c
      exact ae_iff.mpr c
    rw [integral_congr_ae this] at one
    simp at one
  have u0 : 0 ≤ μ.real {ω | Y ω = 0} := measureReal_nonneg
  have q0 := C.stepOne
  refine le_antisymm (not_lt.mp fun c => ?_) (q0.2 ⟨⟨u0, u1.le⟩, fixed⟩)
  exact C.one_solution h2 h1 q0.1.1.1 c u1 q0.1.2 fixed

end growth
end Children

/-- prob.martingales.families.proof. The four statements on a family in which the numbers of
children are independent with the probabilities `p k`, `p 1 ≠ 1`. -/
theorem families (hm : ∀ n i, Measurable (ξ n i)) (hi : iIndepFun (fun j : ℕ × ℕ => ξ j.1 j.2) μ)
    (hp : ∀ n i k, μ.real {ω | ξ n i ω = k} = p k) (h1 : p 1 ≠ 1) :
    IsLeast {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ ∑' k, p k * s ^ k = s} (μ.real {ω | ∃ n, Z ξ n ω = 0}) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => Z ξ n ω) atTop (𝓝 0) ∨ Tendsto (fun n => Z ξ n ω) atTop atTop) ∧
    (μ.real {ω | ∃ n, Z ξ n ω = 0} = 1 ↔ ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) ≤ 1) ∧
    (1 < ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (p k) → (Summable fun k : ℕ => (k : ℝ) ^ 2 * p k) →
      ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => (Z ξ n ω : ℝ) / (∑' k : ℕ, p k * k) ^ n) atTop (𝓝 (Y ω))) ∧
        ∫ ω, Y ω ∂μ = 1 ∧ μ.real {ω | Y ω = 0} = μ.real {ω | ∃ n, Z ξ n ω = 0}) := by
  have C : Children ξ μ p := ⟨hm, hi, hp⟩
  refine ⟨C.stepOne, (C.stepTwo h1).mono fun ω h => h.imp_left fun a => ?_, C.stepThree h1,
    fun hmean h2 => C.stepFour h2 ?_⟩
  · obtain ⟨n, hn⟩ := a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (dead_stays hj hn).symm
  · have : 1 < Children.mean p := hmean
    rw [(C.first_moment h2).2, ← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp this

end Arche.Lessons.Martingales.Families
