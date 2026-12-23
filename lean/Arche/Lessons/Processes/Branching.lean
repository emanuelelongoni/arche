import Arche.Lessons.Processes.Shared
import Arche.Lessons.Processes.Generating
import Mathlib.Probability.ConditionalProbability

/-!
Kolmogorov's theorem on critical branching processes. A member of the family has as address the
list `[i₁, …, iₙ]`: child number `iₙ` of child number `iₙ₋₁` of … child number `i₁` of the founder
`[]`. The variable `ξ w` is the number of children of the member with the address `w`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal
namespace Arche.Lessons.Processes.Branching
open Generating
noncomputable section

/-- The number of persons in generation `n`: generation `n + 1` of a family consists of the
generations `n` of the families of the children of the founder. -/
def size : ℕ → (List ℕ → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, x => ∑ i ∈ range (x []), size n fun w => x (i :: w)

/-! ### The tree of the family -/

variable {p : ℕ → ℝ} {v : ℝ} (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The law of the tree: all numbers of children are independent with the distribution `ν`. -/
def tree : Measure (List ℕ → ℕ) := Measure.infinitePi fun _ => ν

/-- The families of the children, with child `i` and the address `w` within its family. -/
def children : Measure (ℕ × List ℕ → ℕ) := Measure.infinitePi fun _ => ν

instance : IsProbabilityMeasure (tree ν) := by unfold tree; infer_instance
instance : IsProbabilityMeasure (children ν) := by unfold children; infer_instance

/-- A founder with `z.1` children together with the families of the children. -/
def join (z : ℕ × (ℕ × List ℕ → ℕ)) : List ℕ → ℕ
  | [] => z.1
  | i :: w => z.2 (i, w)

lemma join_law : Measurable join ∧ (ν.prod (children ν)).map join = tree ν :=
  Shared.split_one ν (a := []) (b := fun k : ℕ × List ℕ => k.1 :: k.2)
    (fun k l e => by simpa [Prod.ext_iff] using e) (fun k => by simp)
    (fun i => by cases i with
      | nil => exact .inl rfl
      | cons i w => exact .inr ⟨(i, w), rfl⟩) (fun _ => rfl) fun _ _ => rfl

lemma size_join (n : ℕ) (z : ℕ × (ℕ × List ℕ → ℕ)) :
    size (n + 1) (join z) = ∑ i ∈ range z.1, size n fun w => z.2 (i, w) := rfl

lemma measurable_size (n : ℕ) : Measurable (size n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : Measurable fun z : ℕ × (List ℕ → ℕ) => ∑ i ∈ range z.1, size n fun w => z.2 (i :: w) :=
      measurable_from_prod_countable_right fun k => Finset.measurable_sum (range k)
        (f := fun i (x : List ℕ → ℕ) => size n fun w => x (i :: w)) fun i _ =>
        ih.comp (measurable_pi_iff.mpr fun w => measurable_pi_apply _)
    exact this.comp (g := fun z : ℕ × (List ℕ → ℕ) => ∑ i ∈ range z.1, size n fun w => z.2 (i :: w))
      (f := fun x => (x [], x)) ((measurable_pi_apply []).prodMk measurable_id)

/-- The families of the children have the same law as the whole family … -/
lemma child_law (i : ℕ) : (children ν).map (fun y w => y (i, w)) = tree ν :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × List ℕ => ν)
    (f := fun w => (i, w)) fun _ _ e => (Prod.ext_iff.mp e).2

/-- … and they are independent. -/
lemma children_indep (k : ℕ) {A : Set (List ℕ → ℕ)} (hA : MeasurableSet A) :
    children ν {y | ∀ i < k, (fun w => y (i, w)) ∈ A} = tree ν A ^ k := by
  have c := Measure.infinitePi_map_curry (ι := ℕ) (κ := List ℕ) fun _ _ => ν
  have r := Measure.infinitePi_pi (μ := fun _ : ℕ => tree ν) (s := range k) (t := fun _ => A)
    fun _ _ => hA
  rw [prod_const, card_range] at r
  rw [← r]
  unfold tree children
  rw [← c, Measure.map_apply (MeasurableEquiv.measurable _)
    (.pi (range k).countable_toSet fun _ _ => hA)]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, mem_coe, mem_range]
  rfl

/-- The family dies out within `n + 1` generations exactly if the families of all children die out
within `n`. -/
lemma extinct_succ (n : ℕ) : tree ν {x | size (n + 1) x = 0} =
    ∑' k, tree ν {x | size n x = 0} ^ k * ν {k} := by
  have m (n : ℕ) : MeasurableSet {x | size n x = 0} := measurable_size n (measurableSet_singleton 0)
  obtain ⟨hj, e⟩ := join_law ν
  rw [← lintegral_countable' fun k => tree ν {x | size n x = 0} ^ k]
  nth_rw 1 [← e]
  rw [Measure.map_apply hj (m _), Measure.prod_apply (hj (m _))]
  refine lintegral_congr fun k => ?_
  rw [← children_indep ν k (m n)]
  congr 1
  ext y
  simp [size_join]

/-- The mean number of persons in generation `n + 1`. -/
lemma mean_succ (n : ℕ) : ∫⁻ x, size (n + 1) x ∂tree ν =
    (∑' k : ℕ, (k : ℝ≥0∞) * ν {k}) * ∫⁻ x, size n x ∂tree ν := by
  have m (n : ℕ) : Measurable fun x => (size n x : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_size n)
  have mc (i : ℕ) : Measurable fun (y : ℕ × List ℕ → ℕ) (w : List ℕ) => y (i, w) :=
    measurable_pi_iff.mpr fun w => measurable_pi_apply _
  obtain ⟨hj, e⟩ := join_law ν
  rw [← lintegral_countable' fun k : ℕ => (k : ℝ≥0∞)]
  nth_rw 1 [← e]
  have mj : Measurable fun z => (size (n + 1) (join z) : ℝ≥0∞) := (m (n + 1)).comp hj
  rw [lintegral_map (m _) hj, lintegral_prod _ mj.aemeasurable,
    ← lintegral_mul_const _ (measurable_of_countable _)]
  refine lintegral_congr fun k => ?_
  simp only [size_join, Nat.cast_sum]
  rw [lintegral_finsetSum _ (f := fun i (y : ℕ × List ℕ → ℕ) => ((size n fun w => y (i, w) : ℕ) : ℝ≥0∞))
    fun i _ => (m n).comp (mc i)]
  have (i : ℕ) : ∫⁻ y, size n (fun w => y (i, w)) ∂children ν = ∫⁻ x, size n x ∂tree ν := by
    rw [← child_law ν i, lintegral_map (m n) (mc i)]
  simp [this]

/-- **Kolmogorov's theorem** (`prob.processes.critical-branching.proof`). The variables `ξ w` are the
numbers of children, one for each possible member `w` of the family; they are independent and have
the distribution `p` with the mean `1` and the variance `v`, `0 < v < ∞`. -/
theorem kolmogorov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : List ℕ → Ω → ℕ}
    (hm : ∀ w, Measurable (ξ w)) (ind : iIndepFun ξ P)
    (law : ∀ w k, P.real {ω | ξ w ω = k} = p k) (h : Critical p v)
    (Z : ℕ → Ω → ℕ) (hZ : ∀ n ω, Z n ω = size n fun w => ξ w ω) :
    Tendsto (fun n : ℕ => n * P.real {ω | 0 < Z n ω}) atTop (𝓝 (2 / v)) ∧
    Tendsto (fun n : ℕ => (∫ ω, (Z n ω : ℝ) ∂P[|{ω | 0 < Z n ω}]) / n) atTop (𝓝 (v / 2)) := by
  have := ind.isProbabilityMeasure
  obtain rfl : Z = fun n ω => size n fun w => ξ w ω := by funext n ω; exact hZ n ω
  let ν := P.map (ξ [])
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm _).aemeasurable).mpr inferInstance
  have hν (k : ℕ) : ν {k} = ENNReal.ofReal (p k) := by
    rw [Measure.map_apply (hm _) (measurableSet_singleton k), ← law [] k, ofReal_measureReal]; rfl
  have same (w) : P.map (ξ w) = ν := by
    refine Measure.ext_of_singleton fun k => ?_
    rw [hν, Measure.map_apply (hm _) (measurableSet_singleton k), ← law w k, ofReal_measureReal]
    rfl
  have mξ : Measurable fun ω w => ξ w ω := measurable_pi_iff.mpr hm
  have L : P.map (fun ω w => ξ w ω) = tree ν := by
    rw [ind.map_fun_eq_infinitePi_map hm]; simp only [same]; rfl
  -- extinction
  let q : ℕ → ℝ := fun n => (tree ν).real {x | size n x = 0}
  have q0 : q 0 = 0 := by simp [q, size]
  have qs (n : ℕ) : q (n + 1) = gen p (q n) := by
    simp only [q, measureReal_def, gen]
    rw [extinct_succ, ENNReal.tsum_toReal_eq fun k =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)]
    refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, hν, ENNReal.toReal_ofReal (h.nonneg k), mul_comm]
  have surv (n : ℕ) : P.real {ω | 0 < size n fun w => ξ w ω} = 1 - q n := by
    have ms : MeasurableSet {x | size n x = 0} := measurable_size n (measurableSet_singleton 0)
    rw [← probReal_compl_eq_one_sub ms, ← L, map_measureReal_apply mξ ms.compl]
    congr 1; ext ω; simp [Nat.pos_iff_ne_zero]
  -- the mean
  have mean (n : ℕ) : ∫⁻ x, size n x ∂tree ν = 1 := by
    induction n with
    | zero => simp [size]
    | succ n ih =>
      rw [mean_succ, ih, mul_one]
      have a (k : ℕ) : (k : ℝ≥0∞) * ν {k} = ENNReal.ofReal (k * p k) := by
        rw [hν, ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast]
      simp only [a]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg k.cast_nonneg (h.nonneg k))
        h.mean.summable, h.mean.tsum_eq, ENNReal.ofReal_one]
  have pos (n : ℕ) : 0 < 1 - q n := sub_pos.mpr (h.mem q0 qs n).2
  have cond (n : ℕ) : ∫ ω, ((size n fun w => ξ w ω : ℕ) : ℝ) ∂P[|{ω | 0 < size n fun w => ξ w ω}] =
      1 / (1 - q n) := by
    have mz : Measurable fun ω => size n fun w => ξ w ω := (measurable_size n).comp mξ
    have me : MeasurableSet {ω | 0 < size n fun w => ξ w ω} := mz measurableSet_Ioi
    have one : ∫ ω, ((size n fun w => ξ w ω : ℕ) : ℝ) ∂P = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Nat.cast_nonneg _)
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp mz).aestronglyMeasurable]
      simp only [ENNReal.ofReal_natCast]
      have := lintegral_map (μ := P) (f := fun x => (size n x : ℝ≥0∞))
        ((measurable_of_countable _).comp (measurable_size n)) mξ
      rw [← this, L, mean, ENNReal.toReal_one]
    rw [ProbabilityTheory.cond, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun ω hω => by simpa [Nat.pos_iff_ne_zero] using hω), one, ENNReal.toReal_inv,
      ← measureReal_def, surv, smul_eq_mul, mul_one, one_div]
  constructor
  · have s := (h.speed q0 qs).inv₀ (by linarith [h.pos] : v / 2 ≠ 0)
    rw [inv_div] at s
    refine s.congr fun n => ?_
    rw [surv]; field_simp
  · refine (h.speed q0 qs).congr fun n => ?_
    rw [cond]
end
end Arche.Lessons.Processes.Branching
