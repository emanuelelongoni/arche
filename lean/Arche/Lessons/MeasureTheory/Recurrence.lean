import Mathlib
open scoped Function
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.Recurrence

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ana.measure.recurrence.proof -/
theorem returns [IsFiniteMeasure μ] {T : X → X} (h : MeasurePreserving T μ μ)
    {A : Set X} (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, x ∈ A → ∀ n : ℕ, ∃ k > n, T^[k] x ∈ A := by
  let N := A ∩ ⋂ n : ℕ, (T^[n+1] ⁻¹' A)ᶜ
  have hn : MeasurableSet N :=
    ha.inter (MeasurableSet.iInter fun n => (ha.preimage (h.iterate _).measurable).compl)
  let B := fun i : ℕ => T^[i] ⁻¹' N
  have sep {i j : ℕ} (hij : i < j) : Disjoint (B i) (B j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have bad := mem_iInter.mp hx.2 (j-i-1)
    apply bad
    change T^[j-i-1+1] (T^[i] x) ∈ A
    rw [← Function.iterate_add_apply, show j-i-1+1+i = j by omega]
    exact hy.1
  have zero : μ N = 0 := by
    have d : Pairwise (Disjoint on B) :=
      fun _ _ ne => (lt_or_gt_of_ne ne).elim sep fun e => (sep e).symm
    have fin := measure_ne_top μ (⋃ i, B i)
    rw [measure_iUnion d (fun i => hn.preimage (h.iterate i).measurable)] at fin
    simp only [B, (h.iterate _).measure_preimage hn.nullMeasurableSet] at fin
    exact by_contradiction fun e => fin (ENNReal.tsum_const_eq_top_of_ne_zero e)
  have null : μ (⋃ i, B i) = 0 := measure_iUnion_null fun i =>
    ((h.iterate i).measure_preimage hn.nullMeasurableSet).trans zero
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ ⋃ i, B i from ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using null)] with x hx hxA n
  by_contra! no
  let S := {k : ℕ | T^[k] x ∈ A}
  have fin : S.Finite := (finite_Iic n).subset fun k hk =>
    le_of_not_gt fun e => no k e hk
  obtain ⟨k, hk, last⟩ := fin.bddAbove.exists_isGreatest_of_nonempty ⟨0,hxA⟩
  apply hx
  refine mem_iUnion.mpr ⟨k,hk,mem_iInter.mpr fun i hi => ?_⟩
  change T^[i+1] (T^[k] x) ∈ A at hi
  rw [← Function.iterate_add_apply] at hi
  have : i+1+k ≤ k := last hi
  omega

/-- ana.measure.false-recurrence.witness -/
theorem shift :
    MeasurePreserving (fun x : ℝ => x+1) volume volume ∧
    volume (Ico (0:ℝ) 1) = 1 ∧
    ∀ x ∈ Ico (0:ℝ) 1, ∀ n : ℕ, 0 < n → (fun y : ℝ => y+1)^[n] x ∉ Ico 0 1 := by
  refine ⟨measurePreserving_add_right volume 1, by simp, fun x hx n hn => ?_⟩
  have e : (fun y : ℝ => y+1)^[n] x = x+n := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  rw [e]
  exact fun h => (not_lt_of_ge (show (1:ℝ) ≤ x+n by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [hx.1])) h.2

