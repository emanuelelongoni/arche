import Arche.Lessons.Next.N4Functions.NormalTests
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-! The closed sets that are the zeros of a continuous function, in normal and in metric spaces. -/

namespace Arche.Lessons.Next.N4Functions.ZeroSet
open Set Topology NormalTests

universe u

/-- The set is an intersection of countably many open sets. -/
def Countably {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ A = ⋂ n, U n

/-- There is a continuous function to `[0,1]` that is 0 on `A` and nowhere else. -/
def Zeros {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, f x = 0 ↔ x ∈ A

section
variable {X : Type u} [TopologicalSpace X]

/-- Step 1. The set of the zeros is the intersection of the sets where `|f| < 1/n`. -/
theorem part_a {f : X → ℝ} (hf : Continuous f) : Countably {x | f x = 0} := by
  refine ⟨fun n => {x | |f x| < 1 / ((n : ℝ) + 1)}, fun n => isOpen_lt hf.abs continuous_const, ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro h n
    rw [h, abs_zero]; exact Nat.one_div_pos_of_nat
  · intro h
    by_contra h0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
    exact lt_asymm (h n) hn

/-- Step 2. A series of functions, one for each open set. -/
theorem part_b [NormalSpace X] {A : Set X} (hA : IsClosed A) (h : Countably A) : Zeros A := by
  obtain ⟨U, oU, hU⟩ := h
  have sep (n : ℕ) := functions A (U n)ᶜ hA (oU n).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (hU ▸ iInter_subset U n))
  choose f hf hI h0 h1 using sep
  have geo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    simpa [pow_succ, div_eq_mul_inv] using hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  have pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have bound (n : ℕ) (x : X) : (1 / 2 : ℝ) ^ (n + 1) * f n x ≤ (1 / 2) ^ (n + 1) :=
    mul_le_of_le_one_right (pos n).le (hI n x).2
  have nonneg (n : ℕ) (x : X) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * f n x :=
    mul_nonneg (pos n).le (hI n x).1
  have sm (x : X) : Summable fun n => (1 / 2 : ℝ) ^ (n + 1) * f n x :=
    Summable.of_nonneg_of_le (nonneg · x) (bound · x) geo.summable
  refine ⟨fun x => ∑' n, (1 / 2 : ℝ) ^ (n + 1) * f n x, ?_, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · -- the series converges uniformly
    refine continuous_tsum (fun n => continuous_const.mul (hf n)) geo.summable fun n x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg n x)]
    exact bound n x
  · exact tsum_nonneg (nonneg · x)
  · exact ((sm x).tsum_le_tsum (bound · x) geo.summable).trans_eq geo.tsum_eq
  · intro hx
    by_contra hxA
    rw [hU, mem_iInter, not_forall] at hxA
    obtain ⟨n, hn⟩ := hxA
    have := (sm x).le_tsum n fun m _ => nonneg m x
    rw [show ∑' n, (1 / 2 : ℝ) ^ (n + 1) * f n x = 0 from hx, h1 n x hn, mul_one] at this
    exact this.not_gt (pos n)
  · intro hx
    simp [h0 _ x hx]

/-- Step 3. The quotient `f / (f + g)`. -/
theorem part_c {A B : Set X} (dis : Disjoint A B) (hA : Zeros A) (hB : Zeros B) :
    ∃ q : X → ℝ, Continuous q ∧ (∀ x, q x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, q x = 0 ↔ x ∈ A) ∧ ∀ x, q x = 1 ↔ x ∈ B := by
  obtain ⟨f, hf, fI, f0⟩ := hA
  obtain ⟨g, hg, gI, g0⟩ := hB
  have pos (x : X) : 0 < f x + g x := by
    refine (add_nonneg (fI x).1 (gI x).1).lt_of_ne' fun h => ?_
    have h1 := (fI x).1
    have h2 := (gI x).1
    exact disjoint_left.1 dis ((f0 x).1 (by linarith)) ((g0 x).1 (by linarith))
  refine ⟨fun x => f x / (f x + g x), hf.div (hf.add hg) fun x => (pos x).ne', fun x =>
    ⟨div_nonneg (fI x).1 (pos x).le, (div_le_one (pos x)).2 (by linarith [(gI x).1])⟩,
    fun x => ?_, fun x => ?_⟩
  · rw [div_eq_zero_iff, or_iff_left (pos x).ne', f0]
  · rw [div_eq_one_iff_eq (pos x).ne', left_eq_add, g0]
end

/-- Step 4. In a metric space take the points at a distance less than `1/n` from `A`. -/
theorem metric {X : Type u} [MetricSpace X] {A : Set X} (hA : IsClosed A) : Countably A := by
  refine ⟨fun n => ⋃ a ∈ A, Metric.ball a (1 / ((n : ℝ) + 1)),
    fun n => isOpen_biUnion fun _ _ => Metric.isOpen_ball, Subset.antisymm ?_ ?_⟩
  · exact fun x hx => mem_iInter.2 fun n =>
      mem_biUnion hx (Metric.mem_ball_self Nat.one_div_pos_of_nat)
  · intro x hx
    rw [← hA.closure_eq, Metric.mem_closure_iff]
    intro e he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (mem_iInter.1 hx n)
    exact ⟨a, ha, (Metric.mem_ball.1 hxa).trans hn⟩

/-- `x.top.functions.zero-set.solution`. The four parts. -/
theorem solution :
    (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (A : Set X), IsClosed A →
      (∀ f : X → ℝ, Continuous f → A = {x | f x = 0} → Countably A) ∧
      (Countably A → Zeros A) ∧
      ∀ B : Set X, IsClosed B → Disjoint A B → Countably A → Countably B →
        ∃ q : X → ℝ, Continuous q ∧ (∀ x, q x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x, q x = 0 ↔ x ∈ A) ∧ ∀ x, q x = 1 ↔ x ∈ B) ∧
    ∀ (X : Type u) [MetricSpace X] (A : Set X), IsClosed A → Countably A ∧ Zeros A :=
  ⟨fun _ _ _ _ hA => ⟨fun _ hf h => h ▸ part_a hf, part_b hA,
    fun _ hB dis h1 h2 => part_c dis (part_b hA h1) (part_b hB h2)⟩,
    fun _ _ _ hA => ⟨metric hA, part_b hA (metric hA)⟩⟩

end Arche.Lessons.Next.N4Functions.ZeroSet
