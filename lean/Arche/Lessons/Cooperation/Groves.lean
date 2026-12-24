import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Payments that make honesty the best policy: the theorem of Groves and Clarke's payments. -/

namespace Arche.Lessons.Cooperation.Groves
open Finset

variable {N X : Type*} [Fintype N] [DecidableEq N]

/-- The sum of the reports of the persons other than `i` at the outcome `x`. -/
def others (b : N → X → ℝ) (i : N) (x : X) : ℝ := ∑ j ∈ univ.erase i, (b j x : ℝ)

/-- The rule `g` chooses for all reports an outcome at which their sum is largest. -/
def IsRule (g : (N → X → ℝ) → X) : Prop := ∀ (b : N → X → ℝ) (x : X), ∑ i, b i x ≤ ∑ i, b i (g b)

/-- The payment `p_i(b) = h_i(b) - ∑_{j ≠ i} b_j(g(b))`. -/
def payment (g : (N → X → ℝ) → X) (h : N → (N → X → ℝ) → ℝ) (b : N → X → ℝ) (i : N) : ℝ :=
  h i b - others b i (g b)

/-- The utility of person `i`, to whom the outcomes are worth `v`, for the reports `b`. -/
def utility (g : (N → X → ℝ) → X) (h : N → (N → X → ℝ) → ℝ) (v : X → ℝ) (b : N → X → ℝ)
    (i : N) : ℝ := v (g b) - payment g h b i

/-- The number `h_i(b)` does not depend on the report of person `i`. -/
def Independent (h : N → (N → X → ℝ) → ℝ) : Prop :=
  ∀ i b c, (∀ j, j ≠ i → b j = c j) → h i b = h i c

/-- Clarke's choice `h_i(b) = max_x ∑_{j ≠ i} b_j(x)`. -/
noncomputable def clarke [Fintype X] [Nonempty X] (i : N) (b : N → X → ℝ) : ℝ :=
  univ.sup' univ_nonempty (others b i)

lemma sum_eq (b : N → X → ℝ) (i : N) (x : X) : ∑ j, b j x = b i x + others b i x :=
  (add_sum_erase univ (fun j => b j x) (mem_univ i)).symm

lemma others_congr {b c : N → X → ℝ} {i : N} (e : ∀ j, j ≠ i → b j = c j) :
    others b i = others c i := by
  funext x
  exact sum_congr rfl fun j hj => by rw [e j (ne_of_mem_erase hj)]

lemma others_update (b : N → X → ℝ) (i : N) (v : X → ℝ) :
    others (Function.update b i v) i = others b i :=
  others_congr fun _ hj => Function.update_of_ne hj _ _

/-- Step 1: the utility is the own worth plus the reports of the others, minus `h_i(b)`. -/
lemma utility_eq (g : (N → X → ℝ) → X) (h : N → (N → X → ℝ) → ℝ) (v : X → ℝ)
    (b : N → X → ℝ) (i : N) :
    utility g h v b i = v (g b) + others b i (g b) - h i b := by
  unfold utility payment; ring

/-- If `i` reports `v`, the chosen outcome maximises `v + ∑_{j ≠ i} b_j`. -/
lemma chosen {g : (N → X → ℝ) → X} (hg : IsRule g) (v : X → ℝ) (b : N → X → ℝ) (i : N) (x : X) :
    v x + others b i x ≤ v (g (Function.update b i v)) +
      others b i (g (Function.update b i v)) := by
  have := hg (Function.update b i v) x
  rwa [sum_eq _ i, sum_eq _ i, others_update, Function.update_self] at this

/-- Step 2: no report is better than the honest one. -/
lemma honest {g : (N → X → ℝ) → X} (hg : IsRule g) {h : N → (N → X → ℝ) → ℝ}
    (hh : Independent h) (v : X → ℝ) (b : N → X → ℝ) (i : N) :
    utility g h v b i ≤ utility g h v (Function.update b i v) i := by
  rw [utility_eq, utility_eq, others_update,
    hh i (Function.update b i v) b fun j hj => Function.update_of_ne hj _ _]
  exact sub_le_sub_right (chosen hg v b i (g b)) _

lemma clarke_independent [Fintype X] [Nonempty X] : Independent (clarke : N → (N → X → ℝ) → ℝ) := by
  intro i b c e
  unfold clarke
  rw [others_congr e]

/-- comb.cooperation.groves.proof: the theorem of Groves (a) and Clarke's payments (b). -/
theorem groves [Fintype X] [Nonempty X] (g : (N → X → ℝ) → X) (hg : IsRule g) :
    (∀ h : N → (N → X → ℝ) → ℝ, Independent h → ∀ (v : N → X → ℝ) (b : N → X → ℝ) (i : N),
      utility g h (v i) b i ≤ utility g h (v i) (Function.update b i (v i)) i) ∧
    Independent (clarke : N → (N → X → ℝ) → ℝ) ∧
    (∀ (b : N → X → ℝ) (i : N), 0 ≤ payment g clarke b i) ∧
    (∀ (v : N → X → ℝ) (b : N → X → ℝ) (i : N), (∀ x, 0 ≤ v i x) → b i = v i →
      0 ≤ utility g clarke (v i) b i) := by
  refine ⟨fun h hh v b i => honest hg hh (v i) b i, clarke_independent, fun b i => ?_, ?_⟩
  · exact sub_nonneg.mpr (le_sup' (others b i) (mem_univ (g b)))
  · intro v b i pos e
    obtain ⟨z, -, hz⟩ := exists_mem_eq_sup' (univ_nonempty (α := X)) (others b i)
    have best := hg b z
    rw [sum_eq b i, sum_eq b i, e] at best
    rw [utility_eq]
    have : clarke i b = others b i z := hz
    have := pos z
    linarith

end Arche.Lessons.Cooperation.Groves
