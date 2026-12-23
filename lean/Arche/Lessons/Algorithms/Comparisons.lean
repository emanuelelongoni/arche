import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The comparison model `comb.algorithms.model` (a). A program may name positions of the input
and ask for the comparison of the numbers that stand there. It never sees a number. -/

namespace Arche.Lessons.Algorithms.Comparisons

/-- A program for numbers `a i`, `i : ι`, with a result in `β`. Its only questions are
comparisons, and the next action depends on the answers `lt`, `eq`, `gt`. -/
inductive Prog (ι β : Type) where
  | done (b : β)
  | ask (i j : ι) (next : Ordering → Prog ι β)

namespace Prog
variable {ι β γ : Type}

/-- First one program, then another that may use its result. -/
def bind : Prog ι β → (β → Prog ι γ) → Prog ι γ
  | .done b, f => f b
  | .ask i j k, f => .ask i j fun o => (k o).bind f

instance : Monad (Prog ι) where
  pure := .done
  bind := bind

/-- The single question which of the numbers at `i` and `j` is smaller. -/
def comp (i j : ι) : Prog ι Ordering := .ask i j .done

/-- The run on the input `a`: the result together with the number of comparisons. -/
noncomputable def run (a : ι → ℝ) : Prog ι β → β × ℕ
  | .done b => (b, 0)
  | .ask i j k => ((run a (k (compare (a i) (a j)))).1, (run a (k (compare (a i) (a j)))).2 + 1)

/-- The result of the run. -/
noncomputable def result (a : ι → ℝ) (P : Prog ι β) : β := (P.run a).1
/-- The number of comparisons in the run. -/
noncomputable def cost (a : ι → ℝ) (P : Prog ι β) : ℕ := (P.run a).2

/-- The list of the questions asked in the run. -/
noncomputable def log (a : ι → ℝ) : Prog ι β → List (ι × ι)
  | .done _ => []
  | .ask i j k => (i, j) :: log a (k (compare (a i) (a j)))

variable (a : ι → ℝ)

theorem length_log (P : Prog ι β) : (P.log a).length = P.cost a := by
  induction P with
  | done b => rfl
  | ask i j k ih => simp only [log, List.length_cons, ih]; rfl

@[simp] theorem result_pure (b : β) : (pure b : Prog ι β).result a = b := rfl
@[simp] theorem cost_pure (b : β) : (pure b : Prog ι β).cost a = 0 := rfl
@[simp] theorem log_pure (b : β) : (pure b : Prog ι β).log a = [] := rfl
@[simp] theorem result_comp (i j : ι) : (comp i j).result a = compare (a i) (a j) := rfl
@[simp] theorem cost_comp (i j : ι) : (comp i j).cost a = 1 := rfl
@[simp] theorem log_comp (i j : ι) : (comp i j).log a = [(i, j)] := rfl

@[simp] theorem result_bind (P : Prog ι β) (f : β → Prog ι γ) :
    (P >>= f).result a = (f (P.result a)).result a := by
  induction P with
  | done b => rfl
  | ask i j k ih => exact ih _

@[simp] theorem cost_bind (P : Prog ι β) (f : β → Prog ι γ) :
    (P >>= f).cost a = P.cost a + (f (P.result a)).cost a := by
  induction P with
  | done b => exact (Nat.zero_add _).symm
  | ask i j k ih =>
    have := ih (compare (a i) (a j))
    change ((k (compare (a i) (a j))) >>= f).cost a + 1 = ((k (compare (a i) (a j))).cost a + 1) + _
    rw [this]; exact Nat.add_right_comm _ _ _

@[simp] theorem log_bind (P : Prog ι β) (f : β → Prog ι γ) :
    (P >>= f).log a = P.log a ++ (f (P.result a)).log a := by
  induction P with
  | done b => rfl
  | ask i j k ih => exact congrArg ((i, j) :: ·) (ih _)

end Prog
end Arche.Lessons.Algorithms.Comparisons
