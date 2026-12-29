import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Pairs

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Route
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Pairs

/-! Straight motion on successive unit time intervals. -/

def route (v : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => v 0
  | n+1 => fun x => if x ≤ n then route v n x else line (v n) (v (n+1)) (x-n)

lemma start (v : ℕ → ℝ) (n : ℕ) : route v n 0 = v 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [route,ih]

lemma finish (v : ℕ → ℝ) (n : ℕ) : route v n n = v n := by
  cases n with
  | zero => rfl
  | succ n => simp [route,line]

lemma continuous_route (v : ℕ → ℝ) (n : ℕ) : Continuous (route v n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [route]
    refine Continuous.if_le ih ?_ continuous_id continuous_const ?_
    · unfold line
      fun_prop
    · intro x e
      change x = (n:ℝ) at e
      subst x
      simp [finish,line]

def together (a b c d : ℝ) (f g : ℝ → ℝ) (x y : ℝ) :=
  x ∈ Icc a b ∧ y ∈ Icc c d ∧ f x = g y

/-- Concatenation also works for a descending edge. The two affine
restrictions give exactly the same interpolated height. -/
theorem move (s : Refined a b f D H) (r : Refined c d g E H) (w : ℕ → Vertex D E f g)
    (n : ℕ) (links : ∀ i < n, edge (w i) (w (i+1)) ∨ edge (w (i+1)) (w i))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) n) :
    together a b c d f g (route (fst ∘ w) n x) (route (snd ∘ w) n x) := by
  have F (i : ℕ) : fst (w i) ∈ Icc a b := s.mesh.inside _ (w i).val.1.2
  have G (i : ℕ) : snd (w i) ∈ Icc c d := r.mesh.inside _ (w i).val.2.2
  induction n with
  | zero => exact ⟨F 0,G 0,agree (w 0)⟩
  | succ n ih =>
    rw [route,route]
    by_cases h : x ≤ n
    · simp only [h, ↓reduceIte]
      exact ih (fun i hi => links i (Nat.lt_succ_of_lt hi)) ⟨hx.1,h⟩
    simp only [h, ↓reduceIte]
    have ht : x-n ∈ Icc (0:ℝ) 1 := by
      have l := hx.2
      rw [Nat.cast_succ] at l
      constructor <;> linarith
    have e : Adj D (fst (w n)) (fst (w (n+1))) ∧ Adj E (snd (w n)) (snd (w (n+1))) := by
      rcases links n (Nat.lt_succ_self n) with k|k
      · exact ⟨k.1,k.2.1⟩
      · exact ⟨k.1.symm,k.2.1.symm⟩
    refine ⟨line_mem (F n) (F _) ht, line_mem (G n) (G _) ht, ?_⟩
    simp only [Function.comp_apply]
    rw [s.line_eq e.1 ht,r.line_eq e.2 ht,agree (w n),agree (w (n+1))]
end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Route
