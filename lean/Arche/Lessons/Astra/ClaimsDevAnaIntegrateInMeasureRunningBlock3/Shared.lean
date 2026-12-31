import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
open Set

open MeasureTheory Filter Topology
noncomputable section

inductive Mode where
  | fixed
  | moving
  | circle (start : ℝ)

def power (p : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)^p

def width (m : Mode) (q : ℝ) (n : ℕ) : ℝ :=
  match m with
  | .circle _ => min 1 (power q n)
  | _ => power q n

def H (a q : ℝ) (n : ℕ) := a + ∑ i ∈ Finset.range n, min 1 (power q i)

def block (m : Mode) (q : ℝ) (n : ℕ) : Set ℝ :=
  match m with
  | .fixed => Ico 0 (power q n)
  | .moving => Ico ((n:ℝ)+1) ((n:ℝ)+1+power q n)
  | .circle a => Ico 0 1 ∩ {x | ∃ k : ℤ, x+k ∈ Ico (H a q n) (H a q (n+1))}

def bar (m : Mode) (p q : ℝ) (n : ℕ) := (block m q n).indicator (fun _ => power p n)

def escapes (q : ℝ) : Mode → Prop
  | .fixed => q < 0
  | .moving => True
  | .circle _ => q < -1

def vanishes (m : Mode) (p q : ℝ) :=
  Tendsto (fun n => power p n * width m q n) atTop (𝓝 0)

def tails (m : Mode) (p q : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n, (∫ x in {x | M < bar m p q n x}, bar m p q n x) < ε

lemma positive (p : ℝ) (n : ℕ) : 0 < power p n := by unfold power; positivity

lemma lower {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : 1 ≤ power p n :=
  Real.one_le_rpow (by simp) hp

lemma base_top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
  simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

lemma decay {p : ℝ} (hp : p < 0) : Tendsto (power p) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by linarith : 0 < -p)).comp
    base_top |>.congr
      (by intro n; simp [power])

end

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
