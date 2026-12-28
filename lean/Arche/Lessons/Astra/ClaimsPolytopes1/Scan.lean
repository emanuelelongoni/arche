import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Scan

structure SweepData (V E : Type*) where
  b : V → ℝ
  l : E → V
  r : E → V
  t : E → ℝ
  sep : Function.Injective b
  ord : ∀ e, b (l e) < b (r e)
  uniq : ∀ e f, l e = l f → r e = r f → e = f
  inj : Function.Injective t
  gap : ∀ e v, b (l e) < b v → b v < b (r e) →
    ∀ i j, (l i = v ∨ r i = v) → (l j = v ∨ r j = v) →
      t i ≤ t e → t e ≤ t j → False

end Arche.Lessons.Astra.ClaimsPolytopes1.Scan
