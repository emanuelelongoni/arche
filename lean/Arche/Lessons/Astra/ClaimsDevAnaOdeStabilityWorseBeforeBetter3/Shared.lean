import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared
noncomputable section

open Set Filter Topology Real

def rhs (b : ℝ → ℝ) (t z : ℝ) := z^2 - z + b t

def angle (b : ℝ → ℝ) (t z : ℝ) :=
  sin z ^ 2 - sin z * cos z + b t * cos z ^ 2

def Scalar (b x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (rhs b t (x t)) (Ici 0) t

structure Flow (b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  init : ∀ a, u a 0 = arctan a
  ode : ∀ a, ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (u a) (angle b t (u a t)) (Ici 0) t
  cont : ∀ t ∈ Ici (0:ℝ), Continuous (fun a => u a t)
  order : ∀ t ∈ Ici (0:ℝ), StrictMono (fun a => u a t)
  unique : ∀ (x : ℝ → ℝ) (T : ℝ), 0 ≤ T →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt x (rhs b t (x t)) (Icc 0 T) t) →
    ∀ t ∈ Icc 0 T, arctan (x t) = u (x 0) t

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared
