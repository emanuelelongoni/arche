import Mathlib

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := sphere (0 : E n) 1
abbrev σ (n : ℕ) := (volume : Measure (E n)).toSphere
abbrev b (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ
def area (n : ℕ) := (σ n).real univ
abbrev Field (n : ℕ) := E n → ℝ → ℝ
abbrev Profile := ℝ → ℝ

variable {n : ℕ}

def mean (h : E n → ℝ) (x : E n) (r : ℝ) : ℝ :=
  (∫ θ : S n, h (x + r • θ.val) ∂σ n) / area n

def N (n : ℕ) := (n-2) / 2
def df (k : ℕ) := (Nat.doubleFactorial k : ℝ)
def lower (m : Profile) (r : ℝ) := deriv m r / r

/-- Literal radial expressions on the positive half-line. -/
def G (n : ℕ) (m : Profile) (r : ℝ) :=
  if Odd n then r^(n-2) * m r else
    ∫ ρ in (0:ℝ)..r, ρ^(n-1) * m ρ / Real.sqrt (r^2 - ρ^2)

def formula (c : ℝ) (h : E n → ℝ) (x : E n) (t : ℝ) :=
  (lower^[N n] (G n (mean h x))) (c*t) / (c * df (n-2))

/-- Weighted dilation averages for the regular formulas. -/
def mix (a : ℝ) (w φ m : Profile) (r : ℝ) :=
  ∫ s in Icc (0:ℝ) a, w s * m (r * φ s)

def base (n : ℕ) (m : Profile) :=
  if Odd n then m else mix (π/2) (fun s => Real.sin s ^ (n-1)) Real.sin m

/-- Strip a factor r² at each stage using the product rule.
The k+1 case starts with power 2k+3. -/
def core : ℕ → Profile → Profile
  | 0,m => fun r => r * m r
  | k+1,m => core k (fun r => (2*(k:ℝ)+3) * m r + r * deriv m r)

def L (n : ℕ) (m : Profile) (r : ℝ) := core (N n) (base n m) r / df (n-2)

def A (n : ℕ) (m : Profile) (r : ℝ) :=
  deriv (deriv m) r + (n-1:ℝ) * mix 1 (fun _ => 1) id (deriv (deriv m)) r

def W (c : ℝ) (h : E n → ℝ) (x : E n) (t : ℝ) := L n (mean h x) (c*t) / c

def dt (u : Field n) : Field n := fun x => deriv (u x)
def dx (i : Fin n) (u : Field n) (x : E n) (t : ℝ) :=
  fderiv ℝ (fun y => u y t) x (b n i)
def lap (u : Field n) (x : E n) (t : ℝ) := ∑ i, dx i (dx i u) x t
def wave (c : ℝ) (f g : E n → ℝ) (x : E n) (t : ℝ) :=
  dt (W c f) x t + W c g x t

abbrev Smooth (u : Field n) := ContDiff ℝ ∞ (uncurry u)
abbrev spacetime (n : ℕ) : Set (E n × ℝ) := univ ×ˢ Ici (0:ℝ)
def C (u : Field n) := ContinuousOn (uncurry u) (spacetime n)

/-- Continuous partial derivatives up to order two. Time derivatives
are taken from the right at zero. v denotes the velocity. The mixed
partials agree. The equation specifies the second time derivative. -/
structure PDE (c : ℝ) (u v : Field n) : Prop where
  cu : C u
  cv : C v
  cx : ∀ i, C (dx i u)
  cxx : ∀ i j, C (dx i (dx j u))
  cxv : ∀ i, C (dx i v)
  space : ∀ t, 0 ≤ t → ContDiff ℝ 2 (fun x => u x t)
  speed : ∀ t, 0 ≤ t → ContDiff ℝ 1 (fun x => v x t)
  time : ∀ x t, 0 ≤ t → HasDerivWithinAt (u x) (v x t) (Ici 0) t
  mixed : ∀ i x t, 0 ≤ t → HasDerivWithinAt (dx i u x) (dx i v x t) (Ici 0) t
  eqn : ∀ x t, 0 ≤ t → HasDerivWithinAt (v x) (c^2 * lap u x t) (Ici 0) t

def Solution (c : ℝ) (f g : E n → ℝ) (u : Field n) :=
  ∃ v, PDE c u v ∧ (∀ x, u x 0 = f x) ∧ (∀ x, v x 0 = g x)

def Supported (R : ℝ) (h : E n → ℝ) := ∀ y, R < ‖y‖ → h y = 0
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared

