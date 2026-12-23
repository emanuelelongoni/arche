import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! Closed sets in affine and projective space, as in the atoms `geo.varieties.affine` and
`geo.varieties.projective`. Projective space over the index set `σ` is `ℙ K (σ → K)`; the atoms
have `σ = Fin (n+1)`. -/

namespace Arche.Lessons.Varieties.Shared

open MvPolynomial LinearAlgebra.Projectivization

variable {K σ τ : Type*} [Field K]

/-- The set of common zeros in affine space. -/
def zeros (J : Set (MvPolynomial σ K)) : Set (σ → K) := {x | ∀ f ∈ J, eval x f = 0}

/-- A closed set of affine space. -/
def Closed (X : Set (σ → K)) : Prop := ∃ J : Set (MvPolynomial σ K), X = zeros J

/-- The polynomial `f` is zero on the line `P`. For a form this is asked at one vector or at all. -/
def ZeroAt (f : MvPolynomial σ K) (P : ℙ K (σ → K)) : Prop := eval P.rep f = 0

/-- The projective set of common zeros. -/
def projZeros (J : Set (MvPolynomial σ K)) : Set (ℙ K (σ → K)) := {P | ∀ f ∈ J, ZeroAt f P}

/-- A closed set of projective space: the common zeros of a set of forms. -/
def ProjClosed (Z : Set (ℙ K (σ → K))) : Prop :=
  ∃ J : Set (MvPolynomial σ K), (∀ f ∈ J, ∃ d, f.IsHomogeneous d) ∧ Z = projZeros J

theorem eval_smul_form {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (c : K)
    (x : σ → K) : eval (c • x) f = c ^ d * eval x f :=
  hf.eval_smul c x

theorem zeroAt_mk {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (x : σ → K)
    (hx : x ≠ 0) : ZeroAt f (Projectivization.mk K x hx) ↔ eval x f = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  rw [ZeroAt, ← ha, Units.smul_def, eval_smul_form hf]
  simp

/-- Homogeneous in the first group of variables, of degree `a`. -/
def FormX (a : ℕ) (f : MvPolynomial (σ ⊕ τ) K) : Prop :=
  f.IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun _ => 0) : σ ⊕ τ → ℕ) a

/-- Homogeneous in the second group of variables, of degree `b`. -/
def FormY (b : ℕ) (f : MvPolynomial (σ ⊕ τ) K) : Prop :=
  f.IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1) : σ ⊕ τ → ℕ) b

/-- A closed set in `ℙ^m × K^n`: given by polynomials that are homogeneous in `x`. -/
def MixClosed (Z : Set (ℙ K (σ → K) × (τ → K))) : Prop :=
  ∃ J : Set (MvPolynomial (σ ⊕ τ) K), (∀ f ∈ J, ∃ a, FormX a f) ∧
    Z = {P | ∀ f ∈ J, eval (Sum.elim P.1.rep P.2) f = 0}

/-- A closed set in `ℙ^m × ℙ^n`: given by polynomials homogeneous in `x` and in `y`. -/
def BiClosed (Z : Set (ℙ K (σ → K) × ℙ K (τ → K))) : Prop :=
  ∃ J : Set (MvPolynomial (σ ⊕ τ) K), (∀ f ∈ J, ∃ a b, FormX a f ∧ FormY b f) ∧
    Z = {P | ∀ f ∈ J, eval (Sum.elim P.1.rep P.2.rep) f = 0}

end Arche.Lessons.Varieties.Shared
