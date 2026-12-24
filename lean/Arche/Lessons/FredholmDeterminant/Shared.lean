import Arche.Lessons.FredholmOperators.Trace

/-!
Definitions of ana.fredholm.trace-norm and ana.fredholm.determinant. An operator is a bounded
linear map `H →L[ℂ] H` on a complex Hilbert space of any dimension; the countable dense subset
of the text is not needed.
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace Arche.Lessons.FredholmDeterminant
open FredholmOperators FredholmOperators.HilbertSchmidt FredholmOperators.Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- The numbers `∑ ‖A_r‖₂ ‖B_r‖₂` for all ways to write `T = ∑ A_r B_r` as a finite sum of
products of Hilbert–Schmidt operators. -/
def sums (T : H →L[ℂ] H) : Set ℝ :=
  {s | ∃ (n : ℕ) (A B : Fin n → H →L[ℂ] H), (∀ r, IsHS (A r) ∧ IsHS (B r)) ∧
    T = ∑ r, A r * B r ∧ s = ∑ r, hsNorm (A r) * hsNorm (B r)}

/-- ana.fredholm.trace-norm: the norm `‖T‖₁`, the greatest lower bound of these numbers. -/
def traceNorm (T : H →L[ℂ] H) : ℝ := sInf (sums T)

/-- ana.fredholm.determinant (a): the number `det(1+F)` for an operator `F` of finite rank, the
determinant of the map `1+F` on the image of `F`. (Note: the argument is `F`, not `1+F`.) -/
def detFin (F : H →L[ℂ] H) : ℂ :=
  LinearMap.det (LinearMap.id + (F.toLinearMap.restrict fun x _ => ⟨x, rfl⟩ :
    F.range →ₗ[ℂ] F.range))

/-- The operators of finite rank near `T` in the norm `‖·‖₁`. -/
def approx (T : H →L[ℂ] H) : Filter (H →L[ℂ] H) :=
  comap (fun F => traceNorm (F - T)) (𝓝 0) ⊓ 𝓟 {F | FiniteRank F}

/-- ana.fredholm.determinant (b): the number `det(1+T)` for a trace class operator `T`, the limit
of `det(1+F)` for operators `F` of finite rank with `‖F - T‖₁ → 0`.
(Note: the argument is `T`, not `1+T`.) -/
def det (T : H →L[ℂ] H) : ℂ := limUnder (approx T) detFin

/-- The span of the basis vectors `e i` with `i ∈ s`. -/
def basisSpan (e : HilbertBasis ι ℂ H) (s : Finset ι) : Submodule ℂ H :=
  Submodule.span ℂ (e '' (s : Set ι))

omit [CompleteSpace H] in
instance (e : HilbertBasis ι ℂ H) (s : Finset ι) : FiniteDimensional ℂ (basisSpan e s) :=
  FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image e)

/-- The perpendicular projection to the span of the `e i` with `i ∈ s`. -/
def proj (e : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H := (basisSpan e s).starProjection

end Arche.Lessons.FredholmDeterminant
