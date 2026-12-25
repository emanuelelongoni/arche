import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.ana.linearise.symmetric.four-corners`, stated in the note
"Two directions at right angles".

The space is `EuclideanSpace ℝ (Fin n)`. The derivative of `fderiv ℝ f` at `a` is written
`fderiv ℝ (fderiv ℝ f) a`, so `fderiv ℝ (fderiv ℝ f) a h k` is `D²f(a)(h, k)`.
-/

namespace Arche.Developments.FourCorners.Claim9

open Filter Topology Matrix

/-- The step of length 1 along the axis with the number `i`. -/
noncomputable abbrev e {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

/-- The table of the numbers `∂ᵢ∂ⱼf(a)`: first the partial derivative with the number `j`, then of
the result the one with the number `i`. -/
noncomputable def table {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => lineDeriv ℝ (fun x => lineDeriv ℝ f x (e j)) a (e i)

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}

/-- The number `∂ᵢ∂ⱼf(a)` is `D²f(a)(eᵢ, eⱼ)`. -/
theorem table_eq (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hD : DifferentiableAt ℝ (fderiv ℝ f) a) (i j : Fin n) :
    table f a i j = fderiv ℝ (fderiv ℝ f) a (e i) (e j) := by
  have near : (fun x => lineDeriv ℝ f x (e j)) =ᶠ[𝓝 a] fun x => fderiv ℝ f x (e j) :=
    hf.mono fun x hx => hx.lineDeriv_eq_fderiv
  have d := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) a)).congr_of_eventuallyEq near
  rw [table, (d.hasLineDerivAt (e i)).lineDeriv]
  simp

/-- `D²f(a)(h, k)` from the table. -/
theorem second_eq (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hD : DifferentiableAt ℝ (fderiv ℝ f) a) (h k : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ f) a h k = h.ofLp ⬝ᵥ (table f a *ᵥ k.ofLp) := by
  have split (v : EuclideanSpace ℝ (Fin n)) : v = ∑ i, v i • e i := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have right (i : Fin n) : fderiv ℝ (fderiv ℝ f) a (e i) k = ∑ j, table f a i j * k j := by
    conv_lhs => rw [split k]
    simp only [map_sum, map_smul, smul_eq_mul, table_eq hf hD, mul_comm]
  have left : fderiv ℝ (fderiv ℝ f) a h k = ∑ i, h i * fderiv ℝ (fderiv ℝ f) a (e i) k := by
    conv_lhs => rw [split h]
    simp [map_sum]
  rw [left]
  exact Finset.sum_congr rfl fun i _ => by rw [right i]; rfl

/-- The slope along `v`, when one sets out along `u`, has the rate of change `D²f(a)(u, v)`. -/
theorem rate (hD : DifferentiableAt ℝ (fderiv ℝ f) a) (u v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (a + t • u) v) (fderiv ℝ (fderiv ℝ f) a u v) 0 := by
  have d := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v a)).hasLineDerivAt u
  simpa [HasLineDerivAt] using d

/-- The claim `m9`. -/
theorem certificate :
    -- on `ℝⁿ`: the table is symmetric, it has an orthonormal basis of eigenvectors, and
    -- `D²f(a)` is 0 for any two different ones of them
    (∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)),
      (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) → DifferentiableAt ℝ (fderiv ℝ f) a →
      (∀ i j, table f a i j = fderiv ℝ (fderiv ℝ f) a (e i) (e j)) ∧
      (∀ i j, table f a i j = table f a j i) ∧
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℝ),
        (∀ i, table f a *ᵥ (b i).ofLp = c i • (b i).ofLp) ∧
        ∀ i j, i ≠ j → fderiv ℝ (fderiv ℝ f) a (b i) (b j) = 0) ∧
    -- on the plane: two directions at right angles with `D²f(a)(u, v) = 0`; when one sets out along
    -- the one, the slope along the other has the rate of change 0
    (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) → DifferentiableAt ℝ (fderiv ℝ f) a →
      ∃ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
        fderiv ℝ (fderiv ℝ f) a u v = 0 ∧
        HasDerivAt (fun t : ℝ => fderiv ℝ f (a + t • u) v) 0 0 ∧
        HasDerivAt (fun t : ℝ => fderiv ℝ f (a + t • v) u) 0 0) := by
  have main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)),
      (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) → DifferentiableAt ℝ (fderiv ℝ f) a →
      (∀ i j, table f a i j = table f a j i) ∧
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (c : Fin n → ℝ),
        (∀ i, table f a *ᵥ (b i).ofLp = c i • (b i).ofLp) ∧
        ∀ i j, i ≠ j → fderiv ℝ (fderiv ℝ f) a (b i) (b j) = 0 := by
    intro n f a hf hD
    have symm : ∀ i j, table f a i j = table f a j i := fun i j => by
      rw [table_eq hf hD, table_eq hf hD]
      exact second_derivative_symmetric_of_eventually (hf.mono fun x hx => hx.hasFDerivAt)
        hD.hasFDerivAt _ _
    have herm : (table f a).IsHermitian := by
      ext i j
      simpa using symm j i
    refine ⟨symm, herm.eigenvectorBasis, herm.eigenvalues, herm.mulVec_eigenvectorBasis,
      fun i j hij => ?_⟩
    have o : (herm.eigenvectorBasis i).ofLp ⬝ᵥ (herm.eigenvectorBasis j).ofLp = 0 := by
      have := herm.eigenvectorBasis.orthonormal.2 hij.symm
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using this
    rw [second_eq hf hD, herm.mulVec_eigenvectorBasis, dotProduct_smul, o, smul_zero]
  refine ⟨fun n f a hf hD => ⟨table_eq hf hD, main n f a hf hD⟩, fun f a hf hD => ?_⟩
  obtain ⟨-, b, -, -, h⟩ := main 2 f a hf hD
  have h01 := h 0 1 (by decide)
  have h10 := h 1 0 (by decide)
  refine ⟨b 0, b 1, b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.2 (by decide), h01, ?_, ?_⟩
  · simpa only [h01] using rate hD (b 0) (b 1)
  · simpa only [h10] using rate hD (b 1) (b 0)

end Arche.Developments.FourCorners.Claim9
