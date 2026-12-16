import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Matrix TensorProduct Arche.Singular

example (x : Fin 3 → ℝ) :
    (!![9, 12, 0; -12, -16, 0] : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ x =
      dualTensorHom ℝ (Fin 3 → ℝ) (Fin 2 → ℝ) (meter ⊗ₜ[ℝ] ((25 : ℝ) • u)) x ∧
    A *ᵥ x = (25 * (v ⬝ᵥ x)) • u := recover x

example : u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = (25 : ℝ) • u ∧
    (∀ y, (∃ x, A *ᵥ x = y) ↔ ∃ r : ℝ, y = r • u) ∧
    (∀ x, A *ᵥ x = 0 ↔ v ⬝ᵥ x = 0) := oneLine

#print axioms Arche.Singular.recover
#print axioms Arche.Singular.oneLine

example : SVD P Q 25 0 ∧ SVD P' Q' 25 0 ∧
    P'ᵀ 1 ≠ Pᵀ 1 ∧ Q'ᵀ 1 ≠ Qᵀ 1 ∧ P'ᵀ 0 = -v ∧ Q'ᵀ 0 = -u := alternatives

example (B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (s d : ℝ) (h : SVD B C s d) :
    s = 25 ∧ d = 0 ∧
    ((Bᵀ 0 = v ∧ Cᵀ 0 = u) ∨ (Bᵀ 0 = -v ∧ Cᵀ 0 = -u)) := forced B C s d h

#print axioms Arche.Singular.alternatives
#print axioms Arche.Singular.forced

example (B : IFrame) (C : OFrame) (hB : Bᵀ * B = 1 ∧ B * Bᵀ = 1)
    (hC : Cᵀ * C = 1 ∧ C * Cᵀ = 1)
    (h : (Bᵀ 0 = v ∧ Cᵀ 0 = u) ∨ (Bᵀ 0 = -v ∧ Cᵀ 0 = -u)) :
    C * (!![25, 0, 0; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℝ) * Bᵀ = A :=
  (complete B C hB hC h).2.2.2.2

example (B : IFrame) (C : OFrame) (s d : ℝ)
    (h : (Bᵀ * B = 1 ∧ B * Bᵀ = 1) ∧ (Cᵀ * C = 1 ∧ C * Cᵀ = 1) ∧
      d ≤ s ∧ 0 ≤ d ∧ C * (!![s, 0, 0; 0, d, 0] : Matrix (Fin 2) (Fin 3) ℝ) * Bᵀ = A) :
    Cᵀ * A * B = D s d ∧ d = 0 := ⟨diagonal B C s d h, silent B C s d h⟩

#print axioms Arche.Singular.complete
#print axioms Arche.Singular.silent

example (n : ℤ) :
    grid n = ![3*n, -4*n] ∧
    A *ᵥ ![-(n : ℝ), n, 0] = (fun i => (grid n i : ℝ)) ∧
    grid n = n • (![3, -4] : Fin 2 → ℤ) ∧
    (fun i => (grid n i : ℝ)) = ((5*n : ℤ) : ℝ) • u ∧ u ⬝ᵥ u = 1 := repairs n

example : grid 1 = ![3, -4] ∧
    ¬ ∃ (a b : ℤ) (r : ℤ → ℤ), a^2 + b^2 = 1 ∧
      ∀ n, grid n = r n • (![a,b] : Fin 2 → ℤ) := obstruction

#print axioms Arche.Singular.repairs
#print axioms Arche.Singular.obstruction

example (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ (0 : ℝ) < 25 ∧
    A *ᵥ x = (3*x 0 + 4*x 1) • (![3,-4] : Fin 2 → ℝ) ∧ A *ᵥ x = (25 * (v ⬝ᵥ x)) • u ∧
    A *ᵥ v = (25 : ℝ) • u ∧ ((∃ z, A *ᵥ z = y) ↔ ∃ r : ℝ, y = r • u) ∧
    (A *ᵥ x = 0 ↔ v ⬝ᵥ x = 0) ∧
    A *ᵥ x = dualTensorHom ℝ In Out (meter ⊗ₜ[ℝ] ((25 : ℝ) • u)) x := link x y

example (B : IFrame) (C : OFrame) (s d : ℝ) :
    (SVD P Q 25 0 ∧ SVD P' Q' 25 0 ∧ P'ᵀ 1 ≠ Pᵀ 1 ∧ Q'ᵀ 1 ≠ Qᵀ 1) ∧
    (SVD B C s d ↔ Frame B ∧ Frame C ∧ s = 25 ∧ d = 0 ∧
      ((Bᵀ 0 = v ∧ Cᵀ 0 = u) ∨ (Bᵀ 0 = -v ∧ Cᵀ 0 = -u))) := drawings B C s d

example (m n : ℤ) :
    A *ᵥ ![-(n : ℝ), n, 0] = (fun i => (grid n i : ℝ)) ∧
    grid n = ![3*n, -4*n] ∧ grid (n + m) = grid n + grid m ∧ grid (m * n) = m • grid n ∧
    (¬ ∃ (a b : ℤ) (r : ℤ → ℤ), a^2 + b^2 = 1 ∧
      ∀ k, grid k = r k • (![a,b] : Fin 2 → ℤ)) ∧
    grid n = n • (![3, -4] : Fin 2 → ℤ) ∧
    (fun i => (grid n i : ℝ)) = ((5*n : ℤ) : ℝ) • u ∧ u ⬝ᵥ u = 1 := workshop m n

#print axioms Arche.Singular.signal
#print axioms Arche.Singular.link
#print axioms Arche.Singular.drawings
#print axioms Arche.Singular.integer
#print axioms Arche.Singular.workshop
