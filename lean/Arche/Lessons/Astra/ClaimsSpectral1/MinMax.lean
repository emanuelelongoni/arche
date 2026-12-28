import Arche.Drills.Claims.PerpendicularAxes
import Arche.Lessons.LowerBounds.SignedCube

namespace Arche.Lessons.Astra.ClaimsSpectral1.MinMax
open Arche.Drills.Claims.PerpendicularAxes
open Arche.Lessons.LowerBounds Query SignedCube
open scoped RealInnerProductSpace

theorem halfCube (n : ℕ) (hn : 1 ≤ n) (S : Finset (Cube n)) (h : 2 ^ (n - 1) < S.card) :
    ∃ u ∈ S, √(n : ℝ) ≤ ((S.filter fun v => Neigh u v).card : ℝ) :=
  (SignedCube.certificate n hn).1 S h

variable {m n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

theorem interlacing (hA : A.IsSymm) (e : Fin m ↪ Fin n)
    {l : Fin n → ℝ} {μ : Fin m → ℝ} (hl : Eigenvalues A l) (hμ : Eigenvalues (A.submatrix e e) μ)
    (i : Fin m) :
    let h : m ≤ n := by simpa using Fintype.card_le_of_embedding e
    μ i ≤ l (Fin.castLE h i) ∧ l ⟨i.val + (n-m), by omega⟩ ≤ μ i := by
  intro h
  exact ⟨(interlacing_general hA e hl hμ i (Fin.castLE h i)).1 rfl,
    (interlacing_general hA e hl hμ i ⟨i.val+(n-m), by omega⟩).2 rfl⟩

theorem calm (hA : A.IsSymm) (hB : B.IsSymm) {l μ : Fin n → ℝ}
    (hl : Eigenvalues A l) (hμ : Eigenvalues B μ) {ε : ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |⟪x,Matrix.toEuclideanLin (A-B) x⟫| ≤ ε)
    (i : Fin n) : |l i - μ i| ≤ ε := by
  have hs : (A-B).IsSymm := hA.sub hB
  obtain ⟨d,hd⟩ := (eigenvalues_exist hs).exists
  obtain ⟨q,hq⟩ := hd.basis hs
  have h' : Eigenvalues (B + (A-B)) l := by rwa [add_sub_cancel]
  refine moves_le hB hs hμ hd h' ?_ i
  intro j
  have he := h (q j) (q.orthonormal.1 j)
  rw [hq, real_inner_smul_right, real_inner_self_eq_norm_sq, q.orthonormal.1 j,
    one_pow, mul_one] at he
  exact he

end Arche.Lessons.Astra.ClaimsSpectral1.MinMax
