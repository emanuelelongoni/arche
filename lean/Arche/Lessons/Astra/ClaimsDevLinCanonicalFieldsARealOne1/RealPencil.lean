import Arche.Lessons.Next.LinCanonical.RealSimilar
import Mathlib.FieldTheory.Finite.GaloisField

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne1.RealPencil

open Arche.Lessons.Next.LinCanonical.RealSimilar Matrix

/-- The determinant pencil has only finitely many bad real parameters. The analogous
pencil over the two-element field has no good parameter, even projectively. -/
theorem m1 :
    (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (P : Matrix ι ι ℂ),
      IsUnit P → A.map Complex.ofRealHom * P = P * B.map Complex.ofRealHom →
      let X := P.map Complex.re
      let Y := P.map Complex.im
      P = join X Y ∧ A * X = X * B ∧ A * Y = Y * B ∧
      (∀ r : ℝ, A * (X + r • Y) = (X + r • Y) * B) ∧
      {r : ℝ | ¬ IsUnit (X + r • Y)}.Finite ∧
      ∃ r : ℝ, IsUnit (X + r • Y) ∧ A * (X + r • Y) = (X + r • Y) * B) ∧
    Nat.card (GaloisField 2 2) = 4 ∧
    (∀ (L : Type*) [Field L] [Algebra K L], Nat.card L = 4 →
      ∃ ω : L, ω ^ 2 = ω + 1 ∧
        let P := diagonal ![1, ω, ω ^ 2]
        IsUnit P ∧ 1 * P = P * 1 ∧
        P = X₀.map (algebraMap K L) + ω • Y₀.map (algebraMap K L) ∧
        (∀ X Y : Matrix (Fin 3) (Fin 3) K,
          P = X.map (algebraMap K L) + ω • Y.map (algebraMap K L) →
          ∀ x y : K, ¬ IsUnit (x • X + y • Y))) ∧
    family X₀ Y₀ = Polynomial.X * (1 + Polynomial.X) ∧
    family X₀ Y₀ ≠ 0 ∧ ∀ r : K, (family X₀ Y₀).eval r = 0 := by
  refine ⟨?_, GaloisField.card 2 2 (by decide), ?_, partC.{0, 0, 0, 0}.1⟩
  · intro ι _ _ A B P hP h X Y
    have e : P = join X Y := by
      ext i j
      simp [X, Y, join, mul_comm Complex.I, Complex.re_add_im]
    obtain ⟨all, r, hr⟩ := partA A B P hP h X Y e
    rw [e] at hP h
    obtain ⟨hx, hy⟩ := parts h
    exact ⟨e, hx, hy, all, (real_member hP).2.2.1, r, hr, all r⟩
  · intro L _ _ hL
    obtain ⟨ω, hω, -⟩ := four_elements hL
    obtain ⟨hu, hid, -, hf⟩ := partB hω
    exact ⟨ω, hω, hu, hid, (split hω _ _).mpr ⟨rfl, rfl⟩, hf⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne1.RealPencil
