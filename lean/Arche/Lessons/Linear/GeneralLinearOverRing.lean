import Mathlib

namespace Arche.Lessons.Linear.GeneralLinearOverRing

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

-- quoted-identities: Matrix.det_mul, Matrix.mul_adjugate, Matrix.adjugate_mul.
theorem identities (A : Matrix ι ι R) :
    (∀ B, (A * B).det = A.det * B.det) ∧
    A * A.adjugate = A.det • (1 : Matrix ι ι R) ∧
    A.adjugate * A = A.det • (1 : Matrix ι ι R) :=
  ⟨Matrix.det_mul A, Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

-- unit-determinant
theorem detUnit {A B : Matrix ι ι R} (h : A * B = 1) : IsUnit A.det := by
  have e : A.det * B.det = 1 := by rw [← (identities A).1 B, h, det_one]
  exact ⟨⟨_, B.det, e, (mul_comm _ _).trans e⟩, rfl⟩

-- adjugate-inverse
theorem adjugateInverse (A : Matrix ι ι R) (u : IsUnit A.det) :
    let B := (↑u.unit⁻¹ : R) • A.adjugate
    A * B = 1 ∧ B * A = 1 ∧ ∀ C, C * A = 1 → C = B := by
  let B := (↑u.unit⁻¹ : R) • A.adjugate
  have hu : (↑u.unit⁻¹ : R) * A.det = 1 := u.unit.inv_val
  have ab : A * B = 1 := by
    unfold B
    rw [Matrix.mul_smul, (identities A).2.1, smul_smul, hu, one_smul]
  have ba : B * A = 1 := by
    unfold B
    rw [Matrix.smul_mul, (identities A).2.2, smul_smul, hu, one_smul]
  refine ⟨ab, ba, fun C hc => ?_⟩
  calc
    C = C * (A * B) := by rw [ab, mul_one]
    _ = (C * A) * B := (mul_assoc ..).symm
    _ = B := by rw [hc, one_mul]

-- group: Mathlib Units supplies grp.foundations.units-of-a-monoid.
/-- grp.linear.general-linear-group-over-a-commutative-ring.proof-invert-with-the-adjugate -/
theorem invertWithAdjugate (A : Matrix ι ι R) :
    (IsUnit A ↔ IsUnit A.det) ∧
    (∀ u : IsUnit A.det, let B := (↑u.unit⁻¹ : R) • A.adjugate
      A * B = 1 ∧ B * A = 1 ∧ ∀ C, C * A = 1 → C = B) ∧
    ∃ D : (Matrix ι ι R)ˣ →* Rˣ, ∀ X, (D X).val = X.val.det := by
  refine ⟨⟨?_, ?_⟩, adjugateInverse A, ?_⟩
  · rintro ⟨X, rfl⟩
    exact detUnit X.val_inv
  · intro u
    obtain ⟨ab, ba, _⟩ := adjugateInverse A u
    exact ⟨⟨_, _, ab, ba⟩, rfl⟩
  · exact ⟨{ toFun := fun X => (detUnit X.val_inv).unit
             map_one' := Units.ext Matrix.det_one
             map_mul' := fun X Y => Units.ext ((identities X.val).1 Y.val) }, fun _ => rfl⟩

end Arche.Lessons.Linear.GeneralLinearOverRing
