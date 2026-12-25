import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.GroupLaws

variable {F : Type*} [Field F] {n : ℕ}

/-- `A` is invertible: some `B` has `AB = BA = I`. -/
def Invertible (A : Matrix (Fin n) (Fin n) F) : Prop := ∃ B, A * B = 1 ∧ B * A = 1

/-- The set `GL_n(F)` as the page defines it. -/
abbrev Invertibles (F : Type*) [Field F] (n : ℕ) := {A : Matrix (Fin n) (Fin n) F // Invertible A}

/-- Uniqueness of the inverse. -/
theorem unique {A B C : Matrix (Fin n) (Fin n) F} (hB : B * A = 1) (hC : A * C = 1) : B = C :=
  calc B = B * (A * C) := by rw [hC, Matrix.mul_one]
    _ = (B * A) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C := by rw [hB, Matrix.one_mul]

/-- Closure: `B⁻¹A⁻¹` is an inverse of `AB`. -/
theorem closed {A B : Matrix (Fin n) (Fin n) F} (hA : Invertible A) (hB : Invertible B) :
    Invertible (A * B) := by
  obtain ⟨A', a, a'⟩ := hA
  obtain ⟨B', b, b'⟩ := hB
  refine ⟨B' * A', ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, b, Matrix.one_mul, a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', a', Matrix.one_mul, b']

/-- grp.linear.general-linear-group.proof-check-the-axioms.

The invertible `n × n` matrices are closed under matrix multiplication, inverses are unique, and
with this operation they form a group whose identity is `I`. -/
theorem group (F : Type*) [Field F] (n : ℕ) :
    (∀ A B : Matrix (Fin n) (Fin n) F, Invertible A → Invertible B → Invertible (A * B)) ∧
    (∀ A : Matrix (Fin n) (Fin n) F, Invertible A → ∃! B, A * B = 1 ∧ B * A = 1) ∧
    ∃ G : Group (Invertibles F n),
      (∀ A B : Invertibles F n, (G.mul A B).val = A.val * B.val) ∧
      G.one.val = 1 ∧
      ∀ A : Invertibles F n, A.val * (G.inv A).val = 1 ∧ (G.inv A).val * A.val = 1 := by
  have one : Invertible (1 : Matrix (Fin n) (Fin n) F) := ⟨1, Matrix.one_mul 1, Matrix.one_mul 1⟩
  let inv (A : Invertibles F n) : Invertibles F n :=
    ⟨A.2.choose, A.val, A.2.choose_spec.2, A.2.choose_spec.1⟩
  refine ⟨fun A B => closed, ?_, ?_⟩
  · rintro A ⟨B, h, h'⟩
    exact ⟨B, ⟨h, h'⟩, fun C hC => unique hC.2 h⟩
  · let G : Group (Invertibles F n) :=
      { mul := fun A B => ⟨A.val * B.val, closed A.2 B.2⟩
        one := ⟨1, one⟩
        inv := inv
        mul_assoc := fun A B C => Subtype.ext (Matrix.mul_assoc _ _ _)
        one_mul := fun A => Subtype.ext (Matrix.one_mul _)
        mul_one := fun A => Subtype.ext (Matrix.mul_one _)
        inv_mul_cancel := fun A => Subtype.ext A.2.choose_spec.2 }
    exact ⟨G, fun _ _ => rfl, rfl, fun A => A.2.choose_spec⟩

end Arche.Lessons.CertFour.LinBasics.GroupLaws
