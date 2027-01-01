import Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Shared
import Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Cyclic
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Products

open Matrix Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Shared

lemma both (A B : Mat) (a : Scalar (A*B)) (b : Scalar (B*A)) : A*B = B*A := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  have t := trace_mul_comm A B
  rw [hr,hs,trace_smul,trace_smul] at t
  norm_num at t
  rw [hr,hs,show r = s by linarith]

lemma transport (M N : Mat) (P : Matˣ) (h : M*P.val = P.val*N) :
    Scalar M → Scalar N := by
  rintro ⟨c,rfl⟩
  refine ⟨c,?_⟩
  apply P.isUnit.mul_left_cancel
  simpa [Matrix.mul_smul,Matrix.smul_mul] using h.symm

lemma comp_eq (A B : Mat) : companion (A*B) = companion (B*A) := by
  unfold companion
  rw [det_mul,det_mul,mul_comm A.det,trace_mul_comm A B]

lemma reverse_eq (M N : Mat) (P : Matˣ) (h : M*P.val = P.val*N) :
    N * (P⁻¹).val = (P⁻¹).val * M := by
  calc
    _ = (P⁻¹).val * (P.val * N) * (P⁻¹).val := by simp [←mul_assoc]
    _ = _ := by rw [←h]; simp [mul_assoc]

theorem certificate (A B : Mat) :
    (∃ P : Matˣ, B*A = (P⁻¹).val * (A*B) * P.val) ↔
      (Scalar (A*B) ∧ Scalar (B*A)) ∨ (¬ Scalar (A*B) ∧ ¬ Scalar (B*A)) := by
  constructor
  · rintro ⟨P,h⟩
    have e : A*B*P.val = P.val*(B*A) := by
      rw [h]
      simp [←mul_assoc]
    by_cases ha : Scalar (A*B)
    · exact Or.inl ⟨ha, transport _ _ P e ha⟩
    · exact Or.inr ⟨ha, fun hb => ha (transport _ _ P⁻¹ (reverse_eq _ _ P e) hb)⟩
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · exact ⟨1, by simpa using (both A B ha hb).symm⟩
    obtain ⟨U,hu⟩ := Cyclic.cyclic _ ha
    obtain ⟨V,hv⟩ := Cyclic.cyclic _ hb
    rw [comp_eq] at hu
    have q := reverse_eq _ _ V hv
    let P := U*V⁻¹
    have e : A*B*P.val = P.val*(B*A) := by
      change A*B*(U.val*(V⁻¹).val) = U.val*(V⁻¹).val*(B*A)
      rw [← mul_assoc,hu,mul_assoc,q,mul_assoc]
    refine ⟨P,?_⟩
    rw [mul_assoc, e, Units.inv_mul_cancel_left]

end Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Products
