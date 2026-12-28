import Mathlib

namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Groups

open FreeGroup (of lift lift_apply_of)

private abbrev F (n : ℕ) := FreeGroup (Fin n)

private def embed : F 3 →* F 2 :=
  lift fun i => ((of 0 : F 2) ^ i.val)⁻¹ * of 1 * of 0 ^ i.val

private abbrev State := Fin 3 × F 3

private def shift : Equiv.Perm State where
  toFun s := (s.1 + 1, s.2)
  invFun s := (s.1 - 1, s.2)
  left_inv s := by simp
  right_inv s := by simp

private def recordLetter : Equiv.Perm State where
  toFun s := (s.1, of s.1 * s.2)
  invFun s := (s.1, (of s.1)⁻¹ * s.2)
  left_inv s := by simp
  right_inv s := by simp

private def run : F 3 →* Equiv.Perm State :=
  (lift ![shift, recordLetter]).comp embed

/-- Conjugating the recording move by shifts records the intended letter,
returning to the initial position. -/
private theorem readWord (w : F 3) (v : F 3) : run w (0,v) = (0,w*v) := by
  induction w using FreeGroup.induction_on generalizing v with
  | one => simp
  | of i =>
    simp only [run, MonoidHom.comp_apply, embed, lift_apply_of, map_mul, map_inv, map_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    fin_cases i <;> rfl
  | inv_of i ih =>
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
    simp [ih]
  | mul a b ha hb =>
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]

private theorem distinct : IsEmpty (F 2 ≃* F 3) := by
  let C := Multiplicative (ZMod 2)
  refine ⟨fun e => ?_⟩
  let b : (F 2 →* C) ≃ (F 3 →* C) :=
    ⟨fun f => f.comp e.symm.toMonoidHom, fun g => g.comp e.toMonoidHom,
      fun f => by ext; simp, fun g => by ext; simp⟩
  have h := Nat.card_congr ((FreeGroup.lift.trans b).trans FreeGroup.lift.symm)
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    show Nat.card C = 2 from Nat.card_zmod 2] at h
  norm_num at h

theorem certificate :
    (∃ f : FreeGroup (Fin 2) →* FreeGroup (Fin 3), Function.Injective f) ∧
    (∃ g : FreeGroup (Fin 3) →* FreeGroup (Fin 2), Function.Injective g) ∧
    IsEmpty (FreeGroup (Fin 2) ≃* FreeGroup (Fin 3)) := by
  refine ⟨⟨FreeGroup.map Fin.castSucc, FreeGroup.map_injective (Fin.castSucc_injective 2)⟩,
    ⟨embed, ?_⟩, distinct⟩
  intro x y h
  have e : run x = run y := congrArg (lift ![shift, recordLetter]) h
  have r := readWord x 1
  rw [e, readWord, mul_one, mul_one] at r
  exact (congrArg Prod.snd r).symm

end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Groups
