import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Binary

open Matrix Module
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ZMod 2

theorem bound (D : Matrix (Fin n) (Fin n) (ZMod 2)) (h : D ≠ 0) :
    Nat.card (Vec n) = 2^n ∧
    finrank (ZMod 2) (LinearMap.ker D.mulVecLin) < n ∧
    Nat.card { x : Vec n // D *ᵥ x = 0 } ≤ 2^(n-1) := by
  classical
  have ne : LinearMap.ker D.mulVecLin ≠ ⊤ := by
    rw [ne_eq,LinearMap.ker_eq_top]
    intro e
    apply h
    exact Matrix.mulVecLin_injective (by simpa using e)
  have lt : finrank (ZMod 2) (LinearMap.ker D.mulVecLin) < n := by
    simpa using Submodule.finrank_lt ne
  refine ⟨by simp [Nat.card_eq_fintype_card,Vec,ZMod.card],lt,?_⟩
  change Nat.card (LinearMap.ker D.mulVecLin) ≤ _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem repeats (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) (h : A * B ≠ C) (k : ℕ) :
    2^k * Nat.card { x : Fin k → Vec n // ∀ i, A *ᵥ (B *ᵥ x i) = C *ᵥ x i } ≤
      Nat.card (Fin k → Vec n) := by
  obtain ⟨tot,lt,le⟩ := bound (A * B - C) (sub_ne_zero.mpr h)
  have h1 : 2 * Nat.card {x : Vec n // A *ᵥ (B *ᵥ x) = C *ᵥ x} ≤ Nat.card (Vec n) := by
    simp only [sub_mulVec,sub_eq_zero,mulVec_mulVec] at le ⊢
    rw [tot,show (2 : ℕ)^n = 2 * 2^(n-1) by rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ n by omega)]]
    exact Nat.mul_le_mul_left _ le
  let e : {x : Fin k → Vec n // ∀ i, A *ᵥ (B *ᵥ x i) = C *ᵥ x i} ≃
      (Fin k → {x : Vec n // A *ᵥ (B *ᵥ x) = C *ᵥ x}) :=
    ⟨fun x i => ⟨x.val i,x.property i⟩,fun y => ⟨fun i => (y i).val,fun i => (y i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fun,Nat.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left h1 k

end Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Binary
