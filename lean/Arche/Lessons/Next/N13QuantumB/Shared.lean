import Arche.Lessons.Quantum.DeutschJozsa

/-! The coin step at one place, shared by the files of this folder. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2 Arche.Lessons.Quantum.DeutschJozsa

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.Shared

variable {n : ℕ}

/-- The basis vector `e_x`. -/
abbrev e (x : Str n) : Str n → ℂ := Pi.single x 1

/-- `1/√2`. -/
def r : ℂ := ((1 / √2 : ℝ) : ℂ)

theorem r_sq : r * r = 1 / 2 := by
  rw [r, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem r_star : star r = r := by rw [r, Complex.star_def, Complex.conj_ofReal]

/-- `A` takes `e_x` to `(1/√2)(e_{x'} + (-1)^{x_i} e_{x''})`, where `x'` and `x''` agree with `x`
except at the place `i`, and `x'_i = 0`, `x''_i = 1`. -/
def IsCoin (i : Fin n) (A : Op (Str n)) : Prop :=
  ∀ x, A *ᵥ e x =
    r • (e (Function.update x i 0) + (-1 : ℂ) ^ (x i : ℕ) • e (Function.update x i 1))

/-- The matrix of the coin step at the place `i`. -/
def coin (i : Fin n) : Op (Str n) :=
  of fun y x => if ∀ j, j ≠ i → y j = x j then r * (-1) ^ ((x i : ℕ) * (y i : ℕ)) else 0

theorem agree_iff (i : Fin n) (x y : Str n) (b : Fin 2) :
    y = Function.update x i b ↔ (∀ j, j ≠ i → y j = x j) ∧ y i = b := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => Function.update_of_ne hj _ _, Function.update_self _ _ _⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, h j hj]

theorem coin_isCoin (i : Fin n) : IsCoin i (coin i) := by
  intro x
  ext y
  rw [mulVec_single_one, col_apply]
  simp only [coin, of_apply, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, agree_iff]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · obtain b | b : y i = 0 ∨ y i = 1 := by omega
    · simp [b]
    · simp [b]
  · simp [h]

theorem ext_basis {A B : Op (Str n)} (h : ∀ x, A *ᵥ e x = B *ᵥ e x) : A = B := by
  ext y x
  have := congrFun (h x) y
  rwa [mulVec_single_one, mulVec_single_one] at this

theorem coin_unique {i : Fin n} {A : Op (Str n)} (h : IsCoin i A) : A = coin i :=
  ext_basis fun x => (h x).trans (coin_isCoin i x).symm

theorem coin_star (i : Fin n) : (coin i)ᴴ = coin i := by
  ext y x
  simp only [conjTranspose_apply, coin, of_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left h, ite_eq_left fun j hj => (h j hj).symm, star_mul', r_star, star_pow, star_neg,
      star_one, mul_comm (y i : ℕ)]
  · rw [ite_eq_right h, ite_eq_right fun g => h fun j hj => (g j hj).symm, star_zero]

theorem coin_mul_coin (i : Fin n) : coin i * coin i = 1 := by
  refine ext_basis fun x => ?_
  rw [← mulVec_mulVec, coin_isCoin, mulVec_smul, mulVec_add, mulVec_smul, coin_isCoin, coin_isCoin,
    one_mulVec]
  simp only [Function.update_idem, Function.update_self]
  have both (s : ℂ) (u v : Str n → ℂ) :
      r • (r • (u + (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) • v) +
        s • r • (u + (-1 : ℂ) ^ ((1 : Fin 2) : ℕ) • v)) =
      ((1 + s) / 2) • u + ((1 - s) / 2) • v := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    linear_combination (u z + v z + s * (u z - v z)) * r_sq
  rw [both]
  obtain b | b : x i = 0 ∨ x i = 1 := by omega
  · conv_rhs => rw [← Function.update_eq_self i x, b]
    simp [b]
  · conv_rhs => rw [← Function.update_eq_self i x, b]
    simp [b]

theorem coin_unitary (i : Fin n) : (coin i)ᴴ * coin i = 1 := by rw [coin_star, coin_mul_coin]

end Arche.Lessons.Next.N13QuantumB.Shared
