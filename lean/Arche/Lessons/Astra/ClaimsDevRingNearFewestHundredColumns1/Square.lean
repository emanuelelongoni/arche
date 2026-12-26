import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Square

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinant (A : Matrix ι ι ℤ) (diag : ∀ i, Odd (A i i))
    (off : ∀ i j, i ≠ j → Even (A i j)) : Odd A.det := by
  have shadow : A.map (fun x => (x : ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs with h
    · subst j
      exact (diag i).intCast_zmod_two
    · exact (off i j h).intCast_zmod_two
  rw [← ZMod.intCast_eq_one_iff_odd, Int.cast_det, shadow, Matrix.det_one]

theorem oddDen (a d : ℤ) (hd : Odd d) : Odd ((a : ℚ) / d).den := by
  rw [← Rat.divInt_eq_div]
  apply Nat.not_even_iff_odd.mp
  intro h
  have e : (2 : ℤ) ∣ ((Rat.divInt a d).den : ℤ) := by exact_mod_cast even_iff_two_dvd.mp h
  exact Int.not_even_iff_odd.mpr hd (even_iff_two_dvd.mpr (e.trans (Rat.den_dvd a d)))

/-- Cramer's rule with the integer determinants displayed before cancellation. -/
theorem solve (A : Matrix ι ι ℤ) (b : ι → ℤ) (hd : Odd A.det) :
    ∃ x : ι → ℚ, A.map (fun z => (z : ℚ)) *ᵥ x = (fun i => (b i : ℚ)) ∧
      (∀ y : ι → ℚ, A.map (fun z => (z : ℚ)) *ᵥ y = (fun i => (b i : ℚ)) → y = x) ∧
      ∀ i, x i = ((A.updateCol i b).det : ℚ) / A.det ∧ Odd (x i).den := by
  let M := A.map (fun z => (z : ℚ))
  let v : ι → ℚ := fun i => b i
  have ne : M.det ≠ 0 := by
    unfold M
    rw [← Int.cast_det]
    have hn : A.det ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
    exact_mod_cast hn
  let x := M.det⁻¹ • cramer M v
  have sol : M *ᵥ x = v := by
    unfold x
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ ne]
  refine ⟨x, sol, fun y hy => ?_, fun i => ?_⟩
  · exact mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr ne)) (hy.trans sol.symm)
  · have eq : x i = ((A.updateCol i b).det : ℚ) / A.det := by
      unfold x
      rw [Pi.smul_apply, smul_eq_mul, cramer_apply, Int.cast_det, map_updateCol,
        Int.cast_det, div_eq_mul_inv, mul_comm]
      rfl
    exact ⟨eq, eq.symm ▸ oddDen _ _ hd⟩

/-- The opening and “One look at a single point”. -/
theorem certificate :
    (∀ (I : Type*) [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (b : I → ℤ),
      (∀ i, Odd (A i i)) → (∀ i j, i ≠ j → Even (A i j)) →
      Odd A.det ∧ ∃ x : I → ℚ, A.map (fun z => (z : ℚ)) *ᵥ x = (fun i => (b i : ℚ)) ∧
        (∀ y : I → ℚ, A.map (fun z => (z : ℚ)) *ᵥ y = (fun i => (b i : ℚ)) → y = x) ∧
        ∀ i, x i = ((A.updateCol i b).det : ℚ) / A.det ∧ Odd (x i).den) ∧
    (∀ x y : ℚ, (3 * x + 2 * y = 1 ∧ 4 * x + 5 * y = 0) ↔ x = 5/7 ∧ y = -4/7) ∧
    Odd (5/7 : ℚ).den ∧ Odd (-4/7 : ℚ).den := by
  refine ⟨fun _ _ _ A b h k => ⟨determinant A h k, solve A b (determinant A h k)⟩,
    fun x y => ?_, by norm_num, by norm_num⟩
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Square
