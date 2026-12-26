import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Rectangle

open Matrix

/-- Lift preimages of the standard basis modulo two. The resulting square
product is the identity modulo two, so Cramer gives a common odd denominator. -/
theorem certificate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (h : Submodule.span (ZMod 2) (Set.range (A.map (Int.castRingHom (ZMod 2))).col) = ⊤) :
    ∃ x : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ x = (fun i => (b i : ℚ)) ∧
      ∀ j, Odd (x j).den := by
  let f := Int.castRingHom (ZMod 2)
  let E : Matrix (Fin m) (Fin m) (ZMod 2) := 1
  have onto : Function.Surjective (A.map f).mulVecLin :=
    LinearMap.range_eq_top.mp (by rw [Matrix.range_mulVecLin]; exact h)
  choose v hv using fun j => onto (E.col j)
  let B : Matrix (Fin n) (Fin m) ℤ := Matrix.of fun i j => (v j i).val
  have red : (A * B).map f = E := by
    rw [Matrix.map_mul]
    ext i j
    have col : (fun k => B.map f k j) = v j := by
      funext k
      simp [B, f, ZMod.natCast_zmod_val]
    change (A.map f *ᵥ (fun k => B.map f k j)) i = E i j
    rw [col]
    exact congrFun (hv j) i
  let d := (A * B).det
  have hd : (d : ZMod 2) = 1 := by
    change f (A * B).det = 1
    rw [f.map_det]
    change ((A * B).map f).det = 1
    rw [red, show E = 1 from rfl, Matrix.det_one]
  have nz : (d : ℚ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 from fun e => by simp [e] at hd)
  let u := B *ᵥ (A * B).cramer b
  have hu : A *ᵥ u = d • b := by
    unfold u
    rw [mulVec_mulVec, mulVec_cramer]
  refine ⟨fun j => (u j : ℚ) / d, ?_, ?_⟩
  · funext i
    change (∑ j, (A i j : ℚ) * ((u j : ℚ) / d)) = (b i : ℚ)
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_eq_iff nz, mul_comm (b i : ℚ)]
    have hi : ∑ j, A i j * u j = d * b i := congrFun hu i
    exact_mod_cast hi
  · intro j
    rw [← Rat.divInt_eq_div, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro bad
    have dvd : (2 : ℤ) ∣ d :=
      dvd_trans (by exact_mod_cast bad : (2 : ℤ) ∣ ((Rat.divInt (u j) d).den : ℤ))
        (Rat.den_dvd _ _)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mpr (by simpa using dvd)
    exact one_ne_zero (hd.symm.trans hz)

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Rectangle
