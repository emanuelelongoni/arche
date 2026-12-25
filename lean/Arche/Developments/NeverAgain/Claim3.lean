import Arche.Lessons.Next.N1Gaussian.Directions

set_option autoImplicit false

namespace Arche.Developments.NeverAgain.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.gauss.directions.never-again`, the section
"Two angles at once" and the proof from memory. It uses the certificate of `ring.gauss.directions`:
the exponents of a direction are unique.
-/

open Complex Arche.Lessons.Next.N1Gaussian.Directions

/-- There is a choice of the `π_p` with `π_5 = 2 + i` and `π_13 = 3 + 2i`. -/
theorem choice : ∃ π, NormChoice π ∧ (∀ h, π ⟨5, h⟩ = ⟨2, 1⟩) ∧ ∀ h, π ⟨13, h⟩ = ⟨3, 2⟩ := by
  obtain ⟨π, hπ⟩ := directions_theorem.1
  refine ⟨fun p => if (p : ℕ) = 5 then ⟨2, 1⟩ else if (p : ℕ) = 13 then ⟨3, 2⟩ else π p,
    fun p => ?_, fun h => by simp, fun h => by simp⟩
  dsimp only
  split_ifs with h h'
  · rw [h]; decide
  · rw [h']; decide
  · exact hπ p

/-- The claim `m3`, for all integers `m` and `n`, negative ones included. -/
theorem certificate :
    (2 + I) * (3 + I) = 5 + 5 * I ∧
    ∀ m n : ℤ, ¬ (m = 0 ∧ n = 0) → ¬ ∃ r : ℝ, (2 + I) ^ m * (3 + 2 * I) ^ n = r := by
  refine ⟨by linear_combination I_sq, ?_⟩
  rintro m n hmn ⟨r, hr⟩
  obtain ⟨π, hπ, h5, h13⟩ := choice
  have p5 : Nat.Prime 5 ∧ 5 % 4 = 1 := by norm_num
  have p13 : Nat.Prime 13 ∧ 13 % 4 = 1 := by norm_num
  have c5 : (π ⟨5, p5⟩ : ℂ) = 2 + I := by rw [h5]; simp [GaussianInt.toComplex_def]
  have c13 : (π ⟨13, p13⟩ : ℂ) = 3 + 2 * I := by rw [h13]; simp [GaussianInt.toComplex_def]
  -- the square of the product has the exponents `2m` and `2n`, and it would be positive
  have e : product π 0 (Finsupp.single ⟨5, p5⟩ m + Finsupp.single ⟨13, p13⟩ n) = r := by
    have := product_add hπ 0 0 (Finsupp.single ⟨5, p5⟩ m) (Finsupp.single ⟨13, p13⟩ n)
    rw [add_zero, product_single, product_single, c5, c13] at this
    exact this.trans hr
  have r0 : r ≠ 0 := fun h => product_ne hπ _ _ (by rw [e, h, ofReal_zero])
  have sq := product_pow hπ 0 (Finsupp.single ⟨5, p5⟩ m + Finsupp.single ⟨13, p13⟩ n) 2
  rw [e, ← ofReal_pow] at sq
  have z := step3 hπ (e := (2 : ℕ) * 0) (sq ▸ SameDir.pos (pow_pos (abs_pos.2 r0) 2 |>.trans_eq
    (sq_abs r)))
  have z := (smul_eq_zero.1 z).resolve_left (by norm_num)
  have x := DFunLike.congr_fun z ⟨5, p5⟩
  have y := DFunLike.congr_fun z ⟨13, p13⟩
  exact hmn (by simpa [Finsupp.single_apply] using And.intro x y)

end Arche.Developments.NeverAgain.Claim3
