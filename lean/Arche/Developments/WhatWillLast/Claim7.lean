import Arche.Lessons.Places.Primitive

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim7

open MvPolynomial Arche.Lessons.Places

/-!
Certificate for the claim `m7` of `dev.nt.padic.hensel.what-will-last`, stated in the section
"Solutions other than zero".
-/

/-- Modulo 9 the three numbers of a solution are divisible by 3. -/
theorem modulo_nine {x y z : ℤ} (h : x ^ 2 + y ^ 2 ≡ 3 * z ^ 2 [ZMOD 9]) :
    3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  obtain ⟨c, hc⟩ := h.dvd
  have h3 : ((x : ZMod 3)) ^ 2 + (y : ZMod 3) ^ 2 = 0 := by
    have : (3 : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨z ^ 2 - 3 * c, by linear_combination -hc⟩
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr this
  obtain ⟨hx, hy⟩ :=
    (by decide : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) _ _ h3
  have hx' : (3 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hx
  have hy' : (3 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hy
  refine ⟨hx', hy', ?_⟩
  obtain ⟨a, rfl⟩ := hx'
  obtain ⟨b, rfl⟩ := hy'
  exact Int.prime_three.dvd_of_dvd_pow (n := 2)
    ⟨a ^ 2 + b ^ 2 + c, by linarith⟩

/-- The polynomial `x ^ 2 + y ^ 2 - 3 z ^ 2`. -/
noncomputable def form : MvPolynomial (Fin 3) ℤ := X 0 ^ 2 + X 1 ^ 2 - C 3 * X 2 ^ 2

/-- All its terms have the degree 2. -/
theorem form_homogeneous : form.IsHomogeneous 2 := by
  have h (i : Fin 3) : (X i ^ 2 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℤ i).pow 2
  exact ((h 0).add (h 1)).sub (by simpa using (isHomogeneous_C (Fin 3) (3 : ℤ)).mul (h 2))

/-- In the 3-adic numbers there is only the solution zero. -/
theorem three_adic {x y z : ℚ_[3]} (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra hne
  have ne : (![x, y, z] : Fin 3 → ℚ_[3]) ≠ 0 := by
    intro e
    exact hne ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
  obtain ⟨w, hw, i, hi⟩ := Primitive.toRemainders form_homogeneous ne
    (by simp [form, h]) 2 (by norm_num)
  have hw' : (9 : ℤ) ∣ w 0 ^ 2 + w 1 ^ 2 - 3 * w 2 ^ 2 := by simpa [form] using hw
  obtain ⟨h0, h1, h2⟩ := modulo_nine (Int.modEq_iff_dvd.mpr hw').symm
  fin_cases i
  · exact hi h0
  · exact hi h1
  · exact hi h2

/-- The claim `m7`. -/
theorem certificate :
    (∀ x y z : ℤ, x ^ 2 + y ^ 2 ≡ 3 * z ^ 2 [ZMOD 9] → 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∧
    (∀ x y z : ℚ_[3], x ^ 2 + y ^ 2 = 3 * z ^ 2 ↔ x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : ℚ, x ^ 2 + y ^ 2 = 3 * z ^ 2 ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  refine ⟨fun x y z => modulo_nine, fun x y z => ⟨three_adic, ?_⟩, fun x y z => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num
  · have h' : (x : ℚ_[3]) ^ 2 + (y : ℚ_[3]) ^ 2 = 3 * (z : ℚ_[3]) ^ 2 := by exact_mod_cast h
    exact_mod_cast three_adic h'
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

end Arche.Developments.WhatWillLast.Claim7
