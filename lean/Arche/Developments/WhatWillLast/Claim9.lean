import Arche.Lessons.Padic.Squares

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim9

open Polynomial Arche.Lessons.Padic

/-!
Certificate for the claim `m9` of `dev.nt.padic.hensel.what-will-last`, the exercise "Cubes at three".

The remainder of a 3-adic integer modulo 9 is its image under `PadicInt.toZModPow 2`, an element of
`ZMod (3 ^ 2)`.
-/

/-- The size of 3 is one third. -/
theorem norm_three : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 3)

/-- Hensel's lemma for `x ^ 3 - u`: a unit `a` with `27 ∣ a ^ 3 - u` is good enough. -/
theorem lift {u a : ℤ_[3]} (ha : ‖a‖ = 1) (h : (27 : ℤ_[3]) ∣ a ^ 3 - u) :
    ∃ b : ℤ_[3], b ^ 3 = u := by
  let f : ℤ_[3][X] := X ^ 3 - C u
  have v (x : ℤ_[3]) : f.eval x = x ^ 3 - u := by simp [f]
  have d : ‖f.derivative.eval a‖ = 1 / 3 := by
    rw [show f.derivative.eval a = 3 * a ^ 2 by simp [f]; left; norm_num,
      norm_mul, norm_pow, ha, norm_three]
    norm_num
  have le := (Hensel.boundDvd 3 (a ^ 3 - u)).mpr (by norm_num; exact h)
  rw [Nat.cast_ofNat, norm_three] at le
  obtain ⟨b, ⟨hb, -⟩, -⟩ := Hensel.newton f a (by
    rw [v, d]; exact le.trans_lt (by norm_num))
  exact ⟨b, sub_eq_zero.mp (by rw [← v]; exact hb)⟩

/-- A 3-adic integer that is 1 modulo 9 is a third power: one of 1, 4, 7 is a good start. -/
theorem cube_of_one {u : ℤ_[3]} (h : PadicInt.toZModPow 2 u = 1) : ∃ b : ℤ_[3], b ^ 3 = u := by
  obtain ⟨y, hy⟩ := (Hensel.modPow 2 u 1).mp (by rw [h, map_one])
  have unit (a : ℕ) (ha : Nat.Coprime 3 a) : ‖(a : ℤ_[3])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr ha
  have cases := (by decide : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2) (PadicInt.toZMod y)
  push_cast at hy
  rcases cases with t | t | t
  · obtain ⟨w, hw⟩ := (Hensel.residue y 0).mp (by rw [t, map_zero])
    push_cast at hw
    exact lift (a := (1 : ℕ)) (unit 1 (by norm_num))
      ⟨-w, by push_cast; linear_combination -hy - 9 * hw⟩
  · obtain ⟨w, hw⟩ := (Hensel.residue y 1).mp (by rw [t, map_one])
    push_cast at hw
    exact lift (a := (4 : ℕ)) (unit 4 (by norm_num))
      ⟨2 - w, by push_cast; linear_combination -hy - 9 * hw⟩
  · obtain ⟨w, hw⟩ := (Hensel.residue y 2).mp (by rw [t, map_ofNat])
    push_cast at hw
    exact lift (a := (7 : ℕ)) (unit 7 (by norm_num))
      ⟨12 - w, by push_cast; linear_combination -hy - 9 * hw⟩

/-- The claim `m9`. -/
theorem certificate (u : ℤ_[3]) (hu : IsUnit u) :
    (∃ b : ℤ_[3], b ^ 3 = u) ↔
      PadicInt.toZModPow 2 u = 1 ∨ PadicInt.toZModPow 2 u = -1 := by
  constructor
  · rintro ⟨b, rfl⟩
    have h := hu.map (PadicInt.toZModPow 2)
    rw [map_pow] at h ⊢
    exact (by decide : ∀ t : ZMod (3 ^ 2), IsUnit (t ^ 3) → t ^ 3 = 1 ∨ t ^ 3 = -1) _ h
  · rintro (h | h)
    · exact cube_of_one h
    · obtain ⟨b, hb⟩ := cube_of_one (u := -u) (by rw [map_neg, h, neg_neg])
      exact ⟨-b, by rw [Odd.neg_pow (by decide), hb, neg_neg]⟩

end Arche.Developments.WhatWillLast.Claim9
