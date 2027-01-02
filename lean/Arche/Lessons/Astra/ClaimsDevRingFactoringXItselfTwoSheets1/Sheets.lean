import Arche.Lessons.Next.N1Factoring.XItself

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Sheets

open Polynomial Arche.Lessons.Next.N1Factoring.XItself

private lemma constant_factor {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.natDegree = 0) (hd : p ∣ X) : IsUnit p := by
  rw [eq_C_of_natDegree_eq_zero hp] at hd ⊢
  have h := (C_dvd_iff_dvd_coeff _ _).mp hd 1
  rw [coeff_X_one] at h
  exact (isUnit_iff_dvd_one.mpr h).map C

private lemma domain {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (h : X = f * g) : IsUnit f ∨ IsUnit g := by
  have hn : f * g ≠ 0 := h ▸ X_ne_zero
  have hd := natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [← h, natDegree_X] at hd
  rcases (show f.natDegree = 0 ∨ g.natDegree = 0 by omega) with hf | hg
  · exact Or.inl (constant_factor hf ⟨g, h⟩)
  · exact Or.inr (constant_factor hg ⟨f, h.trans (mul_comm f g)⟩)

noncomputable def modTwo := mapRingHom (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2))
noncomputable def modThree := mapRingHom (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3))

theorem sheets :
    (3 * X + 4 : (ZMod 6)[X]) * (4 * X + 3) = X ∧
    modTwo (3 * X + 4) = X ∧ modTwo (4 * X + 3) = 1 ∧
    modThree (3 * X + 4) = 1 ∧ modThree (4 * X + 3) = X ∧
    ¬ IsUnit (3 * X + 4 : (ZMod 6)[X]) ∧ ¬ IsUnit (4 * X + 3 : (ZMod 6)[X]) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (f g : R[X]), X = f * g → IsUnit f ∨ IsUnit g) := by
  have two : modTwo (3 * X + 4) = X ∧ modTwo (4 * X + 3) = 1 := by
    have a : (3 : (ZMod 2)[X]) = 1 := by
      rw [← map_ofNat C 3, show (3 : ZMod 2) = 1 by decide, C_1]
    have b : (4 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 4, show (4 : ZMod 2) = 0 by decide, C_0]
    have h : modTwo X = X := map_X _
    simp only [_root_.map_add, _root_.map_mul, map_ofNat, h, a, b, one_mul, zero_mul,
      zero_add, add_zero, and_self]
  have three : modThree (3 * X + 4) = 1 ∧ modThree (4 * X + 3) = X := by
    have a : (3 : (ZMod 3)[X]) = 0 := by
      rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, C_0]
    have b : (4 : (ZMod 3)[X]) = 1 := by
      rw [← map_ofNat C 4, show (4 : ZMod 3) = 1 by decide, C_1]
    have h : modThree X = X := map_X _
    simp only [_root_.map_add, _root_.map_mul, map_ofNat, h, a, b, one_mul, zero_mul,
      zero_add, add_zero, and_self]
  refine ⟨?_, two.1, two.2, three.1, three.2, ?_, ?_, fun _ _ _ => domain⟩
  · have h : (6 : (ZMod 6)[X]) = 0 := by
      rw [← map_ofNat C 6, show (6 : ZMod 6) = 0 by decide, C_0]
    linear_combination (2 * X ^ 2 + 4 * X + 2) * h
  · intro hu
    exact not_unit (two.1 ▸ hu.map modTwo)
  · intro hu
    exact not_unit (three.2 ▸ hu.map modThree)

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Sheets
