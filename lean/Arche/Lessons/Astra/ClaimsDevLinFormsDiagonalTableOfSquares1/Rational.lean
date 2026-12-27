import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.Rational

private lemma divThree (a b : ℤ) (h : 3 ∣ a^2 + b^2) : 3 ∣ a ∧ 3 ∣ b := by
  have m : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (m _ _ e).1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (m _ _ e).2⟩

private lemma descent (c : ℕ) (hc : 0 < c) (a b : ℤ) (h : a^2 + b^2 = 3*(c : ℤ)^2) :
    False := by
  induction c using Nat.strong_induction_on generalizing a b with
  | ind c ih =>
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := divThree a b ⟨_,h⟩
    have e : (c : ℤ)^2 = 3 * (x^2 + y^2) := by linarith
    have hd : (3 : ℤ) ∣ (c : ℤ) := (divThree c 0 ⟨_,by simpa using e⟩).1
    obtain ⟨k,hk⟩ : 3 ∣ c := by exact_mod_cast hd
    have ht : k < c := by omega
    apply ih k ht (by omega) x y
    rw [hk] at e
    push_cast at e
    linarith

lemma no_three (r s : ℚ) : r^2+s^2 ≠ 3 := by
  intro h
  apply descent (r.den * s.den) (Nat.mul_pos r.den_pos s.den_pos)
    (r.num * s.den) (s.num * r.den)
  suffices ((r.num : ℚ) * s.den)^2 + ((s.num : ℚ) * r.den)^2 =
      3 * ((r.den : ℚ) * s.den)^2 by exact_mod_cast this
  rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
  linear_combination ((r.den : ℚ)*s.den)^2 * h

abbrev V := ℚ × ℚ

def changeBasis : V ≃ₗ[ℚ] V where
  toFun v := (v.1+v.2,v.1-v.2)
  invFun v := ((v.1+v.2)/2,(v.1-v.2)/2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp <;> ring
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def form (a : ℚ) (v : V) : ℚ := a*v.1^2+a*v.2^2

theorem certificate :
    (∀ x y : ℚ, changeBasis (x,y) = (x+y,x-y)) ∧
    (∀ v, form 1 (changeBasis v) = form 2 v) ∧
    ((1 : ℚ)*1 = 1 ∧ (3 : ℚ)*3 = 9 ∧ (9 : ℚ) = 3^2 * (1*1)) ∧
    form 3 (1,0) = 3 ∧
    (∀ r s : ℚ, r^2+s^2 ≠ 3) ∧
    (¬ ∃ e : V ≃ₗ[ℚ] V, ∀ v, form 1 (e v) = form 3 v) ∧
    (¬ ∃ e : V ≃ₗ[ℚ] V, ∀ v, form 3 (e v) = form 1 v) := by
  have no (v : V) : form 1 v ≠ 3 := by simpa [form] using no_three v.1 v.2
  have yes : form 3 (1,0) = 3 := by norm_num [form]
  refine ⟨fun _ _ => rfl, ?_, by norm_num, yes, no_three, ?_, ?_⟩
  · intro v
    change 1 * (v.1+v.2)^2 + 1 * (v.1-v.2)^2 = 2*v.1^2 + 2*v.2^2
    ring
  · rintro ⟨e,h⟩
    exact no _ ((h (1,0)).trans yes)
  · rintro ⟨e,h⟩
    apply no (e.symm (1,0))
    rw [← h, e.apply_symm_apply, yes]

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.Rational
