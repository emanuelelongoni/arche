import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Minimum

theorem certificate {R : Type*} [CommRing R] [Nontrivial R] (nf : ¬ IsField R)
    (s : {a : R // a ≠ 0} → ℕ)
    (div : ∀ b a : R, ∀ ha : a ≠ 0, ∃ q : R, b - q*a = 0 ∨
      ∃ h : b - q*a ≠ 0, s ⟨b - q*a,h⟩ < s ⟨a,ha⟩) :
    ∃ z : R, z ≠ 0 ∧ ¬ IsUnit z ∧
      ∀ b : R, ∃ r : R, (r = 0 ∨ IsUnit r) ∧ z ∣ b-r := by
  classical
  have start : ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x := by
    by_contra! h
    exact nf ⟨⟨1,0,one_ne_zero⟩,mul_comm,fun {a} ha => (h a ha).exists_right_inv⟩
  let p := fun n => ∃ x : {x : R // x ≠ 0}, ¬ IsUnit x.val ∧ s x = n
  have someSize : ∃ n, p n := by
    obtain ⟨x,hx,hu⟩ := start
    exact ⟨_,⟨x,hx⟩,hu,rfl⟩
  obtain ⟨z,hu,hz⟩ := Nat.find_spec someSize
  refine ⟨z.val,z.property,hu,fun b => ?_⟩
  obtain ⟨q,hq⟩ := div b z.val z.property
  refine ⟨b-q*z.val,?_,q,by ring⟩
  rcases hq with h | ⟨h,lt⟩
  · exact Or.inl h
  right
  by_contra hnu
  exact Nat.find_min someSize (lt.trans_eq hz) ⟨_,hnu,rfl⟩

end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Minimum
