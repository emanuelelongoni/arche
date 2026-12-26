import Arche.Drills.Items.TwentyAndTwentyEight

namespace Arche.Lessons.Astra.ClassificationOrder1.Cube
open Arche.Drills.Items.TwentyAndTwentyEight

abbrev C := Multiplicative (ZMod 2)

variable {G : Type*} [CommGroup G]

omit [CommGroup G] in
lemma outside (n : Nat.card G = 8) (s : Finset G) (h : s.card ≤ 4) :
    ∃ g : G, g ∉ s := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  by_contra! all
  rw [Finset.eq_univ_of_forall all,Finset.card_univ,← Nat.card_eq_fintype_card,n] at h
  omega

lemma pow_ne (x : G) (h : x^2 = 1) (i : C) (hi : i ≠ 1) :
    powers x h i = x := by
  have v : ∀ j : C, j ≠ 1 → j.toAdd.val = 1 := by decide
  rw [powers_apply,v i hi,pow_one]

theorem cube (n : Nat.card G = 8) (hs : ∀ g : G, g^2 = 1) :
    Nonempty (G ≃* C × C × C) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x,hx⟩ := outside n {1} (by simp)
  obtain ⟨y,hy⟩ := outside n {1,x} (Finset.card_le_two.trans (by decide))
  obtain ⟨z,hz⟩ := outside n {1,x,y,x*y} Finset.card_le_four
  let f := (powers x (hs x)).coprod ((powers y (hs y)).coprod (powers z (hs z)))
  have cancel (a b : G) (h : a * b = 1) : b = a :=
    mul_left_cancel (h.trans (by simpa [sq] using (hs a).symm))
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨i,j,k⟩ e
    change powers x (hs x) i * (powers y (hs y) j * powers z (hs z) k) = 1 at e
    rw [← mul_assoc] at e
    have hk : k = 1 := by
      by_contra ne
      rw [pow_ne _ _ _ ne] at e
      apply hz
      rw [cancel _ _ e]
      have xx : powers x (hs x) i = 1 ∨ powers x (hs x) i = x := by
        by_cases a : i = 1
        · simp [a]
        exact Or.inr (pow_ne _ _ _ a)
      have yy : powers y (hs y) j = 1 ∨ powers y (hs y) j = y := by
        by_cases b : j = 1
        · simp [b]
        exact Or.inr (pow_ne _ _ _ b)
      rcases xx with a|a <;> rcases yy with b|b <;>
        simp [a,b]
    rw [hk,map_one,mul_one] at e
    have hj : j = 1 := by
      by_contra ne
      rw [pow_ne _ _ _ ne] at e
      apply hy
      rw [cancel _ _ e]
      by_cases a : i = 1
      · simp [a]
      simp [pow_ne x (hs x) i a]
    rw [hj,map_one,mul_one] at e
    have hi : i = 1 := by
      by_contra ne
      rw [pow_ne _ _ _ ne] at e
      exact hx (Finset.mem_singleton.mpr e)
    rw [hi,hj,hk]
    rfl
  have bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Nat.card_prod,Nat.card_prod,n]; simp⟩
  exact ⟨(MulEquiv.ofBijective f bij).symm⟩

end Arche.Lessons.Astra.ClassificationOrder1.Cube
