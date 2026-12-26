import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrder1.Centre

open Subgroup
variable {G : Type*} [Group G]

lemma exponent_two (h : ∀ x : G, x^2 = 1) (x y : G) : x*y = y*x := by
  have inv (g : G) : g⁻¹ = g := by
    rw [inv_eq_iff_mul_eq_one,← pow_two,h]
  rw [← inv (x*y),mul_inv_rev,inv,inv]

lemma sizes (n : Nat.card G = 8) (nc : ¬ ∀ x y : G, x*y = y*x) :
    Nat.card (center G) = 2 ∧ Nat.card (G ⧸ center G) = 4 ∧
    ∀ x : G ⧸ center G, x^2 = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have no : ¬IsCyclic (G ⧸ center G) :=
    fun h => nc (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  obtain ⟨k,hk,hz⟩ := IsPGroup.card_center_eq_prime_pow (p := 2) (n := 3) n (by decide)
  have hc := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [n,hz] at hc
  have one : k = 1 := by
    by_contra hn
    have div : Nat.card (G ⧸ center G) ∣ 2 := by
      apply (mul_dvd_mul_iff_right (by decide : (2:ℕ)^2 ≠ 0)).mp
      rw [show (2:ℕ)*2^2 = 8 by decide,hc]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))
    exact no (isCyclic_of_card_dvd_prime div)
  rw [one,pow_one] at hz hc
  have q : Nat.card (G ⧸ center G) = 4 := by omega
  refine ⟨hz,q,fun x => ?_⟩
  have d := orderOf_dvd_natCard x
  have h : orderOf x ≠ Nat.card (G ⧸ center G) := fun e => no (isCyclic_of_orderOf_eq_card x e)
  rw [q] at d h
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf x ∣ 2^2 from d) |>.elim fun k ⟨hk,e⟩ => by
      interval_cases k <;> norm_num at e <;> omega)

lemma four_cosets {T : Type*} [Group T] (n : Nat.card T = 4) (sq : ∀ x : T, x^2 = 1)
    (u v : T) (hu : u ≠ 1) (hv : v ≠ 1) (hne : v ≠ u) :
    ∀ x : T, x = 1 ∨ x = u ∨ x = v ∨ x = u*v := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have h : u * v ≠ 1 := by
    intro e
    exact hne (mul_left_cancel (e.trans (by rw [← pow_two,sq])))
  have e : ({1,u,v,u*v} : Set T) = Set.univ := by
    rw [Set.eq_univ_iff_ncard,n,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
      Set.ncard_pair]
    · simp [hu]
    · simp [hne.symm,hv]
    · simp [hu.symm,hv.symm,h.symm]
  intro x
  exact (show x ∈ ({1,u,v,u*v} : Set T) from e.symm ▸ Set.mem_univ _)

lemma central_square (size : Nat.card (center G) = 2) {y : G} (hy : y ∈ center G) : y^2 = 1 := by
  have h : (⟨y,hy⟩ : center G)^2 = 1 := by rw [← size]; exact pow_card_eq_one'
  exact congrArg Subtype.val h

lemma constant (size : Nat.card (center G) = 2) (g t : G)
    (e : QuotientGroup.mk' (center G) t = QuotientGroup.mk' (center G) g) : g^2 = t^2 := by
  have hy : t⁻¹ * g ∈ center G := QuotientGroup.eq.mp e
  have comm : Commute t (t⁻¹*g) := mem_center_iff.mp hy t
  have h := comm.mul_pow 2
  rw [mul_inv_cancel_left,central_square size hy,mul_one] at h
  exact h

end Arche.Lessons.Astra.ClassificationOrder1.Centre
