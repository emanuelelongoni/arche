import Arche.Lessons.Astra.ClassificationOrder1.Shared


namespace Arche.Lessons.Astra.ClassificationOrder1.Square

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [CommGroup G]

lemma productCase (n : Nat.card G = 8) (h : ∀ g : G, orderOf g ≠ 8)
    (a : G) (ha : orderOf a = 4) : Nonempty (G ≃* C 4 × C 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let q : G →* G := powMonoidHom 2
  have ne : a^2 ≠ 1 := fun e => by
    have := orderOf_dvd_of_pow_eq_one e
    rw [ha] at this
    contradiction
  have ran : (q.range : Set G) = {1,a^2} := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      exact (two_facts (b := b) n ha h).2
    rintro (rfl|rfl)
    · exact one_mem _
    exact ⟨a,rfl⟩
  have size : Nat.card q.range = 2 := by
    change (q.range : Set G).ncard = 2
    rw [ran,Set.ncard_pair ne.symm]
  have k := card_ker_mul_card_range q
  rw [n,size] at k
  have out : ∃ c ∈ q.ker, c ∉ zpowers a := by
    by_contra! e
    have le : q.ker ≤ zpowers a := fun g hg => e g hg
    have eq := eq_of_le_of_card_ge le (by rw [Nat.card_zpowers,ha];omega)
    exact ne (show a ∈ q.ker by rw [eq]; exact mem_zpowers _)
  obtain ⟨c,hc,ho⟩ := out
  exact product_of_rules (n := 4) n ha ho hc (by rw [mul_comm c a,mul_inv_cancel_right])

end Arche.Lessons.Astra.ClassificationOrder1.Square
