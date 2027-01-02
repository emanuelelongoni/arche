import Mathlib
import Arche.Lessons.Astra.ZooDicyclicGroups1.Forms

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.EvenOrder

open Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices (IsDicyclic)
open Arche.Lessons.Next.N11Portraits.ReversedHalf (count_dicyclic in_half)
open Subgroup SemidirectProduct
open scoped SemidirectProduct

section
variable {G : Type*} [Group G] {n : ℕ} {a b : G}

private lemma evenFactor [Finite G] {N H : Subgroup G} (proper : H ≠ ⊤)
    (comp : N.IsComplement' H) {k : ℕ} (size : Nat.card G = 2 ^ k) : Even (Nat.card N) := by
  have dvd := N.card_subgroup_dvd_card
  rw [size] at dvd
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  have pos : 0 < i := by
    by_contra! h
    have mul := comp.card_mul_card
    rw [hi, Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at mul
    exact proper (eq_top_of_card_eq H mul)
  exact even_iff_two_dvd.mpr (hi ▸ dvd_pow_self 2 pos.ne')

theorem certificate (hn : 1 ≤ n) (h : IsDicyclic n a b) :
    (∀ N : Subgroup G, Even (Nat.card N) → a ^ n ∈ N) ∧
    (∀ N H : Subgroup G, Even (Nat.card N) → Even (Nat.card H) → N ⊓ H ≠ ⊥) ∧
    (Even n → ∀ N H : Subgroup G, Nat.card N = n → Nat.card H = 4 → ¬ N.IsComplement' H) ∧
    (∀ k : ℕ, Nat.card G = 2 ^ k → ∀ N H : Subgroup G, N ≠ ⊤ → H ≠ ⊤ → ¬ N.IsComplement' H) ∧
    (Even n → ∀ (X Y : Type*) [Group X] [Group Y] (φ : Y →* MulAut X),
      Nat.card X = n → Nat.card Y = 4 → ¬ Nonempty (G ≃* X ⋊[φ] Y)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card]; omega)
  obtain ⟨idx, out⟩ := Forms.half hn h
  have ne : b ^ 2 ≠ 1 := by
    intro eq
    have d := orderOf_dvd_of_pow_eq_one eq
    rw [h.order_b] at d
    omega
  have uniq := count_dicyclic idx out h.invert ne hn h.order_a
  have ord := ((in_half hn h.order_a (a ^ n)).mpr rfl).2
  have one (g : G) (hg : orderOf g = 2) : g = a ^ n := by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp uniq
    have iff (w : G) : orderOf w = 2 ↔ w = z := by
      change w ∈ {x : G | orderOf x = 2} ↔ _
      rw [hz, Set.mem_singleton_iff]
    exact ((iff g).mp hg).trans ((iff _).mp ord).symm
  have mem (N : Subgroup G) (ev : Even (Nat.card N)) : a ^ n ∈ N := by
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (even_iff_two_dvd.mp ev)
    rw [← one u.val (by rw [Subgroup.orderOf_coe]; exact hu)]
    exact u.property
  have meet (N H : Subgroup G) (ev : Even (Nat.card N)) (ev' : Even (Nat.card H)) : N ⊓ H ≠ ⊥ := by
    intro eq
    have ha : a ^ n ∈ N ⊓ H := ⟨mem N ev, mem H ev'⟩
    rw [eq, mem_bot] at ha
    simp [ha] at ord
  refine ⟨mem, meet, ?_, ?_, ?_⟩
  · intro ev N H nc hc comp
    exact meet N H (nc.symm ▸ ev) (by rw [hc]; decide) comp.disjoint.eq_bot
  · intro k size N H pn ph comp
    exact meet N H (evenFactor ph comp size) (evenFactor pn comp.symm size) comp.disjoint.eq_bot
  · rintro ev X Y _ _ φ xc yc ⟨e⟩
    have : Finite X := Nat.finite_of_card_ne_zero (by rw [xc]; omega)
    have : Finite Y := Nat.finite_of_card_ne_zero (by rw [yc]; decide)
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := X) 2 (by rw [xc]; exact even_iff_two_dvd.mp ev)
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := Y) 2 (by rw [yc]; decide)
    have eu := one (e.symm (inl u)) (by
      rw [e.symm.orderOf_eq, orderOf_injective _ inl_injective, hu])
    have ev' := one (e.symm (inr v)) (by
      rw [e.symm.orderOf_eq, orderOf_injective _ inr_injective, hv])
    have eq := congrArg SemidirectProduct.left (e.symm.injective (eu.trans ev'.symm))
    change u = 1 at eq
    simp [eq] at hu


end
end Arche.Lessons.Astra.ZooDicyclicGroups1.EvenOrder
