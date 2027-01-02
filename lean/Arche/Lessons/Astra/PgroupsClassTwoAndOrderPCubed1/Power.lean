import Mathlib
import Arche.Lessons.PGroups.ClassTwoCommutators

namespace Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Power

open Subgroup Arche.Lessons.PGroups.ClassTwoCommutators
open scoped commutatorElement

noncomputable section
variable {G : Type*} [Group G] {p : ℕ}

private lemma centralPower (h : commutator G ≤ center G)
    (e : ∀ c ∈ commutator G, c ^ p = 1) (x : G) : x ^ p ∈ center G := by
  refine mem_center_iff.mpr fun y => ?_
  have eq : ⁅x ^ p, y⁆ = 1 :=
    (map_pow (leftHom h y) x p).trans (e _ (commutator_mem_commutator (mem_top x) (mem_top y)))
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp eq)).symm

private lemma powerHom (h : commutator G ≤ center G) (e : ∀ c ∈ commutator G, c ^ p = 1)
    (odd : Odd p) :
    ∃ f : G →* center G, (∀ x, (f x).val = x ^ p) ∧ f.ker.Normal ∧
      ∀ x, x ∈ f.ker ↔ x ^ p = 1 := by
  have div : p ∣ p * (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := odd
    refine ⟨k, ?_⟩
    rw [show p - 1 = k * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have mul (x y : G) : (x * y) ^ p = x ^ p * y ^ p := by
    obtain ⟨k, hk⟩ := div
    rw [product_pow h, hk, pow_mul, e _ (commutator_mem_commutator (mem_top y) (mem_top x)),
      one_pow, mul_one]
  let f : G →* center G := MonoidHom.mk' (fun x => ⟨x ^ p, centralPower h e x⟩)
    (fun x y => Subtype.ext (mul x y))
  refine ⟨f, fun x => rfl, inferInstance, fun x => ?_⟩
  exact ⟨fun hx => congrArg Subtype.val (show f x = 1 from hx), fun hx => Subtype.ext hx⟩

variable [hp : Fact p.Prime]

private lemma shape (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧ commutator G ≤ center G := by
  obtain ⟨k, hk, hz⟩ := IsPGroup.card_center_eq_prime_pow card (by decide)
  have hc := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [card, hz] at hc
  have one : k = 1 := by
    by_contra hn
    have div : Nat.card (G ⧸ center G) ∣ p := by
      apply (mul_dvd_mul_iff_right (pow_ne_zero 2 hp.out.ne_zero)).mp
      rw [show p * p ^ 2 = p ^ 3 by ring, hc]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega))
    let := isCyclic_of_card_dvd_prime div
    exact nab (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  rw [one, pow_one] at hz hc
  have q : Nat.card (G ⧸ center G) = p ^ 2 :=
    mul_right_cancel₀ hp.out.ne_zero (hc.symm.trans (by ring))
  exact ⟨hz, Normal.quotient_commutative_iff_commutator_le.mp
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq q)⟩

theorem certificate (G : Type*) [Group G] (p : ℕ) [hp : Fact p.Prime] :
    ((commutator G ≤ center G) → (∀ c ∈ commutator G, c ^ p = 1) →
      ∀ x : G, x ^ p ∈ center G) ∧
    ((commutator G ≤ center G) → (∀ c ∈ commutator G, c ^ p = 1) → Odd p →
      ∃ f : G →* center G, (∀ x, (f x).val = x ^ p) ∧ f.ker.Normal ∧
        ∀ x, x ∈ f.ker ↔ x ^ p = 1) ∧
    (Odd p → Nat.card G = p ^ 3 → (¬ ∀ a b : G, a * b = b * a) →
      commutator G ≤ center G ∧ (∀ c ∈ commutator G, c ^ p = 1) ∧ Nat.card (center G) = p ∧
      ∃ f : G →* center G, (∀ x, (f x).val = x ^ p) ∧ f.ker.Normal ∧
        (∀ x, x ∈ f.ker ↔ x ^ p = 1) ∧ (Nat.card f.range = 1 ∨ Nat.card f.range = p) ∧
        (Nat.card f.ker = p ^ 2 ∨ Nat.card f.ker = p ^ 3)) := by
  refine ⟨centralPower, powerHom, ?_⟩
  intro odd card nab
  obtain ⟨hz, h⟩ := shape card nab
  have e : ∀ c ∈ commutator G, c ^ p = 1 := by
    intro c hc
    let x : center G := ⟨c, h hc⟩
    have hx : x ^ Nat.card (center G) = 1 := pow_card_eq_one'
    rw [hz] at hx
    exact congrArg Subtype.val hx
  obtain ⟨f, hf, hn, hk⟩ := powerHom h e odd
  have d := f.range.card_subgroup_dvd_card
  rw [hz] at d
  refine ⟨h, e, hz, f, hf, hn, hk, (Nat.dvd_prime hp.out).mp d, ?_⟩
  have iso := card_ker_mul_card_range f
  rw [card] at iso
  rcases (Nat.dvd_prime hp.out).mp d with small | full
  · rw [small, mul_one] at iso
    exact Or.inr iso
  · rw [full, show p ^ 3 = p ^ 2 * p from pow_succ _ _] at iso
    exact Or.inl (Nat.eq_of_mul_eq_mul_right hp.out.pos iso)


end
end Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Power
