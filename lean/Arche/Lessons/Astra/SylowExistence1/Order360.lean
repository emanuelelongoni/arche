import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic

namespace Arche.Lessons.Astra.SylowExistence1.Order360

universe u

def SubgroupOrder360 (d : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 360 →
    ∃ H : Subgroup G, Nat.card H = d

def ElementOrder360 (d : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 360 →
    ∃ g : G, orderOf g = d

abbrev Counterexample := Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
  Multiplicative (ZMod 2) × Multiplicative (ZMod 3) × Multiplicative (ZMod 3) ×
  Multiplicative (ZMod 5)

theorem counterexample_card : Nat.card Counterexample = 360 := by
  norm_num [Counterexample, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

private theorem factor_pow_thirty (n : ℕ) [NeZero n] (hn : n ∣ 30)
    (x : Multiplicative (ZMod n)) : x ^ 30 = 1 := by
  have hc : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact ((orderOf_dvd_natCard x).trans (hc.symm ▸ hn))

theorem counterexample_pow_thirty (x : Counterexample) : x ^ 30 = 1 := by
  rcases x with ⟨a,b,c,d,e,f⟩
  have h2 : (2 : ℕ) ∣ 30 := by decide
  have h3 : (3 : ℕ) ∣ 30 := by decide
  have h5 : (5 : ℕ) ∣ 30 := by decide
  simp [Prod.pow_mk, factor_pow_thirty 2 h2 a, factor_pow_thirty 2 h2 b,
    factor_pow_thirty 2 h2 c, factor_pow_thirty 3 h3 d, factor_pow_thirty 3 h3 e,
    factor_pow_thirty 5 h5 f]

theorem counterexample_orders (x : Counterexample) : orderOf x ∣ 30 :=
  orderOf_dvd_of_pow_eq_one (counterexample_pow_thirty x)

private theorem lifted_card : Nat.card (ULift.{u} Counterexample) = 360 := by
  rw [Nat.card_ulift, counterexample_card]

private theorem lifted_orders (x : ULift.{u} Counterexample) : orderOf x ∣ 30 := by
  apply orderOf_dvd_of_pow_eq_one
  apply ULift.ext
  simpa only [ULift.pow_down, ULift.one_down] using counterexample_pow_thirty x.down

private theorem prime_divisor_360 {p : ℕ} (hp : p.Prime) (hd : p ∣ 360) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  change p ∣ 2 ^ 3 * 3 ^ 2 * 5 at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm
    · exact Or.inr (Or.inl ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm)
  · exact Or.inr (Or.inr (((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp h).symm)

theorem prime_power_divisors {d : ℕ} (hd : IsPrimePow d) :
    d ∣ 360 ↔ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 3 ∨ d = 9 ∨ d = 5 := by
  constructor
  · intro hm
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hd
    have hp_dvd : p ∣ 360 :=
      (show p ∣ p ^ k by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ k by omega)).trans hm
    rcases prime_divisor_360 hp hp_dvd with rfl | rfl | rfl
    · have hmax : k ≤ 3 := by
        by_contra! h
        exact (by decide : ¬ (2 : ℕ) ^ 4 ∣ 360) ((pow_dvd_pow 2 (by omega : 4 ≤ k)).trans hm)
      interval_cases k <;> norm_num
    · have hmax : k ≤ 2 := by
        by_contra! h
        exact (by decide : ¬ (3 : ℕ) ^ 3 ∣ 360) ((pow_dvd_pow 3 (by omega : 3 ≤ k)).trans hm)
      interval_cases k <;> norm_num
    · have hmax : k ≤ 1 := by
        by_contra! h
        exact (by decide : ¬ (5 : ℕ) ^ 2 ∣ 360) ((pow_dvd_pow 5 (by omega : 2 ≤ k)).trans hm)
      have he : k = 1 := by omega
      norm_num [he]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem subgroups {d : ℕ} (hd : IsPrimePow d) :
    SubgroupOrder360.{u} d ↔ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 3 ∨ d = 9 ∨ d = 5 := by
  rw [← prime_power_divisors hd]
  constructor
  · intro h
    obtain ⟨H, hH⟩ := h (ULift.{u} Counterexample) lifted_card
    simpa only [hH, lifted_card] using H.card_subgroup_dvd_card
  · intro h G _ _ hG
    obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff d).mp hd
    let : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p (hG.symm ▸ h)

private theorem cauchy {p : ℕ} (hp : p.Prime) (hd : p ∣ 360) : ElementOrder360.{u} p := by
  intro G _ _ hG
  let : Fact p.Prime := ⟨hp⟩
  exact exists_prime_orderOf_dvd_card' p (hG.symm ▸ hd)

theorem elements {d : ℕ} (hd : IsPrimePow d) :
    ElementOrder360.{u} d ↔ d = 2 ∨ d = 3 ∨ d = 5 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h (ULift.{u} Counterexample) lifted_card
    have hd360 : d ∣ 360 := by simpa only [hg, lifted_card] using orderOf_dvd_natCard g
    have hd30 : d ∣ 30 := hg ▸ lifted_orders g
    rcases (prime_power_divisors hd).mp hd360 with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact False.elim ((by decide : ¬ (4 : ℕ) ∣ 30) hd30)
    · exact False.elim ((by decide : ¬ (8 : ℕ) ∣ 30) hd30)
    · decide
    · exact False.elim ((by decide : ¬ (9 : ℕ) ∣ 30) hd30)
    · decide
  · rintro (rfl | rfl | rfl)
    · exact cauchy Nat.prime_two (by decide)
    · exact cauchy Nat.prime_three (by decide)
    · exact cauchy (by decide) (by decide)

theorem certificate :
    Nat.card Counterexample = 360 ∧
    (∀ x : Counterexample, x ^ 30 = 1 ∧ orderOf x ∣ 30) ∧
    (∀ d : ℕ, IsPrimePow d →
      (SubgroupOrder360.{u} d ↔ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 3 ∨ d = 9 ∨ d = 5) ∧
      (ElementOrder360.{u} d ↔ d = 2 ∨ d = 3 ∨ d = 5)) :=
  ⟨counterexample_card, fun x => ⟨counterexample_pow_thirty x, counterexample_orders x⟩,
    fun _ hd => ⟨subgroups hd, elements hd⟩⟩

end Arche.Lessons.Astra.SylowExistence1.Order360
