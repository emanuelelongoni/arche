import Arche.Lessons.Sylow.WielandtCounting
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! A finite group has a subgroup of every prime power order that divides its order. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.PrimePowerSubgroups

open MulAction Set
open Arche.Lessons.Sylow.WielandtCounting (binomial divides product)
open scoped Pointwise Classical

/-- The statement of `grp.sylow.prime-power-subgroups`. In the second part `p ^ n` is the full power
of `p` in the order of `G`. -/
def Statement (G : Type*) [Group G] (p : ℕ) : Prop :=
  (∀ k : ℕ, p ^ k ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = p ^ k) ∧
  ∀ n m : ℕ, Nat.card G = p ^ n * m → ¬ p ∣ m →
    ∀ P : Subgroup G, Nat.card P = p ^ n → ∀ k ≤ n, ∃ H ≤ P, Nat.card H = p ^ k

/-- Write the order as `p ^ n * m` with `m` prime to `p`; a power of `p` divides it exactly when its
exponent is at most `n`. -/
lemma split {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    ∃ n m : ℕ, Nat.card G = p ^ n * m ∧ ¬ p ∣ m ∧ ∀ k, p ^ k ∣ Nat.card G → k ≤ n := by
  obtain ⟨n, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' p hp.ne_one
  refine ⟨n, m, h, hm, fun k hk => ?_⟩
  rw [h] at hk
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (((hp.coprime_iff_not_dvd.mpr hm).pow_left k).dvd_of_dvd_mul_right hk)

/-- Subgroups of a subgroup are subgroups. -/
lemma lift {G : Type*} [Group G] {P : Subgroup G} {d : ℕ} (h : ∃ H : Subgroup P, Nat.card H = d) :
    ∃ H ≤ P, Nat.card H = d := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.map P.subtype, Subgroup.map_subtype_le _,
    by rw [Subgroup.card_map_of_injective P.subtype_injective, hH]⟩

/-- Wielandt's count: `G` translates its subsets of size `p ^ k`. Their number is not divisible by
`p ^ (n - k + 1)`, while an orbit whose stabiliser is smaller than `p ^ k` has a size that is. -/
lemma translate {G : Type*} [Group G] [Finite G] {p n m k : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (hk : k ≤ n) :
    ∃ H : Subgroup G, Nat.card H = p ^ k := by
  let X := powersetCard G (p ^ k)
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (orbitRel.Quotient G X)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
  have count : ¬ p ^ (n - k + 1) ∣ Nat.card X := by
    have h : Nat.card X = (p ^ n * m).choose (p ^ k) := by
      rw [← hG]; exact powersetCard.card G _
    rw [h]
    exact ((binomial hp hm0 hk).2.2 hm).2.1
  by_contra! none
  refine count ?_
  have sum : Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
    (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma
  rw [sum]
  refine Finset.dvd_sum fun w _ => ?_
  obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp (divides w.out (pow_pos hp.pos k))
  have hlt : j < k := lt_of_le_of_ne hj fun h => none (stabilizer G w.out) (e.trans (congrArg (p ^ ·) h))
  have size : Nat.card (orbit G w.out) = p ^ (n - j) * m := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j) ?_
    rw [← e, product, hG, e, mul_right_comm, ← pow_add, Nat.sub_add_cancel (hj.trans hk)]
  rw [size]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _

/-- Atom: `grp.sylow.prime-power-subgroups.proof-translate-subsets-of-size-p-power`. -/
theorem byTranslation {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Statement G p := by
  constructor
  · intro k hk
    obtain ⟨n, m, hG, hm, h⟩ := split (G := G) hp
    exact translate hp hG hm (h k hk)
  · intro n m _ _ P hP k hk
    exact lift (translate (m := 1) hp (by rw [hP, mul_one]) hp.not_dvd_one hk)

/-- Atom: `grp.sylow.prime-power-subgroups.proof-inside-a-full-p-power-subgroup`. -/
theorem insideFullPower {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Statement G p := by
  have := Fact.mk hp
  have inside (n : ℕ) (P : Subgroup G) (hP : Nat.card P = p ^ n) (k : ℕ) (hk : k ≤ n) :
      ∃ H ≤ P, Nat.card H = p ^ k :=
    lift (Sylow.exists_subgroup_card_pow_prime_of_le_card hp (IsPGroup.of_card hP)
      (hP ▸ Nat.pow_le_pow_right hp.pos hk))
  refine ⟨fun k hk => ?_, fun n m _ _ P hP k hk => inside n P hP k hk⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨H, -, hH⟩ := inside _ S.toSubgroup S.card_eq_multiplicity k
    ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hk)
  exact ⟨H, hH⟩

end Arche.Lessons.Catalogue.Sylow.PrimePowerSubgroups
