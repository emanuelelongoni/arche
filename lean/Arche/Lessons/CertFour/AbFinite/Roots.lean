import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.Roots

open Subgroup

universe u
variable {A : Type u} [CommGroup A]

/-- The display `(⋆)`: with `|u| = p ^ n` the largest order in a finite `p`-group, `a ^ p ^ n = 1`
for every `a`. -/
theorem star [Finite A] {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) {u : A} {n : ℕ}
    (hu : orderOf u = p ^ n) (large : ∀ a : A, orderOf a ≤ orderOf u) (a : A) :
    a ^ p ^ n = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hA a
  have le : p ^ k ≤ p ^ n := by rw [← hk, ← hu]; exact large a
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hk]
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)

/-- Part 1, first sentence: in `⟨u⟩`, what `p ^ (n - k)` kills is a `p ^ k`-th power. -/
theorem root_in_cyclic {p : ℕ} (hp : p.Prime) {u : A} {n k : ℕ} (hu : orderOf u = p ^ n)
    (hk : k ≤ n) {z : A} (hz : z ∈ zpowers u) (kills : z ^ p ^ (n - k) = 1) :
    ∃ c ∈ zpowers u, z = c ^ p ^ k := by
  obtain ⟨s, rfl⟩ := mem_zpowers_iff.mp hz
  have dead : u ^ (s * (p ^ (n - k) : ℕ)) = 1 := by rw [zpow_mul, zpow_natCast, kills]
  have d : ((p ^ k * p ^ (n - k) : ℕ) : ℤ) ∣ s * (p ^ (n - k) : ℕ) := by
    rw [← pow_add, Nat.add_sub_cancel' hk, ← hu]
    exact orderOf_dvd_iff_zpow_eq_one.mpr dead
  rw [Nat.cast_mul] at d
  obtain ⟨t, rfl⟩ := Int.dvd_of_mul_dvd_mul_right
    (by exact_mod_cast (pow_pos hp.pos (n - k)).ne') d
  exact ⟨u ^ t, zpow_mem (mem_zpowers u) t, by rw [← zpow_natCast, ← zpow_mul, mul_comm t]⟩

section
variable [Finite A] {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) {u : A} {n : ℕ}
  (hu : orderOf u = p ^ n) (large : ∀ a : A, orderOf a ≤ orderOf u)
include hp hA hu large

/-- Part 1, the consequence. -/
theorem root_of_power (b : A) (k : ℕ) (h : b ^ p ^ k ∈ zpowers u) :
    ∃ c ∈ zpowers u, b ^ p ^ k = c ^ p ^ k := by
  have star := star hp hA hu large
  rcases le_total n k with le | le
  · refine ⟨1, one_mem _, ?_⟩
    rw [one_pow, ← Nat.add_sub_cancel' le, pow_add, pow_mul, star, one_pow]
  · refine root_in_cyclic hp hu le h ?_
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' le, star]

/-- Part 2: a coset of order `p ^ k` contains an element of order `p ^ k`. -/
theorem lift_coset (b : A) (k : ℕ) (h : orderOf (b : A ⧸ zpowers u) = p ^ k) :
    ∃ a : A, (a : A ⧸ zpowers u) = b ∧ orderOf a = p ^ k := by
  have mem : b ^ p ^ k ∈ zpowers u := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← h, pow_orderOf_eq_one]
  obtain ⟨c, hc, e⟩ := root_of_power hp hA hu large b k mem
  have same : ((b * c⁻¹ : A) : A ⧸ zpowers u) = b := by
    rw [QuotientGroup.eq]
    simpa using hc
  refine ⟨b * c⁻¹, same, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_pow, inv_pow, ← e, mul_inv_cancel]
  · rw [← h, ← same]
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]

/-- Part 3: if `⟨u⟩ ≠ A`, some element of order `p` lies outside `⟨u⟩`. -/
theorem outside (h : zpowers u ≠ ⊤) : ∃ a : A, orderOf a = p ∧ a ∉ zpowers u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ : ∃ x : A, x ∉ zpowers u := by
    by_contra none
    push Not at none
    exact h (eq_top_iff.mpr fun x _ => none x)
  have ne : (x : A ⧸ zpowers u) ≠ 1 := fun e => hx ((QuotientGroup.eq_one_iff x).mp e)
  obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp (hA.to_quotient (zpowers u)) (x : A ⧸ zpowers u)
  have jpos : j ≠ 0 := by
    rintro rfl
    exact ne (orderOf_eq_one_iff.mp (by rw [hj, pow_zero]))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos
  have oy : orderOf ((x ^ p ^ i : A) : A ⧸ zpowers u) = p ^ 1 := by
    rw [QuotientGroup.mk_pow, orderOf_pow_of_dvd (pow_pos hp.pos i).ne'
      (by rw [hj]; exact pow_dvd_pow p (Nat.le_succ i)), hj, pow_succ,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos i), pow_one]
  obtain ⟨a, same, oa⟩ := lift_coset hp hA hu large _ 1 oy
  refine ⟨a, by rw [oa, pow_one], fun mem => ?_⟩
  rw [← same, (QuotientGroup.eq_one_iff a).mpr mem, orderOf_one, pow_one] at oy
  exact hp.one_lt.ne oy

end

/-- grp.abelian.roots-in-a-cyclic-subgroup-of-maximal-order.proof-divide-the-exponent. -/
theorem roots_in_cyclic_subgroup (A : Type u) [CommGroup A] [Finite A] (p : ℕ) (hp : p.Prime)
    (hA : IsPGroup p A) (u : A) (large : ∀ a : A, orderOf a ≤ orderOf u) (n : ℕ)
    (hu : orderOf u = p ^ n) :
    ((∀ k ≤ n, ∀ z ∈ zpowers u, z ^ p ^ (n - k) = 1 → ∃ c ∈ zpowers u, z = c ^ p ^ k) ∧
      ∀ (b : A) (k : ℕ), b ^ p ^ k ∈ zpowers u → ∃ c ∈ zpowers u, b ^ p ^ k = c ^ p ^ k) ∧
    (∀ (b : A) (k : ℕ), orderOf (b : A ⧸ zpowers u) = p ^ k →
      ∃ a : A, (a : A ⧸ zpowers u) = b ∧ orderOf a = p ^ k) ∧
    (zpowers u ≠ ⊤ → ∃ a : A, orderOf a = p ∧ a ∉ zpowers u) :=
  ⟨⟨fun _ hk _ hz h => root_in_cyclic hp hu hk hz h, root_of_power hp hA hu large⟩,
    lift_coset hp hA hu large, outside hp hA hu large⟩

end Arche.Lessons.CertFour.AbFinite.Roots
