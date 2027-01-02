import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # The `p`-th roots of one modulo `q` -/

namespace Arche.Lessons.Catalogue.Sylow.RootsOfOneModQ

open Subgroup

/-- The `p`-th roots of one among the units modulo `q`: they form a subgroup. -/
def roots (p q : ℕ) : Subgroup (ZMod q)ˣ where
  carrier := {t | t ^ p = 1}
  one_mem' := one_pow p
  mul_mem' := by
    intro s t hs ht
    change (s * t) ^ p = 1
    rw [mul_pow, show s ^ p = 1 from hs, show t ^ p = 1 from ht, one_mul]
  inv_mem' := by
    intro t ht
    change t⁻¹ ^ p = 1
    rw [inv_pow, show t ^ p = 1 from ht, inv_one]

/-- Atom: `grp.sylow.roots-of-one-mod-q.proof-inside-a-cyclic-group`. -/
theorem insideACyclicGroup (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] :
    ∃ R : Subgroup (ZMod q)ˣ, (R : Set (ZMod q)ˣ) = {t | t ^ p = 1} ∧
      (¬ p ∣ q - 1 → (R : Set (ZMod q)ˣ) = {1}) ∧
      (p ∣ q - 1 → IsCyclic R ∧ Nat.card R = p ∧
        (∀ u ∈ R, u ≠ 1 → (R : Set (ZMod q)ˣ) = {t | ∃ k, k ≤ p - 1 ∧ t = u ^ k}) ∧
        ∀ s ∈ R, ∀ t ∈ R, s ≠ 1 → t ≠ 1 → ∃ k, 1 ≤ k ∧ k ≤ p - 1 ∧ s = t ^ k) ∧
      (∀ x : (ZMod q)ˣ, x ∈ R ∧ x ≠ 1 ↔ ∃ a : ℤ, orderOf (a : ZMod q) = p ∧ (a : ZMod q) = x) ∧
      ((∃ a : ℤ, orderOf (a : ZMod q) = p) ↔ p ∣ q - 1) := by
  have p2 := hp.out.two_le
  have memR : ∀ t, t ∈ roots p q ↔ t ^ p = 1 := fun t => Iff.rfl
  -- a generator of the units, of order `q - 1`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have og : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have pow : ∀ t, ∃ i : ℕ, g ^ i = t := fun t => mem_powers_iff_mem_zpowers.2 (hg t)
  have crit : ∀ i : ℕ, g ^ i ∈ roots p q ↔ q - 1 ∣ i * p := by
    intro i
    rw [memR, ← pow_mul, ← og, orderOf_dvd_iff_pow_eq_one]
  have npos : 0 < q - 1 := by have := hq.out.two_le; omega
  have case1 : ¬ p ∣ q - 1 → ∀ t ∈ roots p q, t = 1 := by
    intro h t ht
    obtain ⟨i, rfl⟩ := pow t
    have c : (q - 1).Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm
    have d := c.dvd_of_dvd_mul_right ((crit i).1 ht)
    exact orderOf_dvd_iff_pow_eq_one.1 (og ▸ d)
  have order : ∀ u ∈ roots p q, u ≠ 1 → orderOf u = p := fun u hu h1 => orderOf_eq_prime hu h1
  have case2 : p ∣ q - 1 → ∃ h : (ZMod q)ˣ, orderOf h = p ∧ roots p q = zpowers h := by
    rintro ⟨d, hd⟩
    have dpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hR : g ^ d ∈ roots p q := (crit d).2 (by rw [hd, mul_comm])
    refine ⟨g ^ d, order _ hR fun h => ?_, le_antisymm (fun t ht => ?_) (zpowers_le.2 hR)⟩
    · have := Nat.le_of_dvd dpos (og ▸ orderOf_dvd_iff_pow_eq_one.2 h)
      nlinarith
    · obtain ⟨i, rfl⟩ := pow t
      have h := (crit i).1 ht
      rw [hd, mul_comm] at h
      obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hp.out.pos h
      rw [pow_mul]
      exact pow_mem (mem_zpowers _) j
  have ints : ∀ x : (ZMod q)ˣ, x ∈ roots p q ∧ x ≠ 1 ↔
      ∃ a : ℤ, orderOf (a : ZMod q) = p ∧ (a : ZMod q) = x := by
    intro x
    constructor
    · rintro ⟨hx, h1⟩
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x : ZMod q)
      exact ⟨a, by rw [ha, orderOf_units, order x hx h1], ha⟩
    · rintro ⟨a, ho, ha⟩
      rw [ha, orderOf_units] at ho
      refine ⟨by rw [memR, ← ho, pow_orderOf_eq_one], ?_⟩
      rintro rfl
      rw [orderOf_one] at ho
      omega
  have powers : p ∣ q - 1 → ∀ u ∈ roots p q, u ≠ 1 →
      ∀ t, t ∈ roots p q ↔ ∃ k, k ≤ p - 1 ∧ t = u ^ k := by
    intro h u hu h1 t
    obtain ⟨g', o', e⟩ := case2 h
    have eu : zpowers u = roots p q := by
      apply eq_of_le_of_card_ge (zpowers_le.2 hu)
      rw [e, Nat.card_zpowers, Nat.card_zpowers, o', order u hu h1]
    constructor
    · intro ht
      rw [← eu] at ht
      obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 ht
      refine ⟨i % p, by have := Nat.mod_lt i hp.out.pos; omega, ?_⟩
      change u ^ i = _
      rw [← order u hu h1, pow_mod_orderOf]
    · rintro ⟨k, -, rfl⟩
      exact pow_mem hu k
  refine ⟨roots p q, rfl, fun h => ?_, fun h => ⟨?_, ?_, ?_, ?_⟩, ints, ?_, fun h => ?_⟩
  · ext t
    exact ⟨case1 h t, by rintro rfl; exact one_mem _⟩
  · obtain ⟨h, -, e⟩ := case2 h
    rw [e]; infer_instance
  · obtain ⟨h, o, e⟩ := case2 h
    rw [e, Nat.card_zpowers, o]
  · intro u hu h1
    ext t
    exact powers h u hu h1 t
  · intro s hs t ht s1 t1
    obtain ⟨k, hk, rfl⟩ := (powers h t ht t1 s).1 hs
    refine ⟨k, Nat.one_le_iff_ne_zero.2 ?_, hk, rfl⟩
    rintro rfl
    exact s1 (pow_zero t)
  · rintro ⟨a, ha⟩
    by_contra h
    have hu : IsUnit (a : ZMod q) :=
      IsUnit.of_pow_eq_one (ha ▸ pow_orderOf_eq_one (a : ZMod q)) hp.out.ne_zero
    obtain ⟨x, hx⟩ := hu
    obtain ⟨m, n1⟩ := (ints x).2 ⟨a, ha, hx.symm⟩
    exact n1 (case1 h x m)
  · obtain ⟨h, o, e⟩ := case2 h
    obtain ⟨a, ha, -⟩ := (ints h).1 ⟨by rw [e]; exact mem_zpowers h, by
      rintro rfl; rw [orderOf_one] at o; omega⟩
    exact ⟨a, ha⟩

end Arche.Lessons.Catalogue.Sylow.RootsOfOneModQ
