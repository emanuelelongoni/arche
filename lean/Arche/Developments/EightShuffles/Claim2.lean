import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs

set_option autoImplicit false

namespace Arche.Developments.EightShuffles.Claim2

/-!
Certificate for the claim `m2` of `dev.grp.permutations.cycle-decomposition.eight-shuffles`, stated
in the pause of the section "Fifty-two and fifty-four".

The points are the integers `1, ..., p - 1`. The cycle of a point `r` is the set of the points `s`
with `σ.SameCycle r s`, that is, `s = σ ^ i r` for some integer `i`. A fixed point is a cycle with
one point.
-/

/-- The remainders `1, ..., p - 1` on division by `p`. -/
abbrev Rem (p : ℕ) : Type := {r : ℤ // 1 ≤ r ∧ r < p}

/-- `σ` multiplies every remainder by `a` and takes the remainder on division by `p`. -/
def MultipliesBy (p : ℕ) (a : ℤ) (σ : Equiv.Perm (Rem p)) : Prop :=
  ∀ r : Rem p, (σ r : ℤ) = a * r % p

instance (p : ℕ) : Finite (Rem p) :=
  (Set.finite_Ico (1 : ℤ) p).to_subtype

/-- A remainder `1, ..., p - 1` is not a multiple of `p`. -/
theorem not_dvd {p : ℕ} (r : Rem p) : ¬ (p : ℤ) ∣ r := fun h => by
  have := Int.le_of_dvd (by have := r.2.1; omega) h
  have := r.2.2
  omega

/-- Multiplication by `a` is a permutation of the remainders `1, ..., p - 1`. -/
theorem exists_mul {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃ σ : Equiv.Perm (Rem p), MultipliesBy p a σ := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hmem : ∀ r : Rem p, 1 ≤ a * r % p ∧ a * r % p < p := by
    intro r
    refine ⟨?_, Int.emod_lt_of_pos _ hpos⟩
    have h0 := Int.emod_nonneg (a * r) hpos.ne'
    have h1 : a * r % p ≠ 0 := fun h =>
      (hp'.dvd_or_dvd (Int.dvd_of_emod_eq_zero h)).elim ha (not_dvd r)
    omega
  let f : Rem p → Rem p := fun r => ⟨a * r % p, hmem r⟩
  have hf : Function.Injective f := by
    intro r s h
    have h' : a * r % p = a * s % p := congrArg Subtype.val h
    have h2 : (p : ℤ) ∣ a * (r - s) := by
      rw [mul_sub]
      exact Int.ModEq.dvd (Eq.symm h')
    have h3 : (s : ℤ) ≡ r [ZMOD p] :=
      Int.modEq_iff_dvd.2 ((hp'.dvd_or_dvd h2).resolve_left ha)
    have hr := r.2
    have hs := s.2
    apply Subtype.ext
    rw [Int.ModEq, Int.emod_eq_of_lt (by omega) hs.2, Int.emod_eq_of_lt (by omega) hr.2] at h3
    exact h3.symm
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun r => rfl⟩

/-- After `m` steps `r` has been multiplied by `a ^ m`, up to multiples of `p`. -/
theorem pow_apply {p : ℕ} {a : ℤ} {σ : Equiv.Perm (Rem p)} (hσ : MultipliesBy p a σ) (r : Rem p)
    (m : ℕ) : ((((σ ^ m) r : Rem p) : ℤ) : ZMod p) = (a : ZMod p) ^ m * ((r : ℤ) : ZMod p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hσ, ZMod.intCast_mod, Int.cast_mul, ih, pow_succ',
      mul_assoc]

/-- The point `r` is back after `m` steps exactly when the order of `a` divides `m`. -/
theorem back_iff {p : ℕ} (hp : p.Prime) {a : ℤ} {σ : Equiv.Perm (Rem p)}
    (hσ : MultipliesBy p a σ) (r : Rem p) (m : ℕ) :
    (σ ^ m) r = r ↔ orderOf (a : ZMod p) ∣ m := by
  have := Fact.mk hp
  have hr : ((r : ℤ) : ZMod p) ≠ 0 := fun h => not_dvd r ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    have h1 := pow_apply hσ r m
    rw [h] at h1
    exact mul_right_cancel₀ hr (by rw [one_mul]; exact h1.symm)
  · intro h
    have h1 := pow_apply hσ r m
    rw [h, one_mul, ZMod.intCast_eq_intCast_iff] at h1
    have h2 := ((σ ^ m) r).2
    have h3 := r.2
    apply Subtype.ext
    rwa [Int.ModEq, Int.emod_eq_of_lt (by omega) h2.2, Int.emod_eq_of_lt (by omega) h3.2] at h1

/-- The number of points on the cycle of `x` is the least positive number of steps after which `x`
is back. -/
theorem card_cycle {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    Nat.card {y : α // σ.SameCycle x y} = Function.minimalPeriod σ x := by
  have hset : {y : α | σ.SameCycle x y} = MulAction.orbit (Subgroup.zpowers σ) x := by
    ext y
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨⟨σ ^ i, i, rfl⟩, hi⟩
    · rintro ⟨⟨_, i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
  have := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers σ) x)
  have h := MulAction.minimalPeriod_eq_card (a := σ) (b := x)
  rw [← Nat.card_eq_fintype_card, ← hset] at h
  exact h.symm

/-- The claim `m2`: multiplication by `a` is a permutation of the remainders `1, ..., p - 1`, and
there is one number `L`, a divisor of `p - 1`, such that every cycle has exactly `L` points, and
every point is back for the first time after `L` steps. -/
theorem certificate (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (∃ σ : Equiv.Perm (Rem p), MultipliesBy p a σ) ∧
    ∀ σ : Equiv.Perm (Rem p), MultipliesBy p a σ →
      ∃ L : ℕ, L ∣ p - 1 ∧
        (∀ r : Rem p, Nat.card {s : Rem p // σ.SameCycle r s} = L) ∧
        (∀ r : Rem p, IsLeast {m : ℕ | 1 ≤ m ∧ (σ ^ m) r = r} L) := by
  have := Fact.mk hp
  refine ⟨exists_mul hp ha, fun σ hσ => ⟨orderOf (a : ZMod p), ?_, fun r => ?_, fun r => ?_⟩⟩
  · exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one
      fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h))
  · rw [card_cycle]
    refine Nat.dvd_right_iff_eq.1 fun m => ?_
    rw [← back_iff hp hσ r m, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
      Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  · have h0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    have hpos : 0 < orderOf (a : ZMod p) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one h0⟩)
    exact ⟨⟨hpos, (back_iff hp hσ r _).2 dvd_rfl⟩,
      fun m hm => Nat.le_of_dvd hm.1 ((back_iff hp hσ r m).1 hm.2)⟩

end Arche.Developments.EightShuffles.Claim2
