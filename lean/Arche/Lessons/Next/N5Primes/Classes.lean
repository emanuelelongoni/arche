import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Primes outside a subgroup of the units

A number that is `1` modulo the known primes and lies outside `H` has a prime divisor outside `H`,
because `H` is closed under multiplication. That divisor is new.
-/

namespace Arche.Lessons.Next.N5Primes.Classes

variable {m : ℕ}

/-- The class of `n` modulo `m` is a unit and does not lie in the subgroup `H`. -/
def Outside (H : Subgroup (ZMod m)ˣ) (n : ℕ) : Prop :=
  ∃ u : (ZMod m)ˣ, (u : ZMod m) = n ∧ u ∉ H

/-- A number whose class is a unit is coprime to the modulus. -/
lemma Outside.coprime {H : Subgroup (ZMod m)ˣ} {n : ℕ} (h : Outside H n) : n.Coprime m := by
  obtain ⟨u, hu, -⟩ := h
  exact (ZMod.isUnit_iff_coprime n m).mp (hu ▸ u.isUnit)

/-- Step 1. For a finite list of primes outside `H` there is a number `N > 1` outside `H`
that is `1` modulo their product. -/
lemma exists_number [NeZero m] {H : Subgroup (ZMod m)ˣ} (hH : H ≠ ⊤) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Outside H p) :
    ∃ N, 1 < N ∧ N ≡ 1 [MOD ∏ p ∈ s, p] ∧ Outside H N := by
  -- A class `c` in `U` and not in `H`.
  obtain ⟨c, hc⟩ : ∃ c : (ZMod m)ˣ, c ∉ H := by
    by_contra! h
    exact hH ((Subgroup.eq_top_iff' H).mpr h)
  set Q := ∏ p ∈ s, p with hQ
  have Qpos : 0 < Q := Finset.prod_pos fun p hp => (hs p hp).1.pos
  have mpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  -- `m` and `Q` are coprime.
  have co : m.Coprime Q := Nat.Coprime.prod_right fun p hp => (hs p hp).2.coprime.symm
  -- The Chinese remainder theorem, and then a multiple of `mQ` is added.
  obtain ⟨N, hN, hN'⟩ := Nat.chineseRemainder co (c : ZMod m).val 1
  have big : 0 < m * Q := Nat.mul_pos mpos Qpos
  refine ⟨N + 2 * (m * Q), by omega, ?_, c, ?_, hc⟩
  · have z : 2 * (m * Q) ≡ 0 [MOD Q] :=
      (Nat.modEq_zero_iff_dvd).mpr ⟨2 * m, by ring⟩
    simpa using hN'.add z
  · have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hN
    rw [ZMod.natCast_zmod_val] at e
    push_cast
    rw [e]
    simp

/-- The multiplicative part of Step 2. If the classes of all prime divisors of `n` lie in `H`,
then the class of `n` lies in `H`, since `n` is a product of primes. -/
lemma mem_of_primes (H : Subgroup (ZMod m)ˣ) (n : ℕ) : n ≠ 0 →
    ∀ u : (ZMod m)ˣ, (u : ZMod m) = n →
      (∀ q : ℕ, q.Prime → q ∣ n → ∀ v : (ZMod m)ˣ, (v : ZMod m) = q → v ∈ H) → u ∈ H := by
  induction n using induction_on_primes with
  | zero => exact fun h => absurd rfl h
  | one =>
    intro _ u hu _
    have : u = 1 := Units.ext (by simpa using hu)
    exact this ▸ H.one_mem
  | prime_mul p a hp ih =>
    intro hne u hu hq
    have unit : IsUnit ((p : ZMod m) * a) := by
      rw [← Nat.cast_mul, ← hu]; exact u.isUnit
    obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left unit
    obtain ⟨w, hw⟩ := isUnit_of_mul_isUnit_right unit
    have e : u = v * w := Units.ext (by rw [Units.val_mul, hu, hv, hw, Nat.cast_mul])
    rw [e]
    exact H.mul_mem (hq p hp (dvd_mul_right p a) v hv)
      (ih (right_ne_zero_of_mul hne) w hw fun q h d => hq q h (d.mul_left p))

/-- Step 2. A number outside `H` that is `1` modulo the product of the primes in `s`
has a prime divisor outside `H` that is not in `s`. -/
lemma exists_new_prime {H : Subgroup (ZMod m)ˣ} {s : Finset ℕ} {N : ℕ} (one : 1 < N)
    (hN : N ≡ 1 [MOD ∏ p ∈ s, p]) (out : Outside H N) :
    ∃ q, q.Prime ∧ q ∣ N ∧ q ∉ s ∧ Outside H q := by
  obtain ⟨u, hu, hH⟩ := out
  obtain ⟨q, hq, hd, v, hv, hvH⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ Outside H q := by
    by_contra! h
    refine hH (mem_of_primes H N (by omega) u hu fun q hq hd v hv => ?_)
    by_contra hvH
    exact h q hq hd ⟨v, hv, hvH⟩
  refine ⟨q, hq, hd, fun hs => ?_, v, hv, hvH⟩
  -- Otherwise `q` divides `N - 1` and `N`.
  have d : q ∣ N - 1 :=
    (Finset.dvd_prod_of_mem _ hs).trans ((Nat.modEq_iff_dvd' one.le).mp hN.symm)
  have : q ∣ 1 := by
    have := Nat.dvd_sub hd d
    rwa [Nat.sub_sub_self one.le] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- Part (a): no finite list contains all primes outside `H`. -/
lemma infinite_outside [NeZero m] {H : Subgroup (ZMod m)ˣ} (hH : H ≠ ⊤) :
    {p : ℕ | p.Prime ∧ Outside H p}.Infinite := by
  intro fin
  obtain ⟨N, one, hN, out⟩ := exists_number hH fin.toFinset fun p hp => fin.mem_toFinset.mp hp
  obtain ⟨q, hq, -, new, hqH⟩ := exists_new_prime one hN out
  exact new (fin.mem_toFinset.mpr ⟨hq, hqH⟩)

/-- Certifies `nt.spread.outside.proof`. For `m ≥ 1` and `U` the group of units modulo `m`:
(a) for a subgroup `H ≠ U` infinitely many primes have a class in `U` and not in `H`;
(b) the classes in `U` that contain infinitely many primes generate `U`. -/
theorem primes_outside (m : ℕ) [NeZero m] :
    (∀ H : Subgroup (ZMod m)ˣ, H ≠ ⊤ →
      {p : ℕ | p.Prime ∧ ∃ u : (ZMod m)ˣ, (u : ZMod m) = p ∧ u ∉ H}.Infinite) ∧
    Subgroup.closure
      {u : (ZMod m)ˣ | {p : ℕ | p.Prime ∧ (p : ZMod m) = u}.Infinite} = ⊤ := by
  refine ⟨fun H hH => infinite_outside hH, ?_⟩
  -- Step 3.
  set H := Subgroup.closure
    {u : (ZMod m)ˣ | {p : ℕ | p.Prime ∧ (p : ZMod m) = u}.Infinite} with hdef
  by_contra hH
  have inf := infinite_outside hH
  -- There are finitely many classes, so one of those outside `H` contains infinitely many primes.
  obtain ⟨u, huH, hu⟩ : ∃ u : (ZMod m)ˣ, u ∉ H ∧
      {p : ℕ | p.Prime ∧ (p : ZMod m) = u}.Infinite := by
    by_contra! h
    refine inf (((Set.toFinite {u : (ZMod m)ˣ | u ∉ H}).biUnion fun u hu =>
      h u hu).subset ?_)
    rintro p ⟨hp, u, hu, huH⟩
    exact Set.mem_biUnion (show u ∈ {u : (ZMod m)ˣ | u ∉ H} from huH) ⟨hp, hu.symm⟩
  exact huH (Subgroup.subset_closure hu)

end Arche.Lessons.Next.N5Primes.Classes
