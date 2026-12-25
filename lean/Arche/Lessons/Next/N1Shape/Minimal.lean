import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! # Minimal prime ideals and zero divisors -/

namespace Arche.Lessons.Next.N1Shape.Minimal
open Polynomial

section General
variable {R : Type*} [CommRing R]

/-- A prime ideal that contains no other prime ideal. -/
def IsMinimalPrime (P : Ideal R) : Prop :=
  P.IsPrime ∧ ∀ Q : Ideal R, Q.IsPrime → Q ≤ P → Q = P

/-- Step 1. Zorn's lemma for reversed inclusion; the intersection of a chain is a lower bound. -/
theorem exists_minimal (P : Ideal R) (hP : P.IsPrime) :
    ∃ Q : Ideal R, IsMinimalPrime Q ∧ Q ≤ P := by
  obtain ⟨Q, hQP, hQ⟩ := zorn_ge_nonempty₀ {Q : Ideal R | Q.IsPrime} (fun c hc chain K hK =>
    ⟨sInf c, Ideal.sInf_isPrime_of_isChain ⟨K, hK⟩ chain.symm (fun I hI => hc hI),
      fun I hI => sInf_le hI⟩) P hP
  exact ⟨Q, ⟨hQ.1, fun I hI hle => le_antisymm hle (hQ.2 hI hle)⟩, hQP⟩

/-- The multiplicative set `M = {s a ^ n : s ∉ P, n ≥ 0}` of Step 2. -/
def M (P : Ideal R) (hP : P.IsPrime) (a : R) : Submonoid R where
  carrier := {x | ∃ s n, s ∉ P ∧ x = s * a ^ n}
  one_mem' := ⟨1, 0, hP.one_notMem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨s, n, hs, rfl⟩ ⟨t, k, ht, rfl⟩
    exact ⟨s * t, n + k, fun h => (hP.mem_or_mem h).elim hs ht, by ring⟩

/-- Step 2. Otherwise a prime ideal that avoids `M` lies inside `P` and avoids `a`. -/
theorem product_zero {P : Ideal R} (hP : IsMinimalPrime P) {a : R} (ha : a ∈ P) :
    ∃ s n, s ∉ P ∧ 1 ≤ n ∧ s * a ^ n = 0 := by
  have h0 : (0 : R) ∈ M P hP.1 a := by
    by_contra h0
    obtain ⟨Q, hQ, -, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ (M P hP.1 a)
      (Set.disjoint_left.mpr fun x hx hM => h0 (by rwa [Ideal.mem_bot.mp hx] at hM))
    have hQP : Q ≤ P := fun s hs => by
      by_contra hsP
      exact Set.disjoint_left.mp hd hs ⟨s, 0, hsP, by simp⟩
    have haQ : a ∉ Q := fun h =>
      Set.disjoint_left.mp hd h ⟨1, 1, hP.1.one_notMem, by simp⟩
    exact haQ (hP.2 Q hQ hQP ▸ ha)
  obtain ⟨s, n, hs, h⟩ := h0
  refine ⟨s, n, hs, Nat.one_le_iff_ne_zero.mpr ?_, h.symm⟩
  rintro rfl
  exact hs (by rw [← mul_one s, ← pow_zero a, ← h]; exact P.zero_mem)

/-- Step 3. The least exponent gives the nonzero partner `b = s a ^ (n - 1)`. -/
theorem partner {P : Ideal R} (hP : IsMinimalPrime P) {a : R} (ha : a ∈ P) :
    ∃ b, b ≠ 0 ∧ a * b = 0 := by
  classical
  obtain ⟨s, n, hs, hn, h⟩ := product_zero hP ha
  have ex : ∃ n, 1 ≤ n ∧ s * a ^ n = 0 := ⟨n, hn, h⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
  refine ⟨s * a ^ k, fun hb => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hs (by rw [← mul_one s, ← pow_zero a, hb]; exact P.zero_mem)
    · exact Nat.find_min ex (m := k) (by omega) ⟨hpos, hb⟩
  · rw [hk] at h2
    rw [← h2]; ring

/-- Step 4. A prime ideal without `b` contains a minimal one, and this one contains `a`. -/
theorem in_minimal (red : ∀ x : R, IsNilpotent x → x = 0) {a b : R} (hb : b ≠ 0)
    (hab : a * b = 0) : ∃ P : Ideal R, IsMinimalPrime P ∧ a ∈ P := by
  obtain ⟨Q, hQ, -, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ (Submonoid.powers b)
    (Set.disjoint_left.mpr fun x hx hM => by
      obtain ⟨n, rfl⟩ := hM
      exact hb (red b ⟨n, Ideal.mem_bot.mp hx⟩))
  obtain ⟨P, hP, hPQ⟩ := exists_minimal Q hQ
  have hbP : b ∉ P := fun h =>
    Set.disjoint_left.mp hd (hPQ h) (Submonoid.mem_powers b)
  exact ⟨P, hP, (hP.1.mem_or_mem (hab ▸ P.zero_mem : a * b ∈ P)).resolve_right hbP⟩

end General

/-- The ring `ℤ[X]/(X², 5X)` of the example. -/
abbrev E : Type := ℤ[X] ⧸ (Ideal.span {X ^ 2, 5 * X} : Ideal ℤ[X])

/-- The class of `X`. -/
noncomputable abbrev x : E := Ideal.Quotient.mk _ X

theorem x_ne_zero : x ≠ 0 := by
  intro h
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h : (a * X ^ 2 + b * (5 * X)).coeff 1 = (X : ℤ[X]).coeff 1 := by rw [h]
  have e : a * X ^ 2 + b * (5 * X) = (a * X + C 5 * b) * X := by
    rw [show (C 5 : ℤ[X]) = 5 from rfl]; ring
  simp only [e, coeff_mul_X, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero,
    zero_add, coeff_X_one] at h
  omega

theorem x_sq : x ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem five_x : 5 * x = 0 := by
  have : (5 : E) * x = Ideal.Quotient.mk _ (5 * X) := by
    rw [map_mul, map_ofNat]
  rw [this]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- The map onto `ℤ` that takes the constant coefficient. -/
noncomputable def const : E →+* ℤ :=
  Ideal.Quotient.lift _ (evalRingHom 0) (by
    intro f hf
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
    simp)

theorem ker_const : RingHom.ker const = Ideal.span {x} := by
  ext f
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have h : f.eval 0 = 0 := h
    exact map_dvd (Ideal.Quotient.mk _) (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero]))
  · rintro ⟨g, h⟩
    rw [h, map_mul, show const x = 0 from (by simp [const]), zero_mul]

/-- Step 5. The quotient by `(x)` is `ℤ`, so `(x)` is prime, and it lies in every prime ideal. -/
theorem minimal_iff (P : Ideal E) : IsMinimalPrime P ↔ P = Ideal.span {x} := by
  have hx : (Ideal.span {x}).IsPrime := ker_const ▸ RingHom.ker_isPrime const
  have hle : ∀ Q : Ideal E, Q.IsPrime → Ideal.span {x} ≤ Q := fun Q hQ =>
    (Ideal.span_singleton_le_iff_mem _).mpr
      (hQ.mem_of_pow_mem 2 (x_sq ▸ Q.zero_mem))
  constructor
  · exact fun h => (h.2 _ hx (hle P h.1)).symm
  · rintro rfl
    exact ⟨hx, fun Q hQ h => le_antisymm h (hle Q hQ)⟩

theorem five_notMem : (5 : E) ∉ Ideal.span {x} := by
  rw [← ker_const, RingHom.mem_ker, map_ofNat]
  norm_num

/-- `ring.spec.minimal.proof`: parts (a), (b), (c) and the example `ℤ[X]/(X², 5X)`. -/
theorem minimal :
    (∀ (R : Type*) [CommRing R],
      (∀ P : Ideal R, P.IsPrime → ∃ Q : Ideal R, IsMinimalPrime Q ∧ Q ≤ P) ∧
      (∀ P : Ideal R, IsMinimalPrime P → ∀ a ∈ P,
        (∃ s n, s ∉ P ∧ 1 ≤ n ∧ s * a ^ n = 0) ∧ ∃ b, b ≠ 0 ∧ a * b = 0) ∧
      ((∀ y : R, IsNilpotent y → y = 0) → ∀ a : R,
        (∃ b, b ≠ 0 ∧ a * b = 0) ↔ ∃ P : Ideal R, IsMinimalPrime P ∧ a ∈ P)) ∧
    (5 * x = 0 ∧ x ≠ 0 ∧ (∀ P : Ideal E, IsMinimalPrime P ↔ P = Ideal.span {x}) ∧
      (5 : E) ∉ Ideal.span {x}) :=
  ⟨fun _ _ => ⟨exists_minimal, fun _ hP _ ha => ⟨product_zero hP ha, partner hP ha⟩,
    fun red _ => ⟨fun ⟨_, hb, hab⟩ => in_minimal red hb hab, fun ⟨_, hP, ha⟩ => partner hP ha⟩⟩,
    five_x, x_ne_zero, minimal_iff, five_notMem⟩

end Arche.Lessons.Next.N1Shape.Minimal
