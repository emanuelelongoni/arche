import Arche.Lessons.Frobenius.Quadratic
import Mathlib.Data.Nat.Fib.Basic

/-! # Primes and Fibonacci numbers -/

namespace Arche.Lessons.Frobenius.Fibonacci

open NumberField Ideal IntermediateField
open Arche.Lessons.Frobenius

/-- `F_n (α - β) = α ^ n - β ^ n` for the two roots of `X ^ 2 = X + 1`. -/
lemma binet {R : Type*} [CommRing R] {α β : R} (ha : α ^ 2 = α + 1) (hb : β ^ 2 = β + 1) (n : ℕ) :
    (Nat.fib n : R) * (α - β) = α ^ n - β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    rw [Nat.fib_add_two]
    push_cast
    rw [add_mul, h1, h2]
    linear_combination -(α ^ n) * ha + β ^ n * hb

section
variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {5} ℚ L]

/-- Step 1. `Fr_p` fixes `√5` for `p ≡ ±1` modulo `5` and changes its sign for `p ≡ ±2`. -/
theorem step1 {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ 5) {x : 𝓞 L} (hx : x ^ 2 = (5 : ℤ))
    {p : ℕ} [hp : Fact p.Prime] (h5 : p ≠ 5) {σ : Gal(L/ℚ)} (hσ : σ • ζ = ζ ^ p) :
    ((p % 5 = 1 ∨ p % 5 = 4) → σ • x = x) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → σ • x = -x) := by
  obtain ⟨χ, act, -⟩ := Quadratic.step2 (n := 5) hζ (by norm_num) hx
  have gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {5} ℚ L
  -- the group `(ℤ/5)ˣ` is cyclic with the generator `2`
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
  have gen : ∀ a : (ZMod 5)ˣ, a = 1 ∨ a = u ∨ a = u ^ 2 ∨ a = u ^ 3 := by decide
  -- `√5` is not rational, so `χ` is not trivial
  have nontriv : χ u = -1 := by
    refine (Int.units_eq_one_or (χ u)).resolve_left fun h1 => ?_
    have triv (a : (ZMod 5)ˣ) : χ a = 1 := by
      rcases gen a with rfl | rfl | rfl | rfl <;> simp [h1]
    have fixed (τ : Gal(L/ℚ)) : τ (x : L) = x := by
      have := act (IsCyclotomicExtension.Rat.galEquivZMod 5 L τ) τ
        (IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq 5 L τ hζ.pow_eq_one)
      rw [triv, Units.val_one, Int.cast_one, one_mul] at this
      exact congrArg (algebraMap (𝓞 L) L) this
    obtain ⟨r, hr⟩ := (IsGalois.mem_bot_iff_fixed _).mpr fixed
    have hr : algebraMap ℚ L r = (x : L) := hr
    have r2 : r ^ 2 = ((5 : ℤ) : ℚ) := by
      apply (algebraMap ℚ L).injective
      have := congrArg (algebraMap (𝓞 L) L) hx
      rw [map_pow, map_intCast] at this
      rw [map_pow, hr, map_intCast]
      exact this
    obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp ⟨r, by rw [← r2, sq]⟩
    have : m.natAbs * m.natAbs = 5 := by rw [← Int.natAbs_mul, ← hm]; rfl
    have : m.natAbs < 3 := by nlinarith
    interval_cases m.natAbs <;> omega
  have cop : p.Coprime 5 := (Nat.coprime_primes hp.out (by norm_num)).mpr h5
  have ac := act (ZMod.unitOfCoprime p cop) σ (by
    rw [hσ, Cyclotomic.pow_eq_iff hζ, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (Nat.mod_modEq p 5).symm)
  have val (k r : ℕ) (hr : p % 5 = r) (h : ((2 : ZMod 5) ^ k) = (r : ZMod 5)) :
      χ (ZMod.unitOfCoprime p cop) = (-1) ^ k := by
    have : ZMod.unitOfCoprime p cop = u ^ k := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      push_cast
      rw [h, ← hr, ZMod.natCast_mod]
    rw [this, map_pow, nontriv]
  constructor
  · rintro (h | h)
    · rw [ac, val 0 1 h (by decide)]; simp
    · rw [ac, val 2 4 h (by decide)]; simp
  · rintro (h | h)
    · rw [ac, val 1 2 h (by decide)]; simp
    · rw [ac, val 3 3 h (by decide)]; simp

omit [IsCyclotomicExtension {5} ℚ L] in
/-- Step 2. The two congruences for `α ^ p` and `β ^ p` modulo a prime ideal above `p`. -/
theorem step2 {α β : 𝓞 L} (ha : α ^ 2 = α + 1) (hb : β ^ 2 = β + 1) (hs : α + β = 1)
    (hab : α * β = -1) {p : ℕ} [hp : Fact p.Prime] (h5 : p ≠ 5) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (hQ : (p : 𝓞 L) ∈ Q) {σ : Gal(L/ℚ)} (hσ : IsArithFrobAt ℤ σ Q) :
    (σ • α = α → σ • β = β → p ∣ Nat.fib (p - 1)) ∧
    (σ • α = β → σ • β = α → p ∣ Nat.fib (p + 1)) := by
  have fro := (Element.frob_iff Q hQ σ).mp hσ
  have x2 : (α - β) ^ 2 = 5 := by linear_combination ha + hb - 2 * hab + hs
  have x0 : α - β ∉ Q := by
    intro h
    have : ((5 : ℤ) : 𝓞 L) ∈ Q := by
      have := Q.pow_mem_of_mem h 2 (by norm_num)
      rw [x2] at this
      exact_mod_cast this
    have := (Shared.int_mem Q hQ 5).mp this
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp (by exact_mod_cast this))
  have fin (m : ℕ) (h : α ^ m - β ^ m ∈ Q) : p ∣ Nat.fib m := by
    rw [← binet ha hb] at h
    have := (IsPrime.mem_or_mem ‹Q.IsPrime› h).resolve_right x0
    have := (Shared.int_mem Q hQ (Nat.fib m)).mp (by simpa using this)
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  constructor
  · intro h1 h2
    refine fin _ ?_
    have f1 := fro α
    have f2 := fro β
    rw [h1] at f1; rw [h2] at f2
    rw [show p - 1 = m by omega]
    rw [hm, pow_succ] at f1 f2
    -- `α ^ (p - 1) ≡ 1` and `β ^ (p - 1) ≡ 1`
    have g1 : α ^ m - 1 ∈ Q := by
      convert Q.mul_mem_right β f1 using 1
      linear_combination (α ^ m - 1) * hab
    have g2 : β ^ m - 1 ∈ Q := by
      convert Q.mul_mem_right α f2 using 1
      linear_combination (β ^ m - 1) * hab
    convert Q.sub_mem g1 g2 using 1
    ring
  · intro h1 h2
    refine fin _ ?_
    have f1 := fro α
    have f2 := fro β
    rw [h1] at f1; rw [h2] at f2
    -- `α ^ (p + 1) ≡ -1` and `β ^ (p + 1) ≡ -1`
    have g1 : α ^ (p + 1) + 1 ∈ Q := by
      convert Q.neg_mem (Q.mul_mem_right α f1) using 1
      linear_combination hab
    have g2 : β ^ (p + 1) + 1 ∈ Q := by
      convert Q.neg_mem (Q.mul_mem_right β f2) using 1
      linear_combination hab
    convert Q.sub_mem g1 g2 using 1
    ring

end

/-- x.nt.frobenius.fibonacci.solution. -/
theorem fibonacci (p : ℕ) [hp : Fact p.Prime] (_h2 : p ≠ 2) (h5 : p ≠ 5) :
    ((p % 5 = 1 ∨ p % 5 = 4) → p ∣ Nat.fib (p - 1)) ∧
    ((p % 5 = 2 ∨ p % 5 = 3) → p ∣ Nat.fib (p + 1)) := by
  obtain ⟨_, _⟩ := Cyclotomic.complex 5
  let L := ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))⟯
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ 5 :=
    ⟨_, (IsCyclotomicExtension.zeta_spec 5 ℚ L).toInteger_isPrimitiveRoot⟩
  -- `√5` and the golden ratio
  obtain ⟨y, hy, hy2⟩ := Quadratic.root_star L (Complex.isPrimitiveRoot_exp 5 (by norm_num))
    (mem_adjoin_simple_self ℚ _) (q := 5) (by norm_num) dvd_rfl
  have s5 : Reciprocity.qstar 5 = 5 := by decide
  rw [s5] at hy2
  obtain ⟨x, hxy, hx⟩ := Quadratic.integral (L := L) (y := ⟨y, hy⟩) (d := 5)
    (Subtype.ext (by push_cast; exact_mod_cast hy2))
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 L, 2 * α = 1 + x := by
    have xl : (algebraMap (𝓞 L) L x) ^ 2 = 5 := by
      rw [← map_pow, hx, map_intCast]; norm_num
    have int : IsIntegral ℤ ((1 + algebraMap (𝓞 L) L x) / 2) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, by monicity!, ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      linear_combination xl / 4
    obtain ⟨α, hα⟩ : ∃ α : 𝓞 L, algebraMap (𝓞 L) L α = (1 + algebraMap (𝓞 L) L x) / 2 :=
      ⟨⟨_, int⟩, rfl⟩
    refine ⟨α, RingOfIntegers.coe_injective ?_⟩
    rw [map_mul, hα, map_add, map_one, map_ofNat]
    ring
  have two : (2 : 𝓞 L) ≠ 0 := two_ne_zero
  have ha : α ^ 2 = α + 1 := by
    apply mul_left_cancel₀ (mul_ne_zero two two)
    push_cast at hx
    linear_combination (2 * α + x - 1) * hα + hx
  obtain ⟨Q, _, hQ⟩ := Element.exists_prime L p
  have hn : ¬ p ∣ 5 := fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp h)
  obtain ⟨unr, fro⟩ := Cyclotomic.partA hζ hn Q hQ
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {5} ℚ L
  obtain ⟨σ, hσ, -⟩ := (Element.partA Q hQ unr).1
  obtain ⟨c1, c2⟩ := step1 hζ hx h5 ((fro σ).mp hσ)
  obtain ⟨d1, d2⟩ := step2 (α := α) (β := 1 - α) ha (by linear_combination ha) (by ring)
    (by linear_combination -ha) h5 Q hQ hσ
  let s := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ
  have hs : 2 * (σ • α) = 1 + σ • x := by
    have := congrArg s hα
    rwa [map_mul, map_add, map_one, map_ofNat] at this
  have hs' : σ • (1 - α) = 1 - σ • α := by
    have := map_sub s 1 α
    rwa [map_one] at this
  constructor
  · intro h
    have e : σ • α = α := mul_left_cancel₀ two (by rw [hs, c1 h, hα])
    exact d1 e (by rw [hs', e])
  · intro h
    have e : σ • α = 1 - α := mul_left_cancel₀ two (by rw [hs, c2 h]; linear_combination hα)
    exact d2 e (by rw [hs', e]; ring)

end Arche.Lessons.Frobenius.Fibonacci
