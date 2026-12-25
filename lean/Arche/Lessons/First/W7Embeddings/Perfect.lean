import Arche.Lessons.First.W7Embeddings.SharedCount
import Arche.Lessons.Rings.InseparableShape

/-!
# Which fields are perfect

Certifies `fld.embeddings.perfect.proof`, with the example `𝔽_p(t)` of the statement.
-/

namespace Arche.Lessons.First.W7Embeddings.Perfect

open Polynomial Arche.Multiple SharedCount

universe u

variable {K : Type u} [Field K]

/-- `K` is perfect exactly if every irreducible polynomial has only simple roots, because the monic
irreducible polynomials are the minimal polynomials of their roots. -/
theorem perfect_iff : SharedCount.Perfect K ↔ ∀ f : K[X], Irreducible f → AllSimple f := by
  constructor
  · intro h f hf E _ _ a ha
    -- `f` is a multiple by a constant of the minimal polynomial of `a` over `K`, in `K(a)`
    have hai : IsAlgebraic K a := ⟨f, hf.ne_zero, ha⟩
    have fin := IntermediateField.adjoin.finiteDimensional hai.isIntegral
    have hs := (sepElt_iff.mp (h (IntermediateField.adjoin K {a})
      (fun x => Algebra.IsAlgebraic.isAlgebraic x)
      (IntermediateField.AdjoinSimple.gen K a))).2
    rw [IntermediateField.minpoly_gen] at hs
    have assoc : Associated (minpoly K a) f :=
      (minpoly.irreducible hai.isIntegral).associated_of_dvd hf (minpoly.dvd K a ha)
    exact simpleEverywhere hf.ne_zero (hs.of_dvd assoc.symm.dvd) a ha
  · intro h E _ _ alg a
    exact ⟨alg a, h _ (minpoly.irreducible (alg a).isIntegral)⟩

/-- Step 1. The leading coefficient of `f'` is `n` times that of `f`, so `f' ≠ 0`. -/
theorem step1 [CharZero K] : SharedCount.Perfect K := by
  refine perfect_iff.mpr fun f hf => (irredSimple hf).mpr fun h0 => ?_
  have hn : 0 < f.natDegree := hf.natDegree_pos
  have h := coeff_derivative f (f.natDegree - 1)
  rw [h0, coeff_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hn, coeff_natDegree] at h
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) (Nat.cast_ne_zero.mpr hn.ne') h.symm

section Prime
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]
include hp

/-- Step 2, the formula: a polynomial with derivative 0 is `c_0 + c_1 X^p + ⋯ + c_k X^{pk}`, and
`p`th roots `d_i` of the `c_i` give `f = (d_0 + d_1 X + ⋯ + d_k X^k)^p`. -/
theorem is_power (h : ∀ c : K, ∃ d : K, d ^ p = c) {f : K[X]} (hf : derivative f = 0) :
    ∃ g : K[X], f = g ^ p := by
  have hp0 : 0 < p := hp.out.pos
  choose d hd using h
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), C (d (f.coeff (p * i))) * X ^ i, ?_⟩
  rw [sum_pow_char]
  simp only [mul_pow, ← C_pow, hd, ← pow_mul]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : p ∣ n
  · obtain ⟨k, rfl⟩ := hn
    have e (i : ℕ) : p * k = i * p ↔ k = i := by
      rw [mul_comm i p]; exact Nat.mul_right_inj hp0.ne'
    simp only [e, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have := Nat.le_mul_of_pos_left k hp0
      omega
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hn ⟨i, by rw [h, mul_comm]⟩]
    by_contra h0
    exact hn ((vanish p).mp hf n h0)

/-- Step 2. If every element is a `p`th power, an irreducible `f` has `f' ≠ 0`. -/
theorem step2 (h : ∀ c : K, ∃ d : K, d ^ p = c) : SharedCount.Perfect K := by
  refine perfect_iff.mpr fun f hf => (irredSimple hf).mpr fun h0 => ?_
  obtain ⟨g, rfl⟩ := is_power p h h0
  exact not_irreducible_pow hp.out.ne_one hf

/-- Step 3. Over a perfect field the minimal polynomial `(X - b)^k` of a root `b` of `X^p - c` has
`k = 1`, so `b` lies in `K`. -/
theorem step3 (h : SharedCount.Perfect K) (c : K) : ∃ d : K, d ^ p = c := by
  -- a root in an extension
  have hdeg : (X ^ p - C c : K[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C hp.out.pos]
    exact_mod_cast hp.out.ne_zero
  let E := (X ^ p - C c : K[X]).SplittingField
  obtain ⟨b, hbc⟩ : ∃ b : E, b ^ p = algebraMap K E c := by
    obtain ⟨b, hb⟩ := (SplittingField.splits (X ^ p - C c : K[X])).exists_eval_eq_zero
      (by rwa [degree_map])
    exact ⟨b, by simpa [sub_eq_zero] using hb⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have factor : (X ^ p - C c : K[X]).map (algebraMap K E) = (X - C b) ^ p := by
    rw [sub_pow_char, ← C_pow, hbc]
    simp
  have alg (x : E) : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  -- the minimal polynomial is `(X - b)^k`
  have hdvd : (minpoly K b).map (algebraMap K E) ∣ (X - C b) ^ p := by
    rw [← factor]
    exact Polynomial.map_dvd _ (minpoly.dvd K b (by simp [hbc]))
  obtain ⟨k, -, hk⟩ := (dvd_prime_pow (prime_X_sub_C b) p).mp hdvd
  have hk : (minpoly K b).map (algebraMap K E) = (X - C b) ^ k :=
    eq_of_monic_of_associated ((minpoly.monic (alg b).isIntegral).map _)
      ((monic_X_sub_C b).pow k) hk
  -- it has only simple roots
  have hk1 : k = 1 := by
    have := (h E alg b).2 E b (minpoly.aeval K b)
    rwa [hk, rootMultiplicity_X_sub_C_pow] at this
  -- so its constant coefficient gives `b ∈ K`
  have hcoeff := congrArg (fun q => q.coeff 0) hk
  simp only [hk1, pow_one, coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hcoeff
  refine ⟨-(minpoly K b).coeff 0, (algebraMap K E).injective ?_⟩
  rw [map_pow, map_neg, hcoeff, neg_neg, hbc]

end Prime

/-- Step 4. In a finite field `x ↦ x^p` is injective, hence surjective. -/
theorem step4 [Finite K] : SharedCount.Perfect K := by
  -- the characteristic is a prime number, since otherwise `1, 1 + 1, …` are all different
  obtain ⟨p, hc⟩ := CharP.exists K
  have hp : p.Prime := by
    refine (CharP.char_is_prime_or_zero K p).resolve_right fun h0 => ?_
    subst h0
    have := CharP.charP_to_charZero K
    exact not_injective_infinite_finite (Nat.cast : ℕ → K) Nat.cast_injective
  have : Fact p.Prime := ⟨hp⟩
  have inj : Function.Injective fun x : K => x ^ p := by
    intro x y hxy
    have : (x - y) ^ p = 0 := by rw [sub_pow_char, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp (pow_eq_zero_iff hp.ne_zero |>.mp this)
  exact step2 p (Finite.injective_iff_surjective.mp inj)

/-- `fld.embeddings.perfect.proof`, parts (a), (b), (c), and the example of the statement. -/
theorem perfect :
    (∀ (K : Type u) [Field K] [CharZero K], SharedCount.Perfect K) ∧
    (∀ (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p],
      SharedCount.Perfect K ↔ ∀ c : K, ∃ d : K, d ^ p = c) ∧
    (∀ (K : Type u) [Field K] [Finite K], SharedCount.Perfect K) ∧
    ∀ (p : ℕ) [Fact p.Prime], (¬ ∃ x : RatFunc (ZMod p), x ^ p = RatFunc.X) ∧
      ¬ SharedCount.Perfect (RatFunc (ZMod p)) := by
  refine ⟨fun K _ _ => step1, fun K _ p _ _ => ⟨step3 p, step2 p⟩, fun K _ _ => step4,
    fun p _ => ⟨fun ⟨x, hx⟩ => no_root p x hx, fun h => ?_⟩⟩
  obtain ⟨x, hx⟩ := step3 p h RatFunc.X
  exact no_root p x hx

end Arche.Lessons.First.W7Embeddings.Perfect
