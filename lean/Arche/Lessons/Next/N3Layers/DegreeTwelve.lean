import Arche.Lessons.Next.N3Layers.SharedLinear

/-!
# Irreducible polynomials of degree twelve

Certifies `x.fld.layers.degree-twelve.solution`. `F(t)` is `RatFunc F`.
-/

namespace Arche.Lessons.Next.N3Layers.DegreeTwelve

open Polynomial SharedLinear

universe u v

section Numbers

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- Step 1. The number of different roots is `12 / p^d`, where `p^d` divides `12`. -/
theorem quotient {f : K[X]} (hi : Irreducible f) (hn : f.natDegree = 12)
    (hs : (f.map (algebraMap K L)).Splits) (p : ℕ) (hp : p.Prime) [hc : CharP K p] :
    ∃ d, p ^ d ∣ 12 ∧ (f.rootSet L).ncard = 12 / p ^ d := by
  obtain ⟨e, -, -, ⟨hd, hr⟩, -, h⟩ := Multiplicity.equal_multiplicity hi hs
  obtain ⟨d, -, rfl⟩ := h p hp hc
  rw [hn] at hd hr
  exact ⟨d, hd, hr⟩

/-- The powers of `p` that divide `12` have an exponent below `4`. -/
theorem small {p d : ℕ} (hp : 2 ≤ p) (h : p ^ d ∣ 12) : d < 4 := by
  by_contra! hd
  have h1 : 2 ^ 4 ≤ p ^ d :=
    (Nat.pow_le_pow_left hp 4).trans (Nat.pow_le_pow_right (by omega) hd)
  have h2 := Nat.le_of_dvd (by norm_num) h
  omega

/-- Part (a). -/
theorem numbers {f : K[X]} (hi : Irreducible f) (hn : f.natDegree = 12)
    (hs : (f.map (algebraMap K L)).Splits) :
    (CharZero K → (f.rootSet L).ncard = 12) ∧
    (CharP K 5 → (f.rootSet L).ncard = 12) ∧
    (CharP K 2 → (f.rootSet L).ncard ∈ ({12, 6, 3} : Set ℕ)) ∧
    (CharP K 3 → (f.rootSet L).ncard ∈ ({12, 4} : Set ℕ)) := by
  refine ⟨fun h0 => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨e, -, -, ⟨-, hr⟩, h, -⟩ := Multiplicity.equal_multiplicity hi hs
    rw [hr, h h0, hn]
  · -- of the powers of `5` only `1` divides `12`
    obtain ⟨d, hd, hr⟩ := quotient hi hn hs 5 (by norm_num)
    have := small (by norm_num) hd
    interval_cases d <;> simp_all
  · -- `1, 2, 4`
    obtain ⟨d, hd, hr⟩ := quotient hi hn hs 2 (by norm_num)
    have := small (by norm_num) hd
    interval_cases d <;> simp_all
  · -- `1, 3`
    obtain ⟨d, hd, hr⟩ := quotient hi hn hs 3 (by norm_num)
    have := small (by norm_num) hd
    interval_cases d <;> simp_all

end Numbers

/-- The largest common power of `p` in the exponents, if the exponents are `12`, `k` and
perhaps `0`. -/
theorem largest {K : Type u} [Field K] {f : K[X]} {k p d : ℕ} (h12 : f.coeff 12 ≠ 0)
    (hk : f.coeff k ≠ 0) (h : ∀ i, f.coeff i ≠ 0 → i = 12 ∨ i = k ∨ i = 0) (d12 : p ^ d ∣ 12)
    (dk : p ^ d ∣ k) (no : ¬ (p ^ (d + 1) ∣ 12 ∧ p ^ (d + 1) ∣ k)) :
    IsGreatest {d : ℕ | ∀ i, f.coeff i ≠ 0 → p ^ d ∣ i} d := by
  constructor
  · intro i hi
    rcases h i hi with rfl | rfl | rfl
    exacts [d12, dk, dvd_zero _]
  · intro n hn
    by_contra! hlt
    exact no ⟨(pow_dvd_pow p hlt).trans (hn _ h12), (pow_dvd_pow p hlt).trans (hn _ hk)⟩

section Examples

variable {F : Type u} [Field F]

/-- The number of roots of `X¹² + tXᵏ + t`, where `0 < k < 12`. -/
theorem trinomial (p : ℕ) [Fact p.Prime] [CharP F p] {k d : ℕ} (k0 : 0 < k) (hk : k < 12)
    (d12 : p ^ d ∣ 12) (dk : p ^ d ∣ k) (no : ¬ (p ^ (d + 1) ∣ 12 ∧ p ^ (d + 1) ∣ k)) :
    HasRoots.{u, v} (X ^ 12 + C t * X ^ k + C t : (RatFunc F)[X]) (12 / p ^ d) (p ^ d) := by
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  obtain ⟨hi, hn⟩ := irreducible_trinomial (F := F) k0 hk
  have co (i : ℕ) : (X ^ 12 + C t * X ^ k + C t : (RatFunc F)[X]).coeff i =
      (if i = 12 then 1 else 0) + (if i = k then t else 0) + (if i = 0 then t else 0) := by
    simp [coeff_X_pow, coeff_C]
  have h := hasRoots_of_largest.{u, v} hi p (d := d) (largest (k := k) ?_ ?_ ?_ d12 dk no)
  · rwa [hn] at h
  · rw [co, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · rw [co, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    simp [RatFunc.X_ne_zero]
  · intro i hi
    by_contra! hc
    exact hi (by rw [co, ite_eq_right hc.1, ite_eq_right hc.2.1, ite_eq_right hc.2.2]; simp)

/-- The number of roots of `X¹² + t`. -/
theorem binomial (p : ℕ) [Fact p.Prime] [CharP F p] {d : ℕ}
    (d12 : p ^ d ∣ 12) (no : ¬ p ^ (d + 1) ∣ 12) :
    HasRoots.{u, v} (X ^ 12 + C t : (RatFunc F)[X]) (12 / p ^ d) (p ^ d) := by
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have co (i : ℕ) : (X ^ 12 + C t : (RatFunc F)[X]).coeff i =
      (if i = 12 then 1 else 0) + (if i = 0 then t else 0) := by
    simp [coeff_X_pow, coeff_C]
  have h := hasRoots_of_largest.{u, v} (irreducible_pow_add (F := F) (n := 12) (by norm_num)) p
    (d := d) (largest (k := 12) ?_ ?_ ?_ d12 d12 fun h => no h.1)
  · rwa [natDegree_X_pow_add_C] at h
  · simp
  · simp
  · intro i hi
    by_contra! hc
    exact hi (by rw [co, ite_eq_right hc.1, ite_eq_right hc.2.2]; simp)

end Examples

/-- `x.fld.layers.degree-twelve.solution`. (a) An irreducible polynomial of degree `12` over a field
of characteristic `0` or `5` has `12` different roots in a splitting field, in characteristic `2` it
has `12`, `6` or `3`, and in characteristic `3` it has `12` or `4`.
(b) Over `𝔽₂(t)` and `𝔽₃(t)` the polynomials `X¹² + tX + t`, `X¹² + tX² + t` and `X¹² + t` are
irreducible of degree `12`. Over `𝔽₂(t)` they have `12`, `6` and `3` different roots, and over
`𝔽₃(t)` the first has `12` and the last has `4`. (`HasRoots f n e` gives the number `n` and the
common multiplicity `e`.) -/
theorem degree_twelve :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (f : K[X]), Irreducible f →
      f.natDegree = 12 → IsSplittingField K L f →
      (CharZero K → (f.rootSet L).ncard = 12) ∧
      (CharP K 5 → (f.rootSet L).ncard = 12) ∧
      (CharP K 2 → (f.rootSet L).ncard ∈ ({12, 6, 3} : Set ℕ)) ∧
      (CharP K 3 → (f.rootSet L).ncard ∈ ({12, 4} : Set ℕ))) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, p = 2 ∨ p = 3 →
      (Irreducible (X ^ 12 + C (t (F := ZMod p)) * X + C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]) ∧
        (X ^ 12 + C (t (F := ZMod p)) * X + C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]).natDegree = 12) ∧
      (Irreducible (X ^ 12 + C (t (F := ZMod p)) * X ^ 2 + C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]) ∧
        (X ^ 12 + C (t (F := ZMod p)) * X ^ 2 + C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]).natDegree = 12) ∧
      (Irreducible (X ^ 12 + C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]) ∧
        (X ^ 12 + C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]).natDegree = 12)) ∧
    (HasRoots.{0, v} (X ^ 12 + C t * X + C t : (RatFunc (ZMod 2))[X]) 12 1 ∧
      HasRoots.{0, v} (X ^ 12 + C t * X ^ 2 + C t : (RatFunc (ZMod 2))[X]) 6 2 ∧
      HasRoots.{0, v} (X ^ 12 + C t : (RatFunc (ZMod 2))[X]) 3 4) ∧
    (HasRoots.{0, v} (X ^ 12 + C t * X + C t : (RatFunc (ZMod 3))[X]) 12 1 ∧
      HasRoots.{0, v} (X ^ 12 + C t : (RatFunc (ZMod 3))[X]) 4 3) := by
  refine ⟨fun K L _ _ _ f hi hn hf => numbers hi hn hf.splits', fun p _ _ => ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using irreducible_trinomial (F := ZMod p) (n := 12) (k := 1) (by norm_num) (by norm_num)
  · exact irreducible_trinomial (by norm_num) (by norm_num)
  · exact ⟨irreducible_pow_add (by norm_num), natDegree_X_pow_add_C⟩
  · simpa using trinomial.{0, v} (F := ZMod 2) 2 (k := 1) (d := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using trinomial.{0, v} (F := ZMod 2) 2 (k := 2) (d := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using binomial.{0, v} (F := ZMod 2) 2 (d := 2) (by norm_num) (by norm_num)
  · simpa using trinomial.{0, v} (F := ZMod 3) 3 (k := 1) (d := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using binomial.{0, v} (F := ZMod 3) 3 (d := 1) (by norm_num) (by norm_num)

end Arche.Lessons.Next.N3Layers.DegreeTwelve
