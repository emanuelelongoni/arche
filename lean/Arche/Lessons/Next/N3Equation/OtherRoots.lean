import Arche.Lessons.Galois.Cubics

/-!
# What one root of a cubic knows about the others

Certifies `fld.equation.other-roots.proof`.
-/

namespace Arche.Lessons.Next.N3Equation.OtherRoots

open Polynomial IntermediateField Module

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The sum of the three roots is 0, because the cubic has no term `x²`. -/
theorem sum_zero {p q a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ^ 3 + p * a + q = 0) (hb : b ^ 3 + p * b + q = 0) (hc : c ^ 3 + p * c + q = 0) :
    a + b + c = 0 := by
  have h1 : a ^ 2 + a * b + b ^ 2 + p = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination ha - hb
  have h2 : a ^ 2 + a * c + c ^ 2 + p = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
    linear_combination ha - hc
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
  linear_combination h1 - h2

/-- Step 1. The sum and the difference of the other two roots are known. -/
theorem formula {p a b c : E} (h2 : (2 : E) ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
    (hs : a + b + c = 0) (hd : 3 * a ^ 2 + p = (a - b) * (a - c)) :
    3 * a ^ 2 + p ≠ 0 ∧
    b = 1 / 2 * (-a + (a - b) * (a - c) * (b - c) / (3 * a ^ 2 + p)) ∧
    c = 1 / 2 * (-a - (a - b) * (a - c) * (b - c) / (3 * a ^ 2 + p)) := by
  have h0 : 3 * a ^ 2 + p ≠ 0 :=
    hd ▸ mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  have diff : (a - b) * (a - c) * (b - c) / (3 * a ^ 2 + p) = b - c := by
    rw [← hd, mul_div_cancel_left₀ _ h0]
  have sum : b + c = -a := by linear_combination hs
  refine ⟨h0, ?_, ?_⟩ <;> rw [diff, ← sum] <;> field_simp <;> ring

/-- `fld.equation.other-roots.proof`. With `δ = (a - b)(a - c)(b - c)` and `D = δ²`:
`D = -4p³ - 27q²`; part (a), the derivative at `a` and the two formulas; and part (b), for an
irreducible cubic. -/
theorem other_roots (h2 : (2 : K) ≠ 0) (p q : K) (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : aeval a (X ^ 3 + C p * X + C q) = 0) (hb : aeval b (X ^ 3 + C p * X + C q) = 0)
    (hc : aeval c (X ^ 3 + C p * X + C q) = 0) (δ f' : E)
    (hδ : δ = (a - b) * (a - c) * (b - c))
    (hf' : f' = aeval a (derivative (X ^ 3 + C p * X + C q))) :
    δ ^ 2 = algebraMap K E (-4 * p ^ 3 - 27 * q ^ 2) ∧
    (f' = 3 * a ^ 2 + algebraMap K E p ∧ f' ≠ 0 ∧
      b = 1 / 2 * (-a + δ / f') ∧ c = 1 / 2 * (-a - δ / f')) ∧
    (Irreducible (X ^ 3 + C p * X + C q) →
      ((b ∈ K⟮a⟯ ∧ c ∈ K⟮a⟯) ↔ IsSquare (-4 * p ^ 3 - 27 * q ^ 2))) := by
  have h2' : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K E)).mpr h2
  have ha' : a ^ 3 + algebraMap K E p * a + algebraMap K E q = 0 := by simpa using ha
  have hb' : b ^ 3 + algebraMap K E p * b + algebraMap K E q = 0 := by simpa using hb
  have hc' : c ^ 3 + algebraMap K E p * c + algebraMap K E q = 0 := by simpa using hc
  have hs := sum_zero hab hac hbc ha' hb' hc'
  have hD : δ ^ 2 = algebraMap K E (-4 * p ^ 3 - 27 * q ^ 2) := by
    have := Arche.Lessons.Galois.Cubics.formula a b c _ _ hab hac hbc ha' hb' hc'
    rw [hδ]
    rw [map_sub, map_mul, map_mul, map_neg, map_pow, map_pow, map_ofNat, map_ofNat]
    exact this
  have e : f' = 3 * a ^ 2 + algebraMap K E p := by
    rw [hf']
    simp only [derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
      map_add, map_mul, map_pow, aeval_X, aeval_C, map_natCast, mul_one, add_zero]
    norm_num
  have hd : 3 * a ^ 2 + algebraMap K E p = (a - b) * (a - c) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination hb' - hc' + (b - c) * (2 * a - b - c) * hs
  obtain ⟨h0, fb, fc⟩ := formula h2' hab hac hs hd
  rw [← hδ, ← e] at fb fc
  rw [← e] at h0
  refine ⟨hD, ⟨e, h0, fb, fc⟩, fun irr => ?_⟩
  have ma : a ∈ K⟮a⟯ := mem_adjoin_simple_self K a
  have mK (x : K) : algebraMap K E x ∈ K⟮a⟯ := (K⟮a⟯).algebraMap_mem x
  have two : (2 : E) ∈ K⟮a⟯ := by simpa only [map_ofNat] using mK 2
  constructor
  · -- `δ ∈ K(a)`, its degree is at most 2 and divides 3
    rintro ⟨mb, mc⟩
    have mδ : δ ∈ K⟮a⟯ := by
      rw [hδ]
      exact mul_mem (mul_mem (sub_mem ma mb) (sub_mem ma mc)) (sub_mem mb mc)
    set D := -4 * p ^ 3 - 27 * q ^ 2
    have mon : (X ^ 3 + C p * X + C q : K[X]).Monic := by monicity!
    have ia : IsIntegral K a := ⟨_, mon, ha⟩
    have iδ : IsIntegral K δ := ⟨X ^ 2 - C D, monic_X_pow_sub_C D two_ne_zero, by simp [hD]⟩
    have deg : finrank K K⟮a⟯ = 3 := by
      rw [adjoin.finrank ia, ← minpoly.eq_of_irreducible_of_monic irr ha mon]
      compute_degree!
    have := adjoin.finiteDimensional ia
    have dv : finrank K K⟮δ⟯ ∣ 3 := deg ▸ finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr mδ)
    have le : finrank K K⟮δ⟯ ≤ 2 := by
      rw [adjoin.finrank iδ]
      refine (natDegree_le_natDegree (minpoly.min K δ (monic_X_pow_sub_C D two_ne_zero)
        (by simp [hD]))).trans ?_
      rw [natDegree_X_pow_sub_C]
    have one : finrank K K⟮δ⟯ = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp dv with h | h
      · exact h
      · omega
    have hbot := finrank_adjoin_simple_eq_one_iff.mp one
    obtain ⟨d, hd⟩ := mem_bot.mp hbot
    refine ⟨d, (algebraMap K E).injective ?_⟩
    rw [← hD, ← hd, map_mul, pow_two]
  · -- `δ` is one of the two square roots of `D`
    rintro ⟨d, hd⟩
    have mδ : δ ∈ K⟮a⟯ := by
      rw [hd, map_mul, ← pow_two] at hD
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with h | h
      · exact h ▸ mK d
      · exact h ▸ neg_mem (mK d)
    have mf : f' ∈ K⟮a⟯ := by
      rw [e]
      exact add_mem (mul_mem (by simpa only [map_ofNat] using mK 3) (pow_mem ma 2)) (mK p)
    have half := div_mem (one_mem K⟮a⟯) two
    constructor
    · rw [fb]
      exact mul_mem half (add_mem (neg_mem ma) (div_mem mδ mf))
    · rw [fc]
      exact mul_mem half (sub_mem (neg_mem ma) (div_mem mδ mf))

end Arche.Lessons.Next.N3Equation.OtherRoots
