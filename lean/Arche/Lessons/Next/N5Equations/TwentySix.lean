import Arche.Lessons.Next.N5Equations.MordellFamily

/-!
# One and twenty-seven: `1² + 26 = 3³` does not come from the cube of a number
-/

namespace Arche.Lessons.Next.N5Equations.TwentySix

open QuadraticAlgebra Arche.Lessons.Next.N1Gaussian.Shared
open Arche.Lessons.Next.N5Equations.MordellFamily

/-- The claim for one `d`: every solution comes from the cube of a number in `ℤ[√-d]`. -/
def Claim (d : ℤ) : Prop :=
  ∀ x y : ℤ, y ^ 2 + d = x ^ 3 → ∃ a b : ℤ, (y : S d) + s d = (a + b * s d) ^ 3

/-! ## The check -/

theorem not_cube (a b : ℤ) : (1 : S 26) + s 26 ≠ (a + b * s 26) ^ 3 := by
  intro h
  obtain ⟨h1, h2⟩ := coefficients (d := 26) (y := 1) (by simpa using h)
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1.symm) with rfl | rfl
  · have : (a - 3) * (a + 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k
    · obtain rfl : a = 3 := by omega
      norm_num at h2
    · obtain rfl : a = -3 := by omega
      norm_num at h2
  · -- `25` is not divisible by `3`
    omega

/-! ## The ideal `J` -/

/-- `J = (3, 1 + √-26)`. -/
def J : Ideal (S 26) := Ideal.span {3, 1 + s 26}
/-- `J̄ = (3, 1 - √-26)`. -/
def J' : Ideal (S 26) := Ideal.span {3, 1 - s 26}

theorem product_list :
    J * J' = Ideal.span {9, 3 + 3 * s 26, 3 - 3 * s 26, 27} := by
  rw [J, J', Ideal.span_pair_mul_span_pair]
  have e1 : (3 : S 26) * 3 = 9 := by decide
  have e2 : (3 : S 26) * (1 - s 26) = 3 - 3 * s 26 := by decide
  have e3 : (1 + s 26) * (3 : S 26) = 3 + 3 * s 26 := by decide
  have e4 : (1 + s 26) * (1 - s 26) = 27 := by decide
  rw [e1, e2, e3, e4, Set.insert_comm (3 - 3 * s 26)]

theorem product : J * J' = Ideal.span {3} := by
  rw [product_list]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl | rfl | rfl) <;>
      refine Ideal.mem_span_singleton.2 ?_
    · exact ⟨3, by decide⟩
    · exact ⟨1 + s 26, by decide⟩
    · exact ⟨1 - s 26, by decide⟩
    · exact ⟨9, by decide⟩
  · -- the ideal contains `9` and `6`
    rw [Ideal.span_singleton_le_iff_mem]
    set K := Ideal.span ({9, 3 + 3 * s 26, 3 - 3 * s 26, 27} : Set (S 26))
    have nine : (9 : S 26) ∈ K := Ideal.subset_span (by simp)
    have six : (6 : S 26) ∈ K := by
      have := K.add_mem (Ideal.subset_span (by simp) : 3 + 3 * s 26 ∈ K)
        (Ideal.subset_span (by simp) : 3 - 3 * s 26 ∈ K)
      rwa [show 3 + 3 * s 26 + (3 - 3 * s 26) = (6 : S 26) by decide] at this
    have := K.sub_mem nine six
    rwa [show (9 : S 26) - 6 = 3 by decide] at this

/-- The residue modulo `J`: `√-26` becomes `-1`. -/
def f : S 26 →+* ZMod 3 := evalMod 3 (-1) (by norm_num)
/-- The residue modulo `J̄`: `√-26` becomes `1`. -/
def f' : S 26 →+* ZMod 3 := evalMod 3 1 (by norm_num)

theorem ker_f : RingHom.ker f = J := by
  apply le_antisymm
  · intro z hz
    have h : ((z.re - z.im : ℤ) : ZMod 3) = 0 := by
      have : f z = 0 := hz
      rw [f, evalMod_apply] at this
      push_cast at this ⊢
      linear_combination this
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h
    refine Ideal.mem_span_pair.2 ⟨k, z.im, ?_⟩
    have hr : z.re = 3 * k + z.im := by push_cast at hk; omega
    ext <;> simp
    linarith
  · rw [J, Ideal.span_le]
    rintro z (rfl | rfl) <;> change f _ = 0 <;> decide

theorem ker_f' : RingHom.ker f' = J' := by
  apply le_antisymm
  · intro z hz
    have h : ((z.re + z.im : ℤ) : ZMod 3) = 0 := by
      have : f' z = 0 := hz
      rw [f', evalMod_apply] at this
      push_cast at this ⊢
      linear_combination this
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h
    refine Ideal.mem_span_pair.2 ⟨k, -z.im, ?_⟩
    have hr : z.re = 3 * k - z.im := by push_cast at hk; omega
    ext <;> simp
    linarith
  · rw [J', Ideal.span_le]
    rintro z (rfl | rfl) <;> change f' _ = 0 <;> decide

/-- The quotient `R/J` has three elements. -/
theorem card_J : Nat.card (S 26 ⧸ J) = 3 := by
  rw [← ker_f, Nat.card_congr (RingHom.quotientKerEquivOfSurjective (f := f)
    (evalMod_surjective (n := 3) (a := -1) (by norm_num) : Function.Surjective f)).toEquiv,
    Nat.card_zmod]

theorem card_J' : Nat.card (S 26 ⧸ J') = 3 := by
  rw [← ker_f', Nat.card_congr (RingHom.quotientKerEquivOfSurjective (f := f')
    (evalMod_surjective (n := 3) (a := 1) (by norm_num) : Function.Surjective f')).toEquiv,
    Nat.card_zmod]

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem maximal_J : J.IsMaximal := by
  rw [← ker_f]
  exact RingHom.ker_isMaximal_of_surjective f (evalMod_surjective _)

theorem maximal_J' : J'.IsMaximal := by
  rw [← ker_f']
  exact RingHom.ker_isMaximal_of_surjective f' (evalMod_surjective _)

/-- An ideal with `3` and `1 ± √-26` contains `2` and `3`, so it contains `1`. -/
theorem both {K : Ideal (S 26)} (h3 : (3 : S 26) ∈ K) (h1 : 1 + s 26 ∈ K) (h2 : 1 - s 26 ∈ K) :
    K = ⊤ := by
  have two := K.add_mem h1 h2
  rw [show 1 + s 26 + (1 - s 26) = (2 : S 26) by decide] at two
  have := K.sub_mem h3 two
  rw [show (3 : S 26) - 2 = 1 by decide] at this
  exact (Ideal.eq_top_iff_one K).2 this

theorem three_J : (3 : S 26) ∈ J := Ideal.subset_span (by simp)
theorem three_J' : (3 : S 26) ∈ J' := Ideal.subset_span (by simp)
theorem w_J : 1 + s 26 ∈ J := Ideal.subset_span (by simp)
theorem w_J' : 1 - s 26 ∈ J' := Ideal.subset_span (by simp)

theorem different : J ≠ J' := fun h =>
  maximal_J'.ne_top (both three_J' (h ▸ w_J) w_J')

theorem not_in_J' : 1 + s 26 ∉ J' := fun h => maximal_J'.ne_top (both three_J' h w_J')

/-- Conjugation exchanges the two ideals. -/
theorem conj_J : J.map (starRingEnd (S 26)) = J' := by
  rw [J, J', Ideal.map_span, Set.image_pair]
  congr 2

theorem admissible : Admissible 26 := mordellFamily.2.2.1.1

/-- `(1 + √-26) = J³`. -/
theorem cube_J : Ideal.span {1 + s 26} = J ^ 3 := by
  have := dedekind admissible
  have w : (1 + s 26) * (1 - s 26) = (3 : S 26) ^ 3 := by decide
  have dvd : Ideal.span {1 + s 26} ∣ J ^ 3 * J' ^ 3 := by
    rw [← mul_pow, product, Ideal.span_singleton_pow, ← w,
      ← Ideal.span_singleton_mul_span_singleton]
    exact dvd_mul_right _ _
  -- the factor `J̄` does not occur
  have cop : IsCoprime (Ideal.span {1 + s 26}) (J' ^ 3) := by
    apply IsCoprime.pow_right
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    exact maximal_J'.1.2 _ (lt_of_le_of_ne le_sup_left fun e => not_in_J' (by
      rw [e]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have J0 : J ≠ ⊥ := fun h => by
    have := three_J
    rw [h, Ideal.mem_bot] at this
    exact absurd this (by decide)
  obtain ⟨i, hi, ass⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime J0 maximal_J.isPrime) 3).1
    (cop.dvd_of_dvd_mul_right dvd)
  have e : Ideal.span {1 + s 26} = J ^ i := associated_iff_eq.1 ass
  -- the conjugate is the same power of `J̄`
  have e' : Ideal.span {1 - s 26} = J' ^ i := by
    rw [← conj_J, ← Ideal.map_pow, ← e, Ideal.map_span, Set.image_singleton]
    congr 2
  -- the product is `(27)`
  have p : Ideal.span {(3 : S 26) ^ 3} = Ideal.span {(3 : S 26) ^ i} := by
    rw [← w, ← Ideal.span_singleton_mul_span_singleton, e, e', ← mul_pow, product,
      Ideal.span_singleton_pow]
  have le := Ideal.span_singleton_le_span_singleton.1 p.ge
  have three : i = 3 := by
    obtain ⟨c, hc⟩ := le
    have r := (int_dvd_iff (n := 27) (z := (3 : S 26) ^ i)).1 ⟨c, by rw [hc]; norm_num⟩
    interval_cases i
    · exact absurd r.1 (by decide)
    · exact absurd r.1 (by decide)
    · exact absurd r.1 (by decide)
    · rfl
  rw [e, three]

/-- `J` is not principal, because `a² + 26b² = 3` is impossible. -/
theorem not_principal : ¬ J.IsPrincipal := by
  rintro ⟨g, hg⟩
  change J = Ideal.span {g} at hg
  have := dedekind admissible
  have n : Ideal.absNorm J = 3 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact card_J
  rw [hg, Ideal.absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply, norm_eq] at n
  have e : g.re ^ 2 + 26 * g.im ^ 2 = 3 := by
    have := sq_nonneg g.re
    have := sq_nonneg g.im
    simp only [zero_mul, add_zero] at n
    omega
  have b : g.im ^ 2 = 0 := by nlinarith [sq_nonneg g.re, sq_nonneg g.im]
  rw [b] at e
  have : g.re < 2 := by nlinarith
  have : -2 < g.re := by nlinarith
  interval_cases g.re <;> norm_num at e

/-- nt.equations.false-twenty-six.witness. -/
theorem falseTwentySix :
    (¬ ∀ d : ℤ, Admissible d → Claim d) ∧
    (Admissible 26 ∧ (1 : ℤ) ^ 2 + 26 = 3 ^ 3 ∧
      ∀ a b : ℤ, (1 : S 26) + s 26 ≠ (a + b * s 26) ^ 3) ∧
    (J * J' = Ideal.span {9, 3 + 3 * s 26, 3 - 3 * s 26, 27} ∧ J * J' = Ideal.span {3} ∧
      (Nat.card (S 26 ⧸ J) = 3 ∧ Nat.card (S 26 ⧸ J') = 3) ∧ (J.IsPrime ∧ J'.IsPrime) ∧ J ≠ J' ∧
      Ideal.span {1 + s 26} = J ^ 3 ∧ ¬ J.IsPrincipal) ∧
    ((26 : ℤ) = 3 * 3 ^ 2 - 1 ∧ (35 : ℤ) = 3 ^ 2 + 26 ∧ (207 : ℤ) = -(3 ^ 3 - 3 * 3 * 26) ∧
      (207 : ℤ) ^ 2 + 26 = 35 ^ 3) ∧
    ∀ d : ℤ, Admissible d → CubeCondition d → Claim d := by
  refine ⟨fun h => ?_, ⟨admissible, by norm_num, not_cube⟩,
    ⟨product_list, product, ⟨card_J, card_J'⟩, ⟨maximal_J.isPrime, maximal_J'.isPrime⟩, different,
      cube_J, not_principal⟩, by norm_num, fun d hd hc x y h => cube hd hc h⟩
  obtain ⟨a, b, e⟩ := h 26 admissible 3 1 (by norm_num)
  exact not_cube a b (by simpa using e)

end Arche.Lessons.Next.N5Equations.TwentySix
