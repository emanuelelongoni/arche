import Arche.Lessons.First.W7Embeddings.SharedCount

/-!
# An extension of degree `p` with a single embedding

Certifies `fld.embeddings.false-count.witness`: `K = 𝔽_p(t)` and `b` with `b^p = t`.
-/

namespace Arche.Lessons.First.W7Embeddings.FalseCount

open Polynomial IntermediateField Module SharedCount

/-- The claim: if the minimal polynomial of `b` splits over `Ω ⊇ K`, then exactly `[K(b) : K]`
embeddings of `K(b)` into `Ω` fix the elements of `K`. -/
def Claim : Prop :=
  ∀ (K Ω E : Type) [Field K] [Field Ω] [Field E] [Algebra K Ω] [Algebra K E] (b : E),
    IsAlgebraic K b → ((minpoly K b).map (algebraMap K Ω)).Splits →
    Nat.card (K⟮b⟯ →ₐ[K] Ω) = finrank K K⟮b⟯

variable (p : ℕ) [hp : Fact p.Prime]

/-- The field `𝔽_p(t)`. -/
abbrev Base : Type := RatFunc (ZMod p)

section
variable {p} {L : Type*} [Field L] [Algebra (Base p) L] {b : L}
  (hb : b ^ p = algebraMap (Base p) L RatFunc.X)
include hb

/-- `X^p - t = X^p - b^p = (X - b)^p`. -/
theorem factor :
    (X ^ p - C RatFunc.X : (Base p)[X]).map (algebraMap (Base p) L) = (X - C b) ^ p := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (Base p) L).injective p
  rw [sub_pow_char, ← C_pow, hb]
  simp

theorem algebraic : IsAlgebraic (Base p) b :=
  ⟨X ^ p - C RatFunc.X, X_pow_sub_C_ne_zero hp.out.pos _, by simp [hb]⟩

/-- `b` is not in `K`, by the degrees. -/
theorem not_in_base (x : Base p) : algebraMap (Base p) L x ≠ b := by
  rintro rfl
  exact no_root p x ((algebraMap (Base p) L).injective (by rw [map_pow, hb]))

/-- The minimal polynomial is `(X - b)^k` with `1 ≤ k ≤ p`, and `k < p` is impossible, because the
coefficient at `X^(k-1)` is `-k b`. -/
theorem minpoly_eq :
    (minpoly (Base p) b).map (algebraMap (Base p) L) = (X - C b) ^ p := by
  have hi := (algebraic hb).isIntegral
  have hdvd : (minpoly (Base p) b).map (algebraMap (Base p) L) ∣ (X - C b) ^ p := by
    rw [← factor hb]
    exact Polynomial.map_dvd _ (minpoly.dvd _ b (by simp [hb]))
  obtain ⟨k, hkp, hk⟩ := (dvd_prime_pow (prime_X_sub_C b) p).mp hdvd
  have hk : (minpoly (Base p) b).map (algebraMap (Base p) L) = (X - C b) ^ k :=
    eq_of_monic_of_associated ((minpoly.monic hi).map _) ((monic_X_sub_C b).pow k) hk
  have hdeg : (minpoly (Base p) b).natDegree = k := by
    rw [← natDegree_map (algebraMap (Base p) L), hk, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hk0 : 0 < k := hdeg ▸ minpoly.natDegree_pos hi
  rcases hkp.lt_or_eq with hlt | rfl
  · exfalso
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have hj : ((j + 1 : ℕ) : Base p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hk0 hlt ((CharP.cast_eq_zero_iff (Base p) p _).mp h)
    have hc := congrArg (fun q => q.coeff j) hk
    simp only [coeff_map, Nat.succ_eq_add_one, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow,
      Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right] at hc
    have hj' : ((j + 1 : ℕ) : L) ≠ 0 := by
      rw [← map_natCast (algebraMap (Base p) L)]
      exact (_root_.map_ne_zero _).mpr hj
    refine not_in_base hb (-((minpoly (Base p) b).coeff j / ((j + 1 : ℕ) : Base p))) ?_
    rw [map_neg, map_div₀, hc, map_natCast]
    field_simp
  · exact hk

/-- `[K(b) : K] = p`. -/
theorem degree : finrank (Base p) (Base p)⟮b⟯ = p := by
  rw [adjoin.finrank (algebraic hb).isIntegral, ← natDegree_map (algebraMap (Base p) L),
    minpoly_eq hb, natDegree_pow, natDegree_X_sub_C, mul_one]

/-- The same factorisation over `K(b)`. -/
theorem minpoly_up : (minpoly (Base p) b).map (algebraMap (Base p) (Base p)⟮b⟯) =
    (X - C (AdjoinSimple.gen (Base p) b)) ^ p := by
  apply Polynomial.map_injective _ (algebraMap (Base p)⟮b⟯ L).injective
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, minpoly_eq hb]
  simp

/-- The minimal polynomial is a product of factors of degree 1 over `K(b)`. -/
theorem splits : ((minpoly (Base p) b).map (algebraMap (Base p) (Base p)⟮b⟯)).Splits := by
  rw [minpoly_up hb]
  exact (Splits.X_sub_C _).pow p

/-- The only root is `b`, so there is one embedding. -/
theorem one_embedding : Nat.card ((Base p)⟮b⟯ →ₐ[Base p] (Base p)⟮b⟯) = 1 := by
  classical
  rw [← Nat.card_congr Ext.algHom, (card_oneRoot _ (algebraic hb).isIntegral).2, minpoly_up hb,
    roots_pow, roots_X_sub_C, Multiset.toFinset_nsmul _ _ hp.out.ne_zero,
    Multiset.toFinset_singleton, Finset.card_singleton]

end

/-- There is an extension of `K` with a root of `X^p - t`. -/
theorem exists_root : ∃ (L : Type) (_ : Field L) (_ : Algebra (Base p) L) (b : L),
    b ^ p = algebraMap (Base p) L RatFunc.X := by
  obtain ⟨b, hb⟩ := (SplittingField.splits (X ^ p - C RatFunc.X : (Base p)[X])).exists_eval_eq_zero
    (by
      rw [degree_map, degree_X_pow_sub_C hp.out.pos]
      exact_mod_cast hp.out.ne_zero)
  exact ⟨_, inferInstance, inferInstance, b, by simpa [sub_eq_zero] using hb⟩

/-- `fld.embeddings.false-count.witness`. For every prime `p` and every `b` with `b^p = t` in an
extension of `K = 𝔽_p(t)`: the factorisation, the minimal polynomial, the degree `p`, and the single
embedding of `K(b)` into `Ω = K(b)`, over which the minimal polynomial splits. Such `b` exist, and
the claim is false. -/
theorem refutation :
    (∀ (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra (Base p) L] (b : L),
      b ^ p = algebraMap (Base p) L RatFunc.X →
      (X ^ p - C RatFunc.X : (Base p)[X]).map (algebraMap (Base p) L) = (X - C b) ^ p ∧
      (∀ x : Base p, algebraMap (Base p) L x ≠ b) ∧
      (minpoly (Base p) b).map (algebraMap (Base p) L) = (X - C b) ^ p ∧
      finrank (Base p) (Base p)⟮b⟯ = p ∧
      ((minpoly (Base p) b).map (algebraMap (Base p) (Base p)⟮b⟯)).Splits ∧
      Nat.card ((Base p)⟮b⟯ →ₐ[Base p] (Base p)⟮b⟯) = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ (L : Type) (_ : Field L) (_ : Algebra (Base p) L) (b : L),
      b ^ p = algebraMap (Base p) L RatFunc.X) ∧
    ¬ Claim := by
  refine ⟨fun p _ L _ _ b hb => ⟨factor hb, not_in_base hb, minpoly_eq hb, degree hb, splits hb,
    one_embedding hb⟩, fun p _ => exists_root p, fun h => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨L, _, _, b, hb⟩ := exists_root 2
  have := h (Base 2) (Base 2)⟮b⟯ L b (algebraic hb) (splits hb)
  rw [one_embedding hb, degree hb] at this
  omega

end Arche.Lessons.First.W7Embeddings.FalseCount
