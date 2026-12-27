import Arche.Lessons.Next.LinCanonical.Square

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros3.Zeros

open Module Arche.Lessons.Next.LinCanonical.Square

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : End K V) (Z : Type*) [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

lemma positiveRank (i : ℕ) (hi : 0 < i) :
    rk (T.prodMap (0 : End K Z)) i = rk T i := by
  have p : T.prodMap (0 : End K Z) ^ i = (T ^ i).prodMap (0 : End K Z) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i _ ih => rw [pow_succ, ih, LinearMap.prodMap_mul, zero_mul, pow_succ]
  rw [rk, p, LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
  simp [rk]

/-- Adding a zero block can affect the first drop only. -/
theorem certificate (_hT : IsNilpotent T) {j : ℕ} (hj : 2 ≤ j)
    (same : fall T j = fall T (j + 1)) (odd : Odd (fall T j)) :
    ¬ ∃ S : End K (V × Z), T.prodMap (0 : End K Z) = S ^ 2 := by
  rintro ⟨S, h⟩
  have cond := necessary S
  rw [← h] at cond
  have drops (i : ℕ) (hi : 2 ≤ i) : fall (T.prodMap (0 : End K Z)) i = fall T i := by
    rw [fall, positiveRank T Z _ (by omega), positiveRank T Z _ (by omega), fall]
  specialize cond j (by omega)
  rw [drops j hj, drops (j + 1) (by omega)] at cond
  exact (Nat.not_even_iff_odd.mpr odd) (cond same)

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros3.Zeros
