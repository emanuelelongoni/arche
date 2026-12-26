import Arche.Lessons.Next.N9Grid.MinusFive
import Arche.Lessons.Next.N9Grid.Similar

/-!
# Equal ideals of minors do not give equivalent matrices over `ℤ[t]`

`mod.grid.false-minors.witness`, by `mod.grid.minus-five` (Step 3) and `mod.grid.similar`.
-/

namespace Arche.Lessons.Next.N9Grid.FalseMinors

open Matrix Polynomial MinusFive

/-- The ideal that the determinants of the `k × k` submatrices generate. -/
def minorIdeal {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R) (k : ℕ) : Ideal R :=
  Ideal.span {x | ∃ r c : Fin k → Fin n, (N.submatrix r c).det = x}

/-- The matrix `t I - A`. -/
noncomputable def tA : Matrix (Fin 2) (Fin 2) ℤ[X] := !![X, 5; -1, X]

/-- The matrix `t I - B`. -/
noncomputable def tB : Matrix (Fin 2) (Fin 2) ℤ[X] := !![X + 1, 3; -2, X - 1]

theorem tA_eq : tA = (X : ℤ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) - A.map C := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [tA, A]

theorem tB_eq : tB = (X : ℤ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) - B.map C := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [tB, B]

/-- Step 1. The entries of `t I - A` generate the unit ideal, since `-1` is one of them. -/
theorem entries_A : minorIdeal tA 1 = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (entry_mem tA 1 0) (by simp [tA])

/-- Step 1. The entries of `t I - B` generate the unit ideal, since `3 - 2 = 1`. -/
theorem entries_B : minorIdeal tB 1 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h := Ideal.add_mem _ (entry_mem tB 0 1) (entry_mem tB 1 0)
  have e : tB 0 1 + tB 1 0 = 1 := by simp [tB]; norm_num
  rwa [e] at h

/-- Step 1. Both determinants are `t² + 5`. -/
theorem det_A : tA.det = X ^ 2 + 5 := by rw [tA, det_fin_two_of]; ring

theorem det_B : tB.det = X ^ 2 + 5 := by rw [tB, det_fin_two_of]; ring

theorem same_minors (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2) : minorIdeal tA k = minorIdeal tB k := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · rw [entries_A, entries_B]
  · rw [minorIdeal, minorIdeal, minors_two, minors_two, det_A, det_B]

/-- Step 2. If the two matrices were equivalent over `ℤ[t]`, then `A` and `B` would be similar over
`ℤ`. -/
theorem not_equivalent :
    ¬ ∃ P Q : (Matrix (Fin 2) (Fin 2) ℤ[X])ˣ, P.val * tA * Q.val = tB := by
  rw [tA_eq, tB_eq, ← Similar.similar]
  rintro ⟨P, h⟩
  refine not_similar_A_B ⟨P.val, Int.isUnit_iff.1 ((isUnit_iff_isUnit_det _).1 P.isUnit), ?_⟩
  rwa [← coe_units_inv]

/-- What breaks: the ideal `(2, t + 1)` of `ℤ[t]` has no single generator. -/
theorem no_generator : ¬ ∃ g : ℤ[X], Ideal.span {2, X + 1} = Ideal.span {g} := by
  rintro ⟨g, hg⟩
  have h2 : g ∣ 2 := Ideal.mem_span_singleton.1 (hg ▸ Ideal.subset_span (by simp))
  have h1 : g ∣ X + 1 := Ideal.mem_span_singleton.1 (hg ▸ Ideal.subset_span (by simp))
  -- `g` is a constant, and it divides the leading coefficient of `t + 1`
  have hdeg : g.natDegree = 0 := by
    have := natDegree_le_of_dvd h2 (by norm_num)
    simpa using this
  rw [eq_C_of_natDegree_eq_zero hdeg] at h1
  have h3 : g.coeff 0 ∣ 1 := by simpa [coeff_one] using (C_dvd_iff_dvd_coeff _ _).1 h1 1
  have hu : IsUnit g := by
    rw [eq_C_of_natDegree_eq_zero hdeg]
    exact isUnit_C.2 (isUnit_of_dvd_one h3)
  -- so the ideal is everything, but its elements are even at `t = -1`
  have h4 : (1 : ℤ[X]) ∈ Ideal.span {2, X + 1} := by
    rw [hg, Ideal.span_singleton_eq_top.2 hu]; trivial
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h4
  have h5 := congrArg (eval (-1)) hab
  simp at h5
  omega

/-- `mod.grid.false-minors.witness`. Over the domain `ℤ[t]` the matrices `t I - A` and `t I - B` have
the same ideals of minors and are not equivalent. So the claim for all commutative rings without zero
divisors is false. -/
theorem false_minors :
    ((∀ k, 1 ≤ k → k ≤ 2 → minorIdeal tA k = minorIdeal tB k) ∧
      ¬ ∃ P Q : (Matrix (Fin 2) (Fin 2) ℤ[X])ˣ, P.val * tA * Q.val = tB) ∧
    (¬ ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
      (∀ k, 1 ≤ k → k ≤ n → minorIdeal A k = minorIdeal B k) →
        ∃ P Q : (Matrix (Fin n) (Fin n) R)ˣ, P.val * A * Q.val = B) ∧
    ¬ ∃ g : ℤ[X], Ideal.span {2, X + 1} = Ideal.span {g} :=
  ⟨⟨same_minors, not_equivalent⟩, fun h => not_equivalent (h ℤ[X] 2 tA tB same_minors),
    no_generator⟩

end Arche.Lessons.Next.N9Grid.FalseMinors
