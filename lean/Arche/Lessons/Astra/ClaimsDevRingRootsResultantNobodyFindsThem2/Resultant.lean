import Arche.Lessons.Next.N1Factoring.Meeting

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Resultant

open Polynomial Arche.Lessons.Next.N1Factoring.Meeting

universe u

private def M : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 1, 0;
     1, 1, -1, 1;
     1, 1, 3, -1;
     0, 1, 0, 3]

set_option maxHeartbeats 800000 in
private theorem twelve : Res (X^2 + X + 1 : ℤ[X]) (X^2 - X + 3) = 12 := by
  have hf : (X^2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hg : (X^2 - X + 3 : ℤ[X]).natDegree = 2 := by compute_degree!
  have eq : matrix (X^2 + X + 1) (X^2 - X + 3) 2 2 = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, matrix, column, coeff_X_pow_mul', coeff_add, coeff_sub, coeff_X_pow,
        coeff_X, coeff_one, coeff_ofNat_zero, coeff_ofNat_succ]
  rw [Res, hf, hg, eq]
  norm_num [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

private theorem four :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E),
      Nat.card E = 4 ∧ Meet E (X^2 + X + 1) (X^2 - X + 3) := by
  let P := (X^2 + X + 1 : (ZMod 2)[X])
  have hd : P.natDegree = 2 := by unfold P; compute_degree!
  have irr : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [hd]
    intro x
    simp only [IsRoot, P, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide
  let : Fact (Irreducible P) := ⟨irr⟩
  let := (AdjoinRoot.powerBasis irr.ne_zero).finite
  let := Module.finite_of_finite (ZMod 2) (M := AdjoinRoot P)
  let := Fintype.ofFinite (AdjoinRoot P)
  let z := AdjoinRoot.root P
  have hz : aeval z P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have h : z^2 + z + 1 = 0 := by simpa only [P, map_add, map_pow, aeval_X, map_one] using hz
  let : CharP (AdjoinRoot P) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  refine ⟨AdjoinRoot P, inferInstance, inferInstance, ?_, z, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
      (AdjoinRoot.powerBasis irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd, ZMod.card]
    decide
  · simpa only [map_add, map_pow, aeval_X, map_one] using h
  · rw [map_add, map_sub, map_pow, aeval_X, map_ofNat]
    have two : (2 : AdjoinRoot P) = 0 := by simpa using CharP.cast_eq_zero (AdjoinRoot P) 2
    linear_combination h + (1 - z) * two

local instance primeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The nonzero resultant rules out a complex root. Reduction sees roots in
extensions, as the quadratics with resultant twelve demonstrate modulo two. -/
theorem certificate :
    (∀ f g : ℤ[X], f.Monic → g.Monic → 0 < f.natDegree → 0 < g.natDegree → Res f g = 12 →
      (∃ u v : ℤ[X], u*f + v*g = 12) ∧
      (∀ p : ℕ, p.Prime →
        ((∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod p) E), Meet E f g) ↔ p = 2 ∨ p = 3)) ∧
      ¬ Meet ℂ f g ∧
      (∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E), Meet E f g) ∧
      (∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 3) E), Meet E f g) ∧
      (∀ (E : Type u) [Field E] [Algebra (ZMod 5) E], ¬ Meet E f g)) ∧
    (let f := (X^2 + X + 1 : ℤ[X])
     let g := (X^2 - X + 3 : ℤ[X])
     f.Monic ∧ g.Monic ∧ 0 < f.natDegree ∧ 0 < g.natDegree ∧ Res f g = 12 ∧
       ¬ Meet (ZMod 2) f g ∧
       ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E), Nat.card E = 4 ∧ Meet E f g) := by
  constructor
  · intro f g mf mg hf hg hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨u,v,e⟩ := bezout f g hf
      exact ⟨u,v, by rwa [hr, map_ofNat] at e⟩
    · intro p hp
      have n : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
      rw [atPrime hf hg hp (by rw [mf.leadingCoeff]; exact n)
        (by rw [mg.leadingCoeff]; exact n), hr]
      have h : ((p : ℤ) ∣ 12) ↔ p ∣ 12 := by norm_cast
      rw [h, show 12 = 2 * 2 * 3 from rfl, hp.dvd_mul, hp.dvd_mul,
        Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three]
      simp [hp.ne_one]
    · rw [← complex hf hg, hr]; decide
    · rw [atPrime hf hg Nat.prime_two (by rw [mf.leadingCoeff]; decide)
        (by rw [mg.leadingCoeff]; decide), hr]; decide
    · rw [atPrime hf hg Nat.prime_three (by rw [mf.leadingCoeff]; decide)
        (by rw [mg.leadingCoeff]; decide), hr]; decide
    · intro E _ _ h
      have bad := divides hf Nat.prime_five h
      rw [hr] at bad
      exact absurd bad (by decide)
  · dsimp only
    refine ⟨by monicity!, by monicity!, ?_, ?_, twelve, ?_, four⟩
    · rw [show (X^2 + X + 1 : ℤ[X]).natDegree = 2 by compute_degree!]; decide
    · rw [show (X^2 - X + 3 : ℤ[X]).natDegree = 2 by compute_degree!]; decide
    · rintro ⟨z,h,_⟩
      simp only [map_add, map_pow, aeval_X, map_one] at h
      fin_cases z <;> exact absurd h (by decide)

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Resultant

