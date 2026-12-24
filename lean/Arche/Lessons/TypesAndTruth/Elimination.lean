import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Thom
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Projections of semialgebraic sets over a real closed field

The input `logic.real.elimination` of `logic.real.cells.proof`, for every real closed field: the
existence of a number with given signs of finitely many polynomials is decided by finitely many
Tarski queries, and conditions on these are semialgebraic in the parameters.
-/

namespace Arche.Lessons.TypesAndTruth.Elimination
open TauCeti TauCeti.SignDetermination Polynomial Set
open scoped Matrix

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
variable {n m : ℕ}

/-- The parameters for which there is a number with prescribed signs. -/
lemma semialgebraic_exists_sign (P : Fin m → (MvPolynomial (Fin n) R)[X]) (τ : Fin m → SignType) :
    IsSemialgebraic {x : Fin n → R | ∃ r, ∀ j,
      SignType.sign (((P j).map (MvPolynomial.eval x)).eval r) = τ j} := by
  classical
  -- the parameters where exactly the polynomials outside `Z` become `0` and the degrees are `d`
  let S (Z : Finset (Fin m)) (d : ∀ j, Fin ((P j).natDegree + 1)) : Set (Fin n → R) :=
    {x | ∀ j, (j ∈ Z ↔ (P j).map (MvPolynomial.eval x) ≠ 0) ∧
      ((P j).map (MvPolynomial.eval x)).natDegree = d j}
  have hS : ∀ Z d, IsSemialgebraic (S Z d) := by
    intro Z d
    have : S Z d = ⋂ j, ({x | j ∈ Z ↔ (P j).map (MvPolynomial.eval x) ≠ 0} ∩
        {x | ((P j).map (MvPolynomial.eval x)).natDegree = d j}) := by
      ext x; simp [S]
    rw [this]
    refine .iInter fun j => .inter ?_ (isSemialgebraic_setOf_natDegree_map_eval_eq _ _)
    by_cases h : j ∈ Z
    · simpa [h, compl_ofPred] using (isSemialgebraic_setOf_map_eval_eq_zero (P j)).compl
    · simpa [h] using isSemialgebraic_setOf_map_eval_eq_zero (P j)
  -- the condition on such a set
  let C (Z : Finset (Fin m)) : (MvPolynomial (Fin n) R)[X] := ∏ j ∈ Z, P j
  let Q (e : Fin m → Fin 3) : (MvPolynomial (Fin n) R)[X] := ∏ j, P j ^ (e j).val
  let D (Z : Finset (Fin m)) (d : ∀ j, Fin ((P j).natDegree + 1)) : Set (Fin n → R) :=
    {x | 0 < (fullInverse (Fin m) *ᵥ fun e : Fin m → Fin 3 =>
      (tarskiQuery ((C Z * derivative (C Z)).map (MvPolynomial.eval x))
        ((Q e).map (MvPolynomial.eval x)) : ℚ)) τ} ∪
    ((⋂ j, {x | SignType.sign (MvPolynomial.eval x ((P j).coeff (d j))) = τ j}) ∪
    ⋂ j, {x | SignType.sign (MvPolynomial.eval x
      ((P j).coeff (d j) * (-1) ^ (d j : ℕ))) = τ j})
  have hD : ∀ Z d, IsSemialgebraic (D Z d) := fun Z d =>
    .union (isSemialgebraic_setOf_tarskiQuery_map_eval _ Q
      fun q => 0 < (fullInverse (Fin m) *ᵥ fun e => (q e : ℚ)) τ)
      (.union (.iInter fun j => isSemialgebraic_sign_eval_eq _ _)
        (.iInter fun j => isSemialgebraic_sign_eval_eq _ _))
  have key : {x : Fin n → R | ∃ r, ∀ j,
      SignType.sign (((P j).map (MvPolynomial.eval x)).eval r) = τ j} = ⋃ Z, ⋃ d, S Z d ∩ D Z d := by
    ext x
    have eq : ∀ Z d, x ∈ S Z d → (x ∈ D Z d ↔ ∃ r, ∀ j,
        SignType.sign (((P j).map (MvPolynomial.eval x)).eval r) = τ j) := by
      intro Z d h
      have hC : (C Z).map (MvPolynomial.eval x) =
          sampleProduct fun j => (P j).map (MvPolynomial.eval x) := by
        rw [sampleProduct_def, Polynomial.map_prod]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext j; simp [(h j).1]
      rw [exists_sign_eval_eq_iff_tarskiQuery, ← hC]
      simp only [D, mem_union, mem_iInter, mem_ofPred_eq, Polynomial.map_mul, derivative_map, Q,
        Polynomial.map_prod, Polynomial.map_pow, Polynomial.leadingCoeff, (h _).2, coeff_map,
        map_mul, map_pow, map_neg, map_one]
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      let d : ∀ j, Fin ((P j).natDegree + 1) := fun j =>
        ⟨((P j).map (MvPolynomial.eval x)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
      have hx : x ∈ S {j | (P j).map (MvPolynomial.eval x) ≠ 0} d := fun j => ⟨by simp, rfl⟩
      exact ⟨_, _, hx, (eq _ _ hx).2 h⟩
    · rintro ⟨Z, d, hx, h⟩; exact (eq _ _ hx).1 h
  rw [key]
  exact .iUnion fun Z => .iUnion fun d => (hS Z d).inter (hD Z d)

/-- The projection of a semialgebraic set is semialgebraic. -/
instance projections : HasSemialgebraicProjections R where
  isSemialgebraic_image_tail := by
    intro n s hs
    obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
    have : Fin.tail '' {x : Fin (n + 1) → R | Φ fun i => SignType.sign (MvPolynomial.eval x (p i))} =
        ⋃ τ : {τ // Φ τ}, {x | ∃ r, ∀ j, SignType.sign
          (((MvPolynomial.finSuccEquiv R n (p j)).map (MvPolynomial.eval x)).eval r) = τ.1 j} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨_, hy⟩, y 0, fun j => ?_⟩
        rw [← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
      · rintro ⟨τ, r, h⟩
        refine ⟨Fin.cons r x, ?_, Fin.tail_cons _ _⟩
        simp only [MvPolynomial.eval_eq_eval_mv_eval', h]; exact τ.2
    rw [this]
    exact .iUnion fun τ => semialgebraic_exists_sign _ _

end Arche.Lessons.TypesAndTruth.Elimination
