import Arche.Lessons.EllipticCurves.SumDifference

/-! Step 1 of nt.elliptic.frobenius-degrees.proof: the conjugation of `K(s)` and the
subgroup of the points with `P̄ = -P`. The points `P₀+nQ` are in `FrobeniusDegrees.lean`. -/

namespace Arche.Lessons.EllipticCurves.FrobeniusConjugation
open WeierstrassCurve Affine TwoTorsion SumDifference
open Polynomial hiding X C

/-- A solution of the equation is a point, since `f` has no multiple root. -/
lemma smooth {K : Type*} [Field K] {a b x y : K} (two : (2:K) ≠ 0)
    (disc : 4*a^3+27*b^2 ≠ 0) (h : y^2 = x^3+a*x+b) : (E a b).Nonsingular x y := by
  by_cases z : y = 0
  · subst y
    exact rootPoint disc (by linear_combination -h)
  · rw [nonsingular_iff,eqn]
    refine ⟨h,Or.inr ?_⟩
    simp only [E,zero_mul,sub_zero]
    exact fun e => mul_ne_zero two z (by linear_combination e)

section Conjugation
variable {L : Type*} [Field L] [DecidableEq L] {α β : L}

/-- Step 1. The condition `P̄ = -P`. -/
def Anti (σ : L →+* L) : (E α β).Point → Prop
  | .zero => True
  | .some x y _ => σ x = x ∧ σ y = -y

omit [DecidableEq L] in
lemma antiNeg {σ : L →+* L} {P : (E α β).Point} (h : Anti σ P) : Anti σ (-P) := by
  cases P with
  | zero => exact trivial
  | some x y H =>
    obtain ⟨k,e⟩ := negPoint H
    rw [e]
    exact ⟨h.1,by rw [map_neg,h.2]⟩

/-- Step 1. The addition is given by formulas whose coefficients are fixed. -/
lemma antiAdd {σ : L →+* L} (fα : σ α = α) {P R : (E α β).Point}
    (hP : Anti σ P) (hR : Anti σ R) : Anti σ (P+R) := by
  cases P with
  | zero => rwa [(infinity R).1]
  | some x y H =>
    cases R with
    | zero => rwa [(infinity _).2]
    | some z w H' =>
      obtain ⟨hx,hy⟩ := hP
      obtain ⟨hz,hw⟩ := hR
      by_cases v : x = z ∧ y = -w
      · obtain ⟨rfl,e⟩ := v
        have e' : w = -y := by rw [e,neg_neg]
        subst e'
        rw [vertical]
        exact trivial
      obtain ⟨K,e⟩ := chord H H' v
      rw [e]
      have sm : σ (if x=z then (3*x^2+α)/(2*y) else (y-w)/(x-z)) =
          -(if x=z then (3*x^2+α)/(2*y) else (y-w)/(x-z)) := by
        split_ifs
        · simp only [map_div₀,map_add,map_mul,map_pow,map_ofNat,hx,hy,fα]
          rw [mul_neg,div_neg]
        · simp only [map_div₀,map_sub,hx,hy,hz,hw]
          rw [← neg_div]; ring
      constructor
      · simp only [map_sub,map_pow,sm,hx,hz,neg_sq]
      · simp only [map_neg,map_add,map_mul,map_sub,map_pow,sm,hx,hy,hz]
        ring

/-- Step 1. The points with `P̄ = -P` form a subgroup. -/
def antiGroup (σ : L →+* L) (fα : σ α = α) : AddSubgroup (E α β).Point where
  carrier := {P | Anti σ P}
  zero_mem' := trivial
  add_mem' := antiAdd fα
  neg_mem' := antiNeg

omit [DecidableEq L] in
/-- Step 1. The conjugation of `K(s)` and its fixed field. -/
lemma conjugation {K : Type*} [Field K] [Algebra K L] (two : (2:K) ≠ 0) {f : K}
    (nsq : ¬ IsSquare f) {s : L} (hs : s^2 = algebraMap K L f)
    (gen : IntermediateField.adjoin K {s} = ⊤) :
    ∃ σ : L ≃ₐ[K] L, σ s = -s ∧ ∀ z, σ z = z → ∃ x, algebraMap K L x = z := by
  have irr : Irreducible (Polynomial.X^2-Polynomial.C f) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    exact fun w e => nsq ⟨w,by rw [← e,pow_two]⟩
  have root : Polynomial.aeval s (Polynomial.X^2-Polynomial.C f) = 0 := by simp [hs]
  have mon := monic_X_pow_sub_C f two_ne_zero
  have int : IsIntegral K s := ⟨_,mon,root⟩
  have mp := minpoly.eq_of_irreducible_of_monic irr root mon
  have rank : Module.finrank K L = 2 := by
    rw [← IntermediateField.finrank_top',← gen,IntermediateField.adjoin.finrank int,← mp,
      natDegree_X_pow_sub_C]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have prim : (primitiveRoots (Module.finrank K L) K).Nonempty := by
    rw [rank]
    exact ⟨-1,(mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one (ringChar K) fun h => two (by
      have := ringChar.Nat.cast_ringChar (R := K)
      rw [h] at this
      exact_mod_cast this))⟩
  have split := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top prim
    (by rw [rank]; exact hs) gen
  rw [rank] at split prim
  have gal : IsGalois K L := isGalois_of_isSplittingField_X_pow_sub_C prim irr L
  have sign (τ : L ≃ₐ[K] L) : τ s = s ∨ τ s = -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hs,AlgEquiv.commutes]
  obtain ⟨σ,hσ⟩ : ∃ σ : L ≃ₐ[K] L, σ s ≠ s := by
    by_contra! all
    obtain ⟨w,hw⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed s).mpr all)
    apply nsq
    refine ⟨w,(algebraMap K L).injective ?_⟩
    rw [← hs,map_mul,hw,pow_two]
  have hσ' := (sign σ).resolve_left hσ
  refine ⟨σ,hσ',fun z hz => ?_⟩
  apply IntermediateField.mem_bot.mp
  rw [IsGalois.mem_bot_iff_fixed]
  intro τ
  have ext (ρ : L ≃ₐ[K] L) (e : τ s = ρ s) : τ = ρ := by
    have top : Algebra.adjoin K {s} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,gen,
        IntermediateField.top_toSubalgebra]
    have h : (τ : L →ₐ[K] L) = ρ := by
      apply AlgHom.ext_of_adjoin_eq_top top
      rintro _ rfl
      exact e
    exact AlgEquiv.ext fun z => DFunLike.congr_fun h z
  rcases sign τ with e|e
  · rw [ext 1 e]; rfl
  · rw [ext σ (e.trans hσ'.symm),hz]

end Conjugation

end Arche.Lessons.EllipticCurves.FrobeniusConjugation
