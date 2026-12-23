import Arche.Lessons.Transcendental.Basis

/-!
# Transcendence degrees add in towers (`fld.transcendental.degree.proof`)

The tower `K ⊆ L ⊆ M` is given by field embeddings, so the basis `B` of `L/K` appears in `M` as
its image under `algebraMap L M`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Transcendental.Degree

open IntermediateField Cardinal Arche.Lessons.Transcendental.Basis

universe u v w

/-- If all elements of a field `R` are algebraic over `E`, then so is every element that is
algebraic over `R`. -/
theorem isAlgebraic_through {K : Type u} {M : Type w} [Field K] [Field M] [Algebra K M]
    (E : IntermediateField K M) {R : Type v} [Field R] [Algebra R M]
    (hR : ∀ r : R, IsAlgebraic E (algebraMap R M r)) {a : M} (ha : IsAlgebraic R a) :
    IsAlgebraic E a := by
  let i : R →+* algebraicClosure E M := (algebraMap R M).codRestrict _ fun r =>
    mem_algebraicClosure_iff.mpr (hR r)
  have hA : IsAlgebraic (algebraicClosure E M) a := by
    obtain ⟨p, hp, h0⟩ := ha
    refine ⟨p.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h0
  exact hA.restrictScalars E

variable {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

/-- Step 1. A basis of the upper step is disjoint from the lower field. -/
theorem disjoint (B : Set L) {C : Set M} (hC : AlgebraicIndependent L ((↑) : C → M)) :
    Disjoint (algebraMap L M '' B) C := by
  rw [Set.disjoint_left]
  rintro _ ⟨b, -, rfl⟩ hbC
  exact hC.transcendental ⟨_, hbC⟩ (isAlgebraic_algebraMap b)

/-- Step 1. The union is independent: a relation is ordered by the monomials in the elements of
`C`, and its coefficients are polynomials in the elements of `B`. -/
theorem union_independent {B : Set L} {C : Set M} (hB : AlgebraicIndependent K ((↑) : B → L))
    (hC : AlgebraicIndependent L ((↑) : C → M)) :
    AlgebraicIndependent K ((↑) : ↥(algebraMap L M '' B ∪ C) → M) := by
  let x : C ⊕ B → M := Sum.elim (fun c => (c : M)) fun b => algebraMap L M b
  have hr : Set.range x = algebraMap L M '' B ∪ C := by
    rw [Set.Sum.elim_range, Set.union_comm, Subtype.range_coe]
    congr 1
    ext y
    simp
  rw [← hr]
  refine AlgebraicIndependent.coe_range (algebraicIndependent_iff.mpr fun f hf => ?_)
  -- the value of a coefficient at the elements of `B`
  let φ : MvPolynomial B K →ₐ[K] L := MvPolynomial.aeval ((↑) : B → L)
  let e := MvPolynomial.sumRingEquiv K C B
  have hfg : ∀ p : MvPolynomial (C ⊕ B) K, MvPolynomial.aeval x p =
      MvPolynomial.aeval ((↑) : C → M) (MvPolynomial.map φ.toRingHom (e p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [e, MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
      change _ = algebraMap L M (φ (MvPolynomial.C r))
      rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p o hp =>
      simp only [map_mul, hp]
      congr 1
      cases o with
      | inl c => simp [x, e]
      | inr b =>
        simp only [e, MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X]
        change _ = algebraMap L M (φ (MvPolynomial.X b))
        rw [MvPolynomial.aeval_X]
        rfl
  -- the values of all coefficients are zero, as `C` is independent over `L`
  have h1 : MvPolynomial.map φ.toRingHom (e f) = 0 :=
    algebraicIndependent_iff.mp hC _ (by rw [← hfg, hf])
  -- so the coefficients are zero, as `B` is independent over `K`
  have h2 : e f = 0 := MvPolynomial.eq_zero_iff.mpr fun m => by
    refine algebraicIndependent_iff.mp hB _ ?_
    have := MvPolynomial.eq_zero_iff.mp h1 m
    rwa [MvPolynomial.coeff_map] at this
  exact (map_eq_zero_iff _ e.injective).mp h2

/-- Step 2. Everything is algebraic over `K(B ∪ C)`. -/
theorem isAlgebraic_union {B : Set L} {C : Set M}
    (hB : ∀ x : L, IsAlgebraic (adjoin K B) x) (hC : ∀ x : M, IsAlgebraic (adjoin L C) x)
    (x : M) : IsAlgebraic (adjoin K (algebraMap L M '' B ∪ C)) x := by
  set E := adjoin K (algebraMap L M '' B ∪ C)
  -- the elements of `L`
  have hL : ∀ l : L, IsAlgebraic E (algebraMap L M l) := by
    intro l
    have hle : adjoin K B ≤ E.comap (IsScalarTower.toAlgHom K L M) := adjoin_le_iff.mpr
      fun b hb => subset_adjoin K _ (Or.inl ⟨b, hb, rfl⟩)
    have hl : IsAlgebraic (adjoin K B) (algebraMap L M l) := (hB l).algebraMap
    exact isAlgebraic_through E (R := adjoin K B)
      (fun r => isAlgebraic_algebraMap (⟨algebraMap L M r, hle r.2⟩ : E)) hl
  -- the elements of `L(C)`
  have hLC : ∀ y ∈ adjoin L C, IsAlgebraic E y := by
    intro y hy
    induction hy using adjoin_induction with
    | mem y hy => exact isAlgebraic_mem (Or.inr hy)
    | algebraMap l => exact hL l
    | add y z _ _ hy hz => exact hy.add hz
    | inv y _ hy => exact hy.inv
    | mul y z _ _ hy hz => exact hy.mul hz
  exact isAlgebraic_through E (R := adjoin L C) (fun r => hLC r r.2) (hC x)

/-- `fld.transcendental.degree.proof`. If `B` is a transcendence basis of `L/K` and `C` one of
`M/L`, then `B` and `C` are disjoint and `B ∪ C` is a transcendence basis of `M/K`; the
transcendence degrees add. The degrees are Mathlib's `Algebra.trdeg`, which is the size of any
transcendence basis by `Basis.card_eq_trdeg`. -/
theorem degree (K : Type u) (L : Type v) (M : Type w) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    (∀ (B : Set L) (C : Set M), IsTranscendenceBasis K ((↑) : B → L) →
      IsTranscendenceBasis L ((↑) : C → M) →
      Disjoint (algebraMap L M '' B) C ∧
      IsTranscendenceBasis K ((↑) : ↥(algebraMap L M '' B ∪ C) → M)) ∧
    lift.{v} (Algebra.trdeg K M) =
      lift.{v} (Algebra.trdeg L M) + lift.{w} (Algebra.trdeg K L) := by
  have h : ∀ (B : Set L) (C : Set M), IsTranscendenceBasis K ((↑) : B → L) →
      IsTranscendenceBasis L ((↑) : C → M) →
      Disjoint (algebraMap L M '' B) C ∧
      IsTranscendenceBasis K ((↑) : ↥(algebraMap L M '' B ∪ C) → M) := by
    intro B C hB hC
    obtain ⟨hBi, hBa⟩ := isBasis_iff.mp hB
    obtain ⟨hCi, hCa⟩ := isBasis_iff.mp hC
    exact ⟨disjoint B hCi, isBasis_iff.mpr
      ⟨union_independent hBi hCi, isAlgebraic_union hBa hCa⟩⟩
  refine ⟨h, ?_⟩
  -- Step 3
  obtain ⟨B, hB⟩ := exists_basis_univ K L
  obtain ⟨C, hC⟩ := exists_basis_univ L M
  obtain ⟨hd, hBC⟩ := h B C hB hC
  rw [← card_eq_trdeg hB, ← card_eq_trdeg hC, ← card_eq_trdeg hBC, mk_union_of_disjoint hd,
    lift_add, mk_image_eq_lift _ _ (algebraMap L M).injective, add_comm]

end Arche.Lessons.Transcendental.Degree
