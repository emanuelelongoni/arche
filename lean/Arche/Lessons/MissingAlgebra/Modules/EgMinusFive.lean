import Arche.Lessons.MissingAlgebra.Modules.Dedekind
import Arche.Lessons.QuadraticIdeals.Five

/-!
# A module that is not free, twice of which is free

The ideal `I = (2, 1 + √-5)` of `ℤ[√-5]`.
-/

open Module nonZeroDivisors Ideal

namespace Arche.Lessons.MissingAlgebra.Modules.EgMinusFive

open Arche.Lessons.QuadraticIdeals.Five Dedekind TwoIdeals

/-- `√-5`. -/
abbrev root : R := ⟨0, 1⟩

/-- `I = (2, 1 + √-5)`. -/
abbrev I : Ideal R := span {2, 1 + root}

lemma w_eq : w = 1 + root := by decide

lemma t_eq : (t : NZ R).1 = I := by
  change span ({2, w} : Set R) = _
  rw [w_eq]

/-- Not free. A basis would have one element, and `I` would be principal. -/
lemma not_free : ¬ Module.Free R I := by
  rw [← t_eq]
  intro h
  have one : finrank R t.1 = finrank R R := by
    rw [Ideal.finrank_eq_one_of_ne_bot (ne t), finrank_self]
  let e : R ≃ₗ[R] t.1 := (LinearEquiv.ofFinrankEq _ _ one).symm
  refine classes.1 ((principalClass t).mpr ⟨⟨(e 1).1, le_antisymm (fun x hx => ?_) ?_⟩⟩)
  · refine mem_span_singleton.mpr ⟨e.symm ⟨x, hx⟩, ?_⟩
    have h : e (e.symm ⟨x, hx⟩ • 1) = ⟨x, hx⟩ := by rw [smul_eq_mul, mul_one, e.apply_symm_apply]
    rw [map_smul] at h
    rw [mul_comm]
    exact (congrArg Subtype.val h).symm
  · exact span_le.mpr (Set.singleton_subset_iff.mpr (e 1).2)

/-- `I² = (4, 2 + 2√-5, -4 + 2√-5) = (2)`. -/
lemma square : I * I = span {4, 2 + 2 * root, -4 + 2 * root} ∧
    span {4, 2 + 2 * root, -4 + 2 * root} = span {(2 : R)} := by
  constructor
  · rw [span_pair_mul_span_pair, show (2 : R) * 2 = 4 by decide,
      show 2 * (1 + root) = 2 + 2 * root by decide, show (1 + root) * 2 = 2 + 2 * root by decide,
      show (1 + root) * (1 + root) = -4 + 2 * root by decide, Set.insert_eq_of_mem (a := 2 + 2 * root)
      (by simp)]
  · refine le_antisymm (span_le.mpr ?_) (span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro _ (rfl | rfl | rfl)
      · exact mem_span_singleton.mpr ⟨2, by decide⟩
      · exact mem_span_singleton.mpr ⟨1 + root, by decide⟩
      · exact mem_span_singleton.mpr ⟨-2 + root, by decide⟩
    · -- `2 = 6 - 4`, and `6` is the difference of the last two generators.
      rw [show (2 : R) = (2 + 2 * root - (-4 + 2 * root)) - 4 by decide]
      exact sub_mem (sub_mem (subset_span (by simp)) (subset_span (by simp))) (subset_span (by simp))

/-- Twice the module: `I ⊕ I ≅ R ⊕ I² ≅ R ⊕ R`. -/
lemma twice : Nonempty ((I × I) ≃ₗ[R] R × R) := by
  obtain ⟨e⟩ := product t t
  rw [t_eq] at e
  have h : (t * t : NZ R).1 = span {(2 : R)} := by
    change t.1 * t.1 = _
    rw [t_eq, square.1, square.2]
  rw [h] at e
  exact ⟨e.trans ((LinearEquiv.refl R R).prodCongr
    (LinearEquiv.toSpanNonzeroSingleton R R 2 (by decide)).symm)⟩

lemma six : (1 + root) * (1 - root) = 6 := by decide
lemma six' : (1 - root) * (1 + root) = 6 := by decide

/-- The projection. -/
def P : Matrix (Fin 2) (Fin 2) R := !![-2, 1 - root; -1 - root, 3]

/-- The matrix is `(a_i b_j)` with `a = (2, 1 + √-5)` and `2b = (-2, 1 - √-5)`, where
`2(a_1 b_1 + a_2 b_2) = 2`. -/
lemma entries : 2 • P = Matrix.vecMulVec ![2, 1 + root] ![-2, 1 - root] ∧
    (2 : R) * -2 + (1 + root) * (1 - root) = 2 := by decide

lemma idempotent : P * P = P := by decide

/-- A submodule of `R²` whose second coordinate is determined by the first one is isomorphic to
the ideal of the first coordinates. -/
lemma first (f : (Fin 2 → R) →ₗ[R] Fin 2 → R) (c : R) (h : ∀ v, 2 * f v 1 = c * f v 0)
    (g : (LinearMap.range ((LinearMap.proj 0).comp f) : Submodule R R) = I) :
    Nonempty (LinearMap.range f ≃ₗ[R] I) := by
  let p : LinearMap.range f →ₗ[R] R := (LinearMap.proj 0).comp (LinearMap.range f).subtype
  have inj : Function.Injective p := by
    refine (injective_iff_map_eq_zero p).mpr ?_
    rintro ⟨_, v, rfl⟩ hv
    have h0 : f v 0 = 0 := hv
    have h1 : f v 1 = 0 := by
      have := h v
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by decide)
    exact Subtype.ext (funext fun i => by fin_cases i <;> assumption)
  refine ⟨(LinearEquiv.ofInjective p inj).trans (LinearEquiv.ofEq _ _ (Eq.trans ?_ g))⟩
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]

/-- The image of the matrix is isomorphic to `I`, whether it acts on rows or on columns. -/
lemma image : Nonempty (LinearMap.range P.vecMulLinear ≃ₗ[R] I) ∧
    Nonempty (LinearMap.range P.mulVecLin ≃ₗ[R] I) := by
  constructor
  · refine first _ (-(1 - root)) (fun v => ?_) (Submodule.ext fun x => ?_)
    · simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, P,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-v 1) * six'
    · rw [LinearMap.mem_range, mem_span_pair]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨-v 0, -v 1, ?_⟩
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.vecMulLinear_apply,
          Matrix.vecMul, dotProduct, Fin.sum_univ_two, P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · rintro ⟨a, b, rfl⟩
        refine ⟨![-a, -b], ?_⟩
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.vecMulLinear_apply,
          Matrix.vecMul, dotProduct, Fin.sum_univ_two, P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
  · refine first _ (1 + root) (fun v => ?_) (Submodule.ext fun x => ?_)
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-v 1) * six
    · rw [LinearMap.mem_range, mem_span_pair]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨-v 0 + v 1, -v 1, ?_⟩
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · rintro ⟨a, b, rfl⟩
        refine ⟨![-a - b, -b], ?_⟩
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring

/-- The class group has two elements, `0` and the class of `I`. -/
lemma two_classes : ∃ e : Additive (ClassGroup R) ≃+ ZMod 2, e (TwoIdeals.cl t) = 1 := by
  have two : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have ne0 : TwoIdeals.cl t ≠ 0 := fun h => classes.1 (Additive.ofMul.injective h)
  have card : Nat.card (Additive (ClassGroup R)) = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨0, TwoIdeals.cl t, ne0.symm, Set.eq_univ_of_forall fun c => ?_⟩
    rcases classes.2 (Additive.toMul c) with h | h
    · exact .inl (congrArg Additive.ofMul h)
    · exact .inr (congrArg Additive.ofMul h)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsAddCyclic (Additive (ClassGroup R)) := isAddCyclic_of_prime_card card
  let e : Additive (ClassGroup R) ≃+ ZMod 2 :=
    ((ZMod.ringEquivCongr card).toAddEquiv.symm.trans (zmodAddCyclicAddEquiv this)).symm
  exact ⟨e, two _ fun h => ne0 (e.map_eq_zero_iff.mp h)⟩

/-- `K₀(R) ≅ ℤ ⊕ ℤ/2`, where the ring goes to `(1, 0)` and `I` to `(1, 1)`. -/
lemma grothendieck : ∃ Φ : K0 R ≃+ ℤ × ZMod 2, Φ (cls ⟨R⟩) = (1, 0) ∧
    Φ (cls (ideal t)) = (1, 1) := by
  obtain ⟨Θ, hΘ⟩ := (dedekind R).2.1
  obtain ⟨e, he⟩ := two_classes
  have a : Θ (cls (ideal t)) = (1, TwoIdeals.cl t) := by
    rw [hΘ (ideal t) 0 t
      ⟨(LinearEquiv.uniqueProd (R := R) (M := t.1) (M₂ := Fin 0 → R)).symm⟩]
    simp
  have b : Θ (cls ⟨R⟩) = (1, 0) := by
    have one : TwoIdeals.cl (1 : NZ R) = 0 := congrArg Additive.ofMul (map_one ClassGroup.mk0)
    rw [hΘ ⟨R⟩ 0 1 ⟨((LinearEquiv.ofEq _ _ (by simp [Ideal.one_eq_top])).trans
      Submodule.topEquiv).symm.trans
        (LinearEquiv.uniqueProd (R := R) (M := (1 : NZ R).1) (M₂ := Fin 0 → R)).symm⟩, one]
    simp
  refine ⟨Θ.trans ((AddEquiv.refl ℤ).prodCongr e), ?_, ?_⟩
  · rw [AddEquiv.trans_apply, b]
    exact Prod.ext rfl e.map_zero
  · rw [AddEquiv.trans_apply, a]
    exact Prod.ext rfl he

/-- ring.projective.eg-minus-five. For `R = ℤ[√-5]` and `I = (2, 1 + √-5)`: `K₀(R) ≅ ℤ ⊕ ℤ/2`,
`I` is not free, `I² = (2)` and `I ⊕ I ≅ R ⊕ R`, and the matrix `P` is a projection of `R²` whose
image is isomorphic to `I`. -/
theorem egMinusFive :
    (∃ Φ : K0 R ≃+ ℤ × ZMod 2, Φ (cls ⟨R⟩) = (1, 0) ∧ Φ (cls (ideal t)) = (1, 1)) ∧
    (t : NZ R).1 = I ∧ ¬ I.IsPrincipal ∧
    (finrank R I = 1 ∧ ¬ Module.Free R I) ∧
    (I * I = span {4, 2 + 2 * root, -4 + 2 * root} ∧ I * I = span {(2 : R)}) ∧
    Nonempty ((I × I) ≃ₗ[R] R × R) ∧
    (2 • P = Matrix.vecMulVec ![2, 1 + root] ![-2, 1 - root] ∧ P * P = P ∧
      Nonempty (LinearMap.range P.vecMulLinear ≃ₗ[R] I) ∧
      Nonempty (LinearMap.range P.mulVecLin ≃ₗ[R] I)) := by
  refine ⟨grothendieck, t_eq, fun h => ?_, ⟨?_, not_free⟩, ⟨square.1, square.1.trans square.2⟩,
    twice, entries.1, idempotent, image⟩
  · rw [← t_eq] at h
    exact classes.1 ((principalClass t).mpr h)
  · rw [← t_eq]
    exact Ideal.finrank_eq_one_of_ne_bot (ne t)

end Arche.Lessons.MissingAlgebra.Modules.EgMinusFive
