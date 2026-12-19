import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Modules.PolynomialAction
open Polynomial
noncomputable section

universe u v w
variable {R : Type u} {M : Type v} {N : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- mod.operator.action, finite coefficient formula. -/
def act (T : M →ₗ[R] M) (p : R[X]) (v : M) : M :=
  p.sum fun i a => a • (T ^ i) v

variable (T : M →ₗ[R] M)

/-- mod.operator.structure.proof step 1, addition of vectors. -/
lemma act_add_right (p : R[X]) (v w : M) :
    act T p (v + w) = act T p v + act T p w := by
  simp only [act, sum_def, map_add, smul_add, Finset.sum_add_distrib]

/-- mod.operator.structure.proof step 1, addition of polynomials. -/
lemma act_add_left (p q : R[X]) (v : M) :
    act T (p + q) v = act T p v + act T q v :=
  sum_add_index p q (fun i a => a • (T ^ i) v)
    (fun _ => zero_smul R _) (fun _ a b => add_smul a b _)

/-- mod.operator.structure.proof step 1, including a zero coefficient. -/
lemma act_monomial (n : ℕ) (a : R) (v : M) :
    act T (monomial n a) v = a • (T ^ n) v :=
  sum_monomial_index a (fun i b => b • (T ^ i) v) (zero_smul R _)

/-- mod.operator.structure.proof step 1, constants. -/
lemma act_constant (a : R) (v : M) : act T (C a) v = a • v := by
  rw [← monomial_zero_left, act_monomial, pow_zero]
  rfl

/-- mod.operator.structure.proof step 1, unit. -/
lemma act_one (v : M) : act T 1 v = v := by
  simpa using act_constant T 1 v

/-- mod.operator.structure.proof step 1, indeterminate. -/
lemma act_indeterminate (v : M) : act T X v = T v := by
  rw [← monomial_one_one_eq_X, act_monomial, pow_one, one_smul]

/-- mod.operator.structure.proof step 2, the inner coefficient stays on the right of a. -/
lemma act_terms (i j : ℕ) (a b : R) (v : M) :
    act T (monomial i a) (act T (monomial j b) v) =
      act T (monomial i a * monomial j b) v := by
  rw [act_monomial, act_monomial, map_smul, ← mul_smul,
    ← mul_apply_eq_comp, ← pow_add, monomial_mul_monomial, act_monomial]

/-- mod.operator.structure.proof step 2, distribute in both factors. -/
lemma act_mul (p q : R[X]) (v : M) : act T p (act T q v) = act T (p * q) v := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [act_add_left, hp, hr, add_mul, act_add_left]
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [act_add_left, act_add_right, hq, hr, mul_add, act_add_left]
    | monomial j b => exact act_terms T i j a b v

/-- mod.operator.action, extension on the fixed additive group. -/
structure Compatible (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] where
  toModule : Module R[X] M
  constant : ∀ (r : R) (v : M), (letI := toModule; C r • v) = r • v

/-- mod.operator.action, product in this particular structure. -/
def Compatible.prod (s : Compatible R M) (p : R[X]) (v : M) : M :=
  letI := s.toModule
  p • v

/-- mod.operator.structure.proof step 5, products determine the structure. -/
@[ext] lemma Compatible.ext {s t : Compatible R M}
    (h : ∀ p v, s.prod p v = t.prod p v) : s = t := by
  cases s with
  | mk P hp =>
    cases t with
    | mk Q hq =>
      have e := Module.ext' P Q h
      cases e
      rfl

/-- mod.operator.structure.proof steps 1–2, Φ. -/
def operatorModule : Compatible R M where
  toModule := {
    smul := act T
    one_smul := act_one T
    mul_smul := fun p q v => (act_mul T p q v).symm
    smul_add := act_add_right T
    add_smul := act_add_left T
    smul_zero := fun p => show act T p 0 = 0 by simp [act, sum_def]
    zero_smul := fun v => show act T 0 v = 0 by simp [act, sum_def] }
  constant := act_constant T

variable (s : Compatible R M)

/-- mod.operator.structure.proof step 3, Ψ. -/
def indeterminate : M →ₗ[R] M := by
  letI := s.toModule
  refine { toFun := fun v => (X : R[X]) • v
           map_add' := smul_add _
           map_smul' := ?_ }
  intro r v
  change (X : R[X]) • (r • v) = r • ((X : R[X]) • v)
  rw [← s.constant r v, ← mul_smul, X_mul_C, mul_smul, s.constant]

/-- mod.operator.structure.proof step 4, powers. -/
lemma indeterminate_pow (i : ℕ) (v : M) :
    s.prod (X ^ i) v = (indeterminate s ^ i) v := by
  let _ := s.toModule
  unfold Compatible.prod
  induction i with
  | zero => rw [pow_zero, one_smul, pow_zero]; rfl
  | succ i ih => rw [pow_succ', mul_smul, ih, pow_succ']; rfl

/-- mod.operator.structure.proof step 4, terms. -/
lemma term (i : ℕ) (a : R) (v : M) :
    s.prod (monomial i a) v = a • (indeterminate s ^ i) v := by
  let _ := s.toModule
  rw [← C_mul_X_pow_eq_monomial, ← indeterminate_pow]
  unfold Compatible.prod
  rw [mul_smul, s.constant]

/-- mod.operator.structure.proof step 4, sum the terms. -/
lemma determined (p : R[X]) (v : M) : s.prod p v = act (indeterminate s) p v := by
  let _ := s.toModule
  calc
    _ = s.prod (p.sum fun i a => monomial i a) v := by rw [sum_monomial_eq]
    _ = _ := by
      simp only [Compatible.prod, act, sum_def, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => term s i _ v

/-- mod.operator.structure.proof step 5, Ψ after Φ. -/
lemma indeterminate_operatorModule : indeterminate (operatorModule T) = T :=
  LinearMap.ext (act_indeterminate T)

/-- mod.operator.structure.proof step 5, Φ after Ψ. -/
lemma operatorModule_indeterminate : operatorModule (indeterminate s) = s :=
  Compatible.ext fun p v => (determined s p v).symm

/-- mod.operator.structure.proof step 5, the two assignments. -/
def correspondence : (M →ₗ[R] M) ≃ Compatible R M where
  toFun := operatorModule
  invFun := indeterminate
  left_inv := indeterminate_operatorModule
  right_inv := operatorModule_indeterminate

/-- mod.operator.structure.proof step 6, transport uniqueness along Φ. -/
lemma zero_module (h : Subsingleton M) :
    (∃! _T : M →ₗ[R] M, True) ∧ ∃! _s : Compatible R M, True := by
  have uniqueOp : ∃! _T : M →ₗ[R] M, True :=
    ⟨0, trivial, fun _ _ => LinearMap.ext fun _ => h.elim _ _⟩
  refine ⟨uniqueOp, ?_⟩
  obtain ⟨t, _, ht⟩ := uniqueOp
  let e : (M →ₗ[R] M) ≃ Compatible R M := correspondence
  refine ⟨e t, trivial, fun a _ => e.symm.injective ?_⟩
  rw [e.symm_apply_apply]
  exact ht _ trivial

/-- mod.operator.structure.proof step 6, a unital module over the zero ring. -/
lemma zero_ring (h : Subsingleton R) : Subsingleton M := by
  have hz (v : M) : v = 0 := by
    calc
      v = (1 : R) • v := (one_smul R v).symm
      _ = (0 : R) • v := by rw [h.elim (1 : R) 0]
      _ = 0 := zero_smul R v
  exact ⟨fun v w => (hz v).trans (hz w).symm⟩

/-- mod.operator.structure.proof steps 1–6, all of mod.operator.structure.
The type of operatorModule supplies the polynomial module laws, and the type
of indeterminate supplies R-linearity on the original module. -/
theorem structure_all :
    (∀ T : M →ₗ[R] M,
      (∀ p : R[X], ∀ v, (operatorModule T).prod p v = p.sum fun i a => a • (T ^ i) v) ∧
      (∀ r : R, ∀ v, (operatorModule T).prod (C r) v = r • v) ∧
      (∀ v, (operatorModule T).prod X v = T v)) ∧
    (∀ s : Compatible R M, (∀ v, indeterminate s v = s.prod X v) ∧
      ∀ p : R[X], ∀ v, s.prod p v = p.sum fun i a => a • (indeterminate s ^ i) v) ∧
    ((∀ T : M →ₗ[R] M, indeterminate (operatorModule T) = T) ∧
      ∀ s : Compatible R M, operatorModule (indeterminate s) = s) ∧
    (Subsingleton M → (∃! _T : M →ₗ[R] M, True) ∧ ∃! _s : Compatible R M, True) ∧
    (Subsingleton R → Subsingleton M) := by
  -- Step 1. Constants and X.
  have laws (t : M →ₗ[R] M) := And.intro (act_constant t) (act_indeterminate t)
  -- Step 2. The product law is built into operatorModule.toModule.
  have products (t : M →ₗ[R] M) (p : R[X]) (v : M) :
      (operatorModule t).prod p v = act t p v := rfl
  -- Step 3. Recover the linear operator.
  have op (a : Compatible R M) (v : M) : indeterminate a v = a.prod X v := rfl
  -- Step 4. Recover every product.
  have formula := determined (R := R) (M := M)
  -- Step 5. Both composites.
  have trips := And.intro (indeterminate_operatorModule (R := R) (M := M))
    (operatorModule_indeterminate (R := R) (M := M))
  -- Step 6. Degenerate cases.
  have zeros := And.intro (zero_module (R := R) (M := M)) (zero_ring (R := R) (M := M))
  exact ⟨fun t => ⟨products t, laws t⟩, fun a => ⟨op a, formula a⟩, trips, zeros⟩

variable (S : N →ₗ[R] N) (f : M → N)

/-- mod.operator.maps, linearity with the two specified actions. -/
abbrev PolyLinear : Prop :=
  @IsLinearMap R[X] M N _ _ _ (operatorModule T).toModule (operatorModule S).toModule f

/-- mod.operator.maps.proof step 1, test constants and X. -/
lemma restrict (h : PolyLinear T S f) :
    IsLinearMap R f ∧ ∀ v, f (T v) = S (f v) := by
  let _ := (operatorModule T).toModule
  let _ := (operatorModule S).toModule
  have test (p : R[X]) (v : M) : f (act T p v) = act S p (f v) := h.map_smul p v
  refine ⟨⟨h.map_add, fun r v => ?_⟩, fun v => ?_⟩
  · simpa only [act_constant] using test (C r) v
  · simpa only [act_indeterminate] using test X v

/-- mod.operator.maps.proof step 2, for any function that intertwines. -/
lemma powers (h : ∀ v, f (T v) = S (f v)) (i : ℕ) (v : M) :
    f ((T ^ i) v) = (S ^ i) (f v) := by
  induction i with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, h ((T ^ i) v), ih, pow_succ', mul_apply_eq_comp]

/-- mod.operator.maps.proof step 3, push through the finite coefficient sum. -/
lemma polynomials (hf : IsLinearMap R f) (h : ∀ v, f (T v) = S (f v)) :
    PolyLinear T S f := by
  let _ := (operatorModule T).toModule
  let _ := (operatorModule S).toModule
  refine ⟨hf.map_add, fun p v => ?_⟩
  let g := IsLinearMap.mk' f hf
  change g (act T p v) = act S p (f v)
  simp only [act, sum_def, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun x => p.coeff i • x) (powers T S f h i v)

/-- mod.operator.maps.proof step 4, zero and uniqueness among additive functions. -/
lemma zero_map :
    PolyLinear T S 0 ∧ IsLinearMap R (0 : M → N) ∧
    (∀ v, (0 : M → N) (T v) = S ((0 : M → N) v)) ∧
    (Subsingleton M ∨ Subsingleton N → ∀ g : M → N,
      (∀ v w, g (v + w) = g v + g w) → g = 0) := by
  have lin : IsLinearMap R (0 : M → N) :=
    ⟨fun _ _ => (add_zero (0 : N)).symm, fun r _ => (smul_zero r).symm⟩
  have inter : ∀ v, (0 : M → N) (T v) = S ((0 : M → N) v) :=
    fun _ => (map_zero S).symm
  refine ⟨polynomials T S 0 lin inter, lin, inter, ?_⟩
  intro small g hg
  funext v
  rcases small with hm | hn
  · have hz : g 0 = 0 := add_left_cancel ((hg 0 0).symm.trans
      (by rw [zero_add, add_zero]))
    exact (congrArg g (hm.elim v 0)).trans hz
  · exact hn.elim _ _

/-- mod.operator.maps.proof steps 1–4, all of mod.operator.maps as sets of functions. -/
theorem maps :
    (∀ g : M → N, PolyLinear T S g ↔ IsLinearMap R g ∧ ∀ v, g (T v) = S (g v)) ∧
    {g : M → N | PolyLinear T S g} = {g | IsLinearMap R g ∧ ∀ v, g (T v) = S (g v)} ∧
    PolyLinear T S 0 ∧ IsLinearMap R (0 : M → N) ∧
    (∀ v, (0 : M → N) (T v) = S ((0 : M → N) v)) ∧
    (Subsingleton M ∨ Subsingleton N → ∀ g : M → N,
      (∀ v w, g (v + w) = g v + g w) → g = 0) := by
  -- Step 1. Restrict scalars and test X.
  have forward := restrict T S
  -- Step 2. Iterate the intertwining identity.
  have iterates := powers T S
  -- Step 3. Apply the power identity inside the sum.
  have backward := polynomials T S
  have iffMap (g : M → N) : PolyLinear T S g ↔ IsLinearMap R g ∧ ∀ v, g (T v) = S (g v) :=
    ⟨forward g, fun h => backward g h.1 h.2⟩
  -- Step 4. Zero maps.
  have zeros := zero_map T S
  exact ⟨iffMap, Set.ext iffMap, zeros⟩

end
end Arche.Lessons.Modules.PolynomialAction
