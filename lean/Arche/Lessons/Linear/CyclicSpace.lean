import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Linear.CyclicSpace

open Polynomial
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (T : Module.End K V) (v : V)

/-- lin.cyclic.evaluation. Only the finite support contributes. -/
def evaluate (p : K[X]) : V := p.sum fun n a => a • (T ^ n) v

/-- Informational bridge for lin.cyclic.evaluation, unused below. -/
theorem evaluate_eq_aeval (p : K[X]) : evaluate T v p = Polynomial.aeval T p v := by
  simp only [evaluate, aeval_def, eval₂_eq_sum, sum_def, LinearMap.sum_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]

/-- lin.cyclic.image.proof step 1. Collect coefficients. -/
theorem evaluate_linear :
    (∀ p q, evaluate T v (p + q) = evaluate T v p + evaluate T v q) ∧
    (∀ (r : K) p, evaluate T v (r • p) = r • evaluate T v p) ∧
    (∀ n : ℕ, evaluate T v (X ^ n) = (T ^ n) v) ∧ evaluate T v 1 = v := by
  have powers (n : ℕ) : evaluate T v (X ^ n) = (T ^ n) v := by
    have h : (X : K[X]) ^ n = monomial n 1 := by rw [← smul_X_eq_monomial, one_smul]
    rw [evaluate, h, sum_monomial_index (n := n) (1 : K) (fun i a => a • (T ^ i) v) (zero_smul _ _), one_smul]
  refine ⟨fun p q => sum_add_index p q (fun n a => a • (T ^ n) v)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), ?_, powers, ?_⟩
  · intro r p
    unfold evaluate
    rw [sum_smul_index p r (fun i a => a • (T ^ i) v) (fun _ => zero_smul _ _)]
    simp only [sum_def, mul_smul, Finset.smul_sum]
  · simpa using powers 0

/-- lin.cyclic.subspace. Closure follows from lin.cyclic.image.proof step 1. -/
def cyclic : Submodule K V where
  carrier := {w | ∃ p : K[X], evaluate T v p = w}
  zero_mem' := ⟨(0 : K) • (1 : K[X]), ((evaluate_linear T v).2.1 0 1).trans (zero_smul _ _)⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, (evaluate_linear T v).1 p q⟩
  smul_mem' := by
    rintro r _ ⟨p, rfl⟩
    exact ⟨r • p, (evaluate_linear T v).2.1 r p⟩

/-- lin.cyclic.image.proof step 2. Compare on powers and extend by linearity. -/
theorem evaluate_X_mul (p : K[X]) : evaluate T v (X * p) = T (evaluate T v p) := by
  obtain ⟨add, scale, powers, _⟩ := evaluate_linear T v
  have checkPower (n : ℕ) : evaluate T v (X * X ^ n) = T (evaluate T v (X ^ n)) := by
    rw [← pow_succ', powers, powers, pow_succ', mul_apply_eq_comp]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add, add, map_add, hp, hq]
  | monomial n a =>
    rw [← smul_X_eq_monomial, mul_smul_comm, scale, scale, map_smul, checkPower]

/-- lin.cyclic.image.proof step 3. Iterate the shift before extending in q. -/
theorem evaluate_mul (q p : K[X]) :
    evaluate T v (q * p) = evaluate T (evaluate T v p) q := by
  have iterate : ∀ (m : ℕ) (s : K[X]), evaluate T v (X ^ m * s) = (T ^ m) (evaluate T v s) := by
    intro m s
    induction m with
    | zero => rw [pow_zero, one_mul, pow_zero, one_apply_eq_self]
    | succ m ih => rw [pow_succ', mul_assoc, evaluate_X_mul, ih, pow_succ', mul_apply_eq_comp]
  obtain ⟨add, scale, _⟩ := evaluate_linear T v
  obtain ⟨add', scale', powers, _⟩ := evaluate_linear T (evaluate T v p)
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [add_mul, add, add', hq, hr]
  | monomial n a => rw [← smul_X_eq_monomial, smul_mul_assoc, scale, scale', iterate, powers]

/-- lin.cyclic.image, including the zero-vector conclusion. -/
theorem image :
    ((∀ p q, evaluate T v (p + q) = evaluate T v p + evaluate T v q) ∧
      (∀ (r : K) p, evaluate T v (r • p) = r • evaluate T v p) ∧ evaluate T v 1 = v ∧
      (∀ p, evaluate T v (X * p) = T (evaluate T v p)) ∧
      (∀ p q, evaluate T v (q * p) = evaluate T (evaluate T v p) q)) ∧
    (Set.range (evaluate T v) = (cyclic T v : Set V) ∧
      cyclic T v = Submodule.span K (Set.range fun n : ℕ => (T ^ n) v)) ∧
    (v ∈ cyclic T v ∧ (∀ w ∈ cyclic T v, T w ∈ cyclic T v) ∧
      ∀ W : Submodule K V, v ∈ W → (∀ w ∈ W, T w ∈ W) → cyclic T v ≤ W) ∧
    (v = 0 → cyclic T v = ⊥) := by
  -- lin.cyclic.image.proof step 1. Coefficients and powers.
  have linear := evaluate_linear T v
  -- lin.cyclic.image.proof step 2. Shift once.
  have shift := evaluate_X_mul T v
  -- lin.cyclic.image.proof step 3. Iterate and extend.
  have multiply := evaluate_mul T v
  -- lin.cyclic.image.proof step 4. Finite sums in one direction, powers in the other.
  have span : cyclic T v = Submodule.span K (Set.range fun n : ℕ => (T ^ n) v) := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      rw [evaluate, sum_def]
      exact Submodule.sum_mem _ fun n _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact ⟨X ^ n, linear.2.2.1 n⟩
  -- lin.cyclic.image.proof step 5. Use 1 and Xp as representatives.
  have invariant : v ∈ cyclic T v ∧ ∀ w ∈ cyclic T v, T w ∈ cyclic T v := by
    refine ⟨⟨1, linear.2.2.2⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact ⟨X * p, shift p⟩
  -- lin.cyclic.image.proof step 6. Invariance gives each iterate, then take the sum.
  have smallest (W : Submodule K V) (hv : v ∈ W) (stable : ∀ w ∈ W, T w ∈ W) :
      cyclic T v ≤ W := by
    have iterates (n : ℕ) : (T ^ n) v ∈ W := by
      induction n with
      | zero => rw [pow_zero, one_apply_eq_self]; exact hv
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact stable _ ih
    rintro _ ⟨p, rfl⟩
    rw [evaluate, sum_def]
    exact W.sum_mem fun n _ => W.smul_mem _ (iterates n)
  refine ⟨⟨linear.1, linear.2.1, linear.2.2.2, shift, fun p q => multiply q p⟩,
    ⟨rfl, span⟩, ⟨invariant.1, invariant.2, smallest⟩, ?_⟩
  intro hv
  apply eq_bot_iff.mpr (smallest ⊥ hv ?_)
  intro w hw
  rw [show w = 0 from hw, map_zero]
  exact Submodule.zero_mem _

private theorem atZero (q : K[X]) : evaluate T 0 q = 0 := by
  simp [evaluate, sum_def]

/-- lin.cyclic.annihilator and lin.cyclic.quotient.proof step 1.
Linearity gives additive closure and the product formula gives absorption. -/
def annihilator : Ideal K[X] where
  carrier := {p | evaluate T v p = 0}
  zero_mem' := by
    change evaluate T v 0 = 0
    simpa using (evaluate_linear T v).2.1 0 1
  add_mem' := by
    intro p q hp hq
    exact ((evaluate_linear T v).1 p q).trans ((congrArg₂ (· + ·) hp hq).trans (zero_add _))
  smul_mem' := by
    intro q p hp
    change evaluate T v p = 0 at hp
    change evaluate T v (q * p) = 0
    rw [evaluate_mul, hp, atZero]

/-- lin.cyclic.quotient.proof step 1. Kernel membership. -/
theorem ideal (p : K[X]) : p ∈ annihilator T v ↔ evaluate T v p = 0 := Iff.rfl

/-- lin.cyclic.quotient.proof step 2. Compare the difference with zero. -/
theorem classes (p p' : K[X]) :
    Ideal.Quotient.mk (annihilator T v) p = Ideal.Quotient.mk _ p' ↔
      evaluate T v p = evaluate T v p' := by
  have neg : evaluate T v (-p') = -evaluate T v p' := by
    simpa using (evaluate_linear T v).2.1 (-1) p'
  rw [Ideal.Quotient.eq, ideal, sub_eq_add_neg, (evaluate_linear T v).1, neg,
    ← sub_eq_add_neg, sub_eq_zero]

/-- lin.cyclic.quotient.proof step 2. Equal representatives give equal vectors. -/
def descend (c : K[X] ⧸ annihilator T v) : cyclic T v :=
  Quotient.liftOn' c (fun p => (⟨evaluate T v p, p, rfl⟩ : cyclic T v))
    (fun p p' h => Subtype.ext ((classes T v p p').mp (Quotient.sound' h)))

/-- lin.cyclic.quotient.proof step 3. Compute each operation on representatives. -/
theorem structure' :
    (∀ c d, descend T v (c + d) = descend T v c + descend T v d) ∧
    (∀ (r : K) c, descend T v (r • c) = r • descend T v c) ∧
    (∀ q c, (descend T v (Ideal.Quotient.mk _ q * c) : V) = evaluate T (descend T v c) q) ∧
    (∀ c, (descend T v (Ideal.Quotient.mk _ X * c) : V) = T (descend T v c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c d
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Subtype.ext ((evaluate_linear T v).1 p q)
  · intro r c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Subtype.ext ((evaluate_linear T v).2.1 r p)
  · intro q c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact evaluate_mul T v q p
  · intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact evaluate_X_mul T v p

/-- lin.cyclic.quotient.proof step 4. Choose a polynomial giving w. -/
def lift (w : cyclic T v) : K[X] ⧸ annihilator T v :=
  Ideal.Quotient.mk _ (Classical.choose w.property)

/-- lin.cyclic.quotient.proof step 4. Any representative gives the chosen class. -/
theorem inverse (w : cyclic T v) (p : K[X]) (hp : evaluate T v p = w) :
    lift T v w = Ideal.Quotient.mk _ p :=
  (classes T v _ p).mpr ((Classical.choose_spec w.property).trans hp.symm)

/-- lin.cyclic.quotient.proof step 5. Use the original representative and the chosen one. -/
theorem composites :
    (∀ c, lift T v (descend T v c) = c) ∧ (∀ w, descend T v (lift T v w) = w) := by
  constructor
  · intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact inverse T v _ p rfl
  · intro w
    exact Subtype.ext (Classical.choose_spec w.property)

/-- lin.cyclic.quotient part 2. Package the two maps and their identities. -/
def equivalence : (K[X] ⧸ annihilator T v) ≃ₗ[K] cyclic T v where
  toFun := descend T v
  invFun := lift T v
  left_inv := (composites T v).1
  right_inv := (composites T v).2
  map_add' := (structure' T v).1
  map_smul' := (structure' T v).2.1

/-- lin.cyclic.quotient. Kernel, explicit inverse, and polynomial action. -/
theorem quotient :
    (∀ p, p ∈ annihilator T v ↔ evaluate T v p = 0) ∧
    ((∀ p, (equivalence T v (Ideal.Quotient.mk _ p) : V) = evaluate T v p) ∧
     (∀ (w : cyclic T v) p, evaluate T v p = w →
        (equivalence T v).symm w = Ideal.Quotient.mk _ p) ∧
     (∀ c, (equivalence T v).symm (equivalence T v c) = c) ∧
     (∀ w, equivalence T v ((equivalence T v).symm w) = w)) ∧
    ((∀ q c, (equivalence T v (Ideal.Quotient.mk _ q * c) : V) =
        evaluate T (equivalence T v c) q) ∧
     (∀ c, (equivalence T v (Ideal.Quotient.mk _ X * c) : V) = T (equivalence T v c))) :=
  ⟨ideal T v, ⟨fun _ => rfl, inverse T v, (composites T v).1, (composites T v).2⟩,
    (structure' T v).2.2⟩

/-- lin.cyclic.quotient.proof, zero vector. -/
theorem extreme_zero : annihilator T (0 : V) = ⊤ ∧ cyclic T (0 : V) = ⊥ :=
  ⟨eq_top_iff.mpr (fun p _ => atZero T p), (image T 0).2.2.2 rfl⟩

/-- lin.cyclic.quotient.proof, multiplication by X on the polynomial space. -/
theorem extreme_free (K : Type*) [Field K] :
    let S : Module.End K K[X] := LinearMap.mulLeft K X
    (∀ p, evaluate S 1 p = p) ∧ annihilator S 1 = ⊥ ∧ cyclic S 1 = ⊤ := by
  intro S
  have powers (n : ℕ) : (S ^ n) 1 = X ^ n := by
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self, pow_zero]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      rfl
  have expansion (p : K[X]) : evaluate S 1 p = p := by
    unfold evaluate
    simp only [powers, smul_X_eq_monomial, sum_monomial_eq]
  refine ⟨expansion, eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_⟩
  · intro p hp
    exact (expansion p).symm.trans hp
  · intro p _
    exact ⟨p, expansion p⟩

end
end Arche.Lessons.Linear.CyclicSpace
