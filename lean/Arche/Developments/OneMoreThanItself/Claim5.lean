import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.OneMoreThanItself.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.annihilate.equation.one-more-than-itself`, stated in the
problem "Counting with a projection". The orbits are the elements of
`MulAction.orbitRel.Quotient G X`.
-/

variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]

/-- The operator of a group element `g` on the real functions on `X`: `(g f)(x) = f(g⁻¹ x)`. -/
def op {G : Type*} (X : Type*) [Group G] [MulAction G X] (g : G) : Module.End ℝ (X → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun x => g⁻¹ • x)

/-- The mean of the operators of all group elements. -/
noncomputable def mean : Module.End ℝ (X → ℝ) := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, op X g

omit [Fintype G] [Fintype X] in
/-- `(g h) f = g (h f)`. -/
theorem op_mul (g h : G) : op X (g * h) = op X g * op X h := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
  rw [mul_inv_rev, mul_smul]

omit [Fintype X] in
/-- `g P = P`. -/
theorem op_mul_mean (g : G) : op X g * mean G X = mean G X := by
  rw [mean, mul_smul_comm, Finset.mul_sum]
  congr 1
  simp only [← op_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

omit [Fintype X] in
/-- `P` keeps every function that all `g` fix. -/
theorem mean_apply_of_fixed (f : X → ℝ) (hf : ∀ g : G, op X g f = f) : mean G X f = f := by
  rw [mean, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun g _ => hf g,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

omit [Fintype X] in
/-- The image of `P` consists of the functions that all `g` fix. -/
theorem mem_range_mean (f : X → ℝ) :
    f ∈ LinearMap.range (mean G X) ↔ ∀ g : G, op X g f = f := by
  constructor
  · rintro ⟨u, rfl⟩ g
    rw [← mul_apply_eq_comp, op_mul_mean]
  · exact fun hf => ⟨f, mean_apply_of_fixed G X f hf⟩

omit [Fintype X] in
/-- `P ^ 2 = P`. -/
theorem mean_mul_mean : mean G X * mean G X = mean G X :=
  LinearMap.ext fun f => mean_apply_of_fixed G X _ ((mem_range_mean G X _).1 ⟨f, rfl⟩)

/-- The image of `P` has as dimension the number of orbits: its elements are the functions that are
constant on each orbit. -/
theorem finrank_range_mean :
    Module.finrank ℝ (LinearMap.range (mean G X)) =
      Nat.card (MulAction.orbitRel.Quotient G X) := by
  classical
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk _
  have hq : Function.Surjective q := Quotient.mk_surjective
  have : Finite (MulAction.orbitRel.Quotient G X) := Finite.of_surjective q hq
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have hr : LinearMap.range (mean G X) = LinearMap.range (LinearMap.funLeft ℝ ℝ q) := by
    ext f
    rw [mem_range_mean]
    constructor
    · intro hf
      refine ⟨Quotient.lift f ?_, rfl⟩
      rintro a b ⟨g, hg⟩
      have h : f (g⁻¹ • a) = f a := congrFun (hf g) a
      rw [← h, ← hg]
      exact congrArg f (inv_smul_smul g b)
    · rintro ⟨u, rfl⟩ g
      refine funext fun x => congrArg u (Quotient.sound ⟨g⁻¹, rfl⟩)
  rw [hr, LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective ℝ ℝ q hq),
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

omit [Fintype G] in
/-- The trace of `g` is the number of points that `g` fixes. -/
theorem trace_op (g : G) :
    LinearMap.trace ℝ (X → ℝ) (op X g) = (Nat.card (MulAction.fixedBy X g) : ℝ) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ X), Matrix.trace]
  have h : ∀ x : X, (LinearMap.toMatrix (Pi.basisFun ℝ X) (Pi.basisFun ℝ X) (op X g)).diag x =
      if g • x = x then 1 else 0 := by
    intro x
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (Pi.single x (1 : ℝ) : X → ℝ) (g⁻¹ • x) = _
    rw [Pi.single_apply]
    exact if_congr (inv_smul_eq_iff.trans eq_comm) rfl rfl
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [MulAction.mem_fixedBy]

/-- Let a finite group `G` act on a finite set `X`, and on the real functions on `X` by
`(g f)(x) = f(g⁻¹ x)`. Then `P`, the sum of all `g` divided by `|G|`, satisfies `P P = P` and
`g P = P`. Its image consists of the functions that all `g` fix, and has as dimension the number of
orbits. The trace of `g` is the number of points that `g` fixes. So the number of orbits is the mean
of the numbers of fixed points. -/
theorem certificate :
    (∀ (g : G) (f : X → ℝ) (x : X), op X g f x = f (g⁻¹ • x)) ∧
    op X (1 : G) = 1 ∧ (∀ g h : G, op X (g * h) = op X g * op X h) ∧
    mean G X = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, op X g ∧
    mean G X * mean G X = mean G X ∧
    (∀ g : G, op X g * mean G X = mean G X) ∧
    (∀ f : X → ℝ, f ∈ LinearMap.range (mean G X) ↔ ∀ g : G, op X g f = f) ∧
    Module.finrank ℝ (LinearMap.range (mean G X)) =
      Nat.card (MulAction.orbitRel.Quotient G X) ∧
    (∀ g : G, LinearMap.trace ℝ (X → ℝ) (op X g) = (Nat.card (MulAction.fixedBy X g) : ℝ)) ∧
    (Nat.card (MulAction.orbitRel.Quotient G X) : ℝ) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℝ) := by
  refine ⟨fun g f x => rfl, ?_, op_mul G X, rfl, mean_mul_mean G X, op_mul_mean G X,
    mem_range_mean G X, finrank_range_mean G X, trace_op G X, ?_⟩
  · refine LinearMap.ext fun f => funext fun x => ?_
    change f ((1 : G)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  · have hp : LinearMap.IsProj (LinearMap.range (mean G X)) (mean G X) :=
      ⟨fun f => ⟨f, rfl⟩, fun f hf => mean_apply_of_fixed G X f ((mem_range_mean G X f).1 hf)⟩
    rw [← finrank_range_mean G X, ← hp.trace, mean, map_smul, map_sum, smul_eq_mul]
    simp only [trace_op]

end Arche.Developments.OneMoreThanItself.Claim5
