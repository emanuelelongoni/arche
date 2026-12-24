import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-! Differentiation as an operator, on all smooth functions, on polynomials, and on the span of the
sine and the cosine. -/

namespace Arche.Lessons.First.L2Invariant.Derivative
open Polynomial Module Module.End
open scoped ContDiff

/-- The functions `ℝ → ℝ` that can be differentiated any number of times. -/
def Smooth : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' {f g} hf hg := show ContDiff ℝ ∞ (fun x => f x + g x) from ContDiff.add hf hg
  zero_mem' := show ContDiff ℝ ∞ (fun _ => (0 : ℝ)) from contDiff_const
  smul_mem' c f hf := show ContDiff ℝ ∞ (fun x => c * f x) from contDiff_const.mul hf

lemma smooth (f : Smooth) : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.2

lemma differentiable (f : Smooth) : Differentiable ℝ (f : ℝ → ℝ) :=
  (contDiff_infty_iff_deriv.mp (smooth f)).1

/-- `D(f) = f'`. -/
noncomputable def D : End ℝ Smooth where
  toFun f := ⟨deriv f, (contDiff_infty_iff_deriv.mp (smooth f)).2⟩
  map_add' f g := Subtype.ext (funext fun x => deriv_add (differentiable f x) (differentiable g x))
  map_smul' c f := Subtype.ext (funext fun x => deriv_const_smul c (differentiable f x))

/-- The operator that differentiation gives on an invariant subspace. -/
noncomputable def on (U : Submodule ℝ Smooth) (h : ∀ f ∈ U, D f ∈ U) : End ℝ U :=
  LinearMap.restrict D h

/-- The function `x ↦ e^{μx}`. -/
noncomputable def expo (μ : ℝ) : Smooth :=
  ⟨fun x => Real.exp (μ * x), show ContDiff ℝ ∞ (fun x => Real.exp (μ * x)) from
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)⟩

lemma expo_ne_zero (μ : ℝ) : expo μ ≠ 0 := fun h =>
  (Real.exp_pos (μ * 0)).ne' (congrFun (congrArg Subtype.val h) 0)

lemma D_expo (μ : ℝ) : D (expo μ) = μ • expo μ := by
  refine Subtype.ext (funext fun x => ?_)
  have h : HasDerivAt (fun x => Real.exp (μ * x)) (Real.exp (μ * x) * (μ * 1)) x :=
    ((hasDerivAt_id x).const_mul μ).exp
  change deriv (fun x => Real.exp (μ * x)) x = μ * Real.exp (μ * x)
  rw [h.deriv]; ring

/-- If `f' = μf`, then `e^{-μx} f(x)` has the derivative `0`, so it is constant. -/
lemma eigenspace_D (μ : ℝ) : D.eigenspace μ = Submodule.span ℝ {expo μ} := by
  ext f
  rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    let g : ℝ → ℝ := fun x => Real.exp (-μ * x) * (f : ℝ → ℝ) x
    have derivative (x : ℝ) : HasDerivAt g 0 x := by
      have hf : HasDerivAt (f : ℝ → ℝ) (μ * (f : ℝ → ℝ) x) x := by
        have := (differentiable f x).hasDerivAt
        rwa [show deriv (f : ℝ → ℝ) x = μ * (f : ℝ → ℝ) x from
          congrFun (congrArg Subtype.val h) x] at this
      have he : HasDerivAt (fun x => Real.exp (-μ * x)) (Real.exp (-μ * x) * (-μ * 1)) x :=
        ((hasDerivAt_id x).const_mul (-μ)).exp
      convert he.mul hf using 1
      ring
    have constant (x : ℝ) : g x = g 0 :=
      is_const_of_deriv_eq_zero (fun x => (derivative x).differentiableAt)
        (fun x => (derivative x).deriv) x 0
    refine ⟨g 0, Subtype.ext (funext fun x => ?_)⟩
    change g 0 * Real.exp (μ * x) = (f : ℝ → ℝ) x
    rw [← constant x]
    change Real.exp (-μ * x) * (f : ℝ → ℝ) x * Real.exp (μ * x) = _
    rw [mul_right_comm, ← Real.exp_add]
    simp
  · rintro ⟨c, rfl⟩
    rw [map_smul, D_expo, smul_comm]

/-- A polynomial as a function. -/
noncomputable def poly : ℝ[X] →ₗ[ℝ] Smooth where
  toFun p := ⟨fun x => p.eval x, show ContDiff ℝ ∞ (fun x => p.eval x) by
    exact p.contDiff_aeval ∞⟩
  map_add' _ _ := Subtype.ext (funext fun _ => eval_add)
  map_smul' c p := Subtype.ext (funext fun x => by simp)

lemma poly_injective : Function.Injective poly := fun _ _ h =>
  Polynomial.funext fun x => congrFun (congrArg Subtype.val h) x

lemma D_poly (p : ℝ[X]) : D (poly p) = poly (derivative p) :=
  Subtype.ext (funext fun _ => p.deriv)

/-- The functions given by the polynomials of degree at most `n`. -/
noncomputable def P (n : ℕ) : Submodule ℝ Smooth := (degreeLT ℝ (n + 1)).map poly

lemma mem_P {n : ℕ} {f : Smooth} : f ∈ P n ↔ ∃ p : ℝ[X], p.natDegree ≤ n ∧ f = poly p := by
  simp only [P, Submodule.mem_map, mem_degreeLT]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, natDegree_le_of_degree_le (Order.lt_succ_iff.mp (by exact_mod_cast hp)), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp), rfl⟩

lemma P_invariant (n : ℕ) : ∀ f ∈ P n, D f ∈ P n := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := mem_P.mp hf
  exact mem_P.mpr ⟨derivative p, (natDegree_derivative_le p).trans (by omega), D_poly p⟩

lemma finrank_P (n : ℕ) : finrank ℝ (P n) = n + 1 := by
  rw [P, ← (Submodule.equivMapOfInjective poly poly_injective _).finrank_eq,
    (degreeLTEquiv ℝ (n + 1)).finrank_eq, finrank_fin_fun]

/-- A nonzero polynomial with `f' = μf` has `μ = 0`, because `f'` has a smaller degree, and then it is
constant. -/
lemma polynomial_eigen {p : ℝ[X]} {μ : ℝ} (hp : p ≠ 0) (h : derivative p = μ • p) :
    μ = 0 ∧ ∃ c : ℝ, p = C c := by
  have zero : μ = 0 := by
    by_contra hμ
    have smaller := degree_derivative_lt hp
    rw [h, degree_smul_of_smul_regular p (IsSMulRegular.of_ne_zero hμ)] at smaller
    exact lt_irrefl _ smaller
  refine ⟨zero, ?_⟩
  rw [zero, zero_smul] at h
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (derivative_eq_zero.mp h)
  exact ⟨c, hc.symm⟩

/-- The constant function 1 in `P n`. -/
noncomputable def one (n : ℕ) : P n := ⟨poly 1, mem_P.mpr ⟨1, by simp, rfl⟩⟩

lemma one_ne_zero' (n : ℕ) : one n ≠ 0 := fun h =>
  one_ne_zero (α := ℝ[X]) (poly_injective ((congrArg Subtype.val h).trans (map_zero poly).symm))

lemma eigen_P {n : ℕ} {μ : ℝ} {f : P n} (hf : HasEigenvector (on (P n) (P_invariant n)) μ f) :
    μ = 0 ∧ f ∈ Submodule.span ℝ {one n} := by
  obtain ⟨p, -, hp⟩ := mem_P.mp f.2
  have equation : derivative p = μ • p := poly_injective (by
    rw [← D_poly, map_smul, ← hp]
    exact congrArg Subtype.val hf.apply_eq_smul)
  have nonzero : p ≠ 0 := by
    rintro rfl
    exact hf.2 (Subtype.ext (hp.trans (map_zero poly)))
  obtain ⟨zero, c, rfl⟩ := polynomial_eigen nonzero equation
  refine ⟨zero, Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext ?_⟩⟩
  change c • poly 1 = _
  rw [hp, ← map_smul, smul_eq_C_mul, mul_one]

lemma eigenvector_one (n : ℕ) : HasEigenvector (on (P n) (P_invariant n)) 0 (one n) := by
  refine ⟨mem_eigenspace_iff.mpr (Subtype.ext ?_), one_ne_zero' n⟩
  change D (poly 1) = ((0 : ℝ) • one n : P n)
  rw [D_poly, derivative_one, map_zero, zero_smul]
  rfl

lemma eigenspace_P (n : ℕ) :
    eigenspace (M := P n) (on (P n) (P_invariant n)) (0 : ℝ) = Submodule.span ℝ {one n} := by
  refine le_antisymm (fun f hf => ?_) ?_
  · by_cases h : f = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact (eigen_P ⟨hf, h⟩).2
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (eigenvector_one n).1

/-- All eigenvectors lie on one line, and `P n` has dimension at least 2. -/
lemma no_basis {n : ℕ} (hn : 1 ≤ n) {ι : Type*} (b : Basis ι ℝ (P n)) :
    ¬∀ i, ∃ μ, HasEigenvector (on (P n) (P_invariant n)) μ (b i) := by
  intro h
  have line : (⊤ : Submodule ℝ (P n)) ≤ Submodule.span ℝ {one n} := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨μ, hμ⟩ := h i
    exact (eigen_P hμ).2
  have dim := finrank_span_singleton (K := ℝ) (V := P n) (one_ne_zero' n)
  rw [top_le_iff.mp line, finrank_top, finrank_P] at dim
  omega

/-- The sine. -/
noncomputable def sine : Smooth := ⟨Real.sin, show ContDiff ℝ ∞ Real.sin from Real.contDiff_sin⟩
/-- The cosine. -/
noncomputable def cosine : Smooth := ⟨Real.cos, show ContDiff ℝ ∞ Real.cos from Real.contDiff_cos⟩
/-- The span of the sine and the cosine. -/
noncomputable def Plane : Submodule ℝ Smooth := Submodule.span ℝ {sine, cosine}

lemma D_sine : D sine = cosine := Subtype.ext Real.deriv_sin
lemma D_cosine : D cosine = -sine := Subtype.ext Real.deriv_cos'

lemma plane_invariant : ∀ f ∈ Plane, D f ∈ Plane := by
  intro f hf
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hf
  refine Submodule.mem_span_pair.mpr ⟨-b, a, ?_⟩
  rw [map_add, map_smul, map_smul, D_sine, D_cosine]
  module

lemma finrank_plane : finrank ℝ Plane = 2 := by
  have independent : LinearIndependent ℝ ![sine, cosine] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have at_point (x : ℝ) : s * Real.sin x + t * Real.cos x = 0 := congrFun (congrArg Subtype.val h) x
    exact ⟨by simpa using at_point (Real.pi / 2), by simpa using at_point 0⟩
  have := finrank_span_eq_card independent
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

lemma twice : ∀ f ∈ Plane, D (D f) = -f := by
  intro f hf
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hf
  simp only [map_add, map_smul, map_neg, D_sine, D_cosine]
  module

lemma no_eigenvalue (μ : ℝ) : ¬HasEigenvalue (M := Plane) (on Plane plane_invariant) μ := by
  intro h
  obtain ⟨f, hf⟩ := h.exists_hasEigenvector
  have once : D (f : Smooth) = μ • (f : Smooth) := congrArg Subtype.val hf.apply_eq_smul
  have square := twice f f.2
  rw [once, map_smul, once, smul_smul, ← neg_one_smul ℝ (f : Smooth)] at square
  have nonzero : (f : Smooth) ≠ 0 := fun e => hf.2 (Subtype.ext e)
  have := smul_left_injective ℝ nonzero square
  nlinarith [mul_self_nonneg μ]

/-- Certifies lin.invariant.eg-derivative: the three passages in their order. -/
theorem derivative_example :
    -- Every number is an eigenvalue
    ((∀ μ : ℝ, D (expo μ) = μ • expo μ ∧ D.HasEigenvalue μ ∧
        D.eigenspace μ = Submodule.span ℝ {expo μ} ∧ finrank ℝ (D.eigenspace μ) = 1) ∧
      ∀ (m : ℕ) (μ : Fin m → ℝ), Function.Injective μ → LinearIndependent ℝ fun i => expo (μ i)) ∧
    -- Only the number zero
    (∀ n : ℕ, (∀ f, f ∈ P n ↔ ∃ p : ℝ[X], p.natDegree ≤ n ∧ f = poly p) ∧ finrank ℝ (P n) = n + 1 ∧
      ∃ invariant : ∀ f ∈ P n, D f ∈ P n,
        (∀ μ, HasEigenvalue (M := P n) (on (P n) invariant) μ ↔ μ = 0) ∧
        eigenspace (M := P n) (on (P n) invariant) (0 : ℝ) = Submodule.span ℝ {one n} ∧
        finrank ℝ (eigenspace (M := P n) (on (P n) invariant) (0 : ℝ)) = 1 ∧
        (1 ≤ n → ∀ (ι : Type*) (b : Basis ι ℝ (P n)),
          ¬∀ i, ∃ μ, HasEigenvector (on (P n) invariant) μ (b i))) ∧
    -- No number at all
    (D sine = cosine ∧ D cosine = -sine ∧ finrank ℝ Plane = 2 ∧ (∀ f ∈ Plane, D (D f) = -f) ∧
      ∃ invariant : ∀ f ∈ Plane, D f ∈ Plane, ∀ μ, ¬HasEigenvalue (M := Plane) (on Plane invariant) μ) := by
  have vector (μ : ℝ) : D.HasEigenvector μ (expo μ) :=
    ⟨mem_eigenspace_iff.mpr (D_expo μ), expo_ne_zero μ⟩
  refine ⟨⟨fun μ => ⟨D_expo μ, hasEigenvalue_of_hasEigenvector (vector μ), eigenspace_D μ, ?_⟩, ?_⟩,
    fun n => ⟨fun f => mem_P, finrank_P n, P_invariant n, fun μ => ⟨fun h => ?_, ?_⟩, eigenspace_P n, ?_,
      fun hn ι b => no_basis hn b⟩,
    D_sine, D_cosine, finrank_plane, twice, plane_invariant, no_eigenvalue⟩
  · rw [eigenspace_D]; exact finrank_span_singleton (expo_ne_zero μ)
  · exact fun m μ hμ => eigenvectors_linearIndependent' D μ hμ _ fun i => vector (μ i)
  · obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    exact (eigen_P hf).1
  · rintro rfl
    exact hasEigenvalue_of_hasEigenvector (eigenvector_one n)
  · rw [eigenspace_P]; exact finrank_span_singleton (V := P n) (one_ne_zero' n)

end Arche.Lessons.First.L2Invariant.Derivative
