import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThreeHeights

/-!
Certificates for the drills of `library/drills/dev.lin.dual.basis.three-heights.yaml`.

The dual vectors of a basis `b` are Mathlib's `b.coord i`: the linear functional that sends each vector
to its coordinate at `b i`. A combination of dual vectors, of finitely many as always, is an element of
the span of the family `b.coord`.
-/

open Polynomial Submodule

section General

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `b.coord j` is the dual vector `b_j^*` of the text: the only linear functional with the value `1` at
`b j` and `0` at the other basis vectors. -/
theorem coord_iff [DecidableEq ι] (b : Module.Basis ι K V) (j : ι) (f : V →ₗ[K] K) :
    f = b.coord j ↔ f (b j) = 1 ∧ ∀ i, i ≠ j → f (b i) = 0 := by
  constructor
  · rintro rfl
    exact ⟨by simp, fun i hi => by simp [hi]⟩
  · rintro ⟨h1, h0⟩
    refine b.ext fun i => ?_
    by_cases h : i = j
    · subst h; simp [h1]
    · simp [h0 i h, h]

/-- A combination of dual vectors has a value other than `0` at finitely many basis vectors only. -/
theorem finite_of_mem_span (b : Module.Basis ι K V) {f : V →ₗ[K] K}
    (hf : f ∈ span K (Set.range b.coord)) : {i | f (b i) ≠ 0}.Finite := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine (Set.finite_singleton j).subset fun i hi => ?_
    by_contra h
    exact hi (((coord_iff b j _).1 rfl).2 i h)
  | zero => simp
  | add x y _ _ hx hy =>
    refine (hx.union hy).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  | smul a x _ hx =>
    refine hx.subset fun i hi h => hi (by simp [h])

end General

/-! ### Is it a measurement? -/

/-- The space of the polynomials of degree at most `2` with real coefficients. -/
noncomputable abbrev P : Submodule ℝ ℝ[X] := degreeLE ℝ 2

/-- The greatest height of `p` between `0` and `1`. That it is attained is part of
`which_are_linear`. -/
noncomputable def greatest (p : ℝ[X]) : ℝ := sSup ((fun x => p.eval x) '' Set.Icc 0 1)

/-- The number `greatest p` is a height of `p` between `0` and `1`, and no height there is larger. -/
theorem greatest_isGreatest (p : ℝ[X]) :
    IsGreatest ((fun x => p.eval x) '' Set.Icc 0 1) (greatest p) :=
  (isCompact_Icc.image p.continuous).isGreatest_sSup (by simp)

/-- `1`, `x` and `1 - x` are in `P`. -/
theorem mem_P : (1 : ℝ[X]) ∈ P ∧ (X : ℝ[X]) ∈ P ∧ (1 - X : ℝ[X]) ∈ P := by
  have h1 : (1 : ℝ[X]) ∈ P := mem_degreeLE.2 (degree_one_le.trans (by norm_num))
  have hX : (X : ℝ[X]) ∈ P := mem_degreeLE.2 (degree_X_le.trans (by norm_num))
  exact ⟨h1, hX, sub_mem h1 hX⟩

/-- Drill `dev.lin.dual.basis.three-heights/which-are-linear`. On the space `P` of the real polynomials
of degree at most `2` the height at `3`, the slope at `1` and the area from `0` to `1` are linear, and
`p(0) + 1`, `p(0) p(1)` and the greatest height between `0` and `1` are not. The reasons of the
explanation follow: `p(0) + 1` is `1` for `p = 0`, and a linear map sends `0` to `0`; the product becomes
four times as large if `p` is doubled, and it is not always `0`; the greatest height exists, and it is `1`
for `x`, for `1 - x` and for their sum, which is the polynomial `1`. -/
theorem which_are_linear :
    (IsLinearMap ℝ (fun p : P => (p : ℝ[X]).eval 3) ∧
      ¬ IsLinearMap ℝ (fun p : P => (p : ℝ[X]).eval 0 + 1) ∧
      IsLinearMap ℝ (fun p : P => deriv (fun x => (p : ℝ[X]).eval x) 1) ∧
      ¬ IsLinearMap ℝ (fun p : P => (p : ℝ[X]).eval 0 * (p : ℝ[X]).eval 1) ∧
      IsLinearMap ℝ (fun p : P => ∫ x in (0 : ℝ)..1, (p : ℝ[X]).eval x) ∧
      ¬ IsLinearMap ℝ (fun p : P => greatest p)) ∧
    ((0 : ℝ[X]).eval 0 + 1 = 1 ∧ ∀ F : P → ℝ, IsLinearMap ℝ F → F 0 = 0) ∧
    ((∀ p : ℝ[X], ((2 : ℝ) • p).eval 0 * ((2 : ℝ) • p).eval 1 = 4 * (p.eval 0 * p.eval 1)) ∧
      ∃ p ∈ P, p.eval 0 * p.eval 1 ≠ 0) ∧
    (∀ p : ℝ[X], IsGreatest ((fun x => p.eval x) '' Set.Icc 0 1) (greatest p)) ∧
    ((X : ℝ[X]) ∈ P ∧ (1 - X : ℝ[X]) ∈ P ∧ greatest X = 1 ∧ greatest (1 - X) = 1 ∧
      greatest (X + (1 - X)) = 1) := by
  obtain ⟨m1, mX, mY⟩ := mem_P
  have g1 : greatest X = 1 := (greatest_isGreatest X).unique
    ⟨⟨1, by simp, by simp⟩, by rintro _ ⟨x, hx, rfl⟩; simpa using hx.2⟩
  have g2 : greatest (1 - X) = 1 := (greatest_isGreatest (1 - X)).unique
    ⟨⟨0, by simp, by simp⟩, by rintro _ ⟨x, hx, rfl⟩; simpa using hx.1⟩
  have g3 : greatest (X + (1 - X)) = 1 := (greatest_isGreatest _).unique
    ⟨⟨0, by simp, by simp⟩, by rintro _ ⟨x, hx, rfl⟩; simp⟩
  refine ⟨⟨⟨by simp, by simp⟩, fun h => ?_, ⟨fun p q => ?_, fun a p => ?_⟩, fun h => ?_,
    ⟨fun p q => ?_, fun a p => ?_⟩, fun h => ?_⟩, ⟨by simp, fun F h => h.map_zero⟩,
    ⟨fun p => ?_, 1, m1, by simp⟩, greatest_isGreatest, mX, mY, g1, g2, g3⟩
  · simpa using h.map_zero
  · simp only [Polynomial.deriv, Submodule.coe_add, derivative_add]
    exact eval_add
  · simp [Polynomial.deriv]
  · have := h.map_smul 2 ⟨1, m1⟩
    norm_num at this
  · simp only [Submodule.coe_add, eval_add]
    exact intervalIntegral.integral_add ((p : ℝ[X]).continuous.intervalIntegrable _ _)
      ((q : ℝ[X]).continuous.intervalIntegrable _ _)
  · simp
  · have := h.map_add ⟨X, mX⟩ ⟨1 - X, mY⟩
    simp only [Submodule.coe_add, g1, g2, g3] at this
    norm_num at this
  · simp only [eval_smul, smul_eq_mul]; ring

/-! ### Weights and coordinates -/

/-- Drill `dev.lin.dual.basis.three-heights/weights-of-a-functional`. The vectors `(1, 1)` and `(1, -1)`
are a basis `b` of the plane over the rational numbers. For this basis `3x + y = w₁ b₁^* + w₂ b₂^*` holds
exactly for `w₁ = 4` and `w₂ = 2`, and `b₁^*(5, 1) = 3`. The weights are the values at the basis vectors,
for every functional, and `(5, 1) = 3 (1, 1) + 2 (1, -1)`. -/
theorem weights_of_a_functional :
    (∃ b : Module.Basis (Fin 2) ℚ (ℚ × ℚ), b 0 = (1, 1) ∧ b 1 = (1, -1)) ∧
    ∀ b : Module.Basis (Fin 2) ℚ (ℚ × ℚ), b 0 = (1, 1) → b 1 = (1, -1) →
      ∀ f : ℚ × ℚ →ₗ[ℚ] ℚ, (∀ x y, f (x, y) = 3 * x + y) →
        (∀ w₁ w₂ : ℚ, f = w₁ • b.coord 0 + w₂ • b.coord 1 ↔ w₁ = 4 ∧ w₂ = 2) ∧
        b.coord 0 (5, 1) = 3 ∧
        (f (1, 1) = 4 ∧ f (1, -1) = 2) ∧
        (∀ (g : ℚ × ℚ →ₗ[ℚ] ℚ) (w₁ w₂ : ℚ),
          g = w₁ • b.coord 0 + w₂ • b.coord 1 ↔ w₁ = g (1, 1) ∧ w₂ = g (1, -1)) ∧
        ((5, 1) : ℚ × ℚ) = (3 : ℚ) • (1, 1) + (2 : ℚ) • (1, -1) := by
  constructor
  · have hli : LinearIndependent ℚ ![((1, 1) : ℚ × ℚ), (1, -1)] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul] at h
      constructor <;> linarith [h.1, h.2]
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), by simp, by simp⟩
  · intro b h0 h1 f hf
    have key : ∀ (g : ℚ × ℚ →ₗ[ℚ] ℚ) (w₁ w₂ : ℚ),
        g = w₁ • b.coord 0 + w₂ • b.coord 1 ↔ w₁ = g (1, 1) ∧ w₂ = g (1, -1) := by
      intro g w₁ w₂
      rw [← h0, ← h1]
      constructor
      · rintro rfl
        simp
      · rintro ⟨rfl, rfl⟩
        refine b.ext fun i => ?_
        fin_cases i <;> simp
    have e : ((5, 1) : ℚ × ℚ) = (3 : ℚ) • (1, 1) + (2 : ℚ) • (1, -1) := by ext <;> norm_num
    have f1 : f (1, 1) = 4 := by rw [hf]; norm_num
    have f2 : f (1, -1) = 2 := by rw [hf]; norm_num
    refine ⟨fun w₁ w₂ => by rw [key, f1, f2], ?_, ⟨f1, f2⟩, key, e⟩
    rw [e, ← h0, ← h1]
    simp

/-! ### Weights for samples -/

/-- Drill `dev.lin.dual.basis.three-heights/height-at-zero`. The rule `p(0) = w₁ p(1) + w₂ p(2)` holds for
all rational polynomials of degree at most `1` exactly for `w₁ = 2` and `w₂ = -1`. Testing with `1` and
with `x` gives the two equations, and they have this one solution. The last part is the picture: from `1`
back to `0` a line changes by the same step as from `2` back to `1`. -/
theorem height_at_zero :
    (∀ w₁ w₂ : ℚ, (∀ p : ℚ[X], p.degree ≤ 1 → p.eval 0 = w₁ * p.eval 1 + w₂ * p.eval 2) ↔
      w₁ = 2 ∧ w₂ = -1) ∧
    (∀ w₁ w₂ : ℚ, ((1 : ℚ[X]).eval 0 = w₁ * (1 : ℚ[X]).eval 1 + w₂ * (1 : ℚ[X]).eval 2 ↔
      w₁ + w₂ = 1) ∧
      ((X : ℚ[X]).eval 0 = w₁ * (X : ℚ[X]).eval 1 + w₂ * (X : ℚ[X]).eval 2 ↔ w₁ + 2 * w₂ = 0)) ∧
    (∀ w₁ w₂ : ℚ, w₁ + w₂ = 1 ∧ w₁ + 2 * w₂ = 0 ↔ w₁ = 2 ∧ w₂ = -1) ∧
    (∀ p : ℚ[X], p.degree ≤ 1 → p.eval 1 - p.eval 0 = p.eval 2 - p.eval 1) := by
  have h2 : ∀ w₁ w₂ : ℚ, ((1 : ℚ[X]).eval 0 = w₁ * (1 : ℚ[X]).eval 1 + w₂ * (1 : ℚ[X]).eval 2 ↔
      w₁ + w₂ = 1) ∧
      ((X : ℚ[X]).eval 0 = w₁ * (X : ℚ[X]).eval 1 + w₂ * (X : ℚ[X]).eval 2 ↔
        w₁ + 2 * w₂ = 0) := by
    intro w₁ w₂
    simp only [eval_one, eval_X]
    constructor <;> constructor <;> intro h <;> linarith
  have h3 : ∀ w₁ w₂ : ℚ, w₁ + w₂ = 1 ∧ w₁ + 2 * w₂ = 0 ↔ w₁ = 2 ∧ w₂ = -1 := by
    intro w₁ w₂
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h4 : ∀ p : ℚ[X], p.degree ≤ 1 → p.eval 1 - p.eval 0 = p.eval 2 - p.eval 1 := by
    intro p hp
    rw [eq_X_add_C_of_degree_le_one hp]
    simp
    ring
  refine ⟨fun w₁ w₂ => ⟨fun h => (h3 w₁ w₂).1 ⟨(h2 w₁ w₂).1.1 (h 1 ?_), (h2 w₁ w₂).2.1 (h X ?_)⟩, ?_⟩,
    h2, h3, h4⟩
  · exact degree_one_le.trans (by norm_num)
  · exact degree_X_le
  · rintro ⟨rfl, rfl⟩ p hp
    linarith [h4 p hp]

/-- The height at `a`, as a linear functional on `P`. -/
noncomputable def height (a : ℝ) : P →ₗ[ℝ] ℝ := (leval a).comp P.subtype

/-- Drill `dev.lin.dual.basis.three-heights/four-samples`. The heights at `0`, `1`, `2` and `3` are not
independent as functionals on `P`. The space `P` and its dual space have the dimension `3`, any four
vectors of the dual space are dependent, and `p(3) = 3p(2) - 3p(1) + p(0)` for all `p` in `P`. -/
theorem four_samples :
    ¬ LinearIndependent ℝ ![height 0, height 1, height 2, height 3] ∧
    (∀ (a : ℝ) (p : P), height a p = (p : ℝ[X]).eval a) ∧
    Module.finrank ℝ P = 3 ∧ Module.finrank ℝ (P →ₗ[ℝ] ℝ) = 3 ∧
    (∀ v : Fin 4 → (P →ₗ[ℝ] ℝ), ¬ LinearIndependent ℝ v) ∧
    (∀ p ∈ P, p.eval 3 = 3 * p.eval 2 - 3 * p.eval 1 + p.eval 0) := by
  have e : P = degreeLT ℝ 3 := degreeLT_succ_eq_degreeLE.symm
  have : Module.Finite ℝ P := by
    rw [e]; exact Module.Finite.equiv (degreeLTEquiv ℝ 3).symm
  have d : Module.finrank ℝ P = 3 := by
    rw [e, (degreeLTEquiv ℝ 3).finrank_eq]; simp
  have d' : Module.finrank ℝ (P →ₗ[ℝ] ℝ) = 3 := (Subspace.dual_finrank_eq).trans d
  have h4 : ∀ v : Fin 4 → (P →ₗ[ℝ] ℝ), ¬ LinearIndependent ℝ v := by
    intro v hv
    have := hv.fintype_card_le_finrank
    rw [d', Fintype.card_fin] at this
    omega
  refine ⟨h4 _, fun a p => rfl, d, d', h4, fun p hp => ?_⟩
  rw [eq_quadratic_of_degree_le_two (mem_degreeLE.1 hp)]
  simp
  ring

/-! ### Change one vector -/

section Change

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Drill `dev.lin.dual.basis.three-heights/one-vector-changes`, for every vector space over every field.
If `b₂` is replaced by `b₁ + b₂ + b₃`, there is again a basis, and exactly the first and the third dual
vector change (the indices `0` and `2` here). The equation of the explanation and the new coordinates
`x - y`, `y`, `z - y` are proved too. -/
theorem one_vector_changes (b : Module.Basis (Fin 3) K V) :
    (∃ b' : Module.Basis (Fin 3) K V, b' 0 = b 0 ∧ b' 1 = b 0 + b 1 + b 2 ∧ b' 2 = b 2) ∧
    ∀ b' : Module.Basis (Fin 3) K V, b' 0 = b 0 → b' 1 = b 0 + b 1 + b 2 → b' 2 = b 2 →
      {i | b'.coord i ≠ b.coord i} = {0, 2} ∧
      ∀ x y z : K,
        x • b 0 + y • b 1 + z • b 2 =
          (x - y) • b 0 + y • (b 0 + b 1 + b 2) + (z - y) • b 2 ∧
        b'.coord 0 (x • b 0 + y • b 1 + z • b 2) = x - y ∧
        b'.coord 1 (x • b 0 + y • b 1 + z • b 2) = y ∧
        b'.coord 2 (x • b 0 + y • b 1 + z • b 2) = z - y := by
  constructor
  · have hli : LinearIndependent K ![b 0, b 0 + b 1 + b 2, b 2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h := fun i => congrArg (b.coord i) hg
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [Fin.sum_univ_three] at h0 h1 h2
      intro i
      fin_cases i <;> simp_all
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli
      (Module.finrank_eq_card_basis b).symm, by simp, by simp, by simp⟩
  · intro b' h0 h1 h2
    have e : ∀ x y z : K, x • b 0 + y • b 1 + z • b 2 =
        (x - y) • b 0 + y • (b 0 + b 1 + b 2) + (z - y) • b 2 := by
      intro x y z; module
    have c : ∀ x y z : K, b'.coord 0 (x • b 0 + y • b 1 + z • b 2) = x - y ∧
        b'.coord 1 (x • b 0 + y • b 1 + z • b 2) = y ∧
        b'.coord 2 (x • b 0 + y • b 1 + z • b 2) = z - y := by
      intro x y z
      rw [e, ← h1, ← h0, ← h2]
      refine ⟨?_, ?_, ?_⟩ <;> simp
    refine ⟨?_, fun x y z => ⟨e x y z, c x y z⟩⟩
    have n0 : b'.coord 0 ≠ b.coord 0 := by
      intro h
      have := (c 0 1 0).1
      rw [h] at this
      simp at this
    have n2 : b'.coord 2 ≠ b.coord 2 := by
      intro h
      have := (c 0 1 0).2.2
      rw [h] at this
      simp at this
    have s1 : b'.coord 1 = b.coord 1 := by
      refine b.ext fun i => ?_
      have c0 := (c 1 0 0).2.1
      have c1 := (c 0 1 0).2.1
      have c2 := (c 0 0 1).2.1
      simp only [one_smul, zero_smul, add_zero, zero_add] at c0 c1 c2
      fin_cases i
      · simpa using c0
      · simpa using c1
      · simpa using c2
    ext i
    fin_cases i <;> simp [n0, n2, s1]

/-- Drill `dev.lin.dual.basis.three-heights/half-as-large`, for every real vector space with a basis of
two vectors. If `b₁` is replaced by `2b₁`, there is again a basis; the first dual vector is halved and the
second stays, and none of the other three options is true. The equation of the explanation is proved
too. -/
theorem half_as_large {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin 2) ℝ V) :
    (∃ b' : Module.Basis (Fin 2) ℝ V, b' 0 = (2 : ℝ) • b 0 ∧ b' 1 = b 1) ∧
    ∀ b' : Module.Basis (Fin 2) ℝ V, b' 0 = (2 : ℝ) • b 0 → b' 1 = b 1 →
      (¬ (b'.coord 0 = (2 : ℝ) • b.coord 0 ∧ b'.coord 1 = b.coord 1) ∧
        (b'.coord 0 = (1 / 2 : ℝ) • b.coord 0 ∧ b'.coord 1 = b.coord 1) ∧
        ¬ (b'.coord 0 = b.coord 0 ∧ b'.coord 1 = (1 / 2 : ℝ) • b.coord 1) ∧
        ¬ (b'.coord 0 = b.coord 0 ∧ b'.coord 1 = b.coord 1)) ∧
      ∀ x y : ℝ, x • b 0 + y • b 1 = (x / 2) • ((2 : ℝ) • b 0) + y • b 1 := by
  constructor
  · have hli : LinearIndependent ℝ ![(2 : ℝ) • b 0, b 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t hg
      have h0 := congrArg (b.coord 0) hg
      have h1 := congrArg (b.coord 1) hg
      simp at h0 h1
      exact ⟨h0, h1⟩
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli
      (Module.finrank_eq_card_basis b).symm, by simp, by simp⟩
  · intro b' h0 h1
    have a0 : b 0 = (1 / 2 : ℝ) • b' 0 := by rw [h0]; module
    have c0 : b'.coord 0 = (1 / 2 : ℝ) • b.coord 0 := by
      refine b.ext fun i => ?_
      fin_cases i
      · change b'.coord 0 (b 0) = _
        rw [a0]; simp
      · change b'.coord 0 (b 1) = _
        conv_lhs => rw [← h1]
        simp
    have c1 : b'.coord 1 = b.coord 1 := by
      refine b.ext fun i => ?_
      fin_cases i
      · change b'.coord 1 (b 0) = b.coord 1 (b 0)
        conv_lhs => rw [a0]
        simp
      · change b'.coord 1 (b 1) = b.coord 1 (b 1)
        conv_lhs => rw [← h1]
        simp
    have v : b'.coord 0 (b 0) = 1 / 2 := by rw [c0]; simp
    refine ⟨⟨fun h => ?_, ⟨c0, c1⟩, fun h => ?_, fun h => ?_⟩, fun x y => by module⟩ <;>
    · rw [h.1] at v
      norm_num at v

end Change

/-! ### Finitely many, or all? -/

/-- Drill `dev.lin.dual.basis.three-heights/in-the-span`. On the space of all polynomials with rational
coefficients, with the basis `1, x, x², …`, the height at `0`, the slope at `0` and the coefficient of `x²`
plus that of `x⁵` are combinations of dual vectors, and the heights at `1` and at `1/2` are not. The
reasons follow: the first is the dual vector of `1`, the second that of `x`, the fourth is a sum of two dual
vectors; the heights at `1` and at `1/2` are not `0` at any power of `x`; and each combination of dual
vectors is `0` at all but finitely many powers. -/
theorem in_the_span :
    let b := basisMonomials ℚ
    let S := span ℚ (Set.range b.coord)
    (∀ n, b n = X ^ n) ∧ (∀ n p, b.coord n p = p.coeff n) ∧
    (leval 0 ∈ S ∧ (leval 0).comp derivative ∈ S ∧ leval 1 ∉ S ∧ lcoeff ℚ 2 + lcoeff ℚ 5 ∈ S ∧
      leval (1 / 2) ∉ S) ∧
    (leval 0 = b.coord 0 ∧ (leval 0).comp derivative = b.coord 1 ∧
      lcoeff ℚ 2 + lcoeff ℚ 5 = b.coord 2 + b.coord 5) ∧
    (∀ n : ℕ, (X ^ n : ℚ[X]).eval 1 ≠ 0 ∧ (X ^ n : ℚ[X]).eval (1 / 2) ≠ 0) ∧
    (∀ f ∈ S, {n : ℕ | f (X ^ n) ≠ 0}.Finite) := by
  intro b S
  have hb : ∀ n, b n = X ^ n := fun n => by simp [b, X_pow_eq_monomial]
  have hc : ∀ n p, b.coord n p = p.coeff n := fun n p => rfl
  have e0 : leval 0 = b.coord 0 := by
    refine LinearMap.ext fun p => ?_
    rw [hc]
    exact (coeff_zero_eq_eval_zero p).symm
  have e1 : (leval 0).comp derivative = b.coord 1 := by
    refine LinearMap.ext fun p => ?_
    rw [hc]
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  have e2 : lcoeff ℚ 2 + lcoeff ℚ 5 = b.coord 2 + b.coord 5 := rfl
  have hv : ∀ n : ℕ, (X ^ n : ℚ[X]).eval 1 ≠ 0 ∧ (X ^ n : ℚ[X]).eval (1 / 2) ≠ 0 :=
    fun n => ⟨by simp, by simp⟩
  have hf : ∀ f ∈ S, {n : ℕ | f (X ^ n) ≠ 0}.Finite := by
    intro f h
    simpa only [hb] using finite_of_mem_span b h
  have m : ∀ n, b.coord n ∈ S := fun n => subset_span ⟨n, rfl⟩
  refine ⟨hb, hc, ⟨e0 ▸ m 0, e1 ▸ m 1, fun h => ?_, e2 ▸ add_mem (m 2) (m 5), fun h => ?_⟩,
    ⟨e0, e1, e2⟩, hv, hf⟩
  · exact Set.infinite_univ ((hf _ h).subset fun n _ => (hv n).1)
  · exact Set.infinite_univ ((hf _ h).subset fun n _ => (hv n).2)

/-- Drill `dev.lin.dual.basis.three-heights/enough-to-know-a-vector`, for every vector space over every
field with an infinite basis. Two vectors at which all dual vectors have the same values are equal. The
explanation is proved too: only finitely many of the numbers `b_i^*(v)` are not `0`, the vector `v` is the
sum of the `b_i^*(v) b_i`, and the dual vectors do not span the dual space. -/
theorem enough_to_know_a_vector {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Infinite ι]
    (b : Module.Basis ι K V) :
    (∀ v w : V, (∀ i, b.coord i v = b.coord i w) → v = w) ∧
    (∀ v : V, {i | b.coord i v ≠ 0}.Finite ∧ v = ∑ᶠ i, b.coord i v • b i) ∧
    span K (Set.range b.coord) ≠ ⊤ := by
  refine ⟨fun v w h => b.ext_elem h, fun v => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact (b.repr v).support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.2 hi
  · have hs : (Function.support fun i => b.coord i v • b i) ⊆ (b.repr v).support := by
      intro i hi
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hi (by simp [h0])
    rw [finsum_eq_sum_of_support_subset _ hs]
    exact (b.linearCombination_repr v).symm
  · have hf := finite_of_mem_span b (f := b.constr K fun _ => (1 : K)) (h ▸ mem_top)
    simp only [b.constr_basis] at hf
    exact Set.infinite_univ (hf.subset fun i _ => one_ne_zero)

end Arche.Drills.Items.ThreeHeights
