import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim3

open Polynomial Module

/-!
Certificate for the claim `m3` of `dev.lin.invariant.blocks.deck-of-cards`, stated in the section
"A whole ladder of kept spaces". `degreeLE ℝ k` is the space of the real polynomials of degree at
most `k`, and `deriv f` is the derivative of a function `f : ℝ → ℝ`.
-/

/-- The derivative keeps the space of the polynomials of degree at most `k`. -/
theorem derivative_mem (k : ℕ) : ∀ p ∈ degreeLE ℝ k, (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) p ∈
    degreeLE ℝ k := by
  intro p hp
  rw [mem_degreeLE] at hp ⊢
  exact (degree_derivative_le).trans hp

/-- The polynomials `1, x, x^2, x^3` as elements of `P_3`. -/
noncomputable def powers (i : Fin 4) : degreeLE ℝ (3 : ℕ) :=
  ⟨X ^ (i : ℕ), mem_degreeLE.2 ((degree_X_pow_le _).trans (by exact_mod_cast (by omega)))⟩

theorem linearIndependent_powers : LinearIndependent ℝ powers := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun p : degreeLE ℝ (3 : ℕ) => (p : ℝ[X]).coeff i) hg
  simpa [powers, coeff_X_pow, Fin.val_inj] using h

theorem span_powers : ⊤ ≤ Submodule.span ℝ (Set.range powers) := by
  intro p _
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i => (p : ℝ[X]).coeff i, Subtype.ext ?_⟩
  have hp : (p : ℝ[X]).natDegree < 4 :=
    Nat.lt_succ_of_le (natDegree_le_of_degree_le (mem_degreeLE.1 p.2))
  conv_rhs => rw [(p : ℝ[X]).as_sum_range' 4 hp]
  simp [powers, Fin.sum_univ_four, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul]

/-- The basis `1, x, x^2, x^3` of `P_3`. -/
noncomputable def powerBasis : Basis (Fin 4) ℝ (degreeLE ℝ (3 : ℕ)) :=
  Basis.mk linearIndependent_powers span_powers

/-- The multiples of the function `e^(cx)`. -/
noncomputable def expLine (c : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun x => Real.exp (c * x)}

/-- The span of `sin` and `cos`. -/
noncomputable def wavePlane : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {Real.sin, Real.cos}

theorem hasDerivAt_wave (a b x : ℝ) :
    HasDerivAt (a • Real.sin + b • Real.cos) ((a • Real.cos + b • -Real.sin) x) x := by
  simpa using ((Real.hasDerivAt_sin x).const_smul a).add ((Real.hasDerivAt_cos x).const_smul b)

theorem deriv_wave (a b : ℝ) :
    deriv (a • Real.sin + b • Real.cos) = (-b) • Real.sin + a • Real.cos := by
  funext x
  rw [(hasDerivAt_wave a b x).deriv]
  simp
  ring

theorem wavePlane_keeps : ∀ f ∈ wavePlane, Differentiable ℝ f ∧ deriv f ∈ wavePlane := by
  intro f hf
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hf
  refine ⟨fun x => (hasDerivAt_wave a b x).differentiableAt, ?_⟩
  rw [deriv_wave]
  exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩

/-- The derivative as an operator on the span of `sin` and `cos`. -/
noncomputable def waveD : wavePlane →ₗ[ℝ] wavePlane where
  toFun f := ⟨deriv f, (wavePlane_keeps f f.2).2⟩
  map_add' f g := Subtype.ext <| funext fun x =>
    deriv_add ((wavePlane_keeps f f.2).1 x) ((wavePlane_keeps g g.2).1 x)
  map_smul' c f := Subtype.ext <| funext fun x =>
    deriv_const_smul c ((wavePlane_keeps f f.2).1 x)

/-- `sin` and `cos` as elements of their span. -/
noncomputable def waves : Fin 2 → wavePlane :=
  ![⟨Real.sin, Submodule.subset_span (by simp)⟩, ⟨Real.cos, Submodule.subset_span (by simp)⟩]

theorem linearIndependent_waves : LinearIndependent ℝ waves := by
  rw [waves, LinearIndependent.pair_iff]
  intro s t h
  have h' : s • Real.sin + t • Real.cos = 0 := congrArg Subtype.val h
  have h0 := congrFun h' 0
  have h1 := congrFun (congrArg deriv h') 0
  rw [deriv_wave, show (0 : ℝ → ℝ) = fun _ => 0 from rfl, deriv_const] at h1
  simp at h0 h1
  exact ⟨h1, h0⟩

theorem span_waves : ⊤ ≤ Submodule.span ℝ (Set.range waves) := by
  intro f _
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 f.2
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨![a, b], Subtype.ext (by simpa [waves, Fin.sum_univ_two] using h)⟩

/-- The basis `sin, cos` of their span. -/
noncomputable def waveBasis : Basis (Fin 2) ℝ wavePlane :=
  Basis.mk linearIndependent_waves span_waves

/-- The claim `m3`. -/
theorem certificate :
    -- the formal derivative of a polynomial is the derivative of its function
    (∀ (p : ℝ[X]) (x : ℝ), deriv (fun y => p.eval y) x = (derivative p).eval x) ∧
    -- the derivative keeps `P_k` for every `k`
    (∀ k : ℕ, ∀ p ∈ degreeLE ℝ k, derivative p ∈ degreeLE ℝ k) ∧
    -- its matrix on `P_3` in the basis `1, x, x^2, x^3`
    (∀ i : Fin 4, (powerBasis i : ℝ[X]) = X ^ (i : ℕ)) ∧
    LinearMap.toMatrix powerBasis powerBasis (derivative.restrict (derivative_mem 3)) =
      !![0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3; 0, 0, 0, 0] ∧
    -- the multiples of `e^(cx)` are kept, and multiplied by `c`
    (∀ c : ℝ, ∀ f ∈ expLine c, Differentiable ℝ f ∧ deriv f ∈ expLine c ∧ deriv f = c • f) ∧
    -- the span of `sin` and `cos` is kept, and the matrix in the basis `sin, cos`
    (∀ f ∈ wavePlane, Differentiable ℝ f ∧ deriv f ∈ wavePlane) ∧
    ((waveBasis 0 : ℝ → ℝ) = Real.sin ∧ (waveBasis 1 : ℝ → ℝ) = Real.cos) ∧
    (∀ f : wavePlane, (waveD f : ℝ → ℝ) = deriv f) ∧
    LinearMap.toMatrix waveBasis waveBasis waveD = !![0, -1; 1, 0] := by
  refine ⟨fun p x => p.deriv, derivative_mem, fun i => by simp [powerBasis, powers], ?_,
    fun c f hf => ?_, wavePlane_keeps, by simp [waveBasis, waves], fun _ => rfl, ?_⟩
  · have h : ∀ j : Fin 4, derivative.restrict (derivative_mem 3) (powerBasis j) =
        ∑ i, (!![0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j •
          powerBasis i := by
      intro j
      refine Subtype.ext ?_
      fin_cases j <;> simp [powerBasis, powers, Fin.sum_univ_four, smul_eq_C_mul] <;>
        simp only [map_ofNat] <;> norm_num
    ext i j
    rw [LinearMap.toMatrix_apply, h, Basis.repr_sum_self]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have hd : ∀ x, HasDerivAt (a • fun y => Real.exp (c * y))
        ((c • a • fun y => Real.exp (c * y)) x) x := fun x => by
      have h1 := (((hasDerivAt_id x).const_mul c).exp).const_smul a
      have h2 : (c • a • fun y => Real.exp (c * y)) x = a • (Real.exp (c * id x) * (c * 1)) := by
        change c * (a * Real.exp (c * x)) = a * (Real.exp (c * x) * (c * 1))
        ring
      rw [h2]
      exact h1
    have he : deriv (a • fun y => Real.exp (c * y)) = c • a • fun y => Real.exp (c * y) :=
      funext fun x => (hd x).deriv
    exact ⟨fun x => (hd x).differentiableAt, he ▸ Submodule.smul_mem _ c hf, he⟩
  · have h : ∀ j : Fin 2, waveD (waveBasis j) =
        ∑ i, (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j • waveBasis i := by
      intro j
      refine Subtype.ext ?_
      fin_cases j
      · simp [waveD, waveBasis, waves, Fin.sum_univ_two]
      · simp [waveD, waveBasis, waves, Fin.sum_univ_two]
        rfl
    ext i j
    rw [LinearMap.toMatrix_apply, h, Basis.repr_sum_self]

end Arche.Developments.DeckOfCards.Claim3
