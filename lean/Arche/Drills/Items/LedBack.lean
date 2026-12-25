import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.LedBack

/-!
### In and out of a linear map

Certificates for the drills of `library/drills/dev.lin.tensors.maps.in-and-out.yaml`. A linear map `v ↦ f(v)w` is
`f.smulRight w`, and the trace of an operator is `LinearMap.trace`, which is the sum of the diagonal
in every basis.
-/

section Tensors

open Module

namespace Tensors

/-- The linear function `(x, y) ↦ 2x - y`. -/
noncomputable def f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := 2 • LinearMap.proj 0 - LinearMap.proj 1

/-- The linear map `v ↦ f(v)w` with `w = (1, 3)`. -/
noncomputable def g : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := f.smulRight ![1, 3]

/-- `T` can be written as a finite sum `T(q) = f₁(q)w₁ + ⋯ + fᵣ(q)wᵣ` with linear functions `fₖ`. -/
def IsFiniteSum {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (T : V →ₗ[K] W) : Prop :=
  ∃ (r : ℕ) (f : Fin r → V →ₗ[K] K) (w : Fin r → W), ∀ v, T v = ∑ k, f k v • w k

/-- The finite sums are exactly the linear maps with an image of finite dimension. -/
theorem isFiniteSum_iff {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (T : V →ₗ[K] W) :
    IsFiniteSum T ↔ FiniteDimensional K (LinearMap.range T) := by
  constructor
  · rintro ⟨r, f, w, h⟩
    have : FiniteDimensional K (Submodule.span K (Set.range w)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range w)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span K (Set.range w)) ?_
    rintro _ ⟨v, rfl⟩
    rw [h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro _
    let b := finBasis K (LinearMap.range T)
    refine ⟨_, fun k => (b.coord k).comp T.rangeRestrict, fun k => b k, fun v => ?_⟩
    have h := congrArg Subtype.val (b.sum_repr (T.rangeRestrict v))
    rw [Submodule.coe_sum] at h
    exact h.symm

/-- A linear map from the polynomials onto the polynomials is not a finite sum. -/
theorem not_isFiniteSum {T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ} (h : Function.Surjective T) :
    ¬ IsFiniteSum T := by
  rw [isFiniteSum_iff, LinearMap.range_eq_top.2 h]
  intro _
  exact Polynomial.not_finite (R := ℝ) (Module.Finite.equiv Submodule.topEquiv)

/-- Every real polynomial is a derivative. -/
theorem derivative_surjective :
    Function.Surjective (Polynomial.derivative : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    congr 1
    push_cast
    field_simp

/-- The number `∫₀¹ q(t) dt`, as a linear function of the polynomial `q`. -/
noncomputable def integral : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun q := ∫ t in (0 : ℝ)..1, q.eval t
  map_add' p q := by
    simp only [Polynomial.eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)
  map_smul' c q := by simp

/-- The space of the real polynomials of degree at most `3`, that is, less than `4`. -/
abbrev Cubics : Type := Polynomial.degreeLT ℝ 4

/-- The value of a polynomial of degree at most `3` at the point `a`, as a linear function. -/
noncomputable def valueAt (a : ℝ) : Cubics →ₗ[ℝ] ℝ :=
  (Polynomial.leval a).comp (Polynomial.degreeLT ℝ 4).subtype

/-- The polynomial `x ^ k` for `k = 0, 1, 2, 3`. -/
noncomputable def power (k : Fin 4) : Cubics := Polynomial.degreeLT.basis ℝ 4 k

theorem coe_power (k : Fin 4) : (power k : Polynomial ℝ) = Polynomial.X ^ (k : ℕ) :=
  Polynomial.degreeLT.basis_val k

/-- The operator `q ↦ x q'` on the polynomials of degree at most `3`. -/
noncomputable def euler : Cubics →ₗ[ℝ] Cubics :=
  (((LinearMap.mulLeft ℝ (Polynomial.X : Polynomial ℝ)).comp Polynomial.derivative).comp
    (Polynomial.degreeLT ℝ 4).subtype).codRestrict (Polynomial.degreeLT ℝ 4) (by
      rintro ⟨q, hq⟩
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hq ⊢
      intro m hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hq _ hm])

theorem coe_euler (q : Cubics) :
    (euler q : Polynomial ℝ) = Polynomial.X * Polynomial.derivative (q : Polynomial ℝ) := rfl

theorem euler_power (k : Fin 4) : euler (power k) = (k : ℝ) • power k := by
  apply Subtype.ext
  rw [coe_euler, Submodule.coe_smul, coe_power, Polynomial.smul_eq_C_mul]
  obtain ⟨_ | n, hn⟩ := k
  · simp
  · simp only [Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    ring

/-- For a projection of real spaces of finite dimension the trace is the dimension of the image. -/
theorem trace_projection {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : V →ₗ[ℝ] V} (h : P ∘ₗ P = P) :
    LinearMap.trace ℝ V P = finrank ℝ (LinearMap.range P) := by
  refine LinearMap.IsProj.trace ⟨fun v => ⟨v, rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact LinearMap.congr_fun h v

/-- The space of the bilinear maps `U × V → W`: the functions of a pair that are linear in each
argument while the other is fixed. -/
def Bilinear (U V W : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] : Submodule ℝ (U × V → W) where
  carrier := {σ | (∀ v, IsLinearMap ℝ fun u => σ (u, v)) ∧ ∀ u, IsLinearMap ℝ fun v => σ (u, v)}
  zero_mem' := ⟨fun _ => ⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩⟩
  add_mem' {σ τ} hσ hτ := by
    refine ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_, fun c a => ?_⟩⟩
    · have h := (hσ.1 v).map_add a b
      have h' := (hτ.1 v).map_add a b
      simp only [Pi.add_apply] at *
      rw [h, h']; abel
    · have h := (hσ.1 v).map_smul c a
      have h' := (hτ.1 v).map_smul c a
      simp only [Pi.add_apply] at *
      rw [h, h', smul_add]
    · have h := (hσ.2 u).map_add a b
      have h' := (hτ.2 u).map_add a b
      simp only [Pi.add_apply] at *
      rw [h, h']; abel
    · have h := (hσ.2 u).map_smul c a
      have h' := (hτ.2 u).map_smul c a
      simp only [Pi.add_apply] at *
      rw [h, h', smul_add]
  smul_mem' r σ hσ := by
    refine ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_, fun c a => ?_⟩⟩
    · have h := (hσ.1 v).map_add a b
      simp only [Pi.smul_apply] at *
      rw [h, smul_add]
    · have h := (hσ.1 v).map_smul c a
      simp only [Pi.smul_apply] at *
      rw [h, smul_comm]
    · have h := (hσ.2 u).map_add a b
      simp only [Pi.smul_apply] at *
      rw [h, smul_add]
    · have h := (hσ.2 u).map_smul c a
      simp only [Pi.smul_apply] at *
      rw [h, smul_comm]

section Dimension

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- A bilinear map with its first argument filled in is a linear map of the second. This gives the
same space as the linear maps from `U` to the linear maps from `V` to `W`. -/
def fillIn : Bilinear U V W ≃ₗ[ℝ] (U →ₗ[ℝ] V →ₗ[ℝ] W) where
  toFun σ := LinearMap.mk₂ ℝ (fun u v => σ.1 (u, v)) (fun a b v => (σ.2.1 v).map_add a b)
    (fun c a v => (σ.2.1 v).map_smul c a) (fun u a b => (σ.2.2 u).map_add a b)
    (fun c u a => (σ.2.2 u).map_smul c a)
  invFun θ := ⟨fun p => θ p.1 p.2, fun v => ⟨by simp, by simp⟩, fun u => ⟨by simp, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The values on the pairs of basis vectors may be chosen freely, and they decide a bilinear map. -/
theorem existsUnique_bilinear {ι κ : Type*} (b : Basis ι ℝ U) (c : Basis κ ℝ V) (t : ι → κ → W) :
    ∃! σ : Bilinear U V W, ∀ i j, σ.1 (b i, c j) = t i j := by
  refine ⟨fillIn.symm (b.constr ℝ fun i => c.constr ℝ (t i)), fun i j => ?_, fun σ h => ?_⟩
  · change (b.constr ℝ fun i => c.constr ℝ (t i)) (b i) (c j) = t i j
    simp
  · rw [LinearEquiv.eq_symm_apply]
    refine b.ext fun i => c.ext fun j => ?_
    rw [Basis.constr_basis, Basis.constr_basis]
    exact h i j

end Dimension

end Tensors

open Tensors

/-- Drill `dev.lin.tensors.maps.in-and-out/matrix-of-one-product`. For `f(x, y) = 2x - y` and
`w = (1, 3)` the second row of the matrix of `v ↦ f(v)w` is `6, -3`. The first basis vector goes to
`2w = (2, 6)` and the second to `-w = (-1, -3)`, these are the columns, and the second row is `3` times
the row `2, -1` of `f`. -/
theorem matrix_of_one_product :
    (∀ x y : ℝ, f ![x, y] = 2 * x - y) ∧
    (∀ v, g v = f v • (![1, 3] : Fin 2 → ℝ)) ∧
    (LinearMap.toMatrix' g 1 0 = 6 ∧
      LinearMap.toMatrix' g 1 1 = -3) ∧
    g ![1, 0] = ![2, 6] ∧
    g ![0, 1] = ![-1, -3] ∧
    LinearMap.toMatrix' g = !![2, -1; 6, -3] ∧
    LinearMap.toMatrix' g 1 = (3 : ℝ) • ![f ![1, 0], f ![0, 1]] := by
  have hf : ∀ v, f v = 2 * v 0 - v 1 := fun v => by simp [f]
  have hg : ∀ v i, g v i = (2 * v 0 - v 1) * ![1, 3] i := fun v i => by
    rw [← hf]; rfl
  have m : LinearMap.toMatrix' g = !![2, -1; 6, -3] := by
    ext i j
    rw [LinearMap.toMatrix'_apply, hg]
    fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply]
  refine ⟨fun x y => by simp [hf], fun _ => rfl, ?_, ?_, ?_, m, ?_⟩
  · rw [m]; exact ⟨rfl, rfl⟩
  · ext i; rw [hg]; fin_cases i <;> norm_num
  · ext i; rw [hg]; fin_cases i <;> norm_num
  · rw [m]; ext i; fin_cases i <;> norm_num [hf]

/-- Drill `dev.lin.tensors.maps.in-and-out/which-are-finite-sums`. For every linear map `T` on the
space of all real polynomials: if `T(q) = q(0) + q(1)x`, or `T(q) = (∫₀¹ q)x²`, or `T(q)` is the part of
`q` of degree at most `2`, then `T` is a finite sum, and if `T(q) = q'` or `T(q) = q(-x)`, it is not. A
linear map of each of the five kinds exists. In general, over every field, the finite sums are the
maps with an image of finite dimension. The derivative and `q ↦ q(-x)` reach every polynomial. The
part of `q` of degree at most `2` is known from `q(0)`, `q'(0)` and `q''(0)`. -/
theorem which_are_finite_sums :
    (∀ T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ,
      ((∀ q, T q = Polynomial.C (q.eval 0) + Polynomial.C (q.eval 1) * Polynomial.X) →
        IsFiniteSum T) ∧
      ((∀ q, T q = Polynomial.derivative q) → ¬ IsFiniteSum T) ∧
      ((∀ q, T q = Polynomial.C (∫ t in (0 : ℝ)..1, q.eval t) * Polynomial.X ^ 2) →
        IsFiniteSum T) ∧
      ((∀ q, T q = q.comp (-Polynomial.X)) → ¬ IsFiniteSum T) ∧
      ((∀ q n, (T q).coeff n = if n ≤ 2 then q.coeff n else 0) → IsFiniteSum T)) ∧
    ((∃ T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ,
        ∀ q, T q = Polynomial.C (q.eval 0) + Polynomial.C (q.eval 1) * Polynomial.X) ∧
      (∃ T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ, ∀ q, T q = Polynomial.derivative q) ∧
      (∃ T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ,
        ∀ q, T q = Polynomial.C (∫ t in (0 : ℝ)..1, q.eval t) * Polynomial.X ^ 2) ∧
      (∃ T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ, ∀ q, T q = q.comp (-Polynomial.X)) ∧
      ∃ T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ,
        ∀ q n, (T q).coeff n = if n ≤ 2 then q.coeff n else 0) ∧
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (T : V →ₗ[K] W), IsFiniteSum T ↔ FiniteDimensional K (LinearMap.range T)) ∧
    (∀ p : Polynomial ℝ, ∃ q, Polynomial.derivative q = p) ∧
    (∀ p : Polynomial ℝ, ∃ q : Polynomial ℝ, q.comp (-Polynomial.X) = p) ∧
    (∀ q : Polynomial ℝ, q.coeff 0 = q.eval 0 ∧ q.coeff 1 = (Polynomial.derivative q).eval 0 ∧
      q.coeff 2 = (Polynomial.derivative (Polynomial.derivative q)).eval 0 / 2) := by
  have refl : ∀ p : Polynomial ℝ, (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := fun p => by
    rw [Polynomial.comp_assoc]; simp
  have low : ∀ (q : Polynomial ℝ) (n : ℕ),
      (∑ k : Fin 3, q.coeff k • (Polynomial.X ^ (k : ℕ) : Polynomial ℝ)).coeff n =
        if n ≤ 2 then q.coeff n else 0 := fun q n => by
    rw [Fin.sum_univ_three]
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow, smul_eq_mul]
    rcases n with _ | _ | _ | n <;> simp
  refine ⟨fun T => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨?_, ⟨Polynomial.derivative, fun _ => rfl⟩, ?_, ?_, ?_⟩, fun K V W _ _ _ _ _ T =>
      isFiniteSum_iff T, derivative_surjective, fun p => ⟨_, refl p⟩, fun q => ⟨?_, ?_, ?_⟩⟩
  · refine ⟨2, ![Polynomial.leval 0, Polynomial.leval 1], ![1, Polynomial.X], fun q => ?_⟩
    rw [h, Fin.sum_univ_two]
    simp [Polynomial.smul_eq_C_mul]
  · exact not_isFiniteSum fun p => (derivative_surjective p).imp fun q hq => (h q).trans hq
  · refine ⟨1, fun _ => integral, fun _ => Polynomial.X ^ 2, fun q => ?_⟩
    rw [h, Fin.sum_univ_one, Polynomial.smul_eq_C_mul]; rfl
  · exact not_isFiniteSum fun p => ⟨_, (h _).trans (refl p)⟩
  · refine ⟨3, fun k => Polynomial.lcoeff ℝ k, fun k => Polynomial.X ^ (k : ℕ), fun q => ?_⟩
    ext n
    rw [h]
    exact (low q n).symm
  · refine ⟨(Polynomial.leval 0).smulRight 1 + (Polynomial.leval 1).smulRight Polynomial.X,
      fun q => ?_⟩
    simp [Polynomial.smul_eq_C_mul]
  · refine ⟨integral.smulRight (Polynomial.X ^ 2), fun q => ?_⟩
    rw [LinearMap.smulRight_apply, Polynomial.smul_eq_C_mul]; rfl
  · exact ⟨(Polynomial.aeval (-Polynomial.X : Polynomial ℝ)).toLinearMap, fun q => rfl⟩
  · refine ⟨∑ k : Fin 3, (Polynomial.lcoeff ℝ k).smulRight (Polynomial.X ^ (k : ℕ)),
      fun q n => ?_⟩
    rw [← low q n, LinearMap.sum_apply]; rfl
  · exact Polynomial.coeff_zero_eq_eval_zero q
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    norm_num

/-- Drill `dev.lin.tensors.maps.in-and-out/three-traces`. For all operators on the space of the real
polynomials of degree at most `3`: that with `q ↦ q(2)x` has the trace `2`, that with `q ↦ x q'` the
trace `6`, and that with `q ↦ q(0) + q(1)x²` the trace `2`; and all three exist. The first trace is the
value of `x` at `2`. The second operator sends `x^k` to `k x^k`, and `0 + 1 + 2 + 3 = 6`. The third is a
sum of two terms, with the value of `1` at `0` and the value of `x²` at `1`. In general the trace of
`v ↦ f(v)w` is `f(w)`. -/
theorem three_traces :
    (∀ T : Cubics →ₗ[ℝ] Cubics,
      ((∀ q, (T q : Polynomial ℝ) = Polynomial.C ((q : Polynomial ℝ).eval 2) * Polynomial.X) →
        LinearMap.trace ℝ Cubics T = 2) ∧
      ((∀ q, (T q : Polynomial ℝ) = Polynomial.X * Polynomial.derivative (q : Polynomial ℝ)) →
        LinearMap.trace ℝ Cubics T = 6 ∧
        ∀ k : Fin 4, (T (power k) : Polynomial ℝ) = Polynomial.C (k : ℝ) * Polynomial.X ^ (k : ℕ)) ∧
      ((∀ q, (T q : Polynomial ℝ) = Polynomial.C ((q : Polynomial ℝ).eval 0) +
          Polynomial.C ((q : Polynomial ℝ).eval 1) * Polynomial.X ^ 2) →
        LinearMap.trace ℝ Cubics T = 2)) ∧
    ((∃ T : Cubics →ₗ[ℝ] Cubics, ∀ q, (T q : Polynomial ℝ) =
        Polynomial.C ((q : Polynomial ℝ).eval 2) * Polynomial.X) ∧
      (∃ T : Cubics →ₗ[ℝ] Cubics, ∀ q, (T q : Polynomial ℝ) =
        Polynomial.X * Polynomial.derivative (q : Polynomial ℝ)) ∧
      ∃ T : Cubics →ₗ[ℝ] Cubics, ∀ q, (T q : Polynomial ℝ) =
        Polynomial.C ((q : Polynomial ℝ).eval 0) +
          Polynomial.C ((q : Polynomial ℝ).eval 1) * Polynomial.X ^ 2) ∧
    (∀ p : Polynomial ℝ, p ∈ Polynomial.degreeLT ℝ 4 ↔ p.degree ≤ 3) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] ℝ) (w : V),
      LinearMap.trace ℝ V (f.smulRight w) = f w) ∧
    (valueAt 2 (power 1) = 2 ∧ valueAt 0 (power 0) = 1 ∧ valueAt 1 (power 2) = 1) := by
  have val : ∀ (a : ℝ) (k : Fin 4), valueAt a (power k) = a ^ (k : ℕ) := fun a k => by
    change (power k : Polynomial ℝ).eval a = _
    rw [coe_power]; simp
  have t1 : ∀ q, (((valueAt 2).smulRight (power 1) q : Cubics) : Polynomial ℝ) =
      Polynomial.C ((q : Polynomial ℝ).eval 2) * Polynomial.X := fun q => by
    rw [LinearMap.smulRight_apply, Submodule.coe_smul, coe_power, Polynomial.smul_eq_C_mul]
    simp [valueAt]
  have t3 : ∀ q, ((((valueAt 0).smulRight (power 0) + (valueAt 1).smulRight (power 2)) q :
      Cubics) : Polynomial ℝ) = Polynomial.C ((q : Polynomial ℝ).eval 0) +
        Polynomial.C ((q : Polynomial ℝ).eval 1) * Polynomial.X ^ 2 := fun q => by
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, coe_power, coe_power,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    simp [valueAt]
  refine ⟨fun T => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨⟨_, t1⟩, ⟨euler, coe_euler⟩, ⟨_, t3⟩⟩,
    fun p => ?_, fun V _ _ _ f w => LinearMap.trace_smulRight f w, ?_⟩
  · have : T = (valueAt 2).smulRight (power 1) :=
      LinearMap.ext fun q => Subtype.ext ((h q).trans (t1 q).symm)
    rw [this, LinearMap.trace_smulRight, val]; norm_num
  · have e : T = euler := LinearMap.ext fun q => Subtype.ext (h q)
    subst e
    refine ⟨?_, fun k => ?_⟩
    · rw [LinearMap.trace_eq_matrix_trace ℝ (Polynomial.degreeLT.basis ℝ 4), Matrix.trace]
      have d : ∀ k, (LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ 4)
          (Polynomial.degreeLT.basis ℝ 4) euler).diag k = (k : ℝ) := fun k => by
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
        have := euler_power k
        rw [power] at this
        rw [this, map_smul, Basis.repr_self]
        simp
      rw [Finset.sum_congr rfl fun k _ => d k, Fin.sum_univ_four]
      norm_num
    · rw [euler_power, Submodule.coe_smul, coe_power, Polynomial.smul_eq_C_mul]
  · have : T = (valueAt 0).smulRight (power 0) + (valueAt 1).smulRight (power 2) :=
      LinearMap.ext fun q => Subtype.ext ((h q).trans (t3 q).symm)
    rw [this, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight, val, val]; norm_num
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero,
      ← Nat.cast_ofNat (R := WithBot ℕ), Polynomial.degree_le_iff_coeff_zero]
    exact ⟨fun h m hm => h m (by exact_mod_cast hm), fun h m hm => h m (by exact_mod_cast hm)⟩
  · rw [val, val, val]; norm_num

/-- Drill `dev.lin.tensors.maps.in-and-out/which-orders-may-change`. For all real matrices of the
sizes of the drill `tr(ST) = tr(TS)`, `tr(STST) = tr(TSTS)` and `tr(ABC) = tr(CAB)`. The equations
`det(ST) = det(TS)` and `tr(ABC) = tr(BAC)` do not always hold. The rank of `TS` is at most `2` and its
determinant is `0`, always, and `ST` can be the identity matrix. For `A = E₁₂`, `B = E₂₁`, `C = E₁₁` the
two traces are `1` and `0`. Rows and columns are counted from `0` here. -/
theorem which_orders_may_change :
    ((∀ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ),
        (S * T).trace = (T * S).trace) ∧
      ¬ (∀ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ),
        (S * T).det = (T * S).det) ∧
      (∀ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ),
        (S * T * S * T).trace = (T * S * T * S).trace) ∧
      (∀ A B C : Matrix (Fin 5) (Fin 5) ℝ, (A * B * C).trace = (C * A * B).trace) ∧
      ¬ ∀ A B C : Matrix (Fin 5) (Fin 5) ℝ, (A * B * C).trace = (B * A * C).trace) ∧
    (∀ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ),
      (T * S).rank ≤ 2 ∧ (T * S).det = 0) ∧
    (∃ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ), S * T = 1) ∧
    ((Matrix.single 0 1 1 * Matrix.single 1 0 1 * Matrix.single 0 0 1 :
        Matrix (Fin 5) (Fin 5) ℝ).trace = 1 ∧
      (Matrix.single 1 0 1 * Matrix.single 0 1 1 * Matrix.single 0 0 1 :
        Matrix (Fin 5) (Fin 5) ℝ).trace = 0) := by
  have rk : ∀ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ),
      (T * S).rank ≤ 2 := fun S T =>
    (Matrix.rank_mul_le_left T S).trans ((Matrix.rank_le_card_width T).trans (by simp))
  have dt : ∀ (S : Matrix (Fin 2) (Fin 5) ℝ) (T : Matrix (Fin 5) (Fin 2) ℝ),
      (T * S).det = 0 := fun S T => by
    by_contra h
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    have r := rk S T
    rw [this] at r
    simp at r
  have id2 : (Matrix.of fun i j => if (i : ℕ) = j then 1 else 0 : Matrix (Fin 2) (Fin 5) ℝ) *
      (Matrix.of fun i j => if (i : ℕ) = j then 1 else 0 : Matrix (Fin 5) (Fin 2) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
  have e1 : (Matrix.single 0 1 1 * Matrix.single 1 0 1 * Matrix.single 0 0 1 :
      Matrix (Fin 5) (Fin 5) ℝ).trace = 1 := by simp
  have e0 : (Matrix.single 1 0 1 * Matrix.single 0 1 1 * Matrix.single 0 0 1 :
      Matrix (Fin 5) (Fin 5) ℝ).trace = 0 := by simp
  refine ⟨⟨fun S T => Matrix.trace_mul_comm S T, fun h => ?_, fun S T => ?_,
    fun A B C => Matrix.trace_mul_cycle A B C, fun h => ?_⟩, fun S T => ⟨rk S T, dt S T⟩,
    ⟨_, _, id2⟩, e1, e0⟩
  · have := h _ _ |>.symm.trans (congrArg Matrix.det id2)
    rw [dt, Matrix.det_one] at this
    exact zero_ne_one this
  · rw [Matrix.trace_mul_comm (S * T * S) T]; simp only [Matrix.mul_assoc]
  · have := h (Matrix.single 0 1 1) (Matrix.single 1 0 1) (Matrix.single 0 0 1)
    rw [e1, e0] at this
    exact one_ne_zero this

/-- Drill `dev.lin.tensors.maps.in-and-out/trace-of-a-projection`. For every real `7` by `7` matrix `P`
with `P² = P` and the sum `3` of the diagonal entries the image has the dimension `3` and the kernel
the dimension `4`; and there is such a matrix. For every real square matrix with `P² = P` the trace is
the dimension of the image, and for every real `7` by `7` matrix the dimensions of the image and
the kernel add up to `7`. -/
theorem trace_of_a_projection :
    (∀ P : Matrix (Fin 7) (Fin 7) ℝ, P ^ 2 = P → ∑ i, P i i = 3 →
      finrank ℝ (LinearMap.range P.mulVecLin) = 3 ∧ finrank ℝ (LinearMap.ker P.mulVecLin) = 4) ∧
    (∃ P : Matrix (Fin 7) (Fin 7) ℝ, P ^ 2 = P ∧ ∑ i, P i i = 3) ∧
    (∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), P ^ 2 = P →
      ∑ i, P i i = finrank ℝ (LinearMap.range P.mulVecLin)) ∧
    (∀ P : Matrix (Fin 7) (Fin 7) ℝ,
      finrank ℝ (LinearMap.range P.mulVecLin) + finrank ℝ (LinearMap.ker P.mulVecLin) = 7) := by
  have tr : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), P ^ 2 = P →
      ∑ i, P i i = finrank ℝ (LinearMap.range P.mulVecLin) := fun n P h => by
    rw [← trace_projection (P := P.mulVecLin) (by rw [← Matrix.mulVecLin_mul, ← pow_two, h]),
      Matrix.trace_mulVecLin_eq]
    rfl
  have rn : ∀ P : Matrix (Fin 7) (Fin 7) ℝ,
      finrank ℝ (LinearMap.range P.mulVecLin) + finrank ℝ (LinearMap.ker P.mulVecLin) = 7 :=
    fun P => by
    rw [LinearMap.finrank_range_add_finrank_ker]; simp
  refine ⟨fun P h t => ?_, ⟨Matrix.diagonal fun i => if (i : ℕ) < 3 then 1 else 0, ?_, ?_⟩, tr, rn⟩
  · have r : finrank ℝ (LinearMap.range P.mulVecLin) = 3 := by exact_mod_cast (tr 7 P h).symm.trans t
    have := rn P
    exact ⟨r, by omega⟩
  · rw [Matrix.diagonal_pow]
    congr 1
    ext i
    simp
  · rw [Fin.sum_univ_seven]; norm_num [Matrix.diagonal]

/-- Drill `dev.lin.tensors.maps.in-and-out/vector-for-a-measurement`. For
`β((a, b), (x, y)) = 2ax + ay + bx + by` the equation `β(u, v) = x` holds for all `v = (x, y)` exactly if
`u = (1, -1)`. With `u` filled in the form is `(2a + b)x + (a + b)y`, and it is `x` for all `v` exactly
if `2a + b = 1` and `a + b = 0`. -/
theorem vector_for_a_measurement :
    (∀ a b : ℝ, (∀ x y : ℝ, 2 * a * x + a * y + b * x + b * y = x) ↔ a = 1 ∧ b = -1) ∧
    (∀ a b x y : ℝ, 2 * a * x + a * y + b * x + b * y = (2 * a + b) * x + (a + b) * y) ∧
    (∀ a b : ℝ, (∀ x y : ℝ, 2 * a * x + a * y + b * x + b * y = x) ↔
      2 * a + b = 1 ∧ a + b = 0) := by
  have key : ∀ a b : ℝ, (∀ x y : ℝ, 2 * a * x + a * y + b * x + b * y = x) ↔
      2 * a + b = 1 ∧ a + b = 0 := fun a b => by
    constructor
    · intro h
      have h1 := h 1 0
      have h2 := h 0 1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩ x y
      linear_combination x * h1 + y * h2
  refine ⟨fun a b => (key a b).trans ⟨fun h => ⟨by linarith, by linarith⟩, ?_⟩,
    fun a b x y => by ring, key⟩
  rintro ⟨rfl, rfl⟩
  norm_num

/-- Drill `dev.lin.tensors.maps.in-and-out/which-have-dimension-24`. For all real vector spaces `U`,
`V`, `W` of dimension `2`, `3`, `4` the five spaces of the drill have the dimensions `24`, `20`, `24`,
`10` and `24`. So the first, the third and the last have the dimension `24` and the others do not. The
first and the third are isomorphic, by filling in the first argument. For any bases of `U` and `V` the
values of a bilinear map on the pairs of basis vectors decide it and may be chosen freely. The space of
the pairs `(u, v)` has the dimension `5`. Such spaces exist. -/
theorem which_have_dimension_24 :
    (∀ (U V W : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W], finrank ℝ U = 2 → finrank ℝ V = 3 → finrank ℝ W = 4 →
      finrank ℝ (Bilinear U V W) = 24 ∧
      finrank ℝ (U × V →ₗ[ℝ] W) = 20 ∧
      finrank ℝ (U →ₗ[ℝ] V →ₗ[ℝ] W) = 24 ∧
      finrank ℝ ((U →ₗ[ℝ] V) × W) = 10 ∧
      finrank ℝ (U →ₗ[ℝ] TensorProduct ℝ V W) = 24 ∧
      finrank ℝ (U × V) = 5) ∧
    (∀ (U V W : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W],
      (∃ e : Bilinear U V W ≃ₗ[ℝ] (U →ₗ[ℝ] V →ₗ[ℝ] W), ∀ σ u v, e σ u v = σ.1 (u, v)) ∧
      ∀ (ι κ : Type) (b : Basis ι ℝ U) (c : Basis κ ℝ V) (t : ι → κ → W),
        ∃! σ : Bilinear U V W, ∀ i j, σ.1 (b i, c j) = t i j) ∧
    (finrank ℝ (Fin 2 → ℝ) = 2 ∧ finrank ℝ (Fin 3 → ℝ) = 3 ∧ finrank ℝ (Fin 4 → ℝ) = 4) := by
  refine ⟨fun U V W _ _ _ _ _ _ hU hV hW => ?_, fun U V W _ _ _ _ _ _ =>
    ⟨⟨fillIn, fun _ _ _ => rfl⟩, fun ι κ b c t => existsUnique_bilinear b c t⟩, by simp⟩
  have : FiniteDimensional ℝ U := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
  have third : finrank ℝ (U →ₗ[ℝ] V →ₗ[ℝ] W) = 24 := by
    rw [finrank_linearMap, finrank_linearMap, hU, hV, hW]
  refine ⟨fillIn.finrank_eq.trans third, ?_, third, ?_, ?_, ?_⟩
  · rw [finrank_linearMap, finrank_prod, hU, hV, hW]
  · rw [finrank_prod, finrank_linearMap, hU, hV, hW]
  · rw [finrank_linearMap, finrank_tensorProduct, hU, hV, hW]
  · rw [finrank_prod, hU, hV]

end Tensors

end Arche.Drills.Items.LedBack
