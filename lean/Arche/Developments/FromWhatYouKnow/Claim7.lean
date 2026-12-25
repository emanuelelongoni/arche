import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.rank.factor.from-what-you-know`, stated in
the problem "Slopes and differences".

The space `P` is `ℝ[X]`, and the derivative is the one of Mathlib, `Polynomial.derivative`.
-/

open Polynomial

/-- The derivative, as a linear map on the real polynomials. -/
noncomputable def D : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative

/-- The difference `p (x + 1) - p x`, as a linear map on the real polynomials. -/
noncomputable def E : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p.comp (X + 1) - p
  map_add' p q := by rw [add_comp]; ring
  map_smul' r p := by simp [smul_eq_C_mul, mul_sub]

/-- The value of `E p` at `x` is `p (x + 1) - p x`. -/
theorem E_eval (p : ℝ[X]) (x : ℝ) : (E p).eval x = p.eval (x + 1) - p.eval x := by
  change (p.comp (X + 1) - p).eval x = _
  simp [eval_comp]

/-- The derivative forgets exactly the constants. -/
theorem D_eq_zero_iff (p : ℝ[X]) : D p = 0 ↔ ∃ c : ℝ, p = C c := by
  constructor
  · intro h
    exact ⟨p.coeff 0, eq_C_of_derivative_eq_zero h⟩
  · rintro ⟨c, rfl⟩
    exact derivative_C

/-- The difference forgets exactly the constants. -/
theorem E_eq_zero_iff (p : ℝ[X]) : E p = 0 ↔ ∃ c : ℝ, p = C c := by
  constructor
  · intro h
    have hstep : ∀ x : ℝ, p.eval (x + 1) = p.eval x := fun x => by
      have h1 := E_eval p x
      rw [h, eval_zero] at h1
      linarith
    have hn : ∀ n : ℕ, p.eval (n : ℝ) = p.eval 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, hstep, ih]
    refine ⟨p.eval 0, eq_of_infinite_eval_eq _ _ ?_⟩
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n, rfl⟩
    simpa using hn n
  · rintro ⟨c, rfl⟩
    change (C c).comp (X + 1) - C c = 0
    rw [C_comp, sub_self]

/-- A subspace that contains all powers of `X` is everything. -/
theorem eq_top_of_pow {W : Submodule ℝ ℝ[X]} (h : ∀ n : ℕ, (X : ℝ[X]) ^ n ∈ W) : W = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  rw [p.as_sum_range_C_mul_X_pow]
  refine W.sum_mem fun i _ => ?_
  rw [← smul_eq_C_mul]
  exact W.smul_mem _ (h i)

/-- Every polynomial is a derivative. -/
theorem D_range : LinearMap.range D = ⊤ := by
  refine eq_top_of_pow fun n => ⟨((n : ℝ) + 1)⁻¹ • X ^ (n + 1), ?_⟩
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [map_smul]
  change ((n : ℝ) + 1)⁻¹ • derivative (X ^ (n + 1)) = _
  rw [derivative_X_pow, Nat.add_sub_cancel, smul_eq_C_mul, ← mul_assoc, ← C_mul, Nat.cast_succ,
    inv_mul_cancel₀ hn, C_1, one_mul]

/-- Every polynomial is a difference. -/
theorem E_range : LinearMap.range E = ⊤ := by
  refine eq_top_of_pow fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1 : E (X ^ (n + 1)) =
        ∑ k ∈ Finset.range n, ((n + 1).choose k : ℝ) • (X : ℝ[X]) ^ k +
          ((n : ℝ) + 1) • (X : ℝ[X]) ^ n := by
      change (X ^ (n + 1) : ℝ[X]).comp (X + 1) - X ^ (n + 1) = _
      rw [X_pow_comp, add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right,
        Nat.choose_succ_self_right, smul_eq_C_mul, map_natCast, map_add, map_one, Nat.cast_add]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      · exact mul_comm _ _
    have h2 : (X : ℝ[X]) ^ n = ((n : ℝ) + 1)⁻¹ • (E (X ^ (n + 1)) -
        ∑ k ∈ Finset.range n, ((n + 1).choose k : ℝ) • (X : ℝ[X]) ^ k) := by
      rw [h1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [h2]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨_, rfl⟩ (Submodule.sum_mem _ fun k hk => ?_))
    exact Submodule.smul_mem _ _ (ih k (Finset.mem_range.1 hk))

/-- If `S` forgets all that `T` forgets, then `S` can be computed from `T` by a linear map. -/
theorem exists_factor {V Y Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (T : V →ₗ[ℝ] Y) (S : V →ₗ[ℝ] Z)
    (hk : ∀ v, T v = 0 → S v = 0) : ∃ R : Y →ₗ[ℝ] Z, S = R ∘ₗ T := by
  obtain ⟨R, hR⟩ := LinearMap.exists_extend
    (((LinearMap.ker T).liftQ S fun v hv => hk v hv) ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
  refine ⟨R, LinearMap.ext fun v => ?_⟩
  have h1 := LinearMap.congr_fun hR (T.quotKerEquivRange (Submodule.Quotient.mk v))
  have h2 : (LinearMap.ker T).liftQ S (fun v hv => hk v hv) (Submodule.Quotient.mk v) =
      R (T v) := by
    simpa using h1.symm
  exact h2

/-- If `T` moreover reaches everything, then there is only one such linear map. -/
theorem existsUnique_factor {T S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hk : ∀ v, T v = 0 → S v = 0)
    (hT : LinearMap.range T = ⊤) : ∃! R : ℝ[X] →ₗ[ℝ] ℝ[X], S = R ∘ₗ T := by
  obtain ⟨R, hR⟩ := exists_factor T S hk
  refine ⟨R, hR, fun R' hR' => LinearMap.ext fun y => ?_⟩
  obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.1 hT y
  exact LinearMap.congr_fun (hR'.symm.trans hR) v

/-- The claim `m7`. -/
theorem certificate :
    -- `D` is the derivative and `E` the difference
    (∀ p, D p = derivative p) ∧
    (∀ p x, (E p).eval x = p.eval (x + 1) - p.eval x) ∧
    -- both have the constants as kernel and everything as image
    (∀ p, p ∈ LinearMap.ker D ↔ ∃ c : ℝ, p = C c) ∧
    (∀ p, p ∈ LinearMap.ker E ↔ ∃ c : ℝ, p = C c) ∧
    LinearMap.range D = ⊤ ∧ LinearMap.range E = ⊤ ∧
    -- the functionals that can be computed from the derivative
    (∀ f : ℝ[X] →ₗ[ℝ] ℝ, (∃ g : ℝ[X] →ₗ[ℝ] ℝ, f = g ∘ₗ D) ↔ f 1 = 0) ∧
    -- each of the two maps can be computed from the other, in exactly one way
    (∃! R : ℝ[X] →ₗ[ℝ] ℝ[X], E = R ∘ₗ D) ∧
    (∃! R : ℝ[X] →ₗ[ℝ] ℝ[X], D = R ∘ₗ E) ∧
    -- the formula for polynomials of degree at most 3
    (∀ p : ℝ[X], p.degree ≤ 3 → (derivative p).eval 0 =
      (E p).eval 0 - (E (E p)).eval 0 / 2 + (E (E (E p))).eval 0 / 3) := by
  refine ⟨fun _ => rfl, E_eval, D_eq_zero_iff, E_eq_zero_iff, D_range, E_range,
    fun f => ⟨?_, fun h => ?_⟩, ?_, ?_, fun p hp => ?_⟩
  · rintro ⟨g, rfl⟩
    have h1 : D 1 = 0 := derivative_one
    rw [LinearMap.comp_apply, h1, map_zero]
  · refine exists_factor D f fun p hp => ?_
    obtain ⟨c, rfl⟩ := (D_eq_zero_iff p).1 hp
    rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, h, smul_zero]
  · exact existsUnique_factor (fun p hp => (E_eq_zero_iff p).2 ((D_eq_zero_iff p).1 hp)) D_range
  · exact existsUnique_factor (fun p hp => (D_eq_zero_iff p).2 ((E_eq_zero_iff p).1 hp)) E_range
  · have hn : p.natDegree < 4 := Nat.lt_succ_of_le (natDegree_le_of_degree_le hp)
    have h1 : (derivative p).eval 0 = p.coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    rw [h1]
    simp only [E_eval, eval_eq_sum_range' hn, Finset.sum_range_succ, Finset.sum_range_zero]
    ring

end Arche.Developments.FromWhatYouKnow.Claim7
