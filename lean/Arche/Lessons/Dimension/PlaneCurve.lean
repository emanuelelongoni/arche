import Arche.Lessons.Dimension.Shared2
import Arche.Lessons.Dimension.Transcendence

/-!
The Hilbert polynomial of `K[x, y, z]/(f)`.
-/

namespace Arche.Lessons.Dimension.PlaneCurve
open MvPolynomial Shared2

-- These instances of Mathlib find that a field is a Noetherian ring by way of its height theorem.
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing
attribute [-instance] instIsRegularRingOfIsDedekindDomain

variable {K : Type*} [Field K]

/-- `S_k ∩ (f)` is `f S_{k-e}` for `k ≥ e`, and multiplication by `f` is injective. -/
lemma multiples {σ : Type*} {f : MvPolynomial σ K} {e : ℕ} (hf : f.IsHomogeneous e) (ne : f ≠ 0)
    (i : ℕ) : Module.finrank K ↥(homogeneousSubmodule σ K (e + i) ⊓
        (Ideal.span {f}).restrictScalars K) = Module.finrank K (homogeneousSubmodule σ K i) := by
  have inj : Function.Injective (LinearMap.mulLeft K f) := fun _ _ h => mul_left_cancel₀ ne h
  have eq : homogeneousSubmodule σ K (e + i) ⊓ (Ideal.span {f}).restrictScalars K =
      (homogeneousSubmodule σ K i).map (LinearMap.mulLeft K f) := by
    ext p
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_map,
      LinearMap.mulLeft_apply, mem_homogeneousSubmodule, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨hp, q, rfl⟩
      exact ⟨homogeneousComponent i q, homogeneousComponent_isHomogeneous _ _, by
        rw [← component_mul hf, homogeneousComponent_eq_self hp]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hf.mul hq, q, rfl⟩
  rw [eq]
  exact (Submodule.equivMapOfInjective _ inj _).finrank_eq.symm

/-- `S_k ∩ (f) = 0` for `k < e`. -/
lemma no_multiples {σ : Type*} {f : MvPolynomial σ K} {e : ℕ} (hf : f.IsHomogeneous e)
    {k : ℕ} (h : k < e) : homogeneousSubmodule σ K k ⊓ (Ideal.span {f}).restrictScalars K = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr ?_
  rintro p ⟨hp, hp'⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp'
  rw [← homogeneousComponent_eq_self hp, component_mul_of_lt hf q h]

/-- The binomial coefficient as a polynomial. -/
lemma choose_two (k : ℕ) : ((k + 2).choose 2 : ℚ) = (k + 1) * (k + 2) / 2 := by
  rw [Nat.cast_choose_two]; push_cast; ring

/-- `dim K[x, y, z]/(f) = 2`. -/
lemma dim_curve {n : ℕ} {f : MvPolynomial (Fin (n + 1)) K} {e : ℕ} (hf : f.IsHomogeneous e)
    (ne : f ≠ 0) (he : 1 ≤ e) : ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span {f}) = n := by
  have nu : ¬ IsUnit f := by
    intro u
    have := hf.totalDegree ne
    rw [isUnit_iff_totalDegree_of_isReduced] at u
    omega
  obtain ⟨g, hg, dvd⟩ := WfDvdMonoid.exists_irreducible_factor nu ne
  apply le_antisymm
  · have := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero ne)
    rw [CommutativeRings.Dimension.polynomialDim, Nat.cast_succ] at this
    exact ENat.WithBot.add_le_add_one_right_iff.mp this
  · rw [← Transcendence.dim_hypersurface g hg.prime]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr dvd)) (Ideal.Quotient.factor_surjective _)

/-- x.ring.dimension.plane-curve.solution: `dim A_k = ek + e(3 - e)/2` holds exactly for `k ≥ e - 2`,
no other polynomial agrees with `dim A_k` for large `k`, its degree is `dim A - 1`, and its highest
coefficient is `e`. -/
theorem plane_curve (f : MvPolynomial (Fin 3) K) (e : ℕ) (he : 1 ≤ e) (hf : f.IsHomogeneous e)
    (ne : f ≠ 0) :
    let p : Polynomial ℚ := Polynomial.C (e : ℚ) * Polynomial.X + Polynomial.C ((e : ℚ) * (3 - e) / 2)
    (∀ k : ℕ, (Module.finrank K (part (Ideal.span {f}) k) : ℚ) = p.eval (k : ℚ) ↔ e ≤ k + 2) ∧
      (∀ q : Polynomial ℚ, (∃ N : ℕ, ∀ k ≥ N,
        (Module.finrank K (part (Ideal.span {f}) k) : ℚ) = q.eval (k : ℚ)) → q = p) ∧
      p.degree = 1 ∧ ringKrullDim (MvPolynomial (Fin 3) K ⧸ Ideal.span {f}) = (1 + 1 : ℕ) ∧
      p.leadingCoeff = e := by
  intro p
  have val (k : ℚ) : p.eval k = ((k + 1) * (k + 2) - (k - e + 1) * (k - e + 2)) / 2 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have ne0 : (e : ℚ) ≠ 0 := by positivity
  have count (k : ℕ) := finrank_part (Ideal.span {f}) k
  have main (k : ℕ) :
      (Module.finrank K (part (Ideal.span {f}) k) : ℚ) = p.eval (k : ℚ) ↔ e ≤ k + 2 := by
    have total := count k
    rw [finrank_forms 2 k] at total
    rw [val]
    obtain le | lt := le_or_gt e k
    · -- The multiples of `f` are counted by `S_{k-e}`.
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [multiples hf ne, finrank_forms 2 i] at total
      have := congrArg (Nat.cast (R := ℚ)) total
      rw [Nat.cast_add, choose_two, choose_two] at this
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      rw [eq_sub_of_add_eq this]
      push_cast
      ring
    · -- There are none, and the polynomial for `S_{k-e}` is zero only for `k = e - 1, e - 2`.
      rw [no_multiples hf lt, finrank_bot, add_zero] at total
      rw [total, choose_two]
      have key : ((k : ℚ) + 1) * (k + 2) / 2 = ((k + 1) * (k + 2) - (k - e + 1) * (k - e + 2)) / 2 ↔
          ((k : ℚ) - e + 1) * (k - e + 2) = 0 := by
        constructor <;> intro h <;> linarith
      rw [key]
      constructor
      · intro h
        by_contra! far
        have : (k : ℚ) + 2 < e := by exact_mod_cast far
        exact (mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne' h
      · intro h
        obtain h | h : k + 1 = e ∨ k + 2 = e := by omega
        · rw [← h]; push_cast; ring
        · rw [← h]; push_cast; ring
  refine ⟨main, ?_, Polynomial.degree_linear ne0, dim_curve hf ne he, Polynomial.leadingCoeff_linear ne0⟩
  rintro q ⟨N, hN⟩
  exact eq_of_eventually_eq (max N e) fun k hk =>
    (hN k (by omega)).symm.trans ((main k).mpr (by omega))

end Arche.Lessons.Dimension.PlaneCurve
