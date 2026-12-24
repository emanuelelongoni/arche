import Arche.Lessons.CStarAlgebras.Bicommutant
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Arche.Lessons.CStarAlgebras.FalseBicommutant

open Bicommutant Matrix

abbrev H := EuclideanSpace ℂ (Fin 2)

/-- The operator of a matrix on `ℂ²`, an isomorphism that respects adjoints. -/
noncomputable abbrev op : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (H →L[ℂ] H) := toEuclideanCLM (𝕜 := ℂ)

theorem op_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : op A * op B = op (A * B) := (map_mul op A B).symm

theorem op_shift (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) : op A + c • 1 = op (A + c • 1) := by
  rw [map_add, map_smul, map_one]

/-- The matrices `(s, 0; 0, 0)`. -/
noncomputable def M : Set (H →L[ℂ] H) := {T | ∃ s : ℂ, T = op !![s, 0; 0, 0]}

/-- The diagonal matrices. -/
noncomputable def D : Set (H →L[ℂ] H) := {T | ∃ s t : ℂ, T = op !![s, 0; 0, t]}

theorem commute_unit (a b c d : ℂ) :
    !![1, 0; 0, 0] * !![a, b; c, d] = !![a, b; c, d] * !![1, 0; 0, 0] ↔ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply] at h01 h10
    exact ⟨h01, h10.symm⟩
  · rintro ⟨rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem diagonal_of_commutes {S : H →L[ℂ] H}
    (h : op !![1, 0; 0, 0] * S = S * op !![1, 0; 0, 0]) : S ∈ D := by
  obtain ⟨A, hA⟩ : ∃ A, op A = S := op.surjective S
  subst hA
  rw [op_mul, op_mul] at h
  have h' := op.injective h
  rw [Matrix.eta_fin_two A] at h' ⊢
  obtain ⟨hb, hc⟩ := (commute_unit _ _ _ _).mp h'
  exact ⟨A 0 0, A 1 1, by rw [hb, hc]⟩

theorem diagonals_commute {S T : H →L[ℂ] H} (hS : S ∈ D) (hT : T ∈ D) : S * T = T * S := by
  obtain ⟨s, t, rfl⟩ := hS
  obtain ⟨u, v, rfl⟩ := hT
  rw [op_mul, op_mul]
  refine congrArg op ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

theorem M_subset_D : M ⊆ D := by rintro _ ⟨s, rfl⟩; exact ⟨s, 0, rfl⟩

/-- `M'` consists of the diagonal matrices. -/
theorem commutant_M : commutant M = D := by
  ext S
  exact ⟨fun h => diagonal_of_commutes (h _ ⟨1, rfl⟩),
    fun h T hT => diagonals_commute (M_subset_D hT) h⟩

theorem commutant_D : commutant D = D := by
  ext S
  exact ⟨fun h => diagonal_of_commutes (h _ ⟨1, 0, rfl⟩), fun h T hT => diagonals_commute hT h⟩

theorem one_not_mem : (1 : H →L[ℂ] H) ∉ M := by
  rintro ⟨s, h⟩
  rw [← map_one op] at h
  have := congrFun (congrFun (op.injective h) 1) 1
  simp at this

/-- ana.cstar.false-bicommutant.witness. The set `M` satisfies all hypotheses of the claim, the
identity is in `M''` and not in `M`, and `M'' = M'` is the set of the diagonal matrices, which are
the sums of an element of `M` and a multiple of the identity. -/
theorem witness :
    ((∀ S ∈ M, ∀ T ∈ M, S + T ∈ M) ∧ (∀ S ∈ M, ∀ T ∈ M, S * T ∈ M) ∧
      (∀ S ∈ M, star S ∈ M) ∧ (∀ (c : ℂ), ∀ S ∈ M, c • S ∈ M)) ∧
    (1 ∈ commutant (commutant M) ∧ (1 : H →L[ℂ] H) ∉ M ∧ commutant (commutant M) ≠ M) ∧
    commutant M = D ∧ commutant (commutant M) = D ∧
    D = {T | ∃ S ∈ M, ∃ c : ℂ, T = S + c • 1} := by
  have one : (1 : H →L[ℂ] H) ∈ commutant (commutant M) := fun R _ => by simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨one, one_not_mem, fun h => one_not_mem (h ▸ one)⟩, commutant_M,
    by rw [commutant_M, commutant_D], ?_⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨s + t, by rw [← map_add]; refine congrArg op ?_; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    refine ⟨s * t, ?_⟩
    rw [op_mul]; refine congrArg op ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · rintro _ ⟨s, rfl⟩
    refine ⟨star s, ?_⟩
    rw [← map_star]; refine congrArg op ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · rintro c _ ⟨s, rfl⟩
    exact ⟨c * s, by rw [← map_smul]; refine congrArg op ?_; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  · ext T
    constructor
    · rintro ⟨s, t, rfl⟩
      refine ⟨_, ⟨s - t, rfl⟩, t, ?_⟩
      rw [op_shift]; refine congrArg op ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rintro ⟨_, ⟨s, rfl⟩, c, rfl⟩
      refine ⟨s + c, c, ?_⟩
      rw [op_shift]; refine congrArg op ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp

end Arche.Lessons.CStarAlgebras.FalseBicommutant
