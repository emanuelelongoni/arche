import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false

namespace Arche.Developments.WhoSpeaksWhat.Claim3

/-!
Certificate for the claim `m3` of `dev.alg.closure.from-relation.who-speaks-what`, stated in the section
"The same with other tables". Space is `EuclideanSpace ℝ (Fin 3)`.
-/

/-- Space with its usual inner product. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- All vectors that are perpendicular to every vector in `A`. -/
def perp (A : Set Space) : Set Space := {w | ∀ v ∈ A, inner ℝ v w = 0}

/-- What is perpendicular to `A` is perpendicular to the span of `A`. -/
theorem perp_eq (A : Set Space) : perp A = ((Submodule.span ℝ A)ᗮ : Submodule ℝ Space) := by
  ext w
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  refine ⟨fun h v hv => ?_, fun h v hv => h v (Submodule.subset_span hv)⟩
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact inner_zero_left w
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

/-- There and back gives the span. -/
theorem perp_perp (A : Set Space) : perp (perp A) = (Submodule.span ℝ A : Set Space) := by
  rw [perp_eq (perp A), perp_eq A, Submodule.span_eq, Submodule.orthogonal_orthogonal]

/-- The common multiples of 4 and 6 are the multiples of 12. -/
theorem common_multiple (m : ℕ) : 4 ∣ m ∧ 6 ∣ m ↔ 12 ∣ m := by omega

/-- Claim m3. First, for positive integers: the common multiples of 4 and 6 are the multiples of 12, the
numbers that divide all of them are 1, 2, 3, 4, 6, 12, and the common multiples of these six numbers are
again the multiples of 12. Second, for every group and every subset `S`: the elements that commute with
all of `S` form a subgroup. Third, for a vector `v ≠ 0` of space: the vectors perpendicular to `v` form a
plane, and the vectors perpendicular to all of these are the multiples of `v`. Also the closed sets of
this table are exactly the subspaces. -/
theorem certificate :
    ((∀ m : ℕ, 0 < m → (4 ∣ m ∧ 6 ∣ m ↔ 12 ∣ m)) ∧
      {d : ℕ | 0 < d ∧ ∀ m, 0 < m → 4 ∣ m → 6 ∣ m → d ∣ m} = {1, 2, 3, 4, 6, 12} ∧
      ∀ m : ℕ, 0 < m → ((∀ d ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ), d ∣ m) ↔ 12 ∣ m)) ∧
    (∀ (G : Type*) [Group G] (S : Set G),
      ∃ H : Subgroup G, (H : Set G) = {x | ∀ s ∈ S, x * s = s * x}) ∧
    (∀ v : Space, v ≠ 0 →
      (∃ E : Submodule ℝ Space, (E : Set Space) = perp {v} ∧ Module.finrank ℝ E = 2) ∧
      perp (perp {v}) = {w | ∃ c : ℝ, w = c • v}) ∧
    ∀ A : Set Space, perp (perp A) = A ↔ ∃ E : Submodule ℝ Space, (E : Set Space) = A := by
  refine ⟨⟨fun m _ => common_multiple m, ?_, fun m _ => ?_⟩, fun G _ S => ?_, fun v hv => ⟨?_, ?_⟩,
    fun A => ⟨fun h => ⟨_, (perp_perp A).symm.trans h⟩, ?_⟩⟩
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h⟩
      have h12 : d ∣ 12 := h 12 (by norm_num) (by norm_num) (by norm_num)
      have := Nat.le_of_dvd (by norm_num) h12
      interval_cases d <;> revert h12 <;> decide
    · intro h
      refine ⟨by omega, fun m _ h4 h6 => ?_⟩
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    omega
  · refine ⟨⟨⟨⟨{x | ∀ s ∈ S, x * s = s * x}, ?_⟩, ?_⟩, ?_⟩, rfl⟩
    · intro x y hx hy s hs
      rw [mul_assoc, hy s hs, ← mul_assoc, hx s hs, mul_assoc]
    · intro s _
      rw [one_mul, mul_one]
    · intro x hx s hs
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx s hs, mul_inv_cancel_right]
  · refine ⟨_, (perp_eq {v}).symm, ?_⟩
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
    omega
  · rw [perp_perp]
    ext w
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact exists_congr fun c => eq_comm
  · rintro ⟨E, rfl⟩
    rw [perp_perp, Submodule.span_eq]

end Arche.Developments.WhoSpeaksWhat.Claim3
