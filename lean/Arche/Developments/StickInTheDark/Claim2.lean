import Arche.Lessons.First.W5Operators.RowSums
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the
section "Honest measurements".

`maxNorm` and `sumNorm` are the largest size of an entry and the sum of the sizes, and
`opNorm N N' f` is the least upper bound of `N' (f z)` for `N z ≤ 1`, from the certificates of
`ana.operators.eg-row-sums` and `ana.operators.bounded`. The entries are numbered from `0`.
-/

open Arche.Lessons.First.W5Operators.Continuous (Serves opNorm opNorm_le)
open Arche.Lessons.First.W5Operators.RowSums

/-- `(a, b) ↦ -b`. -/
def f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := -(LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)

/-- `(a, b) ↦ a - b`. -/
def g : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj 1

theorem serves_f : Serves maxNorm (fun r : ℝ => |r|) f 1 := by
  refine ⟨zero_le_one, fun z => ?_⟩
  rw [one_mul]
  change |-z 1| ≤ _
  rw [abs_neg]
  exact le_maxNorm z 1

theorem serves_g : Serves sumNorm (fun r : ℝ => |r|) g 1 := by
  refine ⟨zero_le_one, fun z => ?_⟩
  rw [one_mul, sumNorm, Fin.sum_univ_two]
  exact abs_sub (z 0) (z 1)

/-- The claim `m2`. -/
theorem certificate :
    -- the largest size of an entry
    ((∀ a b : ℝ, f ![a, b] = -b) ∧ maxNorm ![(3 : ℝ), -4] = 4 ∧ f ![3, -4] = 4 ∧
      (∀ z, |f z| ≤ maxNorm z) ∧ opNorm maxNorm (fun r : ℝ => |r|) f ≤ 1) ∧
    -- the sum of the sizes
    ((∀ a b : ℝ, g ![a, b] = a - b) ∧ sumNorm ![(3 : ℝ), -4] = 7 ∧ g ![3, -4] = 7 ∧
      (∀ z, |g z| ≤ sumNorm z) ∧ opNorm sumNorm (fun r : ℝ => |r|) g ≤ 1) ∧
    -- continuous functions on `[0, 1]`: the length is the largest height
    (∀ h : C(Set.Icc (0 : ℝ) 1, ℝ), IsGreatest (Set.range fun x => |h x|) ‖h‖) ∧
    -- some `x₀` has the largest height, and the value at `x₀` or its negative is an honest
    -- measurement that shows it
    ∀ h : C(Set.Icc (0 : ℝ) 1, ℝ), h ≠ 0 → ∃ x₀, |h x₀| = ‖h‖ ∧
      ∃ e : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ), ‖e‖ ≤ 1 ∧ e h = ‖h‖ ∧
        ((∀ k, e k = k x₀) ∨ ∀ k, e k = -k x₀) := by
  have greatest (h : C(Set.Icc (0 : ℝ) 1, ℝ)) : IsGreatest (Set.range fun x => |h x|) ‖h‖ := by
    refine ⟨?_, by rintro _ ⟨x, rfl⟩; exact h.norm_coe_le_norm x⟩
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (h.continuous.abs.continuousOn)
    exact ⟨x, le_antisymm (h.norm_coe_le_norm x)
      ((h.norm_le (abs_nonneg _)).2 fun y => hx (Set.mem_univ y))⟩
  refine ⟨⟨fun a b => rfl, ?_, ?_, fun z => ?_, opNorm_le maxNorm_isNorm serves_f⟩,
    ⟨fun a b => rfl, ?_, ?_, fun z => ?_, opNorm_le sumNorm_isNorm serves_g⟩, greatest,
    fun h _ => ?_⟩
  · refine le_antisymm (maxNorm_le fun j => ?_) ?_
    · fin_cases j <;> norm_num
    · simpa using le_maxNorm ![(3 : ℝ), -4] 1
  · change -(-4 : ℝ) = 4
    norm_num
  · simpa using serves_f.2 z
  · rw [sumNorm, Fin.sum_univ_two]
    norm_num
  · change (3 : ℝ) - -4 = 7
    norm_num
  · simpa using serves_g.2 z
  · obtain ⟨x₀, hx⟩ := (greatest h).1
    have hx : |h x₀| = ‖h‖ := hx
    let e : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.evalCLM ℝ x₀
    have he : ‖e‖ ≤ 1 := e.opNorm_le_bound zero_le_one fun k => by
      rw [one_mul]
      exact k.norm_coe_le_norm x₀
    refine ⟨x₀, hx, ?_⟩
    rcases abs_choice (h x₀) with s | s
    · exact ⟨e, he, s.symm.trans hx, Or.inl fun _ => rfl⟩
    · exact ⟨-e, (norm_neg e).trans_le he, s.symm.trans hx, Or.inr fun _ => rfl⟩

end Arche.Developments.StickInTheDark.Claim2
