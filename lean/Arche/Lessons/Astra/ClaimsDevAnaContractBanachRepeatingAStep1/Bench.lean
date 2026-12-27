import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaContractBanachRepeatingAStep1.Bench
noncomputable def T (x : ℝ) := x / 2 + 1

theorem interval :
    (∀ x y : ℝ, |T x - T y| = (1/2) * |x-y|) ∧
    T 0 = 1 ∧ T 1 = 3/2 ∧ T 1 ∉ Set.Icc (0:ℝ) 1 ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, T x ≠ x) ∧ (∀ x, T x = x ↔ x = 2) := by
  refine ⟨fun x y => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show T x - T y = (1/2) * (x-y) by unfold T; ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  · norm_num [T]
  · norm_num [T]
  · norm_num [T]
  · intro x hx
    unfold T
    linarith [hx.2]
  · intro x
    unfold T
    constructor <;> intro h <;> linarith

theorem emptySpace :
    (∃! _ : MetricSpace Empty, True) ∧ CompleteSpace Empty ∧
    (∃! _ : Empty → Empty, True) ∧
    ∀ T : Empty → Empty, (∀ q ∈ Set.Ico (0:ℝ) 1, ∀ x y, dist (T x) (T y) ≤ q * dist x y) ∧
      ¬ ∃ x, T x = x := by
  refine ⟨⟨inferInstance, trivial, fun m _ => ?_⟩, inferInstance,
    ⟨id, trivial, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ => ⟨fun _ _ x => (nomatch x), fun ⟨x, _⟩ => nomatch x⟩⟩
  apply MetricSpace.ext
  suffices ∀ a b : Dist Empty, a = b from this _ _
  rintro ⟨a⟩ ⟨b⟩
  exact congrArg Dist.mk (Subsingleton.elim a b)
end Arche.Lessons.Astra.ClaimsDevAnaContractBanachRepeatingAStep1.Bench
