import Mathlib

namespace Arche.Lessons.Cosets.Statements.CosetsCharacterised

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Closure under the ternary product of the characterisation. -/
def TernaryClosed (S : Set G) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S

private theorem leftClosed (K : Subgroup G) (g : G) : TernaryClosed (g • (K : Set G)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  exact ⟨a * b⁻¹ * c, K.mul_mem (K.mul_mem ha (K.inv_mem hb)) hc, by
    change g * (a * b⁻¹ * c) = (g * a) * (g * b)⁻¹ * (g * c)
    group⟩

private theorem rightClosed (K : Subgroup G) (g : G) :
    TernaryClosed (op g • (K : Set G)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  exact ⟨a * b⁻¹ * c, K.mul_mem (K.mul_mem ha (K.inv_mem hb)) hc, by
    change (a * b⁻¹ * c) * g = (a * g) * (b * g)⁻¹ * (c * g)
    group⟩

private def leftSubgroup (S : Set G) (closed : TernaryClosed S) (s : G) (hs : s ∈ S) :
    Subgroup G :=
  Subgroup.ofDiv (s⁻¹ • S) ⟨1, ⟨s, hs, inv_mul_cancel s⟩⟩ (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b⁻¹ * s, closed a ha b hb s hs, by
      change s⁻¹ * (a * b⁻¹ * s) = (s⁻¹ * a) * (s⁻¹ * b)⁻¹
      group⟩)

private def rightSubgroup (S : Set G) (closed : TernaryClosed S) (s : G) (hs : s ∈ S) :
    Subgroup G :=
  Subgroup.ofDiv (op s⁻¹ • S) ⟨1, ⟨s, hs, mul_inv_cancel s⟩⟩ (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b⁻¹ * s, closed a ha b hb s hs, by
      change (a * b⁻¹ * s) * s⁻¹ = (a * s⁻¹) * (b * s⁻¹)⁻¹
      group⟩)

/-- Source: grp.cosets.cosets-characterised. A left coset is a subgroup exactly when
it is the original subgroup, and ternary closure characterises both kinds of coset. -/
theorem cosetsCharacterised (H : Subgroup G) (g : G) :
    ((∃ K : Subgroup G, g • (H : Set G) = (K : Set G)) ↔ g ∈ H) ∧
    (g ∈ H → g • (H : Set G) = (H : Set G)) ∧
    (∀ S : Set G, S.Nonempty →
      ((∃ K : Subgroup G, ∃ t : G, S = t • (K : Set G)) ↔ TernaryClosed S) ∧
      ((∃ K : Subgroup G, ∃ t : G, S = op t • (K : Set G)) ↔ TernaryClosed S) ∧
      (TernaryClosed S → ∀ s ∈ S,
        (∃ K : Subgroup G, (K : Set G) = s⁻¹ • S ∧ S = s • (K : Set G)) ∧
        (∃ K : Subgroup G, (K : Set G) = op s⁻¹ • S ∧ S = op s • (K : Set G)) ∧
        (∀ (K : Subgroup G) (t : G), S = t • (K : Set G) → (K : Set G) = s⁻¹ • S) ∧
        (∀ (K : Subgroup G) (t : G), S = op t • (K : Set G) → (K : Set G) = op s⁻¹ • S) ∧
        op s⁻¹ • S = op s⁻¹ • (s • (s⁻¹ • S)))) := by
  have recoverLeft (S : Set G) (s : G) : s • (s⁻¹ • S) = S := by
    rw [leftCoset_assoc, mul_inv_cancel, one_leftCoset]
  have recoverRight (S : Set G) (s : G) : op s • (op s⁻¹ • S) = S := by
    rw [rightCoset_assoc, inv_mul_cancel, rightCoset_one]
  refine ⟨⟨?_, fun hg => ⟨H, leftCoset_mem_leftCoset H hg⟩⟩,
    leftCoset_mem_leftCoset H, ?_⟩
  · rintro ⟨K, hK⟩
    have oneMem : (1 : G) ∈ g • (H : Set G) := hK.symm ▸ K.one_mem
    exact H.inv_mem_iff.mp (by simpa using (mem_leftCoset_iff g).mp oneMem)
  · intro S hS
    obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨⟨?_, fun h => ⟨leftSubgroup S h s₀ hs₀, s₀, (recoverLeft S s₀).symm⟩⟩,
      ⟨?_, fun h => ⟨rightSubgroup S h s₀ hs₀, s₀, (recoverRight S s₀).symm⟩⟩, ?_⟩
    · rintro ⟨K, t, rfl⟩
      exact leftClosed K t
    · rintro ⟨K, t, rfl⟩
      exact rightClosed K t
    · intro closed s hs
      refine ⟨⟨leftSubgroup S closed s hs, rfl, (recoverLeft S s).symm⟩,
        ⟨rightSubgroup S closed s hs, rfl, (recoverRight S s).symm⟩, ?_, ?_, ?_⟩
      · intro K t h
        have same : t • (K : Set G) = s • (K : Set G) :=
          (leftCoset_eq_iff K).mpr ((mem_leftCoset_iff t).mp (h ▸ hs))
        rw [h, same, leftCoset_assoc, inv_mul_cancel, one_leftCoset]
      · intro K t h
        have same : op t • (K : Set G) = op s • (K : Set G) :=
          (rightCoset_eq_iff K).mpr ((mem_rightCoset_iff t).mp (h ▸ hs))
        rw [h, same, rightCoset_assoc, mul_inv_cancel, rightCoset_one]
      · rw [recoverLeft S s]

end Arche.Lessons.Cosets.Statements.CosetsCharacterised
