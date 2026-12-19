import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! The intersection of all subgroups of finite index. -/

set_option autoImplicit false

namespace Arche.Lessons.Cosets.FiniteIndexIntersection

open Subgroup

universe u

variable (G : Type u) [Group G]

/-- The set `𝓕` of all subgroups of finite index. -/
abbrev Family : Type u := {K : Subgroup G // K.FiniteIndex}

/-- The intersection `R` of the members of `𝓕`. -/
def meet : Subgroup G := ⨅ K : Family G, K.1

variable {G}

/-- The subgroup `gKg⁻¹`. -/
def conjugate (g : G) (K : Subgroup G) : Subgroup G := K.map (MulAut.conj g).toMonoidHom

theorem mem_conjugate {g x : G} {K : Subgroup G} : x ∈ conjugate g K ↔ g⁻¹ * x * g ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : g⁻¹ * (g * k * g⁻¹) * g = k := by group
    change g⁻¹ * (g * k * g⁻¹) * g ∈ K
    rwa [this]
  · intro h
    exact ⟨_, h, show g * (g⁻¹ * x * g) * g⁻¹ = x by group⟩

/-- Step 1: a conjugate of a member of `𝓕` is a member of `𝓕`. -/
theorem stays (g : G) (K : Subgroup G) (hK : K.FiniteIndex) : (conjugate g K).FiniteIndex := by
  have same_index : (conjugate g K).index = K.index := index_map_equiv K (MulAut.conj g)
  exact ⟨by rw [same_index]; exact hK.index_ne_zero⟩

/-- Step 2: `K ↦ gKg⁻¹` is a permutation of `𝓕`, with inverse `K ↦ g⁻¹Kg`. -/
def permutes (g : G) : Family G ≃ Family G where
  toFun K := ⟨conjugate g K.1, stays g K.1 K.2⟩
  invFun K := ⟨conjugate g⁻¹ K.1, stays g⁻¹ K.1 K.2⟩
  left_inv K := by
    apply Subtype.ext
    ext x
    change x ∈ conjugate g⁻¹ (conjugate g K.1) ↔ x ∈ K.1
    rw [mem_conjugate, mem_conjugate, show g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x by group]
  right_inv K := by
    apply Subtype.ext
    ext x
    change x ∈ conjugate g (conjugate g⁻¹ K.1) ↔ x ∈ K.1
    rw [mem_conjugate, mem_conjugate, show g⁻¹⁻¹ * (g⁻¹ * x * g) * g⁻¹ = x by group]

/-- Step 3: the intersection does not move. -/
theorem fixed (g : G) : conjugate g (meet G) = meet G := by
  have images : conjugate g (meet G) = ⨅ K : Family G, conjugate g K.1 := by
    ext x
    simp only [meet, mem_conjugate, mem_iInf]
  have renamed : (⨅ K : Family G, conjugate g K.1) = ⨅ K : Family G, (permutes g K).1 := rfl
  have same_members : (⨅ K : Family G, (permutes g K).1) = ⨅ L : Family G, L.1 :=
    (permutes g).iInf_comp (g := fun L : Family G => L.1)
  exact images.trans (renamed.trans same_members)

/-- grp.cosets.finite-index-intersection-normal.proof-conjugation-permutes-the-family -/
theorem meet_normal (G : Type u) [Group G] : (meet G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [← fixed g]
  exact ⟨x, hx, rfl⟩

/-- The remarks of the statement: `G` is a member of `𝓕`; the intersection is trivial for finite
`G`; and it is `G` when `G` is the only member. -/
theorem remarks (G : Type u) [Group G] :
    (⊤ : Subgroup G).FiniteIndex ∧ (Finite G → meet G = ⊥) ∧
      ((∀ K : Subgroup G, K.FiniteIndex → K = ⊤) → meet G = ⊤) := by
  refine ⟨inferInstance, fun _ => ?_, fun only => ?_⟩
  · exact eq_bot_iff.mpr (iInf_le (fun K : Family G => K.1) ⟨⊥, inferInstance⟩)
  · exact eq_top_iff.mpr (le_iInf fun K => (only K.1 K.2).ge)

/-- x.grp.cosets.finite-index-intersection-normal.solution -/
theorem problem (G : Type u) [Group G] (M : Subgroup G)
    (hM : (M : Set G) = ⋂ K ∈ {K : Subgroup G | K.FiniteIndex}, (K : Set G)) : M.Normal := by
  have is_meet : M = meet G := by
    ext x
    rw [← SetLike.mem_coe, hM]
    simp [meet, mem_iInf]
  rw [is_meet]
  exact meet_normal G

end Arche.Lessons.Cosets.FiniteIndexIntersection
