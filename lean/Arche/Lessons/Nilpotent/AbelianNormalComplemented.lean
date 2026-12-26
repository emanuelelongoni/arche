import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Frattini
import Mathlib.Tactic

namespace Arche.Lessons.Nilpotent.AbelianNormalComplemented

open Subgroup

variable {G : Type*} [Group G]

/-- If `A` is abelian and normal and `AH = G`, then `A ∩ H` is normal in `G`: both `A` and `H`
normalise it. -/
theorem inf_normal (A H : Subgroup G) [A.Normal] [IsMulCommutative A] (h : A ⊔ H = ⊤) :
    (A ⊓ H).Normal := by
  have nA : A.Normal := inferInstance
  rw [← normalizer_eq_top_iff, eq_top_iff, ← h, sup_le_iff]
  constructor
  · intro a ha
    rw [mem_normalizer_iff]
    have fix (x : G) (hx : x ∈ A) : a * x * a⁻¹ = x := by
      rw [mul_inv_eq_iff_eq_mul]
      exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : A) ⟨x, hx⟩)
    intro x
    constructor
    · intro hx
      rwa [fix x hx.1]
    · intro hx
      have hxA : x ∈ A := by simpa [mul_assoc] using nA.conj_mem _ hx.1 a⁻¹
      rwa [fix x hxA] at hx
  · intro k hk
    rw [mem_normalizer_iff]
    intro x
    refine and_congr ?_ ?_
    · exact ⟨fun hx => nA.conj_mem _ hx k, fun hx => by
        simpa [mul_assoc] using (nA.conj_mem _ hx k⁻¹ : _ ∈ A)⟩
    · exact ((H.mul_mem_cancel_right (H.inv_mem hk)).trans (H.mul_mem_cancel_left hk)).symm

/-- Certificate for `grp.nilpotent.abelian-normal-complemented.proof-minimal-supplement`. -/
theorem abelianNormalComplemented [Finite G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (hA : A ⊓ frattini G = ⊥) : ∃ H : Subgroup G, IsComplement' A H := by
  -- `H` of least order with `AH = G`
  obtain ⟨H, hH, least⟩ := (Set.toFinite {H : Subgroup G | A ⊔ H = ⊤}).exists_minimalFor
    (fun H : Subgroup G => Nat.card H) _ ⟨(⊤ : Subgroup G), sup_top_eq A⟩
  change A ⊔ H = ⊤ at hH
  have hK : (A ⊓ H).Normal := inf_normal A H hH
  suffices bot : A ⊓ H = ⊥ by
    refine ⟨H, isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 bot) ?_⟩
    rw [← normal_mul, hH, coe_top]
  by_contra ne
  -- some maximal subgroup misses `K = A ∩ H`
  have nle : ¬ A ⊓ H ≤ frattini G := fun h => ne (le_bot_iff.1 (hA ▸ le_inf inf_le_left h))
  obtain ⟨M, hM, hKM⟩ : ∃ M : Subgroup G, IsCoatom M ∧ ¬ A ⊓ H ≤ M := by
    by_contra! h
    exact nle (le_iInf₂ fun M hM => h M hM)
  have KM : (A ⊓ H) ⊔ M = ⊤ := by
    rw [sup_comm]
    exact hM.2 _ (lt_of_le_of_ne le_sup_left fun e => hKM (e ▸ le_sup_right))
  -- Dedekind's law
  have ded : (A ⊓ H) ⊔ (H ⊓ M) = H := by
    refine le_antisymm (sup_le inf_le_right inf_le_left) fun h hh => ?_
    have : h ∈ (A ⊓ H) ⊔ M := KM ▸ mem_top h
    obtain ⟨k, hk, m, hm, rfl⟩ := mem_sup_of_normal_left.1 this
    exact mul_mem_sup hk ⟨(H.mul_mem_cancel_left hk.2).1 hh, hm⟩
  have sup : A ⊔ (H ⊓ M) = ⊤ := by
    rw [← hH, ← ded, ← sup_assoc, sup_eq_left.2 (inf_le_left : A ⊓ H ≤ A), ded]
  have lt : H ⊓ M < H := lt_of_le_of_ne inf_le_left fun e =>
    hKM (inf_le_right.trans (e ▸ inf_le_right))
  have c1 := least sup (Nat.card_mono (Set.toFinite _) lt.le)
  exact lt.ne (eq_of_le_of_card_ge lt.le c1)

end Arche.Lessons.Nilpotent.AbelianNormalComplemented
