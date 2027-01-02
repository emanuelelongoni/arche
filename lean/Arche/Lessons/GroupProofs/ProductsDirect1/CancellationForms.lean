import Arche.Lessons.GroupProofs.ProductsDirect1.Shared
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Basic.Finite.Prod

set_option autoImplicit false

/-!
# Three forms of cancellation in direct products
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.CancellationForms

open Shared

universe u

/-- Form (a). `A × G ≅ B × H` and `H ≅ G` imply `A ≅ B`. For `P = True` the groups `A` and `B` are
required to be finite; for `P = False` there is no requirement and `G` is cancellable. -/
def External (P : Prop) (G : Type u) [Group G] : Prop :=
  ∀ (A B H : Type u) [Group A] [Group B] [Group H], (P → Finite A ∧ Finite B) →
    Nonempty (H ≃* G) → Nonempty (A × G ≃* B × H) → Nonempty (A ≃* B)

/-- Form (b), with two isomorphic groups `W` and `W'`, finite if `P` holds. -/
def InternalTwo (P : Prop) (G : Type u) [Group G] : Prop :=
  ∀ (W W' : Type u) [Group W] [Group W'], (P → Finite W ∧ Finite W') →
    ∀ (A G₁ : Subgroup W) (B H₁ : Subgroup W'), Internal A G₁ → Internal B H₁ →
      Nonempty (G₁ ≃* G) → Nonempty (G ≃* H₁) → Nonempty (W ≃* W') → Nonempty (A ≃* B)

/-- Form (c), with two decompositions of one group `W`, finite if `P` holds. -/
def InternalOne (P : Prop) (G : Type u) [Group G] : Prop :=
  ∀ (W : Type u) [Group W], (P → Finite W) →
    ∀ A G₁ B H₁ : Subgroup W, Internal A G₁ → Internal B H₁ →
      Nonempty (G₁ ≃* G) → Nonempty (G ≃* H₁) → Nonempty (A ≃* B)

variable {G : Type u} [Group G] {P : Prop}

theorem two_of_external (h : External P G) : InternalTwo P G := by
  intro W W' _ _ fin A G₁ B H₁ hA hB ⟨g⟩ ⟨k⟩ ⟨w⟩
  refine h A B H₁ (fun p => ?_) ⟨k.symm⟩
    ⟨(MulEquiv.prodCongr (.refl A) g.symm).trans (hA.iso.trans (w.trans hB.iso.symm))⟩
  obtain ⟨_, _⟩ := fin p
  exact ⟨inferInstance, inferInstance⟩

theorem one_of_two (h : InternalTwo P G) : InternalOne P G :=
  fun W _ fin A G₁ B H₁ hA hB g k => h W W (fun p => ⟨fin p, fin p⟩) A G₁ B H₁ hA hB g k ⟨.refl W⟩

theorem external_of_one (finG : P → Finite G) (h : InternalOne P G) : External P G := by
  intro A B H _ _ _ fin ⟨k⟩ ⟨θ⟩
  have finW : P → Finite (B × H) := fun p => by
    have := (fin p).2
    have := finG p
    have := Finite.of_equiv G k.symm.toEquiv
    infer_instance
  obtain ⟨e⟩ := h (B × H) finW _ _ _ _ (internal_of_iso θ) (internal_of_iso (.refl (B × H)))
    ⟨secondAxisIso θ⟩ ⟨k.symm.trans (secondAxisIso (.refl (B × H))).symm⟩
  exact ⟨(firstAxisIso θ).symm.trans (e.trans (firstAxisIso (.refl (B × H))))⟩

/-- The remark on form (c): two complements of the same subgroup are isomorphic, both being copies
of the quotient. -/
theorem same_factor {W : Type*} [Group W] {A B G₁ : Subgroup W} (hA : Internal A G₁)
    (hB : Internal B G₁) :
    let _ := hA.right
    Nonempty (A ≃* W ⧸ G₁) ∧ Nonempty (B ≃* W ⧸ G₁) ∧ Nonempty (A ≃* B) := by
  let _ := hA.right
  have key : ∀ C : Subgroup W, Internal C G₁ → Nonempty (C ≃* W ⧸ G₁) := by
    intro C hC
    refine ⟨MulEquiv.ofBijective ((QuotientGroup.mk' G₁).comp C.subtype) ⟨?_, fun q => ?_⟩⟩
    · rw [injective_iff_map_eq_one]
      rintro ⟨c, hc⟩ one
      have mem : c ∈ C ⊓ G₁ := ⟨hc, (QuotientGroup.eq_one_iff c).mp one⟩
      rw [hC.meet] at mem
      exact Subtype.ext (Subgroup.mem_bot.mp mem)
    · obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective G₁ q
      obtain ⟨c, hc, k, hk, rfl⟩ := hC.exists_mul w
      exact ⟨⟨c, hc⟩, QuotientGroup.eq.mpr (by simpa using hk)⟩
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := key A hA, key B hB
  exact ⟨⟨a⟩, ⟨b⟩, ⟨a.trans b.symm⟩⟩

/-- Certifies `grp.products.cancellation-forms-equivalent.proof-cycle-of-implications`: for every
group `G` the external form, the internal form with two groups and the internal form with one group
are equivalent; for finite `G` so are the three statements with all groups finite; and in the last
form the case `G₁ = H₁` holds for every `W`. -/
theorem forms_equivalent (G : Type u) [Group G] :
    [External False G, InternalTwo False G, InternalOne False G].TFAE ∧
    (Finite G → [External True G, InternalTwo True G, InternalOne True G].TFAE) ∧
    ∀ (W : Type u) [Group W] (A B G₁ : Subgroup W), Internal A G₁ → Internal B G₁ →
      Nonempty (A ≃* B) := by
  have cycle : ∀ P : Prop, (P → Finite G) →
      [External P G, InternalTwo P G, InternalOne P G].TFAE := by
    intro P fin
    tfae_have 1 → 2 := two_of_external
    tfae_have 2 → 3 := one_of_two
    tfae_have 3 → 1 := external_of_one fin
    tfae_finish
  exact ⟨cycle False False.elim, fun fin => cycle True fun _ => fin,
    fun _ _ _ _ _ hA hB => (same_factor hA hB).2.2⟩

end Arche.Lessons.GroupProofs.ProductsDirect1.CancellationForms
