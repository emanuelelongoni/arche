import Mathlib

namespace Arche.Lessons.Matchings.Representatives
open Finset
open scoped Classical

-- Each left block has m points. A permutation sends those points into
-- the blocks on the right, with the same capacity m per block.
lemma matchBlocks {C D : Type*} [Fintype C] [Fintype D] [Nonempty D]
    (e : Equiv.Perm (C × D)) (R : C → C → Prop)
    (meets : ∀ p, R p.1 (e p).1) :
    ∃ f : C ≃ C, ∀ c, R c (f c) := by
  let N := fun c => univ.filter (R c)
  have hall (s : Finset C) : s.card ≤ (s.biUnion N).card := by
    have cover : Set.MapsTo e ↑(s ×ˢ (univ : Finset D))
        ↑(s.biUnion N ×ˢ (univ : Finset D)) := by
      intro p hp
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨p.1, (mem_product.mp hp).1,
        mem_filter.mpr ⟨mem_univ _, meets p⟩⟩, mem_univ _⟩
    have bound := card_le_card_of_injOn e cover e.injective.injOn
    rw [card_product, card_product, card_univ] at bound
    exact le_of_mul_le_mul_right bound Fintype.card_pos
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have bij := Fintype.bijective_iff_injective_and_card f |>.mpr ⟨inj, rfl⟩
  exact ⟨Equiv.ofBijective f bij, fun c => (mem_filter.mp (mem c)).2⟩

variable {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]

lemma kernelStep : ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ K ≤ H := by
  let ρ := MulAction.toPermHom G (G ⧸ H)
  have finite : ρ.ker.FiniteIndex := by infer_instance
  have fixes : ρ.ker ≤ H := by
    intro g hg
    have eq : ρ g = 1 := hg
    have atH := DFunLike.congr_fun eq (QuotientGroup.mk (1 : G))
    change (↑(g * 1) : G ⧸ H) = ↑(1 : G) at atH
    simpa using QuotientGroup.eq.mp atH.symm
  exact ⟨ρ.ker, inferInstance, finite, fixes⟩

-- Right cosets Hg are labelled by the left coset g⁻¹H.
def Meets (x y : G ⧸ H) : Prop :=
  ∃ g : G, (↑g : G ⧸ H) = x ∧ (↑g⁻¹ : G ⧸ H) = y

lemma cosetMatching (K : Subgroup G) [K.Normal] [K.FiniteIndex] (sub : K ≤ H) :
    ∃ f : (G ⧸ H) ≃ (G ⧸ H), ∀ x, Meets H x (f x) := by
  let D := H ⧸ K.subgroupOf H
  let E : (G ⧸ K) ≃ (G ⧸ H) × D := Subgroup.quotientEquivProdOfLE sub
  have first (g : G) : (E (↑g : G ⧸ K)).1 = (↑g : G ⧸ H) := rfl
  let P := (E.symm.trans (Equiv.inv (G ⧸ K))).trans E
  have meets (p : (G ⧸ H) × D) : Meets H p.1 (P p).1 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E.symm p)
    have ep : E (↑g : G ⧸ K) = p := by rw [hg, E.apply_symm_apply]
    refine ⟨g, (first g).symm.trans (congrArg Prod.fst ep), ?_⟩
    change (↑g⁻¹ : G ⧸ H) = (E (E.symm p)⁻¹).1
    rw [← hg, ← QuotientGroup.mk_inv]
    exact (first _).symm
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype D := Fintype.ofFinite D
  exact matchBlocks P (Meets H) meets

/-- comb.order.common-representatives.proof. The indices are the n left
cosets. Inversion identifies the second bijection with coverage on the right. -/
theorem representatives :
    ∃ g : (G ⧸ H) → G, Function.Bijective (fun x => (↑(g x) : G ⧸ H)) ∧
      Function.Bijective (fun x => (↑(g x)⁻¹ : G ⧸ H)) := by
  obtain ⟨K, normal, finite, sub⟩ := kernelStep H
  obtain ⟨f, hf⟩ := cosetMatching H K sub
  unfold Meets at hf
  choose g left right using hf
  refine ⟨g, ?_, ?_⟩
  · simp only [left]
    exact Function.bijective_id
  · simpa only [right] using f.bijective

end Arche.Lessons.Matchings.Representatives
