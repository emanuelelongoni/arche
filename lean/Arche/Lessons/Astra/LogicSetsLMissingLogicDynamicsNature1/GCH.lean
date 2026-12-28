import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Recognition
import Arche.Lessons.Astra.ConstructibleSetsZF.Constructible

/-! The generalized continuum hypothesis assuming V = L. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.GCH
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

open Cardinal Order
open Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy (L)
open Arche.Lessons.Astra.ConstructibleSetsZF.Constructible (certificate)

lemma size (a : Ordinal.{u}) (ha : ℵ₀ ≤ a.card) : (L a).card = a.card := by
  rw [stages,Levels.stage_size a ha]

lemma all_levels (hL : ∀ x : ZFSet.{u}, ∃ a, x ∈ L a) (y : ZFSet.{u}) :
    ∃ a, y ∈ Levels.L a := by
  obtain ⟨a,m⟩ := hL y
  exact ⟨a,stages a ▸ m⟩

/-- At every limit in the conclusion of condensation the ordinal itself
is infinite. Its cardinal therefore equals that of the collapsed stage. -/
theorem early (hL : ∀ x : ZFSet.{u}, ∃ a, x ∈ L a) {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    {x : ZFSet.{u}} (hx : x ⊆ κ.ord.toZFSet) :
    (∃ b < (succ κ).ord, IsSuccLimit b ∧ b.card = κ ∧ x ∈ L b) ∧ x ∈ L (succ κ).ord := by
  have v := all_levels hL
  obtain ⟨b,hb,h,m⟩ := Recognition.condense v hk hx
  have hi := Ordinal.aleph0_le_card.mpr (Ordinal.omega0_le_of_isSuccLimit hb)
  rw [Levels.stage_size b hi] at h
  have lt : b < (succ κ).ord := Cardinal.lt_ord.mpr (h.le.trans_lt (lt_succ κ))
  refine ⟨⟨b,lt,hb,h,?_⟩,?_⟩
  · rwa [stages]
  · rw [stages]
    exact Levels.mono lt.le m

theorem continuum (hL : ∀ x : ZFSet.{u}, ∃ a, x ∈ L a) {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) : 2^κ = succ κ := by
  have sub : κ.ord.toZFSet.powerset ⊆ L (succ κ).ord :=
    fun _ m => (early hL hk (mem_powerset.mp m)).2
  have h := ZFSet.card_mono sub
  have hi : ℵ₀ ≤ (succ κ).ord.card := by rw [card_ord]; exact hk.trans (le_succ κ)
  rw [size _ hi,card_ord,ZFSet.card_powerset] at h
  apply Levels.cantor_step
  simpa using h

/-- Steps 1–4, including CH. The hypothesis and all stage conclusions use
the hierarchy of the ZF certificate. This is a semantic implication over
ZFSet, with no syntactic consistency assertion. -/
theorem gch (hL : ∀ x : ZFSet.{u}, ∃ a, x ∈ L a) :
    (ZFSet.{u} ⊨ FirstOrder.Language.set.choice) ∧
    (∀ a : Ordinal.{u}, ℵ₀ ≤ a.card → (L a).card = a.card) ∧
    (∃ σ : FirstOrder.Language.set.Sentence,
      (∀ M : ZFSet.{u}, M.Nonempty → M.IsTransitive → M ⊨ σ →
        ∃ b : Ordinal.{u}, IsSuccLimit b ∧ M = L b) ∧
      (∀ a : Ordinal.{u}, ∃ b > a, IsSuccLimit b ∧ L b ⊨ σ)) ∧
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
      (∀ x : ZFSet.{u}, x ⊆ κ.ord.toZFSet →
        (∃ b < (succ κ).ord, IsSuccLimit b ∧ b.card = κ ∧ x ∈ L b) ∧
        x ∈ L (succ κ).ord) ∧ 2^κ = succ κ) ∧
    (2 : Cardinal.{u})^ℵ₀ = ℵ_ 1 := by
  refine ⟨certificate.2.2.2.2.2.2 hL,size,?_,fun κ hk =>
    ⟨fun _ h => early hL hk h,continuum hL hk⟩,
    (continuum hL (κ := ℵ₀) le_rfl).trans succ_aleph0⟩
  have v := all_levels hL
  obtain ⟨σ,r,s,_⟩ := Recognition.step2 v
  refine ⟨σ,fun M hn ht hm => ?_,fun a => ?_⟩
  · obtain ⟨l,e⟩ := r M hn ht hm
    exact ⟨_,l,by rw [stages]; exact e⟩
  · obtain ⟨b,hb,l,t⟩ := s a
    exact ⟨b,hb,l,by rw [stages]; exact t⟩

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.GCH

