import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Hull
import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Separation

namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Reflection

open ZFSet FirstOrder Language Cardinal Order
open Arche.Lessons.ModelsOfSetTheory.Reflection Levels

universe u

/-- Every sentence true in the constructible class reflects to arbitrarily high levels.
This does not construct the sentence characterizing levels in the condensation argument. -/
theorem reflect (σ : Language.set.Sentence) (h : Cls L.{u} ⊨ σ) (α : Ordinal.{u}) :
    ∃ β > α, IsSuccLimit β ∧ L β ⊨ σ := by
  have hne : Nonempty (Cls L.{u}) :=
    ⟨⟨(0 : Ordinal).toZFSet,1,ordinals _
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one)⟩⟩
  let e : Empty → Fin 0 := Empty.elim
  obtain ⟨β,hb,hβ,_,hr⟩ := reflection_a L (fun _ _ h => mono h)
    (fun _ ho x => ⟨continuous ho x, fun ⟨_,h,m⟩ => mono h.le m⟩)
    hne (k:=1) (fun _ => ⟨0,σ.relabel e⟩) α
  refine ⟨β,hβ,hb,?_⟩
  have H : (σ.relabel e).Realize (Fin.elim0 : Fin 0 → L β) ↔
      (σ.relabel e).Realize (incl L β ∘ Fin.elim0) := hr 0 _
  rw [Formula.realize_relabel,Formula.realize_relabel,
    Subsingleton.elim (Fin.elim0 ∘ e : Empty → L β) default,
    Subsingleton.elim ((incl L β ∘ Fin.elim0) ∘ e) default] at H
  exact H.mpr h

/-- With any constructible subset of an infinite cardinal, a small transitive model
of a given true sentence containing that subset. -/
theorem small_model (σ : Language.set.Sentence) (h : Cls L.{u} ⊨ σ)
    {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) {x : ZFSet.{u}} (hx : x ⊆ κ.ord.toZFSet)
    (hc : ∃ α, x ∈ L α) :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧ M.card = κ ∧ x ∈ M ∧ M ⊨ σ := by
  obtain ⟨α,ha⟩ := hc
  obtain ⟨β,hβ,_,hs⟩ := reflect σ h (max α κ.ord)
  have hk' : Infinite κ.ord.toZFSet := by
    rw [← aleph0_le_mk_iff,cardinalMk_coe_sort]
    simpa using hk
  obtain ⟨M,ht,he,hm,hr⟩ := Hull.down (transitive β)
    (isOrdinal_toZFSet κ.ord).isTransitive
    (fun _ hw => mono ((le_max_right _ _).trans hβ.le) (ordinals _ hw)) hx
    (mono ((le_max_left _ _).trans hβ.le) ha)
  refine ⟨M,ht,?_,hm,(hr σ).mpr hs⟩
  simpa [cardinalMk_coe_sort] using he

end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Reflection
