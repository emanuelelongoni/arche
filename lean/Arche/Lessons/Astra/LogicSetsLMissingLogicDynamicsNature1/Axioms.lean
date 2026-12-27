import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Separation
import Arche.Lessons.ModelsOfSetTheory.Reflection

namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Axioms
open ZFSet FirstOrder Language Structure Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.ModelsOfSetTheory.Reflection Levels
universe u
noncomputable section

abbrev K := Cls L.{u}

def stage (a : Ordinal.{u}) : K := by
  refine ⟨L a,a+1,?_⟩
  rw [succ_L]
  exact mem_Def.mpr ⟨subset_rfl,(Dfb.const True).congr fun v => iff_true_intro (v 0).2⟩

lemma bound {I : Type*} [Small.{u} I] (f : I → K.{u}) :
    ∃ β, ∀ i, (f i).1 ∈ L β := by
  choose a ha using fun i => (f i).property
  obtain ⟨β,hβ⟩ := Ordinal.bddAbove_of_small (s := Set.range a)
  exact ⟨β, fun i => Levels.mono (hβ ⟨i,rfl⟩) (ha i)⟩

def elt {x : ZFSet.{u}} {y : K.{u}} (h : x ∈ y.1) : K.{u} :=
  ⟨x,y.2.imp fun a ha => (transitive a).mem_trans h ha⟩

def ord (a : Ordinal.{u}) : K.{u} :=
  ⟨a.toZFSet,a+1,ordinals _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one _))⟩

lemma rel (x y : K.{u}) : RelMap Language.mem ![x,y] ↔ x.1 ∈ y.1 := Iff.rfl

lemma power (x : K.{u}) : ∃ y : K.{u}, ∀ z : K.{u},
    (∀ w : K.{u}, w.1 ∈ z.1 → w.1 ∈ x.1) → z.1 ∈ y.1 := by
  let I := {a : powerset x.val // ∃ β, a.val ∈ L β}
  let f : I → K.{u} := fun a => ⟨a.val.val,a.property⟩
  obtain ⟨β,hβ⟩ := bound f
  refine ⟨stage β,fun z hz => ?_⟩
  have sub : z.1 ⊆ x.1 := fun _ h => hz (elt (y := z) h) h
  exact hβ ⟨⟨z.1,mem_powerset.mpr sub⟩,z.property⟩

theorem zf (sep : ∀ (n : ℕ) (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
    K.{u} ⊨ Language.set.separation φ) : K.{u} ⊨ Theory.zf := by
  simp only [Theory.zf_model_iff, set.realize_extensionality, set.realize_emptySet,
    set.realize_pairing, set.realize_union, set.realize_powerSet, set.realize_infinity,
    set.realize_replacement,rel]
  refine ⟨fun x y h => ?_,?_,fun x y => ?_,fun F => ?_,power,?_,
    set.realize_foundation_of_wellFounded (InvImage.wf Subtype.val mem_wf),sep,?_⟩
  · apply Subtype.ext
    exact ZFSet.ext fun z => ⟨fun hz => (h (elt (y := x) hz)).mp hz,
      fun hz => (h (elt (y := y) hz)).mpr hz⟩
  · exact ⟨ord 0,fun y => by simp [ord]⟩
  · obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    exact ⟨stage (max a b),Levels.mono (le_max_left _ _) ha,Levels.mono (le_max_right _ _) hb⟩
  · obtain ⟨a,ha⟩ := F.property
    exact ⟨stage a,fun Y x hx hY => (transitive a).mem_trans hx ((transitive a).mem_trans hY ha)⟩
  · refine ⟨ord Ordinal.omega0,⟨ord 0,Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos,
      fun z => by simp [ord]⟩,fun y hy => ?_⟩
    obtain ⟨a,ha,e⟩ := Ordinal.mem_toZFSet_iff.mp hy
    refine ⟨ord (a+1),Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.isSuccLimit_omega0.succ_lt ha),
      fun z => ?_⟩
    rw [show (ord (a+1)).val = insert y.val y.val by simp [ord,e],
      mem_insert_iff,or_comm]
    exact or_congr_right ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro n φ v A h
    let f : A.val → K.{u} := fun x => (h (elt (y := A) x.property) x.property).choose
    obtain ⟨β,hβ⟩ := bound f
    exact ⟨stage β,fun x hx => ⟨f ⟨x.val,hx⟩,hβ ⟨x.val,hx⟩,(h x hx).choose_spec.1⟩⟩

/-- External satisfaction by the constructible class in Lean. -/
theorem semantic_zf : Cls L.{u} ⊨ Theory.zf := zf Separation.separation

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Axioms
