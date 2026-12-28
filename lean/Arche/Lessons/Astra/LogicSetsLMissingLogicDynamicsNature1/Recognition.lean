import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Syntax
import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Reflection

/-! Pass the sentence through reflection, downward Löwenheim–Skolem
and Mostowski collapse. The presentation of the small model includes
only membership. its language has no symbols naming L, Def or truth. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Recognition
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Language Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.History
open Arche.Lessons.ModelsOfSetTheory.Reflection (Cls)
open Levels

theorem sentence : ∃ σ : FirstOrder.Language.set.Sentence, ∀ {N : Type (u+1)}
    [FirstOrder.Language.set.Structure N] (i : N → ZFSet.{u}), Inside i →
      (N ⊨ σ ↔ ∀ x : N, ∃ X : N, Witness (i x) (i X)) := by
  obtain ⟨φ,h⟩ := Syntax.eWitness.{u} (α := (Empty ⊕ Unit) ⊕ Unit)
    (.inl (.inr ())) (.inr ())
  refine ⟨(φ.iExs Unit).iAlls Unit,fun {N} _ i k => ?_⟩
  rw [Sentence.Realize,Formula.realize_iAlls]
  simp only [Formula.realize_iExs]
  constructor
  · intro l x
    obtain ⟨w,hw⟩ := l (fun _ => x)
    exact ⟨w (),(h i k _).mp hw⟩
  · intro l v
    obtain ⟨X,hX⟩ := l (v ())
    exact ⟨fun _ => X,(h i k _).mpr hX⟩

lemma inside_cls : Inside (fun x : Cls L.{u} => x.val) := by
  refine ⟨fun _ _ h => Subtype.ext h,fun _ _ => Iff.rfl,fun x y hy => ?_⟩
  obtain ⟨a,hx⟩ := x.property
  exact ⟨⟨y,a,(transitive a).mem_trans hy hx⟩,rfl⟩

lemma inside_set {M : ZFSet.{u}} (ht : M.IsTransitive) : Inside (fun x : M => x.val) :=
  ⟨Subtype.val_injective,fun _ _ => Iff.rfl,fun x y hy => ⟨⟨y,ht.mem_trans hy x.property⟩,rfl⟩⟩

/-- Step 2. A single sentence in the original language of membership
recognizes stages, and holds in arbitrarily high limit stages. -/
theorem step2 (hL : ∀ x : ZFSet.{u}, ∃ a, x ∈ L a) :
    ∃ σ : FirstOrder.Language.set.Sentence,
      (∀ M : ZFSet.{u}, M.Nonempty → M.IsTransitive → M ⊨ σ →
        Order.IsSuccLimit M.rank ∧ M = L M.rank) ∧
      (∀ a : Ordinal.{u}, ∃ b > a, Order.IsSuccLimit b ∧ L b ⊨ σ) ∧
      Cls L.{u} ⊨ σ := by
  obtain ⟨σ,h⟩ := sentence.{u}
  have true_in_L : Cls L.{u} ⊨ σ := by
    apply (h _ inside_cls).mpr
    intro x
    obtain ⟨a,hx⟩ := x.property
    obtain ⟨X,hX⟩ := exists_witness hx
    exact ⟨⟨X,hL X⟩,hX⟩
  refine ⟨σ,?_,Reflection.reflect σ true_in_L,true_in_L⟩
  intro M hn ht hm
  refine recognize ht hn (fun x hx => ?_)
  obtain ⟨X,hX⟩ := (h _ (inside_set ht)).mp hm ⟨x,hx⟩
  exact ⟨X.val,X.property,hX⟩

/-- The substructure contains every element of κ, as well as x.
The collapse therefore fixes x and the sentence identifies the image. -/
theorem condense (hL : ∀ x : ZFSet.{u}, ∃ a, x ∈ L a) {κ : Cardinal.{u}}
    (hk : Cardinal.aleph0 ≤ κ) {x : ZFSet.{u}} (hx : x ⊆ κ.ord.toZFSet) :
    ∃ b : Ordinal.{u}, Order.IsSuccLimit b ∧ (L b).card = κ ∧ x ∈ L b := by
  obtain ⟨σ,recog,_,t⟩ := step2 hL
  obtain ⟨M,ht,he,m,h⟩ := Reflection.small_model σ t hk hx (hL x)
  obtain ⟨l,e⟩ := recog M ⟨x,m⟩ ht h
  exact ⟨M.rank,l,by rw [← e]; exact he,by rw [← e]; exact m⟩

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Recognition

