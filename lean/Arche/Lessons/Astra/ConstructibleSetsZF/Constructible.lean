import Arche.Lessons.Astra.ConstructibleSetsZF.Codes
import Arche.Lessons.Astra.ConstructibleSetsZF.Absolute
import Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy
import Arche.Lessons.Astra.ConstructibleSetsZF.Schemas

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Constructible
noncomputable section

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory.Reflection
open Arche.Lessons.ModelsOfSetTheory
universe u

open Hierarchy

theorem zf : Cls L.{u} ⊨ Theory.zf := by
  obtain ⟨he,h0,hp,hu,hi,hf⟩ := Simple.simple tower.{u}
  exact Theory.zf_model_iff.mpr ⟨he,h0,hp,hu,Schemas.powerSet tower,hi,hf,
    Schemas.separation tower,Schemas.replacement tower⟩

/-- Every finite list of axioms used in a deduction holds together
in arbitrarily high transitive set stages. -/
theorem finiteFragment {k : ℕ} (σ : Fin k → Language.set.Sentence)
    (hs : ∀ i, σ i ∈ Theory.zf) (a : Ordinal.{u}) :
    ∃ β > a, (L β).Nonempty ∧ (L β).IsTransitive ∧ ∀ i, L β ⊨ σ i := by
  let φ : Fin k → Σ m, Language.set.Formula (Fin m) :=
    fun i => ⟨0,(σ i).relabel Empty.elim⟩
  obtain ⟨β,_,hab,ne,r⟩ := reflection_a L (fun _ _ h => tower.mono h)
    tower.cont tower.ne φ a
  refine ⟨β,hab,ne,tower.tr β,fun i => ?_⟩
  have aux (M : Type (u+1)) [Language.set.Structure M] (v : Fin 0 → M) :
      (φ i).2.Realize v ↔ M ⊨ σ i := by
    refine Formula.realize_relabel.trans ?_
    rw [Subsingleton.elim (v ∘ Empty.elim) default]
    rfl
  rw [← aux (L β) Fin.elim0,r,aux]
  exact zf.realize_of_mem _ (hs i)

/-- The semantic part of the proof. Neither the internal coding of a uniform
truth table nor a syntactic transformation of deductions is asserted here. -/
theorem certificate :
    (Cls L.{u} ⊨ Theory.zf) ∧
    (∀ x : Cls L.{u}, set.isOrdinalFormula.Realize ![x] ↔ ∃ α, Codes.ord tower α = x) ∧
    (∃! f : Ordinal.{u} → Cls L, Absolute.Recursion f) ∧
    (∀ f : Ordinal.{u} → Cls L, Absolute.Recursion f →
      ∀ x : Cls L, ∃ α, x.val ∈ (f α).val) ∧
    (∀ α : Ordinal.{u}, IsWellOrder (L α)
      (fun x y => (Order.globalOrder tower).rel (incl L α x) (incl L α y))) ∧
    (∀ α (x y : Cls L.{u}), x.val ∈ L α → y.val ∉ L α → (Order.globalOrder tower).rel x y) ∧
    ((∀ x : ZFSet.{u}, ∃ α, x ∈ L α) → ZFSet.{u} ⊨ Language.set.choice) :=
  ⟨zf,Codes.ordinals tower,(Absolute.exhaust tower).1,(Absolute.exhaust tower).2,
    Order.step5 tower⟩


end
end Arche.Lessons.Astra.ConstructibleSetsZF.Constructible
