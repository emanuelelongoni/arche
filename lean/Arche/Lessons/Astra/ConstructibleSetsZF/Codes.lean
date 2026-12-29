import Arche.Lessons.Astra.ConstructibleSetsZF.Order
import Arche.Lessons.Astra.ConstructibleSetsZF.Simple
import TauCeti.ModelTheory.SetTheory.Ordinal

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Codes
noncomputable section

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory.Reflection
open Arche.Lessons.ModelsOfSetTheory
universe u

open Shared
variable {W : Ordinal.{u} → ZFSet.{u}} (T : Tower W)

def inclusion (W : Ordinal.{u} → ZFSet.{u}) : Cls W ↪[Language.set] ZFSet.{u} where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel' := by rintro _ ⟨⟩ x; rfl

include T in
theorem ordinal (x : Cls W) : set.isOrdinalFormula.Realize ![x] ↔ x.val.IsOrdinal := by
  have h := set.isDeltaZero_isOrdinalFormula.realize_embedding (inclusion W)
    (fun a y hy => ⟨⟨y,Simple.elem T (x := a) hy⟩,rfl⟩) (v := ![x]) (xs := default)
  have he : inclusion W ∘ (default : Fin 0 → Cls W) = default := Subsingleton.elim _ _
  rw [he] at h
  exact h.symm.trans (ZFSet.realize_isOrdinalFormula (inclusion W ∘ ![x]))

def ord (α : Ordinal.{u}) : Cls W := ⟨α.toZFSet,_,Simple.ord_mem T α⟩

theorem ordinals (x : Cls W) :
    set.isOrdinalFormula.Realize ![x] ↔ ∃ α, ord T α = x := by
  rw [ordinal T,isOrdinal_iff_mem_range_toZFSet]
  exact ⟨fun ⟨α,h⟩ => ⟨α,Subtype.ext h⟩,fun ⟨α,h⟩ => ⟨α,congrArg Subtype.val h⟩⟩

include T in
lemma unordered {a b : ZFSet.{u}} (ha : ∃ α, a ∈ W α) (hb : ∃ β, b ∈ W β) :
    ∃ γ, ({a,b} : ZFSet) ∈ W γ := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨β,hβ⟩ := hb
  exact ⟨_, Simple.pair_mem T (T.mono (le_max_left α β) hα) (T.mono (le_max_right α β) hβ)⟩

include T in
lemma ordered {a b : ZFSet.{u}} (ha : ∃ α, a ∈ W α) (hb : ∃ β, b ∈ W β) :
    ∃ γ, pair a b ∈ W γ :=
  unordered T (by simpa using unordered T ha ha) (unordered T ha hb)

def tuple : List (Cls W) → ZFSet.{u}
  | [] => ∅
  | x :: l => pair x.val (tuple l)

include T in
theorem tuple_mem (l : List (Cls W)) : ∃ α, tuple l ∈ W α := by
  induction l with
  | nil => simpa [tuple,ord,Ordinal.toZFSet_zero] using (ord T 0).property
  | cons x l ih => exact ordered T x.property ih

include T in
theorem code_mem {n : ℕ} (φ : Order.Form n) (p : Fin n → Cls W) :
    ∃ α, pair (Ordinal.toZFSet (Order.number n φ)) (tuple (List.ofFn p)) ∈ W α :=
  ordered T (ord T (Order.number n φ)).property (tuple_mem T _)


end
end Arche.Lessons.Astra.ConstructibleSetsZF.Codes
