import Arche.Lessons.Astra.ConstructibleSetsZF.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Absolute
noncomputable section

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory.Reflection
open Arche.Lessons.ModelsOfSetTheory
universe u
open Shared _root_.Order

variable {W : Ordinal.{u} → ZFSet.{u}} (T : Tower W)

/-- The domain of the set structure on a, with variables ranging in the class. -/
def Domain (a : Cls W) := {x : Cls W // x.val ∈ a.val}

instance (a : Cls W) : Language.set.Structure (Domain a) where
  RelMap | .mem => fun x => (x 0).1.val ∈ (x 1).1.val

include T in
lemma down {a : Cls W} {x : ZFSet.{u}} (h : x ∈ a.val) : ∃ α, x ∈ W α := by
  obtain ⟨α,ha⟩ := a.property
  exact ⟨α,(T.tr α).mem_trans h ha⟩

def outside (a : Cls W) : Domain a ≃[Language.set] a.val where
  toFun x := ⟨x.1.val,x.2⟩
  invFun x := ⟨⟨x.val,down T (a := a) x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel' := by rintro _ ⟨⟩ x; rfl

/-- All formula truth values, including those with quantifiers, agree. -/
theorem truth (a : Cls W) {ι : Type*} (φ : Language.set.Formula ι) (v : ι → Domain a) :
    φ.Realize (outside T a ∘ v) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (outside T a) φ

private lemma pull {X Y : Type*} [Language.set.Structure X] [Language.set.Structure Y]
    (e : X ≃[Language.set] Y) {s : Set (Fin 1 → Y)}
    (h : Set.univ.Definable Language.set s) :
    Set.univ.Definable Language.set {v : Fin 1 → X | e ∘ v ∈ s} := by
  obtain ⟨φ,rfl⟩ := Set.definable_iff_exists_formula_sum.mp h
  let c : ↥(Set.univ : Set Y) → ↥(Set.univ : Set X) :=
    fun y => ⟨e.symm y.val,Set.mem_univ _⟩
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel (Sum.map c id),?_⟩
  ext v
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  have eq : Sum.elim Subtype.val (e ∘ v) =
      e ∘ (Sum.elim Subtype.val v ∘ Sum.map c id) := by
    funext j
    cases j <;> simp [c]
  rw [eq,StrongHomClass.realize_formula]

def relativeDef (a x : Cls W) : Prop :=
  (∀ y : Cls W, y.val ∈ x.val → y.val ∈ a.val) ∧
  Set.univ.Definable Language.set {v : Fin 1 → Domain a | (v 0).1.val ∈ x.val}

include T in
theorem absolute (a x : Cls W) : relativeDef a x ↔ Defined a.val x.val := by
  constructor
  · intro h
    exact ⟨fun y hy => h.1 ⟨y,down T (a := x) hy⟩ hy,pull (outside T a).symm h.2⟩
  · intro h
    exact ⟨fun _ hy => h.1 hy,pull (outside T a) h.2⟩

def Recursion (f : Ordinal.{u} → Cls W) : Prop :=
  (∀ x : Cls W, x.val ∉ (f 0).val) ∧
  (∀ α (x : Cls W), x.val ∈ (f (α+1)).val ↔ relativeDef (f α) x) ∧
  (∀ l, IsSuccLimit l → ∀ x : Cls W, x.val ∈ (f l).val ↔ ∃ α < l, x.val ∈ (f α).val)

def stages (α : Ordinal.{u}) : Cls W := ⟨W α,α+1,T.self α⟩

theorem rec_stages : Recursion (stages T) := by
  refine ⟨fun x => ?_,fun α x => ?_,fun l hl x => T.cont l hl x.val⟩
  · change x.val ∉ W 0
    simp [T.zero]
  · exact (T.next α x.val).trans (absolute T (stages T α) x).symm

include T in
lemma ext_cls {a b : Cls W} (h : ∀ x : Cls W, x.val ∈ a.val ↔ x.val ∈ b.val) : a = b := by
  apply Subtype.ext
  exact ZFSet.ext fun x => ⟨fun hx => (h ⟨x,down T (a := a) hx⟩).mp hx,
    fun hx => (h ⟨x,down T (a := b) hx⟩).mpr hx⟩

theorem agree {f : Ordinal.{u} → Cls W} (hf : Recursion f) : f = stages T := by
  funext α
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ext_cls T fun x => iff_of_false (hf.1 x) ((rec_stages T).1 x)
  | add_one α ih =>
    apply ext_cls T
    intro x
    rw [hf.2.1,(rec_stages T).2.1,ih]
  | limit l hl ih =>
    apply ext_cls T
    intro x
    rw [hf.2.2 l hl,(rec_stages T).2.2 l hl]
    exact exists_congr fun α => and_congr_right fun h => by rw [ih α h]

include T in
/-- At the level of semantic recursion, the relative hierarchy exhausts the class.
The formula syntax and ordinal indices here are external. -/
theorem exhaust :
    (∃! f : Ordinal.{u} → Cls W, Recursion f) ∧
    ∀ f : Ordinal.{u} → Cls W, Recursion f → ∀ x : Cls W, ∃ α, x.val ∈ (f α).val := by
  refine ⟨⟨stages T,rec_stages T,fun _ h => agree T h⟩,fun f hf x => ?_⟩
  rw [agree T hf]
  exact x.property


end
end Arche.Lessons.Astra.ConstructibleSetsZF.Absolute
