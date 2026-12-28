import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared

/-! Producing first-order formulas from bounded assertions. The same
formula works for an arbitrary transitive substructure and the universe.
No truth predicate or new symbols are added to the language. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Language
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

open FirstOrder.Language

variable {α : Type} {M : Type (u+1)} [FirstOrder.Language.set.Structure M]

/-- A presentation of the universe or of any transitive set. -/
structure Inside (i : M → ZFSet.{u}) : Prop where
  inj : Function.Injective i
  mem : ∀ a b, RelMap FirstOrder.Language.mem ![a,b] ↔ i a ∈ i b
  tr : ∀ a, ∀ b ∈ i a, ∃ c, i c = b

/-- A single formula that works in every such presentation at once. -/
def Expr (P : (α → ZFSet.{u}) → Prop) : Prop :=
  ∃ φ : FirstOrder.Language.set.Formula α, ∀ {N : Type (u+1)}
    [FirstOrder.Language.set.Structure N] (i : N → ZFSet.{u}), Inside i →
      ∀ v, φ.Realize v ↔ P (i ∘ v)

def Var (f : (α → ZFSet.{u}) → ZFSet.{u}) := ∃ j, f = fun v => v j

lemma proj (j : α) : Var.{u} (fun v => v j) := ⟨j,rfl⟩

variable {f g : (α → ZFSet.{u}) → ZFSet.{u}} {p q : (α → ZFSet.{u}) → Prop}

lemma eEq (hf : Var f) (hg : Var g) : Expr fun v => f v = g v := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  refine ⟨(Term.var a).equal (.var b), fun i h v => ?_⟩
  exact Formula.realize_equal.trans h.inj.eq_iff.symm

lemma eMem (hf : Var f) (hg : Var g) : Expr fun v => f v ∈ g v := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  refine ⟨FirstOrder.Language.mem.formula₂ (.var a) (.var b), fun i h v => ?_⟩
  exact Formula.realize_rel₂.trans (h.mem (v a) (v b))

lemma congr (hp : Expr p) (e : ∀ v, p v ↔ q v) : Expr q :=
  (show p = q from funext fun v => propext (e v)) ▸ hp

lemma eNot (hp : Expr p) : Expr fun v => ¬ p v := by
  obtain ⟨φ,h⟩ := hp
  exact ⟨φ.not, fun i k v => Formula.realize_not.trans (not_congr (h i k v))⟩

lemma eNe (hf : Var f) (hg : Var g) : Expr fun v => f v ≠ g v := eNot (eEq hf hg)

lemma eNmem (hf : Var f) (hg : Var g) : Expr fun v => f v ∉ g v := eNot (eMem hf hg)

lemma eAnd (hp : Expr p) (hq : Expr q) : Expr fun v => p v ∧ q v := by
  obtain ⟨φ,h⟩ := hp
  obtain ⟨ψ,k⟩ := hq
  exact ⟨φ ⊓ ψ,fun i t v => Formula.realize_inf.trans (and_congr (h i t v) (k i t v))⟩

lemma eOr (hp : Expr p) (hq : Expr q) : Expr fun v => p v ∨ q v := by
  obtain ⟨φ,h⟩ := hp
  obtain ⟨ψ,k⟩ := hq
  exact ⟨φ ⊔ ψ,fun i t v => Formula.realize_sup.trans (or_congr (h i t v) (k i t v))⟩

lemma eImp (hp : Expr p) (hq : Expr q) : Expr fun v => p v → q v := by
  obtain ⟨φ,h⟩ := hp
  obtain ⟨ψ,k⟩ := hq
  exact ⟨φ.imp ψ,fun i t v => Formula.realize_imp.trans (imp_congr (h i t v) (k i t v))⟩

lemma eIff (hp : Expr p) (hq : Expr q) : Expr fun v => p v ↔ q v := by
  obtain ⟨φ,h⟩ := hp
  obtain ⟨ψ,k⟩ := hq
  exact ⟨φ.iff ψ,fun i t v => Formula.realize_iff.trans (iff_congr (h i t v) (k i t v))⟩

variable {r : (α → ZFSet.{u}) → ZFSet.{u} → Prop}

lemma eEx (hf : Var f)
    (h : Expr fun w : α ⊕ Unit → ZFSet.{u} => r (fun j => w (.inl j)) (w (.inr ()))) :
    Expr fun v => ∃ a ∈ f v, r v a := by
  obtain ⟨j,rfl⟩ := hf
  obtain ⟨φ,he⟩ := eAnd (eMem (proj (.inr ())) (proj (.inl j))) h
  refine ⟨φ.iExs Unit,fun i k v => Formula.realize_iExs.trans ?_⟩
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨i (w ()),(he i k _).mp hw⟩
  · rintro ⟨a,ha,hr⟩
    obtain ⟨b,rfl⟩ := k.tr (v j) a ha
    exact ⟨fun _ => b,(he i k _).mpr ⟨ha,hr⟩⟩

lemma eAll (hf : Var f)
    (h : Expr fun w : α ⊕ Unit → ZFSet.{u} => r (fun j => w (.inl j)) (w (.inr ()))) :
    Expr fun v => ∀ a ∈ f v, r v a := by
  obtain ⟨j,rfl⟩ := hf
  obtain ⟨φ,he⟩ := eImp (eMem (proj (.inr ())) (proj (.inl j))) h
  refine ⟨φ.iAlls Unit,fun i k v => Formula.realize_iAlls.trans ?_⟩
  constructor
  · intro l a ha
    obtain ⟨b,rfl⟩ := k.tr (v j) a ha
    exact (he i k _).mp (l (fun _ => b)) ha
  · intro u w
    exact (he i k _).mpr (u (i (w ())))

/-- Composition with any tuple of variables, so the coding lemmas
can be used without expanding their definitions. -/
lemma substVars {β : Type} {P : (β → ZFSet.{u}) → Prop} (hp : Expr P) (j : β → α) :
    Expr (fun v => P (v ∘ j)) := by
  obtain ⟨φ,h⟩ := hp
  exact ⟨φ.relabel j, fun i k v => Formula.realize_relabel.trans (h i k (v ∘ j))⟩

syntax "express" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| express) => `(tactic| express [True.intro])
  | `(tactic| express [$ts,*]) => `(tactic|
    repeat' first
      | with_reducible first $[| refine $ts]*
      | with_reducible exact proj _
      | with_reducible refine eAnd ?_ ?_
      | with_reducible refine eOr ?_ ?_
      | with_reducible refine eIff ?_ ?_
      | (with_reducible refine eEx ?_ ?_); beta_reduce
      | (with_reducible refine eAll ?_ ?_); beta_reduce
      | with_reducible refine eMem ?_ ?_
      | with_reducible refine eNmem ?_ ?_
      | with_reducible refine eEq ?_ ?_
      | with_reducible refine eNe ?_ ?_
      | with_reducible refine eImp ?_ ?_
      | with_reducible refine eNot ?_)

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Language

