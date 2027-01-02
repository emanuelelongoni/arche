import Arche.Lessons.Astra.ConstructibleSetsZF.Shared
import Mathlib.ModelTheory.Encoding
import Mathlib.Data.List.Shortlex

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Order
noncomputable section

open ZFSet FirstOrder Language Shared
open Arche.Lessons.ModelsOfSetTheory.Reflection
universe u

/-! A formula is numbered by its finite syntax, with its number of parameter
slots included. The set language has no function symbols and only membership. -/
local instance : Encodable (Σ i, Language.set.Functions i) :=
  Encodable.ofLeftInjection (fun _ => (0 : ℕ)) (fun _ => none)
    (by rintro ⟨i,f⟩; exact Empty.elim f)

local instance : Encodable (Σ i, Language.set.Relations i) :=
  Encodable.ofLeftInjection (fun _ => (0 : ℕ)) (fun _ => some ⟨2,setRel.mem⟩)
    (by rintro ⟨i,f⟩; cases f; rfl)

abbrev Form (n : ℕ) := Language.set.Formula (Fin n ⊕ Fin 1)

def number (n : ℕ) (φ : Form n) : ℕ :=
  Encodable.encode (n, Encodable.encode φ.listEncode)

lemma number_inj (n : ℕ) (φ ψ : Form n) (h : number n φ = number n ψ) : φ = ψ := by
  have eq := Encodable.encode_injective (Prod.mk.inj (Encodable.encode_injective h)).2
  have e : (⟨0,φ⟩ : Σ k, Language.set.BoundedFormula (Fin n ⊕ Fin 1) k) = ⟨0,ψ⟩ :=
    BoundedFormula.listEncode_sigma_injective eq
  exact eq_of_heq (Sigma.mk.inj e).2

def Codes (A x : ZFSet.{u}) (c : ℕ × List A) : Prop :=
  ∃ (n : ℕ) (φ : Form n) (p : Fin n → A),
    c = (number n φ, List.ofFn p) ∧
    ∀ a : A, a.val ∈ x ↔ φ.Realize (Sum.elim p (fun _ => a))

lemma has_code {A x : ZFSet.{u}} (h : Defined A x) : {c | Codes A x c}.Nonempty := by
  obtain ⟨s,_,hs⟩ := Set.definable_iff_finitely_definable.mp h.2
  obtain ⟨φ,hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
  let e := Fintype.equivFin (s : Set A)
  let p := fun i => (e.symm i).val
  let f := Sum.map e (id : Fin 1 → Fin 1)
  refine ⟨_, _, φ.relabel f, p, rfl, fun a => ?_⟩
  have eq : a.val ∈ x ↔ φ.Realize (Sum.elim (↑) (fun _ => a)) :=
    Set.ext_iff.mp hφ (fun _ => a)
  rw [eq,Formula.realize_relabel]
  apply iff_of_eq
  apply congrArg φ.Realize
  funext i
  cases i <;> simp [f,p]

lemma code_unique {A x y : ZFSet.{u}} (hx : x ⊆ A) (hy : y ⊆ A) {c : ℕ × List A}
    (h : Codes A x c) (k : Codes A y c) : x = y := by
  obtain ⟨n,φ,p,rfl,hp⟩ := h
  obtain ⟨m,ψ,q,e,hq⟩ := k
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  obtain rfl := (Prod.mk.inj (Encodable.encode_injective e₁)).1
  obtain rfl := number_inj n φ ψ e₁
  obtain rfl := List.ofFn_injective e₂
  exact ZFSet.ext fun a => ⟨fun ha => (hq ⟨a,hx ha⟩).mpr ((hp ⟨a,hx ha⟩).mp ha),
    fun ha => (hp ⟨a,hy ha⟩).mpr ((hq ⟨a,hy ha⟩).mp ha)⟩

structure WO (X : Type*) where
  rel : X → X → Prop
  wo : IsWellOrder X rel

def pull {X Y : Type*} (d : WO Y) (f : X → Y) (hf : Function.Injective f) : WO X where
  rel := InvImage d.rel f
  wo := by
    let := d.wo
    exact { toTrichotomous := InvImage.trichotomous hf, wf := InvImage.wf _ d.wo.wf }

def pairs {X : Type*} (d : WO X) : WO (ℕ × List X) where
  rel := Prod.Lex (· < ·) (List.Shortlex d.rel)
  wo := by
    let := d.wo
    let : IsWellOrder (List X) (List.Shortlex d.rel) := { wf := List.Shortlex.wf d.wo.wf }
    infer_instance


variable {W : Ordinal.{u} → ZFSet.{u}} (T : Tower W)

/-- The first definition of a constructible set uses parameters from its birth stage. -/
def birth (T : Tower W) (x : Cls W) : Ordinal.{u} :=
  wellFounded_lt.min {α | x.val ∈ W (α + 1)}
    (by obtain ⟨α,h⟩ := x.property; exact ⟨α,T.mono (le_self_add) h⟩)

lemma born (x : Cls W) : x.val ∈ W (birth T x + 1) :=
  wellFounded_lt.min_mem {α | x.val ∈ W (α + 1)} (by
    obtain ⟨α,h⟩ := x.property; exact ⟨α,T.mono le_self_add h⟩)

lemma birth_lt (x : Cls W) (α : Ordinal.{u}) : birth T x < α ↔ x.val ∈ W α := by
  constructor
  · intro h
    exact T.mono (_root_.Order.succ_le_of_lt h) (born T x)
  intro h
  induction α using Ordinal.limitRecOn with
  | zero => rw [T.zero] at h; exact (notMem_empty _ h).elim
  | add_one α _ =>
    have H : birth T x ≤ α := WellFoundedLT.min_le (s := {β | x.val ∈ W (β + 1)}) h
    exact H.trans_lt (lt_add_one _)
  | limit α hα ih =>
    obtain ⟨β,hβ,h⟩ := (T.cont _ hα _).mp h
    exact (ih β hβ h).trans hβ

abbrev Layer (T : Tower W) (α : Ordinal.{u}) := {x : Cls W // birth T x = α}

lemma defined_new (α : Ordinal.{u}) (x : Layer T α) : Defined (W α) x.val.val :=
  (T.next α _).mp (by have h := born T x.val; rw [x.property] at h; exact h)

/-- Take the least defining pair in the product of the formula numbering
and the shortlex order on lists of parameters. -/
def first (α : Ordinal.{u}) (d : WO (W α)) (x : Layer T α) : ℕ × List (W α) :=
  (pairs d).wo.wf.min {c | Codes (W α) x.val.val c} (has_code (defined_new T α x))

def added (α : Ordinal.{u}) (d : WO (W α)) : WO (Layer T α) :=
  pull (pairs d) (first T α d) (by
    intro x y he
    have hc (z : Layer T α) : Codes (W α) z.val.val (first T α d z) :=
      (pairs d).wo.wf.min_mem {c | Codes (W α) z.val.val c} (has_code (defined_new T α z))
    have hx := hc x
    rw [he] at hx
    exact Subtype.ext (Subtype.ext (code_unique (defined_new T α x).1
      (defined_new T α y).1 hx (hc y))))

def pieces {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {F : ι → Type*}
    (d : (i : ι) → WO (F i)) : WO (Σ' i, F i) where
  rel := PSigma.Lex (· < ·) (fun i => (d i).rel)
  wo := {
    wf := wellFounded_lt.psigma_lex (fun i => (d i).wo.wf)
    trichotomous := by
      rintro ⟨i,x⟩ ⟨j,y⟩ h k
      obtain rfl : i = j := le_antisymm (le_of_not_gt fun a => k (.left y x a))
        (le_of_not_gt fun a => h (.left x y a))
      obtain rfl := (d i).wo.trichotomous x y (fun a => h (.right i a)) (fun a => k (.right i a))
      rfl
  }

/-- At a limit stage this takes the union of the earlier initial segments. -/
def assemble (α : Ordinal.{u}) (d : ∀ β < α, WO (Layer T β)) : WO (W α) :=
  pull (pieces (F := fun β : Set.Iio α => Layer T β.val) (fun β => d β.val β.property))
    (fun x => ⟨⟨birth T (incl W α x), (birth_lt T _ α).mpr x.property⟩,incl W α x,rfl⟩)
    (by intro x y h; exact Subtype.ext (congrArg (fun z => z.2.val.val) h))

def layers (T : Tower W) : ∀ α, WO (Layer T α) :=
  wellFounded_lt.fix fun α rec => added T α (assemble T α rec)

def globalOrder (T : Tower W) : WO (Cls W) :=
  pull (pieces (layers T)) (fun x => ⟨birth T x,x,rfl⟩)
    (by intro x y h; exact congrArg (fun z => z.2.val) h)

/-- The order used to assign ranks to new elements is precisely the
restriction of the resulting global order to earlier elements. -/
lemma earlier (α : Ordinal.{u}) (x y : W α) :
    (assemble T α (fun β _ => layers T β)).rel x y ↔
      (globalOrder T).rel (incl W α x) (incl W α y) := by
  let R := assemble T α (fun β _ => layers T β)
  let S := globalOrder T
  have fwd (x y : W α) (h : R.rel x y) : S.rel (incl W α x) (incl W α y) := by
    let i := fun z : (Σ' β : Set.Iio α, Layer T β.val) =>
      (⟨z.1.val,z.2⟩ : Σ' β, Layer T β)
    have lift (z w : Σ' β : Set.Iio α, Layer T β.val)
        (k : PSigma.Lex (· < ·) (fun β => (layers T β.val).rel) z w) :
        (pieces (layers T)).rel (i z) (i w) := by
      cases k with
      | left _ _ h => exact .left _ _ h
      | right _ h => exact .right _ h
    exact lift ⟨⟨birth T (incl W α x), (birth_lt T _ α).mpr x.property⟩,incl W α x,rfl⟩
      ⟨⟨birth T (incl W α y), (birth_lt T _ α).mpr y.property⟩,incl W α y,rfl⟩ h
  refine ⟨fwd x y,fun h => ?_⟩
  let _ := R.wo
  let _ := S.wo
  rcases trichotomous_of R.rel x y with q|rfl|q
  · exact q
  · exact (irrefl_of S.rel _ h).elim
  · exact (asymm_of S.rel h (fwd y x q)).elim

lemma recursion (α : Ordinal.{u}) :
    layers T α = added T α (assemble T α (fun β _ => layers T β)) := by
  unfold layers
  rw [WellFounded.fix_eq]

theorem choice_of_order (d : WO ZFSet.{u}) : ZFSet.{u} ⊨ Language.set.choice := by
  simp only [Language.set.realize_choice, ZFSet.relMap_mem,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  intro F hne hdisj
  let pick (x : F) := d.wo.wf.min {z | z ∈ x.val} (hne x.val x.property)
  have mem (x : F) : pick x ∈ x.val :=
    d.wo.wf.min_mem {z | z ∈ x.val} (hne x.val x.property)
  refine ⟨ZFSet.range pick,fun x hx =>
    ⟨pick ⟨x,hx⟩,⟨mem_range_self (⟨x,hx⟩ : F),mem ⟨x,hx⟩⟩,?_⟩⟩
  rintro z ⟨hz,hx'⟩
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hz
  have eq : y = ⟨x,hx⟩ := Subtype.ext (hdisj _ _ y.property hx ⟨_,mem y,hx'⟩)
  exact congrArg pick eq

theorem step5 :
    (∀ α, IsWellOrder (W α) (fun x y => (globalOrder T).rel (incl W α x) (incl W α y))) ∧
    (∀ α (x y : Cls W), x.val ∈ W α → y.val ∉ W α → (globalOrder T).rel x y) ∧
    ((∀ x, ∃ α, x ∈ W α) → ZFSet.{u} ⊨ Language.set.choice) := by
  refine ⟨fun α => (pull (globalOrder T) (incl W α) (incl W α).injective).wo,?_,?_⟩
  · intro α x y hx hy
    exact PSigma.Lex.left (β := Layer T) (r := (· < ·)) (s := fun i => (layers T i).rel)
      (a₁ := birth T x) (a₂ := birth T y) ⟨x,rfl⟩ ⟨y,rfl⟩
      (((birth_lt T x α).mpr hx).trans_le (le_of_not_gt (mt (birth_lt T y α).mp hy)))
  · intro all
    exact choice_of_order (pull (globalOrder T) (fun x => ⟨x,all x⟩)
      (fun x y h => congrArg (fun z : Cls W => z.val) h))

end
end Arche.Lessons.Astra.ConstructibleSetsZF.Order
