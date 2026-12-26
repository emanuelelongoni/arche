import Arche.Lessons.GroupProofs.FreePresentations1.Shared
import Mathlib

namespace Arche.Lessons.Astra.FreeVonDyck1.Homs

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open scoped commutatorElement
open Arche.Lessons.GroupProofs.FreePresentations1.Shared (surjective_val mem_generated)


universe u v
variable {X : Type u} {H : Type v} [Group H] {R : Set (Word X)}

/-- Read off the images of the generators. -/
def restrict (f : Pres R →* H) : {φ : X → H // ∀ r ∈ R, val φ r = 1} :=
  ⟨fun x => f (gen R x), fun _ hr => by
    rw [← map_val]
    exact (congrArg f (bar_relator hr)).trans (map_one f)⟩

theorem bijection (R : Set (Word X)) (H : Type v) [Group H] :
    Function.Bijective (restrict (R := R) (H := H)) := by
  constructor
  · intro f g h
    apply hom_ext
    intro x
    exact congrFun (congrArg Subtype.val h) x
  · rintro ⟨φ,hφ⟩
    refine ⟨dyck φ hφ, Subtype.ext ?_⟩
    exact funext (dyck_gen φ hφ)

lemma generated (f : Pres R →* H) : Function.Surjective f ↔
    Subgroup.closure (Set.range (restrict f).val) = ⊤ := by
  constructor
  · intro hf
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨g,rfl⟩ := hf x
    obtain ⟨w,rfl⟩ := bar_surjective R g
    rw [bar, map_val]
    change val (restrict f).val w ∈ Subgroup.closure (Set.range (restrict f).val)
    induction w with
    | nil => exact Subgroup.one_mem _
    | cons l w ih =>
      rw [val_cons]
      apply Subgroup.mul_mem _ _ ih
      cases l.2
      · exact Subgroup.inv_mem _ (mem_generated _ _)
      · exact mem_generated _ _
  · intro hg x
    obtain ⟨w,rfl⟩ := surjective_val hg x
    exact ⟨bar R w, map_val f _ _⟩

section Additive
variable {B : Type v} [AddCommGroup B] [Fintype X] [DecidableEq X]

/-- Count positive and inverse letters in the original, possibly unreduced word. -/
def exponent (w : Word X) (x : X) : ℤ :=
  (w.count (x,true) : ℤ) - w.count (x,false)

omit [Fintype X] in
lemma exponent_cons (x : X) (b : Bool) (w : Word X) (z : X) :
    exponent ((x,b)::w) z =
      (if x = z then (if b then (1:ℤ) else -1) else 0) + exponent w z := by
  by_cases e : x = z
  · subst z
    cases b <;> simp [exponent] <;> omega
  · cases b <;> simp [exponent, e]

theorem evaluate (φ : X → B) (w : Word X) :
    (val (fun x => Multiplicative.ofAdd (φ x)) w).toAdd =
      ∑ i, exponent w i • φ i := by
  induction w with
  | nil => simp [exponent]
  | cons l w ih =>
    obtain ⟨x,b⟩ := l
    rw [val_cons, toAdd_mul, ih]
    simp_rw [exponent_cons, add_smul, Finset.sum_add_distrib]
    cases b <;> simp [ite_smul]

theorem linear_system (R : Set (Word X)) (φ : X → B) :
    (∀ r ∈ R, val (fun x => Multiplicative.ofAdd (φ x)) r = 1) ↔
      ∀ r ∈ R, ∑ i, exponent r i • φ i = 0 := by
  simp_rw [← evaluate]
  rfl

end Additive

/-- Adjoin all generator commutators as literal relator words. -/
def commWords (X : Type u) : Set (Word X) :=
  {w | ∃ x y : X, w = [(x,true),(y,true),(x,false),(y,false)]}

lemma commWords_iff (φ : X → H) :
    (∀ w ∈ commWords X, val φ w = 1) ↔ ∀ x y, Commute (φ x) (φ y) := by
  have E (x y : X) :
      val φ [(x,true),(y,true),(x,false),(y,false)] = ⁅φ x, φ y⁆ := by
    simp [val, commutatorElement_def, mul_assoc]
  constructor
  · intro h x y
    rw [← commutatorElement_eq_one_iff_commute, ← E]
    exact h _ ⟨x,y,rfl⟩
  · rintro h _ ⟨x,y,rfl⟩
    exact (E x y).trans (commutatorElement_eq_one_iff_commute.mpr (h x y))

lemma commutes (R : Set (Word X)) :
    IsMulCommutative (Pres (R ∪ commWords X)) := by
  let S := R ∪ commWords X
  have pair : ∀ x y, Commute (gen S x) (gen S y) :=
    (commWords_iff _).mp fun _ hr => bar_relator (Set.mem_union_right R hr)
  have hc : IsMulCommutative (Subgroup.closure (Set.range (gen S))) := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact pair x y
  have htop : Subgroup.closure (Set.range (gen S)) = ⊤ :=
    PresentedGroup.closure_range_of _
  rw [htop] at hc
  exact IsMulCommutative.of_comm fun x y =>
    isMulCommutative_iff_of_setLike.mp hc x (Subgroup.mem_top x) y (Subgroup.mem_top y)

def projection (R : Set (Word X)) : Pres R →* Pres (R ∪ commWords X) :=
  dyck (gen _) fun _ hr => bar_relator (Or.inl hr)

@[simp] lemma projection_gen (R : Set (Word X)) (x : X) :
    projection R (gen R x) = gen (R ∪ commWords X) x := dyck_gen _ _ _

def backward (R : Set (Word X)) : Pres (R ∪ commWords X) →* Group.Abelianization (Pres R) :=
  dyck (fun x => Group.Abelianization.of (gen R x)) (by
    rintro r (hr|hr)
    · exact (restrict (R := R) Group.Abelianization.of).property r hr
    · exact (commWords_iff (fun x => Group.Abelianization.of (gen R x))).mpr (fun x y => mul_comm _ _) r hr)

/-- Build both maps and check their composites on generators. -/
theorem quotient (R : Set (Word X)) :
    IsMulCommutative (Pres (R ∪ commWords X)) ∧
    (∀ x, projection R (gen R x) = gen (R ∪ commWords X) x) ∧
    Function.Surjective (projection R) ∧ (projection R).ker = commutator (Pres R) ∧
    ∃ e : Group.Abelianization (Pres R) ≃* Pres (R ∪ commWords X),
      ∀ g, e (Group.Abelianization.of g) = projection R g := by
  let _ := commutes R
  let p := Group.Abelianization.lift (projection R)
  let q := backward R
  have left : q.comp p = MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext
    apply hom_ext
    intro x
    change backward R (projection R (gen R x)) = Group.Abelianization.of (gen R x)
    rw [projection_gen]
    exact dyck_gen _ _ _
  have right : p.comp q = MonoidHom.id _ := by
    apply hom_ext
    intro x
    change p (backward R (gen (R ∪ commWords X) x)) = _
    rw [backward, dyck_gen]
    exact projection_gen R x
  let e : Group.Abelianization (Pres R) ≃* Pres (R ∪ commWords X) :=
    { p with
      invFun := q
      left_inv := fun z => DFunLike.congr_fun left z
      right_inv := fun z => DFunLike.congr_fun right z }
  refine ⟨commutes R,projection_gen R,?_,?_,e,fun _ => rfl⟩
  · rw [generated]
    have h : (restrict (projection R)).val = gen (R ∪ commWords X) :=
      funext (projection_gen R)
    rw [h]
    exact PresentedGroup.closure_range_of _
  · rw [← Group.Abelianization.ker_of]
    ext g
    change e (Group.Abelianization.of g) = 1 ↔ Group.Abelianization.of g = 1
    exact map_eq_one_iff e e.injective

theorem certificate (R : Set (Word X)) (H : Type v) [Group H] :
    (Function.Bijective (restrict (R := R) (H := H)) ∧
      ∀ f : Pres R →* H, Function.Surjective f ↔
        Subgroup.closure (Set.range (restrict f).val) = ⊤) ∧
    (∀ [Fintype X] [DecidableEq X] (B : Type v) [AddCommGroup B] (φ : X → B),
      (∀ w : Word X, (val (fun x => Multiplicative.ofAdd (φ x)) w).toAdd =
        ∑ i, exponent w i • φ i) ∧
      ((∀ r ∈ R, val (fun x => Multiplicative.ofAdd (φ x)) r = 1) ↔
        ∀ r ∈ R, ∑ i, exponent r i • φ i = 0)) ∧
    IsMulCommutative (Pres (R ∪ commWords X)) ∧
    (∀ x, projection R (gen R x) = gen (R ∪ commWords X) x) ∧
    Function.Surjective (projection R) ∧ (projection R).ker = commutator (Pres R) ∧
    ∃ e : Group.Abelianization (Pres R) ≃* Pres (R ∪ commWords X),
      ∀ g, e (Group.Abelianization.of g) = projection R g := by
  refine ⟨⟨bijection R H,fun f => generated f⟩,?_,quotient R⟩
  intro _ _ B _ φ
  exact ⟨evaluate φ,linear_system R φ⟩

end Arche.Lessons.Astra.FreeVonDyck1.Homs
