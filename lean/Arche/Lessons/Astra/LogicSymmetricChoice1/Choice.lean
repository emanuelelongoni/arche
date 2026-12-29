import Arche.Lessons.Astra.LogicSymmetricChoice1.Collection

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Choice
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}


/-! Graphs on arbitrary index sets. The functions used to present them
externally may take arbitrary values off the domain. Both the given
graph and the choice graph must be sets of the model. -/

abbrev Family (I : M) (f : M → M) := SmallIn {v : M | ∃ x : M, x.1 ∈ I.1 ∧ v = pr x (f x)}

def Selector (I : M) (f : M → M) := ∃ g : M → M, Family I g ∧
  ∀ x : M, x.1 ∈ I.1 → (g x).1 ∈ (f x).1

def ChoiceIn (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (m : ℕ) :=
  ∀ (I : M) (f : M → M), Family I f →
    (∀ x : M, x.1 ∈ I.1 → SizeIn (f x) (num m)) → Selector I f

variable {I x y z : M} {f : M → M} {m : ℕ}

lemma Family.application (s : Family I f) :
    (pr x y).1 ∈ (obj s).1 ↔ x.1 ∈ I.1 ∧ f x = y := by
  rw [mem_obj]
  exact ⟨by rintro ⟨w,h,e⟩; obtain ⟨rfl,rfl⟩ := pr_inj.mp e; exact ⟨h,rfl⟩,
    by rintro ⟨h,rfl⟩; exact ⟨_,h,rfl⟩⟩

lemma Family.defined (s : Family I f) {a b : (α → M) → M} (h : DfbF Set.univ a)
    (k : DfbF Set.univ b) :
    Dfb Set.univ fun w => (a w).1 ∈ I.1 ∧ f (a w) = b w := by
  refine Dfb.comp₂ (p := fun x y => x.1 ∈ I.1 ∧ f x = y) ?_ h k
  refine Dfb.congr (p := fun w => (pr (w 0) (w 1)).1 ∈ (obj s).1) ?_ (fun _ => s.application.symm)
  dfb [DfbF.const (Set.mem_univ _)]

lemma family_of_defined
    (d : Dfb Set.univ fun w : Fin 2 → M => (w 0).1 ∈ I.1 ∧ f (w 0) = w 1) : Family I f := by
  let R (x v : M) := ∃ y : M, (pr x y = v) ∧ (x.1 ∈ I.1 ∧ f x = y)
  have e {x v} (h : R x v) : v = pr x (f x) := by
    obtain ⟨_,rfl,_,rfl⟩ := h; rfl
  have t := Collection.image (R := R) (inside I) (by
    unfold R
    refine .ex (.and ?_ (Dfb.comp₂ (p := fun x y => x.1 ∈ I.1 ∧ f x = y) d (.proj _) (.proj _)))
    dfb) (fun _ _ _ _ h k => (e h).trans (e k).symm)
  refine Eq.mp (congrArg SmallIn ?_) t
  ext v
  exact ⟨by rintro ⟨x,m,r⟩; exact ⟨x,m,e r⟩,by rintro ⟨x,m,rfl⟩; exact ⟨x,m,_,rfl,m,rfl⟩⟩

lemma Family.values (s : Family I f) : SmallIn {y | ∃ x : M, x.1 ∈ I.1 ∧ f x = y} := by
  have v := Collection.image (R := fun x y => x.1 ∈ I.1 ∧ f x = y) (inside I)
    (s.defined (.proj _) (.proj _)) (fun _ _ _ _ h k => h.2.symm.trans k.2)
  refine Eq.mp (congrArg SmallIn ?_) v
  ext y
  exact ⟨by rintro ⟨x,m,_,e⟩; exact ⟨x,m,e⟩,by rintro ⟨x,m,e⟩; exact ⟨x,m,m,e⟩⟩

lemma choose_defined {R : M → M → Prop}
    (d : Dfb Set.univ fun w : Fin 2 → M => R (w 0) (w 1))
    (h : ∀ x : M, x.1 ∈ I.1 → ∃! y, R x y) :
    ∃ g : M → M, Family I g ∧ ∀ x : M, x.1 ∈ I.1 → R x (g x) := by
  classical
  let g (x : M) := if m : x.1 ∈ I.1 then (h x m).choose else zero
  have a (x : M) (m : x.1 ∈ I.1) : R x (g x) := by
    unfold g; rw [dite_eq_left m]; exact (h x m).choose_spec.1
  refine ⟨g,family_of_defined ?_,a⟩
  refine Dfb.congr (.and (Dfb.mem (.proj 0) (.const (Set.mem_univ I))) d) fun w =>
    and_congr_right (fun m => ?_)
  exact ⟨fun e => e ▸ a _ m,fun r => (h _ m).unique (a _ m) r⟩

def box (y k : M) : M := ⟨_,prod_mem y.2 k⟩

lemma df_box (k : M) {a b : (α → M) → M} (h : DfbF Set.univ a)
    (t : DfbF Set.univ b) : Dfb Set.univ fun v => box (a v) k = b v := by
  refine Dfb.comp₂ (p := fun x y => box x k = y) ?_ h t
  refine Dfb.congr (p := fun v => ∀ z : M, z.1 ∈ (v 1).1 ↔
    ∃ x y : M, x.1 ∈ (v 0).1 ∧ y.1 ∈ k.1 ∧ z = pr x y) ?_ ?_
  · dfb [DfbF.const (Set.mem_univ _)]
  · intro v
    rw [eq_comm,ext_iff']
    refine forall_congr' fun z => iff_congr Iff.rfl ?_
    change z.1 ∈ ZFSet.prod _ _ ↔ _
    rw [mem_prod]
    exact ⟨by rintro ⟨_,m,_,n,e⟩; exact ⟨el m,el n,m,n,Subtype.ext e⟩,
      by rintro ⟨x,y,m,n,rfl⟩; exact ⟨_,m,_,n,rfl⟩⟩

lemma card_num (n : ℕ) : SizeIn (num n : M) (num n) := by
  let v (i : Fin n) := (num i.val : M).1
  have t : Function.Injective v := fun _ _ e => Fin.ext (num_inj (M := M) (Subtype.ext e))
  have e : ((num n : M).1 : Set ZFSet.{u}) = Set.range v := by
    ext x; constructor
    · intro p
      obtain ⟨l,h,u⟩ := (mem_num (m := el (y := (num n : M)) p)).mp p
      exact ⟨⟨l,h⟩,congrArg Subtype.val u.symm⟩
    · rintro ⟨i,rfl⟩
      exact (mem_num (m := num i.val) (M := M)).mpr ⟨_,i.2,rfl⟩
  rw [sizeIn_iff,e]
  exact ⟨Set.finite_range _,by rw [Set.ncard_range_of_injective t,Nat.card_fin]⟩

lemma size_box {n : ℕ} (a : SizeIn x (num m)) (b : SizeIn y (num n)) :
    SizeIn (box x y) (num (m*n)) := by
  let k : ZFSet.{u} × ZFSet.{u} → ZFSet.{u} := fun a => pair a.1 a.2
  have h : Function.Injective k := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e; rfl
  have e : ((box x y).1 : Set ZFSet.{u}) = k '' ((x.1 : Set ZFSet.{u}) ×ˢ (y.1 : Set ZFSet.{u})) := by
    ext t
    change t ∈ ZFSet.prod x.1 y.1 ↔ _
    rw [mem_prod]
    exact ⟨by rintro ⟨a,w,b,v,rfl⟩; exact ⟨(a,b),⟨w,v⟩,rfl⟩,
      by rintro ⟨⟨a,b⟩,⟨w,v⟩,rfl⟩; exact ⟨a,w,b,v,rfl⟩⟩
  obtain ⟨i,u⟩ := sizeIn_iff.mp a
  obtain ⟨j,v⟩ := sizeIn_iff.mp b
  rw [sizeIn_iff,e,Set.ncard_image_of_injective _ h,Set.ncard_prod,u,v]
  exact ⟨(i.prod j).image _,rfl⟩

/-- Padding a family with a fixed set of l labels and projecting
a choice back to the original sets, all inside the model. -/
lemma project {l : ℕ} (h : ChoiceIn M (m*l)) : ChoiceIn M m := by
  intro I f t u
  let F (x : M) := box (f x) (num l)
  have k : Family I F := by
    apply family_of_defined
    refine Dfb.congr (p := fun v => ∃ a : M, ((v 0).1 ∈ I.1 ∧ f (v 0) = a) ∧ box a (num l) = v 1)
      ?_ ?_
    · exact .ex (.and (t.defined (.proj _) (.proj _)) (df_box _ (.proj _) (.proj _)))
    · intro v
      exact ⟨fun ⟨p,e⟩ => ⟨_,⟨p,rfl⟩,e⟩,by rintro ⟨_,⟨p,rfl⟩,e⟩; exact ⟨p,e⟩⟩
  obtain ⟨g,b,c⟩ := h I F k (fun x p => size_box (u x p) (card_num l))
  let R (x y : M) := ∃ z : M, (pr x (pr y z)).1 ∈ (obj b).1
  have d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1) := by
    unfold R; dfb [DfbF.const (Set.mem_univ _)]
  have unique (x : M) (p : x.1 ∈ I.1) : ∃! y, R x y := by
    obtain ⟨_,w,_,v,e⟩ := mem_prod.mp (show (g x).1 ∈ ZFSet.prod _ _ from c x p)
    have m : g x = pr (el w) (el v) := Subtype.ext e
    refine ⟨_,⟨_,b.application.mpr ⟨p,m⟩⟩,?_⟩
    rintro y ⟨z,l⟩
    exact (pr_inj.mp ((b.application.mp l).2.symm.trans m)).1
  obtain ⟨G,j,r⟩ := choose_defined d unique
  refine ⟨G,j,fun x p => ?_⟩
  obtain ⟨z,v⟩ := r x p
  have w : (g x).1 ∈ ZFSet.prod (f x).1 (num l : M).1 := c x p
  rw [(b.application.mp v).2] at w
  exact (pair_mem_prod.mp w).1

end Arche.Lessons.Astra.LogicSymmetricChoice1.Choice
