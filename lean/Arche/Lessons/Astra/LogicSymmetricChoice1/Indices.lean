import Arche.Lessons.Astra.LogicSymmetricChoice1.Collection

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Indices
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}


abbrev Ball (r : ℕ) := ℕ × ZMod r × ℕ
abbrev Perm (r : ℕ) := Equiv.Perm (Ball r)

def color (i : ZMod r) : M := num i.val
def ix (i : Ball r) : M := pr (num i.1) (pr (color i.2.1) (num i.2.2))

lemma color_inj : Function.Injective (color (M := M) (r := r)) := by
  intro i j h
  exact ZMod.val_injective r (num_inj h)

lemma ix_inj : Function.Injective (ix (M := M) (r := r)) := by
  rintro ⟨n,i,j⟩ ⟨m,k,l⟩ h
  obtain ⟨u,v⟩ := pr_inj.mp h
  obtain ⟨s,t⟩ := pr_inj.mp v
  obtain rfl : n = m := num_inj u
  obtain rfl : i = k := color_inj s
  obtain rfl : j = l := num_inj t
  rfl

lemma numbers (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] :
    SmallIn (Set.range (num (M := M))) :=
  ⟨om,fun x => mem_om.trans (exists_congr fun _ => eq_comm)⟩

lemma colors (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn (Set.range (color (M := M) (r := r))) := of_finite (Set.finite_range _)

lemma indices (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn (Set.range (ix (M := M) (r := r))) := by
  have t := Shared.prod (numbers M) (Shared.prod (colors M r) (numbers M))
  refine Eq.mp (congrArg SmallIn ?_) t
  ext a
  constructor
  · rintro ⟨_,⟨n,rfl⟩,_,⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨(n,i,j),rfl⟩
  · rintro ⟨⟨n,i,j⟩,rfl⟩
    exact ⟨_,⟨n,rfl⟩,_,⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,rfl⟩

def edges (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (π : Perm r) : Set M :=
  Set.range fun i => pr (ix i) (ix (π i))
abbrev Coded (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (π : Perm r) :=
  SmallIn (edges M π)

variable {π σ : Perm r} {i j : Ball r}

lemma edge : pr (ix i) (ix j) ∈ edges M π ↔ π i = j := by
  constructor
  · rintro ⟨k,w⟩
    obtain ⟨h,l⟩ := pr_inj.mp w
    rwa [← ix_inj h,ix_inj l]
  · rintro rfl; exact ⟨_,rfl⟩

lemma give_code {R : M → M → Prop}
    (d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1))
    (h : ∀ i j, R (ix i) (ix j) ↔ π i = j) : Coded M π := by
  let S := (Shared.prod (indices M r) (indices M r)).filter
    (p := fun w => ∃ a b, w = pr a b ∧ R a b) (by dfb [d.comp₂ ?_ ?_])
  refine Eq.mp (congrArg SmallIn ?_) S
  ext w
  constructor
  · rintro ⟨⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,a,b,e,t⟩
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    exact edge.mpr ((h i j).mp t)
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩,_,_,rfl,(h _ _).mpr rfl⟩

lemma coded_one : Coded M (1 : Perm r) :=
  give_code (R := Eq) (by dfb) fun _ _ => ix_inj.eq_iff

lemma coded_mul (h : Coded M π) (k : Coded M σ) : Coded M (π*σ) := by
  refine give_code (R := fun x y => ∃ z, pr x z ∈ edges M σ ∧ pr z y ∈ edges M π)
    (by dfb [dfb_mem h ?_,dfb_mem k ?_]) ?_
  intro i j
  constructor
  · rintro ⟨_,⟨a,e⟩,u⟩
    obtain ⟨p,rfl⟩ := pr_inj.mp e
    rw [Equiv.Perm.mul_apply,← ix_inj p]
    exact edge.mp u
  · rintro rfl; exact ⟨ix (σ i),edge.mpr rfl,edge.mpr rfl⟩

lemma coded_inv (h : Coded M π) : Coded M π⁻¹ := by
  refine give_code (R := fun x y => pr y x ∈ edges M π) (by dfb [dfb_mem h ?_]) ?_
  intro i j
  rw [edge,Equiv.Perm.inv_eq_iff_eq,eq_comm]

/-- The finite list of exceptions is itself available in M. -/
lemma coded_finite (h : {i | π i ≠ i}.Finite) : Coded M π := by
  let A := ix (M := M) '' {i | π i ≠ i}
  let R := (fun i => (pr (ix i) (ix (π i)) : M)) '' {i | π i ≠ i}
  have d : SmallIn A := of_finite (h.image _)
  have e : SmallIn R := of_finite (h.image _)
  refine give_code (R := fun x y => (¬ x ∈ A ∧ x = y) ∨ pr x y ∈ R)
    (by dfb [dfb_mem d ?_,dfb_mem e ?_]) ?_
  intro i j
  constructor
  · rintro (⟨m,t⟩|⟨a,_,t⟩)
    · rw [← ix_inj t]; by_contra v; exact m ⟨i,v,rfl⟩
    · obtain ⟨u,v⟩ := pr_inj.mp t; rw [← ix_inj u,ix_inj v]
  · rintro rfl
    by_cases w : π i = i
    · left; refine ⟨?_,by rw [w]⟩
      rintro ⟨k,m,t⟩; exact m (ix_inj t ▸ w : π k = k)
    · exact .inr ⟨i,w,rfl⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Indices
