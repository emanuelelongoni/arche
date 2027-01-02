import Arche.Lessons.Astra.FreeTietze1.Moves
open Filter Topology
namespace Arche.Lessons.Astra.FreeTietze1.Preserve
open Shared Set
noncomputable section
open Classical
variable {A : Type*} {X Y Z : Set A} {R S T : Set (W A)} {w : W A} {z : A}
open Moves

lemma uniqueForward (le : X ⊆ Y) (e d : P X R ≃* P Y S) (he : Fixes e) (hd : Fixes d) : e = d := by
  have h : e.toMonoidHom = d.toMonoidHom := agree fun x hx =>
    (he x ⟨hx,le hx⟩).trans (hd x ⟨hx,le hx⟩).symm
  exact MulEquiv.ext fun x => DFunLike.congr_fun h x

lemma reverse {e : P X R ≃* P Y S} (he : Fixes e) : Fixes e.symm :=
  fun x hx => e.symm_apply_eq.mpr (he x ⟨hx.2,hx.1⟩).symm

lemma single (m : Move X R Y S) : ∃! e : P X R ≃* P Y S, Fixes e := by
  induction m with
  | rel ok hw he =>
    obtain ⟨e,_,f⟩ := addRel ok hw he
    have a : Fixes e := fun _ hx => f _ hx.1
    exact ⟨e,a,fun d hd => uniqueForward (Subset.refl _) d e hd a⟩
  | gen ok hz hw =>
    obtain ⟨e,_,f,_⟩ := addGen ok hz hw
    have a : Fixes e := fun _ hx => f _ hx.1
    exact ⟨e,a,fun d hd => uniqueForward (subset_insert _ _) d e hd a⟩
  | rev m ih =>
    obtain ⟨e,he,u⟩ := ih
    refine ⟨e.symm,reverse he,fun d hd => ?_⟩
    exact congrArg MulEquiv.symm (u _ (reverse hd))

def Step (p q : Set A × Set (W A)) := Move p.1 p.2 q.1 q.2
def Path (X : Set A) (R : Set (W A)) (Y : Set A) (S : Set (W A)) :=
  Relation.ReflTransGen Step (X,R) (Y,S)

lemma backward {p q : Set A × Set (W A)} (h : Relation.ReflTransGen Step p q) :
    Relation.ReflTransGen Step q p := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (Move.rev e) ih

lemma forget {e : P X R ≃* P Y S} {n} (h : Chain X R Y S n e) : Path X R Y S := by
  unfold Path
  induction h with
  | refl => exact .refl
  | step m _ => exact .single m
  | trans _ _ a b => exact a.trans b
  | symm _ ih => exact backward ih
  | weaken _ _ ih => exact ih

lemma compose (p q : Set A × Set (W A)) (h : Relation.ReflTransGen Step p q) :
    ∃ n e, Chain p.1 p.2 q.1 q.2 n e := by
  induction h with
  | refl => exact ⟨_,_,.refl _ _⟩
  | tail _ m ih =>
    obtain ⟨n,e,h⟩ := ih
    obtain ⟨d,f,_⟩ := single m
    exact ⟨_,_,h.trans (.step m f)⟩

theorem certificate :
    (Move X R Y S → ∃! e : P X R ≃* P Y S, Fixes e) ∧
    (Path X R Y S → ∃ n e, Chain X R Y S n e) ∧
    (∀ w, Ok X R → Uses X w → val X R w = 1 →
      Subgroup.normalClosure (rels X R) = Subgroup.normalClosure (rels X (insert w R)) ∧
      ∃ e, Chain X R X (insert w R) 1 e ∧ ∀ t,
        e (PresentedGroup.mk (rels X R) t) = PresentedGroup.mk (rels X (insert w R)) t) ∧
    (∀ z w, Ok X R → z ∉ X → Uses X w →
      ∃ e, Chain X R (insert z X) (insert (eqn z w) R) 1 e ∧
        Chain (insert z X) (insert (eqn z w) R) X R 1 e.symm ∧
        (∀ x ∈ X, e (gen X R x) = gen (insert z X) (insert (eqn z w) R) x) ∧
        e.symm (gen (insert z X) (insert (eqn z w) R) z) = val X R w) := by
  refine ⟨single,compose (X,R) (Y,S),?_,?_⟩
  · intro w ok hw he
    exact ⟨closures he,QuotientGroup.quotientMulEquivOfEq (closures he),
      .step (.rel ok hw he) (fun _ _ => rfl),fun _ => rfl⟩
  · intro z w ok hz hw
    obtain ⟨e,h,a,b⟩ := addGen ok hz hw
    exact ⟨e,h,h.symm,a,b⟩
end
end Arche.Lessons.Astra.FreeTietze1.Preserve
