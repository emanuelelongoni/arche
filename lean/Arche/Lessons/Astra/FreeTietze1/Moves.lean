import Arche.Lessons.Astra.FreeTietze1.Shared
open Filter Topology
namespace Arche.Lessons.Astra.FreeTietze1.Moves
open Shared Set
noncomputable section
open Classical
variable {A : Type*} {X Y Z : Set A} {R S T : Set (W A)} {w : W A} {z : A}

inductive Move : Set A → Set (W A) → Set A → Set (W A) → Prop where
  | rel {X : Set A} {R : Set (W A)} {w : W A} (ok : Ok X R) (hw : Uses X w) (he : val X R w = 1) :
      Move X R X (insert w R)
  | gen {X : Set A} {R : Set (W A)} {w : W A} {z : A} (ok : Ok X R) (hz : z ∉ X) (hw : Uses X w) :
      Move X R (insert z X) (insert (eqn z w) R)
  | rev {X Y : Set A} {R S : Set (W A)} : Move X R Y S → Move Y S X R

def Fixes (e : P X R ≃* P Y S) := ∀ x ∈ X ∩ Y, e (gen X R x) = gen Y S x

inductive Chain : (X : Set A) → (R : Set (W A)) → (Y : Set A) → (S : Set (W A)) →
    ℕ → (P X R ≃* P Y S) → Prop where
  | refl (X : Set A) (R : Set (W A)) : Chain X R X R 0 (.refl _)
  | step {X Y : Set A} {R S : Set (W A)} {e : P X R ≃* P Y S} (m : Move X R Y S) (f : Fixes e) : Chain X R Y S 1 e
  | trans {X Y Z : Set A} {R S T : Set (W A)} {e : P X R ≃* P Y S} {d : P Y S ≃* P Z T} {n m : ℕ} :
      Chain X R Y S n e → Chain Y S Z T m d → Chain X R Z T (n+m) (e.trans d)
  | symm {X Y : Set A} {R S : Set (W A)} {e : P X R ≃* P Y S} {n : ℕ} : Chain X R Y S n e → Chain Y S X R n e.symm
  | weaken {X Y : Set A} {R S : Set (W A)} {e : P X R ≃* P Y S} {n m : ℕ} : Chain X R Y S n e → n ≤ m → Chain X R Y S m e

lemma closures (he : val X R w = 1) :
    Subgroup.normalClosure (rels X R) = Subgroup.normalClosure (rels X (insert w R)) := by
  rw [val_mk,PresentedGroup.mk_eq_one_iff] at he
  simp only [rels,image_insert_eq]
  apply le_antisymm (Subgroup.normalClosure_mono (subset_insert _ _))
  apply Subgroup.normalClosure_le_normal
  exact insert_subset he Subgroup.subset_normalClosure

lemma addRel (ok : Ok X R) (hw : Uses X w) (he : val X R w = 1) :
    ∃ e, Chain X R X (insert w R) 1 e ∧ ∀ x ∈ X, e (gen X R x) = gen X (insert w R) x := by
  let e : P X R ≃* P X (insert w R) := QuotientGroup.quotientMulEquivOfEq (closures he)
  exact ⟨e,.step (.rel ok hw he) (fun _ _ => rfl),fun _ _ => rfl⟩

lemma genOk (ok : Ok X R) (hw : Uses X w) :
    Ok (insert z X) (insert (eqn z w) R) := by
  rintro r (rfl|hr)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (hw p hp)
  · exact (ok r hr).mono (subset_insert _ _)

lemma addGen (ok : Ok X R) (hz : z ∉ X) (hw : Uses X w) :
    ∃ e, Chain X R (insert z X) (insert (eqn z w) R) 1 e ∧
      (∀ x ∈ X, e (gen X R x) = gen (insert z X) (insert (eqn z w) R) x) ∧
      e.symm (gen (insert z X) (insert (eqn z w) R) z) = val X R w := by
  let Y := insert z X
  let S := insert (eqn z w) R
  have os : Ok Y S := genOk ok hw
  obtain ⟨f,hf⟩ := lift ok (gen Y S) (fun _ hr => kill (mem_insert_of_mem _ hr))
  let t := fun x => if x = z then val X R w else gen X R x
  have ht : ∀ x ∈ X, t x = gen X R x := fun x hx => ite_eq_right (by rintro rfl; contradiction)
  have rel : ∀ r ∈ S, ev t r = 1 := by
    rintro r (rfl|hr)
    · rw [ev_eqn,ev_congr hw ht]
      simp [t,val]
    · exact (ev_congr (ok _ hr) ht).trans (kill hr)
  obtain ⟨g,hg⟩ := lift os t rel
  have back (x) (hx : x ∈ X) := (hg x (mem_insert_of_mem z hx)).trans (ht x hx)
  have gz : g (gen Y S z) = val X R w := by rw [hg z (mem_insert ..)]; simp [t]
  have l : g.comp f = MonoidHom.id _ := by
    apply agree
    intro x hx
    rw [MonoidHom.comp_apply,hf x hx,back x hx,MonoidHom.id_apply]
  have r : f.comp g = MonoidHom.id _ := by
    apply agree
    intro x hx
    rw [MonoidHom.comp_apply,MonoidHom.id_apply]
    rcases hx with rfl|hx
    · rw [gz,val,ev_map,ev_congr hw hf]
      have E := kill (X := Y) (R := S) (mem_insert (eqn x w) R)
      rw [val,ev_eqn,inv_mul_eq_one] at E
      exact E.symm
    · rw [back _ hx,hf _ hx]
  let e := MonoidHom.toMulEquiv f g l r
  exact ⟨e,.step (.gen ok hz hw) (fun x hx => hf x hx.1),hf,gz⟩
end
end Arche.Lessons.Astra.FreeTietze1.Moves
