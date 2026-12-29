import Arche.Lessons.Astra.LogicSymmetricChoice1.Indices

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Turns
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}


def Shifts (π : Perm r) (z : ℕ → ZMod r) :=
  ∀ i, (π i).1 = i.1 ∧ (π i).2.1 = i.2.1 + z i.1

def groupOf (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    Subgroup (Perm r) where
  carrier := {π | Coded M π ∧ ∃ z, Shifts π z}
  one_mem' := ⟨coded_one,0,fun _ => ⟨rfl,by simp⟩⟩
  mul_mem' := by
    rintro π σ ⟨v,z,e⟩ ⟨w,u,f⟩
    refine ⟨coded_mul v w,z+u,fun i => ?_⟩
    rw [Equiv.Perm.mul_apply,(e _).1,(e _).2,(f _).1,(f _).2,Pi.add_apply,add_assoc,add_comm (u _)]
    exact ⟨rfl,rfl⟩
  inv_mem' := by
    rintro π ⟨v,z,e⟩
    refine ⟨coded_inv v,-z,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [show π⁻¹ (π j) = j from π.symm_apply_apply j,(e _).1,(e _).2,Pi.neg_apply,add_neg_cancel_right]
    exact ⟨rfl,rfl⟩

abbrev Gr (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :=
  ↥(groupOf M r)

variable {g h : Gr M r} {i j : Ball r}

def act (g : Gr M r) := g.val
def tag (g : Gr M r) : M := obj g.property.1
def turn (g : Gr M r) : ℕ → ZMod r := fun n => (act g (n,0,0)).2.1

lemma shift (g : Gr M r) : Shifts (act g) (turn g) := by
  obtain ⟨z,f⟩ := g.property.2
  have t : turn g = z := by
    funext n
    exact (f (n,0,0)).2.trans (zero_add _)
  rw [t]; exact f

lemma ring (g : Gr M r) (i : Ball r) : (act g i).1 = i.1 := (shift g i).1
lemma bag (g : Gr M r) (i : Ball r) : (act g i).2.1 = i.2.1 + turn g i.1 := (shift g i).2

lemma act_mul (g h : Gr M r) (i : Ball r) : act (g*h) i = act g (act h i) := rfl
lemma act_one (i : Ball r) : act (1 : Gr M r) i = i := rfl
lemma act_cancel (g : Gr M r) (i : Ball r) : act g⁻¹ (act g i) = i := (act g).symm_apply_apply i
lemma act_uncancel (g : Gr M r) (i : Ball r) : act g (act g⁻¹ i) = i := (act g).apply_symm_apply i

lemma turn_mul (g h : Gr M r) : turn (g*h) = turn g + turn h := by
  funext n
  unfold turn
  rw [act_mul,bag,ring,Pi.add_apply,add_comm]
  rfl

lemma turn_one : turn (1 : Gr M r) = 0 := rfl
lemma turn_inv (g : Gr M r) : turn g⁻¹ = -turn g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← turn_mul,inv_mul_cancel,turn_one]

lemma step_iff : (pr (ix i : M) (ix j)).1 ∈ (tag g).1 ↔ act g i = j := by
  rw [tag,mem_obj]; exact edge

lemma tag_inj : Function.Injective (tag (M := M) (r := r)) := by
  intro g h e
  apply Subtype.ext; apply Equiv.ext
  intro i
  exact (step_iff (g := g)).mp (by rw [e]; exact step_iff.mpr rfl)

lemma tag_mem (g : Gr M r) {w : M} :
    w.1 ∈ (tag g).1 ↔ ∃ i, pr (ix i) (ix (act g i)) = w := by
  rw [tag,mem_obj]; rfl

lemma tag_move (g : Gr M r) (x y : M) :
    (pr x y).1 ∈ (tag g).1 ↔ ∃ i, ix i = x ∧ ix (act g i) = y := by
  rw [tag_mem]
  exact exists_congr fun _ => pr_inj

def Pure (g : Gr M r) := turn g = 0

lemma pure_iff : Pure g ↔ ∀ i, (act g i).2.1 = i.2.1 := by
  refine ⟨fun h i => by rw [bag,show turn g = 0 from h]; simp,fun h => ?_⟩
  exact funext fun n => h (n,0,0)

end Arche.Lessons.Astra.LogicSymmetricChoice1.Turns
