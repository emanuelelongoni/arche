import Arche.Lessons.Astra.LogicSymmetricChoice1.GroupCodes

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Cells
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}


abbrev Bit := Fin 2
abbrev Cell (r : ℕ) := Ball r × ℕ × Bit

def base (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : M :=
  obj (indices M r)
def P (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : M :=
  ⟨_,cohen_mem (base M r).2⟩
def L (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : M :=
  ⟨_,cohenLe_mem (base M r).2⟩

abbrev Good (r : ℕ) [NeZero r] (p : M) := p.1 ∈ (P M r).1
abbrev Below (r : ℕ) [NeZero r] (p q : M) := Le (P M r) (L M r) p q

def cell (z : Cell r) : M := pr (pr (ix z.1) (num z.2.1)) (num z.2.2.val)
def entries (r : ℕ) [NeZero r] (p : M) : Set (Cell r) := {z | (cell z : M).1 ∈ p.1}
abbrev At (p : M) (i : Ball r) (n : ℕ) (b : Bit) := (i,n,b) ∈ entries r p
def Single (s : Set (Cell r)) :=
  ∀ i n b d, (i,n,b) ∈ s → (i,n,d) ∈ s → b = d

lemma bit0 : (num 0 : M).1 = ∅ := by simp [num]
lemma bit1 : (num 1 : M).1 = {∅} := by simp [num,suc]
lemma bit_mem (b : Bit) : (num b.val : M).1 ∈ two := by
  fin_cases b
  · simp [two,bit0]
  · simp [two,bit1]

lemma as_bit {b : ZFSet.{u}} (w : b ∈ two) : ∃ i : Bit, (num i.val : M).1 = b := by
  simp only [two,mem_insert_iff,mem_singleton] at w
  rcases w with rfl|rfl
  · exact ⟨0,bit0⟩
  · exact ⟨1,bit1⟩

lemma cell_inj : Function.Injective (cell (M := M) (r := r)) := by
  rintro ⟨i,n,b⟩ ⟨j,m,d⟩ h
  obtain ⟨u,v⟩ := pr_inj.mp h
  obtain ⟨s,t⟩ := pr_inj.mp u
  obtain rfl : i = j := ix_inj s
  obtain rfl : n = m := num_inj t
  obtain rfl : b = d := Fin.ext (num_inj v)
  rfl

lemma cell_mem (z : Cell r) : (cell z : M).1 ∈ cells (base M r).1 :=
  mem_cells.mpr ⟨(ix z.1 : M).1,mem_obj.mpr ⟨_,rfl⟩,(num z.2.1 : M).1,
    (mem_om (x := num z.2.1)).mpr ⟨_,rfl⟩,_,bit_mem z.2.2,rfl⟩

lemma raw {w : ZFSet.{u}} (m : w ∈ cells (base M r).1) :
    ∃ z : Cell r, (cell z : M).1 = w := by
  obtain ⟨_,a,n,b,e,t,rfl⟩ := mem_cells.mp m
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := (val_obj (h := indices M r)).mp a
  obtain ⟨l,h⟩ := (mem_om (x := el (y := (om : M)) b)).mp b
  obtain ⟨o,rfl⟩ := as_bit (M := M) t
  have v : n = (num l : M).1 := congrArg Subtype.val h
  exact ⟨(i,l,o),by rw [v]; rfl⟩

lemma from_good (m : Good r p) {w : ZFSet.{u}} (h : w ∈ p.1) :
    ∃ z ∈ entries r p, (cell z : M).1 = w := by
  obtain ⟨z,rfl⟩ := raw (M := M) (r := r) ((mem_cohen.mp m).1 h)
  exact ⟨z,h,rfl⟩

lemma fin_entries (m : Good r p) : (entries r p).Finite :=
  (mem_cohen.mp m).2.1.preimage (f := fun z => (cell z : M).1)
    (Subtype.val_injective.comp cell_inj).injOn

lemma single (m : Good r p) : Single (entries r p) := by
  intro i n b d v w
  exact Fin.ext (num_inj (M := M) (Subtype.ext ((mem_cohen.mp m).2.2
    (pr (ix i : M) (num n)).1 (num b.val : M).1 (num d.val : M).1 v w)))

lemma below : Below r p q ↔ Good r p ∧ Good r q ∧ entries r q ⊆ entries r p := by
  rw [Below,P,L,CohenOrder.le_iff (base M r).2]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  constructor
  · exact fun f _ v => f v
  · intro f w m
    obtain ⟨z,t,rfl⟩ := from_good (r := r) (p := q) h m
    exact f t

lemma by_cells (m : Good r p) (n : Good r q) (e : entries r p = entries r q) : p = q := by
  apply Subtype.ext; apply ZFSet.ext; intro z
  constructor
  · intro h; obtain ⟨c,v,rfl⟩ := from_good m h; rw [e] at v; exact v
  · intro h; obtain ⟨c,v,rfl⟩ := from_good n h; rw [← e] at v; exact v

lemma of_cells {s : Set (Cell r)} (v : s.Finite) (w : Single s) :
    ∃ p : M, Good r p ∧ entries r p = s := by
  let k := of_finite (v.image (cell (M := M)))
  let p := obj k
  have E {a : ZFSet.{u}} : a ∈ p.1 ↔ ∃ z ∈ s, (cell z : M).1 = a := by
    rw [val_obj (h := k)]
    exact ⟨by rintro ⟨_,⟨z,t,rfl⟩,rfl⟩; exact ⟨z,t,rfl⟩,
      by rintro ⟨z,t,rfl⟩; exact ⟨_,⟨z,t,rfl⟩,rfl⟩⟩
  refine ⟨p,mem_cohen.mpr ⟨?_,?_,?_⟩,?_⟩
  · intro a h; obtain ⟨z,_,rfl⟩ := E.mp h; exact cell_mem z
  · exact (v.image (fun z => (cell z : M).1)).subset fun _ h => E.mp h
  · intro a d e h l
    obtain ⟨⟨i,n,b⟩,m,q⟩ := E.mp h
    obtain ⟨⟨j,o,c⟩,k',u⟩ := E.mp l
    obtain ⟨x,t⟩ := pair_inj.mp q
    obtain ⟨y,o'⟩ := pair_inj.mp u
    have z : pr (ix i : M) (num n) = pr (ix j) (num o) := Subtype.ext (x.trans y.symm)
    obtain ⟨v₁,v₂⟩ := pr_inj.mp z
    obtain rfl := ix_inj v₁
    obtain rfl := num_inj v₂
    obtain rfl := w i n b c m k'
    exact t.symm.trans o'
  · ext z
    change (cell z : M).1 ∈ p.1 ↔ _
    rw [E]
    exact ⟨by rintro ⟨a,m,e⟩; rwa [← cell_inj (Subtype.ext e)],fun m => ⟨z,m,rfl⟩⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Cells
