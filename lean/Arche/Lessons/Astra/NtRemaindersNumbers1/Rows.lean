import Arche.Lessons.Astra.NtRemaindersNumbers1.Shared

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset


variable {q : ℕ} [NeZero q]

def line (A : Finset ℕ) (i : ZMod q) := A.filter fun x : ℕ => (x : ZMod q) = i

def Consecutive (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z, x ≤ z → z ≤ y → z ∈ A

/-- Shift the first class forward by less than q, discarding at most
its last point. -/
theorem interval {A : Finset ℕ} (h : Consecutive A) (i j : ZMod q) :
    (line A i).card ≤ (line A j).card + 1 := by
  by_cases ne : (line A i).Nonempty
  · let m := (line A i).max' ne
    have hm : m ∈ line A i := Finset.max'_mem _ _
    let k := (j-i).val
    have hk : k < q := ZMod.val_lt _
    have move : MapsTo (fun x => x+k) (↑((line A i).erase m) : Set ℕ) ↑(line A j) := by
      intro x hx
      obtain ⟨nm,xi⟩ := Finset.mem_erase.mp hx
      have xm : x < m := lt_of_le_of_ne (Finset.le_max' _ _ xi) nm
      obtain ⟨xa,eq⟩ := Finset.mem_filter.mp xi
      obtain ⟨ma,me⟩ := Finset.mem_filter.mp hm
      have mod := (ZMod.natCast_eq_natCast_iff m x q).mp (me.trans eq.symm)
      have far : x+q ≤ m := le_of_not_gt fun small => xm.not_ge (mod.le_of_lt_add small)
      exact Finset.mem_filter.mpr ⟨h x xa m ma (x+k) (by omega) (by omega),by
        dsimp [k]; rw [Nat.cast_add,eq,ZMod.natCast_zmod_val]; abel⟩
    have le := Finset.card_le_card_of_injOn _ move
      (show Set.InjOn (fun x : ℕ => x+k) _ from fun _ _ _ _ eq => Nat.add_right_cancel eq)
    exact (Finset.card_erase_add_one hm).symm.le.trans (Nat.add_le_add_right le _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
    omega

abbrev Classes (q : ℕ) := ZMod q × ZMod q

def residue (q : ℕ) (z : Grid) : Classes q := (z.1,z.2)

def box (A : Finset Grid) (u : Classes q) := A.filter (fun z => residue q z = u)
def row (A : Finset Grid) (y : ℕ) := (A.filter fun z => z.2 = y).image Prod.fst

theorem mem_row {A : Finset Grid} {x y : ℕ} : x ∈ row A y ↔ (x,y) ∈ A := by
  simp only [row,Finset.mem_image,Finset.mem_filter]
  exact ⟨by rintro ⟨⟨u,v⟩,⟨h,rfl⟩,rfl⟩; exact h,
    fun h => ⟨(x,y),⟨h,rfl⟩,rfl⟩⟩

omit [NeZero q] in
theorem slice (A : Finset Grid) (i j : ZMod q) (y : ℕ) (eq : (y : ZMod q) = j) :
    ((box A (i,j)).filter (fun z => z.2 = y)).card = (line (row A y) i).card := by
  have inj : Set.InjOn Prod.fst
      (↑((box A (i,j)).filter (fun z => z.2 = y)) : Set Grid) :=
    fun _ hu _ hv he => Prod.ext he
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  rw [← Finset.card_image_of_injOn inj]
  congr 1
  ext x
  simp only [Finset.mem_image,box,Finset.mem_filter,line,mem_row,residue,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x',y'⟩,⟨⟨h,a,b⟩,e⟩,f⟩
    change y' = y at e
    change x' = x at f
    subst x' y'
    exact ⟨h,a⟩
  · rintro ⟨h,a⟩
    exact ⟨(x,y),⟨⟨h, a, eq⟩,rfl⟩,rfl⟩

theorem move_row {A : Finset Grid} {B : ℕ} (thin : ∀ z ∈ A, z.2 ≤ B)
    (conv : ∀ y, Consecutive (row A y)) (i k j : ZMod q) :
    (box A (i,j)).card ≤ (box A (k,j)).card + (B+1) := by
  have sum (u : Classes q) : (box A u).card =
      ∑ y ∈ Finset.range (B+1), ((box A u).filter fun z => z.2 = y).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) fun z hz =>
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (thin z (Finset.mem_filter.mp hz).1))
  rw [sum, sum]
  have term (y : ℕ) :
      ((box A (i,j)).filter (fun z => z.2 = y)).card ≤
        ((box A (k,j)).filter (fun z => z.2 = y)).card + 1 := by
    by_cases e : (y : ZMod q) = j
    · rw [slice _ _ _ _ e, slice _ _ _ _ e]
      exact interval (conv y) i k
    · have h : (box A (i,j)).filter (fun z => z.2 = y) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨m,ey⟩ := Finset.mem_filter.mp hz
        have eq : residue q z = (i,j) := (Finset.mem_filter.mp m).2
        apply e
        rw [← ey]
        exact congrArg Prod.snd eq
      rw [h, Finset.card_empty]
      omega
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
    using (Finset.sum_le_sum (s := Finset.range (B+1)) fun y _ => term y)
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Rows

