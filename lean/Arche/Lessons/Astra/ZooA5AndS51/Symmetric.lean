import Arche.Lessons.CertFour.PermSmall.Shared


namespace Arche.Lessons.Astra.ZooA5AndS51.Symmetric

open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall.Shared
set_option maxHeartbeats 3500000
abbrev S := Perm (Fin 5)
def row (m : Multiset ℕ) := Finset.univ.filter fun g : S => g.cycleType = m
lemma mem_row {g : S} {m} : g ∈ row m ↔ g.cycleType = m := by simp [row]

-- Choose supports and cyclic orders, starting each cycle at its minimum.
-- For pairs of pairs put the pair with the least entry first.
def choices0 : Finset S := {1}
lemma count0 : (row 0).card = 1 := by
  have he : row 0 = choices0 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices1 : Finset S := {swap 0 1,
  swap 0 2,
  swap 0 3,
  swap 0 4,
  swap 1 2,
  swap 1 3,
  swap 1 4,
  swap 2 3,
  swap 2 4,
  swap 3 4}
lemma count1 : (row {2}).card = 10 := by
  have he : row {2} = choices1 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices2 : Finset S := {swap 0 1 * swap 2 3,
  swap 0 1 * swap 2 4,
  swap 0 1 * swap 3 4,
  swap 0 2 * swap 1 3,
  swap 0 2 * swap 1 4,
  swap 0 2 * swap 3 4,
  swap 0 3 * swap 1 2,
  swap 0 3 * swap 1 4,
  swap 0 3 * swap 2 4,
  swap 0 4 * swap 1 2,
  swap 0 4 * swap 1 3,
  swap 0 4 * swap 2 3,
  swap 1 2 * swap 3 4,
  swap 1 3 * swap 2 4,
  swap 1 4 * swap 2 3}
lemma count2 : (row {2,2}).card = 15 := by
  have he : row {2,2} = choices2 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices3 : Finset S := {c[0,1,2],
  c[0,1,3],
  c[0,1,4],
  c[0,2,1],
  c[0,2,3],
  c[0,2,4],
  c[0,3,1],
  c[0,3,2],
  c[0,3,4],
  c[0,4,1],
  c[0,4,2],
  c[0,4,3],
  c[1,2,3],
  c[1,2,4],
  c[1,3,2],
  c[1,3,4],
  c[1,4,2],
  c[1,4,3],
  c[2,3,4],
  c[2,4,3]}
lemma count3 : (row {3}).card = 20 := by
  have he : row {3} = choices3 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices4 : Finset S := {c[0,1,2] * swap 3 4,
  c[0,1,3] * swap 2 4,
  c[0,1,4] * swap 2 3,
  c[0,2,1] * swap 3 4,
  c[0,2,3] * swap 1 4,
  c[0,2,4] * swap 1 3,
  c[0,3,1] * swap 2 4,
  c[0,3,2] * swap 1 4,
  c[0,3,4] * swap 1 2,
  c[0,4,1] * swap 2 3,
  c[0,4,2] * swap 1 3,
  c[0,4,3] * swap 1 2,
  c[1,2,3] * swap 0 4,
  c[1,2,4] * swap 0 3,
  c[1,3,2] * swap 0 4,
  c[1,3,4] * swap 0 2,
  c[1,4,2] * swap 0 3,
  c[1,4,3] * swap 0 2,
  c[2,3,4] * swap 0 1,
  c[2,4,3] * swap 0 1}
lemma count4 : (row {3,2}).card = 20 := by
  have he : row {3,2} = choices4 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices5 : Finset S := {c[0,1,2,3],
  c[0,1,2,4],
  c[0,1,3,2],
  c[0,1,3,4],
  c[0,1,4,2],
  c[0,1,4,3],
  c[0,2,1,3],
  c[0,2,1,4],
  c[0,2,3,1],
  c[0,2,3,4],
  c[0,2,4,1],
  c[0,2,4,3],
  c[0,3,1,2],
  c[0,3,1,4],
  c[0,3,2,1],
  c[0,3,2,4],
  c[0,3,4,1],
  c[0,3,4,2],
  c[0,4,1,2],
  c[0,4,1,3],
  c[0,4,2,1],
  c[0,4,2,3],
  c[0,4,3,1],
  c[0,4,3,2],
  c[1,2,3,4],
  c[1,2,4,3],
  c[1,3,2,4],
  c[1,3,4,2],
  c[1,4,2,3],
  c[1,4,3,2]}
lemma count5 : (row {4}).card = 30 := by
  have he : row {4} = choices5 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices6 : Finset S := {c[0,1,2,3,4],
  c[0,1,2,4,3],
  c[0,1,3,2,4],
  c[0,1,3,4,2],
  c[0,1,4,2,3],
  c[0,1,4,3,2],
  c[0,2,1,3,4],
  c[0,2,1,4,3],
  c[0,2,3,1,4],
  c[0,2,3,4,1],
  c[0,2,4,1,3],
  c[0,2,4,3,1],
  c[0,3,1,2,4],
  c[0,3,1,4,2],
  c[0,3,2,1,4],
  c[0,3,2,4,1],
  c[0,3,4,1,2],
  c[0,3,4,2,1],
  c[0,4,1,2,3],
  c[0,4,1,3,2],
  c[0,4,2,1,3],
  c[0,4,2,3,1],
  c[0,4,3,1,2],
  c[0,4,3,2,1]}
lemma count6 : (row {5}).card = 24 := by
  have he : row {5} = choices6 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def counts : Prop := (row 0).card = 1 ∧
  (row {2}).card = 10 ∧
  (row {2,2}).card = 15 ∧
  (row {3}).card = 20 ∧
  (row {3,2}).card = 20 ∧
  (row {4}).card = 30 ∧
  (row {5}).card = 24
def properties (x : S) : Prop :=
  (x.cycleType = 0 ∧ orderOf x = 1 ∧ sign x = 1) ∨
  (x.cycleType = {2} ∧ orderOf x = 2 ∧ sign x = -1) ∨
  (x.cycleType = {2,2} ∧ orderOf x = 2 ∧ sign x = 1) ∨
  (x.cycleType = {3} ∧ orderOf x = 3 ∧ sign x = 1) ∨
  (x.cycleType = {3,2} ∧ orderOf x = 6 ∧ sign x = -1) ∨
  (x.cycleType = {4} ∧ orderOf x = 4 ∧ sign x = -1) ∨
  (x.cycleType = {5} ∧ orderOf x = 5 ∧ sign x = 1)
lemma props (x : S) : properties x := by
  have key : ∀ t ∈ parts7.powerset, t.sum ≤ 5 → t = 0 ∨ t = {2} ∨ t = {2,2} ∨ t = {3} ∨ t = {3,2} ∨ t = {4} ∨ t = {5} := by decide +kernel
  have hs : x.cycleType.sum ≤ 5 := by simpa using sum_cycleType_le x
  have h := key _ (le_parts7 _ (hs.trans (by decide)) fun _ h => two_le_of_mem_cycleType h) hs
  unfold properties
  rw [sign_of_cycleType, ← lcm_cycleType]
  rcases h with h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel

open Classical in
noncomputable def orders (k : ℕ) := Finset.univ.filter (fun x : S => orderOf x = k)

def distribution : Prop := (orders 1).card = 1 ∧
  (orders 2).card = 25 ∧
  (orders 3).card = 20 ∧
  (orders 4).card = 30 ∧
  (orders 5).card = 24 ∧
  (orders 6).card = 20
lemma totals : distribution := by
  have he : orders 1 = row 0 ∧ orders 2 = row {2} ∪ row {2,2} ∧
      orders 3 = row {3} ∧ orders 4 = row {4} ∧ orders 5 = row {5} ∧ orders 6 = row {3,2} := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ext x <;> simp only [orders, Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_union,mem_row] <;>
      rcases props x with ⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩ <;> rw [e,h] <;> decide
  have hd : Disjoint (row {2}) (row {2,2}) := by
    rw [Finset.disjoint_left]
    intro x h h'
    exact (by decide : ({2} : Multiset ℕ) ≠ {2,2}) ((mem_row.mp h).symm.trans (mem_row.mp h'))
  obtain ⟨a,b,c,d,e,f⟩ := he
  unfold distribution
  rw [a,b,c,d,e,f,Finset.card_union_of_disjoint hd,count0,count1,count2,count3,count4,count5,count6]
  decide

abbrev t : S := swap 0 1
abbrev d : S := t * swap 2 3
abbrev r : S := c[0,1,2]
abbrev z : S := r * swap 3 4
abbrev q : S := c[0,1,2,3]
abbrev x : S := c[0,1,2,3,4]
lemma expo : Monoid.exponent S = 60 := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd.mpr
    intro g
    rcases props g with ⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩ <;> rw [e] <;> decide
  · have h := Nat.lcm_dvd (Monoid.order_dvd_exponent r)
      (Nat.lcm_dvd (Monoid.order_dvd_exponent q) (Monoid.order_dvd_exponent x))
    rw [← lcm_cycleType, ← lcm_cycleType, ← lcm_cycleType, show r.cycleType = {3} by decide +kernel,
      show q.cycleType = {4} by decide +kernel,show x.cycleType = {5} by decide +kernel] at h
    exact h


end Arche.Lessons.Astra.ZooA5AndS51.Symmetric
