import Mathlib

namespace Arche.Lessons.Cosets.ProductExamples
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def multiples {n : ℕ} [NeZero n] (a : ZMod n) := Finset.univ.image fun i : ZMod n => i*a
def sums {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) :=
  (A ×ˢ B).image fun p => p.1 + p.2
def row (x : ZMod 12) := (multiples 3).image (x + ·)

theorem twelve :
    (multiples 2 : Finset (ZMod 12)) = {0,2,4,6,8,10} ∧
    (multiples 2 : Finset (ZMod 12)) ∩ multiples 3 = {0,6} ∧
    row 0 = row 6 ∧ row 0 = {0,3,6,9} ∧
    row 2 = row 8 ∧ row 2 = {2,5,8,11} ∧
    row 4 = row 10 ∧ row 4 = {1,4,7,10} ∧
    (sums (multiples 2) (multiples 3) : Finset (ZMod 12)) = Finset.univ ∧
    3*4 = 6*4/2 ∧ 6*4/2 = (12 : ℕ) := by decide

def data (a b : ZMod 30) :=
  let H := multiples a
  let K := multiples b
  (H.card,K.card,30/H.card,30/K.card,(H ∩ K).card,(sums H K).card)

theorem thirty : data 15 10 = (2,3,15,10,1,6) ∧ data 5 3 = (6,10,5,3,2,30) := by decide

def reflect (b : ℤ) : Equiv.Perm ℤ where
  toFun x := b - x
  invFun x := b - x
  left_inv x := sub_sub_cancel b x
  right_inv x := sub_sub_cancel b x

def s := reflect 0
def t := reflect 1

theorem powers (n : ℕ) (x : ℤ) : ((s*t)^n) x = x - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change 0 - (1 - (x - (n : ℤ))) = x - ↑(n+1)
    omega

open scoped Pointwise
theorem reflections :
    s*s = 1 ∧ t*t = 1 ∧ s ≠ 1 ∧ t ≠ 1 ∧
    ({1,s} : Set (Equiv.Perm ℤ)) ∩ {1,t} = {1} ∧
    ({1,s} : Set (Equiv.Perm ℤ)) * {1,t} = {1,s,t,s*t} ∧
    Set.ncard ({1,s,t,s*t} : Set (Equiv.Perm ℤ)) = 4 ∧
    (∀ n : ℕ, 0 < n → (s*t)^n ≠ 1) ∧ (s*t)^2 ∉ ({1,s,t,s*t} : Set (Equiv.Perm ℤ)) := by
  have sep {a b : Equiv.Perm ℤ} (h : a 3 ≠ b 3) : a ≠ b := fun e => h (congrArg (fun f : Equiv.Perm ℤ => f 3) e)
  have so : s ≠ 1 := sep (by decide)
  have to' : t ≠ 1 := sep (by decide)
  have st : s ≠ t := sep (by decide)
  have po : s*t ≠ 1 := sep (by decide)
  have ps : s*t ≠ s := sep (by decide)
  have pt : s*t ≠ t := sep (by decide)
  refine ⟨Equiv.ext (fun x => sub_sub_cancel 0 x), Equiv.ext (fun x => sub_sub_cancel 1 x),
    so, to', ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1,Or.inl rfl,1,Or.inl rfl,one_mul _⟩
      · exact ⟨s,Or.inr rfl,1,Or.inl rfl,mul_one _⟩
      · exact ⟨1,Or.inl rfl,t,Or.inr rfl,one_mul _⟩
      · exact ⟨s,Or.inr rfl,t,Or.inr rfl,rfl⟩
  · classical
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton] <;> simp [so.symm,to'.symm,po.symm,st,ps.symm,pt.symm]
  · intro n hn he
    have e := powers n 0
    rw [he, Equiv.Perm.one_apply] at e
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨sep (by decide),sep (by decide),sep (by decide),sep (by decide)⟩

end Arche.Lessons.Cosets.ProductExamples
