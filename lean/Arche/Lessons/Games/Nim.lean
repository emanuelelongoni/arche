import Mathlib

namespace Arche.Lessons.Games.Nim

variable {X : Type*} {M : X → X → Prop}

-- Normal play: a winning strategy chooses a successor defeating every reply.
noncomputable def win (w : WellFounded M) : X → Prop :=
  w.fix fun x rec => ∃ y, ∃ h : M y x, ¬ rec y h

lemma rule (w : WellFounded M) (x : X) :
    win w x ↔ ∃ y, M y x ∧ ¬ win w y := by
  unfold win
  rw [WellFounded.fix_eq]
  constructor <;> rintro ⟨y,h,n⟩ <;> exact ⟨y,h,n⟩

lemma classify (w : WellFounded M) (cold : X → Prop)
    (avoid : ∀ x, cold x → ∀ y, M y x → ¬ cold y)
    (reach : ∀ x, ¬ cold x → ∃ y, M y x ∧ cold y)
    (x : X) : win w x ↔ ¬ cold x := by
  induction x using w.induction with
  | h x ih =>
    rw [rule]
    constructor
    · rintro ⟨y,h,n⟩ c
      exact n ((ih y h).mpr (avoid x c y h))
    · intro n
      obtain ⟨y,h,c⟩ := reach x n
      exact ⟨y,h,fun u => (ih y h).mp u c⟩

def total : List ℕ → ℕ
  | [] => 0
  | a :: xs => a ^^^ total xs

def move (y x : List ℕ) : Prop :=
  ∃ l r a b, x = l ++ a :: r ∧ y = l ++ b :: r ∧ b < a

lemma ends : WellFounded move := by
  apply Subrelation.wf _ (measure List.sum).wf
  rintro _ _ ⟨l,r,a,b,rfl,rfl,h⟩
  change (l ++ b :: r).sum < (l ++ a :: r).sum
  simp [h]

lemma splitSum (l r : List ℕ) (a : ℕ) :
    total (l ++ a :: r) = a ^^^ (total l ^^^ total r) := by
  induction l with
  | nil => simp [total]
  | cons b l ih =>
    simp only [List.cons_append,total,ih]
    ac_rfl

lemma avoid (x : List ℕ) (hx : total x = 0) (y) (h : move y x) : total y ≠ 0 := by
  obtain ⟨l,r,a,b,rfl,rfl,lt⟩ := h
  rw [splitSum, Nat.xor_eq_zero_iff] at hx
  rw [splitSum,Nat.xor_ne_zero_iff]
  exact fun e => lt.ne (e.trans hx.symm)

lemma hasBit (i : ℕ) (x : List ℕ) (h : (total x).testBit i = true) :
    ∃ (l r : List ℕ) (a : ℕ), x = l ++ a :: r ∧ a.testBit i = true := by
  induction x with
  | nil => simp [total] at h
  | cons a xs ih =>
    by_cases b : a.testBit i = true
    · exact ⟨[],xs,a,rfl,b⟩
    · obtain ⟨l,r,t,e,d⟩ := ih (by simpa [total,Nat.testBit_xor,b] using h)
      exact ⟨a::l,r,t,by simp [e],d⟩

lemma reach (x : List ℕ) (h : total x ≠ 0) :
    ∃ y, move y x ∧ total y = 0 := by
  obtain ⟨i,hi,above⟩ := Nat.exists_most_significant_bit h
  obtain ⟨l,r,a,e,bit⟩ := hasBit i x hi
  let b := a ^^^ total x
  have lt : b < a := by
    refine Nat.lt_of_testBit i ?_ bit fun j hj => ?_
    · simp [b,Nat.testBit_xor,hi,bit]
    · simp [b,Nat.testBit_xor,above j hj]
  refine ⟨l ++ b :: r,⟨l,r,a,b,e,rfl,lt⟩,?_⟩
  rw [splitSum,Nat.xor_eq_zero_iff]
  unfold b
  rw [e,splitSum,Nat.xor_xor_cancel_left]

/-- comb.games.nim.proof -/
theorem cert (x : List ℕ) : win ends x ↔ total x ≠ 0 :=
  classify ends (fun y => total y = 0) avoid reach x

end Arche.Lessons.Games.Nim
