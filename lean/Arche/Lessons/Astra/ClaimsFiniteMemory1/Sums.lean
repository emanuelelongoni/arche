import Mathlib
import Arche.Lessons.Astra.ClaimsFiniteMemory1.Reach

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Sums

abbrev Col (A : Type) := A → Bool
variable {A : Type}

def extend {B : Type} (x : B) (v : A → B) : Option A → B
  | none => x
  | some i => v i

def values : List (Col A) → A → ℕ
  | [], _ => 0
  | d :: w, i => (d i).toNat + 2 * values w i

structure Machine (A : Type) where
  Q : Type
  [enum : Fintype Q]
  [eq : DecidableEq Q]
  start : Q
  step : Q → Col A → Q
  accept : Q → Bool

attribute [instance] Machine.enum Machine.eq

def Machine.run (M : Machine A) (w : List (Col A)) :=
  M.accept (w.foldl M.step M.start)

def combine (f : Bool → Bool → Bool) (M N : Machine A) : Machine A where
  Q := M.Q × N.Q
  start := (M.start, N.start)
  step q d := (M.step q.1 d, N.step q.2 d)
  accept q := f (M.accept q.1) (N.accept q.2)

theorem combine_run (f : Bool → Bool → Bool) (M N : Machine A) (w : List (Col A)) :
    (combine f M N).run w = f (M.run w) (N.run w) := by
  have aux (q : M.Q) (r : N.Q) : w.foldl (combine f M N).step (q,r) =
      (w.foldl M.step q, w.foldl N.step r) := by
    induction w generalizing q r with
    | nil => rfl
    | cons d w ih => exact ih (M.step q d) (N.step r d)
  simp only [Machine.run, combine] at *
  rw [aux]

def flipAnswer (M : Machine A) : Machine A := {M with accept := fun q => !(M.accept q)}

inductive Term (A : Type)
  | var (i : A)
  | num (n : ℕ)
  | add (l r : Term A)

namespace Term

def eval (v : A → ℕ) : Term A → ℕ
  | var i => v i
  | num n => n
  | add l r => l.eval v + r.eval v

def offset (t : Term A) := t.eval (fun _ => 0)

def weight : Term A → ℕ
  | var _ => 1
  | num _ => 0
  | add l r => l.weight + r.weight

def bit (d : Col A) : Term A → ℕ
  | var i => (d i).toNat
  | num _ => 0
  | add l r => l.bit d + r.bit d

theorem bound (d : Col A) (t : Term A) : t.bit d ≤ t.weight := by
  induction t with
  | var i => simp [bit, weight, Bool.toNat_le]
  | num => exact le_rfl
  | add _ _ l r => exact Nat.add_le_add l r

def body (v : A → ℕ) : Term A → ℕ
  | var i => v i
  | num _ => 0
  | add l r => l.body v + r.body v

theorem decompose (v : A → ℕ) (t : Term A) : t.eval v = t.offset + t.body v := by
  unfold offset
  induction t <;> simp_all [eval, body]; omega

theorem next (d : Col A) (w : List (Col A)) (t : Term A) :
    t.body (values (d :: w)) = t.bit d + 2 * t.body (values w) := by
  induction t <;> simp_all [values, bit, body]; omega

theorem zero (t : Term A) : t.body (values []) = 0 := by
  induction t <;> simp_all [values, body]

abbrev Carry (t : Term A) := Fin (t.offset + t.weight + 1)

def initial (t : Term A) : t.Carry := ⟨t.offset, by omega⟩

def carry (t : Term A) (c : t.Carry) (d : Col A) : t.Carry :=
  ⟨(c.val + t.bit d) / 2, by have := t.bound d; omega⟩

end Term

abbrev equal (l r : Term A) : Machine A where
  Q := Option (l.Carry × r.Carry)
  start := some (l.initial,r.initial)
  step q d := match q with
    | none => none
    | some (x,y) =>
      if (x.val + l.bit d) % 2 = (y.val + r.bit d) % 2 then
        some (l.carry x d, r.carry y d)
      else none
  accept q := match q with
    | none => false
    | some (x,y) => decide (x.val = y.val)

theorem equal_run (l r : Term A) (w : List (Col A)) :
    (equal l r).run w = true ↔ l.eval (values w) = r.eval (values w) := by
  have lost (u : List (Col A)) : u.foldl (equal l r).step none = none := by
    induction u with
    | nil => rfl
    | cons d u ih => exact ih
  have aux (x : l.Carry) (y : r.Carry) :
      (equal l r).accept (w.foldl (equal l r).step (some (x,y))) = true ↔
      x.val + l.body (values w) = y.val + r.body (values w) := by
    induction w generalizing x y with
    | nil => simp [equal, Term.zero]
    | cons d w ih =>
      rw [List.foldl_cons, Term.next, Term.next]
      by_cases h : (x.val + l.bit d) % 2 = (y.val + r.bit d) % 2
      · rw [show (equal l r).step (some (x,y)) d = some (l.carry x d,r.carry y d)
            from if_pos h, ih]
        simp only [Term.carry]
        omega
      · rw [show (equal l r).step (some (x,y)) d = none from if_neg h, lost]
        change false = true ↔ _
        simp only [Bool.false_eq_true, false_iff]
        omega
  rw [Term.decompose, Term.decompose (values w) r]
  exact aux l.initial r.initial

/-- Guess the new bit, retaining all possible successor states. -/
variable (M : Machine (Option A))

def successors (s : Finset M.Q) (d : Col A) : Finset M.Q :=
  s.biUnion fun q => {M.step q (extend false d), M.step q (extend true d)}

def pad (q : M.Q) (b : Bool) := M.step q (extend b (fun _ => false))

def project : Machine A where
  Q := Finset M.Q
  start := {M.start}
  step := successors M
  accept s := s.toList.any (Reach.reach (pad M) M.accept)

def path (q : M.Q) : List (Col A) → Prop
  | [] => ∃ u : List Bool, M.accept (u.foldl (pad M) q) = true
  | d :: w => ∃ b, path (M.step q (extend b d)) w

theorem paths (s : Finset M.Q) (w : List (Col A)) :
    (project M).accept (w.foldl (successors M) s) = true ↔ ∃ q ∈ s, path M q w := by
  induction w generalizing s with
  | nil => simp [project, List.any_eq_true, Reach.correct, path]
  | cons d w ih =>
    rw [List.foldl_cons, ih]
    simp only [successors, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, path]
    constructor
    · rintro ⟨r, ⟨q,hq,rfl|rfl⟩,h⟩
      · exact ⟨q,hq,false,h⟩
      · exact ⟨q,hq,true,h⟩
    · rintro ⟨q,hq,(_|_),h⟩
      · exact ⟨_,⟨q,hq,Or.inl rfl⟩,h⟩
      · exact ⟨_,⟨q,hq,Or.inr rfl⟩,h⟩

def binary : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * binary w

theorem bits (y : ℕ) : ∃ w, binary w = y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy : y = 0
    · exact ⟨[],hy.symm⟩
    obtain ⟨w,hw⟩ := ih (y/2) (by omega)
    refine ⟨decide (y % 2 = 1) :: w, ?_⟩
    rw [binary, hw]
    by_cases h : y % 2 = 1 <;> simp [h] <;> omega

def padded (u : List Bool) : List (Col (Option A)) :=
  u.map fun b => extend b fun _ => false

theorem padded_values (u : List Bool) :
    values (padded (A := A) u) = extend (binary u) (fun _ => 0) := by
  induction u with
  | nil => funext i; cases i <;> rfl
  | cons b u ih =>
    rw [show padded (A := A) (b :: u) = extend b (fun _ => false) :: padded u from rfl]
    funext i
    rw [values, ih]
    cases i <;> simp [extend,binary]

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Sums
