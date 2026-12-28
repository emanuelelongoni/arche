import Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Shared
namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Tables
open Shared
inductive Scheme where
  | line | parabola | look
open Scheme

def mm (x y : ℤ) := if x*y ≤ 0 then 0 else if |x| ≤ |y| then x else y

def cell (k : Scheme) (a b c d : ℤ) : ℤ :=
  match k with
  | line => 4*(b+c)
  | parabola => 3*b+6*c-d
  | look => 4*(b+c) - (mm (c-b) (d-c) - mm (b-a) (c-b))

def slide (k : Scheme) (a b : ℤ) : List ℤ → List ℤ
  | [] => [cell k a b 0 0, cell k b 0 0 0]
  | c::l => cell k a b c (l.headD 0) :: slide k b c l

def row (k : Scheme) : ℕ → List ℤ
  | 0 => []
  | n+1 => slide k (8^n) (8^n) (8^n :: row k n)

def get (l : List ℤ) (i : ℕ) : ℤ := l[i]?.getD 0

def val (d : ℤ) (l : List ℤ) (i : ℤ) : ℤ :=
  if i < 0 then d else get l i.toNat

def num (k : Scheme) (n : ℕ) (j : ℤ) := val (8^n) (row k n) (j+n-1)

@[simp] lemma get_succ (a : ℤ) (l : List ℤ) (i : ℕ) : get (a::l) (i+1) = get l i := by simp [get]

lemma move (k : Scheme) (a b : ℤ) (l : List ℤ) (i : ℕ) :
    get (slide k a b l) i =
      cell k (get (a::b::l) i) (get (b::l) i) (get l i) (get l (i+1)) := by
  induction i generalizing a b l with
  | zero => cases l with
    | nil => rfl
    | cons c l => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil =>
      rcases i with _|_|i
      · rfl
      · cases k <;> rfl
      · cases k <;> simp [slide,get,cell,mm]
    | cons c l => simpa only [slide, get_succ] using ih b c l

lemma step (k : Scheme) (n : ℕ) (j : ℤ) :
    num k (n+1) j = cell k (num k n (j-2)) (num k n (j-1)) (num k n j) (num k n (j+1)) := by
  unfold num
  push_cast
  rw [show j+((n:ℤ)+1)-1 = j+n by omega,show j-2+n-1 = j+n-3 by omega,
    show j-1+n-1 = j+n-2 by omega,show j+1+n-1 = j+n by omega]
  generalize j+(n:ℤ) = i
  by_cases hi : i < 0
  · simp only [val,if_pos hi,if_pos (show i-1 < 0 by omega),if_pos (show i-2 < 0 by omega),
      if_pos (show i-3 < 0 by omega)]
    cases k <;> simp [cell,mm,pow_succ] <;> ring
  rw [val,if_neg hi,row,move]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|h
  · rfl
  · rfl
  · rfl
  rw [show i.toNat = (i-3).toNat+1+1+1 by omega]
  simp only [get_succ,val,if_neg hi,if_neg (show ¬ i-1 < 0 by omega),
    if_neg (show ¬ i-2 < 0 by omega),if_neg (show ¬ i-3 < 0 by omega)]
  congr 2 <;> omega

set_option maxHeartbeats 3000000
example : num look 40 20 > 0 := by decide +kernel
example : num parabola 40 16 = 1592005753818688120223733027367297020 := by decide +kernel
