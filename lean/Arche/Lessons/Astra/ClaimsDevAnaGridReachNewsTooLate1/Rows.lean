import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Cos
import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Evolve
namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Rows
open Shared Evolve

def get (l : List ℤ) (i : ℕ) := l[i]?.getD 0

def readAt (l : List ℤ) (i : ℤ) := if i < 0 then 0 else get l i.toNat

def shift (b : Bool) (x y : ℤ) : List ℤ → List ℤ
  | [] => [stencil b x y 0, stencil b y 0 0]
  | z :: l => stencil b x y z :: shift b y z l

def radius (n : ℕ) := 2*n/5
def row (c : ℕ → ℤ) (n : ℕ) (b : Bool) : ℕ → List ℤ
  | 0 => List.ofFn fun i : Fin (2*radius n+1) => initial c n (i.val - (radius n : ℤ))
  | s+1 => shift b 0 0 (row c n b s)

def delta (c : ℕ → ℤ) (n : ℕ) (b : Bool) (i : ℕ) :=
  |get (row c n b n) i - 4^n * initial c n ((i:ℤ) - (radius n + n : ℕ) - (↑(n/2 : ℕ) : ℤ))|

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

@[simp] lemma succ_get (x : ℤ) (l : List ℤ) (i : ℕ) : get (x::l) (i+1) = get l i := by simp [get]

lemma move (b : Bool) (x y : ℤ) (l : List ℤ) (i : ℕ) :
    get (shift b x y l) i = stencil b (get (x::y::l) i) (get (y::l) i) (get l i) := by
  induction i generalizing x y l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil =>
      rcases i with _|_|i
      · rfl
      · cases b <;> rfl
      · cases b <;> simp [shift,get,stencil]
    | cons z l => simpa only [shift,succ_get] using ih y z l

lemma advance (b : Bool) (l : List ℤ) (i : ℤ) :
    readAt (shift b 0 0 l) i = stencil b (readAt l (i-2)) (readAt l (i-1)) (readAt l i) := by
  by_cases hi : i < 0
  · simp only [readAt,ite_eq_left hi,ite_eq_left (show i-1 < 0 by omega),
      ite_eq_left (show i-2 < 0 by omega)]
    cases b <;> rfl
  rw [readAt,ite_eq_right hi,move]
  rcases (show i=0 ∨ i=1 ∨ 2 ≤ i by omega) with rfl|rfl|h
  · rfl
  · rfl
  rw [show i.toNat = (i-2).toNat+1+1 by omega]
  simp only [succ_get,readAt,ite_eq_right hi,ite_eq_right (show ¬ i-1 < 0 by omega),
    ite_eq_right (show ¬ i-2 < 0 by omega)]
  congr 2 <;> omega

lemma outside (c : ℕ → ℤ) (n : ℕ) (j : ℤ)
    (h : j < -(radius n:ℤ) ∨ (radius n:ℤ) < j) : initial c n j = 0 := by
  unfold initial
  unfold radius at h
  rw [ite_eq_right (by omega)]

lemma represents (c : ℕ → ℤ) (n : ℕ) (b : Bool) (s : ℕ) (j : ℤ) :
    approx c n b s j = readAt (row c n b s) (j + (↑(radius n + s) : ℤ)) := by
  induction s generalizing j with
  | zero =>
    simp only [approx,row,readAt,Nat.add_zero]
    split
    · exact outside _ _ _ (by omega)
    · unfold get
      rw [List.getElem?_ofFn]
      split
      · simp only [Option.getD_some]
        congr 1
        omega
      · exact outside _ _ _ (by omega)
  | succ s ih =>
    simp only [approx,row,advance,ih]
    congr 2 <;> omega

lemma lengthShift (b : Bool) (x y : ℤ) (l : List ℤ) :
    (shift b x y l).length = l.length + 2 := by
  induction l generalizing x y with
  | nil => rfl
  | cons z l ih => simp [shift,ih]

lemma lengthRow (c : ℕ → ℤ) (n : ℕ) (b : Bool) (s : ℕ) :
    (row c n b s).length = 2*(radius n+s)+1 := by
  induction s with
  | zero => simp [row]
  | succ s ih => rw [row,lengthShift,ih]; omega

def offset (n i : ℕ) : ℤ := (i:ℤ) - (radius n+n : ℕ)

lemma eq_delta (n : ℕ) (both : Bool) (i : ℕ) :
    |approx Cos.c n both n (offset n i) - 4^n * initial Cos.c n
      (offset n i - (↑(n/2 : ℕ) : ℤ))| = delta Cos.c n both i := by
  rw [represents,offset,sub_add_cancel,readAt,ite_eq_right (by omega),Int.toNat_natCast]
  rfl

lemma global (n : ℕ) (both : Bool) (b : ℤ)
    (small : 200 * (6^n + 4^n) < b * (D * 4^n))
    (h : ∀ i : Fin (2*(radius n+n)+1), 200*(delta Cos.c n both i.val + (6^n + 4^n)) <
      b * (D * 4^n)) (j : ℤ) :
    200*(|approx Cos.c n both n j - 4^n * initial Cos.c n (j - (↑(n/2 : ℕ) : ℤ))| +
      (6^n + 4^n)) < b * (D * 4^n) := by
  by_cases hj : -(↑(radius n+n) : ℤ) ≤ j ∧ j ≤ (↑(radius n+n) : ℤ)
  · let i : Fin (2*(radius n+n)+1) := ⟨(j+(radius n+n : ℕ)).toNat,by omega⟩
    have e := h i
    rw [← eq_delta, show offset n i.val = j by unfold offset i; simp; omega] at e
    exact e
  have zero : approx Cos.c n both n j = 0 := by
    rw [represents,readAt]
    split
    · rfl
    · rw [get,List.getElem?_eq_none (by rw [lengthRow];omega)]
      rfl
  rw [zero,outside _ _ _ (by omega)]
  simpa using small

