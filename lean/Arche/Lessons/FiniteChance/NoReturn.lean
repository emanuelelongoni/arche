import Mathlib
open Finset
namespace Arche.Lessons.FiniteChance.NoReturn

-- Integer counts make endpoint differences telescope without truncated subtraction.
def free : ℕ → ℤ → ℤ → ℤ
  | 0, x, b => if x = b then 1 else 0
  | m+1, x, b => free m (x+1) b + free m (x-1) b

def safe : ℕ → ℤ → ℤ → ℤ
  | 0, x, b => if x ≠ 0 ∧ x = b then 1 else 0
  | m+1, x, b => if x = 0 then 0 else safe m (x+1) b + safe m (x-1) b

lemma below (m : ℕ) (x b : ℤ) (h : b < x-m) : free m x b = 0 := by
  induction m generalizing x with
  | zero => simp [free,show x ≠ b by omega]
  | succ m ih => rw [free, ih _ (by omega),ih _ (by omega),add_zero]

lemma count (m k : ℕ) (x b : ℤ) (h : b = x + 2*k - m) :
    free m x b = (m.choose k : ℤ) := by
  induction m generalizing k x with
  | zero =>
    cases k with
    | zero => simp [free,h]
    | succ k => simp [free,show x ≠ b by omega]
  | succ m ih =>
    rw [free]
    cases k with
    | zero => rw [below _ _ _ (by omega),ih 0 _ (by omega)]; simp
    | succ k => rw [ih k _ (by omega),ih (k+1) _ (by omega),Nat.choose_succ_succ]; simp

lemma mirror (m : ℕ) (x b : ℤ) : safe m (-x) (-b) = safe m x b := by
  induction m generalizing x with
  | zero => simp [safe]
  | succ m ih =>
    rw [safe,safe,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,ih,ih]
    simp [add_comm]

-- A sum type records the choice of the next step. A bad walk has to
-- meet zero, after which there is no further restriction.
def Walk : ℕ → ℤ → ℤ → Type
  | 0, x, b => if x = b then Unit else Empty
  | m+1, x, b => Walk m (x+1) b ⊕ Walk m (x-1) b

def Bad : ℕ → ℤ → ℤ → Type
  | 0, x, b => if x = 0 then Walk 0 x b else Empty
  | m+1, x, b => if x = 0 then Walk (m+1) x b else Bad m (x+1) b ⊕ Bad m (x-1) b

instance finiteWalk (m : ℕ) (x b : ℤ) : Finite (Walk m x b) := by
  induction m generalizing x with
  | zero => rw [Walk]; split <;> infer_instance
  | succ m ih => rw [Walk]; infer_instance

lemma freeCard (m : ℕ) (x b : ℤ) : (Nat.card (Walk m x b) : ℤ) = free m x b := by
  induction m generalizing x with
  | zero => rw [Walk,free]; split <;> simp
  | succ m ih => rw [Walk,Nat.card_sum,Nat.cast_add,ih,ih,free]

-- Reverse the branch at each step before zero. At zero use the identity.
def flipPrefix (m : ℕ) (x b : ℤ) (hx : 0 ≤ x) (hb : 0 < b) :
    Bad m x b ≃ Walk m (-x) b := by
  induction m generalizing x with
  | zero =>
    rw [Bad,Walk,Walk]
    simp only [ite_eq_right (show -x ≠ b by omega)]
    by_cases h : x = 0
    · rw [ite_eq_left h,ite_eq_right (show x ≠ b by omega)]
    · rw [ite_eq_right h]
  | succ m ih =>
    rw [Bad]
    by_cases h : x = 0
    · rw [ite_eq_left h,h,neg_zero]
    rw [ite_eq_right h,Walk,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring]
    exact (Equiv.sumComm _ _).trans (Equiv.sumCongr (ih _ (by omega)) (ih _ (by omega)))

lemma removeBad (m : ℕ) (x b : ℤ) (hx : 0 ≤ x) (hb : 0 < b) :
    safe m x b = free m x b - Nat.card (Bad m x b) := by
  induction m generalizing x with
  | zero =>
    rw [safe,free,Bad]
    by_cases h : x = 0
    · simp [h,Walk,Ne.symm hb.ne']
    · simp [h]
  | succ m ih =>
    by_cases h : x = 0
    · rw [safe,Bad,ite_eq_left h,ite_eq_left h,freeCard,sub_self]
    have : Finite (Bad m (x+1) b) := Finite.of_equiv _ (flipPrefix m (x+1) b (by omega) hb).symm
    have : Finite (Bad m (x-1) b) := Finite.of_equiv _ (flipPrefix m (x-1) b (by omega) hb).symm
    rw [safe,Bad,ite_eq_right h,ite_eq_right h,Nat.card_sum,Nat.cast_add,
      ih _ (by omega),ih _ (by omega),free]
    ring

lemma reflect (m : ℕ) (x b : ℤ) (hx : 0 ≤ x) (hb : 0 < b) :
    safe m x b = free m x b - free m (-x) b := by
  rw [removeBad m x b hx hb,Nat.card_congr (flipPrefix m x b hx hb),freeCard]

def side (n : ℕ) (sign : ℤ) :=
  ∑ j ∈ range n, safe (2*n-1) sign (sign*(2*(j+1 : ℤ)))

lemma telescope (n : ℕ) (hn : 0 < n) :
    side n 1 = ((2*n-1).choose n : ℤ) := by
  let F (j : ℕ) : ℤ := (2*n-1).choose (n+j)
  have diff (j : ℕ) : safe (2*n-1) 1 (1*(2*(j+1 : ℤ))) = F j - F (j+1) := by
    rw [reflect _ _ _ (by decide) (by omega),count _ (n+j) _ _ (by omega),
      count _ (n+(j+1)) _ _ (by omega)]
  have endzero : F n = 0 := by simp [F,Nat.choose_eq_zero_of_lt (show 2*n-1 < n+n by omega)]
  unfold side
  simp_rw [diff]
  rw [sum_range_sub' F,endzero,sub_zero]
  simp [F]

def noReturn (n : ℕ) : ℤ :=
  if n = 0 then 1 else side n 1 + side n (-1)

/-- prob.finite.no-return.proof. Uniform path counts divided by four to the n. -/
theorem probabilities (n : ℕ) :
    (free (2*n) 0 0 : ℝ) / 4^n = (noReturn n : ℝ) / 4^n ∧
    (noReturn n : ℝ) / 4^n = ((2*n).choose n : ℝ) / 4^n := by
  have atZero := count (2*n) n 0 0 (by omega)
  have same : noReturn n = ((2*n).choose n : ℤ) := by
    by_cases hn : n = 0
    · simp [hn,noReturn]
    have symm : side n (-1) = side n 1 := by
      unfold side
      apply sum_congr rfl
      intro i _
      rw [neg_mul,mirror]
    rw [noReturn,ite_eq_right hn,symm,telescope n (by omega)]
    have e : (2*n-1).choose (n-1) = (2*n-1).choose n := by
      rw [← Nat.choose_symm (show n ≤ 2*n-1 by omega),show 2*n-1-n = n-1 by omega]
    have pas := Nat.choose_succ_succ (2*n-1) (n-1)
    simp only [Nat.succ_eq_add_one] at pas; rw [show 2*n-1+1 = 2*n by omega,show n-1+1 = n by omega,e] at pas
    rw [pas,Nat.cast_add]
  simp [same,atZero]

