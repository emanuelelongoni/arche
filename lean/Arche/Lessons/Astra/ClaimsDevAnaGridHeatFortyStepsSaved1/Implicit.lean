import Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Maximum

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Implicit
noncomputable section

open Maximum
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def D : ℕ := 100000000000
def B : ℕ := 1000000000000

/-- Each column is one base B digit, in increasing order from the left end. -/
def col (a j : ℕ) := a / B^j % B

def init (n : ℕ) : ℕ := match n with
| 0 => 0
| k+1 => init k + (D / 50 * min k (100-k)) * B^k

/-- Approximate tridiagonal sweep. Correctness is checked independently
by the residual test below, so division here may round down. -/
def sweep (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
| 0, _, _, _, _ => 0
| k+1, x, a, b, d =>
  let A := x % B * d + s*a
  let C := s*d
  let E := (1+2*s)*d - s*b
  let r := sweep s k (x/B) A C E
  (A+C*(r%B))/E + B*r

def nextRow (s x : ℕ) := B * sweep s 99 (x/B) 0 0 1

def test (s x y j : ℕ) : Bool :=
  let a := (1+2*s)*col y j
  let b := col x j + s*(col y (j-1) + col y (j+1))
  decide (a ≤ b+110) && decide (b ≤ a+110)

def check (s x y : ℕ) :=
  col y 0 == 0 && col y 100 == 0 && (List.range 99).all (fun i => test s x y (i+1))

def run (s : ℕ) : ℕ → ℕ
| 0 => init 101
| n+1 => nextRow s (run s n)

def good (s : ℕ) : ℕ → Bool
| 0 => true
| n+1 => good s n && check s (run s n) (run s (n+1))

def verifies (s n lo hi : ℕ) : Bool :=
  good s n && decide (lo * 1000000 + n*110 < col (run s n) 50) &&
    decide (col (run s n) 50 + n*110 < hi * 1000000)


abbrev Row := Fin 101 → ℝ
def tent (j : Fin 101) : ℝ := 1 - |2*(j.val:ℝ)/100 - 1|
def approx (x : ℕ) (j : Fin 101) : ℝ := (col x j.val : ℝ) / 100000000000

lemma initial : approx (init 101) = tent := by
  have hc : ∀ j : Fin 101, col (init 101) j.val = 2000000000 * min j.val (100-j.val) := by
    decide +kernel
  funext j
  rw [approx, hc,tent]
  have h : j.val ≤ 100 := by omega
  by_cases q : j.val ≤ 50
  · rw [min_eq_left (by omega)]
    push_cast
    rw [abs_of_nonpos (by have : (j.val : ℝ) ≤ 50 := by exact_mod_cast q
                          linarith)]
    ring
  · rw [min_eq_right (by omega), Nat.cast_mul, Nat.cast_sub h]
    push_cast
    have q' : 50 ≤ (j.val:ℝ) := by exact_mod_cast (show 50 ≤ j.val by omega)
    rw [abs_of_nonneg (by linarith)]
    ring

/-- Unique solution at each step with fixed ends. -/
def heat (s : ℝ) (hs : 0 < s) : ℕ → Row
| 0 => tent
| k+1 => (rod s hs (heat s hs k)).1.choose

lemma residual {s x y : ℕ} (ht : check s x y = true) (j : Fin 101) :
    |system (@right 100) left s (approx y) j - data (approx x) j| ≤ 110 / 100000000000 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ht
  by_cases hj : 0 < j.val ∧ j.val < 100
  · have c := ht.2 (j.val-1) (by omega)
    rw [Nat.sub_add_cancel hj.1] at c
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at c
    have c1 := Nat.cast_le (α := ℝ) |>.mpr c.1
    have c2 := Nat.cast_le (α := ℝ) |>.mpr c.2
    push_cast at c1 c2
    simp only [system,LinearMap.coe_mk,AddHom.coe_mk,right,left,data,dite_eq_left hj,ite_eq_left hj,approx]
    rw [abs_le]
    constructor <;> linarith
  · have z : col y j.val = 0 := by
      rcases (show j.val = 0 ∨ j.val = 100 by omega) with h|h
      · rw [h,ht.1.1]
      · rw [h,ht.1.2]
    simp only [system,LinearMap.coe_mk,AddHom.coe_mk,right,left,data,dite_eq_right hj,ite_eq_right hj,approx,z]
    norm_num

lemma error (s : ℕ) (hs : 0 < (s:ℝ)) (n : ℕ) (h : good s n = true) :
    ∀ j, |approx (run s n) j - heat s hs n j| ≤ n * (110 / 100000000000 : ℝ) := by
  induction n with
  | zero => simp [run,heat,initial]
  | succ k ih =>
    rw [good, Bool.and_eq_true] at h
    have old := ih h.1
    have he := (rod_iff _ _ _).mp (show Rod (M:=100) s (heat s hs k) (heat s hs (k+1)) from
      (rod s hs (heat s hs k)).1.choose_spec.1)
    intro j
    rw [abs_le]
    apply bounds (@right 100) left hs (approx (run s (k+1)) - heat s hs (k+1)) _ j
    intro i
    rw [map_sub,he,Pi.sub_apply,← abs_le]
    have a := residual h.2 i
    have b : |data (approx (run s k)) i - data (heat s hs k) i| ≤
        k * (110 / 100000000000 : ℝ) := by
      unfold data
      split
      · exact old i
      · simp
    push_cast
    linarith [abs_sub_le (system (@right 100) left s (approx (run s (k+1))) i)
      (data (approx (run s k)) i) (data (heat s hs k) i)]

lemma interval {s n lo hi : ℕ} (hs : 0 < (s:ℝ)) (h : verifies s n lo hi = true) :
    (lo:ℝ) / 100000 < heat s hs n 50 ∧ heat s hs n 50 < (hi:ℝ) / 100000 := by
  simp only [verifies, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := Nat.cast_lt (α := ℝ) |>.mpr h.1.2
  have b := Nat.cast_lt (α := ℝ) |>.mpr h.2
  push_cast at a b
  have e := abs_le.mp (error s hs n h.1.1 50)
  rw [approx,show (50 : Fin 101).val = 50 by rfl] at e
  constructor <;> linarith

lemma small : verifies 50 20 30850 30950 = true := by decide +kernel
lemma medium : verifies 10 100 30355 30365 = true := by decide +kernel
lemma large : verifies 5 200 30285 30295 = true := by decide +kernel

def middle (n : ℕ) (hn : 0 < n) :=
  heat ((100:ℝ)^2/(10*n)) (by positivity) n 50

theorem certificate :
    0.3085 < middle 20 (by decide) ∧ middle 20 (by decide) < 0.3095 ∧
    0.30355 < middle 100 (by decide) ∧ middle 100 (by decide) < 0.30365 ∧
    0.30285 < middle 200 (by decide) ∧ middle 200 (by decide) < 0.30295 := by
  have a := interval (by norm_num) small
  have b := interval (by norm_num) medium
  have c := interval (by norm_num) large
  norm_num [middle] at a b c ⊢
  exact ⟨a.1,a.2,b.1,b.2,c⟩


end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Implicit
