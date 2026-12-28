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
  · simp only [val,ite_eq_left hi,ite_eq_left (show i-1 < 0 by omega),ite_eq_left (show i-2 < 0 by omega),
      ite_eq_left (show i-3 < 0 by omega)]
    cases k <;> simp [cell,mm,pow_succ] <;> ring
  rw [val,ite_eq_right hi,row,move]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|h
  · rfl
  · rfl
  · rfl
  rw [show i.toNat = (i-3).toNat+1+1+1 by omega]
  simp only [get_succ,val,ite_eq_right hi,ite_eq_right (show ¬ i-1 < 0 by omega),
    ite_eq_right (show ¬ i-2 < 0 by omega),ite_eq_right (show ¬ i-3 < 0 by omega)]
  congr 2 <;> omega

noncomputable section
def update (k : Scheme) (v : ℤ → ℝ) (j : ℤ) :=
  match k with
  | line => v j / 2 + v (j-1) / 2
  | parabola => 3/8 * v (j-1) + 3/4 * v j - 1/8 * v (j+1)
  | look => rule (1/2) v j

def heat (k : Scheme) (n : ℕ) := (update k)^[n] (fun j => if j ≤ 0 then 1 else 0)

lemma scale (x y : ℤ) (d : ℝ) (hd : 0 < d) :
    minmod (x/d) (y/d) = (mm x y : ℝ) / d := by
  have a : ((x:ℝ)/d)*((y:ℝ)/d) ≤ 0 ↔ x*y ≤ 0 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity), zero_mul]
    norm_cast
  have b : |(x:ℝ)/d| ≤ |(y:ℝ)/d| ↔ |x| ≤ |y| := by
    rw [abs_div, abs_div, abs_of_pos hd, div_le_div_iff_of_pos_right hd]
    norm_cast
  simp only [minmod,mm,a,b]
  split_ifs <;> simp

lemma exact_heat (k : Scheme) (n : ℕ) (j : ℤ) :
    heat k n j = (num k n j : ℝ) / 8^n := by
  induction n generalizing j with
  | zero =>
    simp [heat,num,val,row,get,show j-1 < 0 ↔ j ≤ 0 by omega]
  | succ n ih =>
    rw [show heat k (n+1) = update k (heat k n) from Function.iterate_succ_apply' _ _ _, step]
    cases k
    · simp only [update,ih,cell]
      push_cast
      ring
    · simp only [update,ih,cell]
      push_cast
      ring
    · simp only [update,rule,Shared.slope,ih,cell, show j-1-1 = j-2 by omega, sub_add_cancel]
      simp only [← sub_div, ← Int.cast_sub, scale _ _ _ (by positivity : (0:ℝ) < 8^n)]
      push_cast
      ring

/-- Displayed entries in hundredths, with strict errors excluding ties. -/
theorem eight :
    ∀ i : Fin 8,
      |heat line 8 i.val - (![100,100,96,86,64,36,14,4] i : ℝ)/100| < 1/200 ∧
      |heat parabola 8 i.val - (![95,106,117,99,56,21,5,1] i : ℝ)/100| < 1/200 := by
  intro i
  rw [exact_heat,exact_heat]
  have h : ∀ j : Fin 8, num line 8 j.val = ![16777216,16711680,16187392,14352384,10682368,6094848,2424832,589824] j ∧
      num parabola 8 j.val = ![15988995,17787357,19696365,16525701,9422325,3523257,828873,111537] j := by decide +kernel
  rw [(h i).1,(h i).2]
  fin_cases i <;> norm_num [abs_lt]

def middle (k : Scheme) : Set ℤ := {j | 1/10 < heat k 40 j ∧ heat k 40 j < 9/10}

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Only the 120 positions from -39 through 80 can differ from the constant tails. -/
lemma verify (k : Scheme) (m p a b : ℤ) (lo : 8^40 ≤ m)
    (bounds : -39 ≤ a ∧ b ≤ 80) (len : (row k 40).length = 120)
    (peak : num k 40 p = m)
    (check : ∀ i : Fin 120, num k 40 (i.val-39 : ℤ) ≤ m ∧
      (8^40 < 10 * num k 40 (i.val-39 : ℤ) ∧ 10 * num k 40 (i.val-39 : ℤ) < 9*8^40 ↔
        a ≤ (i.val:ℤ)-39 ∧ (i.val:ℤ)-39 ≤ b)) :
    IsGreatest (Set.range (heat k 40)) ((m:ℝ)/8^40) ∧ middle k = Set.Icc a b := by
  have all (j : ℤ) : num k 40 j ≤ m ∧
      (8^40 < 10 * num k 40 j ∧ 10 * num k 40 j < 9*8^40 ↔ a ≤ j ∧ j ≤ b) := by
    by_cases l : j < -39
    · have h : num k 40 j = 8^40 := by unfold num val; rw [ite_eq_left (by omega)]
      rw [h]
      norm_num at lo ⊢
      omega
    by_cases r : 80 < j
    · have h : num k 40 j = 0 := by
        unfold num val
        rw [ite_eq_right (by omega),get,List.getElem?_eq_none (by omega)]
        rfl
      rw [h]
      norm_num at lo ⊢
      omega
    have h := check ⟨(j+39).toNat, by omega⟩
    simpa only [show (((j+39).toNat : ℤ)-39) = j by omega] using h
  constructor
  · refine ⟨⟨p, by rw [exact_heat,peak]⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    rw [exact_heat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (all j).1) (by positivity)
  · ext j
    change (1/10 < heat k 40 j ∧ heat k 40 j < 9/10) ↔ a ≤ j ∧ j ≤ b
    rw [exact_heat,div_lt_div_iff₀ (by norm_num) (by positivity),
      div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ (10:ℝ)]
    exact_mod_cast (all j).2

theorem forty :
    (IsGreatest (Set.range (heat line 40)) 1 ∧ (middle line).ncard = 8) ∧
    (∃ m, IsGreatest (Set.range (heat parabola 40)) m ∧ |m - 1.20| < 1/200 ∧
      (middle parabola).ncard = 4) ∧
    IsGreatest (Set.range (heat look 40)) 1 ∧ (middle look).ncard = 4 := by
  have h := verify line (8^40) (-40) 17 24 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g := verify parabola 1592005753818688120223733027367297020 16 19 22
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f := verify look (8^40) (-40) 19 22 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h.2,g.2,f.2]
  refine ⟨⟨?_,?_⟩,⟨_,g.1,?_,?_⟩,?_,?_⟩
  · norm_num at h
    exact h.1
  · rw [Set.ncard_Icc]; decide
  · norm_num [abs_lt]
  · rw [Set.ncard_Icc]; decide
  · norm_num at f
    exact f.1
  · rw [Set.ncard_Icc]; decide

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Tables

