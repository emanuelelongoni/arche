import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Bounds
import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.StoppedChecks

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Stopped
noncomputable section

open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1 Shared Bounds StoppedChecks
open Finset

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Zero is absorbing. The last toss is stored first in the string. -/
def move (a : ℕ) (b : Bool) : ℕ := if a = 0 then 0 else if b then a+1 else a-1

def place (h : ℕ) : (n : ℕ) → Bits n → ℕ
  | 0, _ => h
  | n+1, w => move (place h n (Fin.tail w)) (w 0)

def hit (i a : ℕ) : ℝ := if a = i+1 then 1 else 0

def chance (h n i : ℕ) := (∑ w : Bits n, hit i (place h n w)) / (2:ℝ)^n

lemma reach (h n : ℕ) (w : Bits n) : place h n w ≤ h+n := by
  induction n with
  | zero => simp [place]
  | succ n ih =>
    have := ih (Fin.tail w)
    rw [place,move]
    split_ifs <;> omega

lemma probability (h n i : ℕ) (a : 0 < h) : chance h n i = row 0 (h-1) n i := by
  induction n generalizing i with
  | zero =>
    have e : h = i+1 ↔ i = h-1 := by omega
    simp [chance,place,hit,e,Bits,row]
  | succ n ih =>
    let f := fun (b : Bool) (w : Bits n) => hit i (move (place h n w) b)
    have split_sum : (∑ w : Bits (n+1), hit i (place h (n+1) w)) =
        ∑ p : Bool × Bits n, f p.1 p.2 := by
      symm
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) _ _ ?_
      rintro ⟨b,w⟩
      change f b w = hit i (place h (n+1) (Fin.cons b w))
      rw [place,Fin.tail_cons,Fin.cons_zero]
    have up (w : Bits n) : f true w = if i = 0 then 0 else hit (i-1) (place h n w) := by
      by_cases hw : place h n w = 0
      · simp [f,move,hit,hw]
      by_cases hz : i = 0
      · simp [f,move,hit,hw,hz]
      simp [f,move,hit,hw,hz,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    have down (w : Bits n) : f false w = hit (i+1) (place h n w) := by
      by_cases hw : place h n w = 0
      · simp [f,move,hit,hw]
      simp [f,move,hit,hw,show place h n w - 1 = i+1 ↔ place h n w = i+1+1 by omega]
    rw [chance,split_sum,Fintype.sum_prod_type,Fintype.sum_bool,row,← ih,← ih,← ih]
    by_cases hz : i = 0
    · simp only [up,down,hz,ite_true,zero_mul,sum_const_zero,zero_add,add_zero,chance,pow_succ]
      ring
    simp only [up,down,ite_eq_right hz,chance,pow_succ]
    ring

/-- The indicator (or reciprocal weight) vanishes at the killing time. -/
def pay (d : ℕ → ℕ) (a b : ℕ) : ℝ := if a = b ∧ 0 < a then 1/(d (a-1):ℝ) else 0

def mean (h : ℕ) (d : ℕ → ℕ) :=
  ∑ m ∈ range (h^2+1), (∑ w : Bits m, ∑ z : Bits m,
    pay d (place h m w) (place h m z)) / ((2:ℝ)^m)^2

lemma expand (d : ℕ → ℕ) (a b K : ℕ) (ha : a ≤ K) :
    pay d a b = ∑ i ∈ range K, hit i a * hit i b / d i := by
  by_cases e : a = b ∧ 0 < a
  · rw [sum_eq_single_of_mem (a-1) (mem_range.mpr (by omega))]
    · obtain ⟨rfl,h⟩ := e
      simp [hit,pay,h,Nat.sub_add_cancel h]
    intro i _ ne
    simp [hit,show a ≠ i+1 by omega]
  rw [pay,ite_eq_right e]
  symm
  apply sum_eq_zero
  intro i _
  unfold hit
  split_ifs <;> first | omega | simp

lemma formula (h : ℕ) (d : ℕ → ℕ) (a : 0 < h) :
    mean h d = amount (param 0) (h-1) (h*h+1) d := by
  simp only [mean,amount,param, Nat.cast_zero,zero_div,sq]
  apply sum_congr rfl
  intro m hm
  let K := h-1+(h*h+1)
  have e (w z : Bits m) := expand d (place h m w) (place h m z) K
    ((reach h m w).trans (by unfold K; rw [mem_range] at hm; omega))
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Bits m))) (t := range K)]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← probability h m i a,chance]
  simp only [← sum_div,← mul_sum,← sum_mul]
  ring

example : mean 1 one = 5/4 := by
  rw [formula _ _ (by decide)]
  norm_num [amount,one,row,sum_range_succ,param]

def pass (h : ℕ) (u : ℕ × ℕ × ℕ) : Prop :=
  u.1 = 0 ∧
  (1000*h+1)*scale < 1000*u.2.1 ∧ 1000*u.2.1 + scale < 1300*h*scale ∧
  1101*scale < 1000*u.2.2 ∧ 1000*u.2.2 < 1159*scale

set_option maxHeartbeats 2000000 in
lemma checked (h : ℕ) (a : 1 ≤ h) (b : h ≤ 40) : pass h (killed h) := by
  interval_cases h
  · rw [h1]; unfold pass; decide
  · rw [h2]; unfold pass; decide
  · rw [h3]; unfold pass; decide
  · rw [h4]; unfold pass; decide
  · rw [h5]; unfold pass; decide
  · rw [h6]; unfold pass; decide
  · rw [h7]; unfold pass; decide
  · rw [h8]; unfold pass; decide
  · rw [h9]; unfold pass; decide
  · rw [h10]; unfold pass; decide
  · rw [h11]; unfold pass; decide
  · rw [h12]; unfold pass; decide
  · rw [h13]; unfold pass; decide
  · rw [h14]; unfold pass; decide
  · rw [h15]; unfold pass; decide
  · rw [h16]; unfold pass; decide
  · rw [h17]; unfold pass; decide
  · rw [h18]; unfold pass; decide
  · rw [h19]; unfold pass; decide
  · rw [h20]; unfold pass; decide
  · rw [h21]; unfold pass; decide
  · rw [h22]; unfold pass; decide
  · rw [h23]; unfold pass; decide
  · rw [h24]; unfold pass; decide
  · rw [h25]; unfold pass; decide
  · rw [h26]; unfold pass; decide
  · rw [h27]; unfold pass; decide
  · rw [h28]; unfold pass; decide
  · rw [h29]; unfold pass; decide
  · rw [h30]; unfold pass; decide
  · rw [h31]; unfold pass; decide
  · rw [h32]; unfold pass; decide
  · rw [h33]; unfold pass; decide
  · rw [h34]; unfold pass; decide
  · rw [h35]; unfold pass; decide
  · rw [h36]; unfold pass; decide
  · rw [h37]; unfold pass; decide
  · rw [h38]; unfold pass; decide
  · rw [h39]; unfold pass; decide
  · rw [h40]; unfold pass; decide

theorem certificate (h : ℕ) (a : 1 ≤ h) (b : h ≤ 40) :
    (h:ℝ) < mean h one ∧ mean h one < 1.3*h ∧
    1.1 < mean h invHeight ∧ mean h invHeight < 1.16 := by
  generalize he : killed h = z
  have P := checked h a b
  rw [he] at P
  obtain ⟨g,M,W⟩ := z
  obtain ⟨rfl,u,v,s,t⟩ := P
  change (1000*h+1)*scale < 1000*M at u
  change 1000*M + scale < 1300*h*scale at v
  change 1101*scale < 1000*W at s
  change 1000*W < 1159*scale at t
  have ub : ((1000:ℝ)*h+1)*scale < 1000*M := by exact_mod_cast u
  have vb : 1000*(M:ℝ) + scale < 1300*h*scale := by exact_mod_cast v
  have sb : (1101:ℝ)*scale < 1000*W := by exact_mod_cast s
  have tb : 1000*(W:ℝ) < 1159*scale := by exact_mod_cast t
  have e := Bounds.read (l := 304) (r := 0) (j := h-1) (n := h*h+1)
    (d := one) (e := invHeight) (by decide) (by omega)
    (by have := Nat.mul_le_mul b b; omega) (by decide) (fun _ => Nat.zero_lt_one)
    (fun i => Nat.succ_pos i) he
  rw [formula h _ a, formula h _ a]
  norm_num [scale,value,abs_le] at ub vb sb tb e
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Stopped
