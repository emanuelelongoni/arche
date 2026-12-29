import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
import Arche.Lessons.FiniteChance.Polya
import Arche.Lessons.Next.N12Walks.AtHome

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

open Arche.Lessons.FiniteChance
open Arche.Lessons.Next.N12Averages

def S : Rule ℤ := ⟨fun x => {x+1,x-1}, fun x => ⟨x+1,by simp⟩⟩

lemma fair (m : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    S.P (m+1) f x = (S.P m f (x+1) + S.P m f (x-1))/2 := by
  rw [Rule.step]
  simp (disch := simp only [Finset.mem_singleton]; omega)
    [S, Finset.card_insert_of_notMem,Finset.sum_insert]

/-- The probability of a single endpoint of a sign sum, in Pólya's notation. -/
lemma on_line (m : ℕ) (x y : ℤ) : S.P m (δ y) x = Polya.u Polya.line m (x-y) := by
  induction m generalizing x with
  | zero => simp [δ,Polya.u,sub_eq_zero]
  | succ m ih =>
    rw [fair, ih, ih, Polya.u, Polya.avg, Fintype.sum_bool]
    simp only [Polya.line, ite_true, Bool.false_eq_true, ite_false, Fintype.card_bool,
      Nat.cast_ofNat,show x+1-y = x-y+1 by omega, show x-1-y = x-y-1 by omega]

lemma unreachable (n : ℕ) (x : ℤ) (h : ¬∃ j : ℕ, 2*(j:ℤ)-n = x) :
    Polya.u Polya.line n x = 0 := by
  induction n generalizing x with
  | zero =>
    have : x ≠ 0 := fun hx => h ⟨0,by omega⟩
    simp [Polya.u,this]
  | succ n ih =>
    rw [Polya.u, Polya.avg, Finset.sum_eq_zero]
    · simp
    intro b _
    apply ih
    rintro ⟨j,hj⟩
    cases b
    · exact h ⟨j+1,by simp only [Polya.line, Bool.false_eq_true, ite_false] at hj; omega⟩
    · exact h ⟨j,by simp only [Polya.line, ite_true] at hj; omega⟩

lemma atom (n : ℕ) (x y : ℤ) : S.P n (δ y) x ≤ cap n := by
  rw [on_line]
  by_cases h : ∃ j : ℕ, 2*(j:ℤ)-n = x-y
  · obtain ⟨j,hj⟩ := h
    rw [← hj, Polya.binomial]
    refine le_trans ?_ (Lead.b_le n)
    unfold Lead.b
    gcongr
    exact Nat.choose_le_middle _ _
  · rw [unreachable n _ h]
    exact (cap_pos _).le

/-- Subtracting the second sum is the same as adding independent fair signs. -/
lemma difference (n k : ℕ) (x y : ℤ) :
    S.P n (fun u => S.P k (δ u) y) x = Polya.u Polya.line (n+k) (y-x) := by
  induction n generalizing x with
  | zero => simpa using on_line k y x
  | succ n ih =>
    rw [fair, ih, ih, Nat.succ_add, Polya.u, Polya.avg, Fintype.sum_bool]
    simp only [Polya.line, ite_true,Bool.false_eq_true,ite_false,Fintype.card_bool,
      Nat.cast_ofNat, show y-(x+1) = y-x-1 by omega, show y-(x-1) = y-x+1 by omega,add_comm]

/-- Height and number of passages through the gate. At zero the downward
choice is a crossing, leaving the height unchanged. -/
def L : Rule (ℕ × ℕ) where
  out z := {(z.1+1,z.2), if z.1 = 0 then (0,z.2+1) else (z.1-1,z.2)}
  pos _ := ⟨_, Finset.mem_insert_self _ _⟩

lemma Lzero (n : ℕ) (f : ℕ × ℕ → ℝ) (l : ℕ) :
    L.P (n+1) f (0,l) = (L.P n f (1,l) + L.P n f (0,l+1))/2 := by
  rw [Rule.step]
  simp [L]

lemma Lsucc (n : ℕ) (f : ℕ × ℕ → ℝ) (j l : ℕ) :
    L.P (n+1) f (j+1,l) = (L.P n f (j+2,l) + L.P n f (j,l))/2 := by
  rw [Rule.step]
  simp (disch := simp only [Finset.mem_singleton,Prod.mk.injEq]; omega)
    [L, Finset.card_insert_of_notMem,Finset.sum_insert]

lemma shift (n : ℕ) (f : ℕ × ℕ → ℝ) (j l : ℕ) :
    L.P n f (j,l+1) = L.P n (fun z => f (z.1,z.2+1)) (j,l) := by
  induction n generalizing j l with
  | zero => rfl
  | succ n ih =>
    cases j
    · rw [Lzero,Lzero,ih 1 l,ih 0 (l+1)]
    · rw [Lsucc,Lsucc,ih,ih]

def fold (x : ℤ) := if x ≤ 0 then x.natAbs else (x-1).natAbs

lemma folded (n : ℕ) (g : ℕ → ℝ) (x : ℤ) (l : ℕ) :
    L.P n (fun z => g z.1) (fold x,l) = S.P n (fun y => g (fold y)) x := by
  induction n generalizing x l with
  | zero => rfl
  | succ n ih =>
    rw [fair]
    by_cases h : fold x = 0
    · rw [h,Lzero]
      rcases (show x = 0 ∨ x = 1 by unfold fold at h; split at h <;> omega) with rfl|rfl
      · rw [← ih (0+1) (l+1), ← ih (0-1) l, add_comm]
        rfl
      · rw [← ih (1+1) l, ← ih (1-1) (l+1)]
        rfl
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hj,Lsucc]
      by_cases sign : x ≤ 0
      · have a : fold (x+1) = j := by unfold fold at *; split_ifs at * <;> omega
        have b : fold (x-1) = j+2 := by unfold fold at *; split_ifs at * <;> omega
        rw [← b,ih,← ih (x+1) l,a,add_comm]
      · have a : fold (x-1) = j := by unfold fold at *; split_ifs at * <;> omega
        have b : fold (x+1) = j+2 := by unfold fold at *; split_ifs at * <;> omega
        rw [← b,ih,← ih (x-1) l,a]

lemma height (n h j l : ℕ) : L.P n (fun z => δ h z.1) (j,l) ≤ cap n := by
  let x : ℤ := -(j:ℤ)
  have ex : fold x = j := by simp [fold,x]
  rw [← ex, folded n (δ h)]
  have split : (fun y => δ h (fold y)) = fun y => δ (-(h:ℤ)) y + δ ((h:ℤ)+1) y := by
    funext y
    unfold δ fold
    split_ifs <;> norm_num <;> omega
  rw [split, Rule.add]
  by_cases h' : ∃ i : ℕ, 2*(i:ℤ)-n = x- -(h:ℤ)
  · have no : ¬ ∃ i : ℕ, 2*(i:ℤ)-n = x-((h:ℤ)+1) := by
      obtain ⟨i,hi⟩ := h'
      rintro ⟨k,hk⟩
      omega
    rw [on_line n x ((h:ℤ)+1),unreachable n _ no,add_zero]
    exact atom _ _ _
  · rw [on_line,unreachable n _ h',zero_add]
    exact atom _ _ _

/-- Survival above zero for n steps from distance d. A downward choice
when the height is zero spends one crossing. Thus before the kth crossing
the distance is height plus the number of crossings still needed. -/
def barrier : ℕ → ℕ → ℝ
  | _,0 => 0
  | 0,_+1 => 1
  | n+1,d+1 => (barrier n (d+2) + barrier n d)/2

lemma miss (n k j l : ℕ) :
    L.P n (fun z => if z.2 < k then 1 else 0) (j,l) =
    if l < k then barrier n (j+(k-l)) else 0 := by
  induction n generalizing j l with
  | zero =>
    rw [Rule.zero]
    by_cases h : l < k
    · obtain ⟨r,hr⟩ : ∃ r, j + (k-l) = r+1 := ⟨j + (k-l)-1,by omega⟩
      simp only [h,ite_true,hr,barrier]
    · simp [h]
  | succ n ih =>
    cases j with
    | zero =>
      rw [Lzero,ih,ih]
      by_cases h : l < k
      · obtain ⟨r,hr⟩ : ∃ r, k-l = r+1 := ⟨k-l-1,by omega⟩
        rw [ite_eq_left h,ite_eq_left h,zero_add,zero_add,hr,barrier,
          show 1+(r+1) = r+2 by omega, show k-(l+1) = r by omega]
        split
        · rfl
        · rw [show r = 0 by omega,show barrier n 0 = 0 by rw [barrier]]
      · simp [h, show ¬l+1<k by omega]
    | succ j =>
      rw [Lsucc,ih,ih]
      by_cases h : l < k
      · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,
          show j+1+(k-l) = j+(k-l)+1 by omega, barrier, show j+2+(k-l) = j+(k-l)+2 by omega]
      · simp [h]

/-- Difference of successive survival probabilities, by the same two
recursions as the reflected walk. This gives a stronger bound than needed. -/
lemma increment (n d l : ℕ) :
    barrier n (d+1) = barrier n d + L.P n (fun z => δ 0 z.1) (d,l) := by
  induction n generalizing d l with
  | zero => cases d <;> simp [barrier,δ]
  | succ n ih =>
    cases d with
    | zero =>
      simp only [barrier,Lzero]
      linarith [ih 1 l,ih 0 (l+1),show barrier n 0 = 0 by rw [barrier]]
    | succ d =>
      simp only [barrier,Lsucc]
      linarith [ih (d+2) l,ih d l]

lemma scarce (n k : ℕ) :
    L.P n (fun z => if z.2 < k then 1 else 0) (0,0) ≤ (k:ℝ) * cap n := by
  rw [miss, Nat.sub_zero, zero_add]
  have h : barrier n k ≤ (k:ℝ) * cap n := by
    induction k with
    | zero => simp [barrier]
    | succ k ih =>
      rw [increment n k 0,Nat.cast_succ]
      linarith [height n 0 k 0]
  split
  · exact h
  · exact mul_nonneg (by positivity) (cap_pos n).le

/-- Conditional on the history of the height and the count, the x
coordinate moves by a fresh sign at each crossing and only then. -/
def horizontal (f : ℤ → ℕ → ℝ) (x : ℤ) (z : ℕ × ℕ) :=
  S.P z.2 (fun t => f t z.1) x

lemma project (n : ℕ) (f : ℤ → ℕ → ℝ) (x y : ℤ) :
    C.P n (fun v => f v.1 (ht v)) (x,y) = L.P n (horizontal f x) (y.natAbs,0) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Cstep]
    simp only [ih]
    by_cases hy : y = 0
    · subst y
      simp only [ite_true,zero_add,Int.natAbs_one,zero_sub,Int.natAbs_neg,Int.natAbs_zero]
      rw [Lzero,shift]
      have h : (fun z : ℕ × ℕ => horizontal f x (z.1,z.2+1)) =
          fun z => (horizontal f (x+1) z + horizontal f (x-1) z)/2 := by
        funext z
        exact fair _ _ _
      rw [h, L.div n 2 (fun z => horizontal f (x+1) z + horizontal f (x-1) z), L.add]
      ring
    · rw [ite_eq_right hy]
      obtain ⟨j,hj⟩ : ∃ j, y.natAbs = j+1 := ⟨y.natAbs-1,by omega⟩
      rw [hj,Lsucc]
      rcases lt_or_gt_of_ne hy with t|t
      · rw [show (y+1).natAbs = j by omega,show (y-1).natAbs = j+2 by omega, add_comm]
      · rw [show (y+1).natAbs = j+2 by omega,show (y-1).natAbs = j by omega]

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate
