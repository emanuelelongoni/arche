import Mathlib
namespace Arche.Lessons.Astra.ClaimsWalks1.Visits
open scoped ENNReal Classical
open Finset
noncomputable section


/-- Streets counted with multiplicity. The local degrees are positive and finite. -/
structure Net (V : Type*) where
  road : V → V → ℕ
  symm : ∀ x y, road x y = road y x
  deg : V → ℕ
  pos : ∀ x, 0 < deg x
  count : ∀ x, ∑' y, (road x y : ℝ≥0∞) = deg x

namespace Net
variable {V : Type*} (G : Net V)

def P (x y : V) : ℝ≥0∞ := G.road x y / (G.deg x : ℝ≥0∞)

lemma nz (x : V) : (G.deg x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.pos x).ne'

lemma row (x : V) : ∑' y, G.P x y = 1 := by
  simp only [P, div_eq_mul_inv, ENNReal.tsum_mul_right,G.count]
  exact ENNReal.mul_inv_cancel (G.nz x) (by simp)

lemma balance (x y : V) :
    (G.deg x : ℝ≥0∞) * G.P x y = G.deg y * G.P y x := by
  unfold P
  rw [ENNReal.mul_div_cancel (G.nz x) (by simp), ENNReal.mul_div_cancel (G.nz y) (by simp), G.symm]

/-- Path mass at z after n steps from home, with no positive-time return up to n. -/
def alive (h : V) : ℕ → V → ℝ≥0∞
  | 0,z => if z = h then 1 else 0
  | n+1,z => if z = h then 0 else ∑' x, alive h n x * G.P x z

/-- First hit of h after exactly n steps starting at z, counting time zero. -/
def first (h : V) : ℕ → V → ℝ≥0∞
  | 0,z => if z = h then 1 else 0
  | n+1,z => if z = h then 0 else ∑' x, G.P z x * first h n x

def hits (h z : V) := ∑' n, G.first h n z
def visits (h z : V) := ∑' n, G.alive h n z
/-- Tail sum for the first positive return time. -/
def mean (h : V) := ∑' n, ∑' z, G.alive h n z

lemma reversal (h : V) (n : ℕ) (z : V) :
    (G.deg h : ℝ≥0∞) * G.alive h n z = G.deg z * G.first h n z := by
  induction n generalizing z with
  | zero =>
    by_cases e : z = h <;> simp [alive,first,e]
  | succ n ih =>
    rw [alive,first]
    split
    · simp
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [← mul_assoc,ih,mul_right_comm,G.balance x z,mul_assoc]

lemma frequency (h z : V) (hit : G.hits h z = 1) :
    G.visits h z = (G.deg z : ℝ≥0∞) / G.deg h := by
  have hh : (G.deg h : ℝ≥0∞) * G.visits h z = G.deg z := by
    unfold visits
    rw [← ENNReal.tsum_mul_left]
    simp_rw [G.reversal h _ z]
    rw [ENNReal.tsum_mul_left, ← hits,hit,mul_one]
  rw [← hh, mul_comm, ENNReal.mul_div_cancel_right (G.nz h) (by simp)]

lemma time (h : V) : G.mean h = ∑' z, G.visits h z := tsum_comm

lemma home (h : V) : G.hits h h = 1 := by
  unfold hits
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp [first]


/-- Count the initial home visit instead of the return visit. -/
theorem timeHome (h : V) (regular : ∀ x, G.deg x = G.deg h)
    (sure : ∀ x, x ≠ h → G.hits h x = 1) :
    (∀ z, G.visits h z = 1) ∧
    (∀ [Fintype V], G.mean h = Fintype.card V) ∧
    (Infinite V → G.mean h = ∞) := by
  have freq (z : V) : G.visits h z = 1 := by
    have e : G.hits h z = 1 := by
      by_cases hz : z = h
      · subst z; exact G.home h
      exact sure z hz
    rw [G.frequency _ _ e,regular z,ENNReal.div_self (G.nz h) (by simp)]
  refine ⟨freq,?_,?_⟩
  · intro
    simp [G.time,freq]
  · intro hv
    rw [G.time]
    simp_rw [freq]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

variable [Fintype V]

lemma row_sum (x : V) : ∑ y, G.P x y = 1 := by simpa using G.row x

lemma bounded (h z : V) : G.hits h z ≤ 1 := by
  unfold hits
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    by_cases e : z = h
    · simp [first,e]
    simp only [first, ite_eq_right e,add_zero,tsum_fintype]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact (sum_le_sum fun x _ => mul_le_of_le_one_right (by simp) (ih x)).trans (G.row_sum z).le

lemma harmonic (h z : V) (e : z ≠ h) :
    G.hits h z = ∑ x, G.P z x * G.hits h x := by
  unfold hits
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [first, ite_eq_right e,zero_add]
  rw [tsum_comm,tsum_fintype]
  simp_rw [ENNReal.tsum_mul_left]

lemma propagate (h z x : V) (e : z ≠ h)
    (min : ∀ t, G.hits h z ≤ G.hits h t) (road : 0 < G.road z x) :
    G.hits h x = G.hits h z := by
  apply le_antisymm _ (min x)
  by_contra! gt
  have le : G.P z x ≤ 1 := (single_le_sum (f := G.P z) (fun _ _ => by simp)
    (mem_univ x)).trans (G.row_sum z).le
  have pos : G.P z x ≠ 0 := by
    unfold P
    exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast road.ne',by simp⟩
  have lt := ENNReal.mul_lt_mul_right pos (ne_of_lt (lt_of_le_of_lt le ENNReal.one_lt_top)) gt
  have eq : ∑ t, G.P z t * G.hits h z = G.hits h z := by rw [← sum_mul,G.row_sum,one_mul]
  have eq' := G.harmonic h z e
  rw [← add_sum_erase _ _ (mem_univ x)] at eq eq'
  have ne : ∑ t ∈ univ.erase x, G.P z t * G.hits h z ≠ ∞ := by
    intro hh
    simp only [hh, add_top] at eq
    exact (G.bounded h z).trans_lt ENNReal.one_lt_top |>.ne eq.symm
  have hl := (ENNReal.add_lt_add_iff_right ne).mpr lt
  rw [eq] at hl
  exact hl.not_ge (eq'.ge.trans' (add_le_add le_rfl (sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (min t) (by simp))))

def ConnectedTo (h : V) := ∀ z, Relation.ReflTransGen (fun x y => 0 < G.road x y) z h

lemma certain (h : V) (conn : G.ConnectedTo h) (x : V) : G.hits h x = 1 := by
  obtain ⟨z,_,hz⟩ := exists_min_image univ (G.hits h) ⟨h,mem_univ _⟩
  have reach (t : V) (path : Relation.ReflTransGen (fun u v => 0 < G.road u v) z t) :
      G.hits h t = G.hits h z := by
    induction path with
    | refl => rfl
    | @tail u v _ edge ih =>
      have m (r : V) : G.hits h u ≤ G.hits h r := ih.le.trans (hz r (mem_univ _))
      by_cases e : u = h
      · rw [← ih,e,G.home]
        exact le_antisymm (G.bounded _ _) (by simpa [e,G.home] using m v)
      exact (G.propagate h u v e m edge).trans ih
  have eq := reach _ (conn z)
  rw [G.home] at eq
  exact le_antisymm (G.bounded h x) (eq.le.trans (hz x (mem_univ _)))

theorem degreeRatio (h : V) (conn : G.ConnectedTo h) :
    G.mean h = (↑(∑ z, G.deg z) : ℝ≥0∞) / G.deg h := by
  rw [G.time,tsum_fintype,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun z _ => G.frequency h z (G.certain h conn z)

end Net

namespace Knight

abbrev Square := Fin 8 × Fin 8
def corner : Square := (0,0)

def move (p q : Square) : ℕ :=
  let x := Nat.dist p.1 q.1
  let y := Nat.dist p.2 q.2
  if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 else 0

/-- A spanning tree toward the corner, checked against the move rule below. -/
def parent (p : Square) : Square :=
  (![
    ![(0,0),(2,0),(2,1),(2,4),(1,2),(2,4),(2,5),(1,5)],
    ![(3,1),(2,3),(0,0),(2,1),(3,3),(2,3),(0,4),(2,5)],
    ![(1,2),(0,0),(0,1),(0,4),(1,2),(0,4),(0,5),(3,5)],
    ![(4,2),(1,2),(2,0),(1,2),(1,3),(1,6),(2,4),(1,6)],
    ![(2,1),(2,0),(2,1),(2,4),(2,3),(2,4),(2,5),(3,5)],
    ![(3,1),(3,2),(3,1),(3,2),(3,3),(3,6),(3,5),(3,6)],
    ![(4,1),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6)],
    ![(5,1),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6)]] : Fin 8 → Fin 8 → Square) p.1 p.2

def rank (p : Square) : ℕ :=
  (![
    ![0,3,2,3,2,3,4,5],
    ![3,4,1,2,3,4,3,4],
    ![2,1,4,3,2,3,4,5],
    ![3,2,3,2,3,4,3,4],
    ![2,3,2,3,4,3,4,5],
    ![3,4,3,4,3,4,5,4],
    ![4,3,4,3,4,5,4,5],
    ![5,4,5,4,5,4,5,6]] : Fin 8 → Fin 8 → ℕ) p.1 p.2

def degree (p : Square) : ℕ :=
  (![
    ![2,3,4,4,4,4,3,2],
    ![3,4,6,6,6,6,4,3],
    ![4,6,8,8,8,8,6,4],
    ![4,6,8,8,8,8,6,4],
    ![4,6,8,8,8,8,6,4],
    ![4,6,8,8,8,8,6,4],
    ![3,4,6,6,6,6,4,3],
    ![2,3,4,4,4,4,3,2]] : Fin 8 → Fin 8 → ℕ) p.1 p.2

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

lemma smaller : ∀ p : Square, p ≠ corner → 0 < move p (parent p) ∧ rank (parent p) < rank p := by
  decide +kernel

lemma count : ∀ p : Square, ∑ q, move p q = degree p := by
  simp only [Fintype.sum_prod_type]
  decide +kernel

lemma moves : ∑ p, degree p = 336 := by
  rw [Fintype.sum_prod_type]
  decide +kernel

def board : Net Square where
  road := move
  symm := by intro x y; simp [move,Nat.dist_comm]
  deg := degree
  pos := by decide +kernel
  count := by
    intro p
    rw [tsum_fintype, ← Nat.cast_sum, count]

lemma connected : board.ConnectedTo corner := by
  intro p
  by_cases e : p = corner
  · subst p; exact .refl
  obtain ⟨hm,hr⟩ := smaller p e
  exact Relation.ReflTransGen.head hm (connected (parent p))
termination_by p => rank p

lemma mean : board.mean corner = 168 := by
  rw [board.degreeRatio corner connected]
  change (↑(∑ p, degree p) : ℝ≥0∞) / ↑(degree corner) = _
  rw [moves, show degree corner = 2 by decide]
  norm_num
  rw [show (336:ℝ≥0∞) = 168 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end Knight

theorem knight :
    (∀ {V : Type*} [Fintype V] (G : Net V) (h : V), G.ConnectedTo h →
      G.mean h = (↑(∑ z, G.deg z) : ℝ≥0∞) / G.deg h) ∧
    Knight.board.mean Knight.corner = 168 :=
  ⟨fun G h => G.degreeRatio h, Knight.mean⟩

end
end Arche.Lessons.Astra.ClaimsWalks1.Visits
