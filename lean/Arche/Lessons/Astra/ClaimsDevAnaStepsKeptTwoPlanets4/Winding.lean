import Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Rounded

open Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Rounded
open Finset Real

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Winding

def det (a b : Point) : ℤ := a.1 * b.2 - b.1 * a.2

/-- Oriented crossing of the positive horizontal ray, clockwise positive.
For a crossing the horizontal intercept is det(a,b)/(b₂-a₂).
Using a half-open test counts a shared vertex once and cancels a tangency. -/
def crossing (a b : Point) : ℤ :=
  if 0 < a.2 ∧ b.2 ≤ 0 ∧ det a b < 0 then 1
  else if a.2 ≤ 0 ∧ 0 < b.2 ∧ 0 < det a b then -1
  else 0

def winding (n : ℕ) (x : Point) : ℤ :=
  ∑ i ∈ range n, crossing (step^[i] x) (step^[i+1] x)

def Leg (n : ℕ) (x y : Point) (k : ℤ) : Prop :=
  step^[n] x = y ∧ winding n x = k ∧
    ∀ i < n, det (step^[i] x) (step^[i+1] x) < 0

def verify : ℕ → Point → Point → ℤ → Bool
  | 0, x, y, k => x == y && k == 0
  | n+1, x, y, k => decide (det x (step x) < 0) &&
    verify n (step x) y (k - crossing x (step x))

lemma verified {n : ℕ} {x y : Point} {k : ℤ} (h : verify n x y k = true) : Leg n x y k := by
  induction n generalizing x k with
  | zero =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨h.1,by simp [winding,h.2],by simp⟩
  | succ n ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨e,s,d⟩ := ih h.2
    refine ⟨e,?_,?_⟩
    · unfold winding
      rw [sum_range_succ']
      change winding n (step x) + crossing x (step x) = k
      rw [s, sub_add_cancel]
    · rintro (_|i) hi
      · exact h.1
      · exact d i (by omega)

lemma Leg.join {n m : ℕ} {x y z : Point} {k l : ℤ}
    (a : Leg n x y k) (b : Leg m y z l) : Leg (n+m) x z (k+l) := by
  refine ⟨by rw [Nat.add_comm, Function.iterate_add_apply, a.1, b.1], ?_, ?_⟩
  · unfold winding
    rw [sum_range_add, ← a.2.1, ← b.2.1]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc, Nat.add_comm n i, Nat.add_comm n (i+1),
      Function.iterate_add_apply, Function.iterate_add_apply, a.1]
  intro i hi
  by_cases h : i < n
  · exact a.2.2 i h
  · rw [show i = (i-n)+n by omega, show i-n+n+1 = (i-n+1)+n by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, a.1]
    exact b.2.2 (i-n) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg0 : Leg 89 (1000, 0) (-890, -500) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg1 : Leg 89 (-890, -500) (540, 862) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg2 : Leg 89 (540, 862) (-50, -996) 2 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg3 : Leg 89 (-50, -996) (-454, 862) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg4 : Leg 89 (-454, 862) (840, -500) 2 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg5 : Leg 89 (840, -500) (-1000, 0) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg6 : Leg 89 (-1000, 0) (890, 500) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg7 : Leg 89 (890, 500) (-540, -862) 2 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg8 : Leg 89 (-540, -862) (50, 996) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg9 : Leg 89 (50, 996) (454, -862) 2 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg10 : Leg 89 (454, -862) (-840, 500) 1 :=
  verified (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leg11 : Leg 89 (-840, 500) (1000, 0) 2 :=
  verified (by decide +kernel)

noncomputable def vertex (x : Point) : ℝ × ℝ := (x.1, x.2)

lemma avoids {a b : Point} (hd : det a b < 0) :
    (0 : ℝ × ℝ) ∉ segment ℝ (vertex a) (vertex b) := by
  rintro ⟨s,t,_,_,st,e⟩
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  simp [vertex] at h k
  have d : (a.1:ℝ) * b.2 - b.1 * a.2 < 0 := by exact_mod_cast hd
  apply d.ne
  linear_combination ((b.2:ℝ) - a.2) * h + ((a.1:ℝ) - b.1) * k -
    ((a.1:ℝ) * b.2 - b.1 * a.2) * st

theorem certificate :
    step^[1068] start = start ∧
    (∀ n : ℕ, 0 < n → n < 1068 → step^[n] start ≠ start) ∧
    (∀ i < 1068, (0 : ℝ × ℝ) ∉ segment ℝ (vertex (step^[i] start))
      (vertex (step^[i+1] start))) ∧
    winding 1068 start = 17 ∧
    1068/10 < 34*π ∧ 34*π - 1068/10 < 1/50 := by
  have assembled :=
    leg0.join <| leg1.join <| leg2.join <| leg3.join <| leg4.join <| leg5.join <|
    leg6.join <| leg7.join <| leg8.join <| leg9.join <| leg10.join leg11
  have run : Leg 1068 start start 17 := assembled
  exact ⟨run.1, Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Rounded.certificate.2.2,
    fun i hi => avoids (run.2.2 i hi), run.2.1, by linarith [pi_gt_d4], by linarith [pi_lt_d4]⟩

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Winding
