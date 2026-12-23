import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.MaxCut
open Finset Arche.Lessons.FiniteChance.Space

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
-- Each edge occurs once, with its two ends listed in arbitrary order.
variable (l r : D → V) (simple : ∀ e, l e ≠ r e)

def move (v : V) (c : V → Bool) := fun w => if w = v then !(c w) else c w
def hit (c : V → Bool) (e : D) : ℕ := if c (l e) = c (r e) then 0 else 1
def cut (c : V → Bool) := ∑ e, hit l r c e

include simple in
omit [Fintype V] [Fintype D] in
lemma toggle (c : V → Bool) (e : D) :
    hit l r (move (l e) c) e + hit l r c e = 1 := by
  simp [hit,move,(simple e).symm]
  cases c (l e) <;> cases c (r e) <;> decide

include simple in
/-- prob.finite.max-cut.proof-by-chance, averaging all independent colourings. -/
theorem chance : ∃ c, Fintype.card D ≤ 2 * cut l r c := by
  let p := uniform (V → Bool)
  have fair (e : D) : E p (fun c => (hit l r c e : ℝ)) = 1/2 := by
    have inv : Function.Involutive (move (l e)) := by
      intro c
      funext w
      by_cases h : w = l e <;> simp [move,h]
    let t := inv.toPerm
    let X := fun c => (hit l r c e : ℝ)
    have same : E p (fun c => X (t c)) = E p X := by
      rw [uniformE,uniformE,Equiv.sum_comp t X]
    have eq := linear p 1 1 (fun c => X (t c)) X
    have one : (fun c => 1 * X (t c) + 1 * X c) = fun _ => (1:ℝ) := by
      funext c
      simp only [one_mul]
      unfold X
      exact_mod_cast toggle l r simple c e
    rw [one,const,same] at eq
    change E p X = _
    linarith
  have avg : E p (fun c => (cut l r c : ℝ)) = Fintype.card D / (2:ℝ) := by
    simp only [cut,Nat.cast_sum]
    rw [sums p univ (fun e c => (hit l r c e : ℝ))]
    simp [fair,div_eq_mul_inv]
  obtain ⟨c,h⟩ := reaches p (fun c => (cut l r c : ℝ))
  rw [avg] at h
  exact ⟨c, by exact_mod_cast (show (Fintype.card D:ℝ) ≤ 2 * cut l r c by linarith)⟩

def inc (v : V) (e : D) : ℕ := (if v = l e then 1 else 0) + (if v = r e then 1 else 0)
def degree (v : V) := ∑ e, inc l r v e
def across (c : V → Bool) (v : V) := ∑ e, inc l r v e * hit l r c e

include simple in
omit [Fintype V] in
lemma gain (v : V) (c : V → Bool) :
    cut l r (move v c) + 2 * across l r c v = cut l r c + degree l r v := by
  unfold cut across degree
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases a : v = l e
  · subst v
    simp [inc,simple e]
    have := toggle l r simple c e
    omega
  by_cases b : v = r e
  · subst v
    simp [inc,a,hit,move,simple e]
    cases c (l e) <;> cases c (r e) <;> decide
  simp [inc,hit,move,a,b,Ne.symm a,Ne.symm b]

include simple in
lemma stop (c : V → Bool) : ∃ d : V → Bool, ∀ v, degree l r v ≤ 2 * across l r d v := by
  by_cases h : ∀ v, degree l r v ≤ 2 * across l r c v
  · exact ⟨c,h⟩
  push Not at h
  obtain ⟨v,hv⟩ := h
  have more : cut l r c + 1 ≤ cut l r (move v c) := by
    have := gain l r simple v c
    omega
  have cap : cut l r (move v c) ≤ Fintype.card D := by
    simpa [cut] using sum_le_sum (s := univ) (fun e _ =>
      show hit l r (move v c) e ≤ 1 by unfold hit; split <;> decide)
  exact stop (move v c)
termination_by Fintype.card D - cut l r c
decreasing_by omega

include simple in
/-- prob.finite.max-cut.proof-by-improvement, terminating flips and double counting. -/
theorem improvement : ∃ c, Fintype.card D ≤ 2 * cut l r c := by
  obtain ⟨d,h⟩ := stop l r simple (fun _ => false)
  have twice (e : D) : ∑ v, inc l r v e = 2 := by simp [inc,sum_add_distrib]
  have deg : ∑ v, degree l r v = 2 * Fintype.card D := by
    unfold degree
    rw [sum_comm]
    simp [twice,mul_comm]
  have sep : ∑ v, across l r d v = 2 * cut l r d := by
    unfold across cut
    rw [sum_comm,mul_sum]
    simp_rw [← sum_mul,twice]
  have all := sum_le_sum (s := univ) (fun v _ => h v)
  rw [deg,← mul_sum,sep] at all
  exact ⟨d,by omega⟩
end Arche.Lessons.FiniteChance.MaxCut
