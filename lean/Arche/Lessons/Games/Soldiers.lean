import Mathlib
namespace Arche.Lessons.Games.Soldiers
noncomputable section
open Finset
abbrev P := ℤ × ℤ
def w : ℝ := (Real.sqrt 5 - 1)/2
lemma facts : 0 < w ∧ w < 1 ∧ w + w^2 = 1 := by
  unfold w
  have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  constructor
  · nlinarith
  constructor <;> nlinarith

def d (a : ℤ) (p : P) := (p.1-a).natAbs + (p.2-5).natAbs
def wt (a : ℤ) (p : P) := w ^ d a p
def line (p q r : P) : Prop :=
  (p.1 = q.1 ∧ q.1 = r.1 ∧
   ((q.2 = p.2+1 ∧ r.2 = q.2+1) ∨ (q.2 = p.2-1 ∧ r.2 = q.2-1))) ∨
  (p.2 = q.2 ∧ q.2 = r.2 ∧
   ((q.1 = p.1+1 ∧ r.1 = q.1+1) ∨ (q.1 = p.1-1 ∧ r.1 = q.1-1)))

inductive Move : Finset P → Finset P → Prop
| jump (u : Finset P) (p q r : P) (h : line p q r)
    (hp : p ∉ u) (hq : q ∉ u) (hr : r ∉ u) :
    Move (insert p (insert q u)) (insert r u)

lemma decreases (a : ℤ) {s t} (h : Move s t) :
    ∑ p ∈ t, wt a p ≤ ∑ p ∈ s, wt a p := by
  cases h with
  | jump u p q r e hp hq hr =>
    have ne : p ≠ q := by intro eq; subst q; unfold line at e; omega
    rw [sum_insert hr, sum_insert (by simp [hp,ne]), sum_insert hq, ← add_assoc]
    apply add_le_add_left
    unfold wt
    have casesD : (d a p = d a r + 2 ∧ d a q = d a r + 1) ∨ d a p ≤ d a r := by
      unfold d
      unfold line at e
      omega
    rcases casesD with ⟨f,g⟩|f
    · rw [f,g,pow_add,pow_add,pow_one,← mul_add, add_comm (w^2),facts.2.2,mul_one]
    · exact (pow_le_pow_of_le_one facts.1.le facts.2.1.le f).trans
        (le_add_of_nonneg_right (pow_nonneg facts.1.le _))

def mass (p : ℤ × ℕ) := w ^ p.1.natAbs * (w^5 * w^p.2)

lemma plane : HasSum mass 1 := by
  obtain ⟨pos,lt,eq⟩ := facts
  have geo := hasSum_geometric_of_lt_one pos.le lt
  have row : HasSum (fun x : ℤ => w ^ x.natAbs) ((1-w)⁻¹ + w*(1-w)⁻¹) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa using geo
    · refine (geo.mul_left w).congr_fun fun n => ?_
      rw [show (-(↑n + 1) : ℤ).natAbs = n+1 by omega, pow_succ']
  have col := geo.mul_left (w^5)
  have summ : Summable mass := row.summable.mul_of_nonneg col.summable
    (fun _ => by positivity) (fun _ => by positivity)
  have e : ∑' p, mass p = 1 := by
    unfold mass
    rw [← row.summable.tsum_mul_tsum col.summable summ, row.tsum_eq, col.tsum_eq,
      show 1-w=w^2 by linarith]
    field_simp
    nlinarith
  exact e ▸ summ.hasSum

lemma startBound (s : Finset P) (hs : ∀ p ∈ s, p.2 ≤ 0) (a : ℤ) :
    ∑ p ∈ s, wt a p < 1 := by
  let f : P → ℤ × ℕ := fun p => (p.1-a, p.2.natAbs)
  have eq : ∑ p ∈ s, wt a p = ∑ q ∈ s.image f, mass q := by
    rw [sum_image]
    · refine sum_congr rfl fun p hp => ?_
      have := hs p hp
      simp only [f, mass, wt, d, ← pow_add]
      congr 1
      omega
    · intro p hp q hq e
      have := hs p hp
      have := hs q hq
      simp [f] at e
      exact Prod.ext (by omega) (by omega)
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (s.image f)
  have pos (q : ℤ × ℕ) : 0 < mass q := by
    have := facts.1
    unfold mass
    positivity
  have b := plane.summable.sum_le_tsum (insert r (s.image f)) (fun q _ => (pos q).le)
  rw [sum_insert hr, plane.tsum_eq] at b
  rw [eq]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (pos r)) b

/-- comb.games.soldiers.proof. Translate the goal horizontally before assigning weights. -/
theorem soldiers {s t} (hs : ∀ p ∈ (s : Finset P), p.2 ≤ 0)
    (h : Relation.ReflTransGen Move s t) (a : ℤ) : (a,5) ∉ t := by
  have b : ∑ p ∈ t, wt a p < 1 := by
    induction h with
    | refl => exact startBound _ hs a
    | tail _ m ih => exact lt_of_le_of_lt (decreases a m) ih
  intro mem
  have le := single_le_sum (f := wt a) (fun _ _ => pow_nonneg facts.1.le _) mem
  have := lt_of_le_of_lt le b
  simp [wt,d] at this
end
end Arche.Lessons.Games.Soldiers
