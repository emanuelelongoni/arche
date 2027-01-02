import Arche.Lessons.CodesAndInformation.Divergence

namespace Arche.Lessons.Astra.ClaimsEntropy1.Races

open Finset Real
open Arche.Lessons.CodesAndInformation
noncomputable section

variable {ι : Type*} [Fintype ι] {p q r : ι → ℝ}

def Law (p : ι → ℝ) := (∀ i, 0 < p i) ∧ ∑ i, p i = 1
def H (p : ι → ℝ) := ∑ i, p i * logb 2 (1 / p i)
def D (p q : ι → ℝ) := ∑ i, p i * logb 2 (p i / q i)
def growth (p q r : ι → ℝ) := ∑ i, p i * logb 2 (q i / r i)
def row (p : ι → ℝ) {n : ℕ} (w : Fin n → ι) := ∏ j, p (w j)

lemma rigidity (hp : Law p) (hq : Law q) : 0 ≤ D p q ∧ (D p q = 0 ↔ q = p) := by
  obtain ⟨hn,he⟩ := Divergence.divergence univ p q (fun i _ => (hp.1 i).le)
    (fun i _ => (hq.1 i).le) (fun i _ _ => hq.1 i) hp.2 hq.2.le
  have h : D p q = Divergence.D univ p q / log 2 := by
    simp only [D, Divergence.D, logb, sum_div, mul_div_assoc]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [h,div_eq_zero_iff,or_iff_left h2.ne',he]
  exact ⟨div_nonneg hn h2.le, fun e => funext fun i => (e i (mem_univ i)).symm,
    fun e i _ => congrFun e.symm i⟩

/-- In the product law, summing over all the letters other than j contributes one. -/
lemma coordinate (hp : Law p) (g : ι → ℝ) {n : ℕ} (j : Fin n) :
    ∑ w : Fin n → ι, row p w * g (w j) = ∑ i, p i * g i := by
  let F (k : Fin n) (i : ι) := p i * if k = j then g i else 1
  have eq (k : Fin n) : ∑ i, F k i = if k = j then ∑ i, p i * g i else 1 := by
    by_cases h : k = j <;> simp [F,h,hp.2]
  have eq' (w : Fin n → ι) : ∏ k, F k (w k) = row p w * g (w j) := by
    unfold F row
    rw [prod_mul_distrib, prod_ite_eq_of_mem' _ j (fun k => g (w k)) (mem_univ j)]
  have e := Fintype.prod_sum F
  simp_rw [eq,eq'] at e
  rw [prod_ite_eq_of_mem' _ j (fun _ => ∑ i, p i * g i) (mem_univ j)] at e
  exact e.symm

lemma mean (hp : Law p) (hq : Law q) (hr : Law r) (n : ℕ) :
    ∑ w : Fin n → ι, row p w * logb 2 (row q w / row r w) = n * growth p q r := by
  have eq (w : Fin n → ι) : logb 2 (row q w / row r w) =
      ∑ j, logb 2 (q (w j) / r (w j)) := by
    unfold row
    rw [← prod_div_distrib, logb_prod _ _ (fun i _ =>
      div_ne_zero (hq.1 (w i)).ne' (hr.1 (w i)).ne')]
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  simp_rw [coordinate hp (fun i => logb 2 (q i / r i))]
  simp [growth]

/-- The cost of ideal lengths, and the expected evidence for the true law
over an arbitrary number of independent letters. -/
theorem bits_lost (hp : Law p) (hq : Law q) :
    (∑ i, p i * logb 2 (1 / q i)) = H p + D p q ∧
    ∀ n : ℕ, ∑ w : Fin n → ι, row p w * logb 2 (row p w / row q w) = n * D p q := by
  refine ⟨?_,mean hp hp hq⟩
  rw [H,D,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [logb_div (hp.1 i).ne' (hq.1 i).ne',one_div,one_div,logb_inv,logb_inv]
  ring

/-- Starting with one unit, the capital after w is the product of the
winning stakes times the bookmaker's payments. The expected logarithm is
linear in the number of races and uniquely maximized by betting the true law. -/
theorem horses (hp : Law p) (hq : Law q) (hr : Law r) :
    (∀ n : ℕ, ∑ w : Fin n → ι, row p w * logb 2 (∏ j, q (w j) * (1 / r (w j))) =
      n * growth p q r) ∧
    growth p q r = D p r - D p q ∧
    growth p q r ≤ growth p p r ∧
    (growth p q r = growth p p r ↔ q = p) ∧
    ((∀ i, r i = 1/4) → growth p q r = 2 - H p - D p q) := by
  have e : growth p q r = D p r - D p q := by
    rw [growth,D,D,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [logb_div (hq.1 i).ne' (hr.1 i).ne',logb_div (hp.1 i).ne' (hr.1 i).ne',
      logb_div (hp.1 i).ne' (hq.1 i).ne']
    ring
  obtain ⟨nn,eq⟩ := rigidity hp hq
  have best : growth p p r = D p r := rfl
  refine ⟨?_,e,by rw [e,best]; exact sub_le_self _ nn,?_,?_⟩
  · intro n
    simpa only [← mul_div_assoc,mul_one,prod_div_distrib,row] using mean hp hq hr n
  · rw [e,best,sub_eq_self,eq]
  · intro h
    have cost := (bits_lost hp hr).1
    have four : logb 2 (1 / (1 / 4)) = 2 := by
      rw [show (1:ℝ) / (1 / 4) = 2^2 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
      norm_num
    simp_rw [h,four] at cost
    rw [← sum_mul,hp.2] at cost
    rw [e]
    linarith

end
end Arche.Lessons.Astra.ClaimsEntropy1.Races
