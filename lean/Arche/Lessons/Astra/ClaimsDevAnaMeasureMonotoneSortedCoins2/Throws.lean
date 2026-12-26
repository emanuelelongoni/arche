import Arche.Lessons.Next.N12Chance.Waiting

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Throws

open Arche.Lessons.Next.N12Chance.Waiting Finset
open scoped ENNReal
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]

def chance (E : Finset α) : ℝ := E.card / (Fintype.card α : ℝ)

/-- Count the equally likely strings consisting of n failures and a final success.
The outcome n represents n+1 throws, including the successful one. -/
def first (E : Finset α) (n : ℕ) : ℝ :=
  Fintype.card ((Fin n → ↥(Eᶜ)) × ↥E) / (Fintype.card (Fin (n+1) → α) : ℝ)

def answer (E : Finset α) (p : ℝ) (r : ℝ≥0∞) : Prop :=
  chance E = p ∧ ∃ W : Space ℕ, (∀ n, W.w n = ENNReal.ofReal (first E n)) ∧
    (∀ n : ℕ, P W {k | n+1 ≤ k+1} = ENNReal.ofReal ((1-p)^n)) ∧
    mean W (fun k => ((k+1 : ℕ) : ℝ≥0∞)) = r

theorem layers (E : Finset α) {p : ℝ} (e : chance E = p) (pos : 0 < p) (one : p ≤ 1) :
    answer E p (ENNReal.ofReal (1/p)) := by
  have total : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have q : 0 ≤ 1-p := sub_nonneg.mpr one
  have law (n : ℕ) : first E n = (1-p)^n * p := by
    rw [← e]
    have h : 1 - chance E = ((Fintype.card α : ℝ) - E.card) / (Fintype.card α : ℝ) := by
      unfold chance
      field_simp
    rw [h]
    simp only [first,chance,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_coe,Finset.card_compl,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (Finset.card_le_univ E),div_pow,pow_succ]
    ring
  have sum : ∑' n : ℕ, ENNReal.ofReal ((1-p)^n) = ENNReal.ofReal (1/p) := by
    have h := hasSum_geometric_of_lt_one q (by linarith)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq]
    simp [one_div]
  have weights : ∑' n : ℕ, ENNReal.ofReal (first E n) = 1 := by
    simp_rw [law,ENNReal.ofReal_mul (pow_nonneg q _)]
    rw [ENNReal.tsum_mul_right,sum,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ pos.ne',
      ENNReal.ofReal_one]
  let W : Space ℕ := ⟨fun n => ENNReal.ofReal (first E n), weights⟩
  have tail (n : ℕ) : P W {k | n+1 ≤ k+1} = ENNReal.ofReal ((1-p)^n) := by
    have t : P W {k | n+1 ≤ k+1} = ∑' j, ENNReal.ofReal (first E (n+j)) := by
      rw [← sum_from (fun k => ENNReal.ofReal (first E k)) n]
      exact tsum_congr fun k => by simp [Set.indicator_apply,W]
    rw [t]
    have f (j : ℕ) : first E (n+j) = (1-p)^n * first E j := by rw [law,law,pow_add,mul_assoc]
    simp_rw [f,ENNReal.ofReal_mul (pow_nonneg q n)]
    rw [ENNReal.tsum_mul_left,weights,mul_one]
  refine ⟨e,W,fun _ => rfl,tail,?_⟩
  rw [(tail_sum W fun k => k+1).1]
  simp_rw [tail]
  exact sum

abbrev Dice := Fin 6 × Fin 6
def sixes : Finset Dice := {(5,5)}
def evens : Finset Dice := univ.filter fun d => (d.1.val+1)%2 = 0 ∧ (d.2.val+1)%2 = 0
def evenSum : Finset Dice := univ.filter fun d => (d.1.val+d.2.val+2)%2 = 0

/-- Faces are numbered from one, so the five has index four. -/
theorem how_long_does_one_wait :
    answer ({true} : Finset Bool) (1/2) 2 ∧
    answer ({4} : Finset (Fin 6)) (1/6) 6 ∧
    answer sixes (1/36) 36 ∧ answer evens (1/4) 4 ∧ chance evenSum = 1/2 := by
  have ce : evens.card = 9 := by decide
  have cs : evenSum.card = 18 := by decide
  have c6 : sixes.card = 1 := by decide
  refine ⟨?_,?_,?_,?_,by norm_num [chance,cs,Dice]⟩
  · simpa using layers ({true} : Finset Bool) (p := 1/2) (by norm_num [chance])
      (by norm_num) (by norm_num)
  · simpa using layers ({4} : Finset (Fin 6)) (p := 1/6) (by norm_num [chance])
      (by norm_num) (by norm_num)
  · simpa using layers sixes (p := 1/36) (by norm_num [chance,c6,Dice])
      (by norm_num) (by norm_num)
  · simpa using layers evens (p := 1/4) (by norm_num [chance,ce,Dice])
      (by norm_num) (by norm_num)

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Throws
