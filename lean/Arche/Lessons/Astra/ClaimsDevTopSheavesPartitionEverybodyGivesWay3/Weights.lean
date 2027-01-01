import Mathlib
import Arche.Lessons.Sheaves.Partition

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Weights
open TopologicalSpace Arche.Lessons.Sheaves.Partition

noncomputable section
variable {X : Type} [MetricSpace X]

def peak (U : Fin 3 → Opens X) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => a U k x

def cut (U : Fin 3 → Opens X) (k : Fin 3) (x : X) : ℝ :=
  max 0 (a U k x - 1 / 2 * peak U x)

def weight (U : Fin 3 → Opens X) (k : Fin 3) (x : X) : ℝ :=
  cut U k x / ∑ l, cut U l x

def avg (U : Fin 3 → Opens X) (f : Fin 3 → Fin 3 → ℤ) (i : Fin 3) (x : X) : ℝ :=
  ∑ k, weight U k x * (f k i : ℝ)

lemma weights (U : Fin 3 → Opens X) (cover : ⨆ i, U i = ⊤) :
    (∀ k, Continuous (weight U k)) ∧ (∀ x, ∑ k, weight U k x = 1) ∧
    ∀ k x, x ∉ U k → weight U k x = 0 := by
  have mc : Continuous (peak U) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ => a_continuous k
  have mp (x : X) : 0 < peak U x := by
    obtain ⟨k,hk⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from cover ▸ Opens.mem_top x)
    exact (a_pos hk).trans_le (Finset.le_sup' (fun k => a U k x) (Finset.mem_univ k))
  have cc (k) : Continuous (cut U k) :=
    continuous_const.max ((a_continuous k).sub (continuous_const.mul mc))
  have cp (x : X) : 0 < ∑ k, cut U k x := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k => a U k x
    refine Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨k, Finset.mem_univ k, ?_⟩
    have e : peak U x = a U k x := hk
    exact lt_max_of_lt_right (by rw [← e]; linarith [mp x])
  refine ⟨fun k => (cc k).div (continuous_finsetSum _ fun l _ => cc l) (fun x => (cp x).ne'),
    fun x => ?_, fun k x hx => ?_⟩
  · unfold weight
    rw [← Finset.sum_div, div_self (cp x).ne']
  · rw [weight, cut, a_zero hx, max_eq_left (by linarith [mp x]), zero_div]

theorem averages (U : Fin 3 → Opens X) (f : Fin 3 → Fin 3 → ℤ)
    (cover : ⨆ i, U i = ⊤) (no3 : ∀ x : X, ¬ ∀ i, x ∈ U i) (anti : ∀ i j, f i j = -f j i) :
    (∀ i, Continuous (avg U f i)) ∧
    (∀ i j x, x ∈ U i → x ∈ U j → avg U f j x - avg U f i x = (f i j : ℝ)) := by
  obtain ⟨wc,ws,wz⟩ := weights U cover
  refine ⟨fun i => continuous_finsetSum _ fun k _ => (wc k).mul continuous_const, ?_⟩
  have diag (i) : f i i = 0 := by have := anti i i; omega
  intro i j x hi hj
  unfold avg
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← one_mul (f i j : ℝ), ← ws x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub]
  by_cases hk : x ∈ U k
  · have cases : i = j ∨ k = i ∨ k = j := by
      by_contra! h
      have all : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ l, l = i ∨ l = j ∨ l = k := by
        decide
      apply no3 x
      intro l
      rcases all i j k h.1 h.2.1 h.2.2 l with rfl|rfl|rfl <;> assumption
    rcases cases with rfl|rfl|rfl
    · simp [diag]
    · simp [diag]
    · rw [diag, anti k i]
      simp
  · simp [wz k x hk]

end
end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Weights
