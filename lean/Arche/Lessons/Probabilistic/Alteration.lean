import Arche.Lessons.Probabilistic.Shared
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Alteration
open Shared

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Each vertex outside `U` has a neighbour in `U`. -/
def Dominating (U : Finset V) : Prop := ∀ v ∉ U, ∃ u ∈ U, G.Adj v u

/-- The vertices outside `R` without a neighbour in `R`. -/
def missed (R : Finset V) : Finset V :=
  univ.filter fun v => Disjoint (insert v (G.neighborFinset v)) R

lemma repaired (R : Finset V) : Dominating G (R ∪ missed G R) := by
  intro v hv
  simp only [mem_union, not_or] at hv
  have h : ¬ Disjoint (insert v (G.neighborFinset v)) R := by simpa [missed] using hv.2
  obtain ⟨u, hu, hR⟩ := not_disjoint_iff.mp h
  rcases mem_insert.mp hu with rfl | hu
  · exact absurd hR hv.1
  · exact ⟨u, mem_union_left _ hR, by simpa using hu⟩

/-- Step 1. The mean size of the repaired random set. -/
lemma step1 (δ : ℕ) (hδ : ∀ v, δ ≤ G.degree v) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ U, Dominating G U ∧
      (U.card : ℝ) ≤ Fintype.card V * p + Fintype.card V * (1 - p) ^ (δ + 1) := by
  have size : mean (fun _ : V => p) (fun R => (R.card : ℝ)) = Fintype.card V * p := by
    have := mean_card (fun _ : V => p) univ (fun v R => {v} ⊆ R)
    simp only [contains, prod_const, card_singleton, pow_one, sum_const, card_univ,
      nsmul_eq_mul] at this
    simpa using this
  have rest : mean (fun _ : V => p) (fun R => ((missed G R).card : ℝ)) ≤
      Fintype.card V * (1 - p) ^ (δ + 1) := by
    unfold missed
    rw [mean_card (fun _ : V => p) univ (fun v R => Disjoint (insert v (G.neighborFinset v)) R)]
    refine (sum_le_card_nsmul univ _ ((1 - p) ^ (δ + 1)) fun v _ => ?_).trans_eq (by simp)
    rw [avoids, prod_const, card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.succ_le_succ (hδ v))
  obtain ⟨R, hR⟩ := exists_le_mean (p := fun _ : V => p) (fun _ => h0) (fun _ => h1)
    (fun R => (R.card : ℝ) + (missed G R).card)
  rw [mean_add, size] at hR
  refine ⟨R ∪ missed G R, repaired G R, ?_⟩
  have : ((R ∪ missed G R).card : ℝ) ≤ R.card + (missed G R).card := by
    exact_mod_cast card_union_le _ _
  linarith

/-- comb.probabilistic.alteration.proof. A random set and everything that it misses, with
`p = ln (δ + 1) / (δ + 1)`. -/
theorem dominating (δ : ℕ) (_ : 1 ≤ δ) (hδ : ∀ v, δ ≤ G.degree v) :
    ∃ U : Finset V, Dominating G U ∧
      (U.card : ℝ) ≤ Fintype.card V * ((1 + Real.log (δ + 1)) / (δ + 1)) := by
  have D : (0 : ℝ) < δ + 1 := by positivity
  set p := Real.log (δ + 1) / (δ + 1) with hp
  have h0 : 0 ≤ p := div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg δ : (0:ℝ) ≤ δ)])) D.le
  have h1 : p ≤ 1 := (div_le_one D).mpr ((Real.log_le_sub_one_of_pos D).trans (by linarith))
  obtain ⟨U, hU, hc⟩ := step1 G δ hδ p h0 h1
  refine ⟨U, hU, hc.trans ?_⟩
  have e : (1 - p) ^ (δ + 1) ≤ 1 / ((δ : ℝ) + 1) := by
    calc (1 - p) ^ (δ + 1) ≤ Real.exp (-p) ^ (δ + 1) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) _
      _ = Real.exp (-Real.log (δ + 1)) := by
          rw [← Real.exp_natCast_mul]; congr 1; rw [hp]; push_cast; field_simp
      _ = 1 / ((δ : ℝ) + 1) := by rw [Real.exp_neg, Real.exp_log D, one_div]
  calc _ ≤ (Fintype.card V : ℝ) * p + Fintype.card V * (1 / ((δ : ℝ) + 1)) := by gcongr
    _ = _ := by rw [hp]; ring

end Arche.Lessons.Probabilistic.Alteration
