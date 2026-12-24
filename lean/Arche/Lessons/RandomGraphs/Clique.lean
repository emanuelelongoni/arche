import Mathlib
import Arche.Lessons.RandomGraphs.CliquePairs

/-! The largest set of joined vertices in `G(n, 1/2)` has one of two sizes. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Clique
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.RandomGraphs.Pairs Arche.Lessons.RandomGraphs.CliqueSizes
open Arche.Lessons.RandomGraphs.CliquePairs

variable {V : Type} [Fintype V]

/-- There are `k` joined vertices exactly if the clique number is at least `k`. -/
lemma le_cliqueNum_iff (G : SimpleGraph V) (k : ℕ) : k ≤ G.cliqueNum ↔ 1 ≤ X k G := by
  rw [X_eq, Nat.succ_le_iff, card_pos]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨T, hT, c⟩ := exists_subset_card_eq (h.trans_eq hS.card_eq.symm)
    exact ⟨⟨T, c⟩, mem_filter.mpr ⟨mem_univ _, hS.isClique.subset (by exact_mod_cast hT)⟩⟩
  · rintro ⟨S, hS⟩
    exact S.2.symm.le.trans (IsClique.card_le_cliqueNum (mem_filter.mp hS).2)

/-- The number `k(n)` of the statement: the largest `k ≤ n` with `f(k) ≥ ln n`. -/
lemma top_isGreatest {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {j : ℕ | j ≤ n ∧ Real.log n ≤ n.choose j * (1 / 2) ^ j.choose 2} (top n) :=
  ⟨⟨top_le n, top_spec hn⟩, fun _ hj => le_top hj.1 hj.2⟩

/-- prob.graphs.clique.proof. The number `f(k) = (n choose k) 2 ^ (-(k choose 2))` is the expected
number of sets of `k` joined vertices. For `n ≥ 3` there is a largest `k ≤ n` with `f(k) ≥ ln n`. If
`k(n)` is this number, then the clique number is `k(n)` or `k(n) + 1` with high
probability. -/
theorem two_sizes :
    (∀ n k : ℕ, (mean (1 / 2) fun G : SimpleGraph (Fin n) => (#((univ.powersetCard k).filter
      fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) : ℝ)) =
        n.choose k * (1 / 2) ^ k.choose 2) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ k, IsGreatest {j : ℕ | j ≤ n ∧
      Real.log n ≤ n.choose j * (1 / 2) ^ j.choose 2} k) ∧
    ∀ k : ℕ → ℕ, (∀ n, 3 ≤ n → IsGreatest {j : ℕ | j ≤ n ∧
        Real.log n ≤ n.choose j * (1 / 2) ^ j.choose 2} (k n)) →
      Whp (fun _ => 1 / 2) (fun n G => G.cliqueNum = k n ∨ G.cliqueNum = k n + 1) ∧
      Tendsto (fun n => (k n : ℝ) / (2 * Real.logb 2 n)) atTop (𝓝 1) := by
  refine ⟨fun n k => ?_, fun n hn => ⟨_, top_isGreatest (by omega)⟩, fun k hk => ?_⟩
  · rw [mean_card, sum_congr rfl fun S hS => by rw [prob_isClique, (mem_powersetCard.mp hS).2],
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : ∀ᶠ n in atTop, k n = top n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact (hk n hn).unique (top_isGreatest (by omega))
  constructor
  · -- Step 4
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have lim := (sum_g.add two_steps).const_sub 1
    rw [add_zero, sub_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_
      (.of_forall fun n => prob_le_one h0 h1 _)
    filter_upwards [e, eventually_ge_atTop 2] with n en hn
    rw [en]
    -- the clique number is not smaller
    have low : prob (1 / 2) (fun G : SimpleGraph (Fin n) => X (top n) G = 0) ≤
        ∑ i ∈ Icc 2 (top n), g n (top n) i := by
      have m := mean_X (V := Fin n) (top n)
      rw [Fintype.card_fin] at m
      have pos : 0 < mean (1 / 2) fun G : SimpleGraph (Fin n) => (X (top n) G : ℝ) := by
        rw [m]
        exact (Real.log_pos (by exact_mod_cast hn)).trans_le (top_spec (by omega))
      have v := variance (V := Fin n) (top n) (by rw [Fintype.card_fin]; exact top_le n)
      rw [Fintype.card_fin] at v
      exact (prob_zero_le h0 h1 _ pos).trans v
    -- and not larger
    have high : prob (1 / 2) (fun G : SimpleGraph (Fin n) => 1 ≤ X (top n + 2) G) ≤
        f n (top n + 2) := by
      have m := mean_X (V := Fin n) (top n + 2)
      rw [Fintype.card_fin] at m
      rw [← m]
      exact prob_pos_le h0 h1 _
    have un : prob (1 / 2) (fun G : SimpleGraph (Fin n) =>
        ¬ (G.cliqueNum = top n ∨ G.cliqueNum = top n + 1)) ≤
        prob (1 / 2) (fun G : SimpleGraph (Fin n) => X (top n) G = 0) +
          prob (1 / 2) (fun G : SimpleGraph (Fin n) => 1 ≤ X (top n + 2) G) := by
      refine (prob_mono h0 h1 fun G h => ?_).trans (prob_or_le h0 h1 _ _)
      have a := le_cliqueNum_iff G (top n)
      have b := le_cliqueNum_iff G (top n + 2)
      omega
    rw [prob_not] at un
    linarith
  · refine ratio.congr' ?_
    filter_upwards [e] with n en
    rw [en]

end Arche.Lessons.RandomGraphs.Clique
