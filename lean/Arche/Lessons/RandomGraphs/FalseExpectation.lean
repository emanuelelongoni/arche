import Mathlib
import Arche.Lessons.RandomGraphs.Labelled
import Arche.Lessons.RandomGraphs.Pairs

/-! A large expected number of copies does not mean that there is a copy: four joined vertices with a
fifth vertex attached to one of them, for `p = n ^ (-0.7)`. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.FalseExpectation
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.RandomGraphs.Copies Arche.Lessons.RandomGraphs.Labelled
open Arche.Lessons.RandomGraphs.Pairs

/-- The vertices `0, 1, 2, 3` are all joined, and `4` is joined to `3`. -/
def H : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u ≠ 4 ∧ v ≠ 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- `H` has `7` edges. -/
lemma card_edges (i : Fintype H.edgeSet) : #(@edgeFinset _ H i) = 7 := by
  have : DecidableRel H.Adj := fun u v => by unfold H; infer_instance
  have h : @Finset.card (Sym2 (Fin 5)) (@edgeFinset _ H (@fintypeEdgeSet _ H _ (fun u v => by
    unfold H; exact instDecidableAnd))) = 7 := by decide
  rw [← h]
  congr!

/-- The probability `n ^ (-0.7)`. -/
def p (n : ℕ) : ℝ := (n : ℝ) ^ (-(7 / 10) : ℝ)

lemma p_mem (n : ℕ) : 0 ≤ p n ∧ p n ≤ 1 := by
  refine ⟨by unfold p; positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p, Nat.cast_zero, Real.zero_rpow (by norm_num)]; exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

lemma power {n : ℕ} (hn : 1 ≤ n) (v e : ℕ) :
    (n : ℝ) ^ v * p n ^ e = (n : ℝ) ^ ((v : ℝ) - 7 / 10 * e) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [p, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul this.le,
    ← Real.rpow_add this]
  congr 1; ring

/-- The number of the copies of `H`, that is, of the subgraphs isomorphic to `H`. -/
def X (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := G.copyCount H

/-- The expected number of the copies of `H` is between constant multiples of
`n ^ 5 p ^ 7 = n ^ 0.1`. -/
lemma expected : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 5 ≤ n →
    a * (n : ℝ) ^ (1 / 10 : ℝ) ≤ mean (p n) (fun G => (X n G : ℝ)) ∧
      mean (p n) (fun G => (X n G : ℝ)) ≤ b * (n : ℝ) ^ (1 / 10 : ℝ) := by
  have : Finite (H ≃g H) := DFunLike.finite _
  have s0 : (0 : ℝ) < Nat.card (H ≃g H) := by exact_mod_cast Nat.card_pos
  refine ⟨(1 / 5) ^ 5 / Nat.card (H ≃g H), 1 / Nat.card (H ≃g H), by positivity, by positivity,
    fun n hn => ?_⟩
  have h := mean_copyCount (V := Fin n) H (p n)
  rw [Fintype.card_fin, Fintype.card_fin, card_edges _] at h
  have e : (n : ℝ) ^ 5 * p n ^ 7 = (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [power (by omega)]; norm_num
  have p7 : 0 ≤ p n ^ 7 := pow_nonneg (p_mem n).1 7
  have hi : (n.descFactorial 5 : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast Nat.descFactorial_le_pow n 5
  have lo : (1 / 5 : ℝ) ^ 5 * (n : ℝ) ^ 5 ≤ n.descFactorial 5 := by
    have a : ((n + 1 - 5 : ℕ) : ℝ) ^ 5 ≤ n.descFactorial 5 := by
      exact_mod_cast Nat.pow_sub_le_descFactorial n 5
    refine le_trans ?_ a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ s0]
    refine le_trans ?_ h.ge
    rw [← e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right lo p7
  · rw [div_mul_eq_mul_div, le_div_iff₀ s0, one_mul]
    refine h.le.trans ?_
    rw [← e]
    exact mul_le_mul_of_nonneg_right hi p7

/-- The number of the sets of four vertices that are all joined. -/
def Y (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  #(((univ : Finset (Fin n)).powersetCard 4).filter fun S : Finset (Fin n) =>
    G.IsClique (S : Set (Fin n)))

/-- The expected number of these sets is at most `n ^ 4 p ^ 6 = n ^ (-0.2)`. -/
lemma expected_four {n : ℕ} (hn : 1 ≤ n) :
    mean (p n) (fun G => (Y n G : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5) : ℝ) := by
  have e : (n : ℝ) ^ 4 * p n ^ 6 = (n : ℝ) ^ (-(1 / 5) : ℝ) := by rw [power hn]; norm_num
  unfold Y
  rw [mean_card, sum_congr rfl fun S hS => by rw [prob_isClique, (mem_powersetCard.mp hS).2],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 4)
    (pow_nonneg (p_mem n).1 _)

/-- Without such a set there is no copy of `H`. -/
lemma four_of_copy {n : ℕ} (G : SimpleGraph (Fin n)) (h : 1 ≤ X n G) : 1 ≤ Y n G := by
  obtain ⟨f⟩ := copyCount_pos.mp h
  refine card_pos.mpr ⟨({0, 1, 2, 3} : Finset (Fin 5)).map f.toEmbedding, mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans rfl⟩, ?_⟩⟩
  rintro _ hu _ hv ne
  obtain ⟨u, hu', rfl⟩ := mem_map.mp hu
  obtain ⟨v, hv', rfl⟩ := mem_map.mp hv
  refine f.toHom.map_adj ⟨fun e => ne (by rw [e]), .inl ⟨?_, ?_⟩⟩
  · rintro rfl; revert hu'; decide
  · rintro rfl; revert hv'; decide

/-- So with high probability there is no copy of `H`, although the expected number grows without
bound. -/
theorem example_H : Tendsto (fun n => mean (p n) fun G => (X n G : ℝ)) atTop atTop ∧
    Tendsto (fun n => prob (p n) fun G => 1 ≤ X n G) atTop (𝓝 0) := by
  constructor
  · obtain ⟨a, b, ha, -, h⟩ := expected
    refine tendsto_atTop_mono' _ ?_ (((tendsto_rpow_atTop (y := 1 / 10) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop ha)
    filter_upwards [eventually_ge_atTop 5] with n hn using (h n hn).1
  · refine squeeze_zero' (.of_forall fun n => prob_nonneg (p_mem n).1 (p_mem n).2 _) ?_
      ((tendsto_rpow_neg_atTop (y := 1 / 5) (by norm_num)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h0, h1⟩ := p_mem n
    exact (prob_mono h0 h1 fun G => four_of_copy G).trans
      ((prob_pos_le h0 h1 (Y n)).trans (expected_four hn))

/-- prob.graphs.false-expectation.witness: the refuted claim, for all graphs `H` and all
probabilities `p(n)`, is false. -/
theorem refuted : ¬ ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (p : ℕ → ℝ),
    (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
    Tendsto (fun n => mean (p n) fun G : SimpleGraph (Fin n) => (G.copyCount H : ℝ)) atTop atTop →
    Tendsto (fun n => prob (p n) fun G : SimpleGraph (Fin n) => 1 ≤ G.copyCount H) atTop (𝓝 1) :=
  fun h => zero_ne_one (tendsto_nhds_unique example_H.2 (h _ H p p_mem example_H.1))

end Arche.Lessons.RandomGraphs.FalseExpectation
