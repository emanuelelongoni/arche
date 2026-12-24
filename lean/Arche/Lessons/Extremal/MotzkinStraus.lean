import Arche.Lessons.Extremal.SharedA
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
open SimpleGraph Finset
namespace Arche.Lessons.Extremal.MotzkinStraus
open SharedA
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Step 1. On `k` vertices that are neighbours of each other the form is at most
`(1 - 1 / k) / 2`. -/
lemma onClique_le (p : V → ℝ) (sum : ∑ x, p x = 1) (K : Finset V) (cl : G.IsClique K)
    (supp : ∀ x, x ∉ K → p x = 0) : edgeSum G p ≤ 1 / 2 * (1 - 1 / (#K : ℝ)) := by
  have sumK : ∑ x ∈ K, p x = 1 := by
    rw [← sum]; exact sum_subset (subset_univ K) fun x _ h => supp x h
  have sqK : ∑ x ∈ K, p x ^ 2 = ∑ x, p x ^ 2 :=
    sum_subset (subset_univ K) fun x _ h => by simp [supp x h]
  have two := onClique G p fun x y ne hx hy =>
    cl (not_not.mp fun h => hx (supp x h)) (not_not.mp fun h => hy (supp y h)) ne
  have cs := sq_sum_le_card_mul_sum_sq (s := K) (f := p)
  have pos : 0 < (#K : ℝ) := by
    have : K.Nonempty := ne_empty_iff_nonempty.mp fun h => by simp [h] at sumK
    exact_mod_cast this.card_pos
  rw [sumK, sqK] at cs
  rw [sum] at two
  have : 1 / (#K : ℝ) ≤ ∑ x, p x ^ 2 := by
    rw [div_le_iff₀ pos]; linarith
  linarith

/-- Step 1, equality for equal weights on the clique. -/
lemma equalWeights (K : Finset V) (cl : G.IsClique K) (ne : K.Nonempty) :
    ∑ x, (if x ∈ K then 1 / (#K : ℝ) else 0) = 1 ∧
    edgeSum G (fun x => if x ∈ K then 1 / (#K : ℝ) else 0) = 1 / 2 * (1 - 1 / (#K : ℝ)) := by
  have pos : (#K : ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  have one : ∑ x, (if x ∈ K then 1 / (#K : ℝ) else 0) = 1 := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel pos]
  refine ⟨one, ?_⟩
  have two := onClique G (fun x => if x ∈ K then 1 / (#K : ℝ) else 0) fun x y ne hx hy =>
    cl (not_not.mp fun h => hx (ite_eq_right h)) (not_not.mp fun h => hy (ite_eq_right h)) ne
  have sq : ∑ x, (if x ∈ K then 1 / (#K : ℝ) else 0) ^ 2 = 1 / (#K : ℝ) := by
    simp_rw [ite_pow, zero_pow two_ne_zero]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  rw [one, sq] at two
  linarith

/-- Step 2. Weights can be moved to a clique without loss. -/
lemma collected (p : V → ℝ) (pos : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1) :
    ∃ q : V → ℝ, (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 ∧ edgeSum G p ≤ edgeSum G q ∧
      ∃ K : Finset V, G.IsClique K ∧ ∀ x, x ∉ K → q x = 0 := by
  obtain ⟨q, q0, qs, qf, cl⟩ := collect G p pos
  exact ⟨q, q0, qs.trans sum, qf, univ.filter (fun x => q x ≠ 0),
    fun x hx y hy ne => cl x y ne (by simpa using hx) (by simpa using hy), by simp⟩

/-- comb.extremal.motzkin-straus.proof. The number `(1 - 1 / ω) / 2` is the greatest value of the
form of the edges on the families of nonnegative weights with the sum 1. -/
theorem motzkinStraus [Nonempty V] :
    IsGreatest {t : ℝ | ∃ p : V → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      t = ∑ e ∈ G.edgeFinset, (e.map p).mul} (1 / 2 * (1 - 1 / (G.cliqueNum : ℝ))) := by
  constructor
  · obtain ⟨K, cl, card⟩ := G.exists_isNClique_cliqueNum
    have ne : K.Nonempty := card_pos.mp (card ▸ Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
    obtain ⟨one, eq⟩ := equalWeights G K cl ne
    exact ⟨_, fun x => by split <;> positivity, one, by rw [← card]; exact eq.symm⟩
  · rintro _ ⟨p, pos, sum, rfl⟩
    obtain ⟨q, _, qs, qf, K, cl, supp⟩ := collected G p pos sum
    refine (qf.trans (onClique_le G q qs K cl supp)).trans ?_
    have k0 : 0 < #K := card_pos.mpr (ne_empty_iff_nonempty.mp fun h => by simp_all)
    have : (#K : ℝ) ≤ G.cliqueNum := by exact_mod_cast cl.card_le_cliqueNum
    have : 1 / (G.cliqueNum : ℝ) ≤ 1 / (#K : ℝ) := by gcongr
    linarith
end Arche.Lessons.Extremal.MotzkinStraus
