import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.FalseIsospectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Unitary
lemma moments {A : Matrix V V ℝ} (h : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, (h.eigenvalues i)^k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

abbrev I := Fin 5
abbrev M := Matrix I I ℝ

def starG : M := !![0,1,1,1,1; 1,0,0,0,0; 1,0,0,0,0; 1,0,0,0,0; 1,0,0,0,0]
def cycleG : M := !![0,1,0,1,0; 1,0,1,0,0; 0,1,0,1,0; 1,0,1,0,0; 0,0,0,0,0]

lemma twoRows (A : M) (h : ∀ i, A i = A 0 ∨ A i = A 1 ∨ A i = 0)
    (a : A 1 0 = 1) (b : A 1 1 = 0) (c : A 0 1 = 1) : A.rank = 2 := by
  let f : Fin 2 → I → ℝ := ![A 0,A 1]
  have li : LinearIndependent ℝ f := by
    rw [linearIndependent_fin2]
    constructor
    · intro e
      have he : A 1 0 = 0 := congrFun e 0
      linarith
    · intro r e
      have he : r * A 1 1 = A 0 1 := congrFun e 1
      rw [b,c] at he
      simp at he
  have eq : Submodule.span ℝ (Set.range A.row) = Submodule.span ℝ (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change A i ∈ _
      rcases h i with e|e|e
      · rw [e]; exact Submodule.subset_span ⟨0,rfl⟩
      · rw [e]; exact Submodule.subset_span ⟨1,rfl⟩
      · rw [e]; exact zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [← Matrix.finrank_span_range_row,eq,finrank_span_eq_card li,Fintype.card_fin]

open Polynomial
lemma spectrumFive {A : M} (h : A.IsHermitian) (rank : A.rank = 2)
    (tr : trace A = 0) (sq : trace (A ^ 2) = 8) :
    A.charpoly = (X-C 2)*(X-C (-2))*X^3 := by
  let l := h.eigenvalues
  let s := univ.filter (fun i => l i ≠ 0)
  have size : s.card = 2 := by
    rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at rank
    exact rank
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp size
  have add : l i + l j = 0 := by
    have eq : (∑ k ∈ s, l k) = ∑ k, l k :=
      sum_subset (subset_univ _) fun k hk hn => by simpa [s] using hn
    rw [e,sum_pair ne] at eq
    exact eq.trans (by simpa [l] using h.trace_eq_sum_eigenvalues.symm.trans tr)
  have squares : l i ^ 2 + l j ^ 2 = 8 := by
    have eq : (∑ k ∈ s, l k ^ 2) = ∑ k, l k ^ 2 :=
      sum_subset (subset_univ _) fun k hk hn => by
        have z : l k = 0 := by simpa [s] using hn
        simp [z]
    rw [e,sum_pair ne] at eq
    exact eq.trans ((moments h 2).symm.trans sq)
  have cases : l i = 2 ∨ l i = -2 := by
    have : (l i - 2)*(l i + 2) = 0 := by nlinarith [congrArg (· ^ 2) add]
    rcases mul_eq_zero.mp this with a|a <;> [left;right] <;> linarith
  have z : (∏ k ∈ sᶜ, (X - C (l k))) = X^3 := by
    have card : sᶜ.card = 3 := by simp [card_compl,size,I]
    rw [← card,← prod_const]
    apply prod_congr rfl
    intro k hk
    have hz : l k = 0 := by simpa [s] using hk
    simp [hz]
  rw [h.charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  change (∏ k, (X - C (l k))) = _
  rw [← prod_mul_prod_compl s,z,e,prod_pair ne]
  rcases cases with a|a
  · rw [a,show l j = -2 by linarith]
  · rw [a,show l j = 2 by linarith,mul_comm (X - C (-2))]

/-- comb.spectra.false-isospectral.witness. No relabelling identifies the two graphs. -/
theorem witness :
    (¬ ∃ p : I ≃ I, ∀ i j, starG i j = cycleG (p i) (p j)) ∧
    starG.charpoly = (X-C 2)*(X-C (-2))*X^3 ∧ cycleG.charpoly = (X-C 2)*(X-C (-2))*X^3 := by
  constructor
  · rintro ⟨p,h⟩
    -- All vertices reach the centre in at most one step.
    have connected (i : I) : i = 0 ∨ starG i 0 = 1 := by
      fin_cases i <;> first | left; rfl | right; rfl
    have isolated (j : I) : cycleG 4 j = 0 := by fin_cases j <;> rfl
    obtain ⟨i,e⟩ := p.surjective 4
    have centre : i = 0 := by
      rcases connected i with a|a
      · exact a
      rw [h,e,isolated] at a
      norm_num at a
    subst i
    have edge : starG 0 1 = 1 := rfl
    rw [h,e,isolated] at edge
    norm_num at edge
  constructor
  all_goals
    apply spectrumFive
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [starG,cycleG]
    · apply twoRows _ _ rfl rfl rfl
      intro i
      fin_cases i <;> first | left; rfl | right; left; rfl | right; right; funext j; fin_cases j <;> rfl
    · norm_num [trace,Fin.sum_univ_succ,starG,cycleG,I]
    · norm_num [trace,pow_two,Matrix.mul_apply,Fin.sum_univ_succ,starG,cycleG,I]

end Arche.Lessons.GraphSpectra.FalseIsospectral
