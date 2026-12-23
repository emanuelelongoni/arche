import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Unitary
lemma moments {A : Matrix V V ℝ} (h : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, (h.eigenvalues i)^k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

/-- comb.spectra.bipartite.proof. Symmetry means equal characteristic polynomials
for the adjacency matrix and its negative, retaining all multiplicities. -/
theorem symmetricSpectrum :
    G.IsBipartite ↔ (G.adjMatrix ℝ).charpoly = (-(G.adjMatrix ℝ)).charpoly := by
  let A := G.adjMatrix ℝ
  constructor
  · rintro ⟨c⟩
    let s := fun i => if c i = 0 then (1 : ℝ) else -1
    let S := diagonal s
    have flip : S * A * S = -A := by
      ext i j
      rw [show S = diagonal s from rfl, mul_diagonal, diagonal_mul]
      by_cases h : G.Adj i j
      · have ne := c.valid h
        have cases : (c i = 0 ∧ c j ≠ 0) ∨ (c i ≠ 0 ∧ c j = 0) := by omega
        rcases cases with ⟨a,b⟩|⟨a,b⟩ <;> simp [s,A,adjMatrix_apply,h,a,b]
      · simp [A,adjMatrix_apply,h]
    have inv : S * S = 1 := by
      ext i j
      by_cases e : i = j
      · subst j; simp [S,s]; split <;> norm_num
      simp [S,e]
    change A.charpoly = (-A).charpoly
    rw [← flip, charpoly_mul_comm (S * A), ← Matrix.mul_assoc, inv, one_mul]
  · intro h
    have ha := G.isHermitian_adjMatrix ℝ
    have same := (ha.eigenvalues_eq_eigenvalues_iff ha.neg).mpr h
    apply isBipartite_iff_forall_walk_even_length.mpr
    intro x p
    by_contra hn
    have odd := Nat.not_even_iff_odd.mp hn
    have eq : trace (A ^ p.length) = trace ((-A) ^ p.length) := by
      rw [moments ha, moments ha.neg, same]
    rw [odd.neg_pow, trace_neg] at eq
    have pos : 0 < trace (A ^ p.length) := by
      simp only [A,trace,diag_apply,adjMatrix_pow_apply_eq_card_walk]
      apply sum_pos' (fun _ _ => by positivity)
      refine ⟨x,mem_univ _,?_⟩
      exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨p,rfl⟩⟩)
    linarith

end Arche.Lessons.GraphSpectra.Bipartite
