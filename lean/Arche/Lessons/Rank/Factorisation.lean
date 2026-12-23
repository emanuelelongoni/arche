import Mathlib

open Matrix Module LinearMap
open scoped Classical
noncomputable section
namespace Arche.Lessons.Rank.Factorisation

variable {K : Type*} [Field K] {m n k : ℕ}
abbrev Mat (m n : ℕ) (K : Type*) := Matrix (Fin m) (Fin n) K
abbrev dim (A : Mat m n K) := finrank K (range A.mulVecLin)

lemma bound (B : Mat m k K) (C : Mat k n K) : dim (B * C) ≤ k := by
  unfold dim
  rw [mulVecLin_mul]
  exact (Submodule.finrank_mono (range_comp_le_range _ _)).trans
    (by simpa [finrank_pi] using B.mulVecLin.finrank_range_le)

lemma pad (A : Mat m n K) (d : ℕ) :
    ∃ (B : Mat m (dim A + d) K) (C : Mat (dim A + d) n K), A = B * C := by
  let U := range A.mulVecLin
  let b := Module.finBasis K U
  have hc (j : Fin n) : A.col j ∈ U := by
    unfold U
    rw [range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self _)
  let a (j : Fin n) : U := ⟨A.col j, hc j⟩
  let B : Mat m (dim A + d) K := of fun i =>
    Fin.append (fun t : Fin (dim A) => (b t).val i) (0 : Fin d → K)
  let C : Mat (dim A + d) n K := of fun t j =>
    Fin.append (fun l : Fin (dim A) => b.repr (a j) l) (0 : Fin d → K) t
  refine ⟨B,C,?_⟩
  ext i j
  have e := congrArg (fun x : U => x.val i) (b.sum_repr (a j))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at e
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [B,C,of_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,add_zero]
  simp only [mul_comm] at e ⊢
  exact e.symm

/-- lin.rank.factorisation.proof -/
theorem factorisation (A : Mat m n K) (k : ℕ) :
    (∃ (B : Mat m k K) (C : Mat k n K), A = B * C) ↔ dim A ≤ k := by
  constructor
  · rintro ⟨B,C,rfl⟩
    exact bound B C
  · intro h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact pad A d

/-- lin.rank.factorisation.proof, the single-column case. -/
theorem outer (A : Mat m n K) :
    (∃ u v, A = vecMulVec u v) ↔ dim A ≤ 1 := by
  rw [← factorisation]
  constructor
  · rintro ⟨u,v,rfl⟩
    refine ⟨of (fun i _ => u i), of (fun _ j => v j), ?_⟩
    ext i j
    simp [Matrix.mul_apply,vecMulVec]
  · rintro ⟨B,C,rfl⟩
    refine ⟨B.col 0,C.row 0,?_⟩
    ext i j
    simp [Matrix.mul_apply,vecMulVec]

/-- lin.rank.factorisation.proof, the empty product. -/
theorem emptyProduct (B : Mat m 0 K) (C : Mat 0 n K) : B * C = 0 := by
  ext i j
  simp

end Arche.Lessons.Rank.Factorisation
