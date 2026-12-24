import Mathlib

namespace Arche.Lessons.Rank.Products
open Matrix Module LinearMap Submodule
variable {K : Type*} [Field K] {m n p q : ℕ}
local notation "V" n => Fin n → K

private theorem loss (f : (V n) →ₗ[K] (V m)) (U : Submodule K (V n)) :
    finrank K (U.map f) + finrank K (U ⊓ ker f : Submodule K (V n)) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq U, map_comap_subtype] at h
  exact h

/-- lin.rank.frobenius.proof -/
theorem frobenius (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin p) (Fin q) K) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank := by
  have small := loss A.mulVecLin (range (B * C).mulVecLin)
  have large := loss A.mulVecLin (range B.mulVecLin)
  have inc : range (B * C).mulVecLin ≤ range B.mulVecLin := by
    rw [mulVecLin_mul]
    exact range_comp_le_range _ _
  have compare := Submodule.finrank_mono (inf_le_inf_left (ker A.mulVecLin) inc)
  rw [inf_comm, inf_comm (ker _)] at compare
  rw [Matrix.mul_assoc, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    ← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_mul A,
    mulVecLin_mul A, range_comp, range_comp]
  omega

/-- lin.rank.product.proof -/
theorem product (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (A * B).rank ≤ min A.rank B.rank ∧ A.rank + B.rank ≤ n + (A * B).rank := by
  constructor
  · rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
      mulVecLin_mul]
    refine le_min (Submodule.finrank_mono (range_comp_le_range _ _)) ?_
    let U := range B.mulVecLin
    let b := Module.finBasis K U
    let g := A.mulVecLin.domRestrict U
    have hs : range g = span K (Set.range (g ∘ b)) := by
      rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    rw [range_comp, ← range_domRestrict, hs]
    simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := K) (g ∘ b)
  · simpa using frobenius A (1 : Matrix (Fin n) (Fin n) K) B

private theorem upper (A B : Matrix (Fin m) (Fin n) K) :
    (A+B).rank ≤ A.rank + B.rank := by
  have inc : range (A+B).mulVecLin ≤ range A.mulVecLin ⊔ range B.mulVecLin := by
    rw [mulVecLin_add]
    rintro _ ⟨x, rfl⟩
    exact mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, ⟨x,rfl⟩, rfl⟩
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  exact (Submodule.finrank_mono inc).trans (le_of_add_le_left
    (finrank_sup_add_finrank_inf_eq _ _).le)

private theorem lower (A B : Matrix (Fin m) (Fin n) K) :
    A.rank ≤ (A+B).rank + B.rank := by
  have same : (-B).rank = B.rank := by
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← toLin'_apply',
      map_neg, range_neg, toLin'_apply']
  simpa only [add_neg_cancel_right, same] using upper (A+B) (-B)

/-- lin.rank.sum.proof, including the rank-one perturbation bound. -/
theorem sumBounds (A B : Matrix (Fin m) (Fin n) K) :
    |(A.rank : ℤ) - B.rank| ≤ (A+B).rank ∧ (A+B).rank ≤ A.rank + B.rank ∧
    (B.rank = 1 → |((A+B).rank : ℤ) - A.rank| ≤ 1) := by
  have u := upper A B
  have l := lower A B
  have r := lower B A
  rw [add_comm B] at r
  simp only [abs_le]
  omega

/-- x.lin.rank.idempotent.solution -/
theorem idempotent (A : Matrix (Fin n) (Fin n) K) :
    n ≤ A.rank + (1-A).rank ∧
    (A^2 = A ↔ A.rank + (1-A).rank = n) ∧
    (A.rank + (1-A).rank = n ↔ range A.mulVecLin ⊓ range (1-A).mulVecLin = ⊥) ∧
    (A^2 = A ↔ A * (1-A) = 0) := by
  have s1 : n ≤ A.rank + (1-A).rank := by simpa using upper A (1-A)
  have factor : A^2 = A ↔ A * (1-A) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero, pow_two, eq_comm]
  have s2 (h : A^2 = A) : A.rank + (1-A).rank = n := by
    have t := (product A (1-A)).2
    rw [factor.mp h, Matrix.rank_zero, add_zero] at t
    exact le_antisymm t s1
  have s3 (h : A.rank + (1-A).rank = n) :
      range A.mulVecLin ⊓ range (1-A).mulVecLin = ⊥ := by
    have full : range A.mulVecLin ⊔ range (1-A).mulVecLin = ⊤ := by
      apply top_unique
      intro v _
      refine mem_sup.mpr ⟨_, ⟨v,rfl⟩, _, ⟨v,rfl⟩, ?_⟩
      rw [← LinearMap.add_apply, ← mulVecLin_add, add_sub_cancel, mulVecLin_one, id_apply]
    have t := finrank_sup_add_finrank_inf_eq (range A.mulVecLin) (range (1-A).mulVecLin)
    rw [full, finrank_top, Module.finrank_pi, Fintype.card_fin, finrank_range_mulVecLin,
      finrank_range_mulVecLin, h] at t
    exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (t.trans (Nat.add_zero n).symm))
  have s4 (h : range A.mulVecLin ⊓ range (1-A).mulVecLin = ⊥) : A^2 = A := by
    apply factor.mpr
    apply Matrix.ext_of_mulVec_single
    intro i
    let v : Fin n → K := Pi.single i (1 : K)
    have t : (A * (1-A)).mulVecLin v ∈ range A.mulVecLin ⊓ range (1-A).mulVecLin := by
      constructor
      · rw [mulVecLin_mul]
        exact ⟨_, rfl⟩
      · rw [show A * (1-A) = (1-A) * A by simp [mul_sub, sub_mul], mulVecLin_mul]
        exact ⟨_, rfl⟩
    rw [h, mem_bot] at t
    rw [zero_mulVec]
    exact t
  exact ⟨s1, ⟨s2, s4 ∘ s3⟩, ⟨s3, s2 ∘ s4⟩, factor⟩

/-- lin.rank.false-ab-ba.witness, including the common image and invertible case. -/
theorem witness (K : Type*) [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := !![1,0;0,0]
    let B : Matrix (Fin 2) (Fin 2) K := !![0,1;0,0]
    let e : Fin 2 → K := ![1,0]
    A*B = B ∧ B*A = 0 ∧ (A*B).rank = 1 ∧ (B*A).rank = 0 ∧
    range A.mulVecLin = K ∙ e ∧ range B.mulVecLin = K ∙ e ∧
    B *ᵥ e = 0 ∧ A *ᵥ e = e ∧ B*B = 0 ∧ B ≠ 0 ∧
    ∀ (d : ℕ) (X Y : Matrix (Fin d) (Fin d) K), IsUnit X ∨ IsUnit Y →
      (X*Y).rank = (Y*X).rank := by
  intro A B e
  have ab : A*B = B := by ext i j; fin_cases i <;> fin_cases j <;> simp [A,B]
  have ba : B*A = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A,B]
  have ha : range A.mulVecLin = K ∙ e := by
    have eq : A.col = ![e,0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [range_mulVecLin, eq]
    simp [span_insert]
  have hb : range B.mulVecLin = K ∙ e := by
    rw [range_mulVecLin]
    have eq : B.col = ![0,e] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [eq]
    simp [span_insert]
  refine ⟨ab,ba,?_,by rw [ba, Matrix.rank_zero],ha,hb,?_,?_,?_,?_,?_⟩
  · rw [ab, ← finrank_range_mulVecLin, hb, finrank_span_singleton]
    intro h
    simpa [e] using congrFun h 0
  · ext i; fin_cases i <;> simp [B,e,mulVec,dotProduct,Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [A,e,mulVec,dotProduct,Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro h
    simpa [B] using congrArg (fun M => M 0 1) h
  · intro d X Y h
    rcases h with h | h
    · have u := (X.isUnit_iff_isUnit_det).mp h
      rw [rank_mul_eq_right_of_isUnit_det X Y u, rank_mul_eq_left_of_isUnit_det X Y u]
    · have u := (Y.isUnit_iff_isUnit_det).mp h
      rw [rank_mul_eq_left_of_isUnit_det Y X u, rank_mul_eq_right_of_isUnit_det Y X u]

end Arche.Lessons.Rank.Products
