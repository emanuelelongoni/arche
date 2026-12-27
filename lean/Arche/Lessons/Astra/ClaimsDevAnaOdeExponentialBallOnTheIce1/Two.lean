import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Two
open Matrix NormedSpace Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

lemma roots (A : M) : ∃ a b : ℂ, A.charpoly.roots = {a,b} := by
  apply Multiset.card_eq_two.mp
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),charpoly_natDegree_eq_dim,
    Fintype.card_fin]

lemma cayley (A : M) (a b : ℂ) (h : A.charpoly.roots = {a,b}) :
    (A - a • 1) * (A - b • 1) = 0 := by
  have ch := A.aeval_self_charpoly
  have p : A.charpoly = (X-C a)*(X-C b) := by
    conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
    simp [h]
  rw [p,map_mul,map_sub,map_sub,aeval_X,aeval_C,aeval_C,
    Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at ch
  exact ch

lemma short (N B : M) (h : N*(N*B) = 0) : exp N * B = B + N*B := by
  have series := (exp_series_hasSum_exp' (𝕂 := ℂ) N).mul_right B
  refine series.tsum_eq.symm.trans ?_
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
    rw [smul_mul_assoc,add_comm 2 d,pow_add,pow_two,mul_assoc,mul_assoc,h,mul_zero,smul_zero]

lemma shifted (A B : M) (a t : ℂ) (h : (A-a • 1)*((A-a • 1)*B) = 0) :
    exp (t • A) * B = Complex.exp (a*t) • (B + t • ((A-a • 1)*B)) := by
  have split : t • A = (a*t) • (1 : M) + t • (A-a • 1) := by
    rw [mul_comm a,smul_sub,smul_smul]; abel
  have scal : exp ((a*t) • (1 : M)) = Complex.exp (a*t) • (1 : M) := by
    rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have kill : (t • (A-a • 1))*((t • (A-a • 1))*B) = 0 := by
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,h,smul_zero,smul_zero]
  rw [split,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),scal,
    mul_assoc,short _ _ kill,smul_mul_assoc,one_mul,smul_mul_assoc]

def proj (A : M) (a b : ℂ) := (a-b)⁻¹ • (A-b • 1)

lemma oneCase (A : M) (a t : ℂ) (h : ∀ z ∈ A.charpoly.roots, z = a) :
    exp (t • A) = Complex.exp (a*t) • (1 + t • (A-a • 1)) := by
  obtain ⟨b,c,hbc⟩ := roots A
  have e := cayley A a a (by
    rw [hbc,h b (by simp [hbc]),h c (by simp [hbc])])
  simpa using shifted A 1 a t (by rw [mul_one,e])

lemma projection (A : M) (a b t : ℂ) (h : A.charpoly.roots = {a,b}) :
    exp (t • A)*proj A a b = Complex.exp (a*t) • proj A a b := by
  have e : (A-a • 1)*proj A a b = 0 := by rw [proj,mul_smul_comm,cayley A a b h,smul_zero]
  rw [shifted A _ a t (by rw [e,mul_zero]),e,smul_zero,add_zero]

lemma other (A : M) (a b : ℂ) (ne : a ≠ b) : 1-proj A a b = proj A b a := by
  rw [proj,proj,← neg_sub a b,inv_neg,neg_smul,← smul_neg]
  have e : (1 : M) = (a-b)⁻¹ • ((a-b) • (1 : M)) := (inv_smul_smul₀ (sub_ne_zero.mpr ne) _).symm
  conv_lhs => lhs; rw [e]
  rw [← smul_sub,sub_smul]
  congr 1
  abel

lemma twoCase (A : M) (a b t : ℂ) (ha : a ∈ A.charpoly.roots)
    (hb : b ∈ A.charpoly.roots) (ne : a ≠ b) :
    exp (t • A) = Complex.exp (a*t) • proj A a b + Complex.exp (b*t) • (1-proj A a b) := by
  have h : A.charpoly.roots = {a,b} := by
    obtain ⟨u,v,e⟩ := roots A
    simp [e] at ha hb
    rw [e]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | contradiction | rfl | exact Multiset.pair_comm _ _
  calc
    _ = exp (t • A) * (proj A a b + (1-proj A a b)) := by rw [add_sub_cancel,mul_one]
    _ = _ := by
      rw [mul_add,projection _ _ _ _ h,other A a b ne,
        projection _ _ _ _ (h.trans (Multiset.pair_comm _ _))]

lemma eigen (A : M) (a : ℂ) : Module.End.HasEigenvalue A.mulVecLin a ↔ a ∈ A.charpoly.roots := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin,
    mem_roots A.charpoly_monic.ne_zero]

theorem certificate (A : M) (t : ℂ) :
    (∀ a : ℂ, (∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z = a) →
      exp (t • A) = Complex.exp (a*t) • (1 + t • (A-a • 1))) ∧
    (∀ a b : ℂ, Module.End.HasEigenvalue A.mulVecLin a → Module.End.HasEigenvalue A.mulVecLin b → a ≠ b →
      exp (t • A) = Complex.exp (a*t) • proj A a b + Complex.exp (b*t) • (1-proj A a b)) := by
  simp only [eigen]
  exact ⟨fun a => oneCase A a t,fun a b => twoCase A a b t⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Two
