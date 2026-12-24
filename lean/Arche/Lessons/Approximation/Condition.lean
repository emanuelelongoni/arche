import Mathlib

namespace Arche.Lessons.Approximation.Condition

open LinearMap Module
open scoped InnerProductSpace
variable {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace K E] [InnerProductSpace K F] [FiniteDimensional K E]
  [FiniteDimensional K F] {n : ℕ}

-- Singular values specified by an ordered orthonormal eigenbasis of the Gram operator.
def SpectrumData (A : E →ₗ[K] F) (s : Fin (n+1) → ℝ) : Prop :=
  Antitone s ∧ (∀ i, 0 < s i) ∧ ∃ v : OrthonormalBasis (Fin (n+1)) K E,
    ∀ i, (adjoint A ∘ₗ A) (v i) = ((s i ^ 2 : ℝ) : K) • v i

noncomputable def ratio (s : Fin (n+1) → ℝ) := s 0 / s (Fin.last n)

variable (A : E →ₗ[K] F)

/-- ana.approx.condition.proof. Full column rank supplies positive ordered singular data. -/
lemma data (hn : finrank K E = n+1) (ha : Function.Injective A) :
    SpectrumData A (fun i : Fin (n+1) => A.singularValues i) := by
  refine ⟨fun _ _ h => A.singularValues_antitone h, fun i =>
    A.injective_iff_forall_lt_finrank_singularValues_pos.mp ha i (hn.symm ▸ i.isLt),
    A.isSymmetric_adjoint_comp_self.eigenvectorBasis hn, fun i => ?_⟩
  rw [A.sq_singularValues_fin hn i]
  exact A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i

variable {s : Fin (n+1) → ℝ}

lemma stretching (hs : SpectrumData A s) :
    (∀ x, s (Fin.last n)*‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ s 0*‖x‖) ∧
    ∀ i, ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = s i := by
  obtain ⟨ord,pos,v,hv⟩ := hs
  have gram (x : E) : ‖A x‖^2 = RCLike.re (inner K x ((adjoint A ∘ₗ A) x)) := by
    rw [comp_apply, adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := K)]
  constructor
  · intro x
    have expand : ‖A x‖^2 = ∑ i, s i ^ 2 * ‖inner K (v i) x‖^2 := by
      rw [gram, ← v.sum_inner_mul_inner x, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← A.isSymmetric_adjoint_comp_self (v i) x, hv, inner_smul_left,
        RCLike.conj_ofReal, mul_left_comm, RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm,
        norm_mul, norm_inner_symm x, ← sq]
    have lo := pos (Fin.last n)
    have hi := pos 0
    constructor
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [expand, mul_pow, ← v.sum_sq_norm_inner_right, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ lo.le (ord (Fin.le_last i)) _) (sq_nonneg _)
    · apply le_of_sq_le_sq _ (by positivity)
      rw [expand, mul_pow, ← v.sum_sq_norm_inner_right, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pos i).le (ord (Fin.zero_le i)) _) (sq_nonneg _)
  · intro i
    refine ⟨v i,v.norm_eq_one i, ?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (pos i).le).mp
    rw [gram,hv,inner_smul_right,RCLike.re_ofReal_mul,← norm_sq_eq_re_inner,
      v.norm_eq_one,one_pow,mul_one]

/-- ana.approx.condition.proof (a). Divide the bounds and attain both at singular vectors. -/
theorem relative (hs : SpectrumData A s) :
    (∀ x y b e, A x = b → b ≠ 0 → A y = b+e →
      ‖y-x‖/‖x‖ ≤ ratio s * (‖e‖/‖b‖)) ∧
    ∃ x y b e, A x = b ∧ b ≠ 0 ∧ A y = b+e ∧ e ≠ 0 ∧
      ‖y-x‖/‖x‖ = ratio s * (‖e‖/‖b‖) := by
  obtain ⟨bounds,att⟩ := stretching A hs
  have l := hs.2.1 (Fin.last n)
  have u := hs.2.1 0
  constructor
  · intro x y b e ax hb ay
    have ub := (bounds x).2
    have lb := (bounds (y-x)).1
    rw [ax] at ub
    rw [map_sub,ay,ax,add_sub_cancel_left] at lb
    have bx := norm_pos_iff.mpr hb
    have xx : 0 < ‖x‖ := norm_pos_iff.mpr (fun hx => hb (by rw [← ax,hx,map_zero]))
    unfold ratio
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ub
      (mul_nonneg l.le (norm_nonneg (y-x))), mul_le_mul_of_nonneg_right lb
      (mul_nonneg u.le xx.le)]
  · obtain ⟨x,hx,ax⟩ := att 0
    obtain ⟨d,hd,ad⟩ := att (Fin.last n)
    refine ⟨x,x+d,A x,A d,rfl,norm_pos_iff.mp (ax.symm ▸ u),map_add _ _ _,
      norm_pos_iff.mp (ad.symm ▸ l),?_⟩
    rw [add_sub_cancel_left,hx,hd,ax,ad]
    unfold ratio
    field_simp

/-- ana.approx.condition.proof (b). The Gram spectra give the two condition numbers. -/
theorem factor (hs : SpectrumData A s) (Q : E →ₗ[K] F) (R : E →ₗ[K] E)
    (qr : A = Q ∘ₗ R) (iso : adjoint Q ∘ₗ Q = LinearMap.id) :
    ∃ r t : Fin (n+1) → ℝ, SpectrumData R r ∧ SpectrumData (adjoint A ∘ₗ A) t ∧
      ratio r = ratio s ∧ ratio t = ratio s ^ 2 := by
  have gram : adjoint A ∘ₗ A = adjoint R ∘ₗ R := by
    rw [qr,adjoint_comp,comp_assoc,← comp_assoc R Q (adjoint Q),iso,id_comp]
  obtain ⟨ord,pos,v,hv⟩ := hs
  refine ⟨s,fun i => s i ^ 2,⟨ord,pos,v,by rwa [← gram]⟩,
    ⟨fun i j h => pow_le_pow_left₀ (pos j).le (ord h) _, fun i => pow_pos (pos i) _,
    v,fun i => ?_⟩,rfl,by simp [ratio,div_pow]⟩
  rw [A.isSymmetric_adjoint_comp_self.adjoint_eq,comp_apply,hv,map_smul,hv,smul_smul,
    ← sq, ← RCLike.ofReal_pow]

end Arche.Lessons.Approximation.Condition
