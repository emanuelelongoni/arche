import Arche.Lessons.LinearOde.SplitExponential

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Border

open Arche.Lessons.LinearOde.Exponential Arche.Lessons.LinearOde.SplitExponential

variable {n : ℕ} {A : M n}

def Bounded (A : M n) : Prop :=
  ∀ x : ℝ → V n, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C

def KernelTest (A : M n) : Prop :=
  ∀ μ : ℂ, Eigenvalue A μ → μ.re = 0 →
    let B := A - μ • (1 : M n)
    LinearMap.ker (B.mulVecLin) = LinearMap.ker ((B ^ 2).mulVecLin)

private lemma linearSolution {μ : ℂ} {v w : V n}
    (hv : A *ᵥ v = μ • v + w) (hw : A *ᵥ w = μ • w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (s * μ) • (v + (s : ℂ) • w))
      (A *ᵥ Complex.exp (t * μ) • (v + (t : ℂ) • w)) t := by
  have ds := (hasDerivAt_id' t).ofReal_comp
  have d := (ds.mul_const μ).cexp.smul ((ds.smul_const w).const_add v)
  convert d using 1
  simp only [mulVec_smul, mulVec_add, hv, hw, smul_add, smul_smul, Complex.ofReal_one,
    one_mul, one_smul]
  module

private lemma necessary (h : Bounded A) : KernelTest A := by
  intro μ _ hμ B
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, sq, ← mulVec_mulVec]
  refine ⟨fun e => by rw [e, mulVec_zero], fun e => ?_⟩
  let w := B *ᵥ v
  have hv : A *ᵥ v = μ • v + w := by
    simp only [w, B, sub_mulVec, smul_mulVec, one_mulVec]
    abel
  change B *ᵥ w = 0 at e
  have hw : A *ᵥ w = μ • w := by
    simpa [B, sub_mulVec, smul_mulVec, sub_eq_zero] using e
  obtain ⟨C, hC⟩ := h _ (linearSolution hv hw)
  change w = 0
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  let t := (|C| + ‖v‖ + 1) / ‖w‖
  have ht : 0 ≤ t := by unfold t; positivity
  have b := hC t ht
  rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hμ, mul_zero, Real.exp_zero,
    one_mul] at b
  have q := norm_sub_le (v + (t : ℂ) • w) v
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
    show t * ‖w‖ = _ from div_mul_cancel₀ (|C| + ‖v‖ + 1) pos.ne'] at q
  linarith [le_abs_self C]

private lemma vanishes {D N : M n} {μ : ℂ} (sum : A = D + N) (comm : Commute D N)
    (test : KernelTest A) (ev : Eigenvalue A μ) (hμ : μ.re = 0)
    (k : ℕ) (v : V n) (dv : D *ᵥ v = μ • v) (kill : N ^ k *ᵥ v = 0) :
    N *ᵥ v = 0 := by
  induction k generalizing v with
  | zero =>
    have : v = 0 := by simpa using kill
    rw [this, mulVec_zero]
  | succ k ih =>
    have dw : D *ᵥ N *ᵥ v = μ • N *ᵥ v := by
      rw [mulVec_mulVec, comm.eq, ← mulVec_mulVec, dv, mulVec_smul]
    rw [pow_succ, ← mulVec_mulVec] at kill
    have nw := ih _ dw kill
    let B := A - μ • (1 : M n)
    have e (x : V n) (hx : D *ᵥ x = μ • x) : B *ᵥ x = N *ᵥ x := by
      simp only [B, sum, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, hx]
      abel
    have eq : LinearMap.ker B.mulVecLin = LinearMap.ker (B ^ 2).mulVecLin := test μ ev hμ
    have mem : v ∈ LinearMap.ker B.mulVecLin := by
      rw [eq, LinearMap.mem_ker, mulVecLin_apply, sq, ← mulVec_mulVec, e _ dv, e _ dw, nw]
    rwa [LinearMap.mem_ker, mulVecLin_apply, e _ dv] at mem

private lemma component {S : (M n)ˣ} {d : Fin n → ℂ} {N : M n} (h : Split A S d N)
    (test : KernelTest A) (i : Fin n) (rate : (d i).re ≤ 0) (c : ℂ) :
    let v := S.val *ᵥ Pi.single i c
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) *ᵥ v‖ ≤ C := by
  intro v
  have diag (u : Fin n → ℂ) :
      (S.val * diagonal u * S.inv) *ᵥ v = u i • v := by
    have back : S.inv *ᵥ v = Pi.single i c := by
      simp only [v, mulVec_mulVec, S.inv_val, one_mulVec]
    rw [← mulVec_mulVec, back, ← mulVec_mulVec, diagonal_mulVec_single]
    unfold v
    rw [← mulVec_smul, ← Pi.single_smul, smul_eq_mul]
  rcases rate.eq_or_lt with hz | hn
  · obtain ⟨k, nk⟩ := h.nil
    have nv := vanishes h.sum h.comm test (h.eigenvalue i) hz k v (diag d)
      (by rw [nk, zero_mulVec])
    have av : A *ᵥ v = d i • v + 0 := by rw [h.sum, add_mulVec, diag, nv]
    have sol := linearSolution av (by simp)
    have eq := (initialValue A 0 v).2.2 _ (by simp) sol
    refine ⟨‖v‖, fun t _ => ?_⟩
    have et := congrFun eq t
    simp only [smul_zero, add_zero, sub_zero] at et
    rw [← et, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hz]
    simp
  · obtain ⟨C, _, hC⟩ := nilpotent_bounded h.nil (neg_pos.mpr hn)
    refine ⟨C * ‖v‖, fun t ht => ?_⟩
    rw [h.exp_eq, ((h.comm.smul_left t).smul_right t).exp_left.exp_right.eq,
      ← mulVec_mulVec, exp_diagonalisable, diag, mulVec_smul, norm_smul,
      Complex.norm_exp, Complex.re_ofReal_mul]
    calc
      _ ≤ Real.exp (t * (d i).re) * (‖exp (t • N)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec _ _) (Real.exp_pos _).le
      _ ≤ C * ‖v‖ := by
        rw [← mul_assoc, show t * (d i).re = -(-(d i).re * t) by ring]
        exact mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)

theorem certificate (A : M n) (rates : ∀ μ, Eigenvalue A μ → μ.re ≤ 0) :
    Bounded A ↔ KernelTest A := by
  refine ⟨necessary, fun test x dx => ?_⟩
  obtain ⟨S, d, N, h⟩ := exists_split A
  let y := S.inv *ᵥ x 0
  let v := fun i => S.val *ᵥ Pi.single i (y i)
  have decomp : x 0 = ∑ i, v i := by
    have e : ∑ i, Pi.single i (y i) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    unfold v
    rw [← mulVec_sum, e]
    simp only [y, mulVec_mulVec, S.val_inv, one_mulVec]
  have eq : x = fun t => exp (t • A) *ᵥ x 0 := by
    simpa using (initialValue A 0 (x 0)).2.2 x rfl dx
  choose C hC using fun i => component h test i (rates _ (h.eigenvalue i)) (y i)
  refine ⟨∑ i, C i, fun t ht => ?_⟩
  rw [congrFun eq t, decomp, mulVec_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i t ht)

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Border
