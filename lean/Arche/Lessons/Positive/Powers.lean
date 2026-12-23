import Mathlib
import Arche.Lessons.CharPoly.Triangular

open Filter Topology Finset Matrix Module.End
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Positive.Powers

/-- lin.positive.neumann.proof, for any finite dimensional complex normed algebra. -/
theorem neumann {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
    (A : R) (ha : ‖A‖ < 1) :
    HasSum (fun k : ℕ => A ^ k) (∑' k : ℕ, A ^ k) ∧
    ∃ u : Rˣ, u.val = 1 - A ∧ u.inv = ∑' k : ℕ, A ^ k := by
  let := FiniteDimensional.completeSpace ℂ R
  have bound : ∀ᶠ k : ℕ in atTop, ‖A ^ k‖ ≤ ‖A‖ ^ k :=
    (eventually_gt_atTop 0).mono fun _ hk => norm_pow_le' A hk
  have sums : Summable (fun k : ℕ => A ^ k) :=
    Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (norm_nonneg A) ha) bound
  have vanish : Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) :=
    squeeze_zero_norm' bound (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) ha)
  have lim := sums.hasSum.tendsto_sum_nat
  have rhs : Tendsto (fun k : ℕ => 1 - A ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : R))).sub vanish
  have left := tendsto_nhds_unique (lim.const_mul (1 - A))
    (rhs.congr (fun k => (mul_neg_geom_sum A k).symm))
  have right := tendsto_nhds_unique (lim.mul_const (1 - A))
    (rhs.congr (fun k => (geom_sum_mul_neg A k).symm))
  exact ⟨sums.hasSum, ⟨⟨_,_,left,right⟩,rfl,rfl⟩⟩

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => Fin n → ℂ

private theorem necessary (A : M) (h : Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0))
    (z : ℂ) (hz : z ∈ spectrum ℂ A) : ‖z‖ < 1 := by
  rw [← Matrix.spectrum_mulVecLin, ← hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv.2
  have lim : Tendsto (fun k : ℕ => (A ^ k *ᵥ v) i / v i) atTop (𝓝 0) := by
    have c : Continuous (fun B : M => (B *ᵥ v) i / v i) := by
      simp only [mulVec, dotProduct]
      fun_prop
    simpa [Function.comp_def] using (c.tendsto 0).comp h
  have powers (k : ℕ) : (A ^ k *ᵥ v) i / v i = z ^ k := by
    have e := hv.pow_apply k
    rw [← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply] at e
    rw [e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
  simp_rw [powers] at lim
  exact (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one).mp lim

private lemma coefficient (z : ℂ) (hz : ‖z‖ < 1) (j : ℕ) :
    Tendsto (fun k : ℕ => (k.choose j : ℂ) * z ^ (k-j)) atTop (𝓝 0) := by
  by_cases zero : z = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with k hk
    simp [zero, zero_pow (Nat.sub_pos_of_lt hk).ne']
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg z) hz).div_const (‖z‖ ^ j)
  rw [zero_div] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop j] with k hk
  rw [norm_mul, Complex.norm_natCast, norm_pow, pow_sub₀ _ (norm_ne_zero_iff.mpr zero) hk,
    ← div_eq_mul_inv, ← mul_div_assoc]
  gcongr
  exact_mod_cast Nat.choose_le_pow k j

private lemma piece (F : Module.End ℂ (V)) (z : ℂ) (hz : ‖z‖ < 1)
    (v : V) (e : ℕ) (he : ((F - z • 1) ^ e) v = 0) :
    Tendsto (fun k : ℕ => (F ^ k) v) atTop (𝓝 0) := by
  let N := F - z • 1
  have comm : Commute N (z • 1) := (Commute.one_right N).smul_right z
  let term (j k : ℕ) := ((k.choose j : ℂ) * z ^ (k-j)) • ((N ^ j) v)
  have binom (k : ℕ) (hk : e ≤ k) : (F ^ k) v = ∑ j ∈ range e, term j k := by
    have expand := comm.add_pow k
    rw [show N + z • 1 = F from sub_add_cancel _ _] at expand
    rw [expand, LinearMap.sum_apply]
    trans ∑ j ∈ range (k+1), term j k
    · refine sum_congr rfl fun j _ => ?_
      rw [mul_apply_eq_comp, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ,
        map_smul, mul_apply_eq_comp, smul_pow, one_pow, LinearMap.smul_apply,
        one_apply_eq_self, map_smul]
      exact (mul_smul _ _ _).symm
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have ej : e ≤ j := le_of_not_gt (mt mem_range.mpr hj)
    have kill : (N ^ j) v = 0 := by
      rw [← Nat.sub_add_cancel ej, pow_add, mul_apply_eq_comp, show (N^e) v = 0 from he, map_zero]
    simp [term, kill]
  have lim := tendsto_finsetSum (f := term) (a := fun _ => (0 : V)) (range e)
    (fun j _ => by simpa [term] using (coefficient z hz j).smul (tendsto_const_nhds (x := (N^j) v)))
  rw [sum_const_zero] at lim
  exact lim.congr' ((eventually_ge_atTop e).mono fun k hk => (binom k hk).symm)

/-- lin.positive.powers-vanish.proof-by-nilpotent-parts -/
theorem nilpotentParts (A : M) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) ↔ ∀ z ∈ spectrum ℂ A, ‖z‖ < 1 := by
  refine ⟨necessary A, fun hs => ?_⟩
  let F : Module.End ℂ (V) := A.mulVecLin
  have allv (v : V) : Tendsto (fun k : ℕ => (F ^ k) v) atTop (𝓝 0) := by
    have mv : v ∈ ⨆ z, F.maxGenEigenspace z := by rw [iSup_maxGenEigenspace_eq_top]; trivial
    refine Submodule.iSup_induction _ (motive := fun x =>
      Tendsto (fun k : ℕ => (F ^ k) x) atTop (𝓝 0)) mv ?_ ?_ ?_
    · intro z x hx
      by_cases h : x = 0
      · simp [h]
      obtain ⟨e,he⟩ := (mem_maxGenEigenspace _ _ _).mp hx
      have ev : F.HasEigenvalue z := by
        apply hasEigenvalue_of_hasGenEigenvalue (k := e)
        intro bot
        have mx : x ∈ F.genEigenspace z e := mem_genEigenspace_nat.mpr he
        rw [bot] at mx
        exact h mx
      have hz := hasEigenvalue_iff_mem_spectrum.mp ev
      rw [show F = A.mulVecLin from rfl, Matrix.spectrum_mulVecLin] at hz
      exact piece F z (hs z hz) x e he
    · simp
    · intro x y hx hy
      simpa using hx.add hy
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [F, ← Matrix.mulVecLin_pow, Matrix.mulVec_single, Matrix.col, ← Matrix.transpose_pow] using
    (tendsto_pi_nhds.mp (allv (Pi.single j 1)) i)

set_option maxHeartbeats 600000 in
private lemma scale (A : M) (hs : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1) :
    ∃ Q : (M)ˣ, ‖(↑Q⁻¹ : M) * A * (Q : M)‖ < 1 := by
  obtain ⟨P,hu,hp⟩ := Arche.Lessons.CharPoly.Triangular.triangular A (IsAlgClosed.splits _)
  let T := (↑P⁻¹ : M) * A * (P : M)
  have diagSmall (i : Fin n) : ‖T i i‖ < 1 := by
    apply hs
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hp, Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp [T])
  let B (r : ℝ) : M := of fun i j => T i j * (r : ℂ) ^ (j.val - i.val)
  have cont : Continuous B := by
    apply continuous_matrix
    intro i j
    simp only [B, of_apply]
    fun_prop
  have atZero : B 0 = diagonal (fun i => T i i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [B]
    rw [diagonal_apply_ne _ h]
    rcases lt_or_gt_of_ne h with a|a
    · simp [B, zero_pow (Nat.sub_pos_of_lt a).ne']
    · simp [B, show T i j = 0 from hu a]
  have small : ‖B 0‖ < 1 := by
    rw [atZero, linfty_opNorm_diagonal, pi_norm_lt_iff zero_lt_one]
    exact diagSmall
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖B r‖ < 1 :=
    (cont.norm.continuousWithinAt : ContinuousWithinAt _ (Set.Ioi (0 : ℝ)) 0).eventually
      (gt_mem_nhds small)
  obtain ⟨r,br,hr⟩ := (ev.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < r from hr))
  let d (i : Fin n) := (r : ℂ) ^ i.val
  have dn (i : Fin n) : d i ≠ 0 := pow_ne_zero _ nz
  let D : (M)ˣ := ⟨diagonal d, diagonal (fun i => (d i)⁻¹),
    by rw [diagonal_mul_diagonal]; simp [dn, diagonal_one],
    by rw [diagonal_mul_diagonal]; simp [dn, diagonal_one]⟩
  have scaled : (↑D⁻¹ : M) * T * (D : M) = B r := by
    ext i j
    change (diagonal (fun i => (d i)⁻¹) * T * diagonal d) i j = _
    rw [mul_diagonal, diagonal_mul]
    by_cases h : j < i
    · simp [B, show T i j = 0 from hu h]
    simp only [B, of_apply, d, pow_sub₀ _ nz (show i.val ≤ j.val from le_of_not_gt h)]
    ring
  refine ⟨P * D, ?_⟩
  rw [← scaled] at br
  simpa only [T, _root_.mul_inv_rev, Units.val_mul, mul_assoc] using br

/-- lin.positive.powers-vanish.proof-by-scaling -/
theorem scaling (A : M) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) ↔ ∀ z ∈ spectrum ℂ A, ‖z‖ < 1 := by
  refine ⟨necessary A, fun hs => ?_⟩
  obtain ⟨Q,hq⟩ := scale A hs
  let B := (↑Q⁻¹ : M) * A * (Q : M)
  have bound : ∀ᶠ k : ℕ in atTop, ‖B ^ k‖ ≤ ‖B‖ ^ k :=
    (eventually_gt_atTop 0).mono fun _ hk => norm_pow_le' B hk
  have lim : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0) :=
    squeeze_zero_norm' bound (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hq)
  have back := (lim.const_mul (Q : M)).mul_const (↑Q⁻¹ : M)
  simpa only [B, Units.conj_pow', ← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right,
    mul_zero, zero_mul] using back

end Arche.Lessons.Positive.Powers
