import Mathlib
import Arche.Lessons.Degree.Degree
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Plane
open Arche.Lessons.Degree.Degree Set Filter Metric Polynomial
open scoped ContDiff Topology

private lemma odd_of_sum (s : Finset ℂ) (f : ℂ → ℝ) (h : ∀ z ∈ s, f z ≠ 0)
    (hs : (∑ z ∈ s, (SignType.sign (f z) : ℤ)) = 1) : Odd s.card := by
  have a : ∀ z ∈ s, (SignType.sign (f z) : ℤ) ≡ 1 [ZMOD 2] := by
    intro z hz
    rcases (h z hz).lt_or_gt with e|e
    · rw [sign_neg e]
      decide
    · rw [sign_pos e]
      decide
  have b := Int.ModEq.sum a
  rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one] at b
  rw [Nat.odd_iff]
  exact_mod_cast b.symm

theorem m3 (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 1))
    (hb : ∀ z, ‖z‖ = 1 → f z = z) (p : ℂ) (hp : ‖p‖ < 1) :
    deg f (ball 0 1) p = 1 ∧ (∃ x ∈ ball 0 1, f x = p) ∧
    (∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → EqOn f g (closedBall 0 1) →
      (∀ x ∈ ball 0 1, f x = p → (fderiv ℝ g x).det ≠ 0) →
      {x ∈ ball 0 1 | f x = p}.Finite ∧ Odd {x ∈ ball 0 1 | f x = p}.ncard) := by
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hf
  have hb' : EqOn f (fun z => z) (frontier (ball 0 1)) := by
    rw [frontier_ball _ one_ne_zero]
    exact fun z hz => hb z (by simpa using hz)
  have h : Good f (ball 0 1) p := ⟨isOpen_ball, isBounded_ball, hf, by
    intro z hz
    rw [hb' hz, frontier_ball _ one_ne_zero] at *
    rintro rfl
    simp_all⟩
  have d := (boundary h continuousOn_id hb').trans
    (identity isOpen_ball isBounded_ball (by simpa using hp))
  refine ⟨d, attained h (by simp [d]), ?_⟩
  intro g hg he hr
  rw [← closure_ball (0 : ℂ) one_ne_zero] at he
  have G : Good g (ball 0 1) p := ⟨h.op, h.bd, hg.continuous.continuousOn,
    fun z hz => by rw [← he (frontier_subset_closure hz)]; exact h.av z hz⟩
  have r := regular hg G fun z hz e => hr z hz ((he (subset_closure hz)).trans e)
  have eq : {x ∈ ball 0 1 | f x = p} = {x ∈ ball 0 1 | g x = p} := by
    ext z
    exact and_congr_right fun hz => by rw [he (subset_closure hz)]
  rw [eq]
  refine ⟨r.1, ?_⟩
  rw [ncard_eq_toFinset_card _ r.1]
  apply odd_of_sum _ (fun z => (fderiv ℝ g z).det)
  · intro z hz
    obtain ⟨hz', ez⟩ := r.1.mem_toFinset.mp hz
    exact hr z hz' ((he (subset_closure hz')).trans ez)
  rw [← finsum_mem_eq_finite_toFinset_sum, ← r.2,
    ← boundary h G.co (he.mono frontier_subset_closure), d]

lemma complex_det (c : ℂ) : LinearMap.det (Algebra.lmul ℝ ℂ c) = ‖c‖ ^ 2 := by
  rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

private lemma pow_degree {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 < R) :
    deg (fun z : ℂ => z ^ n) (ball 0 R) 1 = n := by
  classical
  have hn' : n ≠ 0 := by omega
  have G : Good (fun z : ℂ => z ^ n) (ball 0 R) 1 :=
    ⟨isOpen_ball, isBounded_ball, by fun_prop, by
      intro z hz e
      rw [frontier_ball _ (by linarith : R ≠ 0), mem_sphere, dist_zero_right] at hz
      exact hR.ne ((Complex.norm_eq_one_of_pow_eq_one e hn').symm.trans hz)⟩
  have pos (z : ℂ) (hz : z ^ n = 1) : 0 < (fderiv ℝ (fun w : ℂ => w ^ n) z).det := by
    have nz : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hn'] at hz
    let c := (n : ℂ) * z ^ (n-1)
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hn') (pow_ne_zero _ nz)
    have e : (fderiv ℝ (fun w : ℂ => w ^ n) z).toLinearMap = Algebra.lmul ℝ ℂ c := by
      rw [((hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ).fderiv]
      apply LinearMap.ext
      intro w
      exact mul_comm w c
    change 0 < LinearMap.det (fderiv ℝ (fun w : ℂ => w ^ n) z).toLinearMap
    rw [e, complex_det]
    positivity
  have r := regular (contDiff_id.pow n) G (fun z _ hz => (pos z hz).ne')
  rw [r.2, finsum_mem_eq_finite_toFinset_sum _ r.1]
  have e : r.1.toFinset = nthRootsFinset n (1 : ℂ) := by
    ext z
    rw [r.1.mem_toFinset, mem_nthRootsFinset hn]
    exact ⟨fun h => h.2, fun h => ⟨by simpa [mem_ball, Complex.norm_eq_one_of_pow_eq_one h hn'] using hR, h⟩⟩
  rw [e]
  convert Finset.sum_congr (s₁ := nthRootsFinset n (1 : ℂ)) (g := fun _ => (1 : ℤ))
    rfl (fun z hz => show (SignType.sign (fderiv ℝ (fun w : ℂ => w ^ n) z).det : ℤ) = 1 by
      rw [sign_pos (pos z ((mem_nthRootsFinset hn _).mp hz)), SignType.coe_one]) using 1
  simp [(Complex.isPrimitiveRoot_exp n hn').card_nthRootsFinset]

theorem m5 (P : ℂ[X]) (hm : P.Monic) (hn : 1 ≤ P.natDegree) :
    (∀ᶠ R : ℝ in atTop, deg (fun z => P.eval z) (ball 0 R) 0 = P.natDegree) ∧
    ∀ c : ℂ, LinearMap.det (Algebra.lmul ℝ ℂ c) = ‖c‖ ^ 2 := by
  refine ⟨?_, complex_det⟩
  let n := P.natDegree
  have a := (isEquivalent_cobounded_leading_monomial (P := P)).isLittleO.def
    (by norm_num : (0 : ℝ) < 1/2)
  simp only [Pi.sub_apply, hm.leadingCoeff, one_mul] at a
  let bad := {z : ℂ | ¬ ‖P.eval z - z ^ n‖ ≤ 1/2 * ‖z ^ n‖}
  have bound : Bornology.IsBounded bad := by
    rw [Bornology.isBounded_def]
    exact a.mono fun _ h => not_not.mpr h
  obtain ⟨C, hC⟩ := bound.exists_norm_le
  filter_upwards [eventually_gt_atTop C, eventually_gt_atTop (2 : ℝ)] with R hRC hR
  let H := fun u : ℝ × ℂ => u.2 ^ n + (1 - u.1) • (P.eval u.2 - u.2 ^ n)
  have hc : Continuous H := by
    unfold H
    fun_prop
  have av : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier (ball (0 : ℂ) R), H (t,z) ≠ t • (1 : ℂ) := by
    intro t ht z hz he
    rw [frontier_ball _ (by linarith : R ≠ 0), mem_sphere, dist_zero_right] at hz
    have small : ‖P.eval z - z ^ n‖ ≤ 1/2 * ‖z ^ n‖ := by
      by_contra h
      exact hRC.not_ge (hz ▸ hC z h)
    have big : 2 < ‖z ^ n‖ := by
      rw [norm_pow, hz]
      exact hR.trans_le (le_self_pow₀ (by linarith) (show n ≠ 0 by unfold n; omega))
    have h := norm_sub_le (t • (1 : ℂ)) ((1-t) • (P.eval z - z ^ n))
    have ee : t • (1 : ℂ) - (1-t) • (P.eval z - z ^ n) = z ^ n := by
      rw [← he]
      exact add_sub_cancel_right _ _
    rw [ee, norm_smul, norm_smul, Real.norm_of_nonneg ht.1, norm_one,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at h
    nlinarith [ht.1, ht.2, norm_nonneg (P.eval z - z ^ n)]
  have e := homotopy isOpen_ball isBounded_ball hc.continuousOn
    (p := fun t => t • (1 : ℂ)) (by fun_prop) av 0 (by simp) 1 (by simp)
  simpa [H, n] using e.trans (by simpa [H] using pow_degree hn (show 1 < R by linarith))

end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Plane
