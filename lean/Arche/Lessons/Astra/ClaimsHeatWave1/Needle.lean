import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Needle
open MeasureTheory Set Real Filter Topology
noncomputable section

open InnerProductSpace Metric
open scoped ComplexConjugate

lemma strict {x : ℂ} {v : ℂ → ℝ} {ε : ℝ} (he : 0 < ε)
    (h : HarmonicAt v x) (hm : ∀ᶠ z in 𝓝 x, v z + ε*‖z‖^2 ≤ v x + ε*‖x‖^2) :
    False := by
  let g := fun z : ℂ => (conj x * z).re
  have hg : HarmonicAt g x := (show AnalyticAt ℂ (fun z => conj x * z) x by
    fun_prop).harmonicAt_re
  let f := fun z => v z + (2*ε)*g z
  have hf : HarmonicAt f x := h.add (hg.const_smul (c := 2*ε))
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (hf.eventually.and hm)
  have hc : HarmonicOnNhd f (closedBall x |r|) := by
    rw [abs_of_pos hr]; exact fun z hz => (sub hz).1
  have bound : circleAverage f x r ≤ f x - ε*r^2 := by
    apply circleAverage_mono_on_of_le_circle
      (hc.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
    intro z hz
    rw [abs_of_pos hr] at hz
    have mx := (sub (sphere_subset_closedBall hz)).2
    have eq := congrArg (fun a : ℝ => a^2) (mem_sphere.mp hz)
    rw [dist_eq_norm] at eq
    have id : ‖z-x‖^2 = ‖z‖^2 + ‖x‖^2 - 2*g z := by
      simp [g, Complex.sq_norm, Complex.normSq_apply]
      ring
    have gx : g x = ‖x‖^2 := by simp [g,Complex.sq_norm,Complex.normSq_apply]
    unfold f
    rw [gx]
    nlinarith [congrArg (fun a : ℝ => ε*a) (id.symm.trans eq)]
  rw [hc.circleAverage_eq] at bound
  nlinarith [mul_pos he (sq_pos_of_pos hr)]

variable {U : Set ℂ} {P : Finset ℂ} {v : ℂ → ℝ}

def prod (P : Finset ℂ) (z : ℂ) := ∏ p ∈ P, (z-p)

lemma off (z : ℂ) : prod P z ≠ 0 ↔ z ∉ P := by
  simp [prod,Finset.prod_eq_zero_iff, sub_eq_zero]

set_option maxHeartbeats 800000 in
lemma upper (op : IsOpen U) (bd : Bornology.IsBounded U)
    (co : ContinuousOn v (closure U \ (P : Set ℂ)))
    (bound : ∃ B, ∀ z ∈ closure U \ (P : Set ℂ), |v z| ≤ B)
    (harm : HarmonicOnNhd v U) (edge : ∀ z ∈ frontier U \ (P : Set ℂ), v z = 0)
    (x : ℂ) (hx : x ∈ closure U \ (P : Set ℂ)) : v x ≤ 0 := by
  obtain ⟨B,hB⟩ := bound
  have cp : Continuous (prod P) := by unfold prod; fun_prop
  have compact := bd.isCompact_closure
  obtain ⟨K,hK⟩ := compact.bddAbove_image
    (show ContinuousOn (fun z => ‖prod P z‖ + ‖z‖^2) (closure U) by fun_prop)
  have k (z) (hz : z ∈ closure U) : ‖prod P z‖ + ‖z‖^2 ≤ K := hK ⟨z,hz,rfl⟩
  let L := fun z => log ‖prod P z‖
  have aux (ε : ℝ) (he : 0 < ε) : v x + ε*L x + ε*‖x‖^2 ≤ ε*K := by
    let f := fun z => v z + ε*L z + ε*‖z‖^2
    let a := exp (-B/ε)
    let S := closure U ∩ {z | a ≤ ‖prod P z‖}
    have ssub : S ⊆ closure U \ (P : Set ℂ) := by
      intro z hz
      exact ⟨hz.1, (off z).mp (norm_pos_iff.mp ((exp_pos _).trans_le hz.2))⟩
    have large (z) (hz : z ∈ closure U \ (P : Set ℂ)) (h : ε*K < f z) :
        a < ‖prod P z‖ := by
      unfold a
      rw [← lt_log_iff_exp_lt (norm_pos_iff.mpr ((off z).mpr hz.2)),
        div_lt_iff₀ he]
      have b := (abs_le.mp (hB z hz)).2
      have t := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
        (norm_nonneg (prod P z))).trans (k z hz.1)) he.le
      unfold f L at h
      linarith
    by_contra! bad
    have bx : ε*K < f x := bad
    have cs : IsCompact S := compact.inter_right (isClosed_le continuous_const cp.norm)
    have cl : ContinuousOn L S := cp.norm.continuousOn.log fun z hz =>
      norm_ne_zero_iff.mpr ((off z).mpr (ssub hz).2)
    have cf : ContinuousOn f S :=
      ((co.mono ssub).add (continuousOn_const.mul cl)).add (show ContinuousOn (fun y : ℂ => ε*‖y‖^2) S by fun_prop)
    obtain ⟨z,hz,mx⟩ := cs.exists_isMaxOn ⟨x,hx.1,(large x hx bx).le⟩ cf
    have bz := bx.trans_le (mx (show x ∈ S from ⟨hx.1,(large x hx bx).le⟩))
    have zu : z ∈ U := by
      by_contra notin
      have ze := edge z ⟨⟨hz.1,by rwa [op.interior_eq]⟩,(ssub hz).2⟩
      have el := log_le_sub_one_of_pos (norm_pos_iff.mpr ((off z).mpr (ssub hz).2))
      unfold f L at bz
      rw [ze] at bz
      linarith [mul_le_mul_of_nonneg_left (k z hz.1) he.le,mul_le_mul_of_nonneg_left el he.le]
    have an : AnalyticAt ℂ (prod P) z := by unfold prod; fun_prop
    have hl : HarmonicAt L z := an.harmonicAt_log_norm ((off z).mpr (ssub hz).2)
    apply strict he ((harm z zu).add (hl.const_smul (c := ε)))
    filter_upwards [op.mem_nhds zu,cp.norm.continuousAt.eventually
      (lt_mem_nhds (large z (ssub hz) bz))] with y hy hy'
    exact mx (show y ∈ S from ⟨subset_closure hy,le_of_lt hy'⟩)
  have lim : Tendsto (fun ε : ℝ => v x + ε*L x + ε*‖x‖^2 - ε*K) (𝓝[>] 0) (𝓝 (v x)) := by
    have c : Continuous (fun ε : ℝ => v x + ε*L x + ε*‖x‖^2 - ε*K) := by fun_prop
    simpa [ContinuousWithinAt] using c.continuousWithinAt (x := 0) (s := Ioi 0)
  exact le_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε h => sub_nonpos.mpr (aux ε h))

theorem certificate (op : IsOpen U) (bd : Bornology.IsBounded U) (_sub : ↑P ⊆ frontier U)
    (co : ContinuousOn v (closure U \ (P : Set ℂ)))
    (bound : ∃ B, ∀ z ∈ closure U \ (P : Set ℂ), |v z| ≤ B)
    (harm : HarmonicOnNhd v U) (edge : ∀ z ∈ frontier U \ (P : Set ℂ), v z = 0) :
    ∀ x ∈ closure U \ (P : Set ℂ), v x = 0 := by
  intro x hx
  refine le_antisymm (upper op bd co bound harm edge x hx) (neg_nonpos.mp ?_)
  apply upper op bd co.neg _ (fun z hz => (harm z hz).neg) _ x hx
  · simpa using bound
  · intro z hz
    simp [edge z hz]

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Needle
