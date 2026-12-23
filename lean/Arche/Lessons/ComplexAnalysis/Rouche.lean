import Mathlib
import Arche.Lessons.ComplexAnalysis.Argument

open Set Metric Complex Real Filter
open scoped Topology
open Arche.Lessons.ComplexAnalysis.Argument
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Rouche

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

lemma boundary {x y : ℂ} (h : ‖y‖ < ‖x‖) (t : unitInterval) :
    x + (t.val : ℂ)*y ≠ 0 := by
  have le : ‖(t.val : ℂ)*y‖ ≤ ‖y‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  intro he
  rw [eq_neg_of_add_eq_zero_left he, norm_neg] at h
  exact h.not_ge le

lemma whole (n : unitInterval → ℕ) (h : Continuous fun t => (n t : ℂ)) :
    n 0 = n 1 := by
  have cont : Continuous fun t => (n t : ℝ) := by simpa [Function.comp_def] using continuous_re.comp h
  have le (a b : unitInterval) : n b ≤ n a := by
    by_contra! lt
    have gap : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast lt
    obtain ⟨t,e⟩ := intermediate_value_univ a b cont (show (n a : ℝ) + 1/2 ∈
      Icc (n a : ℝ) (n b) from ⟨by linarith, by linarith⟩)
    change (n t : ℝ) = _ at e
    rcases le_or_gt (n t) (n a) with l | l
    · linarith [show (n t : ℝ) ≤ n a by exact_mod_cast l]
    · linarith [show (n a : ℝ) + 1 ≤ n t by exact_mod_cast l]
  exact le_antisymm (le 1 0) (le 0 1)

lemma movingIntegral (hr : 0 ≤ R) (u : unitInterval → ℂ → ℂ)
    (hu : ContinuousOn (Function.uncurry u) (univ ×ˢ sphere c R)) :
    Continuous (fun t => ∮ z in C(c,R), u t z) := by
  have uni := (isCompact_univ.prod (isCompact_sphere c R)).uniformContinuousOn_of_continuous hu
  have slice (t) : ContinuousOn (u t) (sphere c R) :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz => ⟨mem_univ _, hz⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  have lim : TendstoUniformlyOn u (u t) (𝓝 t) (sphere c R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp uni ε hε
    filter_upwards [Metric.ball_mem_nhds t hδ] with w hw
    intro z hz
    exact hd (t,z) ⟨mem_univ _,hz⟩ (w,z) ⟨mem_univ _,hz⟩
      (by simpa [Prod.dist_eq, dist_comm t w, hδ] using mem_ball.mp hw)
  exact lim.tendsto_circleIntegral_of_continuousOn hr (Eventually.of_forall slice)

set_option maxHeartbeats 600000 in
/-- ana.complex.rouche.proof. The argument integral varies continuously along the segment. -/
theorem rouche (hr : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (h : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖) :
    count f (closedBall c R) = count (fun z => f z + g z) (closedBall c R) := by
  let F := fun (t : unitInterval) z => f z + (t.val : ℂ)*g z
  have an (t) : AnalyticOnNhd ℂ (F t) (closedBall c R) :=
    fun z hz => (hf z hz).add (analyticAt_const.mul (hg z hz))
  have ne (t) : ∀ z ∈ sphere c R, F t z ≠ 0 := fun z hz => boundary (h z hz) t
  let D := fun (t : unitInterval) z => deriv f z + (t.val : ℂ)*deriv g z
  have formula (t) : (count (F t) (closedBall c R) : ℂ) =
      1 / (2 * π * I) * ∮ z in C(c,R), D t z / F t z := by
    rw [(argument hr (an t) (ne t)).2]
    congr 1
    apply circleIntegral.integral_congr hr
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have d := (hf z hz').differentiableAt.hasDerivAt.add
      ((hg z hz').differentiableAt.hasDerivAt.const_mul (t.val : ℂ))
    exact congrArg (· / F t z) (show deriv (F t) z = D t z from d.deriv)
  have hc : Continuous (fun t => (count (F t) (closedBall c R) : ℂ)) := by
    simp_rw [formula]
    apply continuous_const.mul
    apply movingIntegral hr (fun t z => D t z / F t z)
    let S : Set (unitInterval × ℂ) := univ ×ˢ sphere c R
    have aux {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (closedBall c R)) :
        ContinuousOn (fun p : unitInterval × ℂ => u p.2) S :=
      hu.continuousOn.comp (f := Prod.snd) continuousOn_snd
        (show MapsTo Prod.snd S (closedBall c R) from fun _ hz => sphere_subset_closedBall hz.2)
    have ct : ContinuousOn (fun p : unitInterval × ℂ => (p.1.val : ℂ)) S :=
      (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
    have cd : ContinuousOn (fun p : unitInterval × ℂ => D p.1 p.2) S :=
      (aux (u := deriv f) (fun z hz => (hf z hz).deriv)).add
        (ct.mul (aux (u := deriv g) (fun z hz => (hg z hz).deriv)))
    have cf : ContinuousOn (fun p : unitInterval × ℂ => F p.1 p.2) S :=
      (aux hf).add (ct.mul (aux hg))
    exact cd.div cf (fun p hp => ne p.1 _ hp.2)
  simpa [F] using whole (fun t => count (F t) (closedBall c R)) hc



def p (z : ℂ) := z^5 + 3*z + 1

lemma sumDisc {r : ℝ} (hr : 0 < r) (u : ℂ → ℂ) (hu : ∀ z, u z = 0 ↔ z = 0) :
    count u (closedBall 0 r) = analyticOrderNatAt u 0 := by
  have e : zeros u (closedBall 0 r) = {0} := by
    ext z
    simp [zeros, hu]
    rintro rfl; simpa using hr.le
  rw [count, e, dite_eq_left (Set.finite_singleton _), Set.Finite.toFinset_singleton, Finset.sum_singleton]

lemma partition (h1 : (zeros p (closedBall 0 1)).Finite)
    (h2 : (zeros p (closedBall 0 2)).Finite)
    (n1 : ∀ z ∈ sphere (0 : ℂ) 1, p z ≠ 0)
    (n2 : ∀ z ∈ sphere (0 : ℂ) 2, p z ≠ 0) :
    count p (ball 0 1) = count p (closedBall 0 1) ∧
    count p {z | 1 < ‖z‖ ∧ ‖z‖ < 2} + count p (closedBall 0 1) =
      count p (closedBall 0 2) := by
  classical
  have e : zeros p (ball 0 1) = zeros p (closedBall 0 1) := by
    ext z
    exact ⟨fun h => ⟨ball_subset_closedBall h.1,h.2⟩, fun h =>
      ⟨lt_of_le_of_ne (mem_closedBall.mp h.1) (fun he => n1 z (mem_sphere.mpr he) h.2),h.2⟩⟩
  have d : zeros p {z | 1 < ‖z‖ ∧ ‖z‖ < 2} =
      zeros p (closedBall 0 2) \ zeros p (closedBall 0 1) := by
    ext z
    simp only [zeros, mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, dist_zero_right]
    have hn : ‖z‖ = 2 → p z ≠ 0 := fun h => n2 z (by simpa using h)
    grind
  unfold count
  rw [e,d,dite_eq_left h1,dite_eq_left h2,dite_eq_left h2.sdiff]
  refine ⟨rfl, ?_⟩
  rw [Set.Finite.toFinset_sdiff h2 h1]
  apply Finset.sum_sdiff
  intro z hz
  simp only [Set.Finite.mem_toFinset, zeros, mem_ofPred_eq] at hz ⊢
  exact ⟨closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hz.1,hz.2⟩

/-- x.ana.complex.zeros-in-discs.solution. Both strict counts and both boundary exclusions. -/
theorem discs : count p (ball 0 1) = 1 ∧ count p {z | 1 < ‖z‖ ∧ ‖z‖ < 2} = 4 ∧
    (∀ z ∈ sphere (0 : ℂ) 1, p z ≠ 0) ∧ (∀ z ∈ sphere (0 : ℂ) 2, p z ≠ 0) ∧
    (∀ z, p z = 0 → ‖z‖ < 2) := by
  have ap {r : ℝ} : AnalyticOnNhd ℂ p (closedBall 0 r) := by
    intro z _; unfold p; fun_prop
  have h1 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖z^5+1‖ < ‖3*z‖ := by
    have e : ‖z‖ = 1 := by simpa using hz
    refine (norm_add_le _ _).trans_lt ?_
    norm_num [norm_pow, norm_mul, e]
  have e1 : (fun z : ℂ => 3*z + (z^5+1)) = p := by ext1; unfold p; ring
  have n1 (z) (hz : z ∈ sphere (0 : ℂ) 1) : p z ≠ 0 := by
    rw [← e1]; simpa using boundary (h1 z hz) 1
  have c1 := rouche (f := fun z => 3*z) (g := fun z => z^5+1) zero_le_one
    (by intro z _; fun_prop) (by intro z _; fun_prop) h1
  rw [e1, sumDisc zero_lt_one _ (by simp)] at c1
  have a1 : analyticOrderNatAt (fun z : ℂ => 3*z) 0 = 1 := by
    change analyticOrderNatAt (fun z : ℂ => 3*id z) 0 = 1
    rw [analyticOrderNatAt_fun_const_mul (analyticAt_id) (by norm_num : (3:ℂ) ≠ 0)]
    simp [analyticOrderNatAt]
  have h2 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 2) : ‖3*z+1‖ < ‖z^5‖ := by
    have e : ‖z‖ = 2 := by simpa using hz
    refine (norm_add_le _ _).trans_lt ?_
    norm_num [norm_pow, norm_mul, e]
  have e2 : (fun z : ℂ => z^5 + (3*z+1)) = p := by ext1; unfold p; ring
  have n2 (z) (hz : z ∈ sphere (0 : ℂ) 2) : p z ≠ 0 := by
    rw [← e2]; simpa using boundary (h2 z hz) 1
  have c2 := rouche (f := fun z => z^5) (g := fun z => 3*z+1) (by norm_num : (0:ℝ) ≤ 2)
    (by intro z _; fun_prop) (by intro z _; fun_prop) h2
  rw [e2, sumDisc (by norm_num) _ (by simp)] at c2
  have a2 : analyticOrderNatAt (fun z : ℂ => z^5) 0 = 5 := by
    change analyticOrderNatAt ((id : ℂ → ℂ)^5) 0 = 5
    simp [analyticOrderNatAt, analyticOrderAt_pow analyticAt_id]
  obtain ⟨i,j⟩ := partition (finiteZeros zero_le_one ap n1) (finiteZeros (by norm_num) ap n2) n1 n2
  refine ⟨by omega, by omega, n1,n2, ?_⟩
  intro z hz
  by_contra! h
  have large := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
  have small := norm_add_le (3*z) 1
  rw [← e2] at hz
  have eq := congrArg norm (eq_neg_of_add_eq_zero_left hz)
  rw [norm_neg] at eq
  norm_num [norm_pow, norm_mul] at small eq
  nlinarith [mul_le_mul_of_nonneg_right large (norm_nonneg z)]


