import Mathlib

/- Local copies of the disc comparison lemmas from ComplexAnalysis/{Residue,Argument,Rouche}.
   Keeping their proofs here allows this folder to compile with Mathlib alone. -/
namespace Arche.Lessons.Conformal.Hurwitz

open Set Filter Metric Complex Real circleIntegral
open scoped Topology
noncomputable section
namespace Residue

variable {c a : ℂ} {R : ℝ} {s : Finset ℂ}

def part (m : ℕ) (b : ℕ → ℂ) (a z : ℂ) :=
  ∑ k ∈ Finset.range (m+1), b k * (z-a) ^ (-(k : ℤ)-1)

lemma termDiff (b : ℂ) (n : ℤ) {z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (fun w => b * (w-a)^n) z :=
  (differentiableAt_const b).mul ((differentiableAt_id.sub_const a).zpow
    (.inl (sub_ne_zero.mpr h)))

lemma partDiff (m : ℕ) (b : ℕ → ℂ) {z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (part m b a) z :=
  DifferentiableAt.fun_sum fun _ _ => termDiff _ _ h

lemma away (ha : a ∈ ball c R) {z : ℂ} (hz : z ∈ sphere c R) : z ≠ a := by
  rintro rfl
  exact (mem_ball.mp ha).ne (mem_sphere.mp hz)

-- Fill each puncture by the value of its analytic remainder minus the other parts.
lemma remainder {f : ℂ → ℂ} {P H : ℂ → ℂ → ℂ}
    (hr : 0 ≤ R) (hs : ∀ a ∈ s, a ∈ ball c R)
    (hf : ∀ z ∈ closedBall c R, z ∉ s → DifferentiableAt ℂ f z)
    (hp : ∀ a ∈ s, ∀ z, z ≠ a → DifferentiableAt ℂ (P a) z)
    (hh : ∀ a ∈ s, DifferentiableAt ℂ (H a) a ∧
      ∀ᶠ z in 𝓝[≠] a, f z = P a z + H a z) :
    (∮ z in C(c,R), f z - ∑ a ∈ s, P a z) = 0 := by
  classical
  let F := fun z => if z ∈ s then H z z - ∑ i ∈ s.erase z, P i z
    else f z - ∑ i ∈ s, P i z
  have off : ∀ z ∈ closedBall c R, z ∉ s → DifferentiableAt ℂ F z := by
    intro z hz h
    apply ((hf z hz h).sub (DifferentiableAt.fun_sum (u := s)
        (A := P) fun i hi => hp i hi z (by rintro rfl; contradiction))).congr_of_eventuallyEq
    filter_upwards [s.finite_toSet.isClosed.isOpen_compl.mem_nhds h] with w hw
    exact ite_eq_right (show w ∉ s from hw)
  have hd : ∀ z ∈ closedBall c R, DifferentiableAt ℂ F z := by
    intro z hz
    by_cases h : z ∈ s
    · have punct : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ F w := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hs z h)),
          nhdsWithin_le_nhds ((s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
            (show z ∉ s.erase z by simp))] with w hn hw he
        exact off w (ball_subset_closedBall hw) fun h' => he (Finset.mem_erase.mpr ⟨hn,h'⟩)
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt punct ?_).differentiableAt
      have d : ContinuousAt (fun w => H z w - ∑ i ∈ s.erase z, P i w) z :=
        (hh z h).1.continuousAt.sub ((DifferentiableAt.fun_sum (𝕜 := ℂ) fun i hi =>
          hp i (Finset.mem_erase.mp hi).2 z (Finset.mem_erase.mp hi).1.symm).continuousAt)
      apply d.congr_of_eventuallyEq
      have e := eventually_nhdsWithin_iff.mp (hh z h).2
      filter_upwards [e, (s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
        (show z ∉ s.erase z by simp)] with w he hw
      by_cases hn : w = z
      · subst w
        simp [F, h]
      specialize he hn
      have hw' : w ∉ s := fun h' => hw (Finset.mem_erase.mpr ⟨hn,h'⟩)
      simp only [F, ite_eq_right hw', he, ← Finset.add_sum_erase s (fun i => P i w) h]
      ring
    · exact off z hz h
  rw [integral_congr (g := F) hr (by
    intro z hz
    exact (ite_eq_right (show z ∉ s from fun h => away (hs z h) hz rfl)).symm)]
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ball_subset_closedBall hz.1))

lemma integratePart (ha : a ∈ ball c R) (m : ℕ) (b : ℕ → ℂ) :
    (∮ z in C(c,R), part m b a z) = 2 * π * I * b 0 := by
  have hr : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.mp ha)).le
  unfold part
  rw [integral_fun_sum (f := fun k z => b k * (z-a)^(-(k : ℤ)-1)) (by
    intro k _
    exact ContinuousOn.circleIntegrable hr fun z hz =>
      (termDiff _ _ (away ha hz)).continuousAt.continuousWithinAt)]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have one := (differentiableOn_const (c := (1 : ℂ))).circleIntegral_sub_inv_smul ha
    simp only [smul_eq_mul, mul_one] at one
    rw [integral_const_mul]
    simp [one]
    ring
  intro k _ hk
  let n : ℤ := -(k : ℤ)-1
  have hn : n ≠ -1 := by unfold n; omega
  rw [integral_const_mul]
  have zero : (∮ z in C(c,R), (z-a)^n) = 0 := by
    apply integral_eq_zero_of_hasDerivWithinAt' (f := fun z => (z-a)^(n+1) / (n+1 : ℂ))
    intro z hz
    rw [abs_of_nonneg hr] at hz
    have dn : (n+1 : ℂ) ≠ 0 := by
      exact_mod_cast (show n+1 ≠ 0 by omega)
    have d := ((hasDerivAt_zpow (n+1) (z-a) (.inl (sub_ne_zero.mpr (away ha hz)))).comp z
      ((hasDerivAt_id z).sub_const a)).div_const (n+1 : ℂ)
    simpa [Function.comp_def, mul_div_cancel_left₀ _ dn] using d.hasDerivWithinAt
  rw [zero, mul_zero]

/-- ana.complex.residue.proof. Index zero denotes the simple term. -/
theorem residue {f : ℂ → ℂ} (hr : 0 ≤ R) (hs : ∀ a ∈ s, a ∈ ball c R)
    (hf : ∀ z ∈ closedBall c R, z ∉ s → DifferentiableAt ℂ f z)
    (m : ℂ → ℕ) (b : ℂ → ℕ → ℂ) (H : ℂ → ℂ → ℂ)
    (hh : ∀ a ∈ s, DifferentiableAt ℂ (H a) a ∧
      ∀ᶠ z in 𝓝[≠] a, f z = part (m a) (b a) a z + H a z) :
    (∮ z in C(c,R), f z) = 2 * π * I * ∑ a ∈ s, b a 0 := by
  let P := fun a => part (m a) (b a) a
  have rest := remainder (P := P) hr hs hf (fun _ _ _ h => partDiff _ _ h) hh
  have hi : ∀ a ∈ s, CircleIntegrable (P a) c R := fun a h =>
    ContinuousOn.circleIntegrable hr fun _ hz =>
      (partDiff _ _ (away (hs a h) hz)).continuousAt.continuousWithinAt
  have fi : CircleIntegrable f c R := ContinuousOn.circleIntegrable hr fun z hz =>
    (hf z (sphere_subset_closedBall hz) (fun h => away (hs z h) hz rfl)).continuousAt.continuousWithinAt
  have si := CircleIntegrable.sum s hi
  rw [show (∑ i ∈ s, P i) = fun z => ∑ i ∈ s, P i z by ext1; simp] at si
  rw [integral_sub fi si, sub_eq_zero, integral_fun_sum hi] at rest
  rw [rest, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a h => integratePart (hs a h) _ _
end Residue
end

open Set Metric Filter Complex Real
open scoped Topology
noncomputable section
namespace Argument

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

def zeros (f : ℂ → ℂ) (K : Set ℂ) := {z ∈ K | f z = 0}

open Classical in
def count (f : ℂ → ℂ) (K : Set ℂ) : ℕ :=
  if h : (zeros f K).Finite then ∑ a ∈ h.toFinset, analyticOrderNatAt f a else 0

lemma finiteZeros (hr : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) : (zeros f (closedBall c R)).Finite := by
  by_contra h
  obtain ⟨a, ha, hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall c R) (fun _ hz => hz.1)
  have he := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall c R).isPreconnected ha
    ((accPt_iff_frequently_nhdsNE.mp hp).mono fun _ hz => hz.2)
  have hw := circleMap_mem_sphere c hr 0
  exact hn _ hw (he (sphere_subset_closedBall hw))

lemma localQuotient {a : ℂ} (ha : AnalyticAt ℂ f a) (ht : analyticOrderAt f a ≠ ⊤) :
    ∃ H : ℂ → ℂ, DifferentiableAt ℂ H a ∧
      ∀ᶠ z in 𝓝[≠] a, deriv f z / f z =
        (analyticOrderNatAt f a : ℂ) * (z-a)⁻¹ + H z := by
  let m := analyticOrderNatAt f a
  obtain ⟨g,hg,hne,he⟩ := (ha.analyticOrderNatAt_eq_iff ht).mp (rfl : analyticOrderNatAt f a = m)
  refine ⟨fun z => deriv g z / g z, hg.deriv.differentiableAt.div hg.differentiableAt hne, ?_⟩
  simp only [smul_eq_mul] at he
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_eventually_nhds.mpr he),
    nhdsWithin_le_nhds hg.eventually_analyticAt,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hne)] with z hz e d ng
  have za := sub_ne_zero.mpr (show z ≠ a from hz)
  have eq : f =ᶠ[𝓝 z] fun w => (w-a)^m * g w := e
  have df := ((((hasDerivAt_id' z).sub_const a).pow m).mul d.differentiableAt.hasDerivAt).congr_of_eventuallyEq eq
  rw [df.deriv, eq.eq_of_nhds]
  change _ = (m : ℂ) * (z-a)⁻¹ + _
  simp only [Pi.pow_apply]
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

/-- ana.complex.argument.proof. The finite zero set and its multiplicity sum. -/
theorem argument (hr : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) :
    (zeros f (closedBall c R)).Finite ∧
    (count f (closedBall c R) : ℂ) = 1 / (2 * π * I) * ∮ z in C(c,R), deriv f z / f z := by
  classical
  have fin := finiteZeros hr hf hn
  refine ⟨fin, ?_⟩
  let s := fin.toFinset
  have mem (a : ℂ) : a ∈ s ↔ a ∈ closedBall c R ∧ f a = 0 := fin.mem_toFinset
  have inside : ∀ a ∈ s, a ∈ ball c R := by
    intro a h
    obtain ⟨ha,e⟩ := (mem a).mp h
    exact lt_of_le_of_ne (mem_closedBall.mp ha) fun he => hn a (mem_sphere.mpr he) e
  have loc : ∀ a ∈ s, ∃ H : ℂ → ℂ, DifferentiableAt ℂ H a ∧
      ∀ᶠ z in 𝓝[≠] a, deriv f z / f z =
        (analyticOrderNatAt f a : ℂ) * (z-a)⁻¹ + H z := by
    intro a h
    have ha := ((mem a).mp h).1
    apply localQuotient (hf a ha)
    intro top
    have eq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall c R).isPreconnected ha (analyticOrderAt_eq_top.mp top)
    have hw := circleMap_mem_sphere c hr 0
    exact hn _ hw (eq (sphere_subset_closedBall hw))
  choose! H hH using loc
  have res := Residue.residue (f := fun z => deriv f z / f z) hr inside (by
    intro z hz h
    exact (hf z hz).deriv.differentiableAt.div (hf z hz).differentiableAt
      (fun e => h ((mem z).mpr ⟨hz,e⟩))) (fun _ => 0)
    (fun a _ => (analyticOrderNatAt f a : ℂ)) H (by simpa [Residue.part] using hH)
  rw [res, count, dite_eq_left fin]
  push_cast
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]
end Argument
end

open Set Metric Complex Real Filter
open scoped Topology
open Argument
noncomputable section
namespace Rouche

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
end Rouche
end

variable {U : Set ℂ} {a : ℂ} {f g : ℂ → ℂ}

lemma compare {r : ℝ} (hr : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall a r))
    (e : AnalyticOnNhd ℂ g (closedBall a r))
    (h : ∀ z ∈ sphere a r, ‖g z - f z‖ < ‖f z‖) :
    count f (closedBall a r) = count g (closedBall a r) := by
  simpa using Rouche.rouche (g := fun z => g z - f z) hr.le d
    (fun z hz => (e z hz).sub (d z hz)) h

lemma smallCircle (o : IsOpen U) (ha : a ∈ U) (d : AnalyticOnNhd ℂ f U)
    (nt : analyticOrderAt f a ≠ ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ closedBall a r ⊆ U ∧
      (∀ z ∈ closedBall a r, z ≠ a → f z ≠ 0) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ sphere a r, μ ≤ ‖f z‖ := by
  have iso := (d a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr nt)
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhdsWithin_iff.mp iso
  obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp o a ha
  obtain ⟨r,hr,hlt⟩ := exists_between (show 0 < min ε (min s t) by positivity)
  simp only [lt_min_iff] at hlt
  have sub := (closedBall_subset_ball hlt.2.2 (x := a)).trans ht'
  have nz : ∀ z ∈ closedBall a r, z ≠ a → f z ≠ 0 :=
    fun _ hz hza => hs' ⟨closedBall_subset_ball hlt.2.1 hz,hza⟩
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere a r).exists_isMinOn
    ⟨_,circleMap_mem_sphere a hr.le 0⟩ (d.continuousOn.norm.mono (sphere_subset_closedBall.trans sub))
  refine ⟨r,hr,hlt.1,sub,nz,‖f w‖,norm_pos_iff.mpr (nz w (sphere_subset_closedBall hw) ?_),
    fun _ hz => hm hz⟩
  exact dist_pos.mp (mem_sphere.mp hw ▸ hr : 0 < dist w a)

lemma single {r : ℝ} (hr : 0 < r) (h : f a = 0)
    (nz : ∀ z ∈ closedBall a r, z ≠ a → f z ≠ 0) :
    count f (closedBall a r) = analyticOrderNatAt f a := by
  have eq : zeros f (closedBall a r) = {a} := by
    ext z
    exact ⟨fun ⟨hz,e⟩ => Classical.byContradiction fun ne => nz z hz ne e,
      fun hz => by rw [show z = a from hz]; exact ⟨mem_closedBall_self hr.le,h⟩⟩
  simp [count,eq]

lemma hasZero {K : Set ℂ} (h : count f K ≠ 0) : ∃ z ∈ K, f z = 0 := by
  by_contra! e
  have eq : zeros f K = ∅ := eq_empty_of_forall_notMem fun z hz => e z hz.1 hz.2
  exact h (by simp [count,eq])

variable {F : ℕ → ℂ → ℂ}

lemma near (o : IsOpen U) (conn : IsConnected U)
    (D : ∀ n, DifferentiableOn ℂ (F n) U) (t : TendstoLocallyUniformlyOn F f atTop U)
    (nf : ¬ EqOn f 0 U) (ha : a ∈ U) (h : f a = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ z ∈ U, dist z a < ε ∧ F n z = 0 := by
  have d := (t.differentiableOn (Eventually.of_forall D) o).analyticOnNhd o
  have nt : analyticOrderAt f a ≠ ⊤ := fun e => nf
    (d.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn.isPreconnected ha
      (analyticOrderAt_eq_top.mp e))
  obtain ⟨r,hr,hle,sub,nz,μ,hμ,b⟩ := smallCircle o ha d nt he
  have un := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall a r)).mp (t.mono sub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp un μ hμ] with n hn
  have eq := compare hr (d.mono sub) (((D n).analyticOnNhd o).mono sub) (by
    intro z hz
    rw [← dist_eq_norm,dist_comm]
    exact (hn z (sphere_subset_closedBall hz)).trans_le (b z hz))
  rw [single hr h nz] at eq
  have pos : count (F n) (closedBall a r) ≠ 0 := by
    rw [← eq]
    intro e
    have := Nat.cast_analyticOrderNatAt nt
    rw [e,Nat.cast_zero] at this
    exact (analyticOrderAt_eq_zero.mp this.symm).elim (fun no => no (d a ha)) (fun ne => ne h)
  obtain ⟨z,hz,ez⟩ := hasZero pos
  exact ⟨z,sub hz, (mem_closedBall.mp hz).trans_lt hle,ez⟩

/-- ana.conformal.hurwitz.proof. Persistence of a zero and the injective limit alternative. -/
theorem hurwitz (o : IsOpen U) (conn : IsConnected U)
    (D : ∀ n, DifferentiableOn ℂ (F n) U)
    (un : ∀ c r, 0 < r → closedBall c r ⊆ U → TendstoUniformlyOn F f atTop (closedBall c r)) :
    (¬ EqOn f 0 U → ∀ a ∈ U, f a = 0 → ∀ ε > 0,
      ∀ᶠ n in atTop, ∃ z ∈ U, dist z a < ε ∧ F n z = 0) ∧
    ((∀ n, InjOn (F n) U) → InjOn f U ∨ ∃ c : ℂ, ∀ z ∈ U, f z = c) := by
  have t : TendstoLocallyUniformlyOn F f atTop U := by
    intro u hu x hx
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr),un x r hr sub u hu⟩
  refine ⟨fun nf _ ha h _ he => near o conn D t nf ha h he, ?_⟩
  intro inj
  by_cases con : ∃ c : ℂ, ∀ z ∈ U, f z = c
  · exact Or.inr con
  left
  intro a ha b hb eq
  by_contra ne
  have ta := t.tendsto_at ha
  have tc : TendstoLocallyUniformlyOn (fun n _ => F n a) (fun _ => f a) atTop U := by
    intro u hu x _
    refine ⟨univ,univ_mem,?_⟩
    filter_upwards [ta.eventually (mem_nhds_left (x := f a) hu)] with n hn
    exact fun _ _ => hn
  have nf : ¬ EqOn (f - fun _ => f a) 0 U :=
    fun e => con ⟨f a,fun _ hz => sub_eq_zero.mp (e hz)⟩
  obtain ⟨n,z,hz,lt,ez⟩ := (near o conn (fun n => (D n).sub (differentiableOn_const (F n a)))
    (t.sub tc) nf hb (sub_eq_zero.mpr eq.symm) (dist_pos.mpr ne)).exists
  have za := inj n hz ha (sub_eq_zero.mp ez)
  exact lt.ne (by rw [za])

end Arche.Lessons.Conformal.Hurwitz
