import Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Impulse

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Stability
open Set Filter Topology MeasureTheory Polynomial
open Arche.Lessons.LinearOde.ConstantCoefficients Shared Impulse
noncomputable section

variable {P : Polynomial ℂ} {k : smooth} {g : Signal}

def Bounded (f : Signal) := ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, ‖f t‖ ≤ M

lemma moderate_of_bound (hc : ContinuousOn g (Ici 0)) (hg : Bounded g) {a : ℝ} (ha : 0 ≤ a) :
    Moderate a g := by
  obtain ⟨M,hM,e⟩ := hg
  refine ⟨ha,hc.mono Ioi_subset_Ici_self,
    ((hc.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    M,hM,?_⟩
  intro t ht
  have ht' := zero_le_one.trans ht
  exact (e t ht').trans (le_mul_of_one_le_right hM (Real.one_le_exp (mul_nonneg ha ht')))

lemma stable (hk : Kernel P k) (hl : ∀ z : ℂ, P.IsRoot z → z.re < 0) (hg : Bounded g) :
    Bounded (conv k.val g) := by
  obtain ⟨b,hb,h⟩ := betweenRoots hk hl
  obtain ⟨C,hC,e⟩ := growth hk h 0
  rw [pow_zero] at e
  obtain ⟨M,hM,r⟩ := hg
  let F := fun x : ℝ => C * Real.exp (b*x) * M
  have hi : IntegrableOn F (Ioi 0) := ((integrableOn_exp_mul_Ioi hb 0).const_mul C).mul_const M
  have hF (x : ℝ) : 0 ≤ F x := by unfold F; positivity
  refine ⟨∫ s in Ioi 0, F s, integral_nonneg hF, fun t ht => ?_⟩
  rw [conv, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  calc
    _ ≤ ∫ s in (0:ℝ)..t, F (t-s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs => ?_)
        ((by unfold F; fun_prop : Continuous fun s => F (t-s)).intervalIntegrable _ _)
      rw [norm_mul]
      exact mul_le_mul (e _ (sub_nonneg.mpr hs.2)) (r s hs.1.le) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [intervalIntegral.integral_comp_sub_left F,sub_self,sub_zero,intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hi (.of_forall hF) (Eventually.of_forall fun _ => fun h => h.1)

lemma lap_bound {M : ℝ} (h : ∀ t ≥ 0, ‖g t‖ ≤ M) {p : ℂ} (hp : 0 < p.re) :
    p.re * ‖lap g p‖ ≤ M := by
  have hn := neg_neg_of_pos hp
  rw [mul_comm, ← le_div_iff₀ hp]
  unfold lap
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hn 0).mul_const M) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,norm_weight]
    exact mul_le_mul_of_nonneg_left (h t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
  · rw [integral_mul_const, integral_exp_mul_Ioi hn]
    simp
    ring

def wave (w : ℂ) (t : ℝ) := Complex.exp (w*t)

lemma wave_lap {w p : ℂ} (hw : w.re = 0) (hp : 0 < p.re) : (p-w) * lap (wave w) p = 1 := by
  have hn : (-p+w).re < 0 := by simp [hw,hp]
  have hne : -p+w ≠ 0 := fun e => by simp [e] at hn
  unfold lap Shared.weight wave
  simp_rw [← Complex.exp_add, ← add_mul]
  rw [integral_exp_mul_complex_Ioi hn,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  field_simp
  ring

lemma continuation (hk : Kernel P k) {z w : ℂ} (hz : P.IsRoot z) (hw : w.re = 0)
    (hx : Bounded (conv k.val (wave w))) {p : ℂ} (hp : 0 < p.re) :
    P.eval p * ((p-w) * lap (conv k.val (wave w)) p) = 1 := by
  classical
  let x := conv k.val (wave w)
  have cw : ContinuousOn (wave w) (Ici 0) := by unfold wave; fun_prop
  have cx : ContinuousOn x (Ici 0) :=
    fun t ht => (Impulse.derivative k cw t ht).continuousWithinAt
  have mx := moderate_of_bound cx hx (le_refl 0)
  let F := fun q : ℂ => P.eval q * ((q-w) * lap x q)
  have df : DifferentiableOn ℂ F {q : ℂ | 0 < q.re} := by
    intro q hq
    exact ((P.differentiableAt (x := q)).mul
      (((differentiableAt_id (x := q)).sub_const w).mul (Rules.holo mx (p := q) hq))).differentiableWithinAt
  have hm (u) : u ∈ P.roots.toFinset ↔ P.IsRoot u := by
    rw [Multiset.mem_toFinset,mem_roots hk.monic.ne_zero]
  obtain ⟨y,_,maximal⟩ := Finset.exists_max_image P.roots.toFinset Complex.re ⟨z,(hm _).mpr hz⟩
  let b := max y.re 0 + 1
  have hb : 0 ≤ b := by unfold b; positivity
  have bl (u : ℂ) (hu : P.IsRoot u) : u.re < b :=
    (maximal u ((hm u).mpr hu)).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
  obtain ⟨C,hC,e⟩ := growth hk bl 0
  rw [pow_zero] at e
  have mk : Moderate b k.val :=
    ⟨hb,(diff k).continuous.continuousOn,
      (diff k).continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      C,hC,fun t ht => e t (zero_le_one.trans ht)⟩
  have mw : Moderate b (wave w) := moderate_of_bound cw
    ⟨1,zero_le_one,fun t _ => by simp [wave,Complex.norm_exp,hw]⟩ hb
  have hs : b < ((↑(b+1) : ℂ)).re := by simp
  refine (df.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := 1)) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := ↑(b+1)) (hb.trans_lt hs) ?_ hp
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with q hq
  change b < q.re at hq
  unfold F x
  rw [(Rules.product mk mw hq).2,mul_left_comm (q-w), ← mul_assoc,
    (priceIdentity hk (fun u hu => (bl u hu).trans hq)).2, wave_lap hw (hb.trans_lt hq),one_mul]

-- Approach the root along its horizontal ray. The factors ‖p-w‖ and Re p
-- agree along this ray, so even a root on the boundary yields a contradiction.
theorem unstable (hk : Kernel P k) {z : ℂ} (hz : P.IsRoot z) (hr : 0 ≤ z.re) :
    ¬ Bounded (conv k.val (wave ⟨0,z.im⟩)) := by
  let w : ℂ := ⟨0,z.im⟩
  intro hx
  obtain ⟨M,hM,bound⟩ := hx
  have cont : Continuous (fun r : ℝ => ‖P.eval (z+r)‖ * M) := by fun_prop
  have lim : 1 ≤ ‖P.eval (z+↑(0:ℝ))‖ * M := by
    apply ge_of_tendsto (cont.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with r hr'
    let p := z + (r:ℂ)
    have hp : 0 < p.re := by simpa [p] using add_pos_of_nonneg_of_pos hr (mem_Ioi.mp hr')
    have he : p - w = (p.re:ℂ) := by apply Complex.ext <;> simp [p,w]
    have eq := congrArg norm (continuation hk hz (w := w) rfl ⟨M,hM,bound⟩ hp)
    rw [norm_mul,norm_mul,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_one] at eq
    exact eq.symm.trans_le (mul_le_mul_of_nonneg_left (lap_bound bound hp) (norm_nonneg _))
  norm_num [show P.eval z = 0 from hz] at lim

theorem stability (hk : Kernel P k) :
    (∀ g : Signal, ContinuousOn g (Ici 0) → Bounded g → ∃ x, Answer P g x ∧ Bounded x) ↔
      ∀ z : ℂ, P.IsRoot z → z.re < 0 := by
  constructor
  · intro h z hz
    by_contra! hr
    let w : ℂ := ⟨0,z.im⟩
    have cw : ContinuousOn (wave w) (Ici 0) := by unfold wave; fun_prop
    obtain ⟨x,hx,M,hM,e⟩ := h (wave w) cw ⟨1,zero_le_one, fun t _ => by simp [wave,w,Complex.norm_exp]⟩
    refine unstable hk hz hr ⟨M,hM,fun t ht => ?_⟩
    exact ((response hk cw).2 x hx ht ▸ e t ht : ‖conv k.val (wave w) t‖ ≤ M)
  · exact fun hl g hc hg => ⟨_,(response hk hc).1,stable hk hl hg⟩

theorem impulse (h : Kernel P k) :
    (∀ g : Signal, ContinuousOn g (Ici 0) →
      Answer P g (conv k.val g) ∧ ∀ x, Answer P g x → EqOn x (conv k.val g) (Ici 0)) ∧
    (∀ g : ℝ → ℝ → ℝ, Pulse g → ∀ x : ℝ → Signal,
      (∀ e > 0, Answer P (fun s => g e s) (x e)) →
      ∀ δ T : ℝ, 0 < δ → δ < T → TendstoUniformlyOn x k.val (𝓝[>] 0) (Icc δ T)) ∧
    (∀ p : ℂ, (∀ z : ℂ, P.IsRoot z → z.re < p.re) →
      IntegrableOn (fun t => Shared.weight p t * k.val t) (Ioi 0) ∧ lap k.val p = 1 / P.eval p) ∧
    ((∀ g : Signal, ContinuousOn g (Ici 0) → Bounded g → ∃ x, Answer P g x ∧ Bounded x) ↔
      ∀ z : ℂ, P.IsRoot z → z.re < 0) := by
  obtain ⟨a,b,c⟩ := firstThree h
  exact ⟨a,b,c,stability h⟩

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Stability
