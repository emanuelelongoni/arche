import Mathlib
import Arche.Lessons.ModularForms.FourSquaresEisenstein
import Arche.Lessons.ComplexAnalysis.OpenMapping

open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries
open scoped Real MatrixGroups
namespace Arche.Lessons.ModularForms.FourSquaresQuotient
open HalfPlane (HP)
open FourSquaresTheta (θ r4 up)
open FourSquaresEisenstein Filter Topology
noncomputable section

/-! The quotient. -/

/-- The quotient of the two functions. -/
def Q (z : ℂ) : ℂ := E z / θ z^4

lemma F_holo : DifferentiableOn ℂ F HP := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable

lemma E_holo : DifferentiableOn ℂ E HP := by
  have h1 : DifferentiableOn ℂ (fun z => F (2*z)) HP :=
    F_holo.comp (by fun_prop) fun z hz => by simpa [HP] using hz
  have h2 : DifferentiableOn ℂ (fun z => F (z/2)) HP :=
    F_holo.comp (by fun_prop) fun z hz => by simpa [HP] using hz
  exact ((h1.const_mul 4).sub h2).div_const 3

lemma Q_holo : DifferentiableOn ℂ Q HP :=
  E_holo.div (FourSquaresTheta.θ_holo.pow 4) fun _ hz => pow_ne_zero 4 (FourSquaresTheta.θ_ne hz)

lemma Q_two {z : ℂ} (hz : 0 < z.im) : Q (z+2) = Q z := by
  rw [Q, (transforms z hz).1, FourSquaresTheta.θ_two, Q]

lemma Q_inv {z : ℂ} (hz : 0 < z.im) : Q (-1/z) = Q z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [Q, (transforms z hz).2, FourSquaresTheta.θ_inv4 hz, Q,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (pow_ne_zero 2 hn))]

/-- Both functions begin with `1`. -/
lemma Q_limit : Tendsto Q up (𝓝 1) := by
  have t1 := F_limit.comp (up_scale (f := fun z => 2*z) (c := 2) (d := 0) (by norm_num)
    (fun z => by simp))
  have t2 := F_limit.comp (up_scale (f := fun z => z/2) (c := 1/2) (d := 0) (by norm_num)
    (fun z => by simp; ring))
  have t := (((t1.const_mul 4).sub t2).div_const 3).div (FourSquaresTheta.θ_limit.pow 4)
    (by norm_num)
  norm_num at t
  exact t

/-- nt.modforms.four-squares.proof, step 3: the quotient near the point `1`. -/
theorem Q_near : Tendsto (fun z => Q (1-1/z)) up (𝓝 1) := by
  have t := (difference.div_const (-3)).div (FourSquaresTheta.odd_limit.pow 4) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [up_pos] with z hz
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hp := Complex.exp_ne_zero (π*I*z)
  have c : E (1-1/z) = z^2 * (F (z/2) - F ((z-1)/2)) / 3 := by
    rw [← cusp z hz]; ring
  have th := FourSquaresTheta.θ_near hz
  rw [Q, c, th]
  simp only [Pi.div_apply]
  generalize (∑' m : ℤ, cexp (π*I*z*((m:ℂ)^2+m)))^4 = s
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

/-! Reduction by the two maps, as in the certified proof on the generators. -/

def G2 : Subgroup SL(2, ℤ) := Subgroup.closure {S, T^2}

lemma Q_smul (g : SL(2, ℤ)) (hg : g ∈ G2) : ∀ z : ℍ, Q ((g • z : ℍ) : ℂ) = Q z := by
  have s (z : ℍ) : Q ((S • z : ℍ) : ℂ) = Q z := by
    rw [← Q_inv z.im_pos, modular_S_smul]
    congr 1
    simp [neg_div, inv_neg]
  have t (z : ℍ) : Q ((T^2 • z : ℍ) : ℂ) = Q z := by
    rw [← Q_two z.im_pos, pow_two, mul_smul, modular_T_smul, modular_T_smul]
    congr 1
    simp only [coe_vadd]
    push_cast
    ring
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl|rfl; exacts [s, t]
  | one => simp
  | mul x y _ _ hx hy => intro z; rw [mul_smul, hx, hy]
  | inv x _ hx => intro z; rw [← hx, smul_inv_smul]

/-- nt.modforms.four-squares.proof, step 4: every point can be moved into the region
`|Re z| ≤ 1`, `|z| ≥ 1`. -/
lemma reduce (z : ℍ) : ∃ g ∈ G2, |(g • z).re| ≤ 1 ∧ 1 ≤ normSq (g • z : ℍ) := by
  have sm : S ∈ G2 := Subgroup.subset_closure (by simp)
  have tm : T^2 ∈ G2 := Subgroup.subset_closure (by simp)
  let rows : Set (Fin 2 → ℤ) := {p | ∃ g ∈ G2, g 1 = p}
  obtain ⟨p, ⟨g,hg,rfl⟩, h⟩ := Filter.Tendsto.exists_within_forall_le
    (s := rows) ⟨_, 1, G2.one_mem, rfl⟩ (tendsto_normSq_coprime_pair z)
  have hmax : ∀ a ∈ G2, (a • z).im ≤ (g • z).im := by
    intro a ha
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.im_smul_eq_div_normSq]
    refine div_le_div_of_nonneg_left z.im_pos.le (normSq_denom_pos g z.im_ne_zero) ?_
    simpa [denom_apply] using! h (a 1) ⟨a, ha, rfl⟩
  let n := -round ((g • z).re/2)
  let b := (T^2)^n * g
  have hb : b ∈ G2 := G2.mul_mem (G2.zpow_mem tm _) hg
  have tp : (T^2)^n = T^(2*n) := by rw [zpow_mul]; rfl
  refine ⟨b,hb,?_,?_⟩
  · have := abs_sub_round ((g • z).re/2)
    simp only [b, tp]
    rw [mul_smul, re_T_zpow_smul]
    simp only [n]
    rw [abs_le] at this ⊢
    push_cast
    constructor <;> linarith [this.1, this.2]
  · by_contra! hsmall
    have hu := hmax (S*b) (G2.mul_mem sm hb)
    rw [mul_smul] at hu
    have he : (b • z).im = (g • z).im := by simp only [b, tp]; rw [mul_smul, im_T_zpow_smul]
    exact (im_lt_im_S_smul hsmall).not_ge (hu.trans_eq he.symm)

/-- Near `1` and between the two sides of the region the quotient is near `1`: with
`w = 1 - 1/z` the number `z` has a bounded real part. -/
lemma near_one {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : ℂ, 0 < w.im →
    2 * |1 - w.re| ≤ normSq (1-w) → normSq (1-w) < δ → ‖Q w - 1‖ < ε := by
  have h := (Metric.tendsto_nhds.mp Q_near) ε hε
  obtain ⟨s,hs,hY⟩ := mem_comap.mp h
  obtain ⟨Y,hY'⟩ := mem_atTop_sets.mp hs
  refine ⟨1/(Y^2+1), by positivity, fun w hw side small => ?_⟩
  set N := normSq (1-w) with hN
  have ne : 1 - w ≠ 0 := by
    intro e
    have : (1-w).im = 0 := by rw [e]; rfl
    simp at this
    exact hw.ne' this
  have pos : 0 < N := normSq_pos.mpr ne
  let z := 1/(1-w)
  have zi : z.im = w.im / N := by simp [z, inv_im, hN]
  have zr : z.re = (1-w.re) / N := by simp [z, inv_re, hN]
  have zp : 0 < z.im := by rw [zi]; positivity
  have nz : z.re^2 + z.im^2 = 1/N := by
    have : normSq z = 1/N := by simp [z, hN]
    rw [← this, normSq_apply]; ring
  have rb : |z.re| ≤ 1/2 := by
    rw [zr, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    linarith
  have big : Y^2 + 1 < 1/N := by
    rw [lt_div_iff₀ pos]
    rwa [lt_div_iff₀ (by positivity), mul_comm] at small
  have rb2 : z.re^2 ≤ 1/4 := by
    have := sq_le_sq' (abs_le.mp rb).1 (abs_le.mp rb).2
    linarith
  have im : Y ≤ z.im := by nlinarith
  have d := hY (show z ∈ Complex.im ⁻¹' s from hY' _ im)
  have back : 1 - 1/z = w := by simp [z]
  change dist (Q (1-1/z)) 1 < ε at d
  rwa [back, dist_eq_norm] at d

/-- nt.modforms.four-squares.proof, step 4. If the quotient were not `1`, then `|Q-1|` would take
a largest value on the region, and this would be a maximum on the half-plane. -/
theorem Q_one {z : ℂ} (hz : 0 < z.im) : Q z = 1 := by
  by_contra bad
  let Dom : Set ℂ := {w | |w.re| ≤ 1 ∧ 1 ≤ normSq w ∧ 0 < w.im}
  have move (w : ℂ) (hw : 0 < w.im) : ∃ v ∈ Dom, Q v = Q w := by
    obtain ⟨g,hg,h1,h2⟩ := reduce ⟨w,hw⟩
    exact ⟨_, ⟨h1,h2,(g • (⟨w,hw⟩ : ℍ)).im_pos⟩, Q_smul g hg _⟩
  obtain ⟨z₀,hz₀,e₀⟩ := move z hz
  let ε := ‖Q z₀ - 1‖
  have hε : 0 < ε := by
    apply norm_pos_iff.mpr
    rw [e₀]
    exact sub_ne_zero.mpr bad
  obtain ⟨δ,hδ,near⟩ := near_one hε
  have h := (Metric.tendsto_nhds.mp Q_limit) ε hε
  obtain ⟨s,hs,hY⟩ := mem_comap.mp h
  obtain ⟨Y,hY'⟩ := mem_atTop_sets.mp hs
  let K : Set ℂ := {w | |w.re| ≤ 1 ∧ 1 ≤ normSq w ∧ 0 ≤ w.im ∧ w.im ≤ Y ∧
    δ ≤ normSq (1-w) ∧ δ ≤ normSq (1+w)}
  -- outside `K` the value is smaller than at `z₀`
  have out {w : ℂ} (hw : w ∈ Dom) (hK : w ∉ K) : ‖Q w - 1‖ < ε := by
    obtain ⟨h1,h2,h3⟩ := hw
    have h1' := abs_le.mp h1
    rw [normSq_apply] at h2
    by_cases c1 : w.im ≤ Y
    swap
    · have := hY (show w ∈ Complex.im ⁻¹' s from hY' _ (not_le.mp c1).le)
      rwa [Set.mem_ofPred_eq, dist_eq_norm] at this
    by_cases c2 : δ ≤ normSq (1-w)
    swap
    · refine near w h3 ?_ (not_le.mp c2)
      rw [abs_of_nonneg (by linarith), normSq_apply]
      simp
      nlinarith
    by_cases c3 : δ ≤ normSq (1+w)
    · exact absurd ⟨h1, by rw [normSq_apply]; exact h2, h3.le, c1, c2, c3⟩ hK
    · have e : normSq (1-(w+2)) = normSq (1+w) := by
        rw [show 1-(w+2) = -(1+w) by ring, normSq_neg]
      rw [← Q_two h3]
      refine near (w+2) (by simpa using h3) ?_ (by rw [e]; exact not_le.mp c3)
      rw [e, normSq_apply]
      simp
      rw [abs_of_nonpos (by linarith)]
      nlinarith
  have KD {w : ℂ} (hw : w ∈ K) : w ∈ Dom := by
    obtain ⟨h1,h2,h3,-,h5,h6⟩ := hw
    refine ⟨h1,h2,lt_of_le_of_ne h3 fun e => ?_⟩
    have h1' := abs_le.mp h1
    rw [normSq_apply] at h2 h5 h6
    simp [← e] at h2 h5 h6
    have : (w.re-1)*(w.re+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with q|q
    · have : w.re = 1 := by linarith
      rw [this] at h5; norm_num at h5; linarith
    · have : w.re = -1 := by linarith
      rw [this] at h6; norm_num at h6; linarith
  have z₀K : z₀ ∈ K := by
    by_contra q
    exact lt_irrefl _ (out hz₀ q)
  have cK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c1 : Continuous fun w : ℂ => |w.re| := Complex.continuous_re.abs
      have c2 : Continuous fun w : ℂ => normSq (1-w) :=
        continuous_normSq.comp (continuous_const.sub continuous_id)
      have c3 : Continuous fun w : ℂ => normSq (1+w) :=
        continuous_normSq.comp (continuous_const.add continuous_id)
      exact (isClosed_le c1 continuous_const).inter
        ((isClosed_le continuous_const continuous_normSq).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le Complex.continuous_im continuous_const).inter
        ((isClosed_le continuous_const c2).inter (isClosed_le continuous_const c3)))))
    · refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1+|Y|)).subset fun w hw => ?_
      rw [mem_closedBall_zero_iff]
      refine (norm_le_abs_re_add_abs_im w).trans (add_le_add hw.1 ?_)
      rw [abs_of_nonneg hw.2.2.1]
      exact hw.2.2.2.1.trans (le_abs_self _)
  have cont : ContinuousOn (fun w => ‖Q w - 1‖) K :=
    ((Q_holo.continuousOn.mono fun w hw => (KD hw).2.2).sub continuousOn_const).norm
  obtain ⟨m,hm,top⟩ := cK.exists_isMaxOn ⟨z₀,z₀K⟩ cont
  have large (w : ℂ) (hw : w ∈ HP) : ‖Q w - 1‖ ≤ ‖Q m - 1‖ := by
    obtain ⟨v,hv,e⟩ := move w hw
    rw [← e]
    by_cases q : v ∈ K
    · exact top q
    · exact (out hv q).le.trans (top z₀K)
  have const : ∃ b, Set.EqOn (fun w => Q w - 1) (fun _ => b) HP := by
    by_contra nc
    obtain ⟨w,hw,lt⟩ := (ComplexAnalysis.OpenMapping.openImage HalfPlane.HP_open
      ⟨⟨I, by simp [HP]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
      (Q_holo.sub_const 1) nc).2 m (KD hm).2.2
    exact (large w hw).not_gt lt
  obtain ⟨b,hb⟩ := const
  have l : Tendsto (fun w => Q w - 1) up (𝓝 (1-1)) := Q_limit.sub_const 1
  have l' : Tendsto (fun w => Q w - 1) up (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [up_pos] with w hw
    exact (hb hw).symm
  have ne : up.NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨c,hc⟩ := mem_atTop_sets.mp ht
    exact ⟨⟨0,c⟩, hc c le_rfl⟩
  have b0 := tendsto_nhds_unique l' l
  have := hb hz
  dsimp only at this
  rw [b0, sub_self] at this
  exact bad (sub_eq_zero.mp this)

/-- nt.modforms.four-squares.proof, step 4: `E = θ⁴`. -/
theorem E_eq {z : ℂ} (hz : 0 < z.im) : E z = θ z^4 := by
  have := Q_one hz
  rwa [Q, div_eq_one_iff_eq (pow_ne_zero 4 (FourSquaresTheta.θ_ne hz))] at this

end
end Arche.Lessons.ModularForms.FourSquaresQuotient
