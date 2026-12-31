import Arche.Lessons.LebesgueMeasure.Staircase
open Set MeasureTheory Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Length
open LebesgueMeasure.Staircase
noncomputable section

/-- The complex plane has its Euclidean metric. -/
def graph (x : ℝ) : ℂ := ⟨x,stair x⟩
def defect (t : ℝ) := t + stair t - (eVariationOn graph (Icc 0 t)).toReal

lemma upper {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    eVariationOn graph (Icc a b) ≤ ENNReal.ofReal (b + stair b - (a + stair a)) := by
  let f (x : ℝ) := x + stair x
  have mf : MonotoneOn f (Icc 0 1) :=
    fun _ hx _ hy h => add_le_add h (witness.2.1 hx hy h)
  change _ ≤ ENNReal.ofReal (f b - f a)
  rw [← mf.eVariationOn_eq ha hb]
  apply iSup_le
  rintro ⟨n,⟨u,hu,hs⟩⟩
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  refine le_trans ?_ (eVariationOn.sum_le (f := f) (n := n) hu (fun i => ⟨sub (hs i),hs i⟩))
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hu (Nat.le_succ i)
  have h' := witness.2.1 (sub (hs i)) (sub (hs (i+1))) h
  rw [edist_dist,edist_dist,dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    (mf (sub (hs i)) (sub (hs (i+1))) h))]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |u (i+1)-u i| + |stair (u (i+1))-stair (u i)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h')]
  unfold f
  linarith

lemma bounds {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (h : a ≤ b) :
    0 ≤ defect b - defect a ∧ defect b - defect a ≤ b-a ∧
    defect b - defect a ≤ stair b - stair a := by
  have bv : BoundedVariationOn graph (Icc a b) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper ha hb)
  have left : BoundedVariationOn graph (Icc 0 a) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper (left_mem_Icc.mpr zero_le_one) ha)
  have e := eVariationOn.Icc_add_Icc graph ha.1 h (mem_univ a)
  simp only [univ_inter] at e
  have hst := witness.2.1 ha hb h
  have up := ENNReal.toReal_mono ENNReal.ofReal_ne_top (upper ha hb)
  rw [ENNReal.toReal_ofReal (by linarith)] at up
  have hd := bv.dist_le (right_mem_Icc.mpr h) (left_mem_Icc.mpr h)
  rw [dist_eq_norm] at hd
  have hr : |b-a| ≤ _ := (Complex.abs_re_le_norm _).trans hd
  have hi : |stair b-stair a| ≤ _ := (Complex.abs_im_le_norm _).trans hd
  unfold defect
  rw [← e,ENNReal.toReal_add left bv]
  exact ⟨by linarith,by linarith [le_abs_self (stair b-stair a)],by linarith [le_abs_self (b-a)]⟩

lemma ac : AbsolutelyContinuousOnInterval defect 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
  rw [uIcc_of_le zero_le_one,lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · obtain ⟨p,q,_⟩ := bounds hx hy h
    rw [abs_sub_comm,abs_of_nonneg p,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact q
  · obtain ⟨p,q,_⟩ := bounds hy hx h
    rw [abs_of_nonneg p,abs_of_nonneg (sub_nonneg.mpr h)]
    exact q

lemma noDefect : defect 1 - defect 0 = 0 := by
  have md : MonotoneOn defect (Icc 0 1) :=
    fun _ hx _ hy h => sub_nonneg.mp (bounds hx hy h).1
  have ms : MonotoneOn (fun x => stair x - defect x) (Icc 0 1) := by
    intro x hx y hy h
    linarith [(bounds hx hy h).2.2]
  rw [← ac.integral_deriv_eq_sub]
  have e : (∫ x in (0:ℝ)..1, deriv defect x) = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [witness.2.2.2.2.2.2.1,(show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff])] with x hd ne hx
    rw [uIoc_of_le zero_le_one] at hx
    have hn := Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 ne)
    by_cases h : DifferentiableAt ℝ defect x
    · have a := md.derivWithin_nonneg (x := x)
      have b := ms.derivWithin_nonneg (x := x)
      rw [derivWithin_of_mem_nhds hn] at a b
      rw [(hd.fun_sub h.hasDerivAt).deriv] at b
      linarith
    · exact deriv_zero_of_not_differentiableAt h
  simp [e]

theorem certificate :
    eVariationOn graph (Icc 0 1) = 2 ∧
    (∫ x in (0:ℝ)..1, Real.sqrt (1+(deriv stair x)^2)) = 1 := by
  obtain ⟨_,_,_,hz,ho,_,hd,_⟩ := witness
  constructor
  · have bv : BoundedVariationOn graph (Icc 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (upper (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one))
    have e := noDefect
    rw [defect,defect,hz,ho,Icc_self,eVariationOn.subsingleton _ (subsingleton_singleton)] at e
    apply (ENNReal.toReal_eq_toReal_iff' bv (by norm_num : (2:ENNReal) ≠ ⊤)).mp
    norm_num at e ⊢
    linarith
  · trans ∫ _ in (0:ℝ)..1, (1:ℝ)
    · apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with x hx _
      simp [hx.deriv]
    · simp

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Length
