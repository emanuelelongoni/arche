import Mathlib
open Set Filter Topology
namespace Arche.Lessons.Derivatives.MeanValue

variable {a b x d : ℝ} {f g : ℝ → ℝ}

private theorem peak (hx : x ∈ Ioo a b) (hd : HasDerivAt f d x)
    (h : IsMaxOn f (Icc a b) x) : d = 0 := by
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hn := Icc_mem_nhds hx.1 hx.2
  apply le_antisymm
  · apply le_of_tendsto hr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y hy hm
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h hm)) (sub_nonneg.mpr (le_of_lt hy))
  · apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y hy hm
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (h hm)) (sub_nonpos.mpr (le_of_lt hy))

/-- ana.deriv.rolle.proof (a). Opposite signs on the two sides. -/
theorem extreme (hx : x ∈ Ioo a b) (hd : HasDerivAt f d x)
    (h : IsExtrOn f (Icc a b) x) : d = 0 := by
  rcases h with l|m
  · exact neg_eq_zero.mp (peak hx hd.neg l.neg)
  · exact peak hx hd m

/-- ana.deriv.rolle.proof (b). If both extrema are endpoints every interior point works. -/
theorem rolle (ab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t) (he : f a = f b) :
    ∃ t ∈ Ioo a b, deriv f t = 0 := by
  obtain ⟨u,hu,high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) hc
  obtain ⟨v,hv,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) hc
  by_cases U : u ∈ Ioo a b
  · exact ⟨u,U,extreme U (hd u U).hasDerivAt (.inr high)⟩
  by_cases V : v ∈ Ioo a b
  · exact ⟨v,V,extreme V (hd v V).hasDerivAt (.inl low)⟩
  have ends : ∀ z ∈ Icc a b, z ∉ Ioo a b → f z = f a := by
    intro z hz hn
    rcases hz.1.eq_or_lt with e|l
    · rw [← e]
    rcases hz.2.eq_or_lt with e|r
    · rw [e, he]
    exact (hn ⟨l,r⟩).elim
  have flat : ∀ z ∈ Icc a b, f z = f a := fun z hz =>
    le_antisymm ((high hz).trans_eq (ends u hu U)) ((ends v hv V).symm.trans_le (low hz))
  have all : ∀ z ∈ Ioo a b, deriv f z = 0 := by
    intro z hz
    apply extreme hz (hd z hz).hasDerivAt
    exact .inr (show IsMaxOn f (Icc a b) z from fun w hw =>
      ((flat w hw).trans (flat z (Ioo_subset_Icc_self hz)).symm).le)
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr ab
  exact ⟨z,hz,all z hz⟩

/-- ana.deriv.mean-value.proof (b). Level the endpoint values by a linear combination. -/
theorem two (ab : a < b) (cf : ContinuousOn f (Icc a b))
    (df : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t) (cg : ContinuousOn g (Icc a b))
    (dg : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t) :
    ∃ t ∈ Ioo a b, (f b - f a) * deriv g t = (g b - g a) * deriv f t := by
  let h := fun t => (f b - f a) * g t - (g b - g a) * f t
  have hc : ContinuousOn h (Icc a b) :=
    (continuousOn_const.mul cg).sub (continuousOn_const.mul cf)
  have he : h a = h b := by unfold h; ring
  have hd : ∀ t ∈ Ioo a b, HasDerivAt h
      ((f b - f a) * deriv g t - (g b - g a) * deriv f t) t :=
    fun t ht => ((dg t ht).hasDerivAt.const_mul _).sub ((df t ht).hasDerivAt.const_mul _)
  obtain ⟨t,ht,eq⟩ := rolle ab hc (fun z hz => (hd z hz).differentiableAt) he
  exact ⟨t,ht,sub_eq_zero.mp ((hd t ht).deriv.symm.trans eq)⟩

/-- ana.deriv.mean-value.proof (a). Specialize the second function to the identity. -/
theorem one (ab : a < b) (cf : ContinuousOn f (Icc a b))
    (df : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t) :
    ∃ t ∈ Ioo a b, f b - f a = deriv f t * (b-a) := by
  obtain ⟨t,ht,e⟩ := two ab cf df continuousOn_id (fun _ _ => differentiableAt_id)
  exact ⟨t,ht,by simpa [mul_comm] using e⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E} {M : ℝ}

private lemma slack (ab : a < b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ F t)
    (hb : ∀ t ∈ Ioo a b, ‖deriv F t‖ ≤ M) (ε : ℝ) (he : 0 < ε) :
    ‖F b - F a‖ ≤ (M+ε)*(b-a)+ε := by
  let P := fun y => ‖F y - F a‖ ≤ (M+ε)*(y-a)+ε
  let S := {x ∈ Icc a b | ∀ y ∈ Icc a x, P y}
  let s := sSup S
  -- Step 1. Start a nontrivial segment and pass to its supremum.
  obtain ⟨w,hw⟩ := nonempty_Ioo.mpr ab
  have mp := (norm_nonneg _).trans (hb w hw)
  have start : ∀ᶠ y in 𝓝[≥] a, y ∈ Icc a b ∧ P y := by
    have ct : Tendsto F (𝓝[≥] a) (𝓝 (F a)) :=
      (hc a (left_mem_Icc.mpr ab.le)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGE ab)))
    filter_upwards [Icc_mem_nhdsGE ab, ct.eventually (Metric.ball_mem_nhds _ he)] with y hy h
    rw [dist_eq_norm] at h
    exact ⟨hy,h.le.trans (le_add_of_nonneg_left (mul_nonneg (add_nonneg mp he.le)
      (sub_nonneg.mpr hy.1)))⟩
  obtain ⟨r,ar,hr⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp start
  have rs : r ∈ S := ⟨(hr (right_mem_Icc.mpr ar.le)).1, fun _ hy => (hr hy).2⟩
  have upper : b ∈ upperBounds S := fun _ h => h.1.2
  have as' : a < s := ar.trans_le (le_csSup ⟨b,upper⟩ rs)
  have sb : s ≤ b := csSup_le ⟨r,rs⟩ upper
  have before : ∀ y ∈ Ico a s, P y := by
    intro y hy
    obtain ⟨z,hz,yz⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨r,rs⟩) hy.2
    exact hz.2 y ⟨hy.1,yz.le⟩
  have ps : P s := by
    have : (𝓝[Ico a s] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico as'.ne]; exact right_mem_Icc.mpr as'.le)
    have ct := (hc s ⟨as'.le,sb⟩).mono (show Ico a s ⊆ Icc a b from
      fun _ h => ⟨h.1,h.2.le.trans sb⟩)
    have rhs : Continuous (fun y : ℝ => (M+ε)*(y-a)+ε) := by fun_prop
    exact le_of_tendsto_of_tendsto (ct.tendsto.sub tendsto_const_nhds).norm
      rhs.continuousWithinAt.tendsto (eventually_mem_nhdsWithin.mono before)
  have ss : s ∈ S := ⟨⟨as'.le,sb⟩,fun y hy => hy.2.eq_or_lt.elim
    (fun e => e.symm ▸ ps) (fun l => before y ⟨hy.1,l⟩)⟩
  -- Step 2. Extend the segment using the norm of the slope.
  have last : s = b := by
    by_contra ne
    have lt := lt_of_le_of_ne sb ne
    have hh := (hd s ⟨as',lt⟩).hasDerivAt.hasDerivWithinAt (s := Ici s)
    have near := hh.limsup_norm_slope_le ((hb s ⟨as',lt⟩).trans_lt (lt_add_of_pos_right M he))
    obtain ⟨z,sz,hz⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (inter_mem (Icc_mem_nhdsGE lt) near)
    have zs : z ∈ S := by
      refine ⟨⟨as'.le.trans sz.le,(hz (right_mem_Icc.mpr sz.le)).1.2⟩, ?_⟩
      intro y hy
      rcases le_or_gt y s with l|l
      · exact ss.2 y ⟨hy.1,l⟩
      have h := (hz ⟨l.le,hy.2⟩).2
      change ‖y-s‖⁻¹ * ‖F y - F s‖ < M+ε at h
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr l), inv_mul_lt_iff₀ (sub_pos.mpr l)] at h
      unfold P at ps ⊢
      have tri := norm_add_le (F y - F s) (F s - F a)
      rw [sub_add_sub_cancel] at tri
      linarith
    exact sz.not_ge (le_csSup ⟨b,upper⟩ zs)
  exact last ▸ ps

/-- ana.deriv.mean-inequality.proof. Remove the slack after the supremum argument. -/
theorem bound (ab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ F t)
    (hb : ∀ t ∈ Ioo a b, ‖deriv F t‖ ≤ M) : ‖F b - F a‖ ≤ M*(b-a) := by
  rcases ab.eq_or_lt with e|l
  · simp [e]
  have ct : Continuous (fun ε : ℝ => (M+ε)*(b-a)+ε) := by fun_prop
  simpa using ge_of_tendsto (ct.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    (eventually_mem_nhdsWithin.mono (slack l hc hd hb))


open Real Complex in
/-- ana.deriv.false-vector.witness. A unit-speed circle with coincident endpoints. -/
theorem circle :
    let c := fun t : ℝ => Complex.exp (t * Complex.I)
    0 < 2 * Real.pi ∧ c (2 * Real.pi) - c 0 = 0 ∧
    (∀ t, HasDerivAt c (Complex.I * c t) t ∧ ‖deriv c t‖ = 1 ∧
      c (2 * Real.pi) - c 0 ≠ deriv c t * ↑(2 * Real.pi)) ∧
    deriv Real.cos Real.pi = 0 ∧ deriv Real.sin (Real.pi/2) = 0 ∧
    deriv Real.sin (3*Real.pi/2) = 0 := by
  intro c
  have pos : 0 < 2*Real.pi := by positivity
  have ends : c (2*Real.pi) - c 0 = 0 := by
    simp [c, Complex.exp_two_pi_mul_I]
  refine ⟨pos,ends,?_,?_,?_,?_⟩
  · intro t
    have hd : HasDerivAt c (Complex.I * c t) t := by
      simpa [c,mul_comm] using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
    have unit : ‖deriv c t‖ = 1 := by
      rw [hd.deriv, norm_mul, Complex.norm_I, one_mul]
      exact Complex.norm_exp_ofReal_mul_I t
    refine ⟨hd,unit,?_⟩
    rw [ends]
    exact (mul_ne_zero (norm_ne_zero_iff.mp (by rw [unit]; norm_num))
      (Complex.ofReal_ne_zero.mpr pos.ne')).symm
  · simp
  · simp
  · rw [show 3*Real.pi/2 = Real.pi/2 + Real.pi by ring]
    simp
end Arche.Lessons.Derivatives.MeanValue
