import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.Helly

abbrev U := Ioo (0:ℝ) 1
def uniform : Measure U := volume.comap Subtype.val
instance : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, (MeasurableEmbedding.subtypeVal measurableSet_Ioo).comap_apply]
    simp
    change volume (Ioo (0:ℝ) 1) = 1
    simp [Real.volume_Ioo]

/-- prob.limits.helly.proof, step 3. Realise the limit on the open unit interval. -/
lemma realise (F : ℝ → ℝ) (mono : Monotone F) (bounds : ∀ t, F t ∈ Icc (0:ℝ) 1)
    (right : ∀ t b, F t < b → ∃ s > t, F s < b)
    (tails : ∀ ε : ℝ, 0 < ε → ∃ a b, F a ≤ ε ∧ 1 - ε ≤ F b) :
    ∃ X : U → ℝ, Measurable X ∧ ∀ t, cdf (uniform.map X) t = F t := by
  let X (u : U) := sInf {t | u.val ≤ F t}
  have rule (u : U) (t : ℝ) : X u ≤ t ↔ u.val ≤ F t := by
    obtain ⟨_,b,_,hb⟩ := tails (1-u.val) (sub_pos.mpr u.property.2)
    obtain ⟨a,_,ha,_⟩ := tails (u.val/2) (half_pos u.property.1)
    constructor
    · intro h
      by_contra! h'
      obtain ⟨s,hs,hf⟩ := right t _ h'
      apply hs.not_ge
      refine le_trans (le_csInf ⟨b, show u.val ≤ F b by linarith⟩ ?_) h
      intro x hx
      exact le_of_not_gt fun hxs => hf.not_ge (le_trans hx (mono hxs.le))
    · intro h
      refine csInf_le ⟨a, ?_⟩ h
      intro x hx
      change u.val ≤ F x at hx
      exact le_of_not_gt fun hxa => by linarith [mono hxa.le,u.property.1]
  have hm : Monotone X := fun u v huv => (rule u _).mpr
    (le_trans huv ((rule v _).mp le_rfl))
  refine ⟨X,hm.measurable,fun t => ?_⟩
  have : IsProbabilityMeasure (uniform.map X) := ⟨by rw [Measure.map_apply hm.measurable MeasurableSet.univ]; simp⟩
  rw [cdf_eq_real, Measure.real, Measure.map_apply hm.measurable measurableSet_Iic, uniform,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioo).comap_apply]
  have eq : Subtype.val '' (X ⁻¹' Iic t) = Ioo (0:ℝ) 1 ∩ Ioc 0 (F t) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,u.property.1,(rule u t).mp hu⟩
    · intro h
      exact ⟨⟨x,h.1⟩,(rule _ t).mpr h.2.2,rfl⟩
  rw [eq]
  apply le_antisymm
  · have h := measureReal_mono (μ := (volume : Measure ℝ))
      (inter_subset_right (s := Ioo (0:ℝ) 1) (t := Ioc 0 (F t))) (by rw [Real.volume_Ioc]; finiteness)
    rwa [Real.volume_real_Ioc, sub_zero, max_eq_left (bounds t).1] at h
  · have h := measureReal_mono (μ := (volume : Measure ℝ))
      (show Ioo 0 (F t) ⊆ Ioo (0:ℝ) 1 ∩ Ioc 0 (F t) from
        fun x hx => ⟨⟨hx.1,hx.2.trans_le (bounds t).2⟩,hx.1,hx.2.le⟩)
      (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; finiteness) (measure_mono inter_subset_right))
    rwa [Real.volume_real_Ioo, sub_zero, max_eq_left (bounds t).1] at h

/-- prob.limits.helly.proof. Rational diagonal selection, squeezing and inverse sampling. -/
theorem selection (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (tight : ∀ ε : ℝ, 0 < ε → ∃ c, ∀ n, (μ n).real {x | c < |x|} ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : U → ℝ, Measurable X ∧
      ∀ t, ContinuousAt (cdf (uniform.map X)) t →
        Tendsto (fun n => cdf (μ (φ n)) t) atTop (𝓝 (cdf (uniform.map X) t)) := by
  let f (n : ℕ) (q : ℚ) := cdf (μ n) q
  obtain ⟨G,hG,φ,hφ,hlim⟩ := (isCompact_univ_pi (fun _ : ℚ => isCompact_Icc (a := (0:ℝ))
    (b := 1))).tendsto_subseq (x := f) (fun n q _ => ⟨cdf_nonneg _ _,cdf_le_one _ _⟩)
  have conv (q : ℚ) : Tendsto (fun n => cdf (μ (φ n)) q) atTop (𝓝 (G q)) :=
    tendsto_pi_nhds.mp hlim q
  let S (t : ℝ) := G '' {q : ℚ | t < (q:ℝ)}
  let F (t : ℝ) := sInf (S t)
  have ne (t : ℝ) : (S t).Nonempty := by
    obtain ⟨q,hq⟩ := exists_rat_gt t
    exact ⟨_,q,hq,rfl⟩
  have lo (t : ℝ) : 0 ∈ lowerBounds (S t) := by
    rintro _ ⟨q,_,rfl⟩
    exact (hG q trivial).1
  have upper {t : ℝ} {q : ℚ} (hq : t < (q:ℝ)) : F t ≤ G q :=
    csInf_le ⟨0,lo t⟩ ⟨q,hq,rfl⟩
  have near (t b : ℝ) (hb : F t < b) : ∃ q : ℚ, t < (q:ℝ) ∧ G q < b := by
    by_contra! hn
    apply hb.not_ge
    apply le_csInf (ne t)
    rintro _ ⟨q,hq,rfl⟩
    exact hn q hq
  have mono : Monotone F := by
    intro x y h
    apply le_csInf (ne y)
    rintro _ ⟨q,hq,rfl⟩
    exact upper (h.trans_lt hq)
  have right (t b : ℝ) (hb : F t < b) : ∃ s > t, F s < b := by
    obtain ⟨q,hq,hb'⟩ := near t b hb
    obtain ⟨s,hs,hs'⟩ := exists_between hq
    exact ⟨s,hs,(upper hs').trans_lt hb'⟩
  have convergence (t : ℝ) (ht : ContinuousAt F t) :
      Tendsto (fun n => cdf (μ (φ n)) t) atTop (𝓝 (F t)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨s,hs,hs'⟩ := ((ht.tendsto.eventually (lt_mem_nhds ha)).filter_mono
        (nhdsWithin_le_nhds (s := Iio t)) |>.and self_mem_nhdsWithin).exists
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show s < t from hs')
      filter_upwards [(conv q).eventually (lt_mem_nhds (lt_of_lt_of_le hs (upper hq)))] with n hn
      exact hn.trans_le (monotone_cdf _ hq'.le)
    · intro b hb
      obtain ⟨q,hq,hb'⟩ := near t b hb
      filter_upwards [(conv q).eventually (gt_mem_nhds hb')] with n hn
      exact lt_of_le_of_lt (monotone_cdf _ hq.le) hn
  have bounds (t : ℝ) : F t ∈ Icc (0:ℝ) 1 := by
    obtain ⟨q,hq⟩ := exists_rat_gt t
    exact ⟨le_csInf (ne t) (lo t),(upper hq).trans (hG q trivial).2⟩
  have tails (ε : ℝ) (he : 0 < ε) : ∃ a b, F a ≤ ε ∧ 1 - ε ≤ F b := by
    obtain ⟨c,hc⟩ := tight ε he
    obtain ⟨r,hr⟩ := exists_rat_lt (-c)
    refine ⟨r-1,c,(upper (q := r) (by linarith)).trans ?_,le_csInf (ne c) ?_⟩
    · apply le_of_tendsto (conv r)
      filter_upwards with n
      rw [cdf_eq_real]
      exact le_trans (measureReal_mono (fun x (hx : x ≤ (r:ℝ)) =>
        show c < |x| by linarith [neg_le_abs x])) (hc (φ n))
    · rintro _ ⟨q,hq,rfl⟩
      change c < (q:ℝ) at hq
      apply ge_of_tendsto (conv q)
      filter_upwards with n
      rw [cdf_eq_real]
      have h := le_trans (measureReal_mono (μ := μ (φ n))
        (show (Iic (q:ℝ))ᶜ ⊆ {x | c < |x|} from fun x hx =>
          hq.trans_le ((lt_of_not_ge hx).le.trans (le_abs_self x)))) (hc (φ n))
      rw [probReal_compl_eq_one_sub measurableSet_Iic] at h
      linarith
  obtain ⟨X,hX,eq⟩ := realise F mono bounds right tails
  refine ⟨φ,hφ,X,hX,?_⟩
  rw [show ⇑(cdf (uniform.map X)) = F from funext eq]
  exact convergence

end Arche.Lessons.LimitTheorems.Helly
