import Arche.Lessons.IntegralGeometry.CroftonContinuous
import Mathlib.Probability.Distributions.Uniform

/-!
# Buffon's needle and bent needles (`geo.integral.buffon`)
-/

namespace Arche.Lessons.IntegralGeometry.Buffon
open Set Real MeasureTheory Filter Lines SharedB CroftonContinuous ProbabilityTheory
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

/-- Rotate the plane around `0` by `φ`, then move it upwards by `s`. -/
def move (φ s : ℝ) (x : Plane) : Plane :=
  !₂[cos φ * x 0 - sin φ * x 1, sin φ * x 0 + cos φ * x 1 + s]

/-- The number of `t ∈ [a,b]` for which the point of the moved curve lies on a line `y = k d`. -/
def crossings (d : ℝ) (γ : ℝ → Plane) (a b φ s : ℝ) : ℝ≥0∞ :=
  {t ∈ Icc a b | ∃ k : ℤ, move φ s (γ t) 1 = k * d}.encard.toENNReal

/-- The height of the moved point is `s + ⟨x,v_φ⟩` with `v_φ = (sin φ, cos φ) = u_{π/2-φ}`. -/
lemma height (φ s : ℝ) (x : Plane) : move φ s x 1 = ⟪x,u (π/2-φ)⟫ + s := by
  rw [inner_u,cos_pi_div_two_sub,sin_pi_div_two_sub]
  simp [move]; ring

lemma encard_eq_count {S : Set ℝ} (h : MeasurableSet S) :
    S.encard.toENNReal = Measure.count S := (Measure.count_apply h).symm

lemma crossings_eq {d : ℝ} (hd : 0 < d) {γ : ℝ → Plane} {a b : ℝ} (hc : ContinuousOn γ (Icc a b))
    (φ s : ℝ) : crossings d γ a b φ s = ∑' k : ℤ, n γ a b (mk (π/2-φ) (k*d-s)) := by
  have hg : ContinuousOn (fun t => ⟪γ t,u (π/2-φ)⟫) (Icc a b) := hc.inner continuousOn_const
  let S : ℤ → Set ℝ := fun k => {t ∈ Icc a b | ⟪γ t,u (π/2-φ)⟫ = k*d-s}
  have hm (k : ℤ) : MeasurableSet (S k) :=
    (hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (k*d-s:ℝ)))).measurableSet
  have hs : {t ∈ Icc a b | ∃ k : ℤ, move φ s (γ t) 1 = k * d} = ⋃ k, S k := by
    ext t
    simp only [S,height,mem_ofPred_eq,mem_iUnion,eq_sub_iff_add_eq]
    tauto
  have disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro t ⟨_,h1⟩ ⟨_,h2⟩
    apply hij
    have : (i:ℝ)*d = j*d := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' this
  unfold crossings
  rw [hs,encard_eq_count (MeasurableSet.iUnion hm),measure_iUnion disj hm]
  apply tsum_congr
  intro k
  exact (encard_eq_count (hm k)).symm

/-- For `0 ≤ s < d` and all integers `k` the numbers `k d - s` run once through `ℝ`. -/
lemma tile {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Ico 0 d, ∑' k : ℤ, f (k*d-s)) = ∫⁻ p, f p := by
  have hm (k : ℤ) : Measurable fun s : ℝ => f (k*d-s) := hf.comp (by fun_prop)
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  have h (k : ℤ) : (∫⁻ s in Ico 0 d, f (k*d-s)) = ∫⁻ p in Ioc ((k-1)*d) (k*d), f p := by
    have mp : MeasurePreserving (fun s : ℝ => k*d-s) volume volume :=
      Measure.measurePreserving_sub_left volume _
    rw [← mp.setLIntegral_comp_preimage measurableSet_Ioc hf]
    congr 2
    ext s
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> nlinarith
  simp_rw [h]
  have hu : (⋃ k : ℤ, Ioc (((k:ℝ)-1)*d) (k*d)) = univ := by
    apply eq_univ_of_forall
    intro p
    refine mem_iUnion.mpr ⟨⌈p/d⌉,?_,?_⟩
    · rw [← lt_div_iff₀ hd]
      linarith [Int.ceil_lt_add_one (p/d)]
    · rw [← div_le_iff₀ hd]; exact Int.le_ceil _
  have disj : Pairwise (Function.onFun Disjoint fun k : ℤ => Ioc (((k:ℝ)-1)*d) (k*d)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro p ⟨h1,h2⟩ ⟨h3,h4⟩
    apply hij
    have h5 : (i:ℝ)-1 < j := lt_of_mul_lt_mul_right (h1.trans_le h4) hd.le
    have h6 : (j:ℝ)-1 < i := lt_of_mul_lt_mul_right (h3.trans_le h2) hd.le
    have h7 : i-1 < j := by exact_mod_cast h5
    have h8 : j-1 < i := by exact_mod_cast h6
    omega
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) disj,hu,Measure.restrict_univ]

/-- Replace `φ` by `θ = π/2 - φ` in an integral over a full turn. -/
lemma turn {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hp : ∀ θ, G (θ+2*π) = G θ) :
    (∫⁻ φ in Ico 0 (2*π), G (π/2-φ)) = ∫⁻ θ in Ico 0 (2*π), G θ := by
  have h2 : 0 < 2*π := by positivity
  have mp : MeasurePreserving (fun φ : ℝ => π/2-φ) volume volume :=
    Measure.measurePreserving_sub_left volume _
  have e : Ico 0 (2*π) = (fun φ : ℝ => π/2-φ) ⁻¹' Ioc (π/2-2*π) (π/2-2*π+2*π) := by
    ext s
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  conv_lhs => rw [e]
  rw [mp.setLIntegral_comp_preimage measurableSet_Ioc hG,setLIntegral_congr Ico_ae_eq_Ioc]
  have hper := period (T := 2*π) h2 hp (π/2-2*π) 0
  rwa [zero_add] at hper

lemma measurable_mk' {γ : ℝ → Plane} {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b)) :
    Measurable fun q : ℝ × ℝ => n γ a b (mk q.1 q.2) := (measurable_n hab hc).comp measurable_mkP

lemma measurable_shift {γ : ℝ → Plane} {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (α β : ℝ) : Measurable fun q : ℝ × ℝ => n γ a b (mk (α-q.1) (β-q.2)) := by
  have h : Measurable fun q : ℝ × ℝ => (α-q.1,β-q.2) := by fun_prop
  have := (measurable_mk' hab hc).comp h
  simpa only [Function.comp_def] using this

lemma measurable_crossings {d : ℝ} (hd : 0 < d) {γ : ℝ → Plane} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) :
    Measurable fun q : ℝ × ℝ => crossings d γ a b q.1 q.2 := by
  simp_rw [crossings_eq hd hc]
  apply Measurable.tsum
  intro k
  exact measurable_shift hab hc (π/2) (k*d)

/-- The double integral in step 1 is `4 L`. -/
lemma double {d : ℝ} (hd : 0 < d) {γ : ℝ → Plane} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) :
    (∫⁻ φ in Ico 0 (2*π), ∫⁻ s in Ico 0 d, crossings d γ a b φ s) = 4 * length γ a b := by
  simp_rw [crossings_eq hd hc]
  have hm := measurable_mk' hab hc
  let G : ℝ → ℝ≥0∞ := fun θ => ∫⁻ p, n γ a b (mk θ p)
  have hG : Measurable G := Measurable.lintegral_prod_right hm
  have hp (θ : ℝ) : G (θ+2*π) = G θ := by simp only [G,mk_add_two_pi]
  have h1 (α : ℝ) : (∫⁻ s in Ico 0 d, ∑' k : ℤ, n γ a b (mk α (k*d-s))) = G α := by
    have h : Measurable fun p : ℝ => n γ a b (mk α p) := by
      have := hm.comp (measurable_prodMk_left (x := α))
      simpa only [Function.comp_def] using this
    have := tile hd h
    simpa only [G] using this
  simp_rw [h1]
  rw [turn hG hp]
  have h2 := lintegral_μ_two_pi (measurable_n hab hc)
  change _ = 2⁻¹ * ∫⁻ θ in Ico 0 (2*π), G θ at h2
  rw [crofton hab γ hc,h2,← mul_assoc,← mul_assoc]
  have : (4:ℝ≥0∞) * 2⁻¹ * 2⁻¹ = 1 := by
    rw [mul_assoc,← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  rw [this,one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ s : Ω → ℝ} {d : ℝ}

/-- The joint law of the angle and the height. -/
lemma joint_law (hφ : pdf.IsUniform φ (Ico 0 (2*π)) P volume)
    (hs : pdf.IsUniform s (Ico 0 d) P volume) (hi : IndepFun φ s P) [IsProbabilityMeasure P]
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (φ ω,s ω) ∂P) = (ENNReal.ofReal (2*π*d))⁻¹ *
      ∫⁻ x in Ico 0 (2*π), ∫⁻ y in Ico 0 d, F (x,y) := by
  have hl := (indepFun_iff_map_prod_eq_prod_map_map hφ.aemeasurable hs.aemeasurable).mp hi
  rw [← lintegral_map' (f := F) (g := fun ω => (φ ω,s ω)) hF.aemeasurable
    (hφ.aemeasurable.prodMk hs.aemeasurable),hl,hφ.map_eq,hs.map_eq,
    lintegral_prod _ hF.aemeasurable]
  unfold ProbabilityTheory.cond
  simp only [lintegral_smul_measure,smul_eq_mul,volume_Ico,sub_zero]
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right (f := fun x y => F (x,y)) hF),
    ← mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π),
    ENNReal.mul_inv (by left; simp [pi_pos]) (by left; exact ENNReal.ofReal_ne_top)]

/-- Certifies part (a) of `geo.integral.buffon.proof`: `E(N) = 2L/(πd)`. -/
theorem mean [IsProbabilityMeasure P] (hd : 0 < d)
    (hφ : pdf.IsUniform φ (Ico 0 (2*π)) P volume)
    (hs : pdf.IsUniform s (Ico 0 d) P volume) (hi : IndepFun φ s P)
    {γ : ℝ → Plane} {a b L : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hL : length γ a b = ENNReal.ofReal L) :
    (∫⁻ ω, crossings d γ a b (φ ω) (s ω) ∂P) = ENNReal.ofReal (2*L/(π*d)) := by
  rw [joint_law hφ hs hi (measurable_crossings hd hab hc),double hd hab hc,hL,
    ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The length of a straight needle. -/
lemma needle_length (A B : Plane) :
    length (AffineMap.lineMap A B) 0 1 = ENNReal.ofReal (dist A B) := by
  apply le_antisymm
  · have hl : LipschitzWith (dist A B).toNNReal (AffineMap.lineMap A B : ℝ → Plane) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_lineMap_lineMap,mul_comm,Real.coe_toNNReal _ dist_nonneg]
    have := hl.lipschitzOnWith.comp_eVariationOn_le (g := id) (s := Icc (0:ℝ) 1) (t := univ)
      (fun _ _ => mem_univ _)
    have h1 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ 1 := by
      have := (monotone_id (α := ℝ)).monotoneOn (Icc 0 1) |>.eVariationOn_eq
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simp at this ⊢
    refine this.trans ((mul_le_mul_right h1 _).trans ?_)
    rw [mul_one]; rfl
  · have := eVariationOn.edist_le (AffineMap.lineMap A B : ℝ → Plane) (s := Icc (0:ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [edist_dist,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] at this
    exact this

/-- Step 2: for almost all angles the needle is neither horizontal nor vertical. -/
lemma angles (v : Plane) (hv : v ≠ 0) :
    ∀ᵐ x : ℝ, ⟪v,u (π/2-x)⟫ ≠ 0 ∧ |⟪v,u (π/2-x)⟫| < ‖v‖ := by
  obtain ⟨ψ,h⟩ := exists_polar v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have e (x : ℝ) : ⟪v,u (π/2-x)⟫ = ‖v‖ * sin (x+ψ) := by
    conv_lhs => rw [h]
    rw [inner_u,sin_add,cos_pi_div_two_sub,sin_pi_div_two_sub]
    simp only [PiLp.smul_apply,smul_eq_mul,u_zero,u_one]
    ring
  have hc : (range fun k : ℤ => k*(π/2)-ψ).Countable := countable_range _
  filter_upwards [hc.ae_notMem volume] with x hx
  have hs : sin (2*(x+ψ)) ≠ 0 := by
    intro h0
    obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h0
    exact hx ⟨k,by simp only; linarith⟩
  rw [sin_two_mul] at hs
  have h1 : sin (x+ψ) ≠ 0 := by rintro h; simp [h] at hs
  have h2 : cos (x+ψ) ≠ 0 := by rintro h; simp [h] at hs
  rw [e]
  refine ⟨mul_ne_zero hn.ne' h1,?_⟩
  rw [abs_mul,abs_of_pos hn]
  have h3 : |sin (x+ψ)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    have := sq_pos_of_ne_zero h2
    nlinarith [sin_sq_add_cos_sq (x+ψ)]
  nlinarith

/-- Certifies part (b) of `geo.integral.buffon.proof`: a straight needle of length `L ≤ d` meets a
line with the probability `2L/(πd)`. -/
theorem needle [IsProbabilityMeasure P] (hd : 0 < d)
    (hφ : pdf.IsUniform φ (Ico 0 (2*π)) P volume)
    (hs : pdf.IsUniform s (Ico 0 d) P volume) (hi : IndepFun φ s P)
    {A B : Plane} {L : ℝ} (hL : dist A B = L) (h0 : 0 < L) (hLd : L ≤ d) :
    P {ω | ∃ x ∈ segment ℝ A B, ∃ k : ℤ, move (φ ω) (s ω) x 1 = k*d} =
      ENNReal.ofReal (2*L/(π*d)) := by
  let γ : ℝ → Plane := AffineMap.lineMap A B
  have hc : ContinuousOn γ (Icc 0 1) := AffineMap.lineMap_continuous.continuousOn
  rw [← mean hd hφ hs hi zero_lt_one hc (by rw [needle_length,hL])]
  let F := fun ω => crossings d γ 0 1 (φ ω) (s ω)
  have hF : AEMeasurable F P := by
    have := (measurable_crossings hd zero_lt_one hc).comp_aemeasurable
      (hφ.aemeasurable.prodMk hs.aemeasurable)
    simpa only [Function.comp_def] using this
  have ev : {ω | ∃ x ∈ segment ℝ A B, ∃ k : ℤ, move (φ ω) (s ω) x 1 = k*d} = {ω | 1 ≤ F ω} := by
    ext ω
    rw [segment_eq_image_lineMap]
    change _ ↔ (1:ℝ≥0∞) ≤ _
    unfold F crossings
    rw [show (1:ℝ≥0∞) = ((1:ℕ∞) : ℝ≥0∞) from rfl,ENat.toENNReal_le,one_le_encard_iff_nonempty]
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,k,hk⟩; exact ⟨t,ht,k,hk⟩
    · rintro ⟨t,ht,k,hk⟩; exact ⟨_,⟨t,ht,rfl⟩,k,hk⟩
  rw [ev]
  have hne : B - A ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; simp at hL; exact h0.ne hL
  have hv : ‖B-A‖ = L := by rw [← hL,dist_eq_norm,norm_sub_rev]
  have ang : ∀ᵐ ω ∂P, ⟪B-A,u (π/2-φ ω)⟫ ≠ 0 ∧ |⟪B-A,u (π/2-φ ω)⟫| < ‖B-A‖ :=
    ae_of_ae_map hφ.aemeasurable (hφ.absolutelyContinuous.ae_le (angles _ hne))
  have small : ∀ᵐ ω ∂P, F ω = {ω | 1 ≤ F ω}.indicator 1 ω := by
    filter_upwards [ang] with ω ⟨hz,hl⟩
    have le1 : F ω ≤ 1 := by
      change ENat.toENNReal _ ≤ ((1:ℕ∞) : ℝ≥0∞)
      rw [ENat.toENNReal_le,encard_le_one_iff]
      rintro t t' ⟨ht,k,hk⟩ ⟨ht',k',hk'⟩
      have e (t : ℝ) : ⟪γ t,u (π/2-φ ω)⟫ = ⟪A,u (π/2-φ ω)⟫ + t*⟪B-A,u (π/2-φ ω)⟫ := by
        simp only [γ,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,inner_add_left,inner_smul_left]
        simp [add_comm]
      rw [height,e] at hk hk'
      generalize ⟪B-A,u (π/2-φ ω)⟫ = c at *
      have diff : (t-t')*c = ((k-k':ℤ):ℝ)*d := by push_cast; linarith
      have h1 : |t-t'| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,ht'.2],by linarith [ht.2,ht'.1]⟩
      have h2 : |((k-k':ℤ):ℝ)| * d < 1*d := by
        rw [← abs_of_pos hd,← abs_mul,← diff,abs_mul,abs_of_pos hd]
        nlinarith [abs_nonneg c,abs_nonneg (t-t')]
      have h3 := lt_of_mul_lt_mul_right h2 hd.le
      have h4 : |k-k'| < 1 := by exact_mod_cast h3
      rw [Int.abs_lt_one_iff] at h4
      rw [h4,Int.cast_zero,zero_mul] at diff
      rcases mul_eq_zero.mp diff with h|h
      · linarith
      · exact absurd h hz
    by_cases h : 1 ≤ F ω
    · rw [indicator_of_mem (show ω ∈ {ω | 1 ≤ F ω} from h)]
      exact le_antisymm le1 h
    · rw [indicator_of_notMem (show ω ∉ {ω | 1 ≤ F ω} from h)]
      unfold F crossings at h ⊢
      rw [show (1:ℝ≥0∞) = ((1:ℕ∞) : ℝ≥0∞) from rfl,ENat.toENNReal_le,one_le_encard_iff_nonempty,
        not_nonempty_iff_eq_empty] at h
      rw [h]; simp
  change _ = ∫⁻ ω, F ω ∂P
  rw [lintegral_congr_ae small,lintegral_indicator_one₀ (nullMeasurableSet_le aemeasurable_const hF)]

/-- Certifies `geo.integral.buffon.proof`, both parts for one random throw: (a) the mean number of
crossings of a continuous curve of finite length `L` is `2L/(πd)`; (b) a straight needle of length
`0 < L ≤ d` meets a line with the probability `2L/(πd)`. -/
theorem buffon [IsProbabilityMeasure P] (hd : 0 < d)
    (hφ : pdf.IsUniform φ (Ico 0 (2*π)) P volume)
    (hs : pdf.IsUniform s (Ico 0 d) P volume) (hi : IndepFun φ s P) :
    (∀ (γ : ℝ → Plane) (a b L : ℝ), a < b → ContinuousOn γ (Icc a b) →
      length γ a b = ENNReal.ofReal L →
      (∫⁻ ω, crossings d γ a b (φ ω) (s ω) ∂P) = ENNReal.ofReal (2*L/(π*d))) ∧
    (∀ (A B : Plane) (L : ℝ), dist A B = L → 0 < L → L ≤ d →
      P {ω | ∃ x ∈ segment ℝ A B, ∃ k : ℤ, move (φ ω) (s ω) x 1 = k*d} =
        ENNReal.ofReal (2*L/(π*d))) :=
  ⟨fun _ _ _ _ hab hc hL => mean hd hφ hs hi hab hc hL,
    fun _ _ _ hL h0 hLd => needle hd hφ hs hi hL h0 hLd⟩

end
end Arche.Lessons.IntegralGeometry.Buffon
