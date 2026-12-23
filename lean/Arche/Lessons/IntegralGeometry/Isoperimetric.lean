import Arche.Lessons.IntegralGeometry.Santalo
import Arche.Lessons.IntegralGeometry.Perimeter

/-!
# The isoperimetric inequality from chords (`geo.integral.isoperimetric`)
-/

namespace Arche.Lessons.IntegralGeometry.Isoperimetric
open Set Real MeasureTheory Filter Lines Body SharedB Perimeter
open _root_.Arche.Lessons.IntegralGeometry.Polygon
open LineMeasure (setLIntegral_shift)
open SharedA (meets measurableSet_meets mk_mem_meets lineSet_inter_iff)
open Santalo (ofReal_interval isCompact_slice convex_slice chart_inner)
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {K : Set Plane} {θ α : ℝ} {x : Plane}

/-- The length of the chord of `K` through a point `x` of the side with the outer normal `u θ`,
which makes the angle `α` with the side. Its line is `ℓ_{θ+α,p}` with `p = ⟨x,u_{θ+α}⟩`. -/
def ch (K : Set Plane) (θ : ℝ) (x : Plane) (α : ℝ) : ℝ≥0∞ := σ K (mk (θ+α) ⟪x,u (θ+α)⟫)

lemma inner_dir (θ α : ℝ) : ⟪u (θ+α+π/2),u θ⟫ = -sin α := by
  rw [inner_u,u_zero,u_one,cos_add_pi_div_two,sin_add_pi_div_two,cos_add,sin_add]
  linear_combination (-sin α)*sin_sq_add_cos_sq θ

/-- The points of the ray from `x` in the direction with the angle `α` fill the chord: the
integral of the distance over the ray is half the square of the length of the chord. -/
lemma ray (hK : IsBody K) (hx : x ∈ K) (hh : ⟪x,u θ⟫ = h K θ) (hα : α ∈ Ioo 0 π) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * K.indicator 1 (x + r • u (θ+α+π/2)) = ch K θ x α^2/2 := by
  obtain ⟨p,hp⟩ : ∃ p, p = ⟪x,u (θ+α)⟫ := ⟨_,rfl⟩
  obtain ⟨s,hs⟩ : ∃ s, s = ⟪x,u (θ+α+π/2)⟫ := ⟨_,rfl⟩
  have hc : chart (θ+α) p s = x := by rw [hp,hs]; exact chart_inner _ _
  let J := slice K (θ+α) p
  have hsJ : s ∈ J := by change chart (θ+α) p s ∈ K; rw [hc]; exact hx
  have hsin : 0 < sin α := sin_pos_of_mem_Ioo hα
  have low (t : ℝ) (ht : t ∈ J) : s ≤ t := by
    change chart (θ+α) p t ∈ K at ht
    have h1 := inner_le_h hK ht θ
    rw [show chart (θ+α) p t = x + (t-s) • u (θ+α+π/2) by rw [← hc,chart_add]; congr 1; ring,
      inner_add_left,real_inner_smul_left,inner_dir,hh] at h1
    by_contra hlt
    push Not at hlt
    nlinarith
  have hJc : IsCompact J := isCompact_slice hK _ _
  have hJv : Convex ℝ J := convex_slice hK _ _
  have e : J = Icc (sInf J) (sSup J) := eq_Icc_of_connected_compact ⟨⟨s,hsJ⟩,hJv.isPreconnected⟩ hJc
  have hinf : sInf J = s := le_antisymm (csInf_le hJc.bddBelow hsJ) (le_csInf ⟨s,hsJ⟩ low)
  have hle : s ≤ sSup J := le_csSup hJc.bddAbove hsJ
  rw [hinf] at e
  generalize sSup J = b at e hle
  have hch : ch K θ x α = ENNReal.ofReal (b-s) := by
    rw [ch,← hp,σ_mk]; change volume J = _; rw [e,volume_Icc]
  have e1 : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal r * K.indicator 1 (x + r • u (θ+α+π/2)) =
      (Icc 0 (b-s)).indicator (fun r => ENNReal.ofReal r) r := by
    intro r hr
    have hr' : 0 < r := hr
    have iff : x + r • u (θ+α+π/2) ∈ K ↔ r ≤ b-s := by
      rw [← hc,chart_add]
      change s+r ∈ J ↔ _
      rw [e]
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨by linarith,by linarith⟩
    by_cases h1 : r ≤ b-s
    · rw [indicator_of_mem (iff.mpr h1),indicator_of_mem (show r ∈ Icc 0 (b-s) from ⟨hr'.le,h1⟩)]; simp
    · rw [indicator_of_notMem (mt iff.mp h1),
        indicator_of_notMem (show r ∉ Icc 0 (b-s) from fun h => h1 h.2)]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e1,setLIntegral_indicator measurableSet_Icc,
    show (Icc 0 (b-s) ∩ Ioi 0 : Set ℝ) = Ioc 0 (b-s) by
      ext x; simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]; tauto,
    setLIntegral_congr Ioc_ae_eq_Icc,ofReal_interval (f := fun x => x) (sub_nonneg.mpr hle)
      continuous_id (fun _ hx => hx.1),hch,← ENNReal.ofReal_pow (sub_nonneg.mpr hle),integral_id,
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1; ring

/-- Step 1: the integral of the squares of the chords from one point of a side is `2A`. -/
theorem from_point (hK : IsBody K) (hx : x ∈ K) (hh : ⟪x,u θ⟫ = h K θ) :
    ∫⁻ α in Ioo 0 π, ch K θ x α^2 = 2 * volume K := by
  have hKm := hK.measurableSet
  have hu := continuous_u
  have hI : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hKm
  have hp := pi_pos
  have hG : Measurable fun q : ℝ × ℝ => K.indicator (1 : Plane → ℝ≥0∞) (x + q.2 • u q.1) :=
    mcomp hI (Continuous.measurable (by fun_prop))
  have h1 := lintegral_polar (g := fun z => K.indicator (1 : Plane → ℝ≥0∞) (x+z))
    (G := fun φ r => K.indicator (1 : Plane → ℝ≥0∞) (x + r • u φ)) hG
    (fun φ r => by simp only [u_add_two_pi]) (fun φ r _ => rfl)
  rw [lintegral_add_left_eq_self (fun y => K.indicator (1 : Plane → ℝ≥0∞) y) x,
    lintegral_indicator_one hKm] at h1
  have hper : Function.Periodic (fun φ => ∫⁻ r in Ioi 0, ENNReal.ofReal r *
      K.indicator (1 : Plane → ℝ≥0∞) (x + r • u φ)) (2*π) := fun φ => by
    simp only [u_add_two_pi]
  rw [← setLIntegral_shift hper (θ+π/2),
    ← Ico_union_Ico_eq_Ico hp.le (by linarith : π ≤ 2*π),
    lintegral_union measurableSet_Ico Ico_disjoint_Ico_same] at h1
  have h2 : ∫⁻ α in Ico π (2*π), ∫⁻ r in Ioi 0, ENNReal.ofReal r *
      K.indicator (1 : Plane → ℝ≥0∞) (x + r • u (α+(θ+π/2))) = 0 := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ico (a := π) (b := 2*π)).symm]
    refine (setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun α hα => ?_).trans (by simp)
    refine (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun r hr => ?_).trans (by simp)
    have hr' : 0 < r := hr
    have hs : sin α < 0 := by
      have := sin_pos_of_mem_Ioo (x := α-π) ⟨by linarith [hα.1],by linarith [hα.2]⟩
      rw [sin_sub_pi] at this; linarith
    have hn : x + r • u (α+(θ+π/2)) ∉ K := by
      intro hm
      have h1 := inner_le_h hK hm θ
      rw [show α+(θ+π/2) = θ+α+π/2 by ring,inner_add_left,real_inner_smul_left,inner_dir,hh] at h1
      nlinarith
    simp only
    rw [indicator_of_notMem hn,mul_zero]
  rw [h2,add_zero,setLIntegral_congr (Ioo_ae_eq_Ico (a := 0) (b := π)).symm] at h1
  have h3 : ∀ α ∈ Ioo 0 π, ∫⁻ r in Ioi 0, ENNReal.ofReal r *
      K.indicator (1 : Plane → ℝ≥0∞) (x + r • u (α+(θ+π/2))) = 2⁻¹ * ch K θ x α^2 := by
    intro α hα
    rw [← ENNReal.div_eq_inv_mul,← ray hK hx hh hα,show α+(θ+π/2) = θ+α+π/2 by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioo h3,lintegral_const_mul' _ _ (by simp)] at h1
  rw [h1,← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]

/-! ### Step 2: chords counted by lines -/

/-- A side in coordinates. -/
lemma side_chart {F : Set Plane} (hF : F ∈ sides K) : ∃ θ t₁ t₂, t₁ < t₂ ∧ F = face K θ ∧
    F = chart θ (h K θ) '' Icc t₁ t₂ ∧ Metric.diam F = t₂-t₁ := by
  obtain ⟨⟨θ,hθ⟩,x,y,hxy,he⟩ := hF
  have co {z : Plane} (hz : z ∈ F) : chart θ (h K θ) ⟪z,u (θ+π/2)⟫ = z := by
    rw [hθ] at hz
    have := chart_inner θ z
    rwa [hz.2] at this
  have hx : x ∈ F := he ▸ left_mem_segment ℝ x y
  have hy : y ∈ F := he ▸ right_mem_segment ℝ x y
  have key {x y : Plane} (he : F = segment ℝ x y) (hx : x ∈ F) (hy : y ∈ F)
      (hlt : ⟪x,u (θ+π/2)⟫ < ⟪y,u (θ+π/2)⟫) : ∃ θ t₁ t₂, t₁ < t₂ ∧ F = face K θ ∧
      F = chart θ (h K θ) '' Icc t₁ t₂ ∧ Metric.diam F = t₂-t₁ := by
    have im : F = chart θ (h K θ) '' Icc ⟪x,u (θ+π/2)⟫ ⟪y,u (θ+π/2)⟫ := by
      have ex := co hx; have ey := co hy
      generalize ⟪x,u (θ+π/2)⟫ = a at *
      generalize ⟪y,u (θ+π/2)⟫ = b at *
      rw [he,← ex,← ey,← segment_eq_Icc hlt.le]
      have comb (s t : ℝ) (hst : s+t = 1) : chart θ (h K θ) (s • a + t • b) =
          s • chart θ (h K θ) a + t • chart θ (h K θ) b := by
        obtain rfl : t = 1-s := by linarith
        unfold chart; simp only [smul_eq_mul]; module
      ext z; constructor
      · rintro ⟨s,t,hs,ht,hst,rfl⟩
        exact ⟨_,⟨s,t,hs,ht,hst,rfl⟩,comb s t hst⟩
      · rintro ⟨_,⟨s,t,hs,ht,hst,rfl⟩,rfl⟩
        exact ⟨s,t,hs,ht,hst,(comb s t hst).symm⟩
    refine ⟨θ,_,_,hlt,hθ,im,?_⟩
    rw [im,(isometry_chart θ _).diam_image,Real.diam_Icc hlt.le]
  rcases lt_trichotomy ⟪x,u (θ+π/2)⟫ ⟪y,u (θ+π/2)⟫ with hlt|heq|hlt
  · exact key he hx hy hlt
  · exact absurd (by rw [← co hx,← co hy,heq]) hxy
  · exact key (by rw [he,segment_symm]) hy hx hlt

lemma measurable_ch (hK : IsBody K) (θ : ℝ) :
    Measurable fun q : ℝ × Plane => ch K θ q.2 q.1 := by
  have hu := continuous_u
  exact mcomp (mcomp (measurable_σ hK.measurableSet) measurable_mkP)
    (g := fun q : ℝ × Plane => (θ+q.1,⟪q.2,u (θ+q.1)⟫)) (Continuous.measurable (by fun_prop))

/-- Step 2 for one side: `sin α dα dx` corresponds to `μ` on the lines that cross the side. -/
theorem one_side (hK : IsBody K) {t₁ t₂ : ℝ} (hF : IsBody (chart θ (h K θ) '' Icc t₁ t₂)) :
    ∫⁻ α in Ioo 0 π, ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal (sin α) * ch K θ (chart θ (h K θ) t) α =
      ∫⁻ l in meets (chart θ (h K θ) '' Icc t₁ t₂), σ K l ∂μ := by
  let F := chart θ (h K θ) '' Icc t₁ t₂
  have hm : MeasurableSet (meets F) := measurableSet_meets hF
  let g : Line → ℝ≥0∞ := (meets F).indicator (σ K)
  have hg : Measurable g := (measurable_σ hK.measurableSet).indicator hm
  have h1 : ∀ α ∈ Ioo 0 π, ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal (sin α) *
      ch K θ (chart θ (h K θ) t) α = ∫⁻ p, g (mk (α+θ) p) := by
    intro α hα
    have hsin : 0 < sin α := sin_pos_of_mem_Ioo hα
    let k : ℝ → ℝ := fun t => h K θ*cos α + t*sin α
    have hk (t : ℝ) : ⟪chart θ (h K θ) t,u (θ+α)⟫ = k t := by
      rw [inner_u]
      simp only [chart,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u_zero,u_one,cos_add_pi_div_two,
        sin_add_pi_div_two,k]
      rw [cos_add,sin_add]
      linear_combination (h K θ*cos α + t*sin α)*sin_sq_add_cos_sq θ
    have hd (t : ℝ) : HasDerivAt k (sin α) t := by
      have := ((hasDerivAt_id t).mul_const (sin α)).const_add (h K θ*cos α)
      rw [one_mul] at this
      exact this
    have inj : InjOn k (Icc t₁ t₂) := fun a _ b _ hab => by
      have : a*sin α = b*sin α := by simpa [k] using hab
      exact mul_right_cancel₀ hsin.ne' this
    have ch1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun t _ => (hd t).hasDerivWithinAt) inj (fun p => σ K (mk (θ+α) p))
    rw [abs_of_pos hsin] at ch1
    have e : ∀ p, g (mk (α+θ) p) = (k '' Icc t₁ t₂).indicator (fun p => σ K (mk (θ+α) p)) p := by
      intro p
      have iff : mk (θ+α) p ∈ meets F ↔ p ∈ k '' Icc t₁ t₂ := by
        change (lineSet (θ+α) p ∩ F).Nonempty ↔ _
        rw [lineSet_inter_iff,image_image]
        simp only [hk]
      rw [add_comm α θ]
      by_cases hp : p ∈ k '' Icc t₁ t₂
      · rw [indicator_of_mem hp]; exact indicator_of_mem (iff.mpr hp) _
      · rw [indicator_of_notMem hp]; exact indicator_of_notMem (mt iff.mp hp) _
    have hkm : MeasurableSet (k '' Icc t₁ t₂) :=
      (isCompact_Icc.image (by fun_prop : Continuous k)).measurableSet
    simp_rw [e]
    rw [lintegral_indicator hkm,ch1]
    apply lintegral_congr
    intro t
    rw [ch,hk]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,← lintegral_indicator hm,lintegral_μ hg]
  have hper : Function.Periodic (fun α => ∫⁻ p, g (mk α p)) π := fun α => by
    simp only
    rw [← lintegral_neg_eq_self (fun p => g (mk (α+π) p))]
    simp_rw [mk_add_pi]
  have h2 := period pi_pos hper θ 0
  rw [zero_add] at h2
  rw [setLIntegral_congr (Ico_ae_eq_Ioc (a := 0) (b := π)),← h2,setLIntegral_congr Ioo_ae_eq_Ioc]
  have mp := measurePreserving_add_right (volume : Measure ℝ) θ
  rw [← mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight θ).measurableEmbedding
    (fun α => ∫⁻ p, g (mk α p)) (Ioc θ (θ+π))]
  congr 2
  ext x; simp only [mem_preimage,mem_Ioc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- Almost every line that meets the interior of a polygon crosses exactly two sides. -/
theorem crossings {S : Set Plane} (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty) :
    ∑ F ∈ (finite_sides hS).toFinset, ∫⁻ l in meets F, σ (convexHull ℝ S) l ∂μ =
      2 * ∫⁻ l, σ (convexHull ℝ S) l ∂μ := by
  classical
  have hK := isBody_convexHull hS
  have hne : (convexHull ℝ S).Nonempty := hi.mono interior_subset
  set K := convexHull ℝ S
  set T := (finite_sides hS).toFinset
  have hT : ∀ F, F ∈ T ↔ F ∈ sides K := fun F => (finite_sides hS).mem_toFinset
  have hσ := measurable_σ hK.measurableSet
  have hmF : ∀ F ∈ T, MeasurableSet (meets F) := fun F hF =>
    measurableSet_meets (isBody_side hK ((hT F).mp hF))
  have hind : ∀ F ∈ T, Measurable ((meets F).indicator (σ K)) := fun F hF => hσ.indicator (hmF F hF)
  rw [Finset.sum_congr rfl fun F hF => (lintegral_indicator (hmF F hF) _).symm,
    ← lintegral_finsetSum _ hind,← lintegral_const_mul _ hσ,
    lintegral_μ (Finset.measurable_sum _ hind),lintegral_μ (hσ.const_mul 2)]
  apply lintegral_congr_ae
  have hall : ∀ᵐ θ : ℝ, ∀ F ∈ T, ∀ x y, x ≠ y → F = segment ℝ x y → ⟪y - x,u θ⟫ ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro F hF
    obtain ⟨-,a,b,hab,he⟩ := (hT F).1 hF
    filter_upwards [(countable_orthogonal (sub_ne_zero.2 hab.symm)).ae_notMem volume] with θ hθ
    intro x y hxy hFxy h0
    apply hθ
    have h1 : w F θ = 0 := by rw [hFxy,w_segment,h0,abs_zero]
    rw [he,w_segment] at h1
    exact abs_eq_zero.1 h1
  filter_upwards [ae_restrict_of_ae hall] with θ hθ
  apply lintegral_congr_ae
  have hfin : ((fun x => ⟪x,u θ⟫) '' S ∪ {-h K (θ+π),h K θ}).Finite := (hS.image _).union (by simp)
  filter_upwards [hfin.countable.ae_notMem volume] with p hp
  simp only [mem_union,mem_insert_iff,mem_singleton_iff,not_or] at hp
  obtain ⟨hp1,hp2,hp3⟩ := hp
  by_cases hpK : p ∈ Icc (-h K (θ+π)) (h K θ)
  · have hpo : p ∈ Ioo (-h K (θ+π)) (h K θ) :=
      ⟨lt_of_le_of_ne hpK.1 (Ne.symm hp2),lt_of_le_of_ne hpK.2 hp3⟩
    obtain ⟨F₁,hF₁,F₂,hF₂,hne12,hiff⟩ := two_sides hS hi
      (fun x y hxy hs => hθ _ ((hT _).2 hs) x y hxy rfl) hpo hp1
    rw [← Finset.sum_subset (s₁ := {F₁,F₂}) (s₂ := T)]
    · rw [Finset.sum_pair hne12,
        indicator_of_mem (show mk θ p ∈ meets F₁ from (hiff F₁ hF₁).mpr (Or.inl rfl)),
        indicator_of_mem (show mk θ p ∈ meets F₂ from (hiff F₂ hF₂).mpr (Or.inr rfl)),two_mul]
    · intro F hF
      have hF' : F = F₁ ∨ F = F₂ := by simpa using hF
      rw [hT]; rcases hF' with rfl|rfl <;> assumption
    · intro F hF hF'
      rw [hT] at hF
      refine indicator_of_notMem (fun hh => hF' ?_) _
      simpa using (hiff F hF).1 hh
  · have h0 : σ K (mk θ p) = 0 := by
      have : K ∩ (mk θ p).1 = ∅ := by
        rw [← not_nonempty_iff_eq_empty,inter_comm]
        exact fun hh => hpK ((mk_mem_meets hK hne).mp hh)
      rw [σ,this,measure_empty]
    rw [h0,mul_zero]
    refine Finset.sum_eq_zero fun F _ => ?_
    by_cases hF : mk θ p ∈ meets F
    · rw [indicator_of_mem hF,h0]
    · exact indicator_of_notMem hF _

/-! ### Step 3: polygons -/

/-- The square of a number is not negative. -/
lemma square (a : ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b) :
    2 * (ENNReal.ofReal b * a) ≤ a^2 + ENNReal.ofReal (b^2) := by
  rcases eq_or_ne a ∞ with rfl|ha
  · simp
  · obtain ⟨c,hc,rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ a = ENNReal.ofReal c :=
      ⟨a.toReal,ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal ha).symm⟩
    rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_pow hc,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (c-b)]

lemma sin_square (l : ℝ) : ∫⁻ α in Ioo 0 π, ENNReal.ofReal ((l*sin α)^2) =
    ENNReal.ofReal (l^2*(π/2)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Icc,ofReal_interval pi_pos.le (by fun_prop) (fun _ _ => sq_nonneg _)]
  congr 1
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul,integral_sin_sq]
  simp

/-- The integral of the square `(σ - λ sin α)²` over one side, with the mixed term on the left. -/
lemma side_ineq (hK : IsBody K) {F : Set Plane} (hF : F ∈ sides K) {l : ℝ} (hl : 0 ≤ l) :
    2 * (ENNReal.ofReal l * ∫⁻ m in meets F, σ K m ∂μ) ≤
      2 * volume K * ENNReal.ofReal (Metric.diam F) +
        ENNReal.ofReal (l^2*(π/2)) * ENNReal.ofReal (Metric.diam F) := by
  obtain ⟨θ,t₁,t₂,hlt,hface,him,hd⟩ := side_chart hF
  have hFb := isBody_side hK hF
  have hbody := hFb
  rw [him] at hbody
  rw [hd]
  conv_lhs => rw [him,← one_side hK hbody]
  have hcc : Continuous fun t => chart θ (h K θ) t := (isometry_chart θ _).continuous
  have hch : Measurable fun q : ℝ × ℝ => ch K θ (chart θ (h K θ) q.2) q.1 :=
    mcomp (measurable_ch hK θ) (g := fun q : ℝ × ℝ => (q.1,chart θ (h K θ) q.2))
      (measurable_fst.prodMk (hcc.measurable.comp measurable_snd))
  have lhs : 2 * (ENNReal.ofReal l * ∫⁻ α in Ioo 0 π, ∫⁻ t in Icc t₁ t₂,
      ENNReal.ofReal (sin α) * ch K θ (chart θ (h K θ) t) α) =
      ∫⁻ α in Ioo 0 π, ∫⁻ t in Icc t₁ t₂,
        2 * (ENNReal.ofReal (l*sin α) * ch K θ (chart θ (h K θ) t) α) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_congr; intro α
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_congr; intro t
    rw [ENNReal.ofReal_mul hl,mul_assoc]
  rw [lhs]
  calc _ ≤ ∫⁻ α in Ioo 0 π, ∫⁻ t in Icc t₁ t₂,
        (ch K θ (chart θ (h K θ) t) α^2 + ENNReal.ofReal ((l*sin α)^2)) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro α hα
        apply lintegral_mono
        intro t
        exact square _ (mul_nonneg hl (sin_pos_of_mem_Ioo hα).le)
    _ = (∫⁻ α in Ioo 0 π, ∫⁻ t in Icc t₁ t₂, ch K θ (chart θ (h K θ) t) α^2) +
        ∫⁻ α in Ioo 0 π, ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal ((l*sin α)^2) := by
        rw [← lintegral_add_left (Measurable.lintegral_prod_right (hch.pow_const 2))]
        apply lintegral_congr; intro α
        exact lintegral_add_right _ measurable_const
    _ = _ := by
        congr 1
        · rw [lintegral_lintegral_swap (hch.pow_const 2).aemeasurable]
          have : ∀ t ∈ Icc t₁ t₂, ∫⁻ α in Ioo 0 π, ch K θ (chart θ (h K θ) t) α^2 = 2*volume K := by
            intro t ht
            have hm : chart θ (h K θ) t ∈ face K θ := by
              rw [← hface,him]; exact ⟨t,ht,rfl⟩
            exact from_point hK hm.1 hm.2
          rw [setLIntegral_congr_fun measurableSet_Icc this,setLIntegral_const,volume_Icc]
        · simp only [setLIntegral_const,volume_Icc]
          rw [lintegral_mul_const _ (by fun_prop),sin_square]

lemma to_real {l a p x c : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (h1 : 2*(ENNReal.ofReal l*(2*ENNReal.ofReal x)) ≤
      2*ENNReal.ofReal a*ENNReal.ofReal p + ENNReal.ofReal c*ENNReal.ofReal p) :
    2*(l*(2*x)) ≤ 2*a*p+c*p := by
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- Step 3: the inequality for polygons with interior points. -/
theorem polygon {S : Set Plane} (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty) :
    4*π*A (convexHull ℝ S) ≤ P (convexHull ℝ S)^2 := by
  have hK := isBody_convexHull hS
  have hPs := P_polygon hS hi
  have hcr := crossings hS hi
  rw [Santalo.lengths hK] at hcr
  set K := convexHull ℝ S
  set T := (finite_sides hS).toFinset
  have hT : ∀ F, F ∈ T ↔ F ∈ sides K := fun F => (finite_sides hS).mem_toFinset
  have hA : 0 < A K := by
    unfold A
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne' hK.volume_ne_top
  have hp := pi_pos
  have key {l : ℝ} (hl : 0 ≤ l) : 2*(l*(2*(π*A K))) ≤ 2*A K*P K+l^2*(π/2)*P K := by
    have h1 := Finset.sum_le_sum fun F (hF : F ∈ T) => side_ineq hK ((hT F).mp hF) hl
    rw [← Finset.mul_sum,← Finset.mul_sum,hcr,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (fun F _ => Metric.diam_nonneg),← hPs,← ofReal_A hK] at h1
    have hP := P_nonneg hK
    exact to_real hl hA.le hP (by positivity) h1
  have hP : 0 < P K := by
    refine lt_of_le_of_ne (P_nonneg hK) fun h0 => ?_
    have := key (l := 1) zero_le_one
    rw [← h0] at this
    have : 0 < π*A K := by positivity
    linarith
  -- the choice `λ = 4A/P`
  have h := key (l := 4*A K/P K) (by positivity)
  have e1 : 2*(4*A K/P K*(2*(π*A K))) = 2*(8*π*A K^2/P K) := by ring
  have e2 : (4*A K/P K)^2*(π/2)*P K = 8*π*A K^2/P K := by field_simp; ring
  rw [e1,e2] at h
  have h3 : 8*π*A K^2/P K ≤ 2*A K*P K := by linarith
  rw [div_le_iff₀ hP] at h3
  have h4 : 2*A K*(4*π*A K) ≤ 2*A K*P K^2 := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-! ### Step 4: all convex sets -/

/-- Finitely many points of `K` with the hull near to `K`. -/
lemma approx (hK : IsBody K) (hne : K.Nonempty) (n : ℕ) : ∃ S : Set Plane, S.Finite ∧ S.Nonempty ∧
    S ⊆ K ∧ Metric.hausdorffDist (convexHull ℝ S) K ≤ 1/(n+1) := by
  have hε : (0:ℝ) < 1/(n+1) := by positivity
  obtain ⟨S,hSK,hSf,hcov⟩ := hK.1.finite_cover_balls hε
  have hSne : S.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y,hy⟩
  have hsub : convexHull ℝ S ⊆ K := convexHull_min hSK hK.2
  refine ⟨S,hSf,hSne,hSK,Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_⟩
  · intro x hx; exact ⟨x,hsub hx,by rw [dist_self]; exact hε.le⟩
  · intro x hx
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y,subset_convexHull ℝ S hy,(Metric.mem_ball.mp h).le⟩

/-- Certifies `geo.integral.isoperimetric.proof`: `4πA(K) ≤ P(K)²` for every nonempty compact
convex set of the plane. -/
theorem isoperimetric (hK : IsBody K) (hne : K.Nonempty) : 4*π*A K ≤ P K^2 := by
  by_cases hi : (interior K).Nonempty
  swap
  · rw [A_eq_zero hK hi,mul_zero]; positivity
  choose S hSf hSne hSK hd using approx hK hne
  have hb (n) : IsBody (convexHull ℝ (S n)) := isBody_convexHull (hSf n)
  have hn (n) : (convexHull ℝ (S n)).Nonempty := (hSne n).convexHull
  have hlim : Tendsto (fun n => Metric.hausdorffDist (convexHull ℝ (S n)) K) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.hausdorffDist_nonneg) hd tendsto_one_div_add_atTop_nhds_zero_nat
  have hA := tendsto_A hb hK hn hne hlim
  have hP : Tendsto (fun n => P (convexHull ℝ (S n))) atTop (𝓝 (P K)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => abs_P_sub_le (hb n) hK (hn n) hne) ?_
    simpa using hlim.const_mul (2*π)
  have hApos : 0 < A K := by
    unfold A
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne' hK.volume_ne_top
  have hev : ∀ᶠ n in atTop, 4*π*A (convexHull ℝ (S n)) ≤ P (convexHull ℝ (S n))^2 := by
    filter_upwards [hA.eventually (lt_mem_nhds hApos)] with n h
    apply polygon (hSf n)
    by_contra hc
    rw [A_eq_zero (hb n) hc] at h
    exact lt_irrefl _ h
  exact le_of_tendsto_of_tendsto (hA.const_mul (4*π)) (hP.pow 2) hev

end
end Arche.Lessons.IntegralGeometry.Isoperimetric
