import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sector
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal
import Arche.Lessons.Potential.Reflection

/-! The reflection principle on the punctured disc. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ReflectDisc

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared Frames Sector Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open InnerProductSpace Arche.Lessons.Potential.Reflection Arche.Lessons.Potential.Ball


abbrev coords := Complex.orthonormalBasisOneI.repr
def reflectI : ℂ ≃ₗᵢ[ℝ] ℂ := coords.trans ((iso 0).trans coords.symm)
def punctured (R : ℝ) : Set Plane := ball 0 R \ {0}

variable {R : ℝ} {w : ℂ → ℝ} {z : ℂ} {x : Plane}

lemma coord_re (x : Plane) : (coords.symm x).re = x 0 := by
  simp [coords, Complex.orthonormalBasisOneI_repr_symm_apply]

lemma re_coord (z : ℂ) : coords z 0 = z.re := by
  simp [coords]

lemma in_disc : coords.symm x ∈ disc R ↔ x ∈ punctured R := by
  simp only [disc, punctured, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff,
    LinearIsometryEquiv.norm_map, EmbeddingLike.map_eq_zero_iff]

lemma coords_in : coords z ∈ punctured R ↔ z ∈ disc R := by
  simp [disc, punctured]

lemma reflected_re (z : ℂ) : (reflectI z).re = -z.re := by
  change (coords.symm (s 0 (coords z))).re = -z.re
  rw [coord_re, sj, re_coord]

lemma reflect_disc : reflectI z ∈ disc R ↔ z ∈ disc R := by
  simp [disc]

lemma punctured_symm (R : ℝ) : s 0 '' punctured R = punctured R := by
  have t (x : Plane) : s 0 x ∈ punctured R ↔ x ∈ punctured R := by
    change iso 0 x ∈ punctured R ↔ _
    simp [punctured]
  exact Subset.antisymm (image_subset_iff.mpr fun _ h => (t _).mpr h)
    fun x hx => ⟨s 0 x,(t _).mpr hx,ss _ _⟩

def extend (w : ℂ → ℝ) (z : ℂ) : ℝ := if 0 ≤ z.re then w z else -w (reflectI z)

lemma agrees (w : ℂ → ℝ) {z : ℂ} (h : 0 < z.re) : extend w =ᶠ[𝓝 z] w := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)] with y hy
  simp [extend, show 0 ≤ y.re from le_of_lt hy]

lemma other_half (w : ℂ → ℝ) {z : ℂ} (h : z.re < 0) :
    extend w =ᶠ[𝓝 z] -(w ∘ reflectI) := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h)] with y hy
  simp [extend, show ¬ 0 ≤ y.re from not_le_of_gt hy]

lemma harm_linear {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (b : OrthonormalBasis (Fin 2) ℝ X) (e : X ≃ₗᵢ[ℝ] Y) {f : Y → ℝ} {x : X}
    (h : HarmonicAt f (e x)) : HarmonicAt (f ∘ e) x := by
  have eq : frame 0 e = e := by ext; simp [frame]
  exact eq ▸ frame_harm b 0 e (f := f) (x := x) (by rwa [eq])

/-- Apply the two sides and diameter steps of the reflection theorem
with coordinate 0 (the real axis coordinate) as the normal. -/
theorem reflect_harm (c : ContinuousOn w (halfCl R)) (h : HarmonicOnNhd w (half R))
    (d : ∀ z ∈ disc R, z.re = 0 → w z = 0) :
    HarmonicOnNhd (extend w) (disc R) := by
  let f := w ∘ coords.symm
  have op : IsOpen (punctured R) := isOpen_ball.sdiff isClosed_singleton
  have oh : IsOpen {x ∈ punctured R | 0 < x 0} :=
    op.inter (isOpen_lt (continuous_const (y := (0 : ℝ))) (coordCont 0))
  have cf : ContinuousOn f {x ∈ punctured R | 0 ≤ x 0} := by
    apply c.comp coords.symm.continuous.continuousOn
    intro x hx
    exact ⟨in_disc.mpr hx.1, by rw [coord_re]; exact hx.2⟩
  have hf : Pde.MeanValue.Harm {x ∈ punctured R | 0 < x 0} f := by
    apply (harmIff oh).mpr
    intro x hx
    exact harm_linear axes coords.symm (h _ ⟨in_disc.mpr hx.1, by rw [coord_re]; exact hx.2⟩)
  have df : ∀ x ∈ punctured R, x 0 = 0 → f x = 0 :=
    fun x hx z => d _ (in_disc.mpr hx) ((coord_re x).trans z)
  have H : Pde.MeanValue.Harm (punctured R) (cont 0 f) := by
    have H' := sides op (punctured_symm R) hf
    intro x hx
    rcases lt_trichotomy (x 0) 0 with l|m|r
    · exact H'.2 _ ⟨hx,l⟩
    · obtain ⟨ρ,p,t⟩ := plane (by norm_num) op (punctured_symm R) cf hf df hx m
      exact t _ (mem_ball_self p)
    · exact H'.1 _ ⟨hx,r⟩
  have E : extend w = cont 0 f ∘ coords := by
    ext z
    change (if 0 ≤ z.re then w z else -w (coords.symm (s 0 (coords z)))) =
      if 0 ≤ coords z 0 then w (coords.symm (coords z)) else -w (coords.symm (s 0 (coords z)))
    rw [re_coord, LinearIsometryEquiv.symm_apply_apply]
  rw [E]
  exact fun z hz => harm_linear Complex.orthonormalBasisOneI coords
    ((harmIff op).mp H _ (coords_in.mpr hz))


lemma avoid_diameter : ∀ᵐ z : ℂ, z.re ≠ 0 := by
  apply ae_iff.mpr
  simp only [not_not]
  change volume (LinearMap.ker Complex.reLm : Set ℂ) = 0
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro h
  have b := DFunLike.congr_fun h (1 : ℂ)
  simp at b

lemma gamma_agree {a b : ℂ → ℝ} (h : a =ᶠ[𝓝 z] b) : γ a z = γ b z := by
  rw [γ, γ, h.fderiv_eq]

lemma gamma_reflect (w : ℂ → ℝ) (hz : z.re < 0) :
    ‖γ (extend w) z‖ = ‖γ w (reflectI z)‖ := by
  rw [gamma_agree (other_half w hz)]
  have t : γ (-(w ∘ reflectI)) z = -γ (w ∘ reflectI) z := by
    simp [γ, fderiv_neg, neg_sub]
    ring
  have e : frame 0 reflectI = reflectI := by ext; simp [frame]
  rw [t, norm_neg, norm_gamma, norm_gamma]
  simpa only [e] using norm_grad_frame w 0 reflectI z

lemma reflect_energy (h : IntegrableOn (fun z => ‖γ w z‖ ^ 2) (half R)) :
    IntegrableOn (fun z => ‖γ (extend w) z‖ ^ 2) (disc R) := by
  have set : disc R =ᵐ[volume] (half R ∪ reflectI ⁻¹' half R) := by
    filter_upwards [avoid_diameter] with z hz
    change z ∈ disc R ↔ z ∈ half R ∨ reflectI z ∈ half R
    simp only [half, mem_ofPred_eq, reflect_disc, reflected_re, neg_pos, ← and_or_left]
    exact (and_iff_left (lt_or_gt_of_ne hz.symm)).symm
  apply IntegrableOn.congr_set_ae _ set
  apply integrableOn_union.mpr
  constructor
  · apply h.congr
    filter_upwards [ae_restrict_mem (half_open _).measurableSet] with z hz
    rw [gamma_agree (agrees w hz.2)]
  · have j := (reflectI.measurePreserving.integrableOn_comp_preimage
      reflectI.toHomeomorph.measurableEmbedding).mpr h
    apply j.congr
    filter_upwards [ae_restrict_mem ((half_open _).measurableSet.preimage
      reflectI.continuous.measurable)] with z hz
    have t : 0 < (reflectI z).re := hz.2
    rw [reflected_re, neg_pos] at t
    rw [gamma_reflect w t]; rfl

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ReflectDisc
