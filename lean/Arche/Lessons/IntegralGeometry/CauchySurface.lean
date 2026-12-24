import Arche.Lessons.IntegralGeometry.CauchyMean
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Convex.Measure

/-!
# The mean shadow of a convex polyhedron (`geo.integral.cauchy-surface`)
-/

namespace Arche.Lessons.IntegralGeometry.CauchySurface
open Set Real MeasureTheory Metric Measure CauchyMean
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {ι : Type*} {n : ι → Space} {c : ι → ℝ} {u v : Space}

/-- The intersection of the closed half-spaces `⟨nᵢ,x⟩ ≤ cᵢ`. -/
def poly (n : ι → Space) (c : ι → ℝ) : Set Space := {x | ∀ i, ⟪n i,x⟫ ≤ c i}

/-- The face of the polyhedron in the plane `⟨nᵢ,x⟩ = cᵢ`. -/
def face (n : ι → Space) (c : ι → ℝ) (i : ι) : Set Space := {x ∈ poly n c | ⟪n i,x⟫ = c i}

/-- The shadow of `K` in the direction `u`: its orthogonal projection to the plane `u^⊥`. -/
def shadow (K : Set Space) (u : Space) : Set Space := (ℝ ∙ u)ᗮ.starProjection '' K

/-- The area: the two-dimensional Euclidean Hausdorff measure, which is Lebesgue measure on
every plane. -/
def ar (s : Set Space) : ℝ := (μHE[2] s).toReal

/-- The projection to the plane `u^⊥`, with values in this plane. -/
abbrev pr (u : Space) : Space →L[ℝ] (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto

lemma dim_plane (hu : ‖u‖ = 1) : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := by
  have : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at hu)

lemma pr_val (hu : ‖u‖ = 1) (x : Space) : (pr u x : Space) = x - ⟪u,x⟫ • u := by
  rw [← Submodule.starProjection_apply,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hu]

/-- Two points have the same shadow when they lie on one line in the direction `u`. -/
lemma pr_eq (hu : ‖u‖ = 1) {x y : Space} : pr u x = pr u y ↔ ∃ t : ℝ, x = y + t • u := by
  rw [← Subtype.coe_inj,pr_val hu,pr_val hu]
  constructor
  · intro h
    refine ⟨⟪u,x⟫-⟪u,y⟫,?_⟩
    rw [sub_smul]
    generalize ⟪u,x⟫ = a at h ⊢
    rw [sub_eq_iff_eq_add] at h
    rw [h]; module
  · rintro ⟨t,rfl⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    module

lemma measure_coe (hu : ‖u‖ = 1) (s : Set (ℝ ∙ u)ᗮ) :
    μHE[2] ((↑) '' s : Set Space) = volume s := by
  have hi : Isometry fun x : (ℝ ∙ u)ᗮ => (x:Space) := isometry_subtypeVal
  rw [hi.euclideanHausdorffMeasure_image]
  have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := (ℝ ∙ u)ᗮ)
  rw [dim_plane hu] at this
  exact congrArg (fun m => m s) this

lemma measure_shadow (hu : ‖u‖ = 1) (K : Set Space) : μHE[2] (shadow K u) = volume (pr u '' K) := by
  rw [← measure_coe hu,image_image]; rfl

/-! ### Step 1: the shadow of a part of a plane -/

/-- The projection between the planes `v^⊥` and `u^⊥` multiplies areas by `|⟨v,u⟩|`. -/
lemma factor (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ((pr u).toLinearMap ∘ₗ (ℝ ∙ v)ᗮ.subtype).normDet = |⟪v,u⟫| := by
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr (dim_plane hv))
  set f := (pr u).toLinearMap ∘ₗ (ℝ ∙ v)ᗮ.subtype with hf
  have h := f.normDet_sq_eq_det_gram b
  have hin (x y : (ℝ ∙ v)ᗮ) : ⟪f x,f y⟫ = ⟪x,y⟫ - ⟪u,(x:Space)⟫*⟪u,(y:Space)⟫ := by
    rw [Submodule.coe_inner,Submodule.coe_inner]
    change ⟪(pr u x : Space),(pr u y : Space)⟫ = _
    rw [pr_val hu,pr_val hu]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu]
    rw [real_inner_comm u (x:Space)]; ring
  have hb (i j) : ⟪b i,b j⟫ = if i = j then (1:ℝ) else 0 := b.inner_eq_ite i j
  have hs : ⟪u,(b 0:Space)⟫^2+⟪u,(b 1:Space)⟫^2 = 1-⟪v,u⟫^2 := by
    have h1 := b.sum_sq_inner_left (pr v u)
    have e (i) : ⟪pr v u,b i⟫ = ⟪u,(b i:Space)⟫ := by
      have h0 : ⟪v,(b i:Space)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2
      rw [Submodule.coe_inner,pr_val hv,inner_sub_left,real_inner_smul_left,h0]; ring
    rw [Fin.sum_univ_two,e,e] at h1
    rw [h1,← Submodule.norm_coe,pr_val hv,← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_smul,hu,hv]
    rw [real_inner_comm v u]; rw [mul_pow,norm_eq_abs,sq_abs]
    ring
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.gram_apply,hin,hb] at h
  simp at h
  rw [← abs_of_nonneg f.normDet_nonneg,← sq_eq_sq_iff_abs_eq_abs]
  linear_combination h - hs

/-- A part of the plane `⟨v,x⟩ = d` in coordinates of `v^⊥`. -/
lemma flat (hv : ‖v‖ = 1) {d : ℝ} {s : Set Space} (hs : ∀ x ∈ s, ⟪v,x⟫ = d) :
    s = (fun x : (ℝ ∙ v)ᗮ => d • v + (x:Space)) '' {x | d • v + (x:Space) ∈ s} := by
  ext x; constructor
  · intro hx
    have e : d • v + (pr v x : Space) = x := by rw [pr_val hv,hs x hx]; module
    exact ⟨pr v x,by rw [mem_ofPred_eq,e]; exact hx,e⟩
  · rintro ⟨y,hy,rfl⟩; exact hy

lemma measure_flat (hv : ‖v‖ = 1) (d : ℝ) (s : Set (ℝ ∙ v)ᗮ) :
    μHE[2] ((fun x : (ℝ ∙ v)ᗮ => d • v + (x:Space)) '' s) = volume s := by
  rw [← measure_coe hv,← image_image (fun y => d • v + y) (fun x : (ℝ ∙ v)ᗮ => (x:Space))]
  exact (isometry_add_left (d • v)).euclideanHausdorffMeasure_image _

/-- The shadow of a part `s` of a plane with the unit normal `v` has the area of `s` times
`|⟨v,u⟩|`. -/
theorem flat_shadow (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {d : ℝ} {s : Set Space} (hs : ∀ x ∈ s, ⟪v,x⟫ = d) :
    volume (pr u '' s) = ENNReal.ofReal |⟪v,u⟫| * μHE[2] s := by
  rw [flat hv hs]
  generalize {x : (ℝ ∙ v)ᗮ | d • v + (x:Space) ∈ s} = t
  rw [measure_flat hv,image_image]
  have e : (fun x : (ℝ ∙ v)ᗮ => pr u (d • v + (x:Space))) '' t =
      (fun y => pr u (d • v) + y) '' (((pr u).toLinearMap ∘ₗ (ℝ ∙ v)ᗮ.subtype) '' t) := by
    rw [image_image]; apply image_congr; intro x _; exact map_add _ _ _
  rw [e,image_add_left,measure_preimage_add,← factor hu hv]
  have h := ((pr u).toLinearMap ∘ₗ (ℝ ∙ v)ᗮ.subtype).euclideanHausdorffMeasure_image_eq_normDet_mul_volume t
  have h2 := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := (ℝ ∙ u)ᗮ)
  rw [dim_plane hu] at h2
  rw [dim_plane hv,h2] at h
  exact h

/-! ### Edges -/

/-- Two different half-spaces have different border planes, so two faces meet in a set of
area `0`. -/
lemma edge (hn : ∀ i, ‖n i‖ = 1) (hinj : Function.Injective fun i => (n i,c i))
    {y : Space} (hy : ∀ i, ⟪n i,y⟫ < c i) {i j : ι} (hij : i ≠ j) :
    μHE[2] (face n c i ∩ face n c j) = 0 := by
  rw [flat (hn i) (d := c i) (fun x (hx : x ∈ face n c i ∩ face n c j) => hx.1.2),measure_flat (hn i)]
  let φ : (ℝ ∙ n i)ᗮ →ₗ[ℝ] ℝ := (innerₗ Space (n j)) ∘ₗ (ℝ ∙ n i)ᗮ.subtype
  have hφ (x) : φ x = ⟪n j,(x:Space)⟫ := rfl
  rcases eq_empty_or_nonempty {x : (ℝ ∙ n i)ᗮ | c i • n i + (x:Space) ∈ face n c i ∩ face n c j} with h|h
  · rw [h,measure_empty]
  obtain ⟨x₀,hx₀⟩ := h
  have hker : φ.ker ≠ ⊤ := by
    intro htop
    have hz (x : (ℝ ∙ n i)ᗮ) : ⟪n j,(x:Space)⟫ = 0 := by
      rw [← hφ,← LinearMap.mem_ker,htop]; trivial
    -- the two normals are parallel
    have hp := hz (pr (n i) (n j))
    rw [pr_val (hn i),inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn j,
      real_inner_comm (n i) (n j)] at hp
    have hcj : ⟪n i,n j⟫*c i = c j := by
      have := hx₀.2.2
      rw [inner_add_right,real_inner_smul_right,hz x₀,real_inner_comm] at this
      linarith
    have hnj : n j = ⟪n i,n j⟫ • n i := by
      rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,norm_smul,hn]
      rw [real_inner_comm (n i) (n j),mul_pow,norm_eq_abs,sq_abs]
      linear_combination hp
    generalize ⟪n i,n j⟫ = a at hp hcj hnj
    have ha : (a-1)*(a+1) = 0 := by linear_combination -hp
    rcases mul_eq_zero.mp ha with h1|h1
    · obtain rfl : a = 1 := by linarith
      exact hij (hinj (Prod.ext (by simpa using hnj.symm) (by simpa using hcj)))
    · obtain rfl : a = -1 := by linarith
      have h2 := hy j
      rw [hnj,real_inner_smul_left,← hcj] at h2
      linarith [hy i]
  refine measure_mono_null (t := (AffineSubspace.mk' x₀ φ.ker : Set (ℝ ∙ n i)ᗮ)) ?_
    (addHaar_affineSubspace volume _ fun htop => hker ?_)
  · intro x hx
    rw [SetLike.mem_coe,AffineSubspace.mem_mk',LinearMap.mem_ker,vsub_eq_sub,map_sub,hφ,hφ]
    have h1 := hx.2.2
    have h2 := hx₀.2.2
    rw [inner_add_right] at h1 h2
    linarith
  · rw [← AffineSubspace.direction_mk' x₀ φ.ker,htop,AffineSubspace.direction_top]

/-! ### The two ends of a line through an inner point -/

/-- A ray from an inner point leaves the polyhedron by a face, and by only one face if it does
not meet an edge. -/
lemma exit [Finite ι] (hb : Bornology.IsBounded (poly n c)) (hu : u ≠ 0) {y : Space} (hy : ∀ i, ⟪n i,y⟫ < c i)
    (he : ∀ i j, i ≠ j → ∀ t : ℝ, y + t • u ∉ face n c i ∩ face n c j) :
    ∃ i, ∀ j, (∃ t : ℝ, 0 < t ∧ y + t • u ∈ face n c j) ↔ j = i := by
  have hin (i) (t : ℝ) : ⟪n i,y + t • u⟫ = ⟪n i,y⟫+t*⟪n i,u⟫ := by
    rw [inner_add_right,real_inner_smul_right]
  have hne : {i | 0 < ⟪n i,u⟫}.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    obtain ⟨R,hR⟩ := hb.exists_norm_le
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hR0 : 0 ≤ R := (norm_nonneg y).trans (hR y fun i => (hy i).le)
    let t := (R+‖y‖+1)/‖u‖
    have ht : 0 ≤ t := by positivity
    have hm : y + t • u ∈ poly n c := fun i => by
      have : ⟪n i,u⟫ ≤ 0 := by
        by_contra h; push Not at h
        exact (hc ▸ (show i ∈ {i | 0 < ⟪n i,u⟫} from h) : i ∈ (∅ : Set ι))
      rw [hin]; nlinarith [hy i]
    have h1 := hR _ hm
    have h2 : ‖t • u‖ ≤ ‖y + t • u‖+‖y‖ := by
      calc _ = ‖(y + t • u) - y‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul,norm_of_nonneg ht,show t*‖u‖ = R+‖y‖+1 from div_mul_cancel₀ _ hu'.ne'] at h2
    linarith
  obtain ⟨i,hi,hmin⟩ := Set.exists_min_image _ (fun i => (c i-⟪n i,y⟫)/⟪n i,u⟫) (toFinite _) hne
  have hi' : 0 < ⟪n i,u⟫ := hi
  let t := (c i-⟪n i,y⟫)/⟪n i,u⟫
  have ht : 0 < t := div_pos (by linarith [hy i]) hi'
  have hti : t*⟪n i,u⟫ = c i-⟪n i,y⟫ := div_mul_cancel₀ _ hi'.ne'
  have hface : y + t • u ∈ face n c i := by
    refine ⟨fun j => ?_,by rw [hin]; linarith⟩
    rw [hin]
    rcases le_or_gt ⟪n j,u⟫ 0 with h|h
    · nlinarith [hy j]
    · have := (le_div_iff₀ h).mp (hmin j h)
      change t*_ ≤ _ at this
      linarith
  refine ⟨i,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨s,hs,hj⟩
    by_contra hji
    have h1 := hj.2
    rw [hin] at h1
    have h2 : 0 < ⟪n j,u⟫ := by
      by_contra h; push Not at h
      nlinarith [hy j]
    -- each of the two points lies in the polyhedron, so the parameters agree
    have h3 := hj.1 i
    have h4 := hface.1 j
    rw [hin] at h3 h4
    have h5 : s ≤ t := le_of_mul_le_mul_right (by linarith) hi'
    have h6 : t ≤ s := le_of_mul_le_mul_right (by linarith) h2
    obtain rfl : s = t := le_antisymm h5 h6
    exact he j i hji _ ⟨hj,hface⟩
  · rintro rfl; exact ⟨t,ht,hface⟩

/-- Every point of the shadow which is not an exception has exactly two sources. -/
lemma two_sources [Fintype ι] (hb : Bornology.IsBounded (poly n c)) (hu : ‖u‖ = 1) {y : Space}
    (hy : ∀ i, ⟪n i,y⟫ < c i)
    (he : ∀ i j, i ≠ j → pr u y ∉ pr u '' (face n c i ∩ face n c j)) :
    ∑ i, (pr u '' face n c i).indicator (1 : (ℝ ∙ u)ᗮ → ℝ≥0∞) (pr u y) = 2 := by
  classical
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have he' (i j) (hij : i ≠ j) (t : ℝ) : y + t • u ∉ face n c i ∩ face n c j := fun h =>
    he i j hij ⟨_,h,(pr_eq hu).mpr ⟨t,rfl⟩⟩
  obtain ⟨i,hi⟩ := exit hb hu0 hy he'
  obtain ⟨j,hj⟩ := exit hb (neg_ne_zero.mpr hu0) hy (fun i j hij t => by
    rw [smul_neg,← neg_smul]; exact he' i j hij (-t))
  have hpos {k} {t : ℝ} (h : y + t • u ∈ face n c k) : 0 < t*⟪n k,u⟫ := by
    have := h.2; rw [inner_add_right,real_inner_smul_right] at this; linarith [hy k]
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨t,ht,h1⟩ := (hi i).mpr rfl
    obtain ⟨s,hs,h2⟩ := (hj i).mpr rfl
    rw [smul_neg,← neg_smul] at h2
    have a := hpos h1; have b := hpos h2
    have a' := (mul_pos_iff_of_pos_left ht).mp a
    nlinarith
  have iff (k) : pr u y ∈ pr u '' face n c k ↔ k = i ∨ k = j := by
    rw [← hi k,← hj k]
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨t,rfl⟩ := (pr_eq hu).mp hxy
      have h0 : t ≠ 0 := by rintro rfl; have := hpos hx; simp at this
      rcases h0.lt_or_gt with h|h
      · right; refine ⟨-t,by linarith,?_⟩; rw [smul_neg,neg_smul,neg_neg]; exact hx
      · left; exact ⟨t,h,hx⟩
    · rintro (⟨t,-,h⟩|⟨t,-,h⟩)
      · exact ⟨_,h,(pr_eq hu).mpr ⟨t,rfl⟩⟩
      · exact ⟨_,h,(pr_eq hu).mpr ⟨-t,by rw [smul_neg,neg_smul]⟩⟩
  have h1 (k) : (pr u '' face n c k).indicator (1 : (ℝ ∙ u)ᗮ → ℝ≥0∞) (pr u y) =
      if k ∈ ({i,j} : Finset ι) then 1 else 0 := by
    by_cases hk : k = i ∨ k = j
    · rw [indicator_of_mem ((iff k).mpr hk),ite_eq_left (by simpa using hk)]; rfl
    · rw [indicator_of_notMem (mt (iff k).mp hk),ite_eq_right (by simpa using hk)]
  simp_rw [h1]
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_pair hij]
  norm_num

/-! ### Part (a) -/

lemma isClosed_poly : IsClosed (poly n c) := by
  have : poly n c = ⋂ i, {x | ⟪n i,x⟫ ≤ c i} := by ext x; simp [poly]
  rw [this]; exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma isCompact_face (hb : Bornology.IsBounded (poly n c)) (i : ι) : IsCompact (face n c i) :=
  (isCompact_of_isClosed_isBounded isClosed_poly hb).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

lemma convex_poly : Convex ℝ (poly n c) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc _ ≤ a*c i+b*c i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = c i := by rw [← add_mul,hab,one_mul]

/-- An interior point satisfies every inequality strictly. -/
lemma strict (hn : ∀ i, ‖n i‖ = 1) {y : Space} (hy : y ∈ interior (poly n c)) (i : ι) :
    ⟪n i,y⟫ < c i := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have h1 := h (show y + (ε/2) • n i ∈ ball y ε by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_smul,hn,mul_one,norm_of_nonneg (by positivity)]
    linarith) i
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at h1
  linarith

/-- A line through a point inside the shadow contains an inner point of `K`. -/
lemma inner_source {K : Set Space} (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    {z : (ℝ ∙ u)ᗮ} (hz : z ∈ interior (pr u '' K)) : ∃ y ∈ interior K, pr u y = z := by
  obtain ⟨y₀,hy₀⟩ := hi
  have hc : ContinuousAt (fun s : ℝ => z + s • (z - pr u y₀)) 0 := by fun_prop
  have hev := hc.preimage_mem_nhds (t := pr u '' K) (by
    simpa using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨x,hx,hxz⟩ := h (show ε/2 ∈ ball (0:ℝ) ε by
    rw [mem_ball_zero_iff,norm_of_nonneg (by positivity)]; linarith)
  have hs : (0:ℝ) < 1+ε/2 := by positivity
  refine ⟨((ε/2)/(1+ε/2)) • y₀ + (1/(1+ε/2)) • x,
    hK.combo_interior_self_mem_interior hy₀ hx (by positivity) (by positivity) (by field_simp; ring),?_⟩
  rw [map_add,map_smul,map_smul,hxz]
  match_scalars <;> field_simp
  ring

theorem double [Fintype ι] (hn : ∀ i, ‖n i‖ = 1) (hinj : Function.Injective fun i => (n i,c i))
    (hb : Bornology.IsBounded (poly n c)) (hi : (interior (poly n c)).Nonempty) (hu : ‖u‖ = 1) :
    2 * μHE[2] (shadow (poly n c) u) = ∑ i, ENNReal.ofReal |⟪n i,u⟫| * μHE[2] (face n c i) := by
  have hKc : IsCompact (pr u '' poly n c) :=
    (isCompact_of_isClosed_isBounded isClosed_poly hb).image (pr u).continuous
  have hF (i) : MeasurableSet (pr u '' face n c i) :=
    ((isCompact_face hb i).image (pr u).continuous).measurableSet
  rw [measure_shadow hu]
  obtain ⟨y₀,hy₀⟩ := id hi
  have key : ∀ᵐ z : (ℝ ∙ u)ᗮ, ∑ i, (pr u '' face n c i).indicator (1 : (ℝ ∙ u)ᗮ → ℝ≥0∞) z =
      2 * (pr u '' poly n c).indicator 1 z := by
    have h1 : ∀ᵐ z : (ℝ ∙ u)ᗮ, ∀ i j, i ≠ j → z ∉ pr u '' (face n c i ∩ face n c j) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact .of_forall fun z h => absurd hij h
      have h0 : volume (pr u '' (face n c i ∩ face n c j)) = 0 := by
        rw [flat_shadow hu (hn i) (d := c i) (fun x (hx : x ∈ face n c i ∩ face n c j) => hx.1.2),
          edge hn hinj (strict hn hy₀) hij,mul_zero]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with z hz _
      exact hz
    have hconv : Convex ℝ (pr u '' poly n c) := convex_poly.linear_image (pr u).toLinearMap
    filter_upwards [h1,measure_eq_zero_iff_ae_notMem.mp (hconv.addHaar_frontier volume)] with z hz hfr
    by_cases hzK : z ∈ pr u '' poly n c
    · have hzi : z ∈ interior (pr u '' poly n c) := by
        by_contra hc
        exact hfr ⟨subset_closure hzK,hc⟩
      obtain ⟨y,hy,rfl⟩ := inner_source convex_poly hi hzi
      rw [two_sources hb hu (strict hn hy) hz,indicator_of_mem hzK]; simp
    · rw [indicator_of_notMem hzK,mul_zero]
      refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hzK ?_) _
      exact image_mono (fun x (hx : x ∈ face n c i) => hx.1) h
  have h2 := lintegral_congr_ae key
  rw [lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hF i)),
    lintegral_const_mul _ (measurable_one.indicator hKc.measurableSet),
    lintegral_indicator_one hKc.measurableSet] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_one (hF i),flat_shadow hu (hn i) (d := c i) (fun x (hx : x ∈ face n c i) => hx.2)]

/-- A bounded part of a plane has finite area. -/
lemma face_finite (hn : ∀ i, ‖n i‖ = 1) (hb : Bornology.IsBounded (poly n c)) (i : ι) :
    μHE[2] (face n c i) ≠ ∞ := by
  have h := flat_shadow (hn i) (hn i) (d := c i) (s := face n c i) (fun x (hx : x ∈ face n c i) => hx.2)
  rw [real_inner_self_eq_norm_sq,hn i] at h
  simp only [one_pow,abs_one,ENNReal.ofReal_one,one_mul] at h
  rw [← h]
  exact ((isCompact_face hb i).image (pr (n i)).continuous).measure_lt_top.ne

/-- Part (a). -/
theorem one_direction [Fintype ι] (hn : ∀ i, ‖n i‖ = 1) (hinj : Function.Injective fun i => (n i,c i))
    (hb : Bornology.IsBounded (poly n c)) (hi : (interior (poly n c)).Nonempty) (hu : ‖u‖ = 1) :
    ar (shadow (poly n c) u) = 1/2 * ∑ i, ar (face n c i) * |⟪n i,u⟫| := by
  have h := congrArg ENNReal.toReal (double hn hinj hb hi hu)
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (face_finite hn hb i))] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofNat] at h
  unfold ar
  simp_rw [mul_comm _ |⟪_,u⟫|]
  linarith

/-- Certifies `geo.integral.cauchy-surface.proof`. For a bounded polyhedron `K` with interior
points, given by finitely many different half-spaces `⟨nᵢ,x⟩ ≤ cᵢ` with unit vectors `nᵢ`:
(a) the area of every shadow is `½ ∑ aᵢ|⟨nᵢ,u⟩|`; (b) the mean of these areas over the unit
sphere, which has the measure `4π`, is a quarter of the area `S = ∑ aᵢ` of the surface. -/
theorem cauchy [Fintype ι] (hn : ∀ i, ‖n i‖ = 1) (hinj : Function.Injective fun i => (n i,c i))
    (hb : Bornology.IsBounded (poly n c)) (hi : (interior (poly n c)).Nonempty) :
    (∀ u : Space, ‖u‖ = 1 →
      ar (shadow (poly n c) u) = 1/2 * ∑ i, ar (face n c i) * |⟪n i,u⟫|) ∧
    area.real univ = 4*π ∧
    1/(4*π) * ∫ u : sphere (0 : Space) 1, ar (shadow (poly n c) u) ∂area =
      (∑ i, ar (face n c i))/4 := by
  refine ⟨fun u hu => one_direction hn hinj hb hi hu,area_univ,?_⟩
  have h1 (u : sphere (0 : Space) 1) : ar (shadow (poly n c) u) =
      1/2 * ∑ i, ar (face n c i) * |⟪n i,u.1⟫| :=
    one_direction hn hinj hb hi (by simp)
  simp_rw [h1]
  have hint (i) : Integrable (fun u : sphere (0 : Space) 1 => ar (face n c i) * |⟪n i,u.1⟫|) area :=
    (by fun_prop : Continuous fun u : sphere (0 : Space) 1 => ar (face n c i) * |⟪n i,u.1⟫|)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hint i]
  simp_rw [integral_const_mul,mean (hn _)]
  rw [← Finset.sum_mul]
  field_simp

end
end Arche.Lessons.IntegralGeometry.CauchySurface
