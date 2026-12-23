import Mathlib.Geometry.Manifold.PartitionOfUnity
import Arche.Lessons.Surfaces.FirstVariation
import Arche.Lessons.Surfaces.GeodesicEquation

/-! # Shortest curves on a surface

Part (b) of `geo.surfaces.geodesics` for a patch on `U` and a curve on `[a,b]`, and the whole
statement. The chart and the curve are extended to the plane and to the line first; the
extensions are constructed here. -/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace Manifold ContDiff
namespace Arche.Lessons.Surfaces.Geodesics
open Patch GeodesicEquation

/-- The Euclidean length in the parameter plane. -/
def norm2 (q : Q) : ℝ := √(q.1^2+q.2^2)

/-- The length of a curve on `[a,b]`, with one-sided derivatives at the ends. -/
def length (a b : ℝ) (γ : ℝ → W) : ℝ := ∫ t in a..b, ‖D (Icc a b) γ t‖

/-- No curve `X ∘ y` with two continuous derivatives, the same end points and `|y - c| < ε` is
shorter than `X ∘ c`. -/
def IsShortest (U : Set Q) (X : Q → W) (a b ε : ℝ) (c : ℝ → Q) : Prop :=
  ∀ y : ℝ → Q, ContDiffOn ℝ 2 y (Icc a b) → MapsTo y (Icc a b) U → y a = c a → y b = c b →
    (∀ t ∈ Icc a b, norm2 (y t - c t) < ε) → length a b (X ∘ c) ≤ length a b (X ∘ y)

/-- A primitive of a continuous function on the line that extends a given one on `[a,b]`. -/
lemma primitive {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {a b : ℝ} (hab : a < b) {f : ℝ → B} (df : DifferentiableOn ℝ f (Icc a b)) {g : ℝ → B}
    (cg : Continuous g) (e : EqOn g (derivWithin f (Icc a b)) (Icc a b)) :
    ∃ F : ℝ → B, (∀ t, HasDerivAt F (g t) t) ∧ EqOn F f (Icc a b) := by
  let F (t : ℝ) := f a + ∫ s in a..t, g s
  have dF (t) : HasDerivAt F (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).const_add _
  refine ⟨F,dF,eq_of_derivWithin_eq
    (fun t _ => (dF t).differentiableAt.differentiableWithinAt) df (fun t ht => ?_) (by simp [F])⟩
  have ht' := Ico_subset_Icc_self ht
  rw [(dF t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht'),e ht']

/-- A curve with two continuous derivatives on `[a,b]` extends to the line: extend the second
derivative by constants and integrate twice. -/
lemma extendCurve {a b : ℝ} (hab : a < b) {c : ℝ → Q} (cc : ContDiffOn ℝ 2 c (Icc a b)) :
    ∃ f : ℝ → Q, ContDiff ℝ 2 f ∧ EqOn f c (Icc a b) := by
  have ud := uniqueDiffOn_Icc hab
  have c1 : ContDiffOn ℝ 1 (D (Icc a b) c) (Icc a b) := cc.derivWithin ud (by norm_num)
  have c2 : ContinuousOn (D (Icc a b) (D (Icc a b) c)) (Icc a b) :=
    c1.continuousOn_derivWithin ud le_rfl
  let g : ℝ → Q := IccExtend hab.le ((Icc a b).domRestrict (D (Icc a b) (D (Icc a b) c)))
  have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp c2).Icc_extend'
  obtain ⟨f',d',e'⟩ := primitive hab (c1.differentiableOn one_ne_zero) cg
    (fun t ht => IccExtend_of_mem hab.le _ ht)
  obtain ⟨f,d,e⟩ := primitive hab (cc.differentiableOn (by norm_num))
    (continuous_iff_continuousAt.mpr fun t => (d' t).continuousAt) e'
  refine ⟨f,?_,e⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,
    show deriv f = f' from funext fun t => (d t).deriv,contDiff_one_iff_deriv,
    show deriv f' = g from funext fun t => (d' t).deriv]
  exact ⟨fun t => (d t).differentiableAt,by simp,fun t => (d' t).differentiableAt,cg⟩

/-- A patch agrees near a compact subset `K` of `U` with a map on the whole plane that has two
continuous derivatives: multiply by a smooth function that is `1` near `K` and `0` near the
complement of `U`. -/
lemma extendChart {U : Set Q} {X : Q → W} (h : IsPatch U X) {K : Set Q} (hK : IsCompact K)
    (sub : K ⊆ U) : ∃ (Z : Q → W) (Ω : Set Q), ContDiff ℝ 2 Z ∧ IsOpen Ω ∧ K ⊆ Ω ∧ Ω ⊆ U ∧
      EqOn Z X Ω := by
  obtain ⟨f,f0,f1,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Q) (n := 2)
    h.isOpen.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr sub)
  have cf : ContDiff ℝ 2 f := f.contMDiff.contDiff
  obtain ⟨Ω,op,kΩ,hΩ⟩ := mem_nhdsSet_iff_exists.mp f1
  refine ⟨fun q => f q • X q,Ω ∩ U,contDiff_iff_contDiffAt.mpr fun q => ?_,op.inter h.isOpen,
    subset_inter kΩ sub,inter_subset_right,fun q hq => ?_⟩
  · by_cases hq : q ∈ U
    · exact cf.contDiffAt.smul ((h.at_point hq).of_le (by norm_num))
    · apply (contDiffAt_const (c := (0:W))).congr_of_eventuallyEq
      filter_upwards [eventually_nhdsSet_iff_forall.mp f0 q hq] with r hr
      rw [hr,zero_smul]
  · have : f q = 1 := hΩ hq.1
    simp only [this,one_smul]

lemma agree {a b : ℝ} (hab : a < b) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : ℝ → B} (df : Differentiable ℝ f) (e : EqOn f g (Icc a b)) :
    EqOn (deriv f) (D (Icc a b) g) (Icc a b) := fun t ht => by
  rw [← (df t).derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact derivWithin_congr e (e ht)

lemma sameLength {a b : ℝ} (hab : a < b) {f g : ℝ → W} (df : Differentiable ℝ f)
    (e : EqOn f g (Icc a b)) : FirstVariation.length f a b = length a b g := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab.le] at ht
  simp only [agree hab df e ht]

/-- geo.surfaces.geodesics.proof, step 3: part (b). -/
theorem shortest {U : Set Q} {X : Q → W} (h : IsPatch U X) {a b : ℝ} (hab : a < b) {c : ℝ → Q}
    (cc : ContDiffOn ℝ 2 c (Icc a b)) (mc : MapsTo c (Icc a b) U) {ρ ε : ℝ} (hρ : 0 < ρ)
    (unit : ∀ t ∈ Icc a b, ‖D (Icc a b) (X ∘ c) t‖ = ρ) (hε : 0 < ε)
    (minim : IsShortest U X a b ε c) : IsGeodesic U X (Icc a b) c := by
  refine ⟨cc,mc,fun t ht => ?_⟩
  obtain ⟨f,cf,ef⟩ := extendCurve hab cc
  obtain ⟨Z,Ω,cZ,op,kΩ,ΩU,eZ⟩ := extendChart h (isCompact_Icc.image_of_continuousOn cc.continuousOn)
    (image_subset_iff.mpr mc)
  have inside (s) (hs : s ∈ Icc a b) : f s ∈ Ω := ef hs ▸ kΩ (mem_image_of_mem c hs)
  have dz {y : ℝ → Q} (cy : ContDiff ℝ 2 y) : Differentiable ℝ (Z ∘ y) :=
    (cZ.comp cy).differentiable (by norm_num)
  have eq : EqOn (Z ∘ f) (X ∘ c) (Icc a b) := fun s hs =>
    (eZ (inside s hs)).trans (congrArg X (ef hs))
  have vel := agree hab (dz cf) eq
  have key := FirstVariation.shortest Z f cZ cf Ω op inside ρ (ε/2) hρ (by positivity) hab
    (fun s hs => by rw [vel hs]; exact unit s hs) (fun y cy ya yb near => by
      rw [sameLength hab (dz cf) eq,
        sameLength hab (dz cy) (g := X ∘ y) fun s hs => eZ (near s hs).1]
      refine minim y cy.contDiffOn (fun s hs => ΩU (near s hs).1)
        (ya.trans (ef (left_mem_Icc.mpr hab.le))) (yb.trans (ef (right_mem_Icc.mpr hab.le))) ?_
      intro s hs
      have n := (near s hs).2
      rw [ef hs,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at n
      rw [norm2,Real.sqrt_lt' hε]
      have p := sq_lt_sq' (by linarith [abs_nonneg (y s - c s).1]) n.1
      have q := sq_lt_sq' (by linarith [abs_nonneg (y s - c s).2]) n.2
      rw [sq_abs] at p q
      nlinarith) t ht
  have acc : deriv (deriv (Z ∘ f)) t = D (Icc a b) (D (Icc a b) (X ∘ c)) t :=
    agree hab ((ContDiff.deriv' (n := 1) ((cZ.comp cf).of_le (by norm_num))).differentiable
      one_ne_zero) vel ht
  have chart : fderiv ℝ Z (f t) = fderiv ℝ X (c t) := by
    rw [(eZ.eventuallyEq_of_mem (op.mem_nhds (inside t ht))).fderiv_eq,ef ht]
  rw [acc,chart] at key
  exact (multiple h (mc ht) _).mpr ⟨key (1,0),key (0,1)⟩

/-- geo.surfaces.geodesics.proof. For a patch: (a) a geodesic has constant speed; (b) a shortest
curve with constant positive speed is a geodesic; (c) for every point and every initial velocity
there is an interval around `0` with exactly one geodesic, and the condition of a geodesic is a
system in `E, F, G` and their first derivatives. -/
theorem geodesics {U : Set Q} {X : Q → W} (h : IsPatch U X) :
    (∀ (I : Set ℝ) (c : ℝ → Q), OrdConnected I → I.Nontrivial → IsGeodesic U X I c →
      ∃ ρ : ℝ, ∀ t ∈ I, ‖D I (X ∘ c) t‖ = ρ) ∧
    (∀ (a b : ℝ) (c : ℝ → Q), a < b → ContDiffOn ℝ 2 c (Icc a b) → MapsTo c (Icc a b) U →
      (∃ ρ > 0, ∀ t ∈ Icc a b, ‖D (Icc a b) (X ∘ c) t‖ = ρ) →
      (∃ ε > 0, IsShortest U X a b ε c) → IsGeodesic U X (Icc a b) c) ∧
    (∀ p ∈ U, ∀ w : Q, ∃ ε > 0, ∃ c : ℝ → Q,
      (IsGeodesic U X (Ioo (-ε) ε) c ∧ c 0 = p ∧ deriv c 0 = w) ∧
      ∀ y : ℝ → Q, IsGeodesic U X (Ioo (-ε) ε) y → y 0 = p → deriv y 0 = w →
        EqOn y c (Ioo (-ε) ε)) ∧
    (∀ (I : Set ℝ) (c : ℝ → Q), OrdConnected I → I.Nontrivial → ContDiffOn ℝ 2 c I →
      MapsTo c I U → (IsGeodesic U X I c ↔
        ∀ t ∈ I, D I (D I c) t = (field (E X) (F X) (G X) (c t,D I c t)).2)) := by
  refine ⟨fun I c hI nt g => ?_,?_,fun p hp w => initial h hp w,fun I c hI nt cc mc => ?_⟩
  · obtain ⟨s,hs⟩ := nt.nonempty
    exact ⟨_,fun t ht => speed h (unique hI nt) g.smooth g.inside hI g.normal ht hs⟩
  · rintro a b c hab cc mc ⟨ρ,hρ,unit⟩ ⟨ε,hε,minim⟩
    exact shortest h hab cc mc hρ unit hε minim
  · have s {t} (ht : t ∈ I) := system h (unique hI nt) cc mc ht
    exact ⟨fun g t ht => (s ht).mp (g.normal t ht),fun g => ⟨cc,mc,fun t ht => (s ht).mpr (g t ht)⟩⟩

end Arche.Lessons.Surfaces.Geodesics
