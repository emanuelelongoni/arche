import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.OrbitForms
import Arche.Lessons.RiemannSurfaces.Iso
import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Pencil
open OrbitForms MvPolynomial OnePoint Filter
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Arche.Lessons.Invariants.KleinForms (Form eval_scale zero_mk)
open Arche.Lessons.RiemannSurfaces.Shared
open scoped Topology Manifold ContDiff

abbrev V := Fin 2 → ℂ
abbrev V₀ := {v : V // v ≠ 0}

variable {G : Subgroup SL} [Finite G] {N : ℕ} (D : Poles G N)
  (A B : Pt) (ab : A ∉ points G B)

def frac (a b : ℂ) : OnePoint ℂ := if b = 0 then ∞ else ↑(a/b)

def ratio (p : Pt) := frac (eval p.rep (high D A)) (eval p.rep (high D B))

lemma ratio_mk (v : V) (hv : v ≠ 0) :
    ratio D A B (Projectivization.mk ℂ v hv) = frac (eval v (high D A)) (eval v (high D B)) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold ratio
  rw [← ha]
  change frac (eval ((a : ℂ) • v) _) (eval ((a : ℂ) • v) _) = _
  rw [eval_scale (high_degree D A), eval_scale (high_degree D B)]
  have hn := pow_ne_zero N a.ne_zero
  simp [frac, hn, mul_div_mul_left _ _ hn]

include ab

lemma no_base (p : Pt) (hb : eval p.rep (high D B) = 0) : eval p.rep (high D A) ≠ 0 := by
  intro ha
  have ha' := (mem_points G).mp ((high_zero D p A).mp ha)
  have hb' := (mem_points G).mp ((high_zero D p B).mp hb)
  apply ab
  rw [mem_points, ← MulAction.orbit_eq_iff.mpr hb', MulAction.orbit_eq_iff.mpr ha']
  exact MulAction.mem_orbit_self _

lemma finite_value (p : Pt) (z : ℂ) :
    ratio D A B p = ↑z ↔ eval p.rep (high D A - C z * high D B) = 0 := by
  by_cases hb : eval p.rep (high D B) = 0
  · simp [ratio, frac, hb, no_base D A B ab p hb]
  simp [ratio, frac, hb, div_eq_iff hb, sub_eq_zero]

/-- Every member of the pencil cuts out precisely one orbit, including infinity. -/
lemma fibre (z : OnePoint ℂ) : ∃ p : Pt, ∀ q : Pt, ratio D A B q = z ↔ q ∈ points G p := by
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨B, fun q => ?_⟩
    rw [← high_zero D q B]
    by_cases h : eval q.rep (high D B) = 0 <;> simp [ratio,frac,h]
  | coe z =>
    obtain ⟨χ,hχ⟩ := common D
    have mem : high D A - C z * high D B ∈ space D := by
      rw [C_mul']
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self A))
        (Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self B)))
    obtain ⟨p,c,hc⟩ := proportional D hχ mem
    have hn : c ≠ 0 := by
      rintro rfl
      have h := congrArg (eval B.rep) hc
      rw [map_sub, map_mul, (high_zero D B B).mpr (self_mem B), mul_zero, sub_zero,
        C_0, zero_mul, map_zero] at h
      exact (disjoint_eval D A B ab).2 h
    refine ⟨p, fun q => ?_⟩
    rw [finite_value D A B ab, hc, map_mul, eval_C, mul_eq_zero,
      or_iff_right hn, high_zero D]

lemma equal (p r : Pt) : ratio D A B p = ratio D A B r ↔ p ∈ points G r := by
  obtain ⟨w, hw⟩ := fibre D A B ab (ratio D A B r)
  have hr := (mem_points G).mp ((hw r).mp rfl)
  rw [hw p, mem_points, mem_points, MulAction.orbit_eq_iff.mpr hr]

lemma onto : Function.Surjective (ratio D A B) := by
  intro z
  obtain ⟨p,hp⟩ := fibre D A B ab z
  exact ⟨p,(hp p).mpr (self_mem p)⟩

omit ab in
lemma frac_inv {a b : ℂ} (ha : a ≠ 0) :
    frac a b = Arche.Lessons.RiemannSurfaces.Shared.flip (↑(b/a)) := by
  by_cases hb : b = 0
  · simp [frac,hb]
  rw [frac, ite_eq_right hb, flip_coe (div_ne_zero hb ha), inv_div]

omit ab in
lemma frac_cont {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (x : X) (h : g x = 0 → f x ≠ 0) :
    ContinuousAt (fun x => frac (f x) (g x)) x := by
  by_cases hx : g x = 0
  · apply (continuous_flip.continuousAt.comp
      (continuous_coe.continuousAt.comp (hg.continuousAt.div hf.continuousAt (h hx)))).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually_ne (h hx)] with y hy
    exact frac_inv hy
  · apply (continuous_coe.continuousAt.comp
      (hf.continuousAt.div hg.continuousAt hx)).congr_of_eventuallyEq
    filter_upwards [hg.continuousAt.eventually_ne hx] with y hy
    exact ite_eq_right hy

lemma ratio_cont : Continuous (fun x : V₀ => ratio D A B (Projectivization.mk ℂ x.val x.property)) := by
  simp_rw [ratio_mk]
  apply continuous_iff_continuousAt.mpr
  intro x
  apply frac_cont ((continuous_eval _).comp continuous_subtypeVal)
    ((continuous_eval _).comp continuous_subtypeVal)
  intro hB hA
  exact no_base D A B ab (Projectivization.mk ℂ x.val x.property)
    ((zero_mk (high_degree D B) x.property).mpr hB)
    ((zero_mk (high_degree D A) x.property).mpr hA)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

theorem pencil (q : Pt → Y) (fibres : ∀ p r, q p = q r ↔ p ∈ points G r)
    (quot : Topology.IsQuotientMap (fun x : V₀ => q (Projectivization.mk ℂ x.val x.property))) :
    ∃ ψ : Y ≃ₜ OnePoint ℂ, ∀ p, ψ (q p) = ratio D A B p := by
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨x,hx⟩ := quot.surjective y
    exact ⟨_,hx⟩
  obtain ⟨r, hr⟩ := sur.hasRightInverse
  let f := ratio D A B ∘ r
  have val (p : Pt) : f (q p) = ratio D A B p :=
    (equal D A B ab _ _).mpr ((fibres _ _).mp (hr _))
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      exact (hr x).symm.trans (((fibres _ _).mpr ((equal D A B ab _ _).mp he)).trans (hr y))
    · intro z
      obtain ⟨p,hp⟩ := onto D A B ab z
      exact ⟨q p,(val p).trans hp⟩
  have cont : Continuous f := by
    rw [quot.continuous_iff]
    simp only [Function.comp_def, val]
    exact ratio_cont D A B ab
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cont,val⟩

omit ab

/-- Descend holomorphicity through the local quotient coordinate b = t^n.
Away from zero the power map is locally invertible. Continuity removes
the only remaining singularity. -/
lemma descent {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} (hc : ContinuousAt f 0)
    (h : AnalyticAt ℂ (fun t => f (t^n)) 0) : AnalyticAt ℂ f 0 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ)
    (pow_pos hr n)), self_mem_nhdsWithin] with b hb hb0
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  have ht : t ≠ 0 := by
    intro ht
    apply hb0
    simp [ht,zero_pow hn.ne']
  have sm : ‖t‖ < r := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow] at hb
    exact lt_of_not_ge fun he => hb.not_ge (pow_le_pow_left₀ hr.le he _)
  have dp := hasStrictDerivAt_pow n t
  have dn : (n : ℂ) * t^(n-1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ht)
  let w := dp.localInverse _ _ _ dn
  have we : w (t^n) = t := dp.eventually_left_inverse dn |>.self_of_nhds
  have dw : DifferentiableAt ℂ w (t^n) := (dp.to_localInverse dn).hasDerivAt.differentiableAt
  have da : DifferentiableAt ℂ (fun z => f (z^n)) (w (t^n)) := by
    rw [we]
    exact (hball (by simpa [Metric.mem_ball] using sm)).differentiableAt
  apply (da.comp (t^n) dw).congr_of_eventuallyEq
  filter_upwards [dp.eventually_right_inverse dn] with b he
  exact congrArg f he.symm

lemma eval_analytic (F : Form) (v w : V) :
    AnalyticAt ℂ (fun t : ℂ => eval (v + t • w) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hp.mul (analyticAt_const.add (analyticAt_id.mul analyticAt_const))

/-- Quotient chart data, with n=1 away from the poles. -/
def LocalChart [ChartedSpace ℂ Y] (q : Pt → Y) (p : Pt) (n : ℕ) : Prop :=
  ∃ (e : OpenPartialHomeomorph Y ℂ) (w : V), e ∈ Charts Y ∧ q p ∈ e.source ∧ e (q p) = 0 ∧
    ∀ᶠ t : ℂ in 𝓝 0, ∃ h : p.rep + t • w ≠ 0,
      e.symm (t^n) = q (Projectivization.mk ℂ (p.rep + t • w) h)

variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

include ab
omit [CompactSpace Y] in
lemma local_holo (q : Pt → Y) (ψ : Y ≃ₜ OnePoint ℂ) (he : ∀ p, ψ (q p) = ratio D A B p)
    (p : Pt) (chart : LocalChart q p (D.n p)) : HoloAt ψ (q p) := by
  obtain ⟨e,w,ec,es,e0,h⟩ := chart
  let a := fun t : ℂ => eval (p.rep + t • w) (high D A)
  let b := fun t : ℂ => eval (p.rep + t • w) (high D B)
  have ha : AnalyticAt ℂ a 0 := eval_analytic _ _ _
  have hb : AnalyticAt ℂ b 0 := eval_analytic _ _ _
  have ev : ∀ᶠ t in 𝓝 0, ψ (e.symm (t^(D.n p))) = frac (a t) (b t) := by
    filter_upwards [h] with t ht
    obtain ⟨hv,ht⟩ := ht
    rw [ht, he, ratio_mk]
  have at0 : ψ (q p) = frac (a 0) (b 0) := by simp [a,b,he,ratio]
  have cont (c : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (hs : ψ (q p) ∈ c.source) :
      ContinuousAt (inCharts e c ψ) 0 := by
    rw [← e0]
    have hc : ContinuousAt c (ψ (e.symm (e (q p)))) := by rw [e.left_inv es]; exact c.continuousAt hs
    exact hc.comp (f := ψ ∘ e.symm) (ψ.continuous.continuousAt.comp (f := e.symm) (e.symm.continuousAt (e.map_source es)))
  by_cases hb0 : b 0 = 0
  · have ha0 : a 0 ≠ 0 := by
      simpa [a] using no_base D A B ab p (by simpa [b] using hb0)
    have hs : ψ (q p) ∈ infChart.source := by simp [at0,frac,hb0]
    apply (holoAt_iff ec infChart_mem es hs).mpr
    refine ⟨ψ.continuous.continuousAt, ?_⟩
    rw [e0]
    apply descent (npos D p) (cont infChart hs)
    apply (hb.div ha ha0).congr
    filter_upwards [ev,ha.continuousAt.eventually_ne ha0] with t ht hne
    simp only [inCharts,ht,frac_inv hne,infChart_apply,
      Arche.Lessons.RiemannSurfaces.Shared.flip_flip,finChart_coe,Pi.div_apply]
  · have hs : ψ (q p) ∈ finChart.source := by simp [at0,frac,hb0]
    apply (holoAt_iff ec finChart_mem es hs).mpr
    refine ⟨ψ.continuous.continuousAt, ?_⟩
    rw [e0]
    apply descent (npos D p) (cont finChart hs)
    apply (ha.div hb hb0).congr
    filter_upwards [ev,hb.continuousAt.eventually_ne hb0] with t ht hne
    simp [inCharts,ht,frac,hne]

/-- Step 5. For N ≥ 2 the pencil identifies the middle curve with the sphere,
holomorphically in both directions. The geometric inputs are the orbit
quotient of the original exceptional line and its t^n charts. -/
theorem certificate [T2Space Y] [ConnectedSpace Y]
    (q : Pt → Y) (fibres : ∀ p r, q p = q r ↔ p ∈ points G r)
    (quot : Topology.IsQuotientMap (fun x : V₀ => q (Projectivization.mk ℂ x.val x.property)))
    (charts : ∀ p, LocalChart q p (D.n p)) :
    ∃ ψ : Y ≃ₜ OnePoint ℂ, (∀ p, ψ (q p) = ratio D A B p) ∧ Holo ψ ∧ Holo ψ.symm := by
  obtain ⟨ψ,hψ⟩ := pencil D A B ab q fibres quot
  have hh : Holo ψ := by
    intro x
    obtain ⟨v,rfl⟩ := quot.surjective x
    exact local_holo D A B ab q ψ hψ _ (charts _)
  have he : Arche.Lessons.RiemannSurfaces.Iso.IsIso ψ := ⟨hh, ψ.bijective⟩
  have hi := (Arche.Lessons.RiemannSurfaces.Iso.inverse he).1
  have eq : (Equiv.ofBijective ψ he.2).symm = ψ.symm.toEquiv := by
    ext x
    apply ψ.injective
    exact (Equiv.apply_symm_apply (Equiv.ofBijective ψ he.2) x).trans (ψ.apply_symm_apply x).symm
  rw [eq] at hi
  exact ⟨ψ,hψ,hh,hi⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Pencil

