import Mathlib

namespace Arche.Lessons.Curves.Curvature
open Set Complex Filter
open scoped Topology
noncomputable section

def U (a : ℝ) := exp (a * I)
lemma unit (a : ℝ) : ‖U a‖ = 1 := by simp [U,norm_exp]

variable {L : ℝ}

lemma extend {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc 0 L) := by
  refine ⟨_,hf.domRestrict.comp (continuous_projIcc (h := hL)),fun x hx => ?_⟩
  simp [projIcc_of_mem hL hx]

lemma uniqueAngle (hL : 0 ≤ L) {θ φ : ℝ → ℝ}
    (hc : ContinuousOn θ (Icc 0 L)) (hd : ContinuousOn φ (Icc 0 L))
    (he : ∀ x ∈ Icc 0 L, U (θ x) = U (φ x)) :
    ∃ m : ℤ, ∀ x ∈ Icc 0 L, θ x = φ x + m * (2 * Real.pi) := by
  have eq (x) (hx : x ∈ Icc 0 L) : Circle.exp (θ x) = Circle.exp (φ x) :=
    Circle.ext (he x hx)
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (eq 0 (left_mem_Icc.mpr hL))
  refine ⟨m, ?_⟩
  let p := projIcc 0 L hL
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq
    (hc.domRestrict.comp (continuous_projIcc (h := hL)))
    ((hd.domRestrict.comp (continuous_projIcc (h := hL))).add
      (continuous_const (y := (m : ℝ) * (2 * Real.pi))))
    (by funext x; exact (eq _ (p x).property).trans (Circle.exp_eq_exp.mpr ⟨m,rfl⟩).symm)
    0 (by simpa [projIcc_of_mem hL (left_mem_Icc.mpr hL)] using hm)
  intro x hx
  simpa [projIcc_of_mem hL hx] using congrFun h x

lemma smoothAngle {S : Set ℝ} {θ : ℝ → ℝ} {T : ℝ → ℂ}
    (hc : ContinuousOn θ S) (ht : ContDiffOn ℝ 1 T S)
    (he : ∀ x ∈ S, T x = U (θ x)) : ContDiffOn ℝ 1 θ S := by
  intro x hx
  let f := fun y => (T y / T x).im
  have hf : ContDiffWithinAt ℝ 1 f S x :=
    imCLM.contDiff.contDiffAt.comp_contDiffWithinAt x ((ht x hx).div_const _)
  have hsin (y) (hy : y ∈ S) : f y = Real.sin (θ y - θ x) := by
    unfold f
    rw [he y hy,he x hx,U,U,← exp_sub,← sub_mul,← ofReal_sub,exp_mul_I]
    rw [← ofReal_sin,← ofReal_cos]; simp only [add_im,mul_I_im,ofReal_im,ofReal_re,zero_add]
  have h0 : f x = 0 := by simp [hsin x hx]
  have ha := (Real.contDiffAt_arcsin (x := f x) (by simp [h0]) (by simp [h0])).comp_contDiffWithinAt x hf
  apply (ha.add (contDiffWithinAt_const (c := θ x))).congr_of_eventuallyEq
  · have hn := ((hc x hx).sub_const (θ x)).eventually
      (Ioo_mem_nhds (a := -(Real.pi/2)) (b := Real.pi/2)
        (by simp; positivity) (by simp; positivity))
    filter_upwards [hn,self_mem_nhdsWithin] with y hy hys
    simp only [Function.comp_apply,hsin y hys,Real.arcsin_sin hy.1.le hy.2.le,sub_add_cancel]
  · simp [h0]

/-- geo.curves.curvature.proof, step 1. Lift the unit velocity and differentiate the frame. -/
theorem frame (hL : 0 < L) (T : ℝ → ℂ) (ht : ContDiffOn ℝ 1 T (Icc 0 L))
    (hu : ∀ x ∈ Icc 0 L, ‖T x‖ = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, T x = U (θ x)) ∧
    ∀ x ∈ Icc 0 L, let k := derivWithin θ (Icc 0 L) x
                   HasDerivWithinAt T (k • (I*T x)) (Icc 0 L) x ∧
                   HasDerivWithinAt (fun y => I*T y) ((-k) • T x) (Icc 0 L) x := by
  let p := projIcc 0 L hL.le
  let f : C(ℝ,Circle) := ⟨fun x => ⟨T (p x),by
    change T (p x) ∈ Metric.sphere (0:ℂ) 1; simp [hu _ (p x).property]⟩,
    (ht.continuousOn.domRestrict.comp continuous_projIcc).subtype_mk (fun x => by change T (p x) ∈ Metric.sphere (0:ℂ) 1; simp [hu _ (p x).property])⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (f 0)
  obtain ⟨θ,⟨_,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 a ha
  have eq (x) (hx : x ∈ Icc 0 L) : T x = U (θ x) := by
    have e : T (p x) = U (θ x) := congrArg (fun z : Circle => (z : ℂ)) (congrFun he x).symm
    simpa [p,projIcc_of_mem hL.le hx] using e
  have hs := smoothAngle θ.continuous.continuousOn ht eq
  refine ⟨θ,hs,eq,fun x hx => ?_⟩
  let k := derivWithin θ (Icc 0 L) x
  have d := (hs.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have dt : HasDerivWithinAt T (k • (I*T x)) (Icc 0 L) x := by
    convert (d.ofReal_comp.mul_const I).cexp.congr eq (eq x hx) using 1
    rw [real_smul,eq x hx,U]
    unfold k
    ring
  refine ⟨dt,?_⟩
  convert dt.const_mul I using 1
  simp only [real_smul,ofReal_neg]
  linear_combination -(↑k*T x)*I_sq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma primitive {f : ℝ → E} (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L)) (p : E) :
    ∃ g : ℝ → E, g 0 = p ∧ ∀ x ∈ Icc 0 L, HasDerivWithinAt g (f x) (Icc 0 L) x := by
  obtain ⟨F,hF,he⟩ := extend hL hf
  refine ⟨fun x => p + ∫ u in (0:ℝ)..x, F u,by simp,fun x hx => ?_⟩
  rw [← he hx]
  exact ((intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 x)
    (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).const_add p).hasDerivWithinAt

lemma formula {f g : ℝ → E} (hf : ContinuousOn f (Icc 0 L))
    (hg : ∀ x ∈ Icc 0 L, HasDerivWithinAt g (f x) (Icc 0 L) x)
    (x : ℝ) (hx : x ∈ Icc 0 L) : g x = g 0 + ∫ u in (0:ℝ)..x, f u := by
  have sub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc le_rfl hx.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (f := g) (fun u hu => (hg u (sub hu)).continuousWithinAt.mono sub)
    (fun u hu => (hg u (sub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le hx.2)))
    ((hf.mono sub).intervalIntegrable_of_Icc hx.1)]
  abel

def prescribed (L : ℝ) (k : ℝ → ℝ) (p : ℂ) (a : ℝ) (γ : ℝ → ℂ) :=
  γ 0 = p ∧ ∃ θ : ℝ → ℝ, θ 0 = a ∧ ∀ x ∈ Icc 0 L,
    HasDerivWithinAt θ (k x) (Icc 0 L) x ∧
    HasDerivWithinAt γ (U (θ x)) (Icc 0 L) x

/-- geo.curves.curvature.proof, step 2. Integrate curvature and then direction, with
uniqueness on the interval and a fixed representative of the initial angle. -/
theorem reconstruct (hL : 0 < L) (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 L))
    (p : ℂ) (a : ℝ) : ∃ γ, prescribed L k p a γ ∧
      ∀ δ, prescribed L k p a δ → EqOn δ γ (Icc 0 L) := by
  have cu : Continuous U := by unfold U; fun_prop
  obtain ⟨θ,h0,ht⟩ := primitive hL.le hk a
  have ct : ContinuousOn (U ∘ θ) (Icc 0 L) :=
    cu.comp_continuousOn (fun x hx => (ht x hx).continuousWithinAt)
  obtain ⟨γ,hg,dg⟩ := primitive hL.le ct p
  refine ⟨γ,⟨hg,θ,h0,fun x hx => ⟨ht x hx,dg x hx⟩⟩,?_⟩
  rintro δ ⟨hd,φ,hφ,h⟩ x hx
  have e (u) (hu : u ∈ Icc 0 L) : φ u = θ u := by
    rw [formula hk (fun y hy => (h y hy).1) u hu,formula hk ht u hu,hφ,h0]
  have dd (u) (hu : u ∈ Icc 0 L) : HasDerivWithinAt δ ((U ∘ θ) u) (Icc 0 L) u := by
    rw [Function.comp_apply,← e u hu]
    exact (h u hu).2
  rw [formula ct dd x hx,formula ct dg x hx,hd,hg]

def geometric (L : ℝ) (k : ℝ → ℝ) (p : ℂ) (a : ℝ) (γ : ℝ → ℂ) :=
  ContDiffOn ℝ 2 γ (Icc 0 L) ∧ γ 0 = p ∧ derivWithin γ (Icc 0 L) 0 = U a ∧
  (∀ x ∈ Icc 0 L, ‖derivWithin γ (Icc 0 L) x‖ = 1) ∧
  ∃ θ : ℝ → ℝ, ∀ x ∈ Icc 0 L, derivWithin γ (Icc 0 L) x = U (θ x) ∧
    HasDerivWithinAt θ (k x) (Icc 0 L) x

lemma initialAngle (hL : 0 < L) (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 L))
    (p : ℂ) (a : ℝ) (γ : ℝ → ℂ) :
    prescribed L k p a γ ↔ geometric L k p a γ := by
  have ud := uniqueDiffOn_Icc hL
  have h0 := left_mem_Icc.mpr hL.le
  constructor
  · rintro ⟨hg,θ,ha,h⟩
    have d (x) (hx : x ∈ Icc 0 L) := (h x hx).2.derivWithin (ud x hx)
    have ct : ContDiffOn ℝ 1 θ (Icc 0 L) :=
      (contDiffOn_one_iff_derivWithin ud).mpr
        ⟨fun x hx => (h x hx).1.differentiableWithinAt,
          hk.congr (fun x hx => (h x hx).1.derivWithin (ud x hx))⟩
    refine ⟨?_,hg,by rw [d 0 h0,ha],fun x hx => by rw [d x hx,unit],
      θ,fun x hx => ⟨d x hx,(h x hx).1⟩⟩
    have cu : ContDiff ℝ 1 U := by change ContDiff ℝ 1 (fun a => exp (ofRealCLM a * I)); fun_prop
    exact (contDiffOn_succ_iff_derivWithin (n := 1) ud).mpr
      ⟨fun x hx => (h x hx).2.differentiableWithinAt,by simp,
        (cu.comp_contDiffOn ct).congr d⟩
  rintro ⟨cg,hg,ha,_,θ,h⟩
  have e : Circle.exp a = Circle.exp (θ 0) := Circle.ext (ha.symm.trans (h 0 h0).1)
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp e
  refine ⟨hg,fun x => θ x + m * (2 * Real.pi),hm.symm,fun x hx =>
    ⟨(h x hx).2.add_const _,?_⟩⟩
  have eq : U (θ x + m * (2 * Real.pi)) = U (θ x) :=
    congrArg (fun z : Circle => (z:ℂ)) (Circle.exp_eq_exp.mpr ⟨m,rfl⟩)
  rw [eq,← (h x hx).1]
  exact (cg.differentiableOn (by norm_num) x hx).hasDerivWithinAt

/-- geo.curves.curvature.proof. Geometric uniqueness with only the initial
direction prescribed, independent of the chosen representative angle. -/
theorem curve (hL : 0 < L) (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 L))
    (p : ℂ) (a : ℝ) : ∃ γ, geometric L k p a γ ∧
      ∀ δ, geometric L k p a δ → EqOn δ γ (Icc 0 L) := by
  obtain ⟨γ,hg,hu⟩ := reconstruct hL k hk p a
  exact ⟨γ,(initialAngle hL k hk p a γ).mp hg,fun δ h =>
    hu δ ((initialAngle hL k hk p a δ).mpr h)⟩

end
end Arche.Lessons.Curves.Curvature
