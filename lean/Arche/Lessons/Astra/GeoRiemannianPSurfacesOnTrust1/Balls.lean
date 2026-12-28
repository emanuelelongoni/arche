import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Star
import Arche.Lessons.Riemannian.Geodesics
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex

/-! Small convex balls. Uniqueness is among all piecewise C¹ competitors
of the same length anywhere in the manifold. The chosen representative is smooth.
Coordinates are mutually inverse smooth maps, with source an open subset of M
and target the entire finite-dimensional model space. -/

open Bundle Filter Function Manifold Set TauCeti TauCeti.Manifold Metric
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Balls
open Arche.Lessons.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

def Best (x y : M) (c : ℝ → M) (a b : ℝ) : Prop :=
  IsPiecewiseContMDiffOn I 1 c a b ∧ c a = x ∧ c b = y ∧ pathELength I c a b = edist x y

def ConvexSet (C : Set M) : Prop :=
  IsOpen C ∧ ∀ x ∈ C, ∀ y ∈ C, ∃ γ : ℝ → M,
    ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ (Icc 0 1) ∧ Best I x y γ 0 1 ∧
    ∀ (c : ℝ → M) (a b : ℝ), Best I x y c a b →
      MapsTo c (Icc a b) C ∧ ∃ ρ : ℝ → ℝ, MonotoneOn ρ (Icc a b) ∧ ρ a = 0 ∧
        ρ b = 1 ∧ ∀ t ∈ Icc a b, c t = γ (ρ t)

variable {I}

lemma intersect {C D : Set M} (hc : ConvexSet I C) (hd : ConvexSet I D) :
    ConvexSet I (C ∩ D) := by
  refine ⟨hc.1.inter hd.1,fun x hx y hy => ?_⟩
  obtain ⟨γ,sm,mi,hg⟩ := hc.2 x hx.1 y hy.1
  obtain ⟨_,_,_,hk⟩ := hd.2 x hx.2 y hy.2
  refine ⟨γ,sm,mi,fun c a b h => ⟨?_,(hg c a b h).2⟩⟩
  exact fun _ ht => ⟨(hg c a b h).1 ht,(hk c a b h).1 ht⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

lemma radial {x : M} {ε : ℝ} (h : IsNormalDomain I M x (ball 0 ε))
    {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) ε) :
    let γ := fun t : ℝ => riemannianExp I M x (t • v)
    ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ (Icc 0 1) ∧ Best I x (riemannianExp I M x v) γ 0 1 := by
  intro γ
  have hs : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ (Icc 0 1) :=
    h.isLocalDiffeomorphOn.contMDiffOn.comp
      (show ContDiff ℝ ∞ (fun t : ℝ => t • v) by fun_prop).contMDiff.contMDiffOn
      (fun _ ht => h.smul_mem hv ht.1 ht.2)
  exact ⟨hs,.of_contMDiffOn zero_lt_one (hs.of_le (by simp)),by simp [γ],by simp [γ],
    h.pathELength_riemannianExp_smul_eq_edist_of_mem_ball subset_rfl hv⟩

lemma coordinate {C : Set M} (hc : ConvexSet I C) {z : M} (hz : z ∈ C)
    {ε : ℝ} (h : IsNormalDomain I M z (ball 0 ε))
    (sub : C ⊆ riemannianExp I M z '' ball 0 ε) :
    Star.Coordinates I C := by
  let P := riemannianExp I M z
  let L := riemannianLog I M z (ball 0 ε)
  let U := ball (0 : TangentSpace I z) ε ∩ P ⁻¹' C
  have ho : IsOpen U := h.isLocalDiffeomorphOn.contMDiffOn.continuousOn.isOpen_inter_preimage
    h.isOpen hc.1
  have h0 : (0 : TangentSpace I z) ∈ U := ⟨h.zero_mem,by simpa [P] using hz⟩
  have hs : StarConvex ℝ (0 : TangentSpace I z) U := by
    apply starConvex_zero_iff.mpr
    intro v hv t ht hu
    obtain ⟨_,_,_,uniq⟩ := hc.2 z hz (P v) hv.2
    exact ⟨h.smul_mem hv.1 ht hu,(uniq _ _ _ (radial h hv.1).2).1 ⟨ht,hu⟩⟩
  have ml : MapsTo L C U := fun x hx => ⟨riemannianLog_mem (sub hx),
    show P (L x) ∈ C by rw [show P (L x) = x from riemannianExp_riemannianLog (sub hx)]; exact hx⟩
  exact Star.compose ho h0 hs (tangentSpaceCastModel I z) L P
    (h.contMDiffOn_riemannianLog.mono sub)
    (h.isLocalDiffeomorphOn.contMDiffOn.mono inter_subset_left)
    ml (fun _ hx => hx.2) ⟨fun _ hx => riemannianExp_riemannianLog (sub hx),
      fun _ hx => h.riemannianLog_riemannianExp hx.1⟩


/-- The whole segment stays inside the 4R neighbourhood. Strict convexity
of squared distance then keeps it in the original ball. -/
lemma confine {p q x : M} {R r : ℝ} {W : Set M} (sub : ball p (4*R) ⊆ W)
    (hq : q ∈ ball p R) (hr : 0 < r) (le : r ≤ R)
    (hx : x ∈ ball q r) {ε : ℝ} (h : IsNormalDomain I M x (ball 0 ε))
    {v : TangentSpace I x} (hv : v ∈ ball (0 : TangentSpace I x) ε)
    (hy : riemannianExp I M x v ∈ ball q r)
    (bend : ∀ {γ : ℝ → M}, IsGeodesicCurveOn I γ (Icc 0 1) →
        MapsTo γ (Icc 0 1) W → (∃ t ∈ Icc (0:ℝ) 1, γ t ≠ γ 0) →
        StrictConvexOn ℝ (Icc (0:ℝ) 1) (fun t => dist q (γ t) ^ 2)) :
    MapsTo (fun t : ℝ => riemannianExp I M x (t • v)) (Icc 0 1) (ball q r) := by
  let γ := fun t : ℝ => riemannianExp I M x (t • v)
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = riemannianExp I M x v := by simp [γ]
  have nv : ‖v‖ < 2*r := by
    rw [← Geodesics.dist_exp h (mem_ball_zero_iff.mp hv)]
    linarith [dist_triangle x q (riemannianExp I M x v),mem_ball.mp hx,mem_ball'.mp hy]
  have inside : MapsTo γ (Icc 0 1) W := by
    intro t ht
    have d : dist x (γ t) ≤ ‖v‖ := by
      apply (dist_riemannianExp_le x (t • v)).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    apply sub
    rw [mem_ball']
    linarith [dist_triangle p q x,dist_triangle p x (γ t),mem_ball'.mp hx,mem_ball'.mp hq]
  change MapsTo γ _ _
  by_cases hconst : ∀ t ∈ Icc (0:ℝ) 1, γ t = γ 0
  · intro t ht
    rwa [hconst t ht,h0]
  push Not at hconst
  have cv := bend (h.isGeodesicCurveOn_riemannianExp_smul_Icc hv) inside hconst
  have s0 : dist q (γ 0) ^ 2 < r^2 := by
    rw [h0]
    exact pow_lt_pow_left₀ (mem_ball'.mp hx) dist_nonneg two_ne_zero
  have s1 : dist q (γ 1) ^ 2 < r^2 := by
    rw [h1]
    exact pow_lt_pow_left₀ (mem_ball'.mp hy) dist_nonneg two_ne_zero
  intro t ht
  apply mem_ball'.mpr
  apply lt_of_pow_lt_pow_left₀ 2 hr.le
  exact ((cv.convex_lt (r^2)).ordConnected.out
    ⟨left_mem_Icc.mpr zero_le_one,s0⟩ ⟨right_mem_Icc.mpr zero_le_one,s1⟩ ht).2

theorem certificate :
    (∀ C D : Set M, ConvexSet I C → ConvexSet I D → ConvexSet I (C ∩ D)) ∧
    ∀ p : M, ∃ R : ℝ, 0 < R ∧
      (∀ q ∈ ball p R, ∀ r : ℝ, 0 < r → r ≤ R → ConvexSet I (ball q r)) ∧
      ∀ C : Set M, C.Nonempty → ConvexSet I C → C ⊆ ball p R → Star.Coordinates I C := by
  refine ⟨fun _ _ => intersect,fun p => ?_⟩
  obtain ⟨ε,_,W,ho,hp,normal,bend⟩ :=
    exists_isOpen_mem_strictConvexOn_dist_sq (I := I) p
  obtain ⟨δ,hδ,hW⟩ := Metric.isOpen_iff.mp ho p hp
  let R := δ/4
  have pos : 0 < R := by unfold R; positivity
  have sub : ball p (4*R) ⊆ W := by rwa [show 4*R = δ by unfold R; ring]
  have near : ball p R ⊆ W := (ball_subset_ball (by linarith : R ≤ 4*R)).trans sub
  have image (x) (hx : x ∈ W) : W ⊆ riemannianExp I M x '' ball 0 ε := by
    rw [Geodesics.image_ball (normal x hx).1]
    exact fun _ hy => mem_ball'.mp ((normal x hx).2 hy)
  refine ⟨R,pos,?_,?_⟩
  · intro q hq r hr le
    have incl : ball q r ⊆ W := by
      intro x hx
      apply sub
      rw [mem_ball]
      linarith [dist_triangle x q p,mem_ball.mp hx,mem_ball.mp hq]
    refine ⟨isOpen_ball,fun x hx y hy => ?_⟩
    obtain ⟨v,hv,rfl⟩ := image x (incl hx) (incl hy)
    have h := (normal x (incl hx)).1
    have stay := confine sub hq hr le hx h hv hy
      (fun {_} => bend q (near hq) zero_lt_one)
    refine ⟨_,(radial h hv).1,(radial h hv).2,?_⟩
    rintro c a b ⟨hc,ha,hb,hl⟩
    have nv := mem_ball_zero_iff.mp hv
    rw [edist_dist,Geodesics.dist_exp h nv] at hl
    obtain ⟨ρ,hm,h0,h1,he⟩ := (Geodesics.from_centre h nv hc ha hb).2 hl
    refine ⟨?_,ρ,hm,h0,h1,he⟩
    intro t ht
    rw [he t ht]
    exact stay (x := ρ t) ⟨h0 ▸ hm (left_mem_Icc.mpr hc.lt.le) ht ht.1,
      h1 ▸ hm ht (right_mem_Icc.mpr hc.lt.le) ht.2⟩
  · rintro C ⟨z,hz⟩ hc hC
    have hw := near (hC hz)
    exact coordinate hc hz (normal z hw).1 (hC.trans (near.trans (image z hw)))

end Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Balls

