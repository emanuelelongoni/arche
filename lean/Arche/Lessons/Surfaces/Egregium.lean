import Arche.Lessons.Surfaces.Curvature
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Gauss's remarkable theorem

`geo.surfaces.egregium`: the Gauss curvature of a patch is an explicit function of `E, F, G` and
of their first and second partial derivatives. -/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.Egregium
open Patch Curvature

/-- The values at a point of `E, F, G` and of the partial derivatives that occur. -/
@[ext] structure Jet where
  (E F G Eu Ev Fu Fv Gu Gv Evv Fuv Guu : ℝ)

/-- The jet of three functions at a point. -/
def jet (E F G : Q → ℝ) (p : Q) : Jet :=
  ⟨E p,F p,G p,du E p,dv E p,du F p,dv F p,du G p,dv G p,dv (dv E) p,dv (du F) p,du (du G) p⟩

namespace Jet
/-- The product of two tangent vectors whose products with `X_u, X_v` are `x, y` and `z, w`:
the first one has the coefficients `(Gx-Fy)/(EG-F²)` and `(Ey-Fx)/(EG-F²)`. -/
def pair (j : Jet) (x y z w : ℝ) : ℝ :=
  (j.G*x-j.F*y)/(j.E*j.G-j.F^2)*z + (j.E*y-j.F*x)/(j.E*j.G-j.F^2)*w

/-- The explicit function that gives the Gauss curvature. -/
def curvature (j : Jet) : ℝ :=
  (-j.Evv/2 + j.Fuv - j.Guu/2 -
    (j.pair (j.Eu/2) (j.Fu-j.Ev/2) (j.Fv-j.Gu/2) (j.Gv/2) -
     j.pair (j.Ev/2) (j.Gu/2) (j.Ev/2) (j.Gu/2))) / (j.E*j.G-j.F^2)
end Jet

lemma part_congr {f g : Q → ℝ} {p : Q} (h : f =ᶠ[𝓝 p] g) (v : Q) : part v f p = part v g p := by
  rw [part,part,h.fderiv_eq]

lemma part_sub {f g : Q → ℝ} {p : Q} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : Q) :
    part v (fun q => f q-g q) p = part v f p-part v g p := by
  have k : HasFDerivAt (fun q => f q-g q) (fderiv ℝ f p-fderiv ℝ g p) p :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [part,k.fderiv]
  rfl

lemma part_half {f : Q → ℝ} {p : Q} (hf : DifferentiableAt ℝ f p) (v : Q) :
    part v (fun q => f q/2) p = part v f p/2 := by
  have k : HasFDerivAt (fun q => f q/2) ((2⁻¹:ℝ) • fderiv ℝ f p) p := by
    simpa only [div_eq_mul_inv] using hf.hasFDerivAt.mul_const (2⁻¹:ℝ)
  rw [part,k.fderiv,div_eq_inv_mul]
  rfl

lemma jet_congr {E F G E' F' G' : Q → ℝ} {p : Q} (hE : E =ᶠ[𝓝 p] E') (hF : F =ᶠ[𝓝 p] F')
    (hG : G =ᶠ[𝓝 p] G') : jet E F G p = jet E' F' G' p := by
  have near {f g : Q → ℝ} (h : f =ᶠ[𝓝 p] g) (v : Q) : part v f =ᶠ[𝓝 p] part v g := by
    filter_upwards [h.eventuallyEq_nhds] with q hq using part_congr hq v
  ext
  exacts [hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds,part_congr hE _,part_congr hE _,
    part_congr hF _,part_congr hF _,part_congr hG _,part_congr hG _,part_congr (near hE _) _,
    part_congr (near hF _) _,part_congr (near hG _) _]

section Patch
variable {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U)
include h hp

lemma diff_part (v : Q) : DifferentiableAt ℝ (part v X) p :=
  (h.smooth_part hp v).differentiableAt (by norm_num)

lemma diff_second (v w : Q) : DifferentiableAt ℝ (part v (part w X)) p :=
  (part_smooth (m := 1) (h.smooth_part hp w) (by norm_num) v).differentiableAt one_ne_zero

/-- The coefficients of the first form have two continuous derivatives. -/
lemma smooth_form (v w : Q) : ContDiffAt ℝ 2 (fun q => ⟪part v X q,part w X q⟫) p :=
  (h.smooth_part hp v).inner ℝ (h.smooth_part hp w)

/-- Step 1: the six products of second derivatives with `X_u, X_v`. -/
lemma products :
    ⟪du (Xu X) p,Xu X p⟫ = du (E X) p/2 ∧ ⟪dv (Xu X) p,Xu X p⟫ = dv (E X) p/2 ∧
    ⟪dv (Xu X) p,Xv X p⟫ = du (G X) p/2 ∧ ⟪dv (Xv X) p,Xv X p⟫ = dv (G X) p/2 ∧
    ⟪du (Xu X) p,Xv X p⟫ = du (F X) p-dv (E X) p/2 ∧
    ⟪dv (Xv X) p,Xu X p⟫ = dv (F X) p-du (G X) p/2 := by
  have d := diff_part h hp
  have e (v : Q) : part v (E X) p = ⟪part v (Xu X) p,Xu X p⟫*2 :=
    (part_inner (d (1,0)) (d (1,0)) v).trans (by rw [real_inner_comm]; ring)
  have f (v : Q) : part v (F X) p = ⟪part v (Xv X) p,Xu X p⟫ + ⟪part v (Xu X) p,Xv X p⟫ :=
    (part_inner (d (1,0)) (d (0,1)) v).trans (by rw [real_inner_comm])
  have g (v : Q) : part v (G X) p = ⟪part v (Xv X) p,Xv X p⟫*2 :=
    (part_inner (d (0,1)) (d (0,1)) v).trans (by rw [real_inner_comm]; ring)
  have m : part (1,0) (Xv X) p = part (0,1) (Xu X) p := h.mixed hp
  have fu := f (1,0)
  have gu := g (1,0)
  rw [m] at fu gu
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [e (1,0),e (0,1),f (0,1),g (0,1)]

/-- Step 1: the tangent part of a vector in the basis `X_u, X_v`. -/
lemma tangent_part (a : W) :
    a - ⟪a,N X p⟫ • N X p =
      ((G X p*⟪a,Xu X p⟫-F X p*⟪a,Xv X p⟫)/(E X p*G X p-F X p^2)) • Xu X p +
      ((E X p*⟪a,Xv X p⟫-F X p*⟪a,Xu X p⟫)/(E X p*G X p-F X p^2)) • Xv X p := by
  have reg := (h.gram_pos hp).ne'
  rw [← sub_eq_zero]
  set α := (G X p*⟪a,Xu X p⟫-F X p*⟪a,Xv X p⟫)/(E X p*G X p-F X p^2) with hα
  set β := (E X p*⟪a,Xv X p⟫-F X p*⟪a,Xu X p⟫)/(E X p*G X p-F X p^2) with hβ
  have hα' := (eq_div_iff reg).mp hα
  have hβ' := (eq_div_iff reg).mp hβ
  set r := a - ⟪a,N X p⟫ • N X p - (α • Xu X p + β • Xv X p) with hr
  have nu : ⟪N X p,Xu X p⟫ = 0 := by rw [real_inner_comm,inner_Xu_N]
  have nv : ⟪N X p,Xv X p⟫ = 0 := by rw [real_inner_comm,inner_Xv_N]
  have vu : ⟪Xv X p,Xu X p⟫ = F X p := real_inner_comm _ _
  have ru : ⟪r,Xu X p⟫ = 0 := by
    simp only [hr,inner_sub_left,inner_add_left,real_inner_smul_left,nu,vu]
    change ⟪a,Xu X p⟫ - _ * 0 - (α * E X p + β * F X p) = 0
    apply mul_left_cancel₀ reg
    linear_combination -E X p*hα' - F X p*hβ'
  have rv : ⟪r,Xv X p⟫ = 0 := by
    simp only [hr,inner_sub_left,inner_add_left,real_inner_smul_left,nv]
    change ⟪a,Xv X p⟫ - _ * 0 - (α * F X p + β * G X p) = 0
    apply mul_left_cancel₀ reg
    linear_combination -F X p*hα' - G X p*hβ'
  have mem : r ∈ tangent X p := by
    rw [h.mem_tangent hp]
    have nn : ⟪N X p,N X p⟫ = 1 := by rw [real_inner_self_eq_norm_sq,h.normal_unit hp,one_pow]
    simp only [hr,inner_sub_left,inner_add_left,real_inner_smul_left,inner_Xu_N,inner_Xv_N,nn]
    ring
  obtain ⟨x,y,e⟩ := Submodule.mem_span_pair.mp mem
  have rr : ⟪r,r⟫ = x*⟪r,Xu X p⟫ + y*⟪r,Xv X p⟫ := by
    conv_lhs => rw [← e]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,e,real_inner_comm,
      real_inner_comm r (Xv X p)]
  rw [ru,rv,mul_zero,mul_zero,add_zero] at rr
  exact inner_self_eq_zero.mp rr

/-- Step 1: the product of the tangent parts is the product minus that of the normal parts. -/
lemma tangent_product (a b : W) :
    ⟪a,b⟫ - ⟪a,N X p⟫*⟪b,N X p⟫ =
      (jet (E X) (F X) (G X) p).pair ⟪a,Xu X p⟫ ⟪a,Xv X p⟫ ⟪b,Xu X p⟫ ⟪b,Xv X p⟫ := by
  have t := congrArg (fun w => ⟪w,b⟫) (tangent_part h hp a)
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left] at t
  rw [real_inner_comm b (N X p),real_inner_comm b (Xu X p),real_inner_comm b (Xv X p)] at t
  exact t

/-- Step 2: differentiate `⟨X_uu,X_v⟩ = F_u - E_v/2` in `v` and `⟨X_uv,X_v⟩ = G_u/2` in `u`,
and subtract. The members with `X_uuv` cancel. -/
lemma combination :
    ⟪du (Xu X) p,dv (Xv X) p⟫ - ⟪dv (Xu X) p,dv (Xu X) p⟫ =
      -dv (dv (E X)) p/2 + dv (du (F X)) p - du (du (G X)) p/2 := by
  have d {f : Q → ℝ} (hf : ContDiffAt ℝ 2 f p) (v : Q) : DifferentiableAt ℝ (part v f) p :=
    (part_smooth (m := 1) hf (by norm_num) v).differentiableAt one_ne_zero
  have sE : ContDiffAt ℝ 2 (E X) p := smooth_form h hp _ _
  have sF : ContDiffAt ℝ 2 (F X) p := smooth_form h hp _ _
  have sG : ContDiffAt ℝ 2 (G X) p := smooth_form h hp _ _
  have first : dv (fun q => ⟪du (Xu X) q,Xv X q⟫) p =
      dv (du (F X)) p - dv (dv (E X)) p/2 := by
    have e : (fun q => ⟪du (Xu X) q,Xv X q⟫) =ᶠ[𝓝 p] fun q => du (F X) q-dv (E X) q/2 := by
      filter_upwards [h.near hp] with q hq using (products h hq).2.2.2.2.1
    rw [dv,part_congr e]
    have half : DifferentiableAt ℝ (fun q => dv (E X) q/2) p := by
      simpa only [div_eq_mul_inv] using (d sE (0,1)).mul_const (2⁻¹:ℝ)
    rw [part_sub (d sF _) half,part_half (d sE _)]
  have second : du (fun q => ⟪dv (Xu X) q,Xv X q⟫) p = du (du (G X)) p/2 := by
    have e : (fun q => ⟪dv (Xu X) q,Xv X q⟫) =ᶠ[𝓝 p] fun q => du (G X) q/2 := by
      filter_upwards [h.near hp] with q hq using (products h hq).2.2.1
    rw [du,part_congr e]
    exact part_half (d sG _) _
  rw [dv,part_inner (diff_second h hp _ _) (diff_part h hp _)] at first
  rw [du,part_inner (diff_second h hp _ _) (diff_part h hp _)] at second
  have cancel := part_comm (h.smooth_part hp (1,0)) (0,1) (1,0)
  have m := h.mixed hp
  change part (1,0) (part (0,1) X) p = part (0,1) (part (1,0) X) p at m
  rw [m] at second
  rw [cancel] at first
  linarith

/-- Step 3: the Gauss curvature from the jet of the first fundamental form. -/
theorem gauss : K X p = (jet (E X) (F X) (G X) p).curvature := by
  obtain ⟨a,b,c,d,e,f⟩ := products h hp
  have uv := tangent_product h hp (du (Xu X) p) (dv (Xv X) p)
  have mm := tangent_product h hp (dv (Xu X) p) (dv (Xu X) p)
  rw [a,d,e,f] at uv
  rw [b,c] at mm
  have two := combination h hp
  rw [(formulas h hp).1,Jet.curvature]
  change (L X p*P X p-M X p^2)/(E X p*G X p-F X p^2) = _/(E X p*G X p-F X p^2)
  congr 1
  change _ - L X p*P X p = Jet.pair _ (du (E X) p/2) (du (F X) p-dv (E X) p/2)
    (dv (F X) p-du (G X) p/2) (dv (G X) p/2) at uv
  change _ - M X p*M X p = Jet.pair _ (dv (E X) p/2) (du (G X) p/2) (dv (E X) p/2)
    (du (G X) p/2) at mm
  change _ = -dv (dv (E X)) p/2 + dv (du (F X)) p - du (du (G X)) p/2 -
    (Jet.pair _ (du (E X) p/2) (du (F X) p-dv (E X) p/2) (dv (F X) p-du (G X) p/2)
      (dv (G X) p/2) - Jet.pair _ (dv (E X) p/2) (du (G X) p/2) (dv (E X) p/2) (du (G X) p/2))
  rw [← uv,← mm,← two]
  ring

end Patch

/-! ### Step 4: perpendicular coordinates -/

/-- With `F = 0` the products of the tangent parts have a short form. -/
lemma orthogonal (j : Jet) (he : 0 < j.E) (hg : 0 < j.G) (hf : j.F = 0) (hu : j.Fu = 0)
    (hv : j.Fv = 0) (huv : j.Fuv = 0) :
    j.E*j.G*j.curvature = -j.Evv/2 - j.Guu/2 + j.Eu*j.Gu/(4*j.E) + j.Ev*j.Gv/(4*j.G) +
      j.Ev^2/(4*j.E) + j.Gu^2/(4*j.G) := by
  have uv : j.pair (j.Eu/2) (j.Fu-j.Ev/2) (j.Fv-j.Gu/2) (j.Gv/2) =
      -(j.Eu*j.Gu)/(4*j.E) - j.Ev*j.Gv/(4*j.G) := by
    rw [Jet.pair,hf,hu,hv]
    field_simp
    ring
  have mm : j.pair (j.Ev/2) (j.Gu/2) (j.Ev/2) (j.Gu/2) = j.Ev^2/(4*j.E) + j.Gu^2/(4*j.G) := by
    rw [Jet.pair,hf]
    field_simp
    ring
  rw [Jet.curvature,uv,mm,hf,huv]
  field_simp
  ring

/-- The derivative of `C/√(EG)` in a direction. -/
lemma quotient {p : Q} {E G C : Q → ℝ} (v : Q) (e : DifferentiableAt ℝ E p)
    (g : DifferentiableAt ℝ G p) (c : DifferentiableAt ℝ C p) (pos : 0 < E p*G p) :
    part v (fun q => C q/√(E q*G q)) p =
      part v C p/√(E p*G p) - C p*(part v E p*G p+E p*part v G p)/(2*√(E p*G p)^3) := by
  have s := Real.sqrt_pos.2 pos
  have r := (e.hasFDerivAt.mul g.hasFDerivAt).sqrt pos.ne'
  have k := c.hasFDerivAt.mul ((hasDerivAt_inv s.ne').comp_hasFDerivAt p r)
  have k' : HasFDerivAt (fun q => C q/√(E q*G q)) _ p := k
  unfold part
  rw [k'.fderiv]
  simp
  field_simp
  ring

/-- Differentiation of the right side of the formula gives the same. -/
lemma divergence {E G : Q → ℝ} {p : Q} (e : ContDiffAt ℝ 2 E p) (g : ContDiffAt ℝ 2 G p)
    (he : 0 < E p) (hg : 0 < G p) :
    E p*G p*(-1/(2*√(E p*G p)) * (du (fun q => du G q/√(E q*G q)) p +
      dv (fun q => dv E q/√(E q*G q)) p)) =
    -dv (dv E) p/2 - du (du G) p/2 + du E p*du G p/(4*E p) + dv E p*dv G p/(4*G p) +
      dv E p^2/(4*E p) + du G p^2/(4*G p) := by
  have d {f : Q → ℝ} (hf : ContDiffAt ℝ 2 f p) (v : Q) : DifferentiableAt ℝ (part v f) p :=
    (part_smooth (m := 1) hf (by norm_num) v).differentiableAt one_ne_zero
  have de := e.differentiableAt (by norm_num)
  have dg := g.differentiableAt (by norm_num)
  rw [du,quotient _ de dg (d g _) (mul_pos he hg),dv,quotient _ de dg (d e _) (mul_pos he hg)]
  have s := Real.sqrt_pos.2 (mul_pos he hg)
  have ss : √(E p*G p)^2 = E p*G p := Real.sq_sqrt (mul_pos he hg).le
  have s4 : √(E p*G p)^4 = (E p*G p)^2 := by
    rw [show √(E p*G p)^4 = (√(E p*G p)^2)^2 by ring,ss]
  generalize √(E p*G p) = r at *
  field_simp
  ring_nf
  simp only [s4,ss]
  ring

/-- geo.surfaces.egregium.proof. (1) The Gauss curvature of every patch at every point is the
explicit function `Jet.curvature` of `E, F, G` and of their first and second partial derivatives.
(2) Two patches with the same first fundamental form have the same Gauss curvature. (3) The
formula for perpendicular coordinates. -/
theorem egregium {U : Set Q} {X : Q → W} (h : IsPatch U X) :
    (∀ p ∈ U, K X p = (jet (E X) (F X) (G X) p).curvature) ∧
    (∀ Y : Q → W, IsPatch U Y →
      (∀ p ∈ U, E X p = E Y p ∧ F X p = F Y p ∧ G X p = G Y p) → ∀ p ∈ U, K X p = K Y p) ∧
    ((∀ p ∈ U, F X p = 0) → ∀ p ∈ U,
      K X p = -1/(2*√(E X p*G X p)) *
        (du (fun q => du (G X) q/√(E X q*G X q)) p +
         dv (fun q => dv (E X) q/√(E X q*G X q)) p)) := by
  refine ⟨fun p hp => gauss h hp,?_,?_⟩
  · intro Y hY same p hp
    rw [gauss h hp,gauss hY hp]
    congr 1
    apply jet_congr <;> filter_upwards [h.near hp] with q hq
    exacts [(same q hq).1,(same q hq).2.1,(same q hq).2.2]
  · intro zero p hp
    have dF {q : Q} (hq : q ∈ U) (v : Q) : part v (F X) q = 0 :=
      part_const (by filter_upwards [h.near hq] with r hr using zero r hr) v
    have he := h.E_pos hp
    have hg := h.G_pos hp
    apply mul_left_cancel₀ (mul_pos he hg).ne'
    rw [divergence (E := E X) (G := G X) (smooth_form h hp _ _) (smooth_form h hp _ _) he hg,gauss h hp]
    exact orthogonal (jet (E X) (F X) (G X) p) he hg (zero p hp) (dF hp _) (dF hp _)
      (part_const (by filter_upwards [h.near hp] with r hr using dF hr _) _)

end Arche.Lessons.Surfaces.Egregium
