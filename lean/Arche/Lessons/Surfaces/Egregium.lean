import Mathlib
noncomputable section
open Real
namespace Arche.Lessons.Surfaces.Egregium

-- Coordinates in the moving basis Xu, Xv, N at one point.
abbrev V := ℝ × ℝ × ℝ
structure Metric where
  E : ℝ
  F : ℝ
  G : ℝ

namespace Metric
variable (m : Metric)
def D := m.E*m.G-m.F^2
def u (a : V) := m.E*a.1+m.F*a.2.1
def v (a : V) := m.F*a.1+m.G*a.2.1
def tan (a b : V) := a.1*m.u b+a.2.1*m.v b
def dot (a b : V) := m.tan a b+a.2.2*b.2.2

-- Invert the Gram matrix to pair vectors given their two covariant components.
def pair (x y z w : ℝ) :=
  ((m.G*x-m.F*y)*z + (m.E*y-m.F*x)*w)/m.D

lemma recover (h : m.D ≠ 0) (a b : V) :
    m.pair (m.u a) (m.v a) (m.u b) (m.v b) = m.tan a b := by
  rw [pair,div_eq_iff h]
  unfold tan u v D
  ring

-- A,B,C stand for Xuu,Xuv,Xvv and T,S for Xuuv,Xuvv.
-- These are the product-rule coefficients of the metric jet.
structure Data where
  Eu : ℝ
  Ev : ℝ
  Fu : ℝ
  Fv : ℝ
  Gu : ℝ
  Gv : ℝ
  Evv : ℝ
  Fuv : ℝ
  Guu : ℝ

def data (A B C T S : V) : Data :=
  ⟨2*m.u A,2*m.u B,m.v A+m.u B,m.v B+m.u C,2*m.v B,2*m.v C,
   2*(m.u S+m.dot B B),m.v T+m.dot A C+m.dot B B+m.u S,
   2*(m.v T+m.dot B B)⟩

def intrinsic (d : Data) :=
  (-d.Evv/2+d.Fuv-d.Guu/2 -
    (m.pair (d.Eu/2) (d.Fu-d.Ev/2) (d.Fv-d.Gu/2) (d.Gv/2) -
     m.pair (d.Ev/2) (d.Gu/2) (d.Ev/2) (d.Gu/2)))/m.D

def K (A B C : V) := (A.2.2*C.2.2-B.2.2^2)/m.D

/-- geo.surfaces.egregium.proof, steps 1–3 on a third order jet. -/
theorem gauss (h : m.D ≠ 0) (A B C T S : V) :
    m.K A B C = m.intrinsic (m.data A B C T S) := by
  let d := m.data A B C T S
  have e : d.Eu/2 = m.u A := by simp [d,data]
  have f : d.Fu-d.Ev/2 = m.v A := by simp [d,data]
  have g : d.Fv-d.Gu/2 = m.u C := by simp [d,data]
  have i : d.Gv/2 = m.v C := by simp [d,data]
  have j : d.Ev/2 = m.u B := by simp [d,data]
  have k : d.Gu/2 = m.v B := by simp [d,data]
  have ac := m.recover h A C
  have bb := m.recover h B B
  have cancel : -d.Evv/2+d.Fuv-d.Guu/2 = m.dot A C-m.dot B B := by
    simp only [d,data]
    ring
  change _ = m.intrinsic d
  rw [intrinsic,e,f,g,i,j,k,ac,bb,cancel,K,dot,dot]
  ring

/-- geo.surfaces.egregium.proof, equality at corresponding jets. -/
theorem invariant (h : m.D ≠ 0) (A B C T S A' B' C' T' S' : V)
    (e : m.data A B C T S = m.data A' B' C' T' S') :
    m.K A B C = m.K A' B' C' := by
  rw [m.gauss h A B C T S,m.gauss h A' B' C' T' S',e]

def expanded (d : Data) :=
  (-d.Evv/2-d.Guu/2 + mTerm m.E d.Eu d.Gu d.Ev +
    mTerm m.G d.Gv d.Ev d.Gu)/(m.E*m.G)
where mTerm (a x y z : ℝ) := (x*y+z^2)/(4*a)

/-- geo.surfaces.egregium.proof, step 4, orthogonal tangent products. -/
theorem orthogonal (d : Data) (he : 0 < m.E) (hg : 0 < m.G)
    (hf : m.F = 0) (hu : d.Fu = 0) (hv : d.Fv = 0) (huv : d.Fuv = 0) :
    m.intrinsic d = m.expanded d := by
  simp only [intrinsic,pair,D,expanded,expanded.mTerm,hf,hu,hv,huv]
  simp only [zero_mul,sub_zero]
  field_simp
  ring

lemma quotient {x : ℝ} {a b c : ℝ → ℝ} {a' b' c' : ℝ}
    (da : HasDerivAt a a' x) (db : HasDerivAt b b' x) (dc : HasDerivAt c c' x)
    (hp : 0 < a x*b x) :
    deriv (fun t => c t / √(a t*b t)) x =
      (c'*√(a x*b x)-c x*((a'*b x+a x*b')/(2*√(a x*b x))))/(√(a x*b x))^2 := by
  exact (dc.div ((da.mul db).sqrt hp.ne') (sqrt_pos.2 hp).ne').deriv

/-- geo.surfaces.egregium.proof, step 4 after the quotient rule. -/
theorem divergence (d : Data) (he : 0 < m.E) (hg : 0 < m.G) :
    let s := √(m.E*m.G)
    m.expanded d = -1/(2*s) *
      ((d.Guu*s-d.Gu*((d.Eu*m.G+m.E*d.Gu)/(2*s)))/s^2 +
       (d.Evv*s-d.Ev*((d.Ev*m.G+m.E*d.Gv)/(2*s)))/s^2) := by
  intro s
  have hs : 0 < s := sqrt_pos.2 (mul_pos he hg)
  have ss : s^2 = m.E*m.G := sq_sqrt (mul_pos he hg).le
  unfold expanded expanded.mTerm
  field_simp
  ring_nf
  simp only [show s^4 = (m.E*m.G)^2 by rw [← ss]; ring, ss]
  ring
end Metric

open scoped RealInnerProductSpace
open Topology Filter
abbrev U := ℝ × ℝ
abbrev W := EuclideanSpace ℝ (Fin 3)
def i : U := (1,0)
def j : U := (0,1)

def part {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (v : U) (x : U → B) (p : U) := fderiv ℝ x p v

lemma dp {x : U → W} {p : U} (h : ContDiffAt ℝ 2 x p) (v w : U) :
    part v (part w x) p = fderiv ℝ (fderiv ℝ x) p v w := by
  have d : ContDiffAt ℝ 1 (fderiv ℝ x) p := h.fderiv_right (by norm_num)
  have e := (d.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const w p)
  unfold part
  rw [e.fderiv]
  simp

lemma commute {x : U → W} {p : U} (h : ContDiffAt ℝ 2 x p) (v w : U) :
    part v (part w x) p = part w (part v x) p := by
  rw [dp h,dp h]
  exact h.isSymmSndFDerivAt (by norm_num) _ _

def gram (x y : U → W) (p : U) := ⟪x p,y p⟫

lemma firstProduct {p : U} {x y : U → W}
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p) (v : U) :
    part v (gram x y) p = ⟪x p,part v y p⟫ + ⟪part v x p,y p⟫ :=
  fderiv_inner_apply ℝ hx hy v

lemma secondProduct {p : U} {x y : U → W}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (v w : U) :
    part v (part w (gram x y)) p =
      (⟪x p,part v (part w y) p⟫ + ⟪part v x p,part w y p⟫) +
      (⟪part w x p,part v y p⟫ + ⟪part v (part w x) p,y p⟫) := by
  have dx := hx.differentiableAt (by norm_num)
  have dy := hy.differentiableAt (by norm_num)
  have diff {z : U → W} (hz : ContDiffAt ℝ 2 z p) : DifferentiableAt ℝ (part w z) p := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ z) p := hz.fderiv_right (by norm_num)
    exact (d.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have e : part w (gram x y) =ᶠ[𝓝 p] gram x (part w y) + gram (part w x) y := by
    filter_upwards [hx.eventually (by norm_num),hy.eventually (by norm_num)] with a h k
    exact firstProduct (h.differentiableAt (by norm_num)) (k.differentiableAt (by norm_num)) _
  have f : DifferentiableAt ℝ (gram x (part w y)) p := dx.inner ℝ (diff hy)
  have g : DifferentiableAt ℝ (gram (part w x) y) p := (diff hx).inner ℝ dy
  rw [← firstProduct dx (diff hy),← firstProduct (diff hx) dy]
  unfold part at *
  rw [e.fderiv_eq,fderiv_add f g]
  rfl

def measurements (E F G : U → ℝ) (p : U) : Metric.Data :=
  ⟨part i E p,part j E p,part i F p,part j F p,part i G p,part j G p,
   part j (part j E) p,part j (part i F) p,part i (part i G) p⟩

-- Coordinate representation of an adapted basis at a single point.
structure Frame (x y : W) (m : Metric) where
  coord : W ≃ₗ[ℝ] V
  first : coord x = (1,0,0)
  second : coord y = (0,1,0)
  metric : ∀ a b, ⟪a,b⟫ = m.dot (coord a) (coord b)

lemma Frame.left {x y : W} {m : Metric} (e : Frame x y m) (a : W) :
    ⟪x,a⟫ = m.u (e.coord a) := by
  rw [e.metric,e.first]
  simp [Metric.dot,Metric.tan]

lemma Frame.right {x y : W} {m : Metric} (e : Frame x y m) (a : W) :
    ⟪y,a⟫ = m.v (e.coord a) := by
  rw [e.metric,e.second]
  simp [Metric.dot,Metric.tan]

set_option maxHeartbeats 800000 in
lemma realize {p : U} {x y : U → W} (hx : ContDiffAt ℝ 2 x p)
    (hy : ContDiffAt ℝ 2 y p) (mixed : part j x =ᶠ[𝓝 p] part i y)
    {m : Metric} (e : Frame (x p) (y p) m) :
    measurements (gram x x) (gram x y) (gram y y) p =
    m.data (e.coord (part i x p)) (e.coord (part i y p)) (e.coord (part j y p))
      (e.coord (part j (part i x) p)) (e.coord (part j (part i y) p)) := by
  have dx := hx.differentiableAt (by norm_num)
  have dy := hy.differentiableAt (by norm_num)
  have t : part i (part i y) p = part j (part i x) p := by
    rw [commute hx j i]
    exact congrArg (fun L : U →L[ℝ] W => L i) mixed.symm.fderiv_eq
  have s : part j (part j x) p = part j (part i y) p :=
    congrArg (fun L : U →L[ℝ] W => L j) mixed.fderiv_eq
  simp only [measurements,Metric.data,secondProduct hx hx,secondProduct hx hy,secondProduct hy hy,
    firstProduct dx dx,firstProduct dx dy,firstProduct dy dy,t,s,mixed.eq_of_nhds]
  simp only [real_inner_comm (x p),real_inner_comm (y p),e.left,e.right]
  simp only [e.metric,Metric.Data.mk.injEq]
  repeat' apply And.intro
  all_goals ring

set_option maxHeartbeats 600000 in
/-- geo.surfaces.egregium.proof. For a C³ chart, compute curvature from the
actual first and second derivatives of its three metric functions. -/
theorem intrinsicCurvature (X : U → W) (p : U) (smooth : ContDiffAt ℝ 3 X p)
    (m : Metric) (reg : m.D ≠ 0) (e : Frame (part i X p) (part j X p) m) :
    let x := part i X
    let y := part j X
    m.K (e.coord (part i x p)) (e.coord (part i y p)) (e.coord (part j y p)) =
      m.intrinsic (measurements (gram x x) (gram x y) (gram y y) p) := by
  have d : ContDiffAt ℝ 2 (fderiv ℝ X) p := smooth.fderiv_right (by norm_num)
  have dx (v : U) : ContDiffAt ℝ 2 (part v X) p := d.clm_apply contDiffAt_const
  have mix : part j (part i X) =ᶠ[𝓝 p] part i (part j X) := by
    filter_upwards [smooth.eventually (by norm_num)] with q h
    exact commute (h.of_le (by norm_num)) j i
  dsimp only
  rw [realize (dx i) (dx j) mix e]
  exact m.gauss reg _ _ _ _ _

lemma line {f : U → ℝ} {p : U} (d : DifferentiableAt ℝ f p) (v : U) :
    HasDerivAt (fun t : ℝ => f (p+t • v)) (part v f p) 0 := by
  have h : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  exact d.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

lemma differentiate {p : U} {E G C : U → ℝ} (v : U)
    (e : DifferentiableAt ℝ E p) (g : DifferentiableAt ℝ G p)
    (c : DifferentiableAt ℝ C p) (h : 0 < E p * G p) :
    let r := √(E p * G p)
    part v (fun q => C q / √(E q * G q)) p =
      (part v C p*r-C p*((part v E p*G p+E p*part v G p)/(2*r)))/r^2 := by
  intro r
  have d : DifferentiableAt ℝ (fun q => C q / √(E q * G q)) p :=
    by
      simp only [div_eq_mul_inv]
      refine c.mul (((e.mul g).sqrt h.ne').inv ?_)
      exact (sqrt_pos.2 h).ne'
  have k := Metric.quotient (line e v) (line g v) (line c v) (by simpa using h)
  rw [← (line d v).deriv]
  simpa only [zero_smul,add_zero] using k

set_option maxHeartbeats 600000 in
/-- geo.surfaces.egregium.proof, step 4 with the two coordinate derivatives. -/
theorem perpendicular (E F G : U → ℝ) (p : U)
    (e : ContDiffAt ℝ 2 E p) (g : ContDiffAt ℝ 2 G p)
    (h : F =ᶠ[𝓝 p] fun _ => 0) (he : 0 < E p) (hg : 0 < G p) :
    let m : Metric := ⟨E p,F p,G p⟩
    m.intrinsic (measurements E F G p) = -1/(2*√(E p*G p)) *
      (part i (fun q => part i G q / √(E q*G q)) p +
       part j (fun q => part j E q / √(E q*G q)) p) := by
  intro m
  have zero (v : U) : part v F =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
    simp [part,hx]
  have mix : part j (part i F) p = 0 := by
    rw [part,(zero i).fderiv_eq]
    simp
  have d {f : U → ℝ} (df : ContDiffAt ℝ 2 f p) (v : U) :
      DifferentiableAt ℝ (part v f) p := by
    have a : ContDiffAt ℝ 1 (fderiv ℝ f) p := df.fderiv_right (by norm_num)
    exact (a.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have de := e.differentiableAt (by norm_num)
  have dg := g.differentiableAt (by norm_num)
  rw [m.orthogonal _ he hg h.eq_of_nhds (zero i).eq_of_nhds (zero j).eq_of_nhds mix,
    m.divergence _ he hg,differentiate i de dg (d g i) (mul_pos he hg),
    differentiate j de dg (d e j) (mul_pos he hg)]
  rfl

end Arche.Lessons.Surfaces.Egregium
