import Arche.Lessons.Surfaces.Egregium
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A rolled sheet of paper

`geo.surfaces.false-isometric.witness`: a strip of the plane and a half cylinder have the same
first fundamental form and different mean curvatures. A piece of a sphere has positive Gauss
curvature, so it has no plane map without distortion. -/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.FalseIsometric
open Patch Curvature Egregium

def plane (p : Q) : W := !₂[p.1,p.2,0]
def roll (p : Q) : W := !₂[Real.cos p.1,Real.sin p.1,p.2]

/-- The common parameter domain `(0,π) × ℝ`. -/
def strip : Set Q := Set.Ioo 0 Real.pi ×ˢ Set.univ

/-! ### Partial derivatives of explicit maps -/

lemma part_vec {f g k : Q → ℝ} {f' g' k' : Q →L[ℝ] ℝ} {p : Q} (hf : HasFDerivAt f f' p)
    (hg : HasFDerivAt g g' p) (hk : HasFDerivAt k k' p) (v : Q) :
    part v (fun q => (!₂[f q,g q,k q] : W)) p = !₂[f' v,g' v,k' v] := by
  have d : DifferentiableAt ℝ (fun q => (!₂[f q,g q,k q] : W)) p := by
    rw [differentiableAt_piLp]
    intro i
    fin_cases i
    exacts [hf.differentiableAt,hg.differentiableAt,hk.differentiableAt]
  have c (i : Fin 3) := (EuclideanSpace.proj i : W →L[ℝ] ℝ).hasFDerivAt.comp p
    d.hasFDerivAt
  ext i
  fin_cases i
  · exact congrArg (fun l : Q →L[ℝ] ℝ => l v) ((c 0).unique hf)
  · exact congrArg (fun l : Q →L[ℝ] ℝ => l v) ((c 1).unique hg)
  · exact congrArg (fun l : Q →L[ℝ] ℝ => l v) ((c 2).unique hk)

lemma of_first {g : ℝ → ℝ} {g' : ℝ} {p : Q} (h : HasDerivAt g g' p.1) :
    HasFDerivAt (fun q : Q => g q.1) (g' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  h.comp_hasFDerivAt p hasFDerivAt_fst

lemma const_part (a : W) (v p : Q) : part v (fun _ => a) p = 0 := by simp [part]

lemma plane_u : Xu plane = fun _ => !₂[1,0,0] := by
  funext p
  exact (part_vec hasFDerivAt_fst hasFDerivAt_snd (hasFDerivAt_const 0 p) _).trans (by simp)

lemma plane_v : Xv plane = fun _ => !₂[0,1,0] := by
  funext p
  exact (part_vec hasFDerivAt_fst hasFDerivAt_snd (hasFDerivAt_const 0 p) _).trans (by simp)

lemma roll_part (v p : Q) : part v roll p = !₂[-Real.sin p.1*v.1,Real.cos p.1*v.1,v.2] :=
  (part_vec (of_first (Real.hasDerivAt_cos p.1)) (of_first (Real.hasDerivAt_sin p.1))
    hasFDerivAt_snd v).trans (by simp)

lemma roll_u : Xu roll = fun p => !₂[-Real.sin p.1,Real.cos p.1,0] := by
  funext p
  exact (roll_part _ p).trans (by simp)

lemma roll_v : Xv roll = fun _ => !₂[0,0,1] := by
  funext p
  exact (roll_part _ p).trans (by simp)

lemma roll_second (v p : Q) :
    part v (Xu roll) p = !₂[-Real.cos p.1*v.1,-Real.sin p.1*v.1,0] := by
  rw [roll_u]
  exact (part_vec (of_first (Real.hasDerivAt_sin p.1).neg) (of_first (Real.hasDerivAt_cos p.1))
    (hasFDerivAt_const 0 p) v).trans (by simp)

/-! ### The two patches -/

lemma plane_patch {U : Set Q} (hU : IsOpen U) : IsPatch U plane where
  isOpen := hU
  smooth := by
    apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    fin_cases i
    exacts [contDiff_fst,contDiff_snd,contDiff_const]
  regular p _ := by
    rw [plane_u,plane_v,LinearIndependent.pair_iff]
    intro s t e
    have e0 := congrArg (fun w : W => w 0) e
    have e1 := congrArg (fun w : W => w 1) e
    simpa using And.intro e0 e1

lemma strip_open : IsOpen strip := isOpen_Ioo.prod isOpen_univ

lemma roll_patch : IsPatch strip roll where
  isOpen := strip_open
  smooth := by
    apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    fin_cases i
    exacts [Real.contDiff_cos.comp contDiff_fst,Real.contDiff_sin.comp contDiff_fst,contDiff_snd]
  regular p _ := by
    rw [roll_u,roll_v,LinearIndependent.pair_iff]
    intro s t e
    have e0 := congrArg (fun w : W => w 0) e
    have e1 := congrArg (fun w : W => w 1) e
    have e2 := congrArg (fun w : W => w 2) e
    simp at e0 e1 e2
    refine ⟨?_,e2⟩
    rcases e0 with z | z
    · exact z
    · rcases e1 with y | y
      · exact y
      · have := Real.sin_sq_add_cos_sq p.1
        rw [z,y] at this
        norm_num at this

lemma plane_first (p : Q) : E plane p = 1 ∧ F plane p = 0 ∧ G plane p = 1 := by
  rw [E,F,G,plane_u,plane_v]
  simp only [PiLp.inner_apply,Fin.sum_univ_three]
  simp

lemma roll_first (p : Q) : E roll p = 1 ∧ F roll p = 0 ∧ G roll p = 1 := by
  rw [E,F,G,roll_u,roll_v]
  simp only [PiLp.inner_apply,Fin.sum_univ_three]
  simp

lemma plane_second (p : Q) : L plane p = 0 ∧ M plane p = 0 ∧ P plane p = 0 := by
  rw [L,M,P,plane_u,plane_v,du,dv,dv,const_part,const_part,const_part]
  simp

lemma roll_normal (p : Q) : N roll p = !₂[Real.cos p.1,Real.sin p.1,0] := by
  have c : cross (Xu roll p) (Xv roll p) = !₂[Real.cos p.1,Real.sin p.1,0] := by
    rw [roll_u,roll_v]
    ext i
    fin_cases i <;> simp [cross,cross_apply]
  have n : ‖(!₂[Real.cos p.1,Real.sin p.1,0] : W)‖ = 1 := by
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  rw [N,c,n,inv_one,one_smul]

lemma roll_second_form (p : Q) : L roll p = -1 ∧ M roll p = 0 ∧ P roll p = 0 := by
  rw [L,M,P,roll_normal,du,dv,dv,roll_second,roll_second,roll_v,const_part]
  simp only [PiLp.inner_apply,Fin.sum_univ_three]
  simp
  linarith [Real.sin_sq_add_cos_sq p.1]

lemma plane_curvatures {U : Set Q} (hU : IsOpen U) {p : Q} (hp : p ∈ U) :
    H plane p = 0 ∧ K plane p = 0 := by
  obtain ⟨k,m⟩ := formulas (plane_patch hU) hp
  obtain ⟨e,f,g⟩ := plane_first p
  obtain ⟨a,b,c⟩ := plane_second p
  rw [k,m,e,f,g,a,b,c]
  norm_num

lemma roll_curvatures {p : Q} (hp : p ∈ strip) : H roll p = -1/2 ∧ K roll p = 0 := by
  obtain ⟨k,m⟩ := formulas roll_patch hp
  obtain ⟨e,f,g⟩ := roll_first p
  obtain ⟨a,b,c⟩ := roll_second_form p
  rw [k,m,e,f,g,a,b,c]
  norm_num

/-! ### The remark on the sphere -/

section Level
variable {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U)
include h hp

/-- A vector perpendicular to `X_u` and `X_v` is a multiple of `N`. -/
lemma along_normal {n : W} (hu : ⟪n,Xu X p⟫ = 0) (hv : ⟪n,Xv X p⟫ = 0) :
    n = ⟪n,N X p⟫ • N X p := by
  have t := tangent_part h hp n
  rw [hu,hv] at t
  simpa [sub_eq_zero] using t

/-- On a sphere of radius `R` about `a` the Gauss curvature is `1/R²`. -/
theorem sphere {a : W} {R : ℝ} (hR : 0 < R) (on : ∀ q ∈ U, ‖X q-a‖ = R) :
    K X p = 1/R^2 := by
  have shift (v q : Q) : part v (fun q => X q-a) q = part v X q := by
    simp [part,fderiv_sub_const]
  have dn {q} (hq : q ∈ U) : DifferentiableAt ℝ (fun q => X q-a) q :=
    ((h.at_point hq).differentiableAt (by norm_num)).sub_const a
  -- the radius is perpendicular to the tangent plane
  have orth (v : Q) {q} (hq : q ∈ U) : ⟪part v X q,X q-a⟫ = 0 := by
    have d := part_inner (dn hq) (dn hq) v
    rw [part_const (a := R^2) (by
      filter_upwards [h.near hq] with r hr
      rw [real_inner_self_eq_norm_sq,on r hr]) v,shift,real_inner_comm] at d
    linarith
  have along := along_normal h hp (n := X p-a) (by rw [real_inner_comm]; exact orth _ hp)
    (by rw [real_inner_comm]; exact orth _ hp)
  set s := ⟪X p-a,N X p⟫
  have s2 : s^2 = R^2 := by
    rw [← on p hp,along,norm_smul,h.normal_unit hp,mul_one,Real.norm_eq_abs,sq_abs]
  -- differentiate once more
  have second (v w : Q) : s*⟪part v (part w X) p,N X p⟫ = -⟪part w X p,part v X p⟫ := by
    have d := part_inner (diff_part h hp w) (dn hp) v
    rw [part_const (a := 0) (by filter_upwards [h.near hp] with r hr using orth w hr) v,shift] at d
    rw [← real_inner_smul_right,← along]
    linarith
  have l : s*L X p = -E X p := second _ _
  have m : s*M X p = -F X p := second _ _
  have n : s*P X p = -G X p := second _ _
  have reg := (h.gram_pos hp).ne'
  rw [(formulas h hp).1,div_eq_div_iff reg (by positivity),← s2]
  linear_combination (s*P X p)*l - E X p*n - (s*M X p-F X p)*m

/-- In a plane the Gauss curvature is `0`. -/
theorem flat {n : W} {b : ℝ} (hn : n ≠ 0) (on : ∀ q ∈ U, ⟪X q,n⟫ = b) : K X p = 0 := by
  have against (f : Q → W) {q} (hf : DifferentiableAt ℝ f q) {b : ℝ}
      (e : ∀ᶠ r in 𝓝 q, ⟪f r,n⟫ = b) (v : Q) : ⟪part v f q,n⟫ = 0 := by
    have d := part_inner hf (differentiableAt_const n) v
    rw [part_const e v,const_part,inner_zero_right,zero_add] at d
    exact d.symm
  have orth (v : Q) {q} (hq : q ∈ U) : ⟪part v X q,n⟫ = 0 :=
    against X ((h.at_point hq).differentiableAt (by norm_num))
      (by filter_upwards [h.near hq] with r hr using on r hr) v
  have second (v w : Q) : ⟪part v (part w X) p,n⟫ = 0 :=
    against _ (diff_part h hp w) (by filter_upwards [h.near hp] with r hr using orth w hr) v
  have along := along_normal h hp (n := n) (by rw [real_inner_comm]; exact orth _ hp)
    (by rw [real_inner_comm]; exact orth _ hp)
  have s0 : ⟪n,N X p⟫ ≠ 0 := fun z => hn (by rw [along,z,zero_smul])
  have zero (v w : Q) : ⟪part v (part w X) p,N X p⟫ = 0 := by
    have e := second v w
    rw [along,real_inner_smul_right] at e
    exact (mul_eq_zero.mp e).resolve_left s0
  have l : L X p = 0 := zero _ _
  have m : M X p = 0 := zero _ _
  rw [(formulas h hp).1,l,m]
  simp
end Level

/-- The claim `geo.surfaces.false-isometric`. -/
def Claim : Prop := ∀ (U : Set Q) (X Y : Q → W), IsPatch U X → IsPatch U Y →
  (∀ p ∈ U, E X p = E Y p ∧ F X p = F Y p ∧ G X p = G Y p) → ∀ p ∈ U, |H X p| = |H Y p|

/-- geo.surfaces.false-isometric.witness. The strip of the plane and the half cylinder refute the
claim; both have `K = 0`. A patch on a sphere of radius `R` has `K = 1/R² > 0`, so by Gauss's
theorem it never has the first fundamental form of a patch in a plane; in particular it is not
`E = G = 1`, `F = 0`. -/
theorem witness :
    (IsPatch strip plane ∧ IsPatch strip roll ∧
      (∀ p, (E plane p = 1 ∧ F plane p = 0 ∧ G plane p = 1) ∧
        (E roll p = 1 ∧ F roll p = 0 ∧ G roll p = 1) ∧
        (L plane p = 0 ∧ M plane p = 0 ∧ P plane p = 0) ∧
        N roll p = !₂[Real.cos p.1,Real.sin p.1,0] ∧
        (L roll p = -1 ∧ M roll p = 0 ∧ P roll p = 0)) ∧
      (∀ p ∈ strip, H plane p = 0 ∧ H roll p = -1/2 ∧ K plane p = 0 ∧ K roll p = 0) ∧
      ¬ Claim) ∧
    ∀ (U : Set Q) (X : Q → W) (a : W) (R : ℝ), IsPatch U X → U.Nonempty → 0 < R →
      (∀ q ∈ U, ‖X q-a‖ = R) →
      (∀ p ∈ U, K X p = 1/R^2 ∧ 0 < K X p) ∧
      (∀ (Y : Q → W) (n : W) (b : ℝ), IsPatch U Y → n ≠ 0 → (∀ q ∈ U, ⟪Y q,n⟫ = b) →
        ¬ ∀ p ∈ U, E X p = E Y p ∧ F X p = F Y p ∧ G X p = G Y p) ∧
      ¬ ∀ p ∈ U, E X p = 1 ∧ F X p = 0 ∧ G X p = 1 := by
  constructor
  · refine ⟨plane_patch strip_open,roll_patch,fun p => ⟨plane_first p,roll_first p,
      plane_second p,roll_normal p,roll_second_form p⟩,fun p hp => ?_,?_⟩
    · obtain ⟨a,b⟩ := plane_curvatures strip_open hp
      obtain ⟨c,d⟩ := roll_curvatures hp
      exact ⟨a,c,b,d⟩
    · intro claim
      have mem : ((Real.pi/2,0) : Q) ∈ strip :=
        ⟨⟨by positivity,by linarith [Real.pi_pos]⟩,trivial⟩
      have e := claim strip plane roll (plane_patch strip_open) roll_patch (fun p _ => by
        obtain ⟨a,b,c⟩ := plane_first p
        obtain ⟨a',b',c'⟩ := roll_first p
        exact ⟨a.trans a'.symm,b.trans b'.symm,c.trans c'.symm⟩) _ mem
      rw [(plane_curvatures strip_open mem).1,(roll_curvatures mem).1] at e
      norm_num at e
  · intro U X a R h ⟨p,hp⟩ hR on
    have pos {q} (hq : q ∈ U) : K X q = 1/R^2 ∧ 0 < K X q := by
      have k := sphere h hq hR on
      exact ⟨k,by rw [k]; positivity⟩
    refine ⟨fun q hq => pos hq,?_,?_⟩
    · intro Y n b hY hn inplane same
      have k := (egregium h).2.1 Y hY same p hp
      rw [flat hY hp hn inplane] at k
      exact (pos hp).2.ne' k
    · intro one
      have k := (egregium h).2.1 plane (plane_patch h.isOpen) (fun q hq => by
        obtain ⟨a,b,c⟩ := plane_first q
        obtain ⟨a',b',c'⟩ := one q hq
        exact ⟨a'.trans a.symm,b'.trans b.symm,c'.trans c.symm⟩) p hp
      rw [(plane_curvatures h.isOpen hp).2] at k
      exact (pos hp).2.ne' k

end Arche.Lessons.Surfaces.FalseIsometric
