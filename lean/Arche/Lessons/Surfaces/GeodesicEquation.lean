import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Arche.Lessons.Surfaces.Patch

/-! # The equations of a geodesic

The definition of a geodesic, and steps 1 and 4 of `geo.surfaces.geodesics.proof`. An interval is
an order-connected set of real numbers with more than one point; derivatives are taken within
it, so they are one-sided at an end that belongs to it. -/

noncomputable section
open Filter Topology Set
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.GeodesicEquation
open Patch

/-- The derivative on the interval `I`. -/
abbrev D {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (I : Set ℝ) (f : ℝ → B) : ℝ → B :=
  derivWithin f I

/-- geo.surfaces.geodesics, the definition: `X ∘ c` is a geodesic on the interval `I`. -/
structure IsGeodesic (U : Set Q) (X : Q → W) (I : Set ℝ) (c : ℝ → Q) : Prop where
  smooth : ContDiffOn ℝ 2 c I
  inside : MapsTo c I U
  normal : ∀ t ∈ I, ∃ k : ℝ, D I (D I (X ∘ c)) t = k • N X (c t)

lemma unique {I : Set ℝ} (hI : OrdConnected I) (nt : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨a,ha,b,hb,ab⟩ := nt.exists_lt
  apply uniqueDiffOn_convex hI.convex
  exact ⟨(a+b)/2,mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (Icc_mem_nhds (by linarith) (by linarith)) (hI.out ha hb))⟩

/-- The second derivative of `X` at `p`. -/
abbrev H (X : Q → W) (p v w : Q) : W := fderiv ℝ (fderiv ℝ X) p v w

section curve
variable {U : Set Q} {X : Q → W} {I : Set ℝ} {c : ℝ → Q}
  (h : IsPatch U X) (ud : UniqueDiffOn ℝ I) (cc : ContDiffOn ℝ 2 c I) (mc : MapsTo c I U)

omit ud in
include cc in
lemma first {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt c (D I c t) I t :=
  (cc.differentiableOn (by norm_num) t ht).hasDerivWithinAt

include ud cc in
lemma second {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt (D I c) (D I (D I c) t) I t :=
  ((cc.derivWithin ud (m := 1) (by norm_num)).differentiableOn (by norm_num) t ht).hasDerivWithinAt

include h ud cc mc

lemma velocity {t : ℝ} (ht : t ∈ I) : D I (X ∘ c) t = fderiv ℝ X (c t) (D I c t) :=
  ((((h.at_point (mc ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t
    (first cc ht))).derivWithin (ud t ht)

/-- The formula for `γ''` in step 4, before the coordinates are written out. -/
lemma accelerates {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt (D I (X ∘ c))
    (H X (c t) (D I c t) (D I c t) + fderiv ℝ X (c t) (D I (D I c) t)) I t := by
  have d : DifferentiableAt ℝ (fderiv ℝ X) (c t) :=
    ((h.at_point (mc ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((d.hasFDerivAt.comp_hasDerivWithinAt t (first cc ht)).clm_apply
    (second ud cc ht)).congr (fun s hs => velocity h ud cc mc hs) (velocity h ud cc mc ht)

/-- geo.surfaces.geodesics.proof, step 1. The derivative of `|γ'|²` is `2⟨γ'',γ'⟩ = 0`. -/
theorem speed (hI : OrdConnected I)
    (normal : ∀ t ∈ I, ∃ k : ℝ, D I (D I (X ∘ c)) t = k • N X (c t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : ‖D I (X ∘ c) s‖ = ‖D I (X ∘ c) t‖ := by
  have d (x) (hx : x ∈ I) : HasDerivWithinAt (fun y => ‖D I (X ∘ c) y‖^2) 0 I x := by
    have a := accelerates h ud cc mc hx
    obtain ⟨k,hk⟩ := normal x hx
    have tan : ⟪D I (X ∘ c) x,N X (c x)⟫ = 0 := by
      rw [velocity h ud cc mc hx,part_comb,inner_add_left,real_inner_smul_left,
        real_inner_smul_left,inner_Xu_N,inner_Xv_N]
      simp
    rw [← a.derivWithin (ud x hx)] at a
    have e := a.norm_sq
    rwa [show derivWithin (D I (X ∘ c)) I x = _ from hk,real_inner_smul_right,tan,mul_zero,mul_zero] at e
  have z := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (by simp) hs ht
  rw [zero_mul,norm_le_zero_iff] at z
  nlinarith [norm_nonneg (D I (X ∘ c) s),norm_nonneg (D I (X ∘ c) t)]

end curve

abbrev State := Q × Q

-- Products of the quadratic acceleration term with the two coordinate vectors.
def rhs (Eu Ev Fu Fv Gu Gv u v : ℝ) : Q :=
  (u^2*(Eu/2)+2*u*v*(Ev/2)+v^2*(Fv-Gu/2),
   u^2*(Fu-Ev/2)+2*u*v*(Gu/2)+v^2*(Gv/2))

def accel (E F G : ℝ) (q : Q) : Q :=
  ((F*q.2-G*q.1)/(E*G-F^2),(F*q.1-E*q.2)/(E*G-F^2))

/-- geo.surfaces.geodesics.proof, step 4. Solve the two normality equations. -/
theorem equations (E F G x y : ℝ) (q : Q) (h : E*G-F^2 ≠ 0) :
    (E*x+F*y+q.1 = 0 ∧ F*x+G*y+q.2 = 0) ↔ (x,y) = accel E F G q := by
  simp only [accel,Prod.mk.injEq]
  constructor
  · rintro ⟨a₁,a₂⟩
    constructor <;> rw [eq_div_iff h]
    · linear_combination G*a₁-F*a₂
    · linear_combination E*a₂-F*a₁
  · rintro ⟨rfl,rfl⟩
    constructor <;> rw [← mul_div_assoc,← mul_div_assoc,← add_div,add_eq_zero_iff_eq_neg,div_eq_iff h] <;> ring

/-- The right side of the first-order system for `(u,v,u',v')`. It contains only `E, F, G` and their
first derivatives. -/
def field (E F G : Q → ℝ) (p : State) : State :=
  let x := p.1
  let d (f : Q → ℝ) (w : Q) := fderiv ℝ f x w
  (p.2, accel (E x) (F x) (G x)
    (rhs (d E (1,0)) (d E (0,1)) (d F (1,0)) (d F (0,1))
      (d G (1,0)) (d G (0,1)) p.2.1 p.2.2))

section products
variable {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U)
include h hp

lemma second_part (v w : Q) : part v (part w X) p = H X p v w := by
  have d : DifferentiableAt ℝ (fderiv ℝ X) p :=
    ((h.at_point hp).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold part
  rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv]
  simp

lemma symmetric (v w : Q) : H X p v w = H X p w v := by
  rw [← second_part h hp,← second_part h hp]
  exact part_comm ((h.at_point hp).of_le (by norm_num)) v w

lemma product (v w z : Q) : fderiv ℝ (fun q => ⟪part w X q,part z X q⟫) p v =
    ⟪part w X p,H X p v z⟫ + ⟪H X p v w,part z X p⟫ := by
  have d (w : Q) := (h.smooth_part hp w).differentiableAt (by norm_num)
  rw [fderiv_inner_apply ℝ (d w) (d z)]
  change ⟪_,part v (part z X) p⟫ + ⟪part v (part w X) p,_⟫ = _
  rw [second_part h hp,second_part h hp]

/-- The products of the second derivatives of `X` with `X_u` and `X_v` are `E_u/2`, `F_u - E_v/2`
and so on. -/
lemma quadratic (w : Q) : (⟪H X p w w,Xu X p⟫,⟪H X p w w,Xv X p⟫) =
    rhs (fderiv ℝ (E X) p (1,0)) (fderiv ℝ (E X) p (0,1)) (fderiv ℝ (F X) p (1,0))
      (fderiv ℝ (F X) p (0,1)) (fderiv ℝ (G X) p (1,0)) (fderiv ℝ (G X) p (0,1)) w.1 w.2 := by
  have e : w = w.1 • ((1,0) : Q) + w.2 • ((0,1) : Q) := by ext <;> simp
  have b : H X p w w = w.1^2 • H X p (1,0) (1,0) + (2*w.1*w.2) • H X p (1,0) (0,1) +
      w.2^2 • H X p (0,1) (0,1) := by
    conv_lhs => rw [e]
    simp only [H,map_add,map_smul,add_apply,smul_apply]
    have := symmetric h hp (0,1) (1,0)
    simp only [H] at this
    rw [this]
    module
  have s := symmetric h hp (0,1) (1,0)
  have ip (v w z : Q) := real_inner_comm (part w X p) (H X p v z)
  unfold E F G rhs
  simp only [Xu,Xv,du,dv,product h hp,s,b,inner_add_left,real_inner_smul_left,ip]
  ext <;> simp only <;> ring

/-- A vector is a multiple of `N` exactly if it is perpendicular to `X_u` and to `X_v`. -/
lemma multiple (y : W) : (∃ k : ℝ, y = k • N X p) ↔ ⟪y,Xu X p⟫ = 0 ∧ ⟪y,Xv X p⟫ = 0 := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm,inner_Xu_N,real_inner_comm,
      inner_Xv_N]
    simp
  · rintro ⟨a,b⟩
    refine ⟨⟪y,N X p⟫,sub_eq_zero.mp ?_⟩
    set z := y - ⟪y,N X p⟫ • N X p with hz
    have t : z ∈ tangent X p := by
      rw [h.mem_tangent hp,hz,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        h.normal_unit hp]
      ring
    obtain ⟨r,s,e⟩ := Submodule.mem_span_pair.mp t
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [← e]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hz,inner_sub_left,
      inner_sub_left,a,b,real_inner_smul_left,real_inner_smul_left,real_inner_comm (Xu X p) (N X p),
      inner_Xu_N,real_inner_comm (Xv X p) (N X p),inner_Xv_N]
    simp

end products

/-- geo.surfaces.geodesics.proof, step 4. A curve with two continuous derivatives satisfies the
condition of a geodesic exactly if `(c,c')` solves the system in `E, F, G` and their first
derivatives. -/
theorem system {U : Set Q} {X : Q → W} {I : Set ℝ} {c : ℝ → Q} (h : IsPatch U X)
    (ud : UniqueDiffOn ℝ I) (cc : ContDiffOn ℝ 2 c I) (mc : MapsTo c I U) {t : ℝ} (ht : t ∈ I) :
    (∃ k : ℝ, D I (D I (X ∘ c)) t = k • N X (c t)) ↔
      D I (D I c) t = (field (E X) (F X) (G X) (c t,D I c t)).2 := by
  have hp := mc ht
  have q := quadratic h hp (D I c t)
  have reg := (h.gram_pos hp).ne'
  have a : D I (D I (X ∘ c)) t = _ := (accelerates h ud cc mc ht).derivWithin (ud t ht)
  rw [multiple h hp,a]
  unfold field
  dsimp only
  rw [← q,← equations _ _ _ (D I (D I c) t).1 (D I (D I c) t).2 _ reg,part_comb X]
  simp only [inner_add_left,real_inner_smul_left]
  have e : ⟪dv X (c t),Xu X (c t)⟫ = F X (c t) := real_inner_comm _ _
  rw [e]
  change (_ + (_*E X (c t)+_) = 0 ∧ _ + (_*F X (c t)+_*G X (c t)) = 0) ↔ _
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

lemma fieldSmooth {U : Set Q} {X : Q → W} (h : IsPatch U X) (p : State) (hp : p.1 ∈ U) :
    ContDiffAt ℝ 1 (field (E X) (F X) (G X)) p := by
  have a := h.smooth_part hp (1,0)
  have b := h.smooth_part hp (0,1)
  have e : ContDiffAt ℝ 2 (E X) p.1 := a.inner ℝ a
  have f : ContDiffAt ℝ 2 (F X) p.1 := a.inner ℝ b
  have g : ContDiffAt ℝ 2 (G X) p.1 := b.inner ℝ b
  have reg := (h.gram_pos hp).ne'
  have dE : ContDiffAt ℝ 1 (fderiv ℝ (E X)) p.1 := e.fderiv_right (by norm_num)
  have dF : ContDiffAt ℝ 1 (fderiv ℝ (F X)) p.1 := f.fderiv_right (by norm_num)
  have dG : ContDiffAt ℝ 1 (fderiv ℝ (G X)) p.1 := g.fderiv_right (by norm_num)
  have E1 : ContDiffAt ℝ 1 (E X) p.1 := e.of_le (by norm_num)
  have F1 : ContDiffAt ℝ 1 (F X) p.1 := f.of_le (by norm_num)
  have G1 : ContDiffAt ℝ 1 (G X) p.1 := g.of_le (by norm_num)
  unfold field accel rhs
  dsimp only
  fun_prop (disch := assumption)

/-- Two solutions that agree at one time agree near it. -/
lemma localUnique {f : State → State} {t : ℝ} {x y : ℝ → State} (hf : ContDiffAt ℝ 1 f (x t))
    (dx : ∀ᶠ s in 𝓝 t, HasDerivAt x (f (x s)) s) (dy : ∀ᶠ s in 𝓝 t, HasDerivAt y (f (y s)) s)
    (e : x t = y t) : x =ᶠ[𝓝 t] y := by
  obtain ⟨K,s,hs,lip⟩ := hf.exists_lipschitzOnWith
  exact ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => s)
    (.of_forall fun _ => lip)
    (dx.and (dx.self_of_nhds.continuousAt.eventually hs))
    (dy.and (dy.self_of_nhds.continuousAt.eventually (e ▸ hs))) e

/-- A geodesic on an open interval and its derivative solve the first-order system. -/
lemma solves {U : Set Q} {X : Q → W} (h : IsPatch U X) {a b : ℝ} {c : ℝ → Q}
    (g : IsGeodesic U X (Ioo a b) c) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (c s,D (Ioo a b) c s))
      (field (E X) (F X) (G X) (c t,D (Ioo a b) c t)) t := by
  have ud : UniqueDiffOn ℝ (Ioo a b) := isOpen_Ioo.uniqueDiffOn
  have nh := isOpen_Ioo.mem_nhds ht
  have e := (system h ud g.smooth g.inside ht).mp (g.normal t ht)
  have d := ((first g.smooth ht).hasDerivAt nh).prodMk ((second ud g.smooth ht).hasDerivAt nh)
  rw [e] at d
  exact d

/-- geo.surfaces.geodesics.proof, step 4: part (c). -/
theorem initial {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U) (w : Q) :
    ∃ ε > 0, ∃ c : ℝ → Q, (IsGeodesic U X (Ioo (-ε) ε) c ∧ c 0 = p ∧ deriv c 0 = w) ∧
      ∀ y : ℝ → Q, IsGeodesic U X (Ioo (-ε) ε) y → y 0 = p → deriv y 0 = w →
        EqOn y c (Ioo (-ε) ε) := by
  -- The solution of the first-order system, for times before and after 0.
  obtain ⟨α,hα⟩ := (fieldSmooth h (p,w) hp).exists_eventually_eq_hasDerivAt 0
  rw [← nhds_prod_eq] at hα
  have flow := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hα
  set C := α (p,w)
  have init : C 0 = (p,w) := flow.self_of_nhds.1
  have d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt C (field (E X) (F X) (G X) (C t)) t :=
    flow.mono fun _ h => h.2
  have inU : ∀ᶠ t in 𝓝 (0:ℝ), (C t).1 ∈ U :=
    (continuousAt_fst.comp d.self_of_nhds.continuousAt).eventually
      (h.isOpen.mem_nhds (by simpa [init] using hp))
  obtain ⟨ε,he,ball⟩ := Metric.eventually_nhds_iff_ball.mp (d.and inU)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at ball
  set I := Ioo (-ε) ε
  have ud : UniqueDiffOn ℝ I := isOpen_Ioo.uniqueDiffOn
  have zero : (0:ℝ) ∈ I := ⟨by linarith,he⟩
  have dc (t) (ht : t ∈ I) : HasDerivAt (fun s => (C s).1) (C t).2 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := C t)).comp_hasDerivAt t (ball t ht).1
  have dv (t) (ht : t ∈ I) : HasDerivAt (fun s => (C s).2) (field (E X) (F X) (G X) (C t)).2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := C t)).comp_hasDerivAt t (ball t ht).1
  have vel : EqOn (D I fun s => (C s).1) (fun s => (C s).2) I :=
    fun t ht => (dc t ht).hasDerivWithinAt.derivWithin (ud t ht)
  have acc : EqOn (D I fun s => (C s).2) (fun t => (field (E X) (F X) (G X) (C t)).2) I :=
    fun t ht => (dv t ht).hasDerivWithinAt.derivWithin (ud t ht)
  have c1 : ContDiffOn ℝ 1 (fun s => (C s).2) I := by
    refine (contDiffOn_one_iff_derivWithin ud).mpr
      ⟨fun t ht => (dv t ht).differentiableAt.differentiableWithinAt,ContinuousOn.congr ?_ acc⟩
    intro t ht
    exact (continuousAt_snd.comp ((fieldSmooth h (C t) (ball t ht).2).continuousAt.comp
      (ball t ht).1.continuousAt)).continuousWithinAt
  have c2 : ContDiffOn ℝ 2 (fun s => (C s).1) I := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_derivWithin ud]
    exact ⟨fun t ht => (dc t ht).differentiableAt.differentiableWithinAt,by simp,c1.congr vel⟩
  have mc : MapsTo (fun s => (C s).1) I U := fun t ht => (ball t ht).2
  refine ⟨ε,he,fun s => (C s).1,⟨⟨c2,mc,fun t ht => ?_⟩,by simp [init],
    by rw [(dc 0 zero).deriv,init]⟩,?_⟩
  · rw [system h ud c2 mc ht,vel ht,show D I (D I fun s => (C s).1) t = D I (fun s => (C s).2) t from
      derivWithin_congr vel (vel ht)]
    exact acc ht
  -- Uniqueness on the whole interval: the set of agreement is open and closed in it.
  intro y gy y0 y1
  let Y (s : ℝ) : State := (y s,D I y s)
  have dY (t) (ht : t ∈ I) : HasDerivAt Y (field (E X) (F X) (G X) (Y t)) t := solves h gy ht
  have near (t) (ht : t ∈ I) (e : C t = Y t) : C =ᶠ[𝓝 t] Y := by
    apply localUnique (fieldSmooth h (C t) (ball t ht).2) _ _ e
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (ball s hs).1
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using dY s hs
  have start : C 0 = Y 0 := by
    rw [init]
    simp only [Y,y0,D]
    rw [derivWithin_of_isOpen isOpen_Ioo zero,y1]
  have all : I ⊆ {t | C =ᶠ[𝓝 t] Y} := by
    apply isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨0,zero,near 0 zero start⟩
    rintro t ⟨tc,ht⟩
    apply near t ht
    have fr : ∃ᶠ s in 𝓝 t, C s = Y s :=
      (mem_closure_iff_frequently.mp tc).mono fun s hs => hs.self_of_nhds
    exact tendsto_nhds_unique_of_frequently_eq (ball t ht).1.continuousAt (dY t ht).continuousAt fr
  intro t ht
  exact (congrArg Prod.fst (all ht).self_of_nhds).symm

end Arche.Lessons.Surfaces.GeodesicEquation
