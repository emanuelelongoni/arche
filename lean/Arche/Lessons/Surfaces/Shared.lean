import Mathlib

/-! Patches in space, their normal and the two fundamental forms, for the files of this folder.
Vectors are triples of real numbers with the usual scalar product `dot`. -/

namespace Arche.Lessons.Surfaces.Shared
open Real Set
noncomputable section

abbrev Par := ℝ × ℝ
abbrev Vec := ℝ × ℝ × ℝ

def dot (a b : Vec) : ℝ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : Vec) : Vec :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)

/-! ### Algebra -/

lemma dot_comm (a b : Vec) : dot a b = dot b a := by unfold dot; ring
lemma dot_add (a b c : Vec) : dot a (b+c) = dot a b + dot a c := by simp [dot]; ring
lemma add_dot (a b c : Vec) : dot (a+b) c = dot a c + dot b c := by simp [dot]; ring
lemma dot_smul (r : ℝ) (a b : Vec) : dot a (r•b) = r * dot a b := by simp [dot]; ring
lemma smul_dot (r : ℝ) (a b : Vec) : dot (r•a) b = r * dot a b := by simp [dot]; ring
lemma dot_neg (a b : Vec) : dot a (-b) = -dot a b := by simp [dot]; ring
lemma neg_dot (a b : Vec) : dot (-a) b = -dot a b := by simp [dot]; ring
lemma cross_left (a b : Vec) : dot (cross a b) a = 0 := by simp [dot,cross]; ring
lemma cross_right (a b : Vec) : dot (cross a b) b = 0 := by simp [dot,cross]; ring
lemma cross_smul (r s : ℝ) (a b : Vec) : cross (r•a) (s•b) = (r*s)•cross a b := by
  ext <;> simp [cross] <;> ring
lemma lagrange (a b c d : Vec) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp [dot,cross]; ring

lemma dot_nonneg (a : Vec) : 0 ≤ dot a a := by
  unfold dot; nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
lemma dot_eq_zero {a : Vec} (h : dot a a = 0) : a = 0 := by
  unfold dot at h
  have h1 : a.1 = 0 := by nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have h2 : a.2.1 = 0 := by nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have h3 : a.2.2 = 0 := by nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- A vector in terms of two others and their product. -/
lemma expand (a b y : Vec) : dot (cross a b) (cross a b) • y = dot y (cross a b) • cross a b +
    (dot y a * dot b b - dot y b * dot a b) • a + (dot y b * dot a a - dot y a * dot a b) • b := by
  ext <;> simp [dot,cross] <;> ring

lemma independent_iff (a b : Vec) :
    LinearIndependent ℝ ![a,b] ↔ 0 < dot (cross a b) (cross a b) := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne (dot_nonneg _) fun e => ?_
    have lag := lagrange a b a b
    have z : (-dot a b)•a + (dot a a)•b = 0 := by
      apply dot_eq_zero
      simp only [dot_add,add_dot,dot_smul,smul_dot,dot_comm b a] at lag ⊢
      linear_combination (dot a a) * (e.trans lag).symm
    have s := h _ _ z
    have a0 := dot_eq_zero s.2
    have t := h 1 0 (by simp [a0])
    exact one_ne_zero t.1
  · intro h s t e
    have ne : cross a b ≠ 0 := by rintro z; simp [z,dot] at h
    have h1 : s • cross a b = cross (s•a+t•b) b := by ext <;> simp [cross] <;> ring
    have h2 : t • cross a b = cross a (s•a+t•b) := by ext <;> simp [cross] <;> ring
    rw [e] at h1 h2
    have z1 : cross 0 b = 0 := by simp [cross]
    have z2 : cross a 0 = 0 := by simp [cross]
    rw [z1] at h1; rw [z2] at h2
    exact ⟨(smul_eq_zero.mp h1).resolve_right ne,(smul_eq_zero.mp h2).resolve_right ne⟩

/-! ### Calculus -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']

lemma contDiffOn_dot {n : WithTop ℕ∞} {f g : E → Vec} {s : Set E} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) : ContDiffOn ℝ n (fun x => dot (f x) (g x)) s := by
  unfold dot; fun_prop
lemma contDiffOn_cross {n : WithTop ℕ∞} {f g : E → Vec} {s : Set E} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) : ContDiffOn ℝ n (fun x => cross (f x) (g x)) s := by
  unfold cross; fun_prop

lemma hasDerivAt_dot {f g : ℝ → Vec} {f' g' : Vec} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => dot (f s) (g s)) (dot f' (g t) + dot (f t) g') t := by
  have f1 : HasDerivAt (fun s => (f s).1) f'.1 t := hf.fst
  have f2 : HasDerivAt (fun s => (f s).2.1) f'.2.1 t := hf.snd.fst
  have f3 : HasDerivAt (fun s => (f s).2.2) f'.2.2 t := hf.snd.snd
  have g1 : HasDerivAt (fun s => (g s).1) g'.1 t := hg.fst
  have g2 : HasDerivAt (fun s => (g s).2.1) g'.2.1 t := hg.snd.fst
  have g3 : HasDerivAt (fun s => (g s).2.2) g'.2.2 t := hg.snd.snd
  have h := ((f1.mul g1).add (f2.mul g2)).add (f3.mul g3)
  exact HasDerivAt.congr_deriv h (by unfold dot; ring)

/-- The derivative in the direction `w`. -/
def D (w : Par) (f : Par → E) (p : Par) : E := fderiv ℝ f p w
/-- The two partial derivatives. -/
abbrev du (f : Par → E) := D (1,0) f
abbrev dv (f : Par → E) := D (0,1) f

lemma D_line {f : Par → E} {p : Par} (h : DifferentiableAt ℝ f p) (w : Par) :
    HasDerivAt (fun t : ℝ => f (p+t•w)) (D w f p) 0 := by
  have l : HasDerivAt (fun t : ℝ => p+t•w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)

lemma du_eq {f : Par → E} {p : Par} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ => f (t,p.2)) (du f p) p.1 := by
  have l : HasDerivAt (fun t : ℝ => (t,p.2)) ((1:ℝ),(0:ℝ)) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq _ l rfl
lemma dv_eq {f : Par → E} {p : Par} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ => f (p.1,t)) (dv f p) p.2 := by
  have l : HasDerivAt (fun t : ℝ => (p.1,t)) ((0:ℝ),(1:ℝ)) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq _ l rfl

lemma contDiffOn_D {f : Par → E} {U : Set Par} (hU : IsOpen U) {n m : WithTop ℕ∞}
    (h : ContDiffOn ℝ n f U) (hm : m+1 ≤ n) (w : Par) : ContDiffOn ℝ m (D w f) U :=
  (h.fderiv_of_isOpen hU hm).clm_apply contDiffOn_const

lemma D_comm {f : Par → E} {U : Set Par} (hU : IsOpen U) (h : ContDiffOn ℝ 2 f U)
    {p : Par} (hp : p ∈ U) (v w : Par) : D v (D w f) p = D w (D v f) p := by
  have a := h.contDiffAt (hU.mem_nhds hp)
  have d : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (a.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e (v w : Par) : D v (D w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
    unfold D
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [e,e]
  exact a.isSymmSndFDerivAt (by simp) v w

lemma D_dot {f g : Par → Vec} {p : Par} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (w : Par) :
    D w (fun q => dot (f q) (g q)) p = dot (D w f p) (g p) + dot (f p) (D w g p) := by
  have dd : DifferentiableAt ℝ (fun q => dot (f q) (g q)) p := by unfold dot; fun_prop
  have h := hasDerivAt_dot (D_line hf w) (D_line hg w)
  simpa using (D_line dd w).unique h

lemma D_congr {f g : Par → E} {U : Set Par} (hU : IsOpen U) (h : EqOn f g U) {p : Par}
    (hp : p ∈ U) (w : Par) : D w f p = D w g p := by
  unfold D
  rw [(h.eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq]

lemma D_const {U : Set Par} (hU : IsOpen U) {f : Par → E} {c : E} (h : ∀ q ∈ U, f q = c)
    {p : Par} (hp : p ∈ U) (w : Par) : D w f p = 0 := by
  rw [D_congr hU (g := fun _ => c) h hp]
  simp [D]

/-! ### Patches -/

/-- A patch in the sense of geo.surfaces.patch. -/
structure Patch (X : Par → Vec) (U : Set Par) : Prop where
  smooth : ContDiffOn ℝ 3 X U
  regular : ∀ p ∈ U, LinearIndependent ℝ ![du X p, dv X p]

variable (X : Par → Vec) (p : Par)
def W : Vec := cross (du X p) (dv X p)
/-- The unit normal. -/
def N : Vec := (√(dot (W X p) (W X p)))⁻¹ • W X p
/-- The first fundamental form. -/
def E₁ : ℝ := dot (du X p) (du X p)
def F₁ : ℝ := dot (du X p) (dv X p)
def G₁ : ℝ := dot (dv X p) (dv X p)
/-- The second fundamental form. -/
def L₂ : ℝ := dot (du (du X) p) (N X p)
def M₂ : ℝ := dot (dv (du X) p) (N X p)
def P₂ : ℝ := dot (dv (dv X) p) (N X p)
/-- The element of area. -/
def dens : ℝ := √(E₁ X p * G₁ X p - F₁ X p^2)
/-- Gauss curvature and mean curvature, by the formulas of geo.surfaces.curvature. -/
def K : ℝ := (L₂ X p * P₂ X p - M₂ X p^2) / (E₁ X p * G₁ X p - F₁ X p^2)
def H : ℝ := (E₁ X p * P₂ X p - 2*F₁ X p * M₂ X p + G₁ X p * L₂ X p) /
  (2*(E₁ X p * G₁ X p - F₁ X p^2))

variable {X p}
lemma W_sq : dot (W X p) (W X p) = E₁ X p * G₁ X p - F₁ X p^2 := by
  rw [W,lagrange,dot_comm (dv X p) (du X p)]; unfold E₁ F₁ G₁; ring
lemma dens_eq : dens X p = √(dot (W X p) (W X p)) := by rw [W_sq]; rfl

section
variable {U : Set Par} (hU : IsOpen U)
include hU

omit hU in
lemma Patch.pos {X : Par → Vec} (h : Patch X U) {p : Par} (hp : p ∈ U) :
    0 < dot (W X p) (W X p) := (independent_iff _ _).mp (h.regular p hp)

omit hU in
lemma N_unit (h : 0 < dot (W X p) (W X p)) : dot (N X p) (N X p) = 1 := by
  rw [N,dot_smul,smul_dot]
  have s := sq_sqrt h.le
  have r := sqrt_pos.mpr h
  field_simp
  exact s.symm
omit hU in
lemma N_du : dot (N X p) (du X p) = 0 := by rw [N,smul_dot,W,cross_left,mul_zero]
omit hU in
lemma N_dv : dot (N X p) (dv X p) = 0 := by rw [N,smul_dot,W,cross_right,mul_zero]
omit hU in
lemma W_N (h : 0 < dot (W X p) (W X p)) : W X p = dens X p • N X p := by
  rw [dens_eq,N,smul_smul,mul_inv_cancel₀ (sqrt_pos.mpr h).ne',one_smul]

/-- The normal has one derivative less than the patch. -/
lemma contDiffOn_N {n m : WithTop ℕ∞} (hx : ContDiffOn ℝ n X U) (hm : m+1 ≤ n)
    (hp : ∀ p ∈ U, 0 < dot (W X p) (W X p)) : ContDiffOn ℝ m (N X) U := by
  have w : ContDiffOn ℝ m (W X) U := contDiffOn_cross (contDiffOn_D hU hx hm _)
    (contDiffOn_D hU hx hm _)
  exact (((contDiffOn_dot w w).sqrt fun p h => (hp p h).ne').inv
    fun p h => (sqrt_pos.mpr (hp p h)).ne').smul w

lemma Patch.normalDiff (h : Patch X U) (hp : p ∈ U) : DifferentiableAt ℝ (N X) p :=
  ((contDiffOn_N hU h.smooth (m := 2) (by norm_num) fun _ => h.pos).contDiffAt
    (hU.mem_nhds hp)).differentiableAt two_ne_zero

lemma Patch.partialDiff (h : Patch X U) (hp : p ∈ U) (w : Par) :
    DifferentiableAt ℝ (D w X) p :=
  ((contDiffOn_D hU h.smooth (m := 2) (by norm_num) w).contDiffAt
    (hU.mem_nhds hp)).differentiableAt two_ne_zero

/-- Differentiate `⟨N,N⟩ = 1`, `⟨N,X_u⟩ = 0` and `⟨N,X_v⟩ = 0`. -/
lemma Patch.DN_N (h : Patch X U) (hp : p ∈ U) (w : Par) :
    dot (D w (N X) p) (N X p) = 0 := by
  have nd := h.normalDiff hU hp
  have d := D_dot nd nd w
  rw [D_const hU (c := 1) (fun q hq => N_unit (h.pos hq)) hp,
    dot_comm (N X p) (D w (N X) p)] at d
  linarith

lemma Patch.DN_du (h : Patch X U) (hp : p ∈ U) (w : Par) :
    dot (D w (N X) p) (du X p) = -dot (D w (du X) p) (N X p) := by
  have d := D_dot (h.normalDiff hU hp) (h.partialDiff hU hp (1,0)) w
  rw [D_const hU (c := 0) (fun q hq => N_du) hp,dot_comm (N X p)] at d
  linarith

lemma Patch.DN_dv (h : Patch X U) (hp : p ∈ U) (w : Par) :
    dot (D w (N X) p) (dv X p) = -dot (D w (dv X) p) (N X p) := by
  have d := D_dot (h.normalDiff hU hp) (h.partialDiff hU hp (0,1)) w
  rw [D_const hU (c := 0) (fun q hq => N_dv) hp,dot_comm (N X p)] at d
  linarith

lemma Patch.mixed (h : Patch X U) (hp : p ∈ U) : du (dv X) p = dv (du X) p :=
  D_comm hU (h.smooth.of_le (by norm_num)) hp _ _

/-- The shape operator. The matrix `(a b; c d)` is that of `A` in the basis `X_u, X_v` when
`A X_u = -N_u` and `A X_v = -N_v`. Its determinant is `K` and half its trace is `H`. -/
theorem shape (h : Patch X U) (hp : p ∈ U) : ∃ a b c d : ℝ,
    du (N X) p = -(a • du X p + c • dv X p) ∧ dv (N X) p = -(b • du X p + d • dv X p) ∧
    a*d-b*c = K X p ∧ (a+d)/2 = H X p := by
  have pos := h.pos hp
  have nn := h.DN_N hU hp
  have nu := h.DN_du hU hp
  have nv := h.DN_dv hU hp
  have mix := h.mixed hU hp
  have ne := pos.ne'
  have ex (w : Par) := expand (du X p) (dv X p) (D w (N X) p)
  have nw (w : Par) : dot (D w (N X) p) (cross (du X p) (dv X p)) = 0 := by
    change dot _ (W X p) = 0
    rw [W_N pos,dot_smul,nn,mul_zero]
  have key (w : Par) (l m : ℝ) (hl : dot (D w (du X) p) (N X p) = l)
      (hm : dot (D w (dv X) p) (N X p) = m) : D w (N X) p =
      -(((l*G₁ X p-m*F₁ X p)/(E₁ X p * G₁ X p - F₁ X p^2)) • du X p +
        ((m*E₁ X p-l*F₁ X p)/(E₁ X p * G₁ X p - F₁ X p^2)) • dv X p) := by
    have e := ex w
    rw [nw,nu,nv,hl,hm,zero_smul,zero_add] at e
    change dot (W X p) (W X p) • _ = _ at e
    rw [← W_sq]
    have e2 := congrArg (fun y => (dot (W X p) (W X p))⁻¹ • y) e
    simp only [smul_smul,inv_mul_cancel₀ ne,one_smul] at e2
    rw [e2]
    unfold E₁ F₁ G₁
    ext <;> simp <;> field_simp <;> ring
  rw [W_sq] at ne
  refine ⟨_,_,_,_,key (1,0) (L₂ X p) (M₂ X p) rfl (congrArg (fun y => dot y (N X p)) mix),
    key (0,1) (M₂ X p) (P₂ X p) rfl rfl,?_,?_⟩
  · unfold K
    generalize hr : E₁ X p * G₁ X p - F₁ X p^2 = r at ne ⊢
    field_simp
    rw [← hr]
    ring
  · unfold H
    generalize E₁ X p * G₁ X p - F₁ X p^2 = r at ne ⊢
    field_simp; ring
end

end
end Arche.Lessons.Surfaces.Shared
