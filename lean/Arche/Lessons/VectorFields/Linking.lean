import Arche.Lessons.VectorFields.SphereCount
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped Matrix
namespace Arche.Lessons.VectorFields.Linking
open Squares Charts SphereCount

/-- The Euclidean length. -/
def len (x : V) : ℝ := √(x ⬝ᵥ x)

/-- Gauss's integral for curves with the periods `a` and `b`. -/
def lk (a b : ℝ) (γ δ : ℝ → V) : ℝ :=
  1/(4*Real.pi)*∫ s in (0:ℝ)..a, ∫ t in (0:ℝ)..b,
    det3 (γ s-δ t) (deriv γ s) (deriv δ t)/len (γ s-δ t)^3

/-- Two disjoint closed curves, twice continuously differentiable. -/
structure Curves (a b : ℝ) (γ δ : ℝ → V) : Prop where
  apos : 0 < a
  bpos : 0 < b
  smooth1 : ContDiff ℝ 2 γ
  smooth2 : ContDiff ℝ 2 δ
  period1 : Function.Periodic γ a
  period2 : Function.Periodic δ b
  disjoint : ∀ s t, γ s ≠ δ t

lemma dot_pos {x : V} (h : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simp only [dotProduct,Fin.sum_univ_three]
  by_contra! k
  refine h (funext fun i => ?_)
  have a := sq_nonneg (x 0); have b := sq_nonneg (x 1); have c := sq_nonneg (x 2)
  fin_cases i <;> simp <;> nlinarith

lemma len_pos {x : V} (h : x ≠ 0) : 0 < len x := Real.sqrt_pos.mpr (dot_pos h)
lemma len_sq (x : V) : len x*len x = x ⬝ᵥ x := Real.mul_self_sqrt (by
  simp only [dotProduct,Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)])

section basic
variable {a b : ℝ} {γ δ : ℝ → V}

/-- The integrand of Gauss's integral. -/
def kern (γ δ : ℝ → V) (s t : ℝ) : ℝ := det3 (γ s-δ t) (deriv γ s) (deriv δ t)/len (γ s-δ t)^3

lemma lk_eq : lk a b γ δ =
    1/(4*Real.pi)*∫ s in (0:ℝ)..a, ∫ t in (0:ℝ)..b, kern γ δ s t := rfl

lemma kern_scale (s t : ℝ) : kern (fun s => γ (a*s)) (fun t => δ (b*t)) s t =
    a*(b*kern γ δ (a*s) (b*t)) := by
  have h1 : deriv (fun s => γ (a*s)) s = a • deriv γ (a*s) := deriv_comp_mul_left a γ s
  have h2 : deriv (fun t => δ (b*t)) t = b • deriv δ (b*t) := deriv_comp_mul_left b δ t
  simp only [kern,h1,h2,det3_eq,Pi.smul_apply,smul_eq_mul]
  ring

lemma scale : lk a b γ δ = lk 1 1 (fun s => γ (a*s)) fun t => δ (b*t) := by
  have sub (c : ℝ) (F : ℝ → ℝ) : ∫ x in (0:ℝ)..c, F x = c*∫ x in (0:ℝ)..1, F (c*x) := by
    have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) F c
    rw [mul_zero,mul_one] at this
    exact this.symm
  rw [lk_eq,lk_eq,sub a]
  simp only [kern_scale,intervalIntegral.integral_const_mul]
  congr 2
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => sub b _

lemma Curves.scale (C : Curves a b γ δ) :
    Curves 1 1 (fun s => γ (a*s)) fun t => δ (b*t) where
  apos := one_pos
  bpos := one_pos
  smooth1 := C.smooth1.comp (contDiff_const.mul contDiff_id)
  smooth2 := C.smooth2.comp (contDiff_const.mul contDiff_id)
  period1 s := by simp only [mul_add,mul_one]; exact C.period1 _
  period2 s := by simp only [mul_add,mul_one]; exact C.period2 _
  disjoint _ _ := C.disjoint _ _

lemma dper {c : ℝ} {γ : ℝ → V} (h : Function.Periodic γ c) : Function.Periodic (deriv γ) c := fun s => by
  rw [← deriv_comp_add_const]
  congr 1
  exact funext h

lemma overPeriod {c : ℝ} {F : ℝ → ℝ} (h : Function.Periodic F c) (d : ℝ) :
    ∫ x in (0:ℝ)..c, F (x+d) = ∫ x in (0:ℝ)..c, F x := by
  rw [intervalIntegral.integral_comp_add_right F d,zero_add,add_comm c]
  simpa using h.intervalIntegral_add_eq d 0

lemma kern_shift (c d s t : ℝ) : kern (fun s => γ (s+c)) (fun t => δ (t+d)) s t =
    kern γ δ (s+c) (t+d) := by
  simp only [kern,deriv_comp_add_const]

/-- A shift of the parameters changes nothing. -/
lemma lk_shift (C : Curves a b γ δ) (c d : ℝ) :
    lk a b (fun s => γ (s+c)) (fun t => δ (t+d)) = lk a b γ δ := by
  have p2 (s : ℝ) : Function.Periodic (kern γ δ s) b := fun t => by
    simp only [kern,C.period2 t,dper C.period2 t]
  have p1 : Function.Periodic (fun s => ∫ t in (0:ℝ)..b, kern γ δ s t) a := fun s => by
    simp only [kern,C.period1 s,dper C.period1 s]
  simp only [lk_eq,kern_shift,overPeriod (p2 _)]
  rw [overPeriod p1]

lemma Curves.shift (C : Curves a b γ δ) (c d : ℝ) :
    Curves a b (fun s => γ (s+c)) fun t => δ (t+d) where
  apos := C.apos
  bpos := C.bpos
  smooth1 := C.smooth1.comp (contDiff_id.add contDiff_const)
  smooth2 := C.smooth2.comp (contDiff_id.add contDiff_const)
  period1 s := by simp only [add_right_comm s a c]; exact C.period1 _
  period2 s := by simp only [add_right_comm s b d]; exact C.period2 _
  disjoint _ _ := C.disjoint _ _

/-- The direction of `γ(s) - δ(t)`. -/
def dir (γ δ : ℝ → V) (p : P) : V := (len (γ p.1-δ p.2))⁻¹ • (γ p.1-δ p.2)

lemma len_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → V} {n : WithTop ℕ∞} {p : E}
    (h : ContDiffAt ℝ n X p) (nz : X p ≠ 0) : ContDiffAt ℝ n (fun p => len (X p)) p := by
  have := contDiffAt_pi.mp h
  refine ContDiffAt.sqrt ?_ (dot_pos nz).ne'
  simp only [dotProduct]
  exact ContDiffAt.sum fun i _ => (this i).mul (this i)

lemma dir_smooth (C : Curves a b γ δ) : ContDiff ℝ 2 (dir γ δ) := by
  have X : ContDiff ℝ 2 fun p : P => γ p.1-δ p.2 :=
    (C.smooth1.comp contDiff_fst).sub (C.smooth2.comp contDiff_snd)
  rw [contDiff_iff_contDiffAt] at X ⊢
  intro p
  have nz := sub_ne_zero.mpr (C.disjoint p.1 p.2)
  exact ((len_smooth (X p) nz).inv (len_pos nz).ne').smul (X p)

/-- The derivative of `X/|X|` in the direction `v`. -/
lemma unitD {X : P → V} {p v : P} (h : DifferentiableAt ℝ X p) (nz : X p ≠ 0) :
    fderiv ℝ (fun p => (len (X p))⁻¹ • X p) p v =
      (len (X p))⁻¹ • fderiv ℝ X p v-((X p ⬝ᵥ fderiv ℝ X p v)/len (X p)^3) • X p := by
  have k (i : Fin 3) := hasFDerivAt_pi'.mp h.hasFDerivAt i
  have pos : X p 0*X p 0+X p 1*X p 1+X p 2*X p 2 ≠ 0 := (by have := dot_pos nz; simp only [dotProduct,Fin.sum_univ_three] at this; exact this.ne')
  have sq : HasFDerivAt (fun p => X p 0*X p 0+X p 1*X p 1+X p 2*X p 2) _ p :=
    (((k 0).mul (k 0)).add ((k 1).mul (k 1))).add ((k 2).mul (k 2))
  have d := sq.sqrt pos
  have e : (fun p => len (X p)) = fun p => √(X p 0*X p 0+X p 1*X p 1+X p 2*X p 2) := by
    funext p; simp [len,dotProduct,Fin.sum_univ_three]
  have L := d
  rw [← e] at L
  have l0 := (len_pos nz).ne'
  have I : HasFDerivAt (fun p => (len (X p))⁻¹) _ p := (hasDerivAt_inv l0).comp_hasFDerivAt p L
  have T : HasFDerivAt (fun p => (len (X p))⁻¹ • X p) _ p := I.smul h.hasFDerivAt
  rw [T.fderiv]
  have r : √(X p 0*X p 0+X p 1*X p 1+X p 2*X p 2) = len (X p) := (congrFun e p).symm
  ext i
  simp [dotProduct,Fin.sum_univ_three,r]
  field_simp
  ring

lemma XD (C : Curves a b γ δ) (p : P) : DifferentiableAt ℝ (fun p : P => γ p.1-δ p.2) p ∧
    fderiv ℝ (fun p : P => γ p.1-δ p.2) p (1,0) = deriv γ p.1 ∧
    fderiv ℝ (fun p : P => γ p.1-δ p.2) p (0,1) = -deriv δ p.2 := by
  have g := (C.smooth1.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have d := (C.smooth2.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd
  have h : HasFDerivAt (fun p : P => γ p.1-δ p.2) _ p := g.sub d
  refine ⟨h.differentiableAt,?_,?_⟩ <;> rw [h.fderiv] <;> simp

lemma dirD (C : Curves a b γ δ) (p : P) :
    ds (dir γ δ) p = (len (γ p.1-δ p.2))⁻¹ • deriv γ p.1-
      (((γ p.1-δ p.2) ⬝ᵥ deriv γ p.1)/len (γ p.1-δ p.2)^3) • (γ p.1-δ p.2) ∧
    dt (dir γ δ) p = (len (γ p.1-δ p.2))⁻¹ • (-deriv δ p.2)-
      (((γ p.1-δ p.2) ⬝ᵥ (-deriv δ p.2))/len (γ p.1-δ p.2)^3) • (γ p.1-δ p.2) := by
  obtain ⟨h,h1,h2⟩ := XD C p
  have nz := sub_ne_zero.mpr (C.disjoint p.1 p.2)
  constructor
  · rw [← h1]; exact unitD h nz
  · rw [← h2]; exact unitD h nz

/-- top.intersections.linking.proof, step 1, the determinants. -/
lemma dirJ (C : Curves a b γ δ) (p : P) : J (dir γ δ) p =
    -(det3 (γ p.1-δ p.2) (deriv γ p.1) (deriv δ p.2)/len (γ p.1-δ p.2)^3) := by
  rw [J,(dirD C p).1,(dirD C p).2,dir]
  generalize γ p.1-δ p.2 = X
  simp only [det3_eq,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

end basic

section unit
variable {γ δ : ℝ → V} (C : Curves 1 1 γ δ)
include C

lemma dir_family : Family torus fun _ : Unit => dir γ δ where
  compatible _ k u _ := by
    have g : γ 1 = γ 0 := by simpa using C.period1 0
    have d : δ 1 = δ 0 := by simpa using C.period2 0
    fin_cases k <;> simp [torus,side,dir,g,d]
  smooth _ := ⟨univ,isOpen_univ,subset_univ _,(dir_smooth C).contDiffOn⟩
  sphere _ p _ := by
    have nz := sub_ne_zero.mpr (C.disjoint p.1 p.2)
    have l0 := (len_pos nz).ne'
    change _ ⬝ᵥ _ = _
    rw [dir,smul_dotProduct,dotProduct_smul,← len_sq,smul_eq_mul,smul_eq_mul]
    field_simp

/-- top.intersections.linking.proof, step 1. -/
theorem step1 : lk 1 1 γ δ = -A fun _ : Unit => dir γ δ := by
  simp only [A,dirJ C,Finset.univ_unique,Finset.sum_singleton,intervalIntegral.integral_neg,lk]
  ring

end unit

section parts
variable {a b : ℝ} {γ δ : ℝ → V}

lemma kern_cont (C : Curves a b γ δ) : Continuous fun p : P => kern γ δ p.1 p.2 := by
  have g := C.smooth1.continuous
  have d := C.smooth2.continuous
  have g' := C.smooth1.continuous_deriv (by norm_num)
  have d' := C.smooth2.continuous_deriv (by norm_num)
  have n : Continuous fun p : P => len (γ p.1-δ p.2) := by
    simp only [len,dotProduct,Pi.sub_apply]
    fun_prop
  have k : Continuous fun p : P => det3 (γ p.1-δ p.2) (deriv γ p.1) (deriv δ p.2) := by
    simp only [det3_eq,Pi.sub_apply]
    fun_prop
  exact k.div (n.pow 3) fun p => pow_ne_zero 3 (len_pos (sub_ne_zero.mpr (C.disjoint _ _))).ne'

lemma len_neg (x : V) : len (-x) = len x := by simp [len]

/-- top.intersections.linking.proof, step 2, part (a). -/
theorem parta (C : Curves a b γ δ) : (∃ n : ℤ, lk a b γ δ = n) ∧ lk b a δ γ = lk a b γ δ ∧
    lk a b (fun s => γ (-s)) δ = -lk a b γ δ ∧ lk a b γ (fun t => δ (-t)) = -lk a b γ δ := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨n,hn⟩ := integer (dir_family C.scale)
    exact ⟨-n,by rw [scale,step1 C.scale,hn]; push_cast; ring⟩
  · have e (s t : ℝ) : kern δ γ t s = kern γ δ s t := by
      rw [kern,kern,← neg_sub (γ s),len_neg]
      simp only [det3_eq,Pi.neg_apply]
      ring
    have sw : ∫ t in (0:ℝ)..b, ∫ s in (0:ℝ)..a, kern γ δ s t =
        ∫ s in (0:ℝ)..a, ∫ t in (0:ℝ)..b, kern γ δ s t :=
      (intervalIntegral_intervalIntegral_swap (F := kern γ δ)
        (((kern_cont C).continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
            (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))).symm
    rw [lk_eq,lk_eq,← sw]
    simp only [e]
  · have e (s t : ℝ) : kern (fun s => γ (-s)) δ s t = -kern γ δ (-s) t := by
      have h : deriv (fun s => γ (-s)) s = -deriv γ (-s) := deriv_comp_neg γ s
      simp only [kern,h,det3_eq,Pi.neg_apply]
      ring
    have p1 : Function.Periodic (fun s => ∫ t in (0:ℝ)..b, kern γ δ s t) a := fun s => by
      simp only [kern,C.period1 s,dper C.period1 s]
    simp only [lk_eq,e,intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_neg (fun s => ∫ t in (0:ℝ)..b, kern γ δ s t)]
    have := p1.intervalIntegral_add_eq (-a) 0
    rw [neg_add_cancel,zero_add] at this
    rw [neg_zero,this,mul_neg]
  · have e (s t : ℝ) : kern γ (fun t => δ (-t)) s t = -kern γ δ s (-t) := by
      have h : deriv (fun t => δ (-t)) t = -deriv δ (-t) := deriv_comp_neg δ t
      simp only [kern,h,det3_eq,Pi.neg_apply]
      ring
    have p2 (s : ℝ) : Function.Periodic (kern γ δ s) b := fun t => by
      simp only [kern,C.period2 t,dper C.period2 t]
    have r (s : ℝ) : ∫ t in (0:ℝ)..b, kern γ δ s (-t) = ∫ t in (0:ℝ)..b, kern γ δ s t := by
      rw [intervalIntegral.integral_comp_neg (kern γ δ s)]
      have := (p2 s).intervalIntegral_add_eq (-b) 0
      rw [neg_add_cancel,zero_add] at this
      rw [neg_zero,this]
    simp only [lk_eq,e,intervalIntegral.integral_neg,r,mul_neg]

/-- top.intersections.linking.proof, step 2, part (b). -/
theorem partb {γ δ : ℝ → ℝ → V} (C : ∀ u ∈ Icc (0:ℝ) 1, Curves a b (γ u) (δ u))
    (g : ContinuousOn (fun x : P => γ x.1 x.2) (Icc 0 1 ×ˢ univ))
    (g' : ContinuousOn (fun x : P => deriv (γ x.1) x.2) (Icc 0 1 ×ˢ univ))
    (d : ContinuousOn (fun x : P => δ x.1 x.2) (Icc 0 1 ×ˢ univ))
    (d' : ContinuousOn (fun x : P => deriv (δ x.1) x.2) (Icc 0 1 ×ˢ univ)) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, lk a b (γ u) (δ u) = lk a b (γ v) (δ v) := by
  let G (u s : ℝ) := γ u (a*s)
  let D (u t : ℝ) := δ u (b*t)
  have C1 (u) (hu : u ∈ Icc (0:ℝ) 1) : Curves 1 1 (G u) (D u) := (C u hu).scale
  let T : Set (ℝ × P) := Icc 0 1 ×ˢ Q
  have e1 : ContinuousOn (fun x : ℝ × P => G x.1 x.2.1) T :=
    g.comp (f := fun x : ℝ × P => (x.1,a*x.2.1)) (by fun_prop) fun x (hx : x ∈ T) => ⟨hx.1,mem_univ _⟩
  have e2 : ContinuousOn (fun x : ℝ × P => D x.1 x.2.2) T :=
    d.comp (f := fun x : ℝ × P => (x.1,b*x.2.2)) (by fun_prop) fun x (hx : x ∈ T) => ⟨hx.1,mem_univ _⟩
  have e3 : ContinuousOn (fun x : ℝ × P => deriv (G x.1) x.2.1) T := by
    have : ContinuousOn (fun x : ℝ × P => a • deriv (γ x.1) (a*x.2.1)) T :=
      (g'.comp (f := fun x : ℝ × P => (x.1,a*x.2.1)) (by fun_prop) fun x (hx : x ∈ T) => ⟨hx.1,mem_univ _⟩).const_smul a
    exact this.congr fun x _ => deriv_comp_mul_left a (γ x.1) x.2.1
  have e4 : ContinuousOn (fun x : ℝ × P => deriv (D x.1) x.2.2) T := by
    have : ContinuousOn (fun x : ℝ × P => b • deriv (δ x.1) (b*x.2.2)) T :=
      (d'.comp (f := fun x : ℝ × P => (x.1,b*x.2.2)) (by fun_prop) fun x (hx : x ∈ T) => ⟨hx.1,mem_univ _⟩).const_smul b
    exact this.congr fun x _ => deriv_comp_mul_left b (δ x.1) x.2.2
  have eX := e1.sub e2
  have dot {f g : ℝ × P → V} (hf : ContinuousOn f T) (hg : ContinuousOn g T) :
      ContinuousOn (fun x => f x ⬝ᵥ g x) T := by
    have := continuousOn_pi.mp hf
    have := continuousOn_pi.mp hg
    simp only [dotProduct]
    fun_prop
  have eL : ContinuousOn (fun x : ℝ × P => len (G x.1 x.2.1-D x.1 x.2.2)) T := (dot eX eX).sqrt
  have nz : ∀ x ∈ T, len (G x.1 x.2.1-D x.1 x.2.2) ≠ 0 := fun x hx =>
    (len_pos (sub_ne_zero.mpr ((C1 x.1 hx.1).disjoint _ _))).ne'
  have part {w : ℝ × P → V} (hw : ContinuousOn w T) : ContinuousOn (fun x : ℝ × P =>
      (len (G x.1 x.2.1-D x.1 x.2.2))⁻¹ • w x-
      (((G x.1 x.2.1-D x.1 x.2.2) ⬝ᵥ w x)/len (G x.1 x.2.1-D x.1 x.2.2)^3) • (G x.1 x.2.1-D x.1 x.2.2)) T :=
    ((eL.inv₀ nz).smul hw).sub (((dot eX hw).div (eL.pow 3) fun x hx => pow_ne_zero 3 (nz x hx)).smul eX)
  have H := step4 (σ := torus) (f := fun u (_ : Unit) => dir (G u) (D u))
    (fun u hu => dir_family (C1 u hu)) (fun _ => (eL.inv₀ nz).smul eX)
    (fun _ => (part e3).congr fun x hx => (dirD (C1 x.1 hx.1) x.2).1)
    (fun _ => (part e4.neg).congr fun x hx => (dirD (C1 x.1 hx.1) x.2).2)
  intro u hu v hv
  rw [scale,scale (γ := γ v)]
  change lk 1 1 (G u) (D u) = lk 1 1 (G v) (D v)
  rw [step1 (C1 u hu),step1 (C1 v hv),H u hu v hv]
end parts

/-- The projection to the plane of the first two coordinates. -/
def pr (x : V) : P := (x 0,x 1)

/-- The parameters of points with the same projection. -/
def Cross (γ δ : ℝ → V) : Set P := {p | pr (γ p.1) = pr (δ p.2)}

/-- The parameters for which `γ` lies above `δ`. -/
def Above (γ δ : ℝ → V) : Set P := {p | δ p.2 2 < γ p.1 2}

/-- One period of both curves. -/
def box (a b : ℝ) : Set P := Ico 0 a ×ˢ Ico 0 b

/-- The determinant of the projected tangent vectors, that of the upper curve first. -/
def sgn (γ δ : ℝ → V) (p : P) : ℝ :=
  if δ p.2 2 < γ p.1 2 then det2 (pr (deriv γ p.1)) (pr (deriv δ p.2))
  else det2 (pr (deriv δ p.2)) (pr (deriv γ p.1))

section unit
variable {γ δ : ℝ → V} (C : Curves 1 1 γ δ)
include C

/-- `γ` above `δ` for `σ = 1`, and `δ` above `γ` for `σ = -1`. -/
def Side (γ δ : ℝ → V) (σ : ℝ) : Set P := {p | 0 < σ*(γ p.1 2-δ p.2 2)}

lemma det3_vert {x : V} (h : pr x = 0) (u v : V) : det3 x u v = x 2*det2 (pr u) (pr v) := by
  have h0 : x 0 = 0 := congrArg Prod.fst h
  have h1 : x 1 = 0 := congrArg Prod.snd h
  rw [det3_eq,h0,h1,det2,pr,pr]
  ring

omit C in
lemma cross_iff (p : P) : p ∈ Cross γ δ ↔ pr (γ p.1-δ p.2) = 0 := by
  simp [Cross,pr,sub_eq_zero]

/-- The solutions of `f = ± e`. -/
lemma pole {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) :
    dir γ δ p = σ • north ↔ p ∈ Cross γ δ ∩ Side γ δ σ := by
  have nz := sub_ne_zero.mpr (C.disjoint p.1 p.2)
  have lp := len_pos nz
  rw [mem_inter_iff,cross_iff]
  change _ ↔ _ ∧ 0 < σ*(γ p.1-δ p.2) 2
  rw [dir]
  generalize γ p.1-δ p.2 = X at *
  have lq := len_sq X
  simp only [dotProduct,Fin.sum_univ_three] at lq
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.smul_apply,smul_eq_mul,north,Matrix.cons_val,mul_zero,mul_eq_zero,inv_eq_zero,
      lp.ne',false_or,mul_one] at h0 h1 h2
    refine ⟨Prod.ext h0 h1,?_⟩
    rw [← h2,mul_assoc]
    have : X 2 ≠ 0 := by
      intro k
      rw [k,mul_zero] at h2
      rcases hσ with rfl | rfl <;> norm_num at h2
    have := mul_self_pos.mpr this
    positivity
  · rintro ⟨h,k⟩
    have h0 : X 0 = 0 := congrArg Prod.fst h
    have h1 : X 1 = 0 := congrArg Prod.snd h
    have s1 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have e : len X = σ*X 2 := by
      rw [h0,h1] at lq
      nlinarith [mul_self_eq_mul_self_iff.mp (show len X*len X = (σ*X 2)*(σ*X 2) by
        linear_combination lq-X 2*X 2*s1) |>.resolve_right (by linarith)]
    ext i
    fin_cases i
    · simp [north,h0]
    · simp [north,h1]
    · simp only [Pi.smul_apply,smul_eq_mul,north,Matrix.cons_val,Fin.reduceFinMk,mul_one]
      rw [inv_mul_eq_iff_eq_mul₀ lp.ne',e]
      linear_combination -X 2*s1

/-- At a crossing the determinant has the sign opposite to that of the crossing. -/
lemma pole_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} (hp : p ∈ Cross γ δ ∩ Side γ δ σ) :
    SignType.sign (J (dir γ δ) p) = SignType.sign (-sgn γ δ p) := by
  have nz := sub_ne_zero.mpr (C.disjoint p.1 p.2)
  have lp := pow_pos (len_pos nz) 3
  have k : 0 < σ*(γ p.1-δ p.2) 2 := hp.2
  rw [dirJ C,det3_vert C ((cross_iff p).mp hp.1)]
  have e : sgn γ δ p = σ*det2 (pr (deriv γ p.1)) (pr (deriv δ p.2)) := by
    unfold sgn
    rcases hσ with rfl | rfl
    · rw [ite_eq_left (by simp at k; linarith),one_mul]
    · rw [ite_eq_right (by simp at k; linarith)]
      simp only [det2]; ring
  have r : -((γ p.1-δ p.2) 2*det2 (pr (deriv γ p.1)) (pr (deriv δ p.2))/len (γ p.1-δ p.2)^3) =
      (σ*(γ p.1-δ p.2) 2/len (γ p.1-δ p.2)^3)*-sgn γ δ p := by
    have s1 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [e]
    linear_combination ((γ p.1-δ p.2) 2*det2 (pr (deriv γ p.1)) (pr (deriv δ p.2))/len (γ p.1-δ p.2)^3)*s1
  rw [r,sign_mul,sign_pos (div_pos k lp),one_mul]

variable (gen : ∀ p ∈ Cross γ δ, LinearIndependent ℝ ![pr (deriv γ p.1),pr (deriv δ p.2)])
include gen

omit C in
lemma sgn_ne {p : P} (hp : p ∈ Cross γ δ) : sgn γ δ p ≠ 0 := by
  have := (indep_iff _ _).mp (gen p hp)
  unfold sgn
  split
  · exact this
  · intro h
    exact this (by rw [det2] at h ⊢; linarith)

/-- The crossings are isolated, so there are finitely many. -/
lemma finiteQ : (Cross γ δ ∩ Q).Finite := by
  let h (p : P) : P := pr (γ p.1-δ p.2)
  have c1 : ContDiff ℝ 1 h := by
    have g := contDiff_pi.mp (C.smooth1.of_le (m := 1) (by norm_num))
    have d := contDiff_pi.mp (C.smooth2.of_le (m := 1) (by norm_num))
    exact (((g 0).comp contDiff_fst).sub ((d 0).comp contDiff_snd)).prodMk
      (((g 1).comp contDiff_fst).sub ((d 1).comp contDiff_snd))
  have dh (p : P) : ds h p = pr (deriv γ p.1) ∧ dt h p = -pr (deriv δ p.2) := by
    obtain ⟨a,b,c⟩ := XD C p
    have k := hasFDerivAt_pi'.mp a.hasFDerivAt
    have H : HasFDerivAt h _ p := (k 0).prodMk (k 1)
    rw [ds,dt,H.fderiv]
    constructor
    · change pr (fderiv ℝ (fun p : P => γ p.1-δ p.2) p (1,0)) = _; rw [b]
    · change pr (fderiv ℝ (fun p : P => γ p.1-δ p.2) p (0,1)) = _; rw [c]; rfl
  have eq : Cross γ δ = h ⁻¹' {0} := by ext p; exact cross_iff p
  refine finite_of_isolated (Q_compact.inter_left (eq ▸ isClosed_singleton.preimage c1.continuous)) ?_
  rintro p ⟨hp,_⟩
  have nz : det2 (ds h p) (dt h p) ≠ 0 := by
    have := (indep_iff _ _).mp (gen p hp)
    rw [(dh p).1,(dh p).2]
    intro e
    exact this (by simp only [det2,Prod.fst_neg,Prod.snd_neg] at e ⊢; linarith)
  obtain ⟨r,hr,k⟩ := chart c1.contDiffAt nz univ_mem
  obtain ⟨W,_,c⟩ := k r hr le_rfl
  exact ⟨W,c.isOpen.mem_nhds c.mem,fun q hq hS =>
    c.inj hq c.mem (((cross_iff q).mp hS.1).trans ((cross_iff p).mp hp).symm)⟩

/-- Step 3 when no crossing lies on the border of the square. -/
lemma counted (inn : ∀ p ∈ Cross γ δ, p ∈ Q → p ∈ interior Q) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    lk 1 1 γ δ = count ((Cross γ δ ∩ Side γ δ σ) ∩ cell) (sgn γ δ) := by
  have reg : Regular (fun _ : Unit => dir γ δ) (σ • north) := by
    refine ⟨?_,?_⟩
    · rcases hσ with rfl | rfl <;> simp [Sphere,north]
    · rintro ⟨_,p⟩ ⟨hQ,he⟩
      have hp := (pole C hσ p).mp he
      refine ⟨inn p hp.1 hQ,?_⟩
      rw [← sign_ne_zero,pole_sign C hσ hp,sign_ne_zero,neg_ne_zero]
      exact sgn_ne gen hp.1
  have H := (step2 (dir_family C) reg).2
  have B : count (Sol (fun _ : Unit => dir γ δ) (σ • north)) (fun x => J (dir γ δ) x.2) =
      count ((Cross γ δ ∩ Side γ δ σ) ∩ cell) fun p => -sgn γ δ p := by
    refine count_bij Prod.snd ⟨fun x hx => ?_,fun x _ y _ h => Prod.ext (Subsingleton.elim _ _) h,
      fun p hp => ⟨((),p),⟨⟨Ico_subset_Icc_self hp.2.1,Ico_subset_Icc_self hp.2.2⟩,
        (pole C hσ p).mpr hp.1⟩,rfl⟩⟩ fun x hx => pole_sign C hσ ((pole C hσ x.2).mp hx.2)
    have hp := (pole C hσ x.2).mp hx.2
    have i := inn _ hp.1 hx.1
    rw [Q_interior] at i
    exact ⟨hp,Ioo_subset_Ico_self i.1,Ioo_subset_Ico_self i.2⟩
  rw [step1 C,H,B,count_neg]
  push_cast
  ring

/-- top.intersections.linking.proof, step 3, for the periods `1`. -/
lemma unitCount {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    lk 1 1 γ δ = count ((Cross γ δ ∩ Side γ δ σ) ∩ cell) (sgn γ δ) := by
  have fin := finiteQ C gen
  have pg (m : ℤ) (s : ℝ) : γ (s+m) = γ s := by simpa using C.period1.int_mul m s
  have pd (m : ℤ) (s : ℝ) : δ (s+m) = δ s := by simpa using C.period2.int_mul m s
  have pg' (m : ℤ) (s : ℝ) : deriv γ (s+m) = deriv γ s := by simpa using (dper C.period1).int_mul m s
  have pd' (m : ℤ) (s : ℝ) : deriv δ (s+m) = deriv δ s := by simpa using (dper C.period2).int_mul m s
  have hC (m n : ℤ) (p : P) : p+((m:ℝ),(n:ℝ)) ∈ Cross γ δ ↔ p ∈ Cross γ δ := by
    simp [Cross,pg,pd]
  have hS (m n : ℤ) (p : P) : p+((m:ℝ),(n:ℝ)) ∈ Cross γ δ ∩ Side γ δ σ ↔ p ∈ Cross γ δ ∩ Side γ δ σ := by
    simp [Cross,Side,pg,pd]
  have hw (m n : ℤ) (p : P) : sgn γ δ (p+((m:ℝ),(n:ℝ))) = sgn γ δ p := by
    simp [sgn,pg,pd,pg',pd']
  obtain ⟨⟨c,d⟩,off⟩ := offBorder hC fin
  have e1 : deriv (fun s => γ (s+c)) = fun s => deriv γ (s+c) := by
    ext1 s; exact deriv_comp_add_const _ _ _
  have e2 : deriv (fun t => δ (t+d)) = fun t => deriv δ (t+d) := by
    ext1 s; exact deriv_comp_add_const _ _ _
  rw [shift hS hw (c,d),← lk_shift C c d]
  have H := counted (C.shift c d) (fun p hp => by
      rw [e1,e2]; exact gen (p+(c,d)) hp) (fun p hp hQ => off p hp hQ) hσ
  rw [H]
  congr 1
  refine count_congr fun p _ => ?_
  unfold sgn
  rw [e1,e2]
  rfl
end unit

/-- top.intersections.linking.proof, step 3, part (c). -/
theorem partc {a b : ℝ} {γ δ : ℝ → V} (C : Curves a b γ δ)
    (gen : ∀ p ∈ Cross γ δ, LinearIndependent ℝ ![pr (deriv γ p.1),pr (deriv δ p.2)]) :
    (Cross γ δ ∩ box a b).Finite ∧
    lk a b γ δ = (count (Cross γ δ ∩ box a b) (sgn γ δ) : ℝ)/2 ∧
    lk a b γ δ = count (Cross γ δ ∩ Above γ δ ∩ box a b) (sgn γ δ) := by
  have ha := C.apos
  have hb := C.bpos
  let γ1 (s : ℝ) := γ (a*s)
  let δ1 (t : ℝ) := δ (b*t)
  have e1 (s : ℝ) : deriv γ1 s = a • deriv γ (a*s) := deriv_comp_mul_left a γ s
  have e2 (t : ℝ) : deriv δ1 t = b • deriv δ (b*t) := deriv_comp_mul_left b δ t
  have dd (u v : V) : det2 (pr (a • u)) (pr (b • v)) = a*b*det2 (pr u) (pr v) ∧
      det2 (pr (b • v)) (pr (a • u)) = a*b*det2 (pr v) (pr u) := by
    simp only [det2,pr,Pi.smul_apply,smul_eq_mul]
    constructor <;> ring
  have gen1 : ∀ p ∈ Cross γ1 δ1, LinearIndependent ℝ ![pr (deriv γ1 p.1),pr (deriv δ1 p.2)] := by
    intro p hp
    rw [indep_iff,e1,e2,(dd _ _).1]
    exact mul_ne_zero (mul_pos ha hb).ne' ((indep_iff _ _).mp (gen (a*p.1,b*p.2) hp))
  have sg (p : P) : SignType.sign (sgn γ1 δ1 p) = SignType.sign (sgn γ δ (a*p.1,b*p.2)) := by
    have : sgn γ1 δ1 p = a*b*sgn γ δ (a*p.1,b*p.2) := by
      unfold sgn
      rw [e1,e2,(dd _ _).1,(dd _ _).2,mul_ite]
    rw [this,sign_mul,sign_pos (mul_pos ha hb),one_mul]
  have bij (S : Set P) : BijOn (fun p : P => (a*p.1,b*p.2)) ((fun p : P => (a*p.1,b*p.2)) ⁻¹' S ∩ cell)
      (S ∩ box a b) := by
    refine ⟨fun p hp => ⟨hp.1,?_⟩,fun p _ q _ h => ?_,fun q hq => ?_⟩
    · obtain ⟨-,⟨x,y⟩,z,w⟩ := hp
      exact ⟨⟨by positivity,by nlinarith⟩,⟨by positivity,by nlinarith⟩⟩
    · exact Prod.ext (mul_left_cancel₀ ha.ne' (congrArg Prod.fst h))
        (mul_left_cancel₀ hb.ne' (congrArg Prod.snd h))
    · obtain ⟨h,⟨x,y⟩,z,w⟩ := hq
      have r : (a*(q.1/a),b*(q.2/b)) = q := Prod.ext (by field_simp) (by field_simp)
      refine ⟨(q.1/a,q.2/b),⟨?_,?_⟩,r⟩
      · change (a*(q.1/a),b*(q.2/b)) ∈ S
        rwa [r]
      · exact ⟨⟨by positivity,(div_lt_one ha).mpr y⟩,⟨by positivity,(div_lt_one hb).mpr w⟩⟩
  have fin : (Cross γ δ ∩ box a b).Finite := by
    rw [← (bij (Cross γ δ)).image_eq]
    refine ((finiteQ C.scale gen1).subset ?_).image _
    exact fun p hp => ⟨hp.1,Ico_subset_Icc_self hp.2.1,Ico_subset_Icc_self hp.2.2⟩
  have up : lk a b γ δ = count (Cross γ δ ∩ Side γ δ 1 ∩ box a b) (sgn γ δ) := by
    rw [scale,unitCount C.scale gen1 (Or.inl rfl)]
    exact congrArg _ (count_bij _ (bij (Cross γ δ ∩ Side γ δ 1)) fun p _ => sg p)
  have low : lk a b γ δ = count (Cross γ δ ∩ Side γ δ (-1) ∩ box a b) (sgn γ δ) := by
    rw [scale,unitCount C.scale gen1 (Or.inr rfl)]
    exact congrArg _ (count_bij _ (bij (Cross γ δ ∩ Side γ δ (-1))) fun p _ => sg p)
  have ab : Side γ δ 1 = Above γ δ := by ext p; simp [Side,Above]
  refine ⟨fin,?_,ab ▸ up⟩
  have un : Cross γ δ ∩ box a b =
      Cross γ δ ∩ Side γ δ 1 ∩ box a b ∪ Cross γ δ ∩ Side γ δ (-1) ∩ box a b := by
    ext p
    constructor
    · rintro ⟨h,k⟩
      have ne : γ p.1 2 ≠ δ p.2 2 := by
        intro e
        refine C.disjoint p.1 p.2 (funext fun i => ?_)
        fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
        · exact e
      rcases ne.lt_or_gt with l | l
      · exact Or.inr ⟨⟨h,by change 0 < -1*(γ p.1 2-δ p.2 2); linarith⟩,k⟩
      · exact Or.inl ⟨⟨h,by change 0 < 1*(γ p.1 2-δ p.2 2); linarith⟩,k⟩
    · rintro (h | h) <;> exact ⟨h.1.1,h.2⟩
  have dis : Disjoint (Cross γ δ ∩ Side γ δ 1 ∩ box a b) (Cross γ δ ∩ Side γ δ (-1) ∩ box a b) := by
    refine disjoint_left.mpr fun p h k => ?_
    have h := h.1.2
    have k := k.1.2
    simp only [Side,mem_ofPred_eq] at h k
    linarith
  have sum : count (Cross γ δ ∩ box a b) (sgn γ δ) =
      count (Cross γ δ ∩ Side γ δ 1 ∩ box a b) (sgn γ δ) +
      count (Cross γ δ ∩ Side γ δ (-1) ∩ box a b) (sgn γ δ) := by
    conv_lhs => rw [un]
    exact finsum_mem_union dis (fin.subset fun p h => ⟨h.1.1,h.2⟩) (fin.subset fun p h => ⟨h.1.1,h.2⟩)
  rw [sum]
  push_cast
  linarith

/-- top.intersections.linking.proof, all three parts. -/
theorem linking (a b : ℝ) :
    (∀ γ δ : ℝ → V, Curves a b γ δ →
      ((∃ n : ℤ, lk a b γ δ = n) ∧ lk b a δ γ = lk a b γ δ ∧
        lk a b (fun s => γ (-s)) δ = -lk a b γ δ ∧ lk a b γ (fun t => δ (-t)) = -lk a b γ δ) ∧
      ((∀ p ∈ Cross γ δ, LinearIndependent ℝ ![pr (deriv γ p.1),pr (deriv δ p.2)]) →
        (Cross γ δ ∩ box a b).Finite ∧
        lk a b γ δ = (count (Cross γ δ ∩ box a b) (sgn γ δ) : ℝ)/2 ∧
        lk a b γ δ = count (Cross γ δ ∩ Above γ δ ∩ box a b) (sgn γ δ))) ∧
    ∀ γ δ : ℝ → ℝ → V, (∀ u ∈ Icc (0:ℝ) 1, Curves a b (γ u) (δ u)) →
      ContinuousOn (fun x : P => γ x.1 x.2) (Icc 0 1 ×ˢ univ) →
      ContinuousOn (fun x : P => deriv (γ x.1) x.2) (Icc 0 1 ×ˢ univ) →
      ContinuousOn (fun x : P => δ x.1 x.2) (Icc 0 1 ×ˢ univ) →
      ContinuousOn (fun x : P => deriv (δ x.1) x.2) (Icc 0 1 ×ˢ univ) →
      ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, lk a b (γ u) (δ u) = lk a b (γ v) (δ v) :=
  ⟨fun _ _ C => ⟨parta C,partc C⟩,fun _ _ C g g' d d' => partb C g g' d d'⟩

end Arche.Lessons.VectorFields.Linking
