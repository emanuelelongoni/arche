import Arche.Lessons.VectorFields.Linking
noncomputable section
set_option linter.unusedSectionVars false
open Set MeasureTheory
open scoped Matrix
namespace Arche.Lessons.VectorFields.GaussMap
open Squares SphereCount Linking

/-- A patch with the domain `U`, as in `geo.surfaces.patch`. -/
structure Patch (U : Set P) (X : P → V) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ 3 X U
  indep : ∀ p ∈ U, LinearIndependent ℝ ![ds X p,dt X p]

/-- The vector `X_s × X_t`. -/
def raw (X : P → V) (p : P) : V := ds X p ⨯₃ dt X p

/-- The unit normal. -/
def normal (X : P → V) (p : P) : V := (len (raw X p))⁻¹ • raw X p

/-- The tangent plane. -/
abbrev Plane (X : P → V) (p : P) := Submodule.span ℝ (range ![ds X p,dt X p])

/-- The shape operator of `geo.surfaces.curvature`: `A(X_s) = -N_s` and `A(X_t) = -N_t`. -/
def IsShape (X : P → V) (p : P) (A : Plane X p →ₗ[ℝ] Plane X p) : Prop :=
  (A ⟨ds X p,Submodule.subset_span ⟨0,rfl⟩⟩ : V) = -ds (normal X) p ∧
  (A ⟨dt X p,Submodule.subset_span ⟨1,rfl⟩⟩ : V) = -dt (normal X) p

open Classical in
/-- The Gauss curvature: the determinant of the shape operator, the product of its eigenvalues. -/
def gauss (X : P → V) (p : P) : ℝ :=
  if h : ∃ A, IsShape X p A then LinearMap.det h.choose else 0

/-- The element of area `√(EG - F²)`. -/
def density (X : P → V) (p : P) : ℝ :=
  √((ds X p ⬝ᵥ ds X p)*(dt X p ⬝ᵥ dt X p)-(ds X p ⬝ᵥ dt X p)^2)

lemma density_eq (X : P → V) (p : P) : density X p = len (raw X p) := by
  unfold density len raw
  congr 1
  simp only [cross_apply,dotProduct,Fin.sum_univ_three,Matrix.cons_val]
  ring

/-- A vector perpendicular to `a × b` is a combination of `a` and `b`. -/
lemma combine {a b v : V} (h : a ⨯₃ b ≠ 0) (hv : (a ⨯₃ b) ⬝ᵥ v = 0) : ∃ x y : ℝ, v = x • a+y • b := by
  have n := (dot_pos h).ne'
  refine ⟨((v ⨯₃ b) ⬝ᵥ (a ⨯₃ b))/((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)),((a ⨯₃ v) ⬝ᵥ (a ⨯₃ b))/((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)),?_⟩
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  simp only [cross_apply,dotProduct,Fin.sum_univ_three,Matrix.cons_val] at hv ⊢
  fin_cases i <;> simp only [Fin.reduceFinMk,Fin.zero_eta,Fin.mk_one]
  · linear_combination (a 1*b 2-a 2*b 1)*hv
  · linear_combination (a 2*b 0-a 0*b 2)*hv
  · linear_combination (a 0*b 1-a 1*b 0)*hv

section one
variable {U : Set P} {X : P → V} (h : Patch U X)
include h

lemma d2 {p : P} (hp : p ∈ U) (v : P) : ContDiffAt ℝ 2 (fun q => fderiv ℝ X q v) p :=
  ((h.smooth.contDiffAt (h.isOpen.mem_nhds hp)).fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiffAt_const

lemma raw_ne {p : P} (hp : p ∈ U) : raw X p ≠ 0 := by
  have := h.indep p hp
  rw [LinearIndependent.pair_iff] at this
  intro e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only [raw,cross_apply,Matrix.cons_val,Pi.zero_apply] at e0 e1 e2
  generalize ds X p = a at *
  generalize dt X p = b at *
  have k (i : Fin 3) : a i = 0 := by
    have := (this (b i) (-a i) (by
      ext j; fin_cases i <;> fin_cases j <;> simp <;> linarith)).2
    simpa using this
  have := (this 1 0 (by ext i; simp [k])).1
  norm_num at this

lemma raw2 {p : P} (hp : p ∈ U) : ContDiffAt ℝ 2 (raw X) p := by
  have a := contDiffAt_pi.mp (d2 h hp (1,0))
  have b := contDiffAt_pi.mp (d2 h hp (0,1))
  refine contDiffAt_pi.mpr fun i => ?_
  simp only [raw,cross_apply]
  fin_cases i
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  · exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))

lemma normal2 {p : P} (hp : p ∈ U) : ContDiffAt ℝ 2 (normal X) p :=
  ((len_smooth (raw2 h hp) (raw_ne h hp)).inv (len_pos (raw_ne h hp)).ne').smul (raw2 h hp)

lemma normal_unit {p : P} (hp : p ∈ U) : normal X p ∈ Sphere := by
  have l0 := (len_pos (raw_ne h hp)).ne'
  change _ ⬝ᵥ _ = _
  rw [normal,smul_dotProduct,dotProduct_smul,← len_sq,smul_eq_mul,smul_eq_mul]
  field_simp

/-- The derivatives of the normal lie in the tangent plane. -/
lemma normal_tangent {p : P} (hp : p ∈ U) (v : P) : raw X p ⬝ᵥ fderiv ℝ (normal X) p v = 0 := by
  have nz := raw_ne h hp
  have l0 := (len_pos nz).ne'
  have e := unitD (X := raw X) (v := v) ((raw2 h hp).differentiableAt (by simp)) nz
  change fderiv ℝ (normal X) p v = _ at e
  rw [e,dotProduct_sub,dotProduct_smul,dotProduct_smul,← len_sq,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

/-- The matrix of the shape operator. -/
lemma shape {p : P} (hp : p ∈ U) : ∃ m : Matrix (Fin 2) (Fin 2) ℝ,
    -ds (normal X) p = m 0 0 • ds X p+m 1 0 • dt X p ∧
    -dt (normal X) p = m 0 1 • ds X p+m 1 1 • dt X p ∧
    (∃! A, IsShape X p A) ∧ ∀ A, IsShape X p A → LinearMap.det A = m.det := by
  have t (v : P) : (ds X p ⨯₃ dt X p) ⬝ᵥ (-fderiv ℝ (normal X) p v) = 0 := by
    rw [dotProduct_neg]; exact neg_eq_zero.mpr (normal_tangent h hp v)
  obtain ⟨a,c,h1⟩ := combine (raw_ne h hp) (t (1,0))
  obtain ⟨b,d,h2⟩ := combine (raw_ne h hp) (t (0,1))
  let m : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
  let B := Module.Basis.span (h.indep p hp)
  have b0 : B 0 = ⟨ds X p,Submodule.subset_span ⟨0,rfl⟩⟩ :=
    Module.Basis.span_apply (h.indep p hp) 0
  have b1 : B 1 = ⟨dt X p,Submodule.subset_span ⟨1,rfl⟩⟩ :=
    Module.Basis.span_apply (h.indep p hp) 1
  have s : IsShape X p (Matrix.toLin B B m) := by
    constructor
    · rw [← b0,Matrix.toLin_self,Fin.sum_univ_two,b0,b1]
      exact h1.symm
    · rw [← b1,Matrix.toLin_self,Fin.sum_univ_two,b0,b1]
      exact h2.symm
  have uni (A) (hA : IsShape X p A) : A = Matrix.toLin B B m := by
    refine B.ext fun i => Subtype.ext ?_
    fin_cases i
    · change (A (B 0) : V) = (Matrix.toLin B B m (B 0) : V)
      rw [b0,hA.1,s.1]
    · change (A (B 1) : V) = (Matrix.toLin B B m (B 1) : V)
      rw [b1,hA.2,s.2]
  exact ⟨m,h1,h2,⟨_,s,uni⟩,fun A hA => by rw [uni A hA,LinearMap.det_toLin]⟩

lemma gauss_det {p : P} (hp : p ∈ U) :
    (∃! A, IsShape X p A) ∧ ∀ A, IsShape X p A → gauss X p = LinearMap.det A := by
  obtain ⟨m,-,-,u,k⟩ := shape h hp
  refine ⟨u,fun A hA => ?_⟩
  have ex : ∃ A, IsShape X p A := ⟨A,hA⟩
  rw [gauss,dite_eq_left ex]
  exact (k _ ex.choose_spec).trans (k A hA).symm

/-- top.intersections.gauss-map.proof, step 1. -/
theorem step1 {p : P} (hp : p ∈ U) : J (normal X) p = gauss X p*density X p := by
  obtain ⟨m,h1,h2,⟨A,hA,_⟩,k⟩ := shape h hp
  rw [(gauss_det h hp).2 A hA,k A hA,density_eq,Matrix.det_fin_two]
  have l0 := (len_pos (raw_ne h hp)).ne'
  have e1 : ds (normal X) p = -(m 0 0 • ds X p+m 1 0 • dt X p) := by rw [← h1,neg_neg]
  have e2 : dt (normal X) p = -(m 0 1 • ds X p+m 1 1 • dt X p) := by rw [← h2,neg_neg]
  have r : det3 (raw X p) (ds X p) (dt X p) = len (raw X p)*len (raw X p) := by
    rw [len_sq,det3_eq]
    simp only [raw,cross_apply,dotProduct,Fin.sum_univ_three,Matrix.cons_val]
  have s : J (normal X) p = (len (raw X p))⁻¹*((m 0 0*m 1 1-m 0 1*m 1 0)*
      det3 (raw X p) (ds X p) (dt X p)) := by
    rw [J,e1,e2,normal]
    simp only [det3_eq,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    ring
  rw [s,r]
  field_simp

lemma density_pos {p : P} (hp : p ∈ U) : 0 < density X p := by
  rw [density_eq]; exact len_pos (raw_ne h hp)

lemma rawD {p : P} (hp : p ∈ U) (v : P) : fderiv ℝ (raw X) p v =
    fderiv ℝ (ds X) p v ⨯₃ dt X p+ds X p ⨯₃ fderiv ℝ (dt X) p v := by
  have a (i : Fin 3) : HasFDerivAt (fun q => ds X q i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (ds X) p)) p :=
    hasFDerivAt_pi'.mp ((d2 h hp (1,0)).differentiableAt (by simp)).hasFDerivAt i
  have b (i : Fin 3) : HasFDerivAt (fun q => dt X q i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (dt X) p)) p :=
    hasFDerivAt_pi'.mp ((d2 h hp (0,1)).differentiableAt (by simp)).hasFDerivAt i
  have c := hasFDerivAt_pi'.mp ((raw2 h hp).differentiableAt (by simp)).hasFDerivAt
  have e (i : Fin 3) (L : P →L[ℝ] ℝ) (hL : HasFDerivAt (fun q => raw X q i) L p) :
      fderiv ℝ (raw X) p v i = L v := congrArg (fun L : P →L[ℝ] ℝ => L v) ((c i).unique hL)
  ext i
  fin_cases i
  · refine (e 0 _ (((a 1).mul (b 2)).sub ((a 2).mul (b 1)))).trans ?_
    simp [cross_apply]; ring
  · refine (e 1 _ (((a 2).mul (b 0)).sub ((a 0).mul (b 2)))).trans ?_
    simp [cross_apply]; ring
  · refine (e 2 _ (((a 0).mul (b 1)).sub ((a 1).mul (b 0)))).trans ?_
    simp [cross_apply]; ring
end one

variable {I : Type} [Fintype I]

/-- Patches on neighbourhoods of the squares, with compatible points and normals. -/
structure Surface (σ : Pairing I) (X : I → P → V) : Prop where
  patch : ∀ i, ∃ U, Q ⊆ U ∧ Patch U (X i)
  points : Compatible σ X
  normals : Compatible σ fun i => normal (X i)

/-- The total curvature, the sum of the integrals of `K dA`. -/
def total (X : I → P → V) : ℝ :=
  ∑ i, ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, gauss (X i) (s,t)*density (X i) (s,t)

variable {σ : Pairing I}

lemma family {X : I → P → V} (S : Surface σ X) : Family σ fun i => normal (X i) where
  compatible := S.normals
  smooth i := by
    obtain ⟨U,hU,h⟩ := S.patch i
    exact ⟨U,h.isOpen,hU,fun p hp => (normal2 h hp).contDiffWithinAt⟩
  sphere i p hp := by
    obtain ⟨U,hU,h⟩ := S.patch i
    exact normal_unit h (hU hp)

lemma onQ {X : I → P → V} (S : Surface σ X) (i : I) {p : P} (hp : p ∈ Q) :
    J (normal (X i)) p = gauss (X i) p*density (X i) p ∧ 0 < density (X i) p := by
  obtain ⟨U,hU,h⟩ := S.patch i
  exact ⟨step1 h (hU hp),density_pos h (hU hp)⟩

lemma total_eq {X : I → P → V} (S : Surface σ X) :
    A (fun i => normal (X i)) = 1/(4*Real.pi)*total X := by
  rw [A,total]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at hs ht
  exact (onQ S i ⟨hs,ht⟩).1

/-- top.intersections.gauss-map.proof, step 2. -/
theorem parta {X : I → P → V} (S : Surface σ X) :
    (∀ e ∈ Sphere, (∀ x ∈ Sol (fun i => normal (X i)) e, x.2 ∈ interior Q ∧ gauss (X x.1) x.2 ≠ 0) →
      (Sol (fun i => normal (X i)) e).Finite ∧
      (count (Sol (fun i => normal (X i)) e) fun x => gauss (X x.1) x.2) = 1/(4*Real.pi)*total X) ∧
    (∀ W : Set V, IsOpen W → (W ∩ Sphere).Nonempty → ∃ e ∈ W, e ∈ Sphere ∧
      ∀ x ∈ Sol (fun i => normal (X i)) e, x.2 ∈ interior Q ∧ gauss (X x.1) x.2 ≠ 0) ∧
    ∃ d : ℤ, 1/(4*Real.pi)*total X = d := by
  have F := family S
  refine ⟨fun e he reg => ?_,fun W oW hW => ?_,?_⟩
  · have R : Regular (fun i => normal (X i)) e := ⟨he,fun x hx => ⟨(reg x hx).1,by
      rw [(onQ S x.1 hx.1).1]
      exact mul_ne_zero (reg x hx).2 (onQ S x.1 hx.1).2.ne'⟩⟩
    obtain ⟨fin,k⟩ := SphereCount.step2 F R
    refine ⟨fin,?_⟩
    rw [← total_eq S,k]
    refine congrArg _ (count_congr fun x hx => ?_)
    rw [(onQ S x.1 hx.1).1,sign_mul,sign_pos (onQ S x.1 hx.1).2,mul_one]
  · obtain ⟨e,he,R⟩ := step3 F oW hW
    refine ⟨e,he,R.1,fun x hx => ⟨(R.2 x hx).1,fun z => (R.2 x hx).2 ?_⟩⟩
    rw [(onQ S x.1 hx.1).1,z,zero_mul]
  · rw [← total_eq S]
    exact integer F

/-- top.intersections.gauss-map.proof, step 3. -/
theorem partb {X : ℝ → I → P → V} (S : ∀ u ∈ Icc (0:ℝ) 1, Surface σ (X u))
    (h1 : ∀ i, ContinuousOn (fun x : ℝ × P => ds (X x.1 i) x.2) (Icc 0 1 ×ˢ Q))
    (h2 : ∀ i, ContinuousOn (fun x : ℝ × P => dt (X x.1 i) x.2) (Icc 0 1 ×ˢ Q))
    (h11 : ∀ i, ContinuousOn (fun x : ℝ × P => ds (ds (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q))
    (h12 : ∀ i, ContinuousOn (fun x : ℝ × P => dt (ds (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q))
    (h21 : ∀ i, ContinuousOn (fun x : ℝ × P => ds (dt (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q))
    (h22 : ∀ i, ContinuousOn (fun x : ℝ × P => dt (dt (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q)) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, total (X u) = total (X v) := by
  let T : Set (ℝ × P) := Icc 0 1 ×ˢ Q
  have cr {f g : ℝ × P → V} (hf : ContinuousOn f T) (hg : ContinuousOn g T) :
      ContinuousOn (fun x => f x ⨯₃ g x) T := by
    have a := continuousOn_pi.mp hf
    have b := continuousOn_pi.mp hg
    refine continuousOn_pi.mpr fun i => ?_
    simp only [cross_apply]
    fin_cases i
    · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
    · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
    · exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))
  have dot {f g : ℝ × P → V} (hf : ContinuousOn f T) (hg : ContinuousOn g T) :
      ContinuousOn (fun x => f x ⬝ᵥ g x) T := by
    have := continuousOn_pi.mp hf
    have := continuousOn_pi.mp hg
    simp only [dotProduct]
    fun_prop
  have cR (i : I) : ContinuousOn (fun x : ℝ × P => raw (X x.1 i) x.2) T := cr (h1 i) (h2 i)
  have nz (i : I) : ∀ x ∈ T, raw (X x.1 i) x.2 ≠ 0 := fun x hx => by
    obtain ⟨U,hU,h⟩ := (S x.1 hx.1).patch i
    exact raw_ne h (hU hx.2)
  have lz (i : I) : ∀ x ∈ T, len (raw (X x.1 i) x.2) ≠ 0 := fun x hx => (len_pos (nz i x hx)).ne'
  have cL (i : I) : ContinuousOn (fun x : ℝ × P => len (raw (X x.1 i) x.2)) T := (dot (cR i) (cR i)).sqrt
  have part (i : I) (v : P) (a : ContinuousOn (fun x : ℝ × P => fderiv ℝ (ds (X x.1 i)) x.2 v) T)
      (b : ContinuousOn (fun x : ℝ × P => fderiv ℝ (dt (X x.1 i)) x.2 v) T) :
      ContinuousOn (fun x : ℝ × P => fderiv ℝ (normal (X x.1 i)) x.2 v) T := by
    have w : ContinuousOn (fun x : ℝ × P => fderiv ℝ (raw (X x.1 i)) x.2 v) T := by
      refine ((cr a (h2 i)).add (cr (h1 i) b)).congr fun x hx => ?_
      obtain ⟨U,hU,h⟩ := (S x.1 hx.1).patch i
      exact rawD h (hU hx.2) v
    refine ((((cL i).inv₀ (lz i)).smul w).sub (((dot (cR i) w).div ((cL i).pow 3)
      fun x hx => pow_ne_zero 3 (lz i x hx)).smul (cR i))).congr fun x hx => ?_
    obtain ⟨U,hU,h⟩ := (S x.1 hx.1).patch i
    exact unitD ((raw2 h (hU hx.2)).differentiableAt (by simp)) (nz i x hx)
  have H := step4 (f := fun u i => normal (X u i)) (fun u hu => family (S u hu))
    (fun i => ((cL i).inv₀ (lz i)).smul (cR i))
    (fun i => part i (1,0) (h11 i) (h21 i)) (fun i => part i (0,1) (h12 i) (h22 i))
  intro u hu v hv
  have E := H u hu v hv
  rw [total_eq (S u hu),total_eq (S v hv)] at E
  exact mul_left_cancel₀ (by have := Real.pi_pos; positivity) E

/-- top.intersections.gauss-map.proof, both parts. The first clause says that the number `gauss`
is the determinant of the shape operator, which exists and is unique. -/
theorem gaussMap (σ : Pairing I) :
    (∀ U X, Patch U X → ∀ p ∈ U,
      (∃! A, IsShape X p A) ∧ ∀ A, IsShape X p A → gauss X p = LinearMap.det A) ∧
    (∀ X : I → P → V, Surface σ X →
      (∀ e ∈ Sphere,
        (∀ x ∈ Sol (fun i => normal (X i)) e, x.2 ∈ interior Q ∧ gauss (X x.1) x.2 ≠ 0) →
        (Sol (fun i => normal (X i)) e).Finite ∧
        (count (Sol (fun i => normal (X i)) e) fun x => gauss (X x.1) x.2) =
          1/(4*Real.pi)*total X) ∧
      (∀ W : Set V, IsOpen W → (W ∩ Sphere).Nonempty → ∃ e ∈ W, e ∈ Sphere ∧
        ∀ x ∈ Sol (fun i => normal (X i)) e, x.2 ∈ interior Q ∧ gauss (X x.1) x.2 ≠ 0) ∧
      ∃ d : ℤ, 1/(4*Real.pi)*total X = d) ∧
    ∀ X : ℝ → I → P → V, (∀ u ∈ Icc (0:ℝ) 1, Surface σ (X u)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => X x.1 i x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => ds (X x.1 i) x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => dt (X x.1 i) x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => ds (ds (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => dt (ds (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => ds (dt (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q)) →
      (∀ i, ContinuousOn (fun x : ℝ × P => dt (dt (X x.1 i)) x.2) (Icc 0 1 ×ˢ Q)) →
      ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, total (X u) = total (X v) :=
  ⟨fun _ _ h _ hp => gauss_det h hp,fun _ S => parta S,
    fun _ S _ h1 h2 h11 h12 h21 h22 => partb S h1 h2 h11 h12 h21 h22⟩

end Arche.Lessons.VectorFields.GaussMap
