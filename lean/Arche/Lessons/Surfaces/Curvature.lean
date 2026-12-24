import Arche.Lessons.Surfaces.Patch
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # The curvatures of a surface

`geo.surfaces.curvature`: the shape operator of a patch, the two formulas for the Gauss and the
mean curvature, and the normal part of the acceleration of a curve on the surface. -/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.Curvature
open Patch

/-- `A` is a shape operator at `p`: `A X_u = -N_u` and `A X_v = -N_v`. -/
def IsShape (X : Q → W) (p : Q) (A : tangent X p →ₗ[ℝ] tangent X p) : Prop :=
  (∀ w : tangent X p, (w : W) = Xu X p → (A w : W) = -du (N X) p) ∧
  (∀ w : tangent X p, (w : W) = Xv X p → (A w : W) = -dv (N X) p)

/-- The shape operator. By `curvature` it is the only map with `IsShape`. -/
def shape (X : Q → W) (p : Q) : tangent X p →ₗ[ℝ] tangent X p := Classical.epsilon (IsShape X p)

/-- `κ₁, κ₂` are the eigenvalues of the shape operator, counted with multiplicity. -/
def Principal (X : Q → W) (p : Q) (κ₁ κ₂ : ℝ) : Prop :=
  (shape X p).charpoly = (Polynomial.X - Polynomial.C κ₁) * (Polynomial.X - Polynomial.C κ₂)

/-- The Gauss curvature and the mean curvature, as determinant and half trace. By `curvature`
they are the product and the mean of the eigenvalues. -/
def K (X : Q → W) (p : Q) : ℝ := LinearMap.det (shape X p)
def H (X : Q → W) (p : Q) : ℝ := LinearMap.trace ℝ _ (shape X p) / 2

/-! ### Step 1: the shape operator -/

lemma part_inner {f g : Q → W} {p : Q} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : Q) :
    part v (fun q => ⟪f q,g q⟫) p = ⟪f p,part v g p⟫ + ⟪part v f p,g p⟫ :=
  fderiv_inner_apply ℝ hf hg v

lemma part_const {f : Q → ℝ} {p : Q} {a : ℝ} (h : ∀ᶠ q in 𝓝 p, f q = a) (v : Q) :
    part v f p = 0 := by
  have e : f =ᶠ[𝓝 p] fun _ => a := h
  simp [part, e.fderiv_eq]

lemma symmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) (A : V →ₗ[ℝ] V)
    (h : ∀ i j, ⟪A (b i),b j⟫ = ⟪b i,A (b j)⟫) : A.IsSymmetric := by
  intro x y
  rw [← b.sum_repr x,← b.sum_repr y]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,h]

section Step1
variable {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U)
include h hp

lemma normal_diff : DifferentiableAt ℝ (N X) p :=
  (h.normal_smooth hp).differentiableAt (by norm_num)

/-- As `|N| = 1`, the derivatives of `N` lie in the tangent plane. -/
lemma normal_tangent (v : Q) : -part v (N X) p ∈ tangent X p := by
  have d := part_inner (normal_diff h hp) (normal_diff h hp) v
  rw [part_const (a := 1) (by
    filter_upwards [h.near hp] with q hq
    rw [real_inner_self_eq_norm_sq, h.normal_unit hq, one_pow]) v,
    real_inner_comm] at d
  rw [h.mem_tangent hp, inner_neg_left]
  linarith

/-- Differentiate `⟨X_w, N⟩ = 0`. -/
lemma normal_product (v w : Q) (orth : ∀ q, ⟪part w X q,N X q⟫ = 0) :
    ⟪-part v (N X) p,part w X p⟫ = ⟪part v (part w X) p,N X p⟫ := by
  have d := part_inner ((h.smooth_part hp w).differentiableAt (by norm_num)) (normal_diff h hp) v
  rw [part_const (Eventually.of_forall orth) v] at d
  rw [inner_neg_left, real_inner_comm]
  linarith

/-- The map with the prescribed values on the basis. -/
lemma exists_shape : ∃ A, IsShape X p A := by
  let w : Fin 2 → tangent X p :=
    ![⟨_,normal_tangent h hp (1,0)⟩,⟨_,normal_tangent h hp (0,1)⟩]
  refine ⟨(h.basis hp).constr ℝ w,?_,?_⟩
  · intro x hx
    rw [show x = h.basis hp 0 from Subtype.ext (by simpa using hx), Module.Basis.constr_basis]
    rfl
  · intro x hx
    rw [show x = h.basis hp 1 from Subtype.ext (by simpa using hx), Module.Basis.constr_basis]
    rfl

lemma shape_spec : IsShape X p (shape X p) := Classical.epsilon_spec (exists_shape h hp)

lemma shape_u : (shape X p (h.basis hp 0) : W) = -du (N X) p := (shape_spec h hp).1 _ (by simp)
lemma shape_v : (shape X p (h.basis hp 1) : W) = -dv (N X) p := (shape_spec h hp).2 _ (by simp)

lemma shape_unique (A : tangent X p →ₗ[ℝ] tangent X p) (hA : IsShape X p A) : A = shape X p := by
  apply (h.basis hp).ext
  intro i
  apply Subtype.ext
  fin_cases i
  · exact (hA.1 _ (h.basis_zero hp)).trans (shape_u h hp).symm
  · exact (hA.2 _ (h.basis_one hp)).trans (shape_v h hp).symm

/-- The products of `A X_u, A X_v` with `X_u, X_v` are the second fundamental form. -/
lemma second_form :
    ⟪shape X p (h.basis hp 0),h.basis hp 0⟫ = L X p ∧
    ⟪shape X p (h.basis hp 0),h.basis hp 1⟫ = M X p ∧
    ⟪shape X p (h.basis hp 1),h.basis hp 0⟫ = M X p ∧
    ⟪shape X p (h.basis hp 1),h.basis hp 1⟫ = P X p := by
  simp only [Submodule.coe_inner, shape_u, shape_v, IsPatch.basis_zero, IsPatch.basis_one]
  refine ⟨normal_product h hp _ _ (inner_Xu_N X),?_,normal_product h hp _ _ (inner_Xu_N X),
    normal_product h hp _ _ (inner_Xv_N X)⟩
  rw [M, ← h.mixed hp]
  exact normal_product h hp _ _ (inner_Xv_N X)

lemma shape_symmetric : (shape X p).IsSymmetric := by
  obtain ⟨-,uv,vu,-⟩ := second_form h hp
  have b (i j : Fin 2) : ⟪shape X p (h.basis hp i),h.basis hp j⟫ =
      ⟪h.basis hp i,shape X p (h.basis hp j)⟫ := by
    rw [real_inner_comm (shape X p (h.basis hp j))]
    fin_cases i <;> fin_cases j
    · rfl
    · exact uv.trans vu.symm
    · exact vu.trans uv.symm
    · rfl
  exact symmetric (h.basis hp) _ b

end Step1

/-! ### Step 2: the formulas -/

section Plane
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One entry of the product of the Gram matrix with the matrix `a` of `A`. -/
lemma coordinate (b : Module.Basis (Fin 2) ℝ V) (A : V →ₗ[ℝ] V) (i j : Fin 2) :
    ⟪A (b j),b i⟫ = ⟪b i,b 0⟫ * LinearMap.toMatrix b b A 0 j +
      ⟪b i,b 1⟫ * LinearMap.toMatrix b b A 1 j := by
  have e := congrArg (fun x => ⟪b i,x⟫) (b.sum_repr (A (b j)))
  simp only [Fin.sum_univ_two,inner_add_right,real_inner_smul_right] at e
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,real_inner_comm,← e]
  ring

/-- The determinant and the trace are the product and the sum of the roots. -/
lemma roots [FiniteDimensional ℝ V] (b : Module.Basis (Fin 2) ℝ V) (A : V →ₗ[ℝ] V) (κ₁ κ₂ : ℝ) :
    A.charpoly = (Polynomial.X - Polynomial.C κ₁) * (Polynomial.X - Polynomial.C κ₂) ↔
      LinearMap.det A = κ₁*κ₂ ∧ LinearMap.trace ℝ V A = κ₁+κ₂ := by
  rw [← LinearMap.charpoly_toMatrix A b, Matrix.charpoly_fin_two, LinearMap.det_toMatrix,
    ← LinearMap.trace_eq_matrix_trace]
  constructor
  · intro e
    have e0 := congrArg (Polynomial.eval 0) e
    have e1 := congrArg (Polynomial.eval 1) e
    simp at e0 e1
    constructor <;> linarith
  · rintro ⟨d,t⟩
    rw [d,t]
    simp only [map_add,map_mul]
    ring

/-- By the spectral theorem there are two eigenvalues. -/
lemma exists_roots [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (h : A.IsSymmetric)
    (dim : Module.finrank ℝ V = 2) : ∃ κ₁ κ₂ : ℝ,
    A.charpoly = (Polynomial.X - Polynomial.C κ₁) * (Polynomial.X - Polynomial.C κ₂) := by
  refine ⟨h.eigenvalues dim 0,h.eigenvalues dim 1,
    (roots (h.eigenvectorBasis dim).toBasis A _ _).mpr ⟨?_,?_⟩⟩
  · simp [h.det_eq_prod_eigenvalues dim,Fin.prod_univ_two]
  · rw [LinearMap.trace_eq_matrix_trace ℝ (h.eigenvectorBasis dim).toBasis,
      h.toMatrix_eigenvectorBasis dim,Matrix.trace_fin_two]
    simp

/-- Insert `v = e₁ cos φ + e₂ sin φ`, with `e₂` perpendicular to the given eigenvector `e₁`. -/
lemma euler [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (h : A.IsSymmetric)
    (dim : Module.finrank ℝ V = 2) {κ₁ κ₂ : ℝ} (tr : LinearMap.trace ℝ V A = κ₁+κ₂)
    {e v : V} (he : ‖e‖ = 1) (eig : A e = κ₁ • e) (hv : ‖v‖ = 1) {φ : ℝ}
    (angle : ⟪v,e⟫ = Real.cos φ) :
    ⟪A v,v⟫ = κ₁ * Real.cos φ^2 + κ₂ * Real.sin φ^2 := by
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (ι := Fin 2) (by simpa using dim) (v := fun _ => e) (s := {0})
    ⟨fun _ => he, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have b0 : b 0 = e := hb 0 rfl
  have b01 : ⟪b 0,b 1⟫ = 0 := b.orthonormal.2 (by decide)
  -- the second vector is an eigenvector for `κ₂`
  have eig0 : A (b 0) = κ₁ • b 0 := by rw [b0,eig]
  have eig1 : A (b 1) = κ₂ • b 1 := by
    rw [LinearMap.trace_eq_sum_inner A b,Fin.sum_univ_two,eig0,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.orthonormal.1] at tr
    have z : ⟪b 0,A (b 1)⟫ = 0 := by rw [← h,eig0,real_inner_smul_left,b01,mul_zero]
    have s := b.sum_repr (A (b 1))
    rw [Fin.sum_univ_two,b.repr_apply_apply,b.repr_apply_apply,z,zero_smul,zero_add] at s
    rw [← s]
    congr 1
    linarith
  have split := b.sum_repr v
  rw [Fin.sum_univ_two,b.repr_apply_apply,b.repr_apply_apply,real_inner_comm,b0,angle] at split
  have sq := b.sum_sq_norm_inner_right v
  rw [Fin.sum_univ_two,hv,b0,real_inner_comm,angle] at sq
  simp only [Real.norm_eq_abs,sq_abs] at sq
  have sin : ⟪b 1,v⟫^2 = Real.sin φ^2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have b10 : ⟪b 1,e⟫ = 0 := by rw [← b0,real_inner_comm,b01]
  rw [← sin]
  generalize ⟪b 1,v⟫ = s at *
  rw [← split,map_add,map_smul,map_smul,eig,eig1]
  rw [b0] at b01
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,b01,b10,
    real_inner_self_eq_norm_sq,he,b.orthonormal.1]
  ring

/-- The same for an eigenvector of any length. -/
lemma euler_angle [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (h : A.IsSymmetric)
    (dim : Module.finrank ℝ V = 2) {κ₁ κ₂ : ℝ} (tr : LinearMap.trace ℝ V A = κ₁+κ₂)
    {e v : V} (he : e ≠ 0) (eig : A e = κ₁ • e) (hv : ‖v‖ = 1) :
    ⟪A v,v⟫ = κ₁ * Real.cos (InnerProductGeometry.angle v e)^2 +
      κ₂ * Real.sin (InnerProductGeometry.angle v e)^2 := by
  refine euler h dim tr (e := ‖e‖⁻¹ • e) (norm_smul_inv_norm (𝕜 := ℝ) he) ?_ hv ?_
  · rw [map_smul,eig,smul_comm]
  · rw [InnerProductGeometry.cos_angle,hv,real_inner_smul_right,one_mul,div_eq_inv_mul]
end Plane

section Step2
variable {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U)
include h hp

/-- The Gram matrix times `a` is the matrix of the second form. Take determinants for `K`;
multiply by the inverse Gram matrix and take the trace for `H`. -/
lemma formulas :
    K X p = (L X p * P X p - M X p^2)/(E X p * G X p - F X p^2) ∧
    H X p = (E X p * P X p - 2 * F X p * M X p + G X p * L X p)/
      (2 * (E X p * G X p - F X p^2)) := by
  obtain ⟨uu,uv,vu,vv⟩ := second_form h hp
  rw [coordinate] at uu uv vu vv
  have g00 : ⟪h.basis hp 0,h.basis hp 0⟫ = E X p := by simp [E]
  have g01 : ⟪h.basis hp 0,h.basis hp 1⟫ = F X p := by simp [Submodule.coe_inner, F]
  have g10 : ⟪h.basis hp 1,h.basis hp 0⟫ = F X p := by rw [real_inner_comm,g01]
  have g11 : ⟪h.basis hp 1,h.basis hp 1⟫ = G X p := by simp [G]
  rw [g00,g01] at uu vu
  rw [g10,g11] at uv vv
  have reg := (h.gram_pos hp).ne'
  rw [K,H,← LinearMap.det_toMatrix (h.basis hp),Matrix.det_fin_two,
    LinearMap.trace_eq_matrix_trace ℝ (h.basis hp),Matrix.trace_fin_two]
  generalize LinearMap.toMatrix (h.basis hp) (h.basis hp) (shape X p) = a at *
  have prod : !![E X p,F X p;F X p,G X p] * a = !![L X p,M X p;M X p,P X p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,uu,uv,vu,vv]
  constructor
  · have d := congrArg Matrix.det prod
    rw [Matrix.det_mul,Matrix.det_fin_two_of,Matrix.det_fin_two_of,Matrix.det_fin_two] at d
    rw [eq_div_iff reg]
    linear_combination d
  · have t := congrArg (fun m => Matrix.trace (!![G X p,-F X p;-F X p,E X p] * m)) prod
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at t
    simp at t
    rw [div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) reg)]
    linear_combination 2 * t
end Step2

/-! ### Step 3: curves -/

section Step3
variable {U : Set Q} {X : Q → W} (h : IsPatch U X)
include h

/-- Along `γ = X ∘ c` we have `⟨γ',N⟩ = 0` and `N' = -A γ'`, so `⟨γ'',N⟩ = ⟨A γ',γ'⟩`. -/
lemma normal_part {J : Set ℝ} (hJ : IsOpen J) {c : ℝ → Q} (hc : ContDiffOn ℝ 2 c J)
    (hU : Set.MapsTo c J U) {t : ℝ} (ht : t ∈ J) :
    ∃ w : tangent X (c t), (w : W) = deriv (X ∘ c) t ∧
      ⟪deriv (deriv (X ∘ c)) t,N X (c t)⟫ = ⟪shape X (c t) w,w⟫ := by
  have hp := hU ht
  have dc {s} (hs : s ∈ J) : ContDiffAt ℝ 2 c s := hc.contDiffAt (hJ.mem_nhds hs)
  have vel {f : Q → W} {s} (hs : s ∈ J) (hf : DifferentiableAt ℝ f (c s)) :
      HasDerivAt (f ∘ c) ((deriv c s).1 • du f (c s) + (deriv c s).2 • dv f (c s)) s := by
    rw [← part_comb]
    exact hf.hasFDerivAt.comp_hasDerivAt s
      ((dc hs).differentiableAt (by norm_num)).hasDerivAt
  have dX {s} (hs : s ∈ J) : DifferentiableAt ℝ X (c s) :=
    (h.at_point (hU hs)).differentiableAt (by norm_num)
  have orth : ∀ s ∈ J, ⟪deriv (X ∘ c) s,(N X ∘ c) s⟫ = 0 := by
    intro s hs
    rw [(vel hs (dX hs)).deriv,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    simp [inner_Xu_N X, inner_Xv_N X]
  have smooth : ContDiffAt ℝ 2 (X ∘ c) t := ((h.at_point hp).of_le (by norm_num)).comp t (dc ht)
  have acc : DifferentiableAt ℝ (deriv (X ∘ c)) t :=
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1:ℝ))
  have dn := vel ht (normal_diff h hp)
  let w := (deriv c t).1 • h.basis hp 0 + (deriv c t).2 • h.basis hp 1
  have hw : (w : W) = deriv (X ∘ c) t := by simp [w,(vel ht (dX ht)).deriv]
  have hA : (shape X (c t) w : W) = -deriv (N X ∘ c) t := by
    simp only [w,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,shape_u,shape_v,dn.deriv]
    module
  refine ⟨w,hw,?_⟩
  have e : (fun s => ⟪deriv (X ∘ c) s,(N X ∘ c) s⟫) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [hJ.mem_nhds ht] with s hs using orth s hs
  have d := (acc.hasDerivAt.inner ℝ dn.differentiableAt.hasDerivAt).deriv
  rw [e.deriv_eq,deriv_const] at d
  rw [Submodule.coe_inner,hA,hw,inner_neg_left,
    real_inner_comm (deriv (X ∘ c) t)]
  simp only [Function.comp_apply] at d ⊢
  linarith
end Step3

/-- geo.surfaces.curvature.proof. For a patch `X` on `U` and a point `p` of `U` there is exactly
one shape operator, it is self-adjoint, it has two eigenvalues, and `K`, `H` are their product and
mean and are given by the two fundamental forms. For a curve `γ = X ∘ c` parametrised by arc
length, `⟨γ'',N⟩ = ⟨Aγ',γ'⟩`, and this is `κ₁ cos² φ + κ₂ sin² φ` if `γ'` has the angle `φ` with
any eigenvector for `κ₁`. -/
theorem curvature {U : Set Q} {X : Q → W} (h : IsPatch U X) :
    (∀ p ∈ U,
      (∃! A, IsShape X p A) ∧ IsShape X p (shape X p) ∧ (shape X p).IsSymmetric ∧
      (∃ κ₁ κ₂, Principal X p κ₁ κ₂) ∧
      (∀ κ₁ κ₂, Principal X p κ₁ κ₂ → K X p = κ₁*κ₂ ∧ H X p = (κ₁+κ₂)/2) ∧
      K X p = (L X p * P X p - M X p^2)/(E X p * G X p - F X p^2) ∧
      H X p = (E X p * P X p - 2 * F X p * M X p + G X p * L X p)/
        (2 * (E X p * G X p - F X p^2))) ∧
    ∀ (J : Set ℝ) (c : ℝ → Q), IsOpen J → ContDiffOn ℝ 2 c J → Set.MapsTo c J U →
      (∀ t ∈ J, ‖deriv (X ∘ c) t‖ = 1) → ∀ t ∈ J,
      ∃ w : tangent X (c t), (w : W) = deriv (X ∘ c) t ∧
        ⟪deriv (deriv (X ∘ c)) t,N X (c t)⟫ = ⟪shape X (c t) w,w⟫ ∧
        ∀ κ₁ κ₂, Principal X (c t) κ₁ κ₂ → ∀ e : tangent X (c t), e ≠ 0 →
          shape X (c t) e = κ₁ • e → ∀ φ, φ = InnerProductGeometry.angle w e →
          ⟪deriv (deriv (X ∘ c)) t,N X (c t)⟫ =
            κ₁ * Real.cos φ^2 + κ₂ * Real.sin φ^2 := by
  constructor
  · intro p hp
    refine ⟨⟨shape X p,shape_spec h hp,shape_unique h hp⟩,shape_spec h hp,shape_symmetric h hp,
      exists_roots (shape_symmetric h hp) (h.finrank_tangent hp),?_,formulas h hp⟩
    intro κ₁ κ₂ hk
    obtain ⟨d,t⟩ := (roots (h.basis hp) _ _ _).mp hk
    exact ⟨d,by rw [H,t]⟩
  · intro J c hJ hc hU unit t ht
    obtain ⟨w,hw,hn⟩ := normal_part h hJ hc hU ht
    refine ⟨w,hw,hn,?_⟩
    rintro κ₁ κ₂ hk e he eig φ rfl
    have hp := hU ht
    have w1 : ‖w‖ = 1 := by rw [← unit t ht,← hw]; rfl
    rw [hn]
    exact euler_angle (shape_symmetric h hp) (h.finrank_tangent hp)
      ((roots (h.basis hp) _ _ _).mp hk).2 he eig w1

end Arche.Lessons.Surfaces.Curvature
