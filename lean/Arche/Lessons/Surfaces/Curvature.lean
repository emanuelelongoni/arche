import Mathlib
noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.Curvature

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma perpendicular {n : ℝ → V} {t : ℝ} (dn : DifferentiableAt ℝ n t)
    (unit : ∀ᶠ s in 𝓝 t, ‖n s‖ = 1) : ⟪deriv n t,n t⟫ = 0 := by
  have e : (fun s => ⟪n s,n s⟫) =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
    filter_upwards [unit] with s h using by simp [h]
  have d := (dn.hasDerivAt.inner ℝ dn.hasDerivAt).deriv
  rw [e.deriv_eq,deriv_const,real_inner_comm (deriv n t)] at d
  linarith

lemma product {n x : ℝ → V} {t : ℝ} (dn : DifferentiableAt ℝ n t)
    (dx : DifferentiableAt ℝ x t) (orth : ∀ᶠ s in 𝓝 t, ⟪n s,x s⟫ = 0) :
    ⟪-deriv n t,x t⟫ = ⟪n t,deriv x t⟫ := by
  have e : (fun s => ⟪n s,x s⟫) =ᶠ[𝓝 t] fun _ => (0:ℝ) := orth
  have d := (dn.hasDerivAt.inner ℝ dx.hasDerivAt).deriv
  rw [e.deriv_eq,deriv_const] at d
  rw [inner_neg_left]
  linarith

abbrev I := Fin 2
variable (b : Module.Basis I ℝ V)

lemma symmetric (A : V →ₗ[ℝ] V)
    (h : ∀ i j, ⟪A (b i),b j⟫ = ⟪b i,A (b j)⟫) : A.IsSymmetric := by
  intro x y
  rw [← b.sum_repr x,← b.sum_repr y]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,h]

-- Along each coordinate line n i is the unit normal, X i j is the j-th tangent.
abbrev plane (N : V) := LinearMap.ker (innerₛₗ ℝ N : V →ₗ[ℝ] ℝ)

set_option maxHeartbeats 600000 in
/-- geo.surfaces.curvature.proof, step 1 on coordinate lines through the point. -/
theorem shape (N : V) (B : Module.Basis I ℝ (plane N)) (n : I → ℝ → V)
    (X : I → I → ℝ → V) (base : ∀ i, n i 0 = N)
    (tangent : ∀ i j, X i j 0 = B j)
    (unit : ∀ i, ∀ᶠ s in 𝓝 0, ‖n i s‖ = 1)
    (orth : ∀ i j, ∀ᶠ s in 𝓝 0, ⟪n i s,X i j s⟫ = 0)
    (dn : ∀ i, DifferentiableAt ℝ (n i) 0)
    (dx : ∀ i j, DifferentiableAt ℝ (X i j) 0)
    (mixed : ∀ i j, deriv (X i j) 0 = deriv (X j i) 0) :
    ∃! A : plane N →ₗ[ℝ] plane N, (∀ i, (A (B i) : V) = -deriv (n i) 0) ∧
      A.IsSymmetric ∧ ∀ i j, ⟪A (B i),B j⟫ = ⟪N,deriv (X i j) 0⟫ := by
  have mem (i : I) : -deriv (n i) 0 ∈ plane N := by
    change ⟪N,-deriv (n i) 0⟫ = 0
    rw [inner_neg_right,real_inner_comm,← base i,perpendicular (dn i) (unit i),neg_zero]
  let w : I → plane N := fun i => ⟨_,mem i⟩
  let A := B.constr ℝ w
  have act (i) : (A (B i) : V) = -deriv (n i) 0 := by
    rw [show A (B i) = w i from B.constr_basis ℝ w i]
  have form (i j) : ⟪A (B i),B j⟫ = ⟪N,deriv (X i j) 0⟫ := by
    change ⟪(A (B i) : V),(B j : V)⟫ = _
    rw [act,← tangent i j,product (dn i) (dx i j) (orth i j),base]
  have sym := symmetric B A fun i j => by
    rw [real_inner_comm (A (B j)) (B i),form,form,mixed i j]
  refine ⟨A,⟨act,sym,form⟩,?_⟩
  intro C hc
  apply B.ext
  intro i
  exact Subtype.ext ((hc.1 i).trans (act i).symm)

lemma coordinate (A : V →ₗ[ℝ] V) (i j : I) :
    ⟪b i,A (b j)⟫ = ⟪b i,b 0⟫ * LinearMap.toMatrix b b A 0 j +
      ⟪b i,b 1⟫ * LinearMap.toMatrix b b A 1 j := by
  have e := congrArg (fun x => ⟪b i,x⟫) (b.sum_repr (A (b j)))
  simp only [Fin.sum_univ_two,inner_add_right,real_inner_smul_right] at e
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,← e]
  ring

lemma regular : ⟪b 0,b 0⟫ * ⟪b 1,b 1⟫ - ⟪b 0,b 1⟫^2 ≠ 0 := by
  let x := ⟪b 0,b 0⟫ • b 1 - ⟪b 0,b 1⟫ • b 0
  intro h
  have z : x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    unfold x
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (b 0) (b 1)]
    linear_combination ⟪b 0,b 0⟫ * h
  have e := congrArg (fun v => b.repr v 1) z
  simp [x] at e
  exact b.ne_zero 0 e

lemma solve (E F G a b' c d : ℝ) (h : E*G-F^2 ≠ 0)
    (sym : E*b'+F*d = F*a+G*c) :
    a*d-b'*c = ((E*a+F*c)*(F*b'+G*d)-(E*b'+F*d)^2)/(E*G-F^2) ∧
    (a+d)/2 = (E*(F*b'+G*d)-2*F*(E*b'+F*d)+G*(E*a+F*c))/(2*(E*G-F^2)) := by
  constructor
  · rw [eq_div_iff h]
    linear_combination (E*b'+F*d)*sym
  · rw [div_eq_div_iff (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (by norm_num) h)]
    linear_combination 2*F*sym

variable [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}

set_option maxHeartbeats 600000 in
/-- geo.surfaces.curvature.proof, step 2. Determinant and half trace. -/
theorem formulas (h : A.IsSymmetric) (dim : Module.finrank ℝ V = 2) :
    let k := h.eigenvalues dim
    let E := ⟪b 0,b 0⟫
    let F := ⟪b 0,b 1⟫
    let G := ⟪b 1,b 1⟫
    let L := ⟪b 0,A (b 0)⟫
    let M := ⟪b 0,A (b 1)⟫
    let P := ⟪b 1,A (b 1)⟫
    k 0*k 1 = (L*P-M^2)/(E*G-F^2) ∧
    (k 0+k 1)/2 = (E*P-2*F*M+G*L)/(2*(E*G-F^2)) := by
  have det : LinearMap.det A = h.eigenvalues dim 0*h.eigenvalues dim 1 := by
    simp [h.det_eq_prod_eigenvalues dim,Fin.prod_univ_two]
  have tr : LinearMap.trace ℝ V A = h.eigenvalues dim 0+h.eigenvalues dim 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (h.eigenvectorBasis dim).toBasis,
      h.toMatrix_eigenvectorBasis dim,Matrix.trace_fin_two]
    simp
  have sym : ⟪b 0,A (b 1)⟫ = ⟪b 1,A (b 0)⟫ := by
    rw [← h (b 0) (b 1),real_inner_comm]
  dsimp only
  rw [← det,← tr,← LinearMap.det_toMatrix b,Matrix.det_fin_two,
    LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace_fin_two]
  simp only [coordinate b A,real_inner_comm (b 0) (b 1)] at sym ⊢
  exact solve _ _ _ _ _ _ _ (regular b) sym

/-- geo.surfaces.curvature.proof, step 3. Euler's formula in principal directions. -/
theorem euler (h : A.IsSymmetric) (dim : Module.finrank ℝ V = 2)
    (v : V) (unit : ‖v‖ = 1) (φ : ℝ)
    (angle : ⟪h.eigenvectorBasis dim 0,v⟫ = Real.cos φ) :
    ⟪A v,v⟫ = h.eigenvalues dim 0 * Real.cos φ^2 + h.eigenvalues dim 1 * Real.sin φ^2 := by
  let e := h.eigenvectorBasis dim
  have sum := e.sum_inner_mul_inner v v
  rw [Fin.sum_univ_two,real_inner_comm (e 0) v,real_inner_comm (e 1) v,
    real_inner_self_eq_norm_sq,unit] at sum
  change ⟪e 0,v⟫ = _ at angle
  rw [angle] at sum
  have sec : ⟪e 1,v⟫^2 = Real.sin φ^2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  have q := e.sum_inner_mul_inner (A v) v
  rw [Fin.sum_univ_two,h v (e 0),h v (e 1)] at q
  have ev (i : Fin 2) : A (e i) = h.eigenvalues dim i • e i := h.apply_eigenvectorBasis dim i
  rw [ev,ev,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (e 0) v,real_inner_comm (e 1) v,angle] at q
  rw [← q,← sec]
  ring

abbrev U := ℝ × ℝ
omit [FiniteDimensional ℝ V]

set_option maxHeartbeats 600000 in
/-- geo.surfaces.curvature.proof, step 3. Chain rule along the parameter curve. -/
theorem normalCurvature (X n : U → V) (c : ℝ → U) (t : ℝ)
    (dx : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ X (c s))
    (dc : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ c s)
    (dn : DifferentiableAt ℝ n (c t))
    (acc : DifferentiableAt ℝ (deriv (X ∘ c)) t)
    (orth : ∀ᶠ s in 𝓝 t, ∀ w, ⟪n (c s),fderiv ℝ X (c s) w⟫ = 0)
    (d : Module.Basis I ℝ U)
    (B : Module.Basis I ℝ (plane (n (c t))))
    (basis : ∀ i, (B i : V) = fderiv ℝ X (c t) (d i))
    (S : plane (n (c t)) →ₗ[ℝ] plane (n (c t)))
    (act : ∀ i, (S (B i) : V) = -fderiv ℝ n (c t) (d i)) :
    ∃ v : plane (n (c t)), (v : V) = deriv (X ∘ c) t ∧
      ⟪deriv (deriv (X ∘ c)) t,n (c t)⟫ = ⟪S v,v⟫ := by
  have chain : ∀ᶠ s in 𝓝 t, deriv (X ∘ c) s = fderiv ℝ X (c s) (deriv c s) := by
    filter_upwards [dx,dc] with s h g using (h.hasFDerivAt.comp_hasDerivAt s g.hasDerivAt).deriv
  have tangent : ∀ᶠ s in 𝓝 t, ⟪(n ∘ c) s,deriv (X ∘ c) s⟫ = 0 := by
    filter_upwards [chain,orth] with s h g
    rw [h]
    exact g _
  let lift := d.constr ℝ (fun i => B i)
  have ex : (plane (n (c t))).subtype.comp lift = (fderiv ℝ X (c t)).toLinearMap := by
    apply d.ext
    intro i
    simpa [lift] using basis i
  have en : (plane (n (c t))).subtype.comp (S.comp lift) =
      -(fderiv ℝ n (c t)).toLinearMap := by
    apply d.ext
    intro i
    simpa [lift] using act i
  let v := lift (deriv c t)
  have vel : (v : V) = deriv (X ∘ c) t :=
    (LinearMap.congr_fun ex (deriv c t)).trans chain.self_of_nhds.symm
  have nd := dn.hasFDerivAt.comp_hasDerivAt t dc.self_of_nhds.hasDerivAt
  have nv : (S v : V) = -deriv (n ∘ c) t := by
    rw [nd.deriv]
    exact LinearMap.congr_fun en _
  refine ⟨v,vel,?_⟩
  change _ = ⟪(S v : V),(v : V)⟫
  rw [nv,vel,product nd.differentiableAt acc tangent,real_inner_comm]
  rfl

end Arche.Lessons.Surfaces.Curvature
