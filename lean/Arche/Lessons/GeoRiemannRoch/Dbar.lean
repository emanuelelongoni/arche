import Arche.Lessons.GeoRiemannRoch.Finite

/-! `geo.riemann-roch.dbar.proof`: the inhomogeneous equation of Cauchy and Riemann on a compact
surface, and the decomposition of closed forms. Step 1 is in the file `Finite.lean`. -/

open MeasureTheory Set Topology Filter Complex Laplacian
open scoped ContDiff Manifold ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Dbar
open Shared Integral Energy Forms Potential Arche.Lessons.GeoRiemannRoch.Finite

/-- `Δ = 4 ∂_z ∂_z̄ = 4 ∂_z̄ ∂_z`. -/
lemma laplace_at {V : ℂ → ℂ} {z : ℂ} (hV : ContDiffAt ℝ ∞ V z) :
    (Δ V) z = 4 * dz (dbar V) z ∧ (Δ V) z = 4 * dbar (dz V) z := by
  have hd : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) z) z :=
    ((hV.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have sym : fderiv ℝ (fderiv ℝ V) z 1 I = fderiv ℝ (fderiv ℝ V) z I 1 :=
    hV.isSymmSndFDerivAt (by simp) 1 I
  have ap : ∀ v, HasFDerivAt (fun z => fderiv ℝ V z v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ V) z)) z := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt).comp z hd
  have h0 : HasFDerivAt (dbar V) _ z := (((ap 1).add ((ap I).const_mul I))).mul_const (2:ℂ)⁻¹
  have h1 : HasFDerivAt (dz V) _ z := (((ap 1).sub ((ap I).const_mul I))).mul_const (2:ℂ)⁻¹
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, dz, dbar, h0.fderiv, h1.fderiv]
  constructor <;>
  · simp [iteratedFDeriv_two_apply, sym]
    ring_nf; simp [I_sq]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X]

section
variable (c : Cutoff X)

/-- The integral is linear. -/
lemma int_lin {ρ ρ₁ ρ₂ : Form2 X ℂ} (a b : ℂ) (h : ∀ e : Chart X, ∀ z ∈ e.1.target,
    ρ.den e z = a * ρ₁.den e z + b * ρ₂.den e z) :
    c.integral ρ = a * c.integral ρ₁ + b * c.integral ρ₂ := by
  borelize X
  have i := fun ρ : Form2 X ℂ => integrable c (quot_smooth c ρ).continuous
  rw [Integral.integral_eq, Integral.integral_eq, Integral.integral_eq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((i _).const_mul a) ((i _).const_mul b)]
  congr 1; ext x
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  rw [← quot_spec c _ e hz, h e z hz, quot_spec c ρ₁ e hz, quot_spec c ρ₂ e hz]
  simp only [real_smul]; ring

/-- The inner product `(i/2) ∫ ω' ∧ ω̄`. -/
def ip (w w' : Ω X) : ℂ := c.integral (pr w w')

lemma ip_self [MeasurableSpace X] [BorelSpace X] (w : Ω X) : ip c w w = (N c w : ℂ) := by
  rw [ip, Integral.integral_eq, N]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
  congr 1; ext x
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  have h : ‖w.1 e z‖^2 = _ := quot_spec c (sq w) e hz
  have h' : conj (w.1 e z) * w.1 e z = _ := quot_spec c (pr w w) e hz
  change _ = c.sden e z • ((quot c (Arche.Lessons.GeoRiemannRoch.Finite.sq w) (e.1.symm z) : ℝ) : ℂ)
  rw [← h', real_smul, ← ofReal_mul, ← smul_eq_mul (a := c.sden e z), ← h, sq_conj, mul_comm]

lemma N_zero [MeasurableSpace X] [BorelSpace X] {w : Ω X} (h : N c w = 0) : w = 0 := by
  have z0 := Poisson.sq_zero c (quot_smooth c (sq w)).continuous (sq_nonneg' c w) h
  ext e z
  by_cases hz : z ∈ e.1.target
  · have h : ‖w.1 e z‖^2 = _ := quot_spec c (sq w) e hz
    rw [z0, smul_zero] at h
    simpa using h
  · exact w.2.2.2 e z hz

lemma ip_zero {w : Ω X} (h : ip c w w = 0) : w = 0 := by
  borelize X
  rw [ip_self] at h; exact N_zero c (by exact_mod_cast h)

lemma ip_right (w u v : Ω X) (a b : ℂ) : ip c w (a • u + b • v) = a * ip c w u + b * ip c w v :=
  int_lin c a b fun e z _ => by simp [pr]; ring

lemma ip_symm (u v : Ω X) : conj (ip c v u) = ip c u v := by
  borelize X
  rw [ip, ip, Integral.integral_eq, Integral.integral_eq, ← integral_conj]
  congr 1; ext x
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  have h : _ = _ := quot_spec c (pr v u) e hz
  have h' : conj (u.1 e z) * v.1 e z = _ := quot_spec c (pr u v) e hz
  have g : v.1 e z * conj (u.1 e z) = c.sden e z * conj (quot c (pr v u) (e.1.symm z)) := by
    have := congrArg conj h
    rw [real_smul, map_mul, conj_ofReal] at this
    rw [← this]; simp [pr]
  rw [← h', real_smul, ← g]; ring

/-- The inner product makes `Ω(X)` a space with inner product. -/
@[instance_reducible] def core : InnerProductSpace.Core ℂ (Ω X) where
  inner := ip c
  conj_inner_symm := ip_symm c
  re_inner_nonneg w := by
    borelize X
    rw [ip_self]
    exact integral_nonneg (sq_nonneg' c w)
  add_left u v w := by
    have := ip_right c w u v 1 1
    rw [one_smul, one_smul] at this
    rw [← ip_symm c (u + v), ← ip_symm c u, ← ip_symm c v, ← map_add, this, one_mul, one_mul]
  smul_left u v r := by
    have := ip_right c v u u r 0
    rw [zero_smul, add_zero] at this
    rw [← ip_symm c (r • u), ← ip_symm c u, ← map_mul, this, zero_mul, add_zero]
  definite w := ip_zero c

/-- In a space of infinite dimension there is an infinite orthonormal sequence. -/
lemma orthonormal_seq {V : Type*} [AddCommGroup V] [Module ℂ V] (k : InnerProductSpace.Core ℂ V)
    (inf : ¬ FiniteDimensional ℂ V) : ∃ w : ℕ → V, (∀ n, k.inner (w n) (w n) = 1) ∧
      ∀ n m, n ≠ m → k.inner (w n) (w m) = 0 := by
  let _ : NormedAddCommGroup V := k.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore k.toCore
  let b := Module.Free.chooseBasis ℂ V
  have inf : Infinite (Module.Free.ChooseBasisIndex ℂ V) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact inf (Module.Finite.of_basis b)
  have li : LinearIndependent ℂ (b ∘ Infinite.natEmbedding _) :=
    b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
  have on := InnerProductSpace.gramSchmidtNormed_orthonormal li
  exact ⟨_, fun n => by simpa using orthonormal_iff_ite.1 on n n, fun n m h => on.2 h⟩

/-- In a space of finite dimension a linear function is an inner product with an element. -/
lemma represent {V : Type*} [AddCommGroup V] [Module ℂ V] (k : InnerProductSpace.Core ℂ V)
    [fin : FiniteDimensional ℂ V] (f : V →ₗ[ℂ] ℂ) : ∃ v, ∀ w, k.inner v w = f w := by
  let _ : NormedAddCommGroup V := k.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore k.toCore
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact ⟨(InnerProductSpace.toDual ℂ V).symm f.toContinuousLinearMap, fun w =>
    InnerProductSpace.toDual_symm_apply (x := w) (y := f.toContinuousLinearMap)⟩

/-- `geo.riemann-roch.dbar.proof`, **Step 1**: part (a) holds. -/
theorem finite_dim : FiniteDimensional ℂ (Ω X) := by
  borelize X
  obtain ⟨c⟩ := exists_cutoff X
  by_contra inf
  obtain ⟨w, o1, o2⟩ := orthonormal_seq (core c) inf
  have o1 : ∀ n, ip c (w n) (w n) = 1 := o1
  have o2 : ∀ n m, n ≠ m → ip c (w n) (w m) = 0 := o2
  refine no_seq c w (fun n => ?_) fun n m h => ?_
  · have := o1 n; rw [ip_self] at this; exact_mod_cast this
  · have : ip c (w n - w m) (w n - w m) = 2 := by
      have e : w n - w m = (1:ℂ) • w n + (-1:ℂ) • w m := by
        module
      have l : ∀ u, ip c u (w n - w m) = 1 * ip c u (w n) + -1 * ip c u (w m) := fun u => by
        rw [e, ip_right]
      rw [l, ← ip_symm c _ (w n), ← ip_symm c _ (w m), l, l, o1, o1, o2 _ _ h, o2 _ _ h.symm]
      simp; norm_num
    rw [ip_self] at this; exact_mod_cast this

/-- A linear function on `Ω(X)` is an inner product with an element, as the dimension is finite. -/
lemma riesz (f : Ω X →ₗ[ℂ] ℂ) : ∃ w₂ : Ω X, ∀ w, ip c w₂ w = f w :=
  have := finite_dim (X := X)
  represent (core c) f

/-- A form `a dz` with `a_z̄ = 0` is a holomorphic form. -/
lemma mk_holo (α : Form1 X) (h : ∀ e : Chart X, ∀ z ∈ e.1.target, dbar (α.a e) z = 0) :
    ∃ w : Ω X, ∀ e : Chart X, ∀ z ∈ e.1.target, w.1 e z = α.a e z := by
  refine ⟨⟨fun e => e.1.target.indicator (α.a e), fun e z hz => ?_, fun e e' z hz => ?_,
    fun e z hz => indicator_of_notMem hz _⟩, fun e z hz => indicator_of_mem hz _⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    refine ((holo_iff ((α.aa e hz).differentiableAt (by simp))).2 (h e z hz)).congr_of_eventuallyEq ?_
    filter_upwards [e.1.open_target.mem_nhds hz] with y hy using indicator_of_mem hy _
  · change e.1.target.indicator (α.a e) z = _ * e'.1.target.indicator (α.a e') _
    rw [indicator_of_mem (mem_ov.1 hz).1, indicator_of_mem (mem_ov.1 (tr_maps hz)).1, α.ca e e' z hz]

lemma holo_dbar (w : Ω X) (e : Chart X) {z : ℂ} (hz : z ∈ e.1.target) : dbar (w.1 e) z = 0 := by
  have := ((w.2.1 e) z hz).differentiableAt (e.1.open_target.mem_nhds hz)
  exact (holo_iff (this.restrictScalars ℝ)).1 this

/-- **Step 2**: `∫ ∂̄h ∧ ω = ∫ d(h ω) = 0`. -/
theorem necessary {h : X → ℂ} (hh : Smooth h) (w : Ω X) :
    c.integral ((Form1.diff h hh).wedge (form w)) = 0 := by
  borelize X
  rw [← stokes c ((form w).mul h hh)]
  have := int_lin c (ρ := (Form1.diff h hh).wedge (form w)) (ρ₁ := ((form w).mul h hh).d)
    (ρ₂ := ((form w).mul h hh).d) 1 0 fun e z hz => ?_
  · simpa using this
  · have h1 : dbar (fun z => h (e.1.symm z) * w.1 e z) z = _ :=
      dbar_mul ((hh.at e hz).differentiableAt (by simp)) (((form w).aa e hz).differentiableAt (by simp))
    simp only [Form1.wedge, Form1.diff, form, Form1.d, Form1.mul, h1, holo_dbar w e hz]
    simp only [Function.comp_def]; simp [dz]

/-- `∫ ω̄ ∧ ω' = 2i ⟨ω, ω'⟩`. -/
lemma bar_wedge (w w' : Ω X) : c.integral ((form w).bar.wedge (form w')) = 2 * I * ip c w w' := by
  have := int_lin c (ρ := (form w).bar.wedge (form w')) (ρ₁ := pr w w') (ρ₂ := pr w w') (2 * I) 0
    fun e z _ => by simp [Form1.wedge, Form1.bar, form, pr]
  rw [this, zero_mul, add_zero, ip]

/-- **Step 3**: if `∫ η ∧ ω = 0` for all holomorphic forms, then `∂̄h = η` has a solution. -/
theorem sufficient [ConnectedSpace X] (η : Form1 X)
    (orth : ∀ w : Ω X, c.integral (η.wedge (form w)) = 0) :
    ∃ h : X → ℂ, Smooth h ∧ ∀ e : Chart X, ∀ z ∈ e.1.target,
      dbar (h ∘ e.1.symm) z = η.b e z := by
  borelize X
  let β := η.right.mul _ (smooth_const (2 * I))
  obtain ⟨u, hu, eu⟩ := (Poisson.poisson c β.d).1.2 (stokes c β)
  have lap : ∀ e : Chart X, ∀ z ∈ e.1.target, dz (dbar (u ∘ e.1.symm)) z = dz (η.b e) z := by
    intro e z hz
    have h1 := eu e z hz
    rw [(laplace_at (hu.at e hz)).1] at h1
    have h2 : dz (fun z => 2 * I * η.b e z) z = _ :=
      dz_mul (differentiableAt_const _) ((η.ab e hz).differentiableAt (by simp))
    simp only [β, Form1.d, Form1.mul, Form1.right, h2] at h1
    simp [dz, dbar] at h1 ⊢
    linear_combination h1 / 2 - (fderiv ℝ (η.b e) z 1 - I * fderiv ℝ (η.b e) z I) * I_sq
  let θ := η.right - (Form1.diff u hu).right
  have dθ : ∀ e : Chart X, ∀ z ∈ e.1.target, dz (θ.b e) z = 0 := fun e z hz => by
    have s := ((η.ab e hz).differentiableAt (by simp))
    have t := (((Form1.diff u hu).ab e hz).differentiableAt (by simp))
    have : fderiv ℝ (θ.b e) z = _ := (s.hasFDerivAt.sub t.hasFDerivAt).fderiv
    have l := lap e z hz
    simp only [dz, this] at l ⊢
    simp only [Form1.diff, _root_.sub_apply]
    linear_combination -l
  obtain ⟨w, hw⟩ := mk_holo θ.bar fun e z hz => by
    have := dbar_conj ((θ.ab e hz).differentiableAt (by simp))
    rw [dθ e z hz, map_zero] at this; exact this
  have z0 : c.integral ((form w).bar.wedge (form w)) = 0 := by
    have := int_lin c (ρ := (form w).bar.wedge (form w)) (ρ₁ := η.wedge (form w))
      (ρ₂ := (Form1.diff u hu).wedge (form w)) 1 (-1) fun e z hz => by
        have h := hw e z hz
        have h' : conj (w.1 e z) = η.b e z - dbar (u ∘ e.1.symm) z := by
          rw [h]; simp [θ, Form1.bar, Form1.right, Form1.diff]
        simp only [Form1.wedge, Form1.bar, form, h', Form1.diff]; simp; ring
    rw [this, orth, necessary]; simp
  rw [bar_wedge] at z0
  have w0 : w = 0 := ip_zero c (by simpa using z0)
  refine ⟨u, hu, fun e z hz => ?_⟩
  have h := hw e z hz
  rw [w0] at h
  have h' : conj (η.b e z - dbar (u ∘ e.1.symm) z) = 0 := h.symm
  exact (sub_eq_zero.1 ((map_eq_zero _).1 h')).symm

/-- If `ω̄ = ∂̄H`, then `ω = 0`. -/
lemma vanish {H : X → ℂ} (hH : Smooth H) (w : Ω X) (h : ∀ e : Chart X, ∀ z ∈ e.1.target,
    conj (w.1 e z) = dbar (H ∘ e.1.symm) z) : w = 0 := by
  obtain ⟨c⟩ := exists_cutoff X
  have z0 := necessary c hH w
  have := int_lin c (ρ := (form w).bar.wedge (form w)) (ρ₁ := (Form1.diff H hH).wedge (form w))
      (ρ₂ := (Form1.diff H hH).wedge (form w)) 1 0 fun e z hz => by
        simp only [Form1.wedge, Form1.bar, form, h e z hz, Form1.diff]; simp
  rw [bar_wedge, z0] at this
  exact ip_zero c (by simpa using this)

/-- **Step 4**, existence. -/
theorem hodge [ConnectedSpace X] (ψ : Form1 X) 
    (cl : ∀ e : Chart X, ∀ z ∈ e.1.target, ψ.d.den e z = 0) :
    ∃ (w₁ w₂ : Ω X) (h : X → ℂ), Smooth h ∧ ∀ e : Chart X, ∀ z ∈ e.1.target,
      ψ.a e z = w₁.1 e z + dz (h ∘ e.1.symm) z ∧
      ψ.b e z = conj (w₂.1 e z) + dbar (h ∘ e.1.symm) z := by
  obtain ⟨c⟩ := exists_cutoff X
  let f : Ω X →ₗ[ℂ] ℂ :=
    { toFun := fun w => (2 * I)⁻¹ * c.integral (ψ.wedge (form w))
      map_add' := fun u v => by
        rw [int_lin c (ρ₁ := ψ.wedge (form u)) (ρ₂ := ψ.wedge (form v)) 1 1 fun e z _ => by
          simp [Form1.wedge, form]; ring]
        ring
      map_smul' := fun r u => by
        rw [int_lin c (ρ₁ := ψ.wedge (form u)) (ρ₂ := ψ.wedge (form u)) r 0 fun e z _ => by
          simp [Form1.wedge, form]; ring]
        simp; ring }
  obtain ⟨w₂, h₂⟩ := riesz c f
  obtain ⟨h, hh, eh⟩ := sufficient c (ψ - (form w₂).bar) fun w => by
    rw [int_lin c (ρ₁ := ψ.wedge (form w)) (ρ₂ := (form w₂).bar.wedge (form w)) 1 (-1) fun e z _ => by
      simp [Form1.wedge, form, Form1.bar]; ring, bar_wedge, h₂,
      show f w = (2 * I)⁻¹ * c.integral (ψ.wedge (form w)) from rfl, one_mul,
      mul_inv_cancel_left₀ (by simp)]
    ring
  have eb : ∀ e : Chart X, ∀ z ∈ e.1.target, ψ.b e z = conj (w₂.1 e z) + dbar (h ∘ e.1.symm) z :=
    fun e z hz => by rw [eh e z hz]; simp [Form1.bar, form]
  obtain ⟨w₁, h₁⟩ := mk_holo (ψ - Form1.diff h hh) fun e z hz => by
    have near := e.1.open_target.mem_nhds hz
    have d1 : dbar (ψ.a e) z = dz (ψ.b e) z := by
      have := cl e z hz
      simp only [Form1.d, mul_eq_zero, I_ne_zero, neg_eq_zero, OfNat.ofNat_ne_zero, or_false,
        false_or] at this
      exact (sub_eq_zero.1 this).symm
    have dw := ((form w₂).aa e hz).differentiableAt (by simp)
    have dc : DifferentiableAt ℝ (fun y => conj (w₂.1 e y)) z :=
      conjCLE.toContinuousLinearMap.differentiableAt.comp z dw
    have dh := ((smooth_dbar (hh.at e hz)).differentiableAt (by simp))
    have d2 : dz (ψ.b e) z = dz (fun y => conj (w₂.1 e y) + dbar (h ∘ e.1.symm) y) z :=
      dz_eq (by filter_upwards [near] with y hy using eb e y hy)
    have d3 : dz (fun y => conj (w₂.1 e y)) z = 0 := by
      have := dz_conj dw
      rw [show dbar ((form w₂).a e) z = 0 from holo_dbar w₂ e hz, map_zero] at this; exact this
    have d4 := (laplace_at (hh.at e hz)).1.symm.trans (laplace_at (hh.at e hz)).2
    have t1 := (ψ.aa e hz).differentiableAt (by simp)
    have t2 := ((Form1.diff h hh).aa e hz).differentiableAt (by simp)
    have s1 : fderiv ℝ ((ψ - Form1.diff h hh).a e) z = _ := (t1.hasFDerivAt.sub t2.hasFDerivAt).fderiv
    have s2 := (dc.hasFDerivAt.add dh.hasFDerivAt).fderiv
    have d5 : dz (ψ.b e) z = dz (fun y => conj (w₂.1 e y)) z + dz (dbar (h ∘ e.1.symm)) z := by
      rw [d2, dz, show fderiv ℝ (fun y => conj (w₂.1 e y) + dbar (h ∘ e.1.symm) y) z = _ from s2]
      simp only [dz, _root_.add_apply]; ring
    have d6 : dbar ((ψ - Form1.diff h hh).a e) z = dbar (ψ.a e) z - dbar (dz (h ∘ e.1.symm)) z := by
      rw [dbar, s1]; simp only [dbar, _root_.sub_apply, Form1.diff]; ring
    rw [d6, d1, d5, d3]; linear_combination d4 / 4
  refine ⟨w₁, w₂, h, hh, fun e z hz => ⟨?_, eb e z hz⟩⟩
  rw [h₁ e z hz]; simp [Form1.diff]

/-- **Step 4**, uniqueness. -/
theorem hodge_unique {w₁ w₂ w₁' w₂' : Ω X} {h h' : X → ℂ} (hh : Smooth h) (hh' : Smooth h')
    (ea : ∀ e : Chart X, ∀ z ∈ e.1.target,
      w₁.1 e z + dz (h ∘ e.1.symm) z = w₁'.1 e z + dz (h' ∘ e.1.symm) z)
    (eb : ∀ e : Chart X, ∀ z ∈ e.1.target,
      conj (w₂.1 e z) + dbar (h ∘ e.1.symm) z = conj (w₂'.1 e z) + dbar (h' ∘ e.1.symm) z) :
    w₁ = w₁' ∧ w₂ = w₂' := by
  borelize X
  have sH : Smooth fun x => h' x - h x := fun e => (hh' e).sub (hh e)
  have D : ∀ e : Chart X, ∀ z ∈ e.1.target, fderiv ℝ ((fun x => h' x - h x) ∘ e.1.symm) z =
      fderiv ℝ (h' ∘ e.1.symm) z - fderiv ℝ (h ∘ e.1.symm) z := fun e z hz =>
    (((hh'.at e hz).differentiableAt (by simp)).hasFDerivAt.sub
      ((hh.at e hz).differentiableAt (by simp)).hasFDerivAt).fderiv
  constructor
  · refine sub_eq_zero.1 (vanish (H := fun x => conj (h' x - h x))
      (Poisson.smooth_map conjCLE.toContinuousLinearMap sH) _ fun e z hz => ?_)
    have := dbar_conj ((sH.at e hz).differentiableAt (by simp))
    refine Eq.trans ?_ this.symm
    have g := ea e z hz
    rw [dz, D e z hz]; congr 1
    simp only [dz, _root_.sub_apply] at g ⊢
    change w₁.1 e z - w₁'.1 e z = _
    linear_combination g
  · refine sub_eq_zero.1 (vanish sH _ fun e z hz => ?_)
    have g := eb e z hz
    rw [dbar, D e z hz]
    simp only [dbar, _root_.sub_apply] at g ⊢
    change conj (w₂.1 e z - w₂'.1 e z) = _
    rw [map_sub]; linear_combination g
end

/-- `geo.riemann-roch.dbar.proof`. On a compact Riemann surface (a) the space of holomorphic forms
has a finite dimension; (b) for a form `η` of type `(0,1)` the equation `∂̄h = η` has a smooth
solution if and only if `∫ η ∧ ω = 0` for all holomorphic forms `ω`; (c) every closed smooth form
of degree one is `ω₁ + ω̄₂ + dh`, and `ω₁` and `ω₂` are determined. -/
theorem dbar_equation {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (c : Cutoff X) :
    FiniteDimensional ℂ (Ω X) ∧
    (∀ η : Form1 X, (∀ e : Chart X, ∀ z ∈ e.1.target, η.a e z = 0) →
      ((∃ h : X → ℂ, Smooth h ∧ ∀ e : Chart X, ∀ z ∈ e.1.target,
          dbar (h ∘ e.1.symm) z = η.b e z) ↔
        ∀ w : Ω X, c.integral (η.wedge (form w)) = 0)) ∧
    ∀ ψ : Form1 X, (∀ e : Chart X, ∀ z ∈ e.1.target, ψ.d.den e z = 0) →
      ∃! p : Ω X × Ω X, ∃ h : X → ℂ, Smooth h ∧ ∀ e : Chart X, ∀ z ∈ e.1.target,
        ψ.a e z = p.1.1 e z + dz (h ∘ e.1.symm) z ∧
        ψ.b e z = conj (p.2.1 e z) + dbar (h ∘ e.1.symm) z := by
  refine ⟨finite_dim, fun η _ => ⟨?_, sufficient c η⟩, fun ψ cl => ?_⟩
  · rintro ⟨h, hh, e⟩ w
    have := int_lin c (ρ := η.wedge (form w)) (ρ₁ := (Form1.diff h hh).wedge (form w))
      (ρ₂ := (Form1.diff h hh).wedge (form w)) 1 0 fun e' z hz => by
        simp only [Form1.wedge, form, Form1.diff, e e' z hz]; simp
    rw [this, necessary]; simp
  · obtain ⟨w₁, w₂, h, hh, e⟩ := hodge ψ cl
    refine ⟨(w₁, w₂), ⟨h, hh, e⟩, ?_⟩
    rintro ⟨w₁', w₂'⟩ ⟨h', hh', e'⟩
    obtain ⟨p, q⟩ := hodge_unique hh' hh (fun k z hz => (e' k z hz).1.symm.trans (e k z hz).1)
      fun k z hz => (e' k z hz).2.symm.trans (e k z hz).2
    exact Prod.ext p q

end Arche.Lessons.GeoRiemannRoch.Dbar
