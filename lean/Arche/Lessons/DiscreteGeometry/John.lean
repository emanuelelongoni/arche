import Arche.Lessons.DiscreteGeometry.JohnFarPoint

/-!
# The largest ellipsoid

The certificate for `geo.discrete.john.proof`. Steps 3 and 4 are in `JohnFarPoint.lean`.
-/

namespace Arche.Lessons.DiscreteGeometry.John

open Metric Set Filter Topology MeasureTheory Arche.Lessons.DiscreteGeometry.JohnFarPoint
open scoped Pointwise

variable {d : ℕ}

/-! ### Step 1: there is a largest one -/

/-- **Step 1.** The pairs `(c, A)` with `c + A B ⊆ K` form a compact set, so `|det A|` has a maximum
on it, which is positive, as `K` contains a small ball. -/
lemma step1 {K : Set (E d)} (hK : IsCompact K) (iK : (interior K).Nonempty) :
    ∃ c A, Inside K c A ∧ LinearMap.det A ≠ 0 ∧
      ∀ c' A', Inside K c' A' → |LinearMap.det A'| ≤ |LinearMap.det A| := by
  let P : Set (E d × (E d →L[ℝ] E d)) := {p | ∀ z : E d, ‖z‖ ≤ 1 → p.1 + p.2 z ∈ K}
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have closed : IsClosed P := by
    have : P = ⋂ z : E d, ⋂ _ : ‖z‖ ≤ 1, {p | p.1 + p.2 z ∈ K} := by ext p; simp [P]
    rw [this]
    refine isClosed_iInter fun z => isClosed_iInter fun _ => hK.isClosed.preimage ?_
    fun_prop
  have bounded : Bornology.IsBounded P := by
    refine isBounded_iff_forall_norm_le.2 ⟨2 * R, ?_⟩
    rintro ⟨c, A⟩ h
    have hc : ‖c‖ ≤ R := by simpa using hR _ (h 0 (by simp))
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hc
    refine max_le (by simp only; linarith) ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have h1 := hR _ (h z hz.le)
    calc ‖A z‖ = ‖(c + A z) - c‖ := by simp
      _ ≤ ‖c + A z‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ 2 * R := by simp only at h1; linarith
  obtain ⟨p, hp⟩ := iK
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have small : Inside K p ((r / 2) • LinearMap.id) := fun z hz => by
    refine interior_subset (hr ?_)
    simp only [mem_ball, dist_eq_norm, LinearMap.smul_apply, LinearMap.id_apply,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos r0)]
    nlinarith
  have have_clm : ∀ {c A}, Inside K c A → (c, LinearMap.toContinuousLinearMap A) ∈ P :=
    fun h z hz => h z hz
  have comp : IsCompact P := Metric.isCompact_of_isClosed_isBounded closed bounded
  obtain ⟨⟨c, A⟩, hA, hmax⟩ := comp.exists_isMaxOn ⟨_, have_clm small⟩
    (f := fun p => |p.2.det|) (by
      exact (continuous_abs.comp (ContinuousLinearMap.continuous_det.comp continuous_snd)).continuousOn)
  have hmax' : ∀ c' A', Inside K c' A' → |LinearMap.det A'| ≤ |LinearMap.det (A : E d →ₗ[ℝ] E d)| :=
    fun c' A' h => hmax (have_clm h)
  refine ⟨c, A, hA, fun h0 => ?_, hmax'⟩
  have h1 := hmax' _ _ small
  rw [h0, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_zero] at h1
  have : 0 < |(r / 2) ^ Module.finrank ℝ (E d)| := abs_pos.2 (by positivity)
  linarith

/-! ### The form `c + S B` with a positive symmetric map `S` -/

/-- The symmetric map with the eigenvalues `l i` on an orthonormal basis. -/
noncomputable def diag (b : OrthonormalBasis (Fin d) ℝ (E d)) (l : Fin d → ℝ) : E d →ₗ[ℝ] E d :=
  b.toBasis.constr ℝ fun i => l i • b i

lemma diag_basis (b : OrthonormalBasis (Fin d) ℝ (E d)) (l : Fin d → ℝ) (i : Fin d) :
    diag b l (b i) = l i • b i := by
  simp [diag]

lemma det_diag (b : OrthonormalBasis (Fin d) ℝ (E d)) (l : Fin d → ℝ) :
    LinearMap.det (diag b l) = ∏ i, l i := by
  rw [← LinearMap.det_toMatrix b.toBasis]
  have : LinearMap.toMatrix b.toBasis b.toBasis (diag b l) = Matrix.diagonal l := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, diag_basis]
    rw [map_smul, ← OrthonormalBasis.coe_toBasis, b.toBasis.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.det_diagonal]

lemma inner_diag (b : OrthonormalBasis (Fin d) ℝ (E d)) (l : Fin d → ℝ) (i : Fin d) (z : E d) :
    inner ℝ (b i) (diag b l z) = l i * inner ℝ (b i) z := by
  have h : diag b l z = ∑ j, inner ℝ (b j) z • l j • b j := by
    conv_lhs => rw [← b.sum_repr z]
    simp [diag_basis, b.repr_apply_apply]
  rw [h, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
    ring
  · intro j _ hj
    rw [real_inner_smul_right, real_inner_smul_right, b.inner_eq_zero hj.symm]; simp
  · simp

lemma adjoint_diag (b : OrthonormalBasis (Fin d) ℝ (E d)) (l : Fin d → ℝ) :
    LinearMap.adjoint (diag b l) = diag b l := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i), inner_diag, inner_diag, real_inner_comm (b i) x]; ring

/-- Ellipsoids are compared by their support functions `h_{AB}(u) = |A* u|`. -/
lemma image_subset {A A' : E d →ₗ[ℝ] E d}
    (h : ∀ u, ‖LinearMap.adjoint A u‖ ≤ ‖LinearMap.adjoint A' u‖) :
    A '' closedBall 0 1 ⊆ A' '' closedBall 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have comp : IsCompact (A' '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image A'.continuous_of_finiteDimensional
  refine mem_of_support ((convex_closedBall 0 1).linear_image A') comp.isClosed
    ⟨A' 0, 0, by simp, rfl⟩ fun u _ => ?_
  set w := LinearMap.adjoint A' u with hw
  refine ⟨A' (‖w‖⁻¹ • w), ⟨_, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  · rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right, ← hw,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have e : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by
      rcases eq_or_ne ‖w‖ 0 with h | h
      · simp [h]
      · field_simp
    rw [e]
    calc _ ≤ ‖z‖ * ‖LinearMap.adjoint A u‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖LinearMap.adjoint A u‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h u

/-- Every ellipsoid `A B` has the form `S B` with a positive symmetric `S`. -/
lemma positive_form {A : E d →ₗ[ℝ] E d} (hA : LinearMap.det A ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ (E d)) (l : Fin d → ℝ), (∀ i, 0 < l i) ∧
      A '' closedBall 0 1 = diag b l '' closedBall 0 1 ∧ ∏ i, l i = |LinearMap.det A| := by
  let T := A ∘ₗ LinearMap.adjoint A
  have sT : T.IsSymmetric := fun x y => by
    simp only [T, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  have hn : Module.finrank ℝ (E d) = d := by simp
  let b := sT.eigenvectorBasis hn
  let μ := sT.eigenvalues hn
  have hb : ∀ i, T (b i) = μ i • b i := fun i => sT.apply_eigenvectorBasis hn i
  have inj : Function.Injective (LinearMap.adjoint A) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨z, rfl⟩ := (LinearMap.equivOfDetNeZero A hA).surjective u
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    change inner ℝ (A z) (A z) = 0
    rw [← LinearMap.adjoint_inner_right]
    change inner ℝ z (LinearMap.adjoint A (A z)) = 0
    rw [show LinearMap.adjoint A (A z) = 0 from hu, inner_zero_right]
  have μ0 : ∀ i, 0 < μ i := by
    intro i
    have h1 : μ i = ‖LinearMap.adjoint A (b i)‖ ^ 2 := by
      have : inner ℝ (b i) (T (b i)) = μ i := by
        rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
      rw [← this, ← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left]; rfl
    rw [h1]
    have : LinearMap.adjoint A (b i) ≠ 0 := fun h => by
      have := inj (h.trans (map_zero _).symm)
      have h2 := b.norm_eq_one i
      rw [this] at h2; simp at h2
    positivity
  have key : ∀ u, ‖LinearMap.adjoint A u‖ = ‖LinearMap.adjoint (diag b fun i => √(μ i)) u‖ := by
    intro u
    rw [adjoint_diag, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left]
    change inner ℝ u (T u) = _
    rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) (diag b _ u), inner_diag, ← sT (b i) u, hb, real_inner_smul_left,
      real_inner_comm (b i) u]
    have := Real.mul_self_sqrt (μ0 i).le
    linear_combination (-(inner ℝ (b i) u) ^ 2) * this
  have eq := Subset.antisymm (image_subset fun u => (key u).le) (image_subset fun u => (key u).ge)
  refine ⟨b, fun i => √(μ i), fun i => Real.sqrt_pos.2 (μ0 i), eq, ?_⟩
  -- both maps give the same volume
  have h := congrArg volume eq
  have v0 : volume (closedBall (0 : E d) 1) ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have vT : volume (closedBall (0 : E d) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_image_linearMap,
    ENNReal.mul_left_inj v0 vT, ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _),
    det_diag, abs_of_nonneg (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)] at h
  exact h.symm

/-! ### Step 2: there is only one -/

/-- `∏ (1 + lᵢ)/2 ≥ ∏ √lᵢ = 1`, with equality only if all `lᵢ = 1`. -/
lemma all_one {l : Fin d → ℝ} (l0 : ∀ i, 0 < l i) (h1 : ∏ i, l i = 1)
    (h : ∏ i, (1 + l i) / 2 ≤ 1) : ∀ i, l i = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have : ∏ i, √(l i) < ∏ i, (1 + l i) / 2 := by
    have sq : ∀ i, √(l i) ^ 2 = l i := fun i => Real.sq_sqrt (l0 i).le
    refine Finset.prod_lt_prod₀ (fun i _ => Real.sqrt_pos.2 (l0 i))
      (fun i _ => by nlinarith [sq i, sq_nonneg (√(l i) - 1)]) ⟨j, Finset.mem_univ _, ?_⟩
    have : √(l j) ≠ 1 := fun h => hj (by rw [← sq j, h, one_pow])
    have := sq_pos_of_ne_zero (sub_ne_zero.2 this)
    nlinarith [sq j]
  rw [← Real.sqrt_prod _ fun i _ => (l0 i).le, h1, Real.sqrt_one] at this
  linarith

/-- **Step 2** after an affine map: if `B` is a largest ellipsoid in `K`, then each other one is
`B`. -/
lemma step2 {K : Set (E d)} (cK : Convex ℝ K) (hK : IsClosed K) (hB : ∀ z : E d, ‖z‖ ≤ 1 → z ∈ K)
    (hmax : ∀ c A, Inside K c A → |LinearMap.det A| ≤ 1) {c : E d} {A : E d →ₗ[ℝ] E d}
    (h : Inside K c A) (h1 : |LinearMap.det A| = 1) :
    c = 0 ∧ A '' closedBall 0 1 = closedBall 0 1 := by
  obtain ⟨b, l, l0, hS, hl⟩ := positive_form (A := A) (fun h0 => by simp [h0] at h1)
  have hS' : Inside K c (diag b l) := by
    intro z hz
    have : diag b l z ∈ A '' closedBall 0 1 := by
      rw [hS]; exact ⟨z, by simpa using hz, rfl⟩
    obtain ⟨w, hw, e⟩ := this
    rw [← e]; exact h w (by simpa using hw)
  -- the mean of the two ellipsoids
  have mean : Inside K ((1 / 2 : ℝ) • c) (diag b fun i => (1 + l i) / 2) := by
    intro z hz
    have e : (1 / 2 : ℝ) • c + diag b (fun i => (1 + l i) / 2) z =
        (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (c + diag b l z) := by
      have : diag b (fun i => (1 + l i) / 2) z = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • diag b l z := by
        refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) b.toBasis fun i => ?_
        rw [OrthonormalBasis.coe_toBasis, inner_diag, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, inner_diag]; ring
      rw [this, smul_add]; abel
    rw [e]
    exact cK (hB z hz) (hS' z hz) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hmax _ _ mean
  rw [det_diag, abs_of_pos (Finset.prod_pos fun i _ => by have := l0 i; positivity)] at h2
  have one := all_one l0 (hl.trans h1) h2
  have hid : diag b l = LinearMap.id := by
    refine b.toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis, diag_basis, one i]; simp
  rw [hid] at hS hS'
  refine ⟨?_, by rw [hS]; simp⟩
  -- two different balls leave room for a longer ellipsoid between them
  by_contra c0
  obtain ⟨e, he, hce⟩ := direction (norm_pos_iff.2 c0)
  set τ := ‖c‖ / 2 with hτ
  have τ0 : 0 < τ := by have := norm_pos_iff.2 c0; positivity
  have big : Inside K (τ • e) (stretch e (1 + τ) 1) := by
    refine stretch_inside cK hK ⟨0, hB 0 (by simp)⟩ he _ _ _ fun u hu => ?_
    obtain ⟨v1, v2⟩ := inner_unit he hu
    set v := inner ℝ e u with hv
    have key : √((1 + τ) ^ 2 * v ^ 2 + 1 ^ 2 * (1 - v ^ 2)) ≤ 1 + τ * |v| := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hv1 : |v| ≤ 1 := abs_le.2 ⟨v1, v2⟩
      have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      rw [hv2]
      nlinarith [mul_nonneg τ0.le (mul_nonneg (abs_nonneg v) (sub_nonneg.2 hv1))]
    have uu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rcases le_total 0 v with h' | h'
    · refine ⟨c + LinearMap.id u, hS' u hu.le, ?_⟩
      rw [LinearMap.id_apply, inner_add_left, uu, hce, real_inner_smul_left, ← hv]
      rw [abs_of_nonneg h'] at key
      have : ‖c‖ = 2 * τ := by rw [hτ]; ring
      rw [this]; linarith
    · refine ⟨u, hB u hu.le, ?_⟩
      rw [abs_of_nonpos h'] at key
      rw [uu]; linarith
  have := hmax _ _ big
  rw [det_stretch he one_ne_zero, one_pow, mul_one, abs_of_pos (by positivity)] at this
  linarith

/-! ### Step 5: the theorem -/

/-- `c + A B` is a largest one among the ellipsoids in `K`, in terms of determinants. -/
def Max (K : Set (E d)) (c : E d) (A : E d ≃ₗ[ℝ] E d) : Prop :=
  Inside K c A ∧ ∀ c' A', Inside K c' A' → |LinearMap.det A'| ≤ |LinearMap.det (A : E d →ₗ[ℝ] E d)|

/-- The body after the affine map that sends `c + A B` to `B`. -/
def pull (K : Set (E d)) (c : E d) (A : E d ≃ₗ[ℝ] E d) : Set (E d) := {z | c + A z ∈ K}

lemma pull_convex {K : Set (E d)} (cK : Convex ℝ K) (c : E d) (A : E d ≃ₗ[ℝ] E d) :
    Convex ℝ (pull K c A) := by
  intro x hx y hy s t hs ht hst
  have := cK hx hy hs ht hst
  change c + A (s • x + t • y) ∈ K
  convert this using 1
  rw [map_add, map_smul, map_smul, smul_add, smul_add]
  calc _ = (s + t) • c + (s • A x + t • A y) := by rw [hst, one_smul]
    _ = _ := by rw [add_smul]; abel

lemma pull_closed {K : Set (E d)} (hK : IsClosed K) (c : E d) (A : E d ≃ₗ[ℝ] E d) :
    IsClosed (pull K c A) :=
  hK.preimage (continuous_const.add (A : E d →ₗ[ℝ] E d).continuous_of_finiteDimensional)

/-- An affine map multiplies all volumes by the same factor, so `B` is largest in `pull K c A`. -/
lemma pull_max {K : Set (E d)} {c : E d} {A : E d ≃ₗ[ℝ] E d} (h : Max K c A) (c' A')
    (h' : Inside (pull K c A) c' A') : |LinearMap.det A'| ≤ 1 := by
  have h1 : Inside K (c + A c') ((A : E d →ₗ[ℝ] E d) ∘ₗ A') := fun z hz => by
    have := h' z hz
    change c + A (c' + A' z) ∈ K at this
    rwa [map_add, ← add_assoc] at this
  have h2 := h.2 _ _ h1
  rw [LinearMap.det_comp, abs_mul] at h2
  have : 0 < |LinearMap.det (A : E d →ₗ[ℝ] E d)| := abs_pos.2 A.isUnit_det'.ne_zero
  exact le_of_mul_le_mul_left (by linarith) this

/-- **Step 2.** There is only one largest ellipsoid. -/
lemma unique {K : Set (E d)} (cK : Convex ℝ K) (hK : IsClosed K) {c c' : E d}
    {A A' : E d ≃ₗ[ℝ] E d} (h : Max K c A) (h' : Max K c' A') :
    c' = c ∧ A' '' closedBall 0 1 = A '' closedBall 0 1 := by
  have h1 : Inside (pull K c A) (A.symm (c' - c)) ((A.symm : E d →ₗ[ℝ] E d) ∘ₗ A') := fun z hz => by
    have := h'.1 z hz
    change c + A (A.symm (c' - c) + A.symm (A' z)) ∈ K
    rw [map_add, A.apply_symm_apply, A.apply_symm_apply]
    convert this using 1; simp only [LinearEquiv.coe_toLinearMap]; abel
  have eq : |LinearMap.det (A' : E d →ₗ[ℝ] E d)| = |LinearMap.det (A : E d →ₗ[ℝ] E d)| :=
    le_antisymm (h.2 _ _ h'.1) (h'.2 _ _ h.1)
  have det1 : |LinearMap.det ((A.symm : E d →ₗ[ℝ] E d) ∘ₗ (A' : E d →ₗ[ℝ] E d))| = 1 := by
    rw [LinearMap.det_comp, abs_mul, eq, ← abs_mul, ← LinearMap.det_comp]
    simp
  obtain ⟨e1, e2⟩ := step2 (pull_convex cK c A) (pull_closed hK c A) (fun z hz => h.1 z hz)
    (pull_max h) h1 det1
  refine ⟨sub_eq_zero.1 (A.symm.map_eq_zero_iff.1 e1), ?_⟩
  calc A' '' closedBall 0 1 =
        A '' (((A.symm : E d →ₗ[ℝ] E d) ∘ₗ (A' : E d →ₗ[ℝ] E d)) '' closedBall 0 1) := by
        rw [image_image]; exact image_congr fun z _ => by simp
    _ = _ := by rw [e2]

/-- An ellipsoid is an image of the closed unit ball under an invertible affine map. -/
def IsEllipsoid (S : Set (E d)) : Prop := ∃ f : E d ≃ᵃ[ℝ] E d, S = f '' closedBall 0 1

/-- `S` is an ellipsoid in `K` of the greatest volume. -/
def Largest (K S : Set (E d)) : Prop :=
  IsEllipsoid S ∧ S ⊆ K ∧ ∀ S', IsEllipsoid S' → S' ⊆ K → volume S' ≤ volume S

lemma isEllipsoid (c : E d) (A : E d ≃ₗ[ℝ] E d) : IsEllipsoid ({c} + A '' closedBall 0 1) :=
  ⟨A.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (E d) c), by
    rw [singleton_add, image_image]; rfl⟩

lemma IsEllipsoid.form {S : Set (E d)} (h : IsEllipsoid S) :
    ∃ (c : E d) (A : E d ≃ₗ[ℝ] E d), S = {c} + A '' closedBall 0 1 := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨f 0, f.linear, ?_⟩
  rw [singleton_add, image_image]
  refine image_congr fun z _ => ?_
  have := f.map_vadd 0 z
  simp only [vadd_eq_add, add_zero] at this
  rw [this, add_comm]

/-- The volume of `c + A B` is proportional to `|det A|`. -/
lemma volume_ellipsoid (c : E d) (A : E d →ₗ[ℝ] E d) :
    volume ({c} + A '' closedBall 0 1) =
      ENNReal.ofReal |LinearMap.det A| * volume (closedBall (0 : E d) 1) := by
  rw [singleton_add, ← Measure.addHaar_image_linearMap]
  simp [image_add_left]

lemma inside_iff {K : Set (E d)} {c : E d} {A : E d →ₗ[ℝ] E d} :
    {c} + A '' closedBall 0 1 ⊆ K ↔ Inside K c A := by
  rw [singleton_add, image_image, image_subset_iff]
  simp [Inside, subset_def]

lemma largest_iff {K : Set (E d)} {c : E d} {A : E d ≃ₗ[ℝ] E d} :
    Largest K ({c} + A '' closedBall 0 1) ↔ Max K c A := by
  have v0 : volume (closedBall (0 : E d) 1) ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have vT : volume (closedBall (0 : E d) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have cmp : ∀ (c c' : E d) (A A' : E d →ₗ[ℝ] E d),
      volume ({c'} + A' '' closedBall 0 1) ≤ volume ({c} + A '' closedBall 0 1) ↔
        |LinearMap.det A'| ≤ |LinearMap.det A| := by
    intro c c' A A'
    rw [volume_ellipsoid, volume_ellipsoid, ENNReal.mul_le_mul_iff_left v0 vT,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨inside_iff.1 h1, fun c' A' h' => ?_⟩
    by_cases h0 : LinearMap.det A' = 0
    · rw [h0, abs_zero]; exact abs_nonneg _
    · have e := h2 _ (isEllipsoid c' (LinearMap.equivOfDetNeZero A' h0)) (inside_iff.2 h')
      exact (cmp c c' A A').1 e
  · rintro ⟨h1, h2⟩
    refine ⟨isEllipsoid c A, inside_iff.2 h1, fun S' hS' hK' => ?_⟩
    obtain ⟨c', A', rfl⟩ := hS'.form
    exact (cmp c c' A A').2 (h2 _ _ (inside_iff.1 hK'))

/-- `geo.discrete.john.proof`. Let `K ⊂ ℝ^d` be compact and convex with interior points. (a) `K`
contains exactly one ellipsoid of the greatest volume. (b) If it is `c + A B`, then
`K ⊆ c + d (A B)`. (c) If moreover `K = -K`, then `c = 0` and `K ⊆ √d (A B)`. -/
theorem john {K : Set (E d)} (hK : IsCompact K) (cK : Convex ℝ K) (iK : (interior K).Nonempty) :
    (∃! S, Largest K S) ∧
    ∀ (c : E d) (A : E d ≃ₗ[ℝ] E d), Largest K ({c} + A '' closedBall 0 1) →
      K ⊆ {c} + (d : ℝ) • (A '' closedBall 0 1) ∧
      (K = -K → c = 0 ∧ K ⊆ √(d : ℝ) • (A '' closedBall 0 1)) := by
  have hc := hK.isClosed
  refine ⟨?_, fun c A hL => ?_⟩
  · obtain ⟨c, A, h1, h0, h2⟩ := step1 hK iK
    refine ⟨{c} + LinearMap.equivOfDetNeZero A h0 '' closedBall 0 1, largest_iff.2 ⟨h1, h2⟩, ?_⟩
    intro S hS
    obtain ⟨c', A', rfl⟩ := hS.1.form
    obtain ⟨e1, e2⟩ := unique cK hc (A := LinearMap.equivOfDetNeZero A h0) ⟨h1, h2⟩
      (largest_iff.1 hS)
    simp only [e1, e2]
  · have h := largest_iff.1 hL
    -- the general form of both inclusions
    have incl : ∀ (r : ℝ), 0 ≤ r → (∀ z ∈ pull K c A, ‖z‖ ≤ r) →
        K ⊆ {c} + r • (A '' closedBall 0 1) := by
      intro r r0 hr x hx
      have hz : A.symm (x - c) ∈ pull K c A := by
        change c + A (A.symm (x - c)) ∈ K
        rw [A.apply_symm_apply]; simpa using hx
      have hz' : A.symm (x - c) ∈ r • closedBall (0 : E d) 1 := by
        rw [smul_closedBall _ _ zero_le_one]; simpa [abs_of_nonneg r0] using hr _ hz
      obtain ⟨w, hw, e⟩ := hz'
      refine ⟨c, rfl, x - c, ⟨A w, ⟨w, hw, rfl⟩, ?_⟩, by simp⟩
      simp only at e ⊢
      rw [← map_smul, e, A.apply_symm_apply]
    have hB : ∀ z : E d, ‖z‖ ≤ 1 → z ∈ pull K c A := fun z hz => h.1 z hz
    refine ⟨incl d (Nat.cast_nonneg d) fun z hz => ?_, fun sK => ?_⟩
    · by_contra hlt
      obtain ⟨c', A', h1, h2⟩ := step3 (pull_convex cK c A) (pull_closed hc c A) hB hz
        (not_le.1 hlt)
      exact absurd (pull_max h _ _ h1) (not_le.2 h2)
    · -- the largest ellipsoid is symmetric, because there is only one
      have neg : Max K (-c) A := by
        refine ⟨fun z hz => ?_, h.2⟩
        have := h.1 (-z) (by simpa using hz)
        rw [sK, Set.mem_neg] at this
        convert this using 1
        simp only [LinearEquiv.coe_toLinearMap, map_neg]; abel
      have c0 : c = 0 := by
        have e := (unique cK hc h neg).1
        have : (2 : ℝ) • c = 0 := by rw [two_smul]; nth_rw 1 [← e]; simp
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      have sP : ∀ z ∈ pull K c A, -z ∈ pull K c A := by
        intro z hz
        change c + A (-z) ∈ K
        rw [sK, Set.mem_neg]
        convert (show c + A z ∈ K from hz) using 1
        rw [c0, map_neg]; simp
      refine ⟨c0, ?_⟩
      have := incl √(d : ℝ) (Real.sqrt_nonneg _) fun z hz => by
        by_contra hlt
        obtain ⟨c', A', h1, h2⟩ := step4 (pull_convex cK c A) (pull_closed hc c A) hB sP hz
          (not_le.1 hlt)
        exact absurd (pull_max h _ _ h1) (not_le.2 h2)
      rwa [c0, singleton_zero, zero_add] at this

end Arche.Lessons.DiscreteGeometry.John
