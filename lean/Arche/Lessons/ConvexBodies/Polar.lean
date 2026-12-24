import Arche.Lessons.Convex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Set Metric
open scoped RealInnerProductSpace Pointwise
namespace Arche.Lessons.ConvexBodies.Polar

/-- The space `ℝⁿ` with the Euclidean length. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {K L : Set (V n)}

/-- geo.convex-bodies.polar. The polar set of a set in `ℝⁿ`. -/
def polar (K : Set (V n)) : Set (V n) := {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}

/-- The half-space of a vector `y`. -/
def half (y : V n) : Set (V n) := {x | ⟪x, y⟫ ≤ 1}

lemma mem_polar_iff (y : V n) : y ∈ polar K ↔ K ⊆ half y := Iff.rfl

lemma half_closed (y : V n) : IsClosed (half y) :=
  isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma half_convex (y : V n) : Convex ℝ (half y) := by
  intro a ha b hb s t hs ht hst
  change ⟪a, y⟫ ≤ 1 at ha
  change ⟪b, y⟫ ≤ 1 at hb
  change ⟪s • a + t • b, y⟫ ≤ 1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

lemma zero_mem_half (y : V n) : (0 : V n) ∈ half y := by simp [half]

/-! The remark after the definition: the nonzero elements of the polar set are the closed
half-spaces that contain `K` and have `0` in their interior. -/

lemma zero_interior_half (y : V n) : (0 : V n) ∈ interior (half y) := by
  apply interior_maximal (s := half y) (t := {x | ⟪x, y⟫ < 1})
    (fun x (hx : ⟪x, y⟫ < 1) => hx.le)
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  simp

lemma every_half {u : V n} {c : ℝ} (hu : u ≠ 0)
    (h0 : (0 : V n) ∈ interior {x : V n | ⟪x, u⟫ ≤ c}) :
    ∃ y : V n, y ≠ 0 ∧ {x : V n | ⟪x, u⟫ ≤ c} = half y := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hun := norm_pos_iff.mpr hu
  have hm : (δ / (2 * ‖u‖)) • u ∈ ball (0 : V n) δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith
  have h := hb hm
  change ⟪(δ / (2 * ‖u‖)) • u, u⟫ ≤ c at h
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hc : 0 < c := lt_of_lt_of_le (by positivity) h
  refine ⟨c⁻¹ • u, smul_ne_zero (inv_ne_zero hc.ne') hu, ?_⟩
  ext x
  change ⟪x, u⟫ ≤ c ↔ ⟪x, c⁻¹ • u⟫ ≤ 1
  rw [real_inner_smul_right, inv_mul_le_one₀ hc]

/-! Step 1. -/

lemma polar_eq_inter : polar K = ⋂ x ∈ K, half x := by
  ext y
  simp only [polar, half, mem_ofPred_eq, mem_iInter]
  exact forall₂_congr fun x _ => by rw [real_inner_comm]

lemma polar_closed : IsClosed (polar K) := by
  rw [polar_eq_inter]
  exact isClosed_biInter fun x _ => half_closed x

lemma polar_convex : Convex ℝ (polar K) := by
  rw [polar_eq_inter]
  exact convex_iInter₂ fun x _ => half_convex x

lemma zero_mem_polar : (0 : V n) ∈ polar K := by
  rw [polar_eq_inter]
  exact mem_iInter₂.mpr fun x _ => zero_mem_half x

lemma polar_anti (h : K ⊆ L) : polar L ⊆ polar K := fun _ hy x hx => hy x (h hx)

/-- The action of a matrix on column vectors. -/
noncomputable def act (T : Matrix (Fin n) (Fin n) ℝ) : V n →ₗ[ℝ] V n := T.toEuclideanLin

lemma act_apply (T : Matrix (Fin n) (Fin n) ℝ) (x : V n) (i : Fin n) :
    act T x i = ∑ j, T i j * x j := rfl

lemma act_act (S T : Matrix (Fin n) (Fin n) ℝ) (x : V n) : act S (act T x) = act (S * T) x := by
  ext i
  simp only [act_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma act_one (x : V n) : act 1 x = x := by
  ext i
  simp [act_apply, Matrix.one_apply]

/-- `(Tx) · y = x · Tᵀy`. -/
lemma transpose_rule (T : Matrix (Fin n) (Fin n) ℝ) (x y : V n) :
    ⟪act T x, y⟫ = ⟪x, act T.transpose y⟫ := by
  simp only [PiLp.inner_apply, act_apply, Matrix.transpose_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma polar_act (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T) (K : Set (V n)) :
    polar (act T '' K) = act (T.transpose)⁻¹ '' polar K := by
  have hd : IsUnit T.transpose.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det T).mp hT
  have key (y : V n) : y ∈ polar (act T '' K) ↔ act T.transpose y ∈ polar K := by
    simp only [polar, mem_ofPred_eq, forall_mem_image, transpose_rule]
  ext y
  rw [key]
  constructor
  · intro h
    exact ⟨_, h, by rw [act_act, Matrix.nonsing_inv_mul _ hd, act_one]⟩
  · rintro ⟨z, hz, rfl⟩
    rwa [act_act, Matrix.mul_nonsing_inv _ hd, act_one]

lemma polar_ball : polar (closedBall (0 : V n) 1) = closedBall 0 1 := by
  ext y
  rw [mem_closedBall_zero_iff]
  constructor
  · intro h
    by_contra! hy
    have hy0 : 0 < ‖y‖ := zero_lt_one.trans hy
    have h1 := h (‖y‖⁻¹ • y) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'])
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hy0.ne'] at h1
    linarith
  · intro hy x hx
    rw [mem_closedBall_zero_iff] at hx
    exact (real_inner_le_norm x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])

/-! Step 2. -/

lemma subset_bipolar : K ⊆ polar (polar K) := by
  intro x hx y hy
  rw [real_inner_comm]
  exact hy x hx

lemma bipolar_closed_convex (hc : IsClosed K) (cv : Convex ℝ K) (h0 : (0 : V n) ∈ K) :
    polar (polar K) = K := by
  refine Subset.antisymm (fun z hz => ?_) subset_bipolar
  by_contra hzK
  obtain ⟨u, _, c, h⟩ := (Convex.Separation.separation hc ⟨0, h0⟩ cv z).1 hzK
  have hc0 : 0 < c := by simpa using (h 0 h0).1
  have hy : c⁻¹ • u ∈ polar K := by
    intro x hx
    rw [real_inner_smul_right, real_inner_comm, inv_mul_le_one₀ hc0]
    exact (h x hx).1.le
  have h1 := hz _ hy
  rw [real_inner_smul_left, inv_mul_le_one₀ hc0] at h1
  exact absurd (h 0 h0).2 (not_lt.mpr h1)

lemma bipolar_least (K : Set (V n)) :
    IsLeast {C : Set (V n) | IsClosed C ∧ Convex ℝ C ∧ K ⊆ C ∧ (0 : V n) ∈ C}
      (polar (polar K)) := by
  set F := {C : Set (V n) | IsClosed C ∧ Convex ℝ C ∧ K ⊆ C ∧ (0 : V n) ∈ C} with hF
  have hC : ⋂₀ F ∈ F := ⟨isClosed_sInter fun C h => h.1, convex_sInter fun C h => h.2.1,
    subset_sInter fun C h => h.2.2.1, mem_sInter.mpr fun C h => h.2.2.2⟩
  have h1 : polar K ⊆ polar (⋂₀ F) := by
    intro y hy
    exact sInter_subset_of_mem (show half y ∈ F from
      ⟨half_closed y, half_convex y, hy, zero_mem_half y⟩)
  have h2 : polar (⋂₀ F) ⊆ polar K := polar_anti hC.2.2.1
  have e : polar (polar K) = ⋂₀ F := by
    rw [Subset.antisymm h1 h2, bipolar_closed_convex hC.1 hC.2.1 hC.2.2.2]
  rw [e]
  exact ⟨hC, fun C h => sInter_subset_of_mem h⟩

/-! Step 3. -/

lemma act_scalar (r : ℝ) (x : V n) : act (r • 1) x = r • x := by
  ext i
  simp [act_apply, Matrix.one_apply]

/-- `(rB)° = (1/r)B`, from the matrix rule for `r` times the unit matrix. -/
lemma polar_closedBall {r : ℝ} (hr : 0 < r) :
    polar (closedBall (0 : V n) r) = closedBall 0 r⁻¹ := by
  have scale {s : ℝ} (hs : 0 < s) :
      act (s • 1) '' closedBall (0 : V n) 1 = closedBall 0 s := by
    have : (act (s • 1) : V n → V n) = fun x => s • x := funext (act_scalar s)
    rw [this, image_smul, smul_closedBall _ _ zero_le_one, smul_zero, mul_one,
      Real.norm_of_nonneg hs.le]
  have inv : ((r • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose)⁻¹ = r⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, one_mul,
      mul_inv_cancel₀ hr.ne', one_smul]
  have unit : IsUnit (r • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    IsUnit.of_mul_eq_one (r⁻¹ • 1) (by
      rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hr.ne', one_smul])
  rw [← scale hr, polar_act _ unit, polar_ball, inv, scale (inv_pos.mpr hr)]

lemma compact_case (hc : IsCompact K) (h0 : (0 : V n) ∈ interior K) :
    IsCompact (polar K) ∧ Convex ℝ (polar K) ∧ (0 : V n) ∈ interior (polar K) := by
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R, hR, hKR⟩ := hc.isBounded.subset_closedBall_lt 0 0
  have lower : closedBall (0 : V n) R⁻¹ ⊆ polar K := polar_closedBall hR ▸ polar_anti hKR
  have upper : polar K ⊆ closedBall (0 : V n) r⁻¹ := polar_closedBall hr ▸ polar_anti hrK
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset polar_closed upper, polar_convex,
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds _ (inv_pos.mpr hR)) lower)⟩

/-- geo.convex-bodies.polar.proof. The remark on half-spaces and the parts (a), (b), (c). -/
theorem polar_set (n : ℕ) :
    -- the nonzero elements of the polar set are the half-spaces around `0` that contain `K`
    (∀ (K : Set (V n)) (H : Set (V n)),
      (∃ y ∈ polar K, y ≠ 0 ∧ H = {x | ⟪x, y⟫ ≤ 1}) ↔
      ((∃ u : V n, u ≠ 0 ∧ ∃ c : ℝ, H = {x | ⟪x, u⟫ ≤ c}) ∧ K ⊆ H ∧ (0 : V n) ∈ interior H)) ∧
    -- (a)
    ((∀ K : Set (V n), IsClosed (polar K) ∧ Convex ℝ (polar K) ∧ (0 : V n) ∈ polar K) ∧
      (∀ K L : Set (V n), K ⊆ L → polar L ⊆ polar K) ∧
      (∀ (T : Matrix (Fin n) (Fin n) ℝ), IsUnit T → ∀ K : Set (V n),
        polar (T.toEuclideanLin '' K) = (T.transpose)⁻¹.toEuclideanLin '' polar K) ∧
      polar (closedBall (0 : V n) 1) = closedBall 0 1) ∧
    -- (b)
    ((∀ K : Set (V n), IsClosed K → Convex ℝ K → (0 : V n) ∈ K → polar (polar K) = K) ∧
      (∀ K : Set (V n), IsLeast {C : Set (V n) | IsClosed C ∧ Convex ℝ C ∧ K ⊆ C ∧ (0 : V n) ∈ C}
        (polar (polar K)))) ∧
    -- (c)
    (∀ K : Set (V n), IsCompact K → Convex ℝ K → (0 : V n) ∈ interior K →
      IsCompact (polar K) ∧ Convex ℝ (polar K) ∧ (0 : V n) ∈ interior (polar K)) := by
  refine ⟨fun K H => ⟨?_, ?_⟩, ⟨fun K => ⟨polar_closed, polar_convex, zero_mem_polar⟩,
    fun K L => polar_anti, polar_act, polar_ball⟩, ⟨fun K => bipolar_closed_convex, bipolar_least⟩,
    fun K hc _ h0 => compact_case hc h0⟩
  · rintro ⟨y, hy, hy0, rfl⟩
    exact ⟨⟨y, hy0, 1, rfl⟩, hy, zero_interior_half y⟩
  · rintro ⟨⟨u, hu, c, rfl⟩, hK, h0⟩
    obtain ⟨y, hy, e⟩ := every_half hu h0
    exact ⟨y, (mem_polar_iff y).mpr (e ▸ hK), hy, e⟩

end Arche.Lessons.ConvexBodies.Polar
