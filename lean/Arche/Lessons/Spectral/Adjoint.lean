import Mathlib

noncomputable section
open Module Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Arche.Lessons.Spectral.Adjoint

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

variable [FiniteDimensional K E] (T : E →ₗ[K] E)

private lemma pointwise (w : E) : ∃! y, ∀ v, ⟪w,T v⟫_K = ⟪y,v⟫_K := by
  let f := (innerₛₗ K w).comp T
  -- Apply the cited representation theorem to this functional.
  let b := stdOrthonormalBasis K E
  let y := ∑ i, conj (f (b i)) • b i
  have agree : f = innerₛₗ K y := by
    apply b.toBasis.ext
    intro i
    rw [b.coe_toBasis]
    change f (b i) = ⟪y,b i⟫_K
    rw [← inner_conj_symm, show ⟪b i,y⟫_K = conj (f (b i)) from
      b.orthonormal.inner_right_fintype (fun j => conj (f (b j))) i, starRingEnd_self_apply]
  have hy (v) : ⟪w,T v⟫_K = ⟪y,v⟫_K := DFunLike.congr_fun agree v
  refine ⟨y, hy, fun z hz => ?_⟩
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := K)).mp
  rw [inner_sub_left, ← hz, ← hy, sub_self]

def adj : E →ₗ[K] E where
  toFun w := (pointwise T w).choose
  map_add' x y := by
    symm
    apply (pointwise T (x+y)).choose_spec.2
    intro v
    rw [inner_add_left, inner_add_left, (pointwise T x).choose_spec.1,
      (pointwise T y).choose_spec.1]
  map_smul' c x := by
    symm
    apply (pointwise T (c • x)).choose_spec.2
    intro v
    rw [RingHom.id_apply, inner_smul_left, inner_smul_left, (pointwise T x).choose_spec.1]

lemma pairing (w v : E) : ⟪w,T v⟫_K = ⟪adj T w,v⟫_K :=
  (pointwise T w).choose_spec.1 v

lemma reversePair (w v : E) : ⟪w,adj T v⟫_K = ⟪T w,v⟫_K := by
  rw [← inner_conj_symm, ← pairing, inner_conj_symm]

/-- lin.spectral.adjoint.proof -/
theorem adjointLaws {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ g : E → E, (∀ w v, ⟪w,T v⟫_K = ⟪g w,v⟫_K) ↔ g = ⇑(adj T)) ∧
    (∀ b : OrthonormalBasis ι K E, LinearMap.toMatrix b.toBasis b.toBasis (adj T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T).conjTranspose) ∧
    adj (adj T) = T ∧ ∀ S : E →ₗ[K] E, adj (S.comp T) = (adj T).comp (adj S) := by
  refine ⟨fun g => ⟨fun h => funext fun w => (pointwise T w).choose_spec.2 _ (h w),
    fun h => h.symm ▸ pairing T⟩, ?_, ?_, ?_⟩
  · intro b
    ext i j
    simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, b.coe_toBasis, reversePair, ← starRingEnd_apply, inner_conj_symm]
  · exact LinearMap.ext fun w => ((pointwise (adj T) w).choose_spec.2 _ (reversePair T w)).symm
  · intro S
    apply LinearMap.ext
    intro w
    symm
    apply (pointwise (S.comp T) w).choose_spec.2
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pairing S, pairing T]

private lemma kernel : LinearMap.ker (adj T) = (LinearMap.range T)ᗮ := by
  ext w
  rw [LinearMap.mem_ker, mem_orthogonal']
  constructor
  · rintro h _ ⟨v,rfl⟩
    rw [pairing, h, inner_zero_left]
  · intro h
    apply (inner_self_eq_zero (𝕜 := K)).mp
    rw [← pairing]
    exact h _ ⟨_,rfl⟩

/-- lin.spectral.kernel-image.proof -/
theorem kernelImage :
    LinearMap.ker (adj T) = (LinearMap.range T)ᗮ ∧
    LinearMap.range (adj T) = (LinearMap.ker T)ᗮ ∧
    IsCompl (LinearMap.range T) (LinearMap.ker (adj T)) ∧
    finrank K (LinearMap.range T) = finrank K (LinearMap.range (adj T)) ∧
    LinearMap.range T = (LinearMap.ker (adj T))ᗮ ∧
    ∀ b, (∃ v, T v = b) ↔ ∀ w, adj T w = 0 → ⟪w,b⟫_K = 0 := by
  have h := kernel (adj T)
  rw [(adjointLaws (ι := Unit) T).2.2.1] at h
  have hi : LinearMap.range T = (LinearMap.ker (adj T))ᗮ := by
    rw [kernel, orthogonal_orthogonal]
  refine ⟨kernel T, by rw [h, orthogonal_orthogonal], ?_, ?_, hi, ?_⟩
  · rw [kernel]
    exact (LinearMap.range T).isCompl_orthogonal
  · apply Nat.add_right_cancel (m := finrank K (LinearMap.ker (adj T)))
    rw [(adj T).finrank_range_add_finrank_ker, kernel, finrank_add_finrank_orthogonal]
  · intro b
    change b ∈ LinearMap.range T ↔ _
    rw [hi]
    exact mem_orthogonal _ _

omit [FiniteDimensional K E] in
lemma zeroSymmetric (S : E →ₗ[K] E) (hs : S.IsSymmetric)
    (hz : ∀ v, ⟪v,S v⟫_K = 0) : S = 0 := by
  have cross (v w : E) : ⟪w,S v⟫_K + ⟪S v,w⟫_K = 0 := by
    have h := hz (v+w)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hz, hz,
      zero_add, add_zero, ← hs v w, add_comm] at h
    exact h
  apply LinearMap.ext
  intro v
  have h := cross v (S v)
  rw [← two_mul, mul_eq_zero] at h
  exact inner_self_eq_zero.mp (h.resolve_left two_ne_zero)

/-- lin.spectral.normal-criterion.proof -/
theorem normalCriterion : (adj T).comp T = T.comp (adj T) ↔ ∀ v, ‖T v‖ = ‖adj T v‖ := by
  let S := (adj T).comp T - T.comp (adj T)
  have form (v : E) : ⟪v,S v⟫_K = ⟪T v,T v⟫_K - ⟪adj T v,adj T v⟫_K := by
    simp only [S, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right]
    rw [reversePair, pairing T v (adj T v)]
  constructor
  · intro hn v
    have h := form v
    rw [show S = 0 from sub_eq_zero.mpr hn, LinearMap.zero_apply, inner_zero_right] at h
    have hh := congrArg RCLike.re (sub_eq_zero.mp h.symm)
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hh
    nlinarith [norm_nonneg (T v), norm_nonneg (adj T v)]
  · intro hn
    have hs : S.IsSymmetric := by
      intro x y
      simp only [S, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left, inner_sub_right]
      rw [← pairing T (T x), ← reversePair T (adj T x), reversePair T x, pairing T x]
    apply sub_eq_zero.mp
    apply zeroSymmetric S hs
    intro v
    rw [form, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn, sub_self]

open Matrix Complex

private def J (F : Type) [Ring F] : Matrix (Fin 2) (Fin 2) F := !![0,-1;1,0]

/-- lin.spectral.false-zero-form.witness, including the two fields and the complex converse. -/
theorem rotation :
    (∀ v, (J ℝ *ᵥ v) ⬝ᵥ v = 0) ∧ J ℝ ≠ 0 ∧ (J ℝ)ᴴ = -J ℝ ∧
    J ℂ *ᵥ ![1,I] = (-I) • ![1,I] ∧
    (J ℂ *ᵥ ![1,I]) ⬝ᵥ star ![1,I] = -2*I ∧ (-2*I : ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩
  · intro v
    simp [J, dotProduct, mulVec, Fin.sum_univ_two, mul_comm]
  · intro h
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) h
    simp [J] at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  · funext i
    fin_cases i <;> simp [J, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [J, mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- lin.spectral.false-zero-form.witness, vanishing on complex vectors forces zero. -/
theorem complexZero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →ₗ[ℂ] V) (h : ∀ x, ⟪x,A x⟫_ℂ = 0) : A = 0 := by
  have c (x y) : ⟪x,A y⟫_ℂ + ⟪y,A x⟫_ℂ = 0 := by
    simpa only [map_add, inner_add_left, inner_add_right, h, zero_add, add_zero] using h (y+x)
  apply LinearMap.ext
  intro x
  have d := c x (I • A x)
  rw [map_smul, inner_smul_right, inner_smul_left, conj_I] at d
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  apply mul_left_cancel₀ (show (2*I : ℂ) ≠ 0 by simp)
  linear_combination I * c x (A x) - d
