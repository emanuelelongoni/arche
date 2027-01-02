import Arche.Lessons.Next.C4Numeric.FewEigenvalues

/-!
Conjugate gradients for `A = I + c v vᵀ` (`x.lin.numeric.rank-one`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.RankOne

open Module Matrix Arche.Lessons.Optimisation.Conjugate
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {c : ℝ}

/-- The matrix `I + c v vᵀ`. -/
def mat (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + c • vecMulVec v.ofLp v.ofLp

/-- The linear map of this matrix. -/
def T (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) : Module.End ℝ (EuclideanSpace ℝ (Fin n)) :=
  toEuclideanLin (mat v c)

/-- `A x = x + c ⟨v, x⟩ v`. -/
lemma act (x : EuclideanSpace ℝ (Fin n)) : T v c x = x + (c * ⟪v, x⟫) • v := by
  have h : v.ofLp ⬝ᵥ x.ofLp = ⟪v, x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  ext i
  change (mat v c *ᵥ x.ofLp) i = x i + (c * ⟪v, x⟫) * v i
  rw [mat, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, h]
  simp
  ring

/-- Step 1: `A v = (1 + c |v|²) v`. -/
lemma act_v : T v c v = (1 + c * ‖v‖ ^ 2) • v := by
  rw [act, real_inner_self_eq_norm_sq, add_smul, one_smul]

/-- Step 1: `A w = w` if `w` is perpendicular to `v`. -/
lemma act_perp {w : EuclideanSpace ℝ (Fin n)} (h : ⟪v, w⟫ = 0) : T v c w = w := by
  rw [act, h, mul_zero, zero_smul, add_zero]

/-- Each vector is the sum of a multiple of `v` and a vector perpendicular to `v`. -/
lemma parts (hv : v ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (s : ℝ) (w : EuclideanSpace ℝ (Fin n)), ⟪v, w⟫ = 0 ∧ x = s • v + w := by
  have : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  refine ⟨⟪v, x⟫ / ‖v‖ ^ 2, x - (⟪v, x⟫ / ‖v‖ ^ 2) • v, ?_, by abel⟩
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this,
    sub_self]

/-- Step 1: the eigenvectors, with `0`, for a number `t`. -/
lemma eigen (hv : v ≠ 0) (hc : 0 < c) {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : T v c x = t • x) :
    x = 0 ∨ (t = 1 + c * ‖v‖ ^ 2 ∧ x ∈ Submodule.span ℝ {v}) ∨ (t = 1 ∧ ⟪v, x⟫ = 0) := by
  have big : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)
  obtain ⟨s, w, hw, rfl⟩ := parts hv x
  rw [map_add, map_smul, act_v, act_perp hw] at h
  -- compare the parts
  have hs : s * (1 + c * ‖v‖ ^ 2 - t) = 0 := by
    have e := congrArg (fun y => ⟪v, y⟫) h
    simp only [inner_add_right, real_inner_smul_right, hw, real_inner_self_eq_norm_sq] at e
    refine (mul_eq_zero.mp (?_ : ‖v‖ ^ 2 * (s * (1 + c * ‖v‖ ^ 2 - t)) = 0)).resolve_left
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
    linear_combination e
  have hw' : (1 - t) • w = 0 := by
    have e : s • (1 + c * ‖v‖ ^ 2) • v = t • s • v := by
      rw [smul_smul, smul_smul]; congr 1; linear_combination hs
    rw [e, smul_add] at h
    rw [sub_smul, one_smul]
    exact sub_eq_zero.mpr (add_left_cancel h)
  rcases mul_eq_zero.mp hs with rfl | ht
  · rcases smul_eq_zero.mp hw' with ht | rfl
    · right; right; exact ⟨by linarith, by simpa using hw⟩
    · left; simp
  · rcases smul_eq_zero.mp hw' with ht' | rfl
    · exfalso; linarith
    · right; left
      exact ⟨by linarith, by simpa using Submodule.smul_mem _ s (Submodule.mem_span_singleton_self v)⟩

/-- Part (a): the two eigenvalues, with their eigenspaces and the dimensions of these. -/
theorem partA (hn : 2 ≤ n) (hv : v ≠ 0) (hc : 0 < c) :
    (∀ t, (T v c).HasEigenvalue t ↔ t = 1 + c * ‖v‖ ^ 2 ∨ t = 1) ∧
    (T v c).eigenspace (1 + c * ‖v‖ ^ 2) = Submodule.span ℝ {v} ∧
    (T v c).eigenspace 1 = (Submodule.span ℝ {v})ᗮ ∧
    finrank ℝ ((T v c).eigenspace (1 + c * ‖v‖ ^ 2)) = 1 ∧
    finrank ℝ ((T v c).eigenspace 1) = n - 1 := by
  have big : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)
  have e1 : (T v c).eigenspace (1 + c * ‖v‖ ^ 2) = Submodule.span ℝ {v} := by
    ext x
    rw [End.mem_eigenspace_iff]
    constructor
    · intro h
      rcases eigen hv hc h with rfl | ⟨-, h⟩ | ⟨h, -⟩
      · exact Submodule.zero_mem _
      · exact h
      · linarith
    · intro h
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp h
      rw [map_smul, act_v, smul_comm]
  have e2 : (T v c).eigenspace 1 = (Submodule.span ℝ {v})ᗮ := by
    ext x
    rw [End.mem_eigenspace_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
    constructor
    · intro h
      rcases eigen hv hc h with rfl | ⟨h, -⟩ | ⟨-, h⟩
      · simp
      · linarith
      · exact h
    · intro h
      rw [act_perp h, one_smul]
  have d1 : finrank ℝ ((T v c).eigenspace (1 + c * ‖v‖ ^ 2)) = 1 := by
    rw [e1]; exact finrank_span_singleton hv
  have d2 : finrank ℝ ((T v c).eigenspace 1) = n - 1 := by
    have h := (Submodule.span ℝ {v}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
    rw [e2]; omega
  have has (t : ℝ) (h : 0 < finrank ℝ ((T v c).eigenspace t)) : (T v c).HasEigenvalue t := by
    rw [End.hasEigenvalue_iff]
    intro z
    rw [z, finrank_bot] at h
    exact h.false
  refine ⟨fun t => ⟨fun h => ?_, ?_⟩, e1, e2, d1, d2⟩
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    rcases eigen hv hc (End.mem_eigenspace_iff.mp hx.1) with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hx.2
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact has _ (by omega)
    · exact has _ (by omega)

lemma symmetric : (T v c).IsSymmetric := by
  intro x y
  rw [act, act, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x v]
  ring

/-- Part (b). -/
theorem partB (hn : 2 ≤ n) (hv : v ≠ 0) (hc : 0 < c) :
    (∀ a b x r p, T v c a = b → Run (T v c) b x r p →
      (∃ k ≤ 2, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a) ∧
      ((∃ k ≤ 1, (∀ i < k, r i ≠ 0) ∧ x k = a) ↔ b ∈ Submodule.span ℝ {v} ∨ ⟪v, b⟫ = 0)) ∧
    ∃ b, b ∉ Submodule.span ℝ {v} ∧ ⟪v, b⟫ ≠ 0 := by
  have big : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)
  obtain ⟨ev, -, e2, -, d2⟩ := partA hn hv hc
  have pos : ∀ t, (T v c).HasEigenvalue t → 0 < t := fun t ht => by
    rcases (ev t).mp ht with rfl | rfl <;> linarith
  constructor
  · intro a b x r p sol run
    obtain ⟨x0, r0, p0⟩ := run.init
    constructor
    · obtain ⟨k, hk, h⟩ := (FewEigenvalues.fewEigenvalues symmetric pos sol).2 x r p run
      refine ⟨k, hk.trans ?_, h⟩
      have sub : FewEigenvalues.eigs (T v c) ⊆ {1 + c * ‖v‖ ^ 2, 1} := fun t ht => by
        simpa using (ev t).mp (FewEigenvalues.mem_eigs.mp ht)
      exact (Finset.card_le_card sub).trans Finset.card_le_two
    · by_cases hb : b = 0
      · -- the start is the solution
        have a0 : a = 0 := by
          by_contra ne
          have h : T v c a = (0 : ℝ) • a := by rw [sol, hb, zero_smul]
          exact (pos 0 (End.hasEigenvalue_of_hasEigenvector
            ⟨End.mem_eigenspace_iff.mpr h, ne⟩)).false
        exact ⟨fun _ => Or.inl (by rw [hb]; exact Submodule.zero_mem _),
          fun _ => ⟨0, by omega, by simp, by rw [x0, a0]⟩⟩
      obtain ⟨x1, -, -⟩ := run.next 0 (by rwa [r0])
      rw [x0, r0, p0, zero_add, zero_add] at x1
      set α := ‖b‖ ^ 2 / ⟪b, T v c b⟫ with hα
      constructor
      · rintro ⟨k, hk, -, h⟩
        -- `α₀ A b = b`, so `b` is an eigenvector
        have key : α • T v c b = b := by
          interval_cases k
          · rw [x0] at h
            exact absurd (by rw [← sol, ← h, map_zero]) hb
          · rw [← map_smul, ← x1, h, sol]
        have α0 : α ≠ 0 := by
          intro z
          rw [z, zero_smul] at key
          exact hb key.symm
        have eig : T v c b = α⁻¹ • b := by
          nth_rewrite 2 [← key]
          rw [inv_smul_smul₀ α0]
        rcases eigen hv hc eig with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd h hb
        · exact Or.inl h
        · exact Or.inr h
      · intro h
        have eig : ∃ t : ℝ, 0 < t ∧ T v c b = t • b := by
          rcases h with h | h
          · obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp h
            exact ⟨1 + c * ‖v‖ ^ 2, by linarith, by rw [map_smul, act_v, smul_comm]⟩
          · exact ⟨1, one_pos, by rw [act_perp h, one_smul]⟩
        obtain ⟨t, tp, ht⟩ := eig
        have nb : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
        have key : T v c (α • b) = b := by
          rw [map_smul, hα, ht, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
          have : ‖b‖ ^ 2 / (t * ‖b‖ ^ 2) * t = 1 := by field_simp
          rw [this, one_smul]
        refine ⟨1, le_rfl, fun i hi => by rwa [Nat.lt_one_iff.mp hi, r0], ?_⟩
        rw [x1]
        by_contra ne
        have h : T v c (α • b - a) = (0 : ℝ) • (α • b - a) := by
          rw [map_sub, key, sol, sub_self, zero_smul]
        exact (pos 0 (End.hasEigenvalue_of_hasEigenvector
          ⟨End.mem_eigenspace_iff.mpr h, sub_ne_zero.mpr ne⟩)).false
  · -- `v + w` with `w ≠ 0` perpendicular to `v`
    have : Nontrivial ((T v c).eigenspace 1) := (finrank_pos_iff (R := ℝ)).mp (by omega)
    obtain ⟨⟨w, hw⟩, nz⟩ := exists_ne (0 : (T v c).eigenspace 1)
    have w0 : w ≠ 0 := fun h => nz (Subtype.ext h)
    rw [e2, Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
    refine ⟨v + w, fun h => ?_, ?_⟩
    · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
      have e := congrArg (fun y => ⟪y, w⟫) hs
      simp only [real_inner_smul_left, inner_add_left, hw, mul_zero, zero_add] at e
      exact w0 (inner_self_eq_zero.mp e.symm)
    · rw [inner_add_right, hw, add_zero, real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)

/-- Part (c): `I - c / (1 + c |v|²) v vᵀ` divides `v` by `1 + c |v|²` and keeps the vectors
perpendicular to `v`, so it is the inverse. -/
theorem partC (hv : v ≠ 0) (hc : 0 < c) :
    IsUnit (mat v c).det ∧
    (mat v c)⁻¹ = 1 - (c / (1 + c * ‖v‖ ^ 2)) • vecMulVec v.ofLp v.ofLp := by
  have big : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)
  have ne : 1 + c * ‖v‖ ^ 2 ≠ 0 := by linarith
  set d := -(c / (1 + c * ‖v‖ ^ 2)) with hd
  have form : 1 - (c / (1 + c * ‖v‖ ^ 2)) • vecMulVec v.ofLp v.ofLp = mat v d := by
    rw [mat, hd, neg_smul, sub_eq_add_neg]
  have dv : T v d v = (1 + c * ‖v‖ ^ 2)⁻¹ • v := by
    rw [act_v]
    congr 1
    rw [hd]; field_simp; ring
  have comp (x : EuclideanSpace ℝ (Fin n)) : T v c (T v d x) = x := by
    obtain ⟨s, w, hw, rfl⟩ := parts hv x
    rw [map_add, map_smul, dv, act_perp hw, map_add, map_smul, map_smul, act_v, act_perp hw,
      inv_smul_smul₀ ne]
  have prod : mat v c * mat v d = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [one_mulVec, ← mulVec_mulVec]
    exact congrArg WithLp.ofLp (comp (WithLp.toLp 2 x))
  exact ⟨isUnit_det_of_right_inverse prod, by rw [form]; exact inv_eq_right_inv prod⟩

/-- `x.lin.numeric.rank-one.solution`, all parts, for `A = I + c v vᵀ`. -/
theorem solution (hn : 2 ≤ n) (hv : v ≠ 0) (hc : 0 < c) :
    ((∀ t, (T v c).HasEigenvalue t ↔ t = 1 + c * ‖v‖ ^ 2 ∨ t = 1) ∧
      (T v c).eigenspace (1 + c * ‖v‖ ^ 2) = Submodule.span ℝ {v} ∧
      (T v c).eigenspace 1 = (Submodule.span ℝ {v})ᗮ ∧
      finrank ℝ ((T v c).eigenspace (1 + c * ‖v‖ ^ 2)) = 1 ∧
      finrank ℝ ((T v c).eigenspace 1) = n - 1) ∧
    ((∀ a b x r p, T v c a = b → Run (T v c) b x r p →
      (∃ k ≤ 2, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a) ∧
      ((∃ k ≤ 1, (∀ i < k, r i ≠ 0) ∧ x k = a) ↔ b ∈ Submodule.span ℝ {v} ∨ ⟪v, b⟫ = 0)) ∧
      ∃ b, b ∉ Submodule.span ℝ {v} ∧ ⟪v, b⟫ ≠ 0) ∧
    IsUnit (mat v c).det ∧
    (mat v c)⁻¹ = 1 - (c / (1 + c * ‖v‖ ^ 2)) • vecMulVec v.ofLp v.ofLp :=
  ⟨partA hn hv hc, partB hn hv hc, partC hv hc⟩

end

end Arche.Lessons.Next.C4Numeric.RankOne
