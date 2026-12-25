import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.TwentyFiveExchanges.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.permutations.sign.twenty-five-exchanges`, stated in the
problem "Turns and mirrors".

The four corners are written `v 0, ..., v 3` in place of `v_1, ..., v_4`.
-/

open Module
open scoped RealInnerProductSpace

/-- Euclidean space of dimension 3. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- `v 0, ..., v 3` are the corners of a regular tetrahedron with centre 0: any two different
corners have the same distance `d > 0`, and the sum of the corners is 0. -/
def IsRegularTetrahedron (v : Fin 4 → Space) : Prop :=
  (∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → dist (v i) (v j) = d) ∧ ∑ i, v i = 0

/-- The linear map `f` permutes the corners as `s` says. -/
def Permutes (v : Fin 4 → Space) (s : Equiv.Perm (Fin 4)) (f : Space →ₗ[ℝ] Space) : Prop :=
  ∀ i, f (v i) = v (s i)

/-- There is a regular tetrahedron with centre 0. -/
theorem exists_tetrahedron : ∃ v, IsRegularTetrahedron v := by
  refine ⟨![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]],
    ⟨√8, by positivity, fun i j hij => ?_⟩, ?_⟩
  · rw [EuclideanSpace.dist_eq]
    congr 1
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]; norm_num)
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_four]

section

variable {v : Fin 4 → Space}

/-- The inner products of the corners: `3 a` for a corner with itself and `-a` for two different
corners, for one number `a > 0`. -/
theorem exists_inner (hv : IsRegularTetrahedron v) :
    ∃ a : ℝ, 0 < a ∧ ∀ i j, ⟪v i, v j⟫ = if i = j then 3 * a else -a := by
  obtain ⟨⟨d, hd, hdist⟩, hsum⟩ := hv
  have h1 : ∀ i j, i ≠ j → ⟪v i, v i⟫ + ⟪v j, v j⟫ - 2 * ⟪v i, v j⟫ = d ^ 2 := by
    intro i j hij
    rw [← hdist i j hij, dist_eq_norm, ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
    ring
  have h2 : ∀ i, ⟪v i, v 0⟫ + ⟪v i, v 1⟫ + ⟪v i, v 2⟫ + ⟪v i, v 3⟫ = 0 := by
    intro i
    rw [← inner_add_right, ← inner_add_right, ← inner_add_right, ← Fin.sum_univ_four, hsum,
      inner_zero_right]
  have c := fun i j => real_inner_comm (v i) (v j)
  have e01 := h1 0 1 (by decide)
  have e02 := h1 0 2 (by decide)
  have e03 := h1 0 3 (by decide)
  have e12 := h1 1 2 (by decide)
  have e13 := h1 1 3 (by decide)
  have e23 := h1 2 3 (by decide)
  have s0 := h2 0
  have s1 := h2 1
  have s2 := h2 2
  have s3 := h2 3
  rw [c 0 1] at s1
  rw [c 0 2, c 1 2] at s2
  rw [c 0 3, c 1 3, c 2 3] at s3
  refine ⟨d ^ 2 / 8, by positivity, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, c 0 1, c 0 2, c 0 3, c 1 2, c 1 3, c 2 3] <;>
    linarith

/-- The first three corners are linearly independent. -/
theorem independent (hv : IsRegularTetrahedron v) : LinearIndependent ℝ ![v 0, v 1, v 2] := by
  obtain ⟨a, ha, hG⟩ := exists_inner hv
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
  have key : ∀ j, g 0 * ⟪v 0, v j⟫ + g 1 * ⟪v 1, v j⟫ + g 2 * ⟪v 2, v j⟫ = 0 := by
    intro j
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
      ← inner_add_left, hg, inner_zero_left]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  simp only [hG, Fin.isValue, Fin.reduceEq, ite_true, ite_false] at k0 k1 k2 k3
  have z : ∀ x : ℝ, a * x = 0 → x = 0 := fun x hx => (mul_eq_zero.1 hx).resolve_left ha.ne'
  intro i
  fin_cases i
  · exact z _ (by simp only [Fin.zero_eta]; linarith)
  · exact z _ (by simp only [Fin.mk_one]; linarith)
  · exact z _ (by simp only [Fin.reduceFinMk]; linarith)

/-- The first three corners as a basis of the space. -/
noncomputable def cornerBasis (hv : IsRegularTetrahedron v) : Basis (Fin 3) ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank (independent hv) (by simp)

/-- The members of this basis are the first three corners. -/
theorem cornerBasis_apply (hv : IsRegularTetrahedron v) (i : Fin 3) :
    cornerBasis hv i = ![v 0, v 1, v 2] i := by
  simp [cornerBasis]

/-- Every vector is a combination of the four corners. -/
theorem exists_combination (hv : IsRegularTetrahedron v) (x : Space) :
    ∃ c : Fin 4 → ℝ, x = ∑ i, c i • v i := by
  have h := (cornerBasis hv).sum_repr x
  simp only [cornerBasis_apply, Fin.sum_univ_three, Matrix.cons_val] at h
  exact ⟨![(cornerBasis hv).repr x 0, (cornerBasis hv).repr x 1, (cornerBasis hv).repr x 2, 0], by
    simpa [Fin.sum_univ_four] using h.symm⟩

/-- For each permutation of the corners there is exactly one linear map that does it. -/
theorem existsUnique (hv : IsRegularTetrahedron v) (s : Equiv.Perm (Fin 4)) :
    ∃! f, Permutes v s f := by
  have h3 : v 3 = -(v 0 + v 1 + v 2) := by
    have := hv.2
    rw [Fin.sum_univ_four] at this
    exact eq_neg_of_add_eq_zero_right this
  have hs : v (s 3) = -(v (s 0) + v (s 1) + v (s 2)) := by
    have := (Equiv.sum_comp s v).trans hv.2
    rw [Fin.sum_univ_four] at this
    exact eq_neg_of_add_eq_zero_right this
  let f := (cornerBasis hv).constr ℝ ![v (s 0), v (s 1), v (s 2)]
  have hf : ∀ i, f (![v 0, v 1, v 2] i) = ![v (s 0), v (s 1), v (s 2)] i := by
    intro i
    rw [← cornerBasis_apply hv]
    exact (cornerBasis hv).constr_basis ℝ _ i
  have f0 : f (v 0) = v (s 0) := hf 0
  have f1 : f (v 1) = v (s 1) := hf 1
  have f2 : f (v 2) = v (s 2) := hf 2
  refine ⟨f, fun i => ?_, fun g hg => ?_⟩
  · fin_cases i
    · exact f0
    · exact f1
    · exact f2
    · change f (v 3) = v (s 3)
      rw [h3, hs, map_neg, map_add, map_add, f0, f1, f2]
  · refine (cornerBasis hv).ext fun i => ?_
    rw [cornerBasis_apply]
    fin_cases i
    · exact (hg 0).trans f0.symm
    · exact (hg 1).trans f1.symm
    · exact (hg 2).trans f2.symm

/-- A linear map that permutes the corners keeps lengths. -/
theorem norm_map (hv : IsRegularTetrahedron v) {s : Equiv.Perm (Fin 4)}
    {f : Space →ₗ[ℝ] Space} (hf : Permutes v s f) (x : Space) : ‖f x‖ = ‖x‖ := by
  obtain ⟨a, -, hG⟩ := exists_inner hv
  obtain ⟨c, rfl⟩ := exists_combination hv x
  have h : ⟪f (∑ i, c i • v i), f (∑ i, c i • v i)⟫ = ⟪∑ i, c i • v i, ∑ i, c i • v i⟫ := by
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hf _, hG, s.injective.eq_iff]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Doing first `g` and then `f` belongs to the product of the permutations. -/
theorem Permutes.comp {s t : Equiv.Perm (Fin 4)} {f g : Space →ₗ[ℝ] Space}
    (hf : Permutes v s f) (hg : Permutes v t g) : Permutes v (s * t) (f ∘ₗ g) := fun i => by
  rw [LinearMap.comp_apply, hg, hf, Equiv.Perm.mul_apply]

/-- The plane through 0 at right angles to the edge from `v i` to `v j`. -/
noncomputable def mirror (v : Fin 4 → Space) (i j : Fin 4) : Submodule ℝ Space :=
  (ℝ ∙ (v i - v j))ᗮ

/-- A corner that is not on the edge lies in the mirror plane of the edge. -/
theorem corner_mem (hv : IsRegularTetrahedron v) {i j k : Fin 4} (hi : k ≠ i) (hj : k ≠ j) :
    v k ∈ mirror v i j := by
  obtain ⟨a, -, hG⟩ := exists_inner hv
  rw [mirror, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hG, hG]
  simp [hi, hj]

/-- All corners have the same distance from the centre. -/
theorem norm_corner (hv : IsRegularTetrahedron v) (i j : Fin 4) : ‖v i‖ = ‖v j‖ := by
  obtain ⟨a, -, hG⟩ := exists_inner hv
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hG, hG]
  simp

/-- The middle of the edge lies in the mirror plane. -/
theorem midpoint_mem (hv : IsRegularTetrahedron v) (i j : Fin 4) :
    midpoint ℝ (v i) (v j) ∈ mirror v i j := by
  rw [midpoint_eq_smul_add]
  refine Submodule.smul_mem _ _ ?_
  rw [mirror, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_add_sub_eq_zero_iff]
  exact norm_corner hv i j

/-- The reflection in the mirror plane exchanges the two corners and keeps the others. -/
theorem permutes_reflection (hv : IsRegularTetrahedron v) (i j : Fin 4) :
    Permutes v (Equiv.swap i j) (mirror v i j).reflection.toLinearMap := by
  intro k
  change (mirror v i j).reflection (v k) = _
  have h1 : (mirror v i j).reflection (v i) = v j :=
    Submodule.reflection_sub (norm_corner hv i j)
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left, h1]
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right, ← h1, Submodule.reflection_reflection]
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    exact Submodule.reflection_mem_subspace_eq_self (corner_mem hv hi hj)

/-- Different corners are different points. -/
theorem corner_injective (hv : IsRegularTetrahedron v) : Function.Injective v := by
  obtain ⟨⟨d, hd, hdist⟩, -⟩ := hv
  intro i j h
  by_contra hij
  have := hdist i j hij
  rw [h, dist_self] at this
  exact hd.ne this

/-- The mirror of an edge is a plane. -/
theorem finrank_mirror (hv : IsRegularTetrahedron v) {i j : Fin 4} (hij : i ≠ j) :
    finrank ℝ (mirror v i j) = 2 := by
  have : Fact (finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton
    (sub_ne_zero.2 ((corner_injective hv).ne hij))

/-- The reflection for the exchange of two corners has the determinant -1. -/
theorem det_reflection (hv : IsRegularTetrahedron v) {i j : Fin 4} (hij : i ≠ j) :
    LinearMap.det (mirror v i j).reflection.toLinearMap = -1 := by
  have h : finrank ℝ (mirror v i j)ᗮ = 1 := by
    rw [mirror, Submodule.orthogonal_orthogonal]
    exact finrank_span_singleton (sub_ne_zero.2 ((corner_injective hv).ne hij))
  rw [Submodule.det_reflection, h, pow_one]

/-- The determinant is the sign of the permutation of the corners. -/
theorem det_eq_sign (hv : IsRegularTetrahedron v) (s : Equiv.Perm (Fin 4)) :
    ∀ f, Permutes v s f → LinearMap.det f = ((Equiv.Perm.sign s : ℤˣ) : ℤ) := by
  refine Equiv.Perm.swap_induction_on s (fun f hf => ?_) fun t i j hij ih f hf => ?_
  · have : f = LinearMap.id := (existsUnique hv 1).unique hf fun i => rfl
    rw [this, LinearMap.det_id]
    simp
  · obtain ⟨g, hg, -⟩ := existsUnique hv t
    rw [(existsUnique hv _).unique hf ((permutes_reflection hv i j).comp hg), LinearMap.det_comp,
      det_reflection hv hij, ih g hg, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    simp

/-- Four different corners are all the corners. -/
theorem univ_eq : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
  decide

/-- The mirror plane is the plane through the other two corners and the middle of the edge. -/
theorem coe_mirror (hv : IsRegularTetrahedron v) {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (affineSpan ℝ {v k, v l, midpoint ℝ (v i) (v j)} : Set Space) = mirror v i j := by
  apply Set.Subset.antisymm
  · have h : affineSpan ℝ {v k, v l, midpoint ℝ (v i) (v j)} ≤
        (mirror v i j).toAffineSubspace := by
      rw [affineSpan_le]
      rintro x (rfl | rfl | rfl)
      · exact corner_mem hv hik.symm hjk.symm
      · exact corner_mem hv hil.symm hjl.symm
      · exact midpoint_mem hv i j
    exact h
  · intro x hx
    have sum4 : ∀ w : Fin 4 → Space, ∑ m, w m = w i + w j + w k + w l := by
      intro w
      rw [univ_eq hij hik hil hjk hjl hkl, Finset.sum_insert (by simp [hij, hik, hil]),
        Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_insert (by simp [hkl]),
        Finset.sum_singleton]
      abel
    obtain ⟨c, hc⟩ := exists_combination hv x
    rw [sum4] at hc
    have h0 := hv.2
    rw [sum4] at h0
    have hf := permutes_reflection hv i j
    have h1 : (mirror v i j).reflection.toLinearMap x = x :=
      Submodule.reflection_mem_subspace_eq_self hx
    have h2 : c i • v j + c j • v i + c k • v k + c l • v l = x := by
      rw [← h1]
      conv_rhs => rw [hc]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hf, hf, hf, hf,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
        Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
    set S := affineSpan ℝ {v k, v l, midpoint ℝ (v i) (v j)}
    have mk : v k ∈ S := subset_affineSpan ℝ _ (by simp)
    have ml : v l ∈ S := subset_affineSpan ℝ _ (by simp)
    have mm : midpoint ℝ (v i) (v j) ∈ S := subset_affineSpan ℝ _ (by simp)
    -- the weights, corrected by a multiple of `2 * midpoint + v k + v l = 0`
    let t := (1 - (c i + c j) - c k - c l) / 4
    have h3 := S.smul_vsub_vadd_mem (c l + t) ml mk
      (S.smul_vsub_vadd_mem (c i + c j + 2 * t) mm mk mk)
    have h4 : x = (c l + t) • (v l -ᵥ v k) +ᵥ
        ((c i + c j + 2 * t) • (midpoint ℝ (v i) (v j) -ᵥ v k) +ᵥ v k) := by
      have h5 : x = (1 / 2 : ℝ) • ((c i • v i + c j • v j + c k • v k + c l • v l) +
          (c i • v j + c j • v i + c k • v k + c l • v l)) + t • (v i + v j + v k + v l) := by
        rw [← hc, h2, h0]
        module
      rw [h5, midpoint_eq_smul_add, invOf_eq_inv]
      simp only [vsub_eq_sub, vadd_eq_add, t]
      module
    rw [h4]
    exact h3

/-- The maps that permute the corners and whose permutation has the property `P` are as many as the
permutations with this property. -/
theorem card_maps (hv : IsRegularTetrahedron v) (P : Equiv.Perm (Fin 4) → Prop) :
    Nat.card {f // ∃ s, Permutes v s f ∧ P s} = Nat.card {s // P s} := by
  choose F hF _ using fun s => (existsUnique hv s)
  refine (Nat.card_eq_of_bijective
    (fun s : {s // P s} => (⟨F s, s, hF s, s.2⟩ : {f // ∃ s, Permutes v s f ∧ P s})) ⟨?_, ?_⟩).symm
  · intro s t h
    have h' : F s = F t := congrArg Subtype.val h
    refine Subtype.ext (Equiv.ext fun i => corner_injective hv ?_)
    rw [← hF, ← hF, h']
  · rintro ⟨f, s, hs, hP⟩
    exact ⟨⟨s, hP⟩, Subtype.ext ((existsUnique hv s).unique (hF s) hs)⟩

end

/-- The claim `m5`. -/
theorem certificate :
    -- there is a regular tetrahedron with centre 0, and for each one the following holds
    (∃ v, IsRegularTetrahedron v) ∧
    ∀ v, IsRegularTetrahedron v →
      -- for each permutation of the corners there is exactly one linear map that does it
      (∀ s, ∃! f, Permutes v s f) ∧
      -- it keeps lengths, and its determinant is the sign of the permutation
      (∀ s f, Permutes v s f →
        (∀ x, ‖f x‖ = ‖x‖) ∧ LinearMap.det f = ((Equiv.Perm.sign s : ℤˣ) : ℤ)) ∧
      -- products belong to products
      (∀ s t f g, Permutes v s f → Permutes v t g → Permutes v (s * t) (f ∘ₗ g)) ∧
      -- the exchange of the corners `i` and `j`, with the other two corners `k` and `l`: the points
      -- `v k`, `v l` and the middle of the edge span a plane `H`, it contains the centre 0, and
      -- the map is the reflection in `H`
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ∃ H : Submodule ℝ Space, finrank ℝ H = 2 ∧
          (H : Set Space) = affineSpan ℝ {v k, v l, midpoint ℝ (v i) (v j)} ∧
          ∀ f, Permutes v (Equiv.swap i j) f → ∀ x, f x = H.reflection x) ∧
      -- there are 24 such maps, and exactly 12 of them have the determinant 1
      Nat.card {f // ∃ s, Permutes v s f} = 24 ∧
      Nat.card {f // (∃ s, Permutes v s f) ∧ LinearMap.det f = 1} = 12 := by
  refine ⟨exists_tetrahedron, fun v hv => ⟨existsUnique hv,
    fun s f hf => ⟨norm_map hv hf, det_eq_sign hv s f hf⟩, fun s t f g hf hg => hf.comp hg,
    fun i j k l hij hik hil hjk hjl hkl => ⟨mirror v i j, finrank_mirror hv hij,
      (coe_mirror hv hij hik hil hjk hjl hkl).symm, fun f hf x => ?_⟩, ?_, ?_⟩⟩
  · rw [(existsUnique hv _).unique hf (permutes_reflection hv i j)]
    rfl
  · have h := card_maps hv fun _ => True
    simp only [and_true] at h
    rw [h, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_perm]
    simp [Nat.factorial]
  · have h := card_maps hv fun s => Equiv.Perm.sign s = 1
    have e : ∀ f, ((∃ s, Permutes v s f) ∧ LinearMap.det f = 1) ↔
        ∃ s, Permutes v s f ∧ Equiv.Perm.sign s = 1 := by
      intro f
      have key : ∀ s, Permutes v s f → (LinearMap.det f = 1 ↔ Equiv.Perm.sign s = 1) := by
        intro s hs
        rw [det_eq_sign hv s f hs, Int.cast_eq_one, Units.val_eq_one]
      exact ⟨fun ⟨⟨s, hs⟩, hd⟩ => ⟨s, hs, (key s hs).1 hd⟩,
        fun ⟨s, hs, hd⟩ => ⟨⟨s, hs⟩, (key s hs).2 hd⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), h, Nat.card_eq_fintype_card]
    decide

end Arche.Developments.TwentyFiveExchanges.Claim5
