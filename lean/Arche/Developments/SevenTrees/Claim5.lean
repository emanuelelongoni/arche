import Arche.Lessons.First.G1Motions.Congruence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Transvection.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.motions.isometry.seven-trees`: the pause "Why are three
always enough in the plane?" and the paragraph on turning the sheet over.

Euclidean spaces, reflections and composites of reflections are those of the certificates of
`geo.motions.bisector` and `geo.motions.congruence`. The Euclidean plane is a Euclidean space `X`
with a direction `V` of dimension 2. The vector `Q - P` is `Q -ᵥ P`, the point `P + v` is `v +ᵥ P`.
-/

namespace Arche.Developments.SevenTrees.Claim5

open Module
open Arche.Lessons.First.G1Motions.Bisector
open Arche.Lessons.First.G1Motions.Congruence
open Arche.Lessons.First.G1Affine.Frames (HasLinearPart HasDim Independent)

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- Three points that are not on a line are a frame of the plane. -/
theorem independent_of_not_collinear {A B C : X} (h : ¬ Collinear ℝ {A, B, C}) :
    Independent ℝ ![A, B, C] := by
  have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)).1
    (affineIndependent_iff_not_collinear_set.2 h)
  exact h1.comp (fun i : Fin 2 => ⟨i.succ, Fin.succ_ne_zero i⟩) fun i j hij =>
    Fin.succ_injective _ (congrArg Subtype.val hij)

/-- Two isometries of the plane that agree at three points that are not on a line are equal. -/
theorem eq_of_three (hd : HasDim ℝ V 2) {A B C : X} (h : ¬ Collinear ℝ {A, B, C}) {f g : X → X}
    (hf : Isometry f) (hg : Isometry g) (hA : f A = g A) (hB : f B = g B) (hC : f C = g C) :
    f = g :=
  eq_of_frame hd (independent_of_not_collinear h) hf hg fun i => by fin_cases i <;> assumption

/-- Two isometries that agree at two different points agree at all points of the line. -/
theorem eq_on_line {A B R : X} (hR : R ∈ line[ℝ, A, B]) {f g : X → X}
    (hf : Isometry f) (hg : Isometry g) (hA : f A = g A) (hB : f B = g B) : f R = g R := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hR
  have h (u : X → X) (hu : Isometry u) :
      u (AffineMap.lineMap A B t) = AffineMap.lineMap (u A) (u B) t :=
    hu.affineIsometryOfStrictConvexSpace.toAffineMap.apply_lineMap A B t
  rw [h f hf, h g hg, hA, hB]

/-- If all points of the first list lie on one line, two reflections are enough: after two different
points are in place, all are. -/
theorem two_reflections {m : ℕ} {P Q : Fin m → X}
    (h : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) (hP : Collinear ℝ (Set.range P)) :
    ∃ f : X → X, IsProduct 2 f ∧ ∀ i, f (P i) = Q i := by
  obtain ⟨g, hg, hgP⟩ := exists_product h
  by_cases hne : ∃ i j, P i ≠ P j
  · obtain ⟨i, j, hij⟩ := hne
    obtain ⟨f, hf, hfP⟩ := exists_product (P := ![P i, P j]) (Q := ![Q i, Q j]) fun a b => by
      fin_cases a <;> fin_cases b <;> simp [h]
    refine ⟨f, hf, fun k => ?_⟩
    rw [← hgP k]
    refine eq_on_line (hP.mem_affineSpan_of_mem_of_ne (Set.mem_range_self i) (Set.mem_range_self j)
      (Set.mem_range_self k) hij) hf.isometry hg.isometry ?_ ?_
    · rw [hgP]; exact hfP 0
    · rw [hgP]; exact hfP 1
  · push Not at hne
    rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨i⟩⟩
    · exact ⟨id, ⟨[], by simp, by simp, rfl⟩, fun i => he.elim i⟩
    · obtain ⟨f, ⟨l, hl, hr, hf⟩, hfP⟩ := exists_product (P := ![P i]) (Q := ![Q i]) fun a b => by
        fin_cases a; fin_cases b; simp
      refine ⟨f, ⟨l, by omega, hr, hf⟩, fun k => ?_⟩
      have hk : Q k = Q i := by rw [← dist_eq_zero, ← h, hne k i, dist_self]
      rw [hne k i, hk]; exact hfP 0

/-! ### Orientation -/

/-- An affine map with the linear part `L` multiplies `det(B - A, C - A)` by `det L`. -/
theorem det_image {f : X → X} {L : V →ₗ[ℝ] V} (hL : HasLinearPart f L)
    (c : Basis (Fin 2) ℝ V) (A B C : X) :
    c.det ![f B -ᵥ f A, f C -ᵥ f A] = LinearMap.det L * c.det ![B -ᵥ A, C -ᵥ A] := by
  have h (R : X) : f R -ᵥ f A = L (R -ᵥ A) := by
    conv_lhs => rw [← vsub_vadd R A, hL, vadd_vsub]
  rw [← Basis.det_comp, h, h]
  congr 1
  ext i; fin_cases i <;> rfl

/-- The linear part `v ↦ v - 2 (n · v) / (n · n) n` of a reflection. -/
noncomputable def reflectLinear (n : V) : V →ₗ[ℝ] V :=
  LinearMap.transvection ((-(2 / ⟪n, n⟫)) • (innerₗ V n)) n

theorem hasLinearPart_reflect (n : V) (M : X) :
    HasLinearPart (reflect n M) (reflectLinear n) := by
  intro P v
  rw [eq_vadd_iff_vsub_eq, reflect_vsub, vadd_vsub]
  simp only [reflectLinear, LinearMap.transvection.apply, LinearMap.smul_apply, innerₗ_apply_apply,
    smul_eq_mul]
  module

/-- The linear part of a reflection has the determinant `1 - 2 = -1`. -/
theorem det_reflectLinear [Module.Finite ℝ V] {n : V} (hn : n ≠ 0) :
    LinearMap.det (reflectLinear n) = -1 := by
  have h0 := inner_self_ne hn
  rw [reflectLinear, LinearMap.transvection.det, LinearMap.smul_apply, innerₗ_apply_apply,
    smul_eq_mul]
  field_simp
  norm_num

/-- For three points that are not on a line the determinant is not 0. -/
theorem det_ne_zero (hd : HasDim ℝ V 2) {A B C : X} (h : ¬ Collinear ℝ {A, B, C})
    (c : Basis (Fin 2) ℝ V) : c.det ![B -ᵥ A, C -ᵥ A] ≠ 0 := by
  have h1 : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
    have h2 := independent_of_not_collinear h
    unfold Independent at h2
    convert h2 using 1
    ext i; fin_cases i <;> rfl
  have := hd.1
  exact ((c.is_basis_iff_det).1
    ⟨h1, h1.span_eq_top_of_card_eq_finrank' (by rw [hd.2, Fintype.card_fin])⟩).ne_zero

/-! ### Turns -/

/-- The turn by the angle `θ` of the vectors of the plane: in the orthonormal basis `b` its matrix
has the rows `(cos θ, -sin θ)` and `(sin θ, cos θ)`. -/
noncomputable def turnLinear (b : OrthonormalBasis (Fin 2) ℝ V) (θ : ℝ) : V →ₗ[ℝ] V :=
  Matrix.toLin b.toBasis b.toBasis !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The turn by the angle `θ` about the point `O`. -/
noncomputable def turn (b : OrthonormalBasis (Fin 2) ℝ V) (θ : ℝ) (O R : X) : X :=
  turnLinear b θ (R -ᵥ O) +ᵥ O

theorem det_turnLinear (b : OrthonormalBasis (Fin 2) ℝ V) (θ : ℝ) :
    LinearMap.det (turnLinear b θ) = 1 := by
  rw [turnLinear, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have := Real.sin_sq_add_cos_sq θ
  linarith

theorem norm_turnLinear (b : OrthonormalBasis (Fin 2) ℝ V) (θ : ℝ) (v : V) :
    ‖turnLinear b θ v‖ = ‖v‖ := by
  have h (i : Fin 2) : b.repr (turnLinear b θ v) i =
      (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]).mulVec (b.repr v) i := by
    have := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (turnLinear b θ) v) i
    rw [turnLinear, LinearMap.toMatrix_toLin] at this
    exact this.symm
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← b.repr.norm_map, ← b.repr.norm_map v,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, h, h]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  linear_combination (b.repr v 0 ^ 2 + b.repr v 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- A linear map of the plane that keeps inner products and has the determinant 1 is a turn. -/
theorem exists_turnLinear (b : OrthonormalBasis (Fin 2) ℝ V) {L : V →ₗ[ℝ] V}
    (hL : ∀ v w, ⟪L v, L w⟫ = ⟪v, w⟫) (hdet : LinearMap.det L = 1) : ∃ θ, L = turnLinear b θ := by
  set M := LinearMap.toMatrix b.toBasis b.toBasis L with hM
  have hent (i j) : M i j = ⟪b i, L (b j)⟫ := by
    rw [hM, LinearMap.toMatrix_apply]
    simp [OrthonormalBasis.repr_apply_apply]
  have hsum (i j) : M 0 i * M 0 j + M 1 i * M 1 j = ⟪b i, b j⟫ := by
    rw [← hL, ← b.sum_inner_mul_inner, Fin.sum_univ_two, hent, hent, hent, hent,
      real_inner_comm (b 0) (L (b i)), real_inner_comm (b 1) (L (b i))]
  have h00 := hsum 0 0
  have h01 := hsum 0 1
  rw [b.inner_eq_one] at h00
  rw [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)] at h01
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two, hM, LinearMap.det_toMatrix, hdet]
  have h11 : M 1 1 = M 0 0 := by
    linear_combination (-M 1 1) * h00 + M 1 0 * h01 + M 0 0 * hd
  have h10 : M 0 1 = -M 1 0 := by
    linear_combination (-M 0 1) * h00 + M 0 0 * h01 - M 1 0 * hd
  have hz : ‖(⟨M 0 0, M 1 0⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, h00, one_pow]
  have hz0 : (⟨M 0 0, M 1 0⟩ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, hz]; exact one_ne_zero
  refine ⟨Complex.arg ⟨M 0 0, M 1 0⟩, ?_⟩
  rw [turnLinear, Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one,
    ← LinearMap.toMatrix_symm, LinearEquiv.eq_symm_apply, ← hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11, h10]

/-- The isometries with a linear part of determinant 1 are the turns followed by shifts. -/
theorem det_one_iff (b : OrthonormalBasis (Fin 2) ℝ V) (O : X) (f : X → X) :
    (Isometry f ∧ ∃ L : V →ₗ[ℝ] V, HasLinearPart f L ∧ LinearMap.det L = 1) ↔
      ∃ (θ : ℝ) (w : V), ∀ R, f R = w +ᵥ turn b θ O R := by
  constructor
  · rintro ⟨hf, L, hL, hdet⟩
    have hn (v : V) : ‖L v‖ = ‖v‖ := by
      rw [← vadd_vsub (L v) (f O), ← hL O v, ← dist_eq_norm_vsub V, hf.dist_eq,
        dist_eq_norm_vsub V, vadd_vsub]
    have hin (v w : V) : ⟪L v, L w⟫ = ⟪v, w⟫ := by
      have h1 := norm_sub_sq_real v w
      have h2 := norm_sub_sq_real (L v) (L w)
      rw [← map_sub, hn, hn, hn] at h2
      linarith
    obtain ⟨θ, rfl⟩ := exists_turnLinear b hin hdet
    refine ⟨θ, f O -ᵥ O, fun R => ?_⟩
    rw [turn, vadd_comm, vsub_vadd, ← hL, vsub_vadd]
  · rintro ⟨θ, w, h⟩
    refine ⟨Isometry.of_dist_eq fun R S => ?_, turnLinear b θ, fun R v => ?_, det_turnLinear b θ⟩
    · rw [h, h, dist_vadd_cancel_left, turn, turn, dist_vadd_cancel_right, dist_eq_norm, ← map_sub,
        vsub_sub_vsub_cancel_right, norm_turnLinear, dist_eq_norm_vsub V]
    · rw [h, h, turn, turn, vadd_vsub_assoc, map_add, vadd_vadd, vadd_vadd, vadd_vadd]
      congr 1; abel

/-- The claim `m5`, in a Euclidean plane `X`. -/
theorem certificate (hd : HasDim ℝ V 2) :
    -- two lists of `m` points with equal distances
    (∀ (m : ℕ) (P Q : Fin m → X), (∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) →
      -- at most three reflections send each `P_i` to `Q_i`
      (∃ l : List (X → X), l.length ≤ 3 ∧ (∀ s ∈ l, IsReflection s) ∧ ∀ i, comp l (P i) = Q i) ∧
      -- if all `P_i` lie on one line, at most two do it
      (Collinear ℝ (Set.range P) →
        ∃ l : List (X → X), l.length ≤ 2 ∧ (∀ s ∈ l, IsReflection s) ∧
          ∀ i, comp l (P i) = Q i)) ∧
    -- let `P_i, P_j, P_k` be three points of the list that are not on a line, and let `Q` be the
    -- image of `P` under a reflection `s`
    (∀ (m : ℕ) (P Q : Fin m → X) (i j k : Fin m) (s : X → X), ¬ Collinear ℝ {P i, P j, P k} →
      IsReflection s → (∀ a, Q a = s (P a)) →
      -- `s` is the only isometry that sends each `P_a` to `Q_a`
      (Isometry s ∧ ∀ g : X → X, Isometry g → (∀ a, g (P a) = Q a) → g = s) ∧
      -- `det(P_j - P_i, P_k - P_i)` is not 0, and `s` changes its sign, in every basis
      (∀ c : Basis (Fin 2) ℝ V, c.det ![P j -ᵥ P i, P k -ᵥ P i] ≠ 0 ∧
        c.det ![Q j -ᵥ Q i, Q k -ᵥ Q i] = -c.det ![P j -ᵥ P i, P k -ᵥ P i]) ∧
      -- so no isometry with a linear part of determinant 1 sends each `P_a` to `Q_a`
      ¬ ∃ (g : X → X) (L : V →ₗ[ℝ] V), Isometry g ∧ HasLinearPart g L ∧ LinearMap.det L = 1 ∧
        ∀ a, g (P a) = Q a) ∧
    -- an isometry with a linear part of determinant 1 keeps the determinant, and so its sign
    (∀ (f : X → X) (L : V →ₗ[ℝ] V), Isometry f → HasLinearPart f L → LinearMap.det L = 1 →
      ∀ (c : Basis (Fin 2) ℝ V) (A B C : X),
        c.det ![f B -ᵥ f A, f C -ᵥ f A] = c.det ![B -ᵥ A, C -ᵥ A]) ∧
    -- these isometries are exactly the turns about a given point `O`, followed by shifts
    ∀ (b : OrthonormalBasis (Fin 2) ℝ V) (O : X) (f : X → X),
      (Isometry f ∧ ∃ L : V →ₗ[ℝ] V, HasLinearPart f L ∧ LinearMap.det L = 1) ↔
        ∃ (θ : ℝ) (w : V), ∀ R, f R = w +ᵥ turn b θ O R := by
  refine ⟨fun m P Q h => ⟨?_, fun hP => ?_⟩, ?_, fun f L _ hL hdet c A B C => ?_, det_one_iff⟩
  · obtain ⟨f, hf, hfP⟩ := exists_product h
    obtain ⟨l, hl, hr, rfl⟩ := congruence.2 2 hd f hf.isometry
    exact ⟨l, hl, hr, hfP⟩
  · obtain ⟨f, ⟨l, hl, hr, rfl⟩, hfP⟩ := two_reflections h hP
    exact ⟨l, hl, hr, hfP⟩
  · rintro m P Q i j k s hP ⟨n, M, hn, rfl⟩ hQ
    have := hd.1
    have hs := isometry_reflect hn M
    have huniq : ∀ g : X → X, Isometry g → (∀ a, g (P a) = Q a) → g = reflect n M :=
      fun g hg h => eq_of_three hd hP hg hs (by rw [h, hQ]) (by rw [h, hQ]) (by rw [h, hQ])
    have hdet (c : Basis (Fin 2) ℝ V) :
        c.det ![Q j -ᵥ Q i, Q k -ᵥ Q i] = -c.det ![P j -ᵥ P i, P k -ᵥ P i] := by
      rw [hQ, hQ, hQ, det_image (hasLinearPart_reflect n M), det_reflectLinear hn, neg_one_mul]
    refine ⟨⟨hs, huniq⟩, fun c => ⟨det_ne_zero hd hP c, hdet c⟩, ?_⟩
    rintro ⟨g, L, -, hL, hL1, hg⟩
    let c := Module.finBasisOfFinrankEq ℝ V hd.2
    have h1 := det_image hL c (P i) (P j) (P k)
    rw [hg, hg, hg, hL1, one_mul, hdet] at h1
    exact det_ne_zero hd hP c (by linarith)
  · rw [det_image hL, hdet, one_mul]

end Arche.Developments.SevenTrees.Claim5
