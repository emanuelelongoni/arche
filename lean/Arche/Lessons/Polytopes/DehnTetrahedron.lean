import Arche.Lessons.Polytopes.DehnEdge

/-! The value of `D` for a regular tetrahedron. -/

open Set Module Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Polytopes.DehnTetrahedron
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 DehnAngle DehnLocal
  DehnInvariant DehnEdge

variable {s : ℝ} {v : Fin 4 → Space}

/-- The products of the edges at one corner. -/
lemma products (eq : ∀ i j, i ≠ j → dist (v i) (v j) = s) {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) : ⟪v j - v i, v k - v i⟫ = s ^ 2 / 2 := by
  have h := norm_sub_sq_real (v j - v i) (v k - v i)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, eq j k jk,
    eq j i ij.symm, eq k i ik.symm] at h
  linarith

lemma square (eq : ∀ i j, i ≠ j → dist (v i) (v j) = s) {i j : Fin 4} (ij : i ≠ j) :
    ⟪v j - v i, v j - v i⟫ = s ^ 2 := by
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, eq j i ij.symm]

/-- The four corners of a regular tetrahedron do not lie in a plane. -/
lemma tetrahedron_independent (hs : 0 < s) (eq : ∀ i j, i ≠ j → dist (v i) (v j) = s) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  have li : LinearIndependent ℝ fun i : Fin 3 => v i.succ - v 0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have row (i : Fin 3) := congrArg (fun w => ⟪v i.succ - v 0, w⟫) hg
    simp only [Fin.sum_univ_three, inner_add_right, inner_smul_right, inner_zero_right] at row
    have p (i j : Fin 3) (n : i ≠ j) : ⟪v i.succ - v 0, v j.succ - v 0⟫ = s ^ 2 / 2 :=
      products eq (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm fun e =>
        n (Fin.succ_injective _ e)
    have q (i : Fin 3) : ⟪v i.succ - v 0, v i.succ - v 0⟫ = s ^ 2 :=
      square eq (Fin.succ_ne_zero i).symm
    have r0 := row 0
    have r1 := row 1
    have r2 := row 2
    rw [q, p 0 1 (by decide), p 0 2 (by decide)] at r0
    rw [q, p 1 0 (by decide), p 1 2 (by decide)] at r1
    rw [q, p 2 0 (by decide), p 2 1 (by decide)] at r2
    have pos : s ^ 2 ≠ 0 := by positivity
    have sum : s ^ 2 * (g 0 + g 1 + g 2) = 0 := by linear_combination (r0 + r1 + r2) / 2
    have sum := (mul_eq_zero.mp sum).resolve_left pos
    have z (i : Fin 3) (h : s ^ 2 * g i = 0) : g i = 0 := (mul_eq_zero.mp h).resolve_left pos
    intro i
    fin_cases i
    · exact z 0 (by linear_combination 2 * r0 - s ^ 2 * sum)
    · exact z 1 (by linear_combination 2 * r1 - s ^ 2 * sum)
    · exact z 2 (by linear_combination 2 * r2 - s ^ 2 * sum)
  let e : {x : Fin 4 // x ≠ 0} → Fin 3 := fun x => x.1.pred x.2
  have he : Function.Injective e := fun x y h => Subtype.ext (Fin.pred_inj.mp h)
  convert li.comp e he using 1
  ext1 x
  simp [e]

/-- Step 1. The heights of two faces on a common edge have the length `√3/2` for the side `1`, and
their upper ends have the distance `1`. The cosine theorem gives `cos θ = 1/3`. -/
lemma heights (hs : 0 < s) (eq : ∀ i j, i ≠ j → dist (v i) (v j) = s) {i j k l : Fin 4} (ij : i ≠ j)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ⟪v k - midpoint ℝ (v i) (v j), v j - v i⟫ = 0 ∧
    InnerProductGeometry.angle (v k - midpoint ℝ (v i) (v j)) (v l - midpoint ℝ (v i) (v j)) =
      arccos (1 / 3) := by
  have mid (k : Fin 4) : v k - midpoint ℝ (v i) (v j) = (v k - v i) - (1 / 2 : ℝ) • (v j - v i) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have height (k : Fin 4) (ik : i ≠ k) (jk : j ≠ k) :
      ‖v k - midpoint ℝ (v i) (v j)‖ ^ 2 = 3 / 4 * s ^ 2 := by
    rw [mid, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left (𝕜 := ℝ) (v k - v i), inner_sub_right (𝕜 := ℝ) _ (v k - v i),
      inner_smul_left, inner_smul_right, square eq ik, square eq ij, products eq ij ik jk,
      products eq ik ij jk.symm]
    norm_num
    ring
  constructor
  · rw [mid, inner_sub_left, inner_smul_left, products eq ik ij jk.symm, square eq ij]
    norm_num
    ring
  · have h1 := height k ik jk
    have h2 := height l il jl
    have pos : 0 < ‖v k - midpoint ℝ (v i) (v j)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun z => ?_
      rw [← z] at h1
      have : 0 < s ^ 2 := by positivity
      linarith
    have same : ‖v l - midpoint ℝ (v i) (v j)‖ = ‖v k - midpoint ℝ (v i) (v j)‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h2.trans h1.symm)
    have cosine := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
      (v k - midpoint ℝ (v i) (v j)) (v l - midpoint ℝ (v i) (v j))
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, eq k l kl, same] at cosine
    have : cos (InnerProductGeometry.angle (v k - midpoint ℝ (v i) (v j))
        (v l - midpoint ℝ (v i) (v j))) = 1 / 3 := by
      have pos' : 0 < s ^ 2 := by positivity
      refine mul_left_cancel₀ pos'.ne' ?_
      nlinarith
    rw [← this, arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]

/-- Step 4. At each of the edges of a regular tetrahedron the angle is `θ`. -/
lemma tetrahedron_angle (hs : 0 < s) (eq : ∀ i j, i ≠ j → dist (v i) (v j) = s) {i j : Fin 4}
    (ij : i ≠ j) : edgeAngle (convexHull ℝ (range v)) (segment ℝ (v i) (v j)) = arccos (1 / 3) := by
  have ind := tetrahedron_independent hs eq
  have h := polytope_range v
  obtain ⟨k, l, ik, il, jk, jl, kl⟩ : ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    decide +revert
  have adj := simplex_adj ind ij
  -- the two faces at the edge
  have face (k : Fin 4) (ik : i ≠ k) (jk : j ≠ k) :
      IsFace (convexHull ℝ (range v)) (convexHull ℝ (v '' ({i, j, k} : Finset (Fin 4)))) ∧
      dim (convexHull ℝ (v '' ({i, j, k} : Finset (Fin 4)))) = 2 ∧
      segment ℝ (v i) (v j) ⊆ convexHull ℝ (v '' ({i, j, k} : Finset (Fin 4))) ∧
      v k ∈ convexHull ℝ (v '' ({i, j, k} : Finset (Fin 4))) := by
    refine ⟨simplex_face ind ⟨i, by simp⟩, dim_hull _
      (ind.comp_embedding (Function.Embedding.subtype _)) (by simp [ij, ik, jk]), ?_,
      subset_convexHull ℝ _ (mem_image_of_mem v (by simp))⟩
    rw [← convexHull_pair]
    refine convexHull_mono ?_
    rintro _ (rfl | rfl)
    · exact mem_image_of_mem v (by simp)
    · exact mem_image_of_mem v (by simp)
  obtain ⟨hF, dF, eF, kF⟩ := face k ik jk
  obtain ⟨hG, dG, eG, lG⟩ := face l il jl
  have ne : convexHull ℝ (v '' ({i, j, k} : Finset (Fin 4))) ≠
      convexHull ℝ (v '' ({i, j, l} : Finset (Fin 4))) := fun e => by
    rw [e] at kF
    have := simplex_mem ind ⟨i, by simp⟩ kF
    simp [ik.symm, jk.symm, kl] at this
  obtain ⟨p1, angle⟩ := heights hs eq ij ik il jk jl kl
  obtain ⟨q1, -⟩ := heights hs eq ij il ik jl jk kl.symm
  have nonzero (k : Fin 4) (hk : v k ∉ segment ℝ (v i) (v j)) :
      v k - midpoint ℝ (v i) (v j) ≠ 0 := fun z =>
    hk (sub_eq_zero.mp z ▸ midpoint_mem_segment (v i) (v j))
  have off (k : Fin 4) (ik : i ≠ k) (jk : j ≠ k) : v k ∉ segment ℝ (v i) (v j) := fun m => by
    rw [← convexHull_pair, ← image_pair] at m
    have := simplex_mem ind ⟨i, by simp⟩ m
    simp [ik.symm, jk.symm] at this
  have ort {p : Space} (hp : ⟪p, v j - v i⟫ = 0) : ∀ d ∈ vectorSpan ℝ (segment ℝ (v i) (v j)),
      ⟪p, d⟫ = 0 := by
    intro d hd
    rw [← convexHull_pair, vectorSpan_hull, vectorSpan_pair_rev] at hd
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hd
    rw [inner_smul_right, vsub_eq_sub, hp, mul_zero]
  rw [← angle]
  exact edge_angle h adj.2 (dim_segment adj.1) hF dF eF hG dG eG ne (midpoint_inner h adj.2)
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]) (nonzero k (off k ik jk))
    (nonzero l (off l il jl)) (ort p1) (ort q1)

/-- Step 4. A regular tetrahedron with the side `s` has six edges, so `D = 6s`. -/
lemma tetrahedron_value (hs : 0 < s) (eq : ∀ i j, i ≠ j → dist (v i) (v j) = s) {f : ℝ →ₗ[ℚ] ℚ}
    (one : f (arccos (1 / 3)) = 1) : D f (convexHull ℝ (range v)) = 6 * s := by
  classical
  have ind := tetrahedron_independent hs eq
  have h := polytope_range v
  let g : Finset (Fin 4) → Set Space := fun S => convexHull ℝ (v '' S)
  have inj : InjOn g (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))) := by
    have sub (S T : Finset (Fin 4)) (hT : T.card = 2) (e : g S = g T) : S ⊆ T := fun i hi => by
      have m : v i ∈ g S := subset_convexHull ℝ _ (mem_image_of_mem v hi)
      rw [e] at m
      exact simplex_mem ind (Finset.card_pos.mp (by omega)) m
    intro S hS T hT e
    have hS := (Finset.mem_powersetCard.mp hS).2
    have hT := (Finset.mem_powersetCard.mp hT).2
    exact Finset.Subset.antisymm (sub S T hT e) (sub T S hS e.symm)
  have all : edges (convexHull ℝ (range v)) =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).image g := by
    ext e
    rw [mem_edges h, Finset.mem_image]
    constructor
    · rintro ⟨he, d⟩
      obtain ⟨x, hx, y, hy, ne, rfl⟩ := edge_segment h he d
      rw [simplex_vertices ind] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      refine ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair fun e => ne (e ▸ rfl)⟩, ?_⟩
      simp only [g]
      rw [Finset.coe_pair, image_pair, convexHull_pair]
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      have a := simplex_adj ind ij
      simp only [g]
      rw [Finset.coe_pair, image_pair, convexHull_pair]
      exact ⟨a.2, dim_segment a.1⟩
  rw [D, all, Finset.sum_image inj]
  have term : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)),
      Metric.diam (g S) * (f (edgeAngle (convexHull ℝ (range v)) (g S)) : ℝ) = s := by
    intro S hS
    obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    have : g {i, j} = segment ℝ (v i) (v j) := by
      simp only [g]
      rw [Finset.coe_pair, image_pair, convexHull_pair]
    rw [this, tetrahedron_angle hs eq ij, one, ← convexHull_pair, convexHull_diam,
      Metric.diam_pair, eq i j ij, Rat.cast_one, mul_one]
  rw [Finset.sum_congr rfl term, Finset.sum_const, Finset.card_powersetCard]
  norm_num [Nat.choose]

end Arche.Lessons.Polytopes.DehnTetrahedron
