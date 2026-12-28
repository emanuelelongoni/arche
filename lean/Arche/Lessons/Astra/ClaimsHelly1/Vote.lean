import Mathlib

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsHelly1.Vote
set_option autoImplicit false

open EuclideanGeometry
open scoped RealInnerProductSpace
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem middle {n : ℕ} (p : Fin n → Plane) :
    ∃ z, ∀ S : Finset (Fin n), 2*n < 3*S.card → z ∈ convexHull ℝ (p '' S) := by
  classical
  let L := univ.filter (fun S : Finset (Fin n) => 2*n < 3*S.card)
  let F (S : Finset (Fin n)) := convexHull ℝ (p '' S)
  suffices (⋂ S ∈ L, F S).Nonempty by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,fun S h => Set.mem_iInter₂.mp hz S (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  apply Convex.helly_theorem' (𝕜 := ℝ) (fun S _ => convex_convexHull _ _)
  intro I sub card
  have hc : I.card ≤ 3 := by simpa [Plane] using card
  by_cases h : I.Nonempty
  · have a : ∑ S ∈ I, 3 * (Sᶜ : Finset (Fin n)).card < ∑ _S ∈ I, n := by
      apply sum_lt_sum_of_nonempty h
      intro S hS
      have := (mem_filter.mp (sub hS)).2
      have le : S.card ≤ n := by simpa using card_le_univ S
      rw [card_compl,Fintype.card_fin]
      omega
    rw [← mul_sum, sum_const, smul_eq_mul] at a
    let bad := I.biUnion fun S => Sᶜ
    have le : bad.card ≤ ∑ S ∈ I, (Sᶜ : Finset (Fin n)).card := card_biUnion_le
    have small : bad.card < n := by nlinarith
    obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset (Fin n)).card by simpa)
    refine ⟨p i, Set.mem_iInter₂.mpr fun S hS => subset_convexHull ℝ _ ?_⟩
    exact ⟨i, by_contra fun hn => hi.2 (mem_biUnion.mpr ⟨S,hS,mem_compl.mpr hn⟩),rfl⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Count even those ties that might be awarded to the challenger. -/
theorem vote {n : ℕ} (p : Fin n → Plane) :
    ∃ z : Plane, ∀ w : Plane, w ≠ z →
      3 * (univ.filter fun i => dist (p i) w ≤ dist (p i) z).card ≤ 2*n := by
  obtain ⟨z,hz⟩ := middle p
  refine ⟨z,fun w h => ?_⟩
  by_contra! big
  have cv : Convex ℝ {v : Plane | dist v w ≤ dist v z} := by
    have eq : {v : Plane | dist v w ≤ dist v z} =
        {v : Plane | (‖w‖^2 - ‖z‖^2)/2 ≤ ⟪w-z,v⟫} := by
      ext v
      simp only [Set.mem_ofPred_eq, dist_eq_norm, inner_sub_left,
        real_inner_comm v w,real_inner_comm v z]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real]
      constructor <;> intro H <;> linarith
    rw [eq]
    exact convex_halfSpace_ge (innerₗ Plane (w-z)).isLinear _
  have bad : dist z w ≤ dist z z := convexHull_min (by
    rintro _ ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2) cv (hz _ big)
  exact (dist_pos.mpr h.symm).not_ge (by simpa using bad)

theorem cycle (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) (z : Plane) :
    ∃ w : Plane, w ≠ z ∧ ∃ i : Fin 3, ∀ j, j ≠ i → dist (p j) w < dist (p j) z := by
  let side (i : Fin 3) := affineSpan ℝ (p '' {j | j ≠ i})
  have miss : ∃ i, z ∉ side i := by
    by_contra! h
    have hh : z ∈ side 0 ⊓ side 1 := ⟨h 0,h 1⟩
    unfold side at hh
    rw [hp.inf_affineSpan_eq_affineSpan_inter] at hh
    obtain ⟨j,hj⟩ := hp.exists_mem_inter_of_exists_mem_inter_affineSpan hh (h 2)
    change (j ≠ 0 ∧ j ≠ 1) ∧ j ≠ 2 at hj
    omega
  obtain ⟨i,hi⟩ := miss
  have mem (j : Fin 3) (hj : j ≠ i) : p j ∈ side i :=
    subset_affineSpan ℝ _ ⟨j,hj,rfl⟩
  obtain ⟨k,hk⟩ := exists_ne i
  have : Nonempty (side i) := ⟨⟨_,mem k hk⟩⟩
  let w : Plane := orthogonalProjection (side i) z
  have nz : dist z w ≠ 0 := dist_orthogonalProjection_ne_zero_of_notMem hi
  refine ⟨w, (dist_ne_zero.mp nz).symm, i,fun j hj => ?_⟩
  have eq := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq z (mem j hj)
  change dist (p j) z * dist (p j) z = dist (p j) w * dist (p j) w + dist z w * dist z w at eq
  nlinarith [sq_pos_of_ne_zero nz, dist_nonneg (x := p j) (y := z),dist_nonneg (x := p j) (y := w)]

/-- Pick a positive barycentric coordinate at z. Reflect z across a
level line of that coordinate strictly between zero and both z and one. -/
theorem exact_cycle (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) (z : Plane) :
    ∃ w : Plane, w ≠ z ∧ ∃ i : Fin 3, dist (p i) z < dist (p i) w ∧
      ∀ j, j ≠ i → dist (p j) w < dist (p j) z := by
  let B : AffineBasis (Fin 3) ℝ Plane :=
    ⟨p,hp,hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩
  have pos : ∃ i, 0 < B.coord i z := by
    by_contra! h
    have := sum_nonpos (s := univ) (fun i _ => h i)
    rw [B.sum_coord_apply_eq_one] at this
    norm_num at this
  obtain ⟨i,hi⟩ := pos
  let L := B.coord i
  have top : L (p i) = 1 := B.coord_apply_eq i
  have bot (j : Fin 3) (hj : j ≠ i) : L (p j) = 0 := B.coord_apply_ne hj.symm
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm L.linear.toContinuousLinearMap
  have inner (u t : Plane) : ⟪v,u-t⟫ = L u - L t := by
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    exact L.linear_apply_vsub u t
  have nv : v ≠ 0 := by
    intro e
    obtain ⟨k,hk⟩ := exists_ne i
    have h := inner (p i) (p k)
    rw [top,bot k hk,e,inner_zero_left] at h
    norm_num at h
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (show 0 < L z from hi) zero_lt_one)
  obtain ⟨hz,hone⟩ := lt_min_iff.mp hd'
  let a := 2*(L z - d) / ‖v‖^2
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have he : a*‖v‖^2 = 2*(L z - d) := div_mul_cancel₀ _ (by positivity)
  let w := z - a • v
  have eq (u : Plane) : dist u w ^ 2 - dist u z ^ 2 = 2*a*(L u - d) := by
    unfold w
    rw [dist_eq_norm,dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha.le, real_inner_comm,
      real_inner_smul_left, inner u z]
    linear_combination a * he
  have lose : dist (p i) z < dist (p i) w := by
    have e := eq (p i)
    rw [top] at e
    have h := mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr hone)
    nlinarith [dist_nonneg (x := p i) (y := w),dist_nonneg (x := p i) (y := z)]
  refine ⟨w,fun e => (ne_of_lt lose) (congrArg (dist (p i)) e.symm),i,lose,?_⟩
  intro j hj
  have e := eq (p j)
  rw [bot j hj] at e
  nlinarith [mul_pos ha hd,dist_nonneg (x := p j) (y := w),dist_nonneg (x := p j) (y := z)]

theorem certificate :
    (∀ n (p : Fin n → Plane), ∃ z : Plane, ∀ w : Plane, w ≠ z →
      3 * (univ.filter fun i => dist (p i) w ≤ dist (p i) z).card ≤ 2*n) ∧
    (∀ (p : Fin 3 → Plane), AffineIndependent ℝ p → ∀ z : Plane, ∃ w : Plane, w ≠ z ∧
      (∀ j, dist (p j) z ≠ dist (p j) w) ∧ ∀ m : ℕ, 2*m = (univ.filter fun a : Fin 3 × Fin m =>
        dist (p a.1) w < dist (p a.1) z).card) := by
  refine ⟨fun _ => vote, ?_⟩
  intro p hp z
  obtain ⟨w,ne,i,lose,h⟩ := exact_cycle p hp z
  refine ⟨w,ne,?_,fun m => ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; exact lose.ne
    exact (h j hj).ne'
  let S := (univ.erase i) ×ˢ (univ : Finset (Fin m))
  have card : S.card = 2*m := by simp [S]
  rw [← card]
  congr 1
  ext a
  simp only [S,mem_product,mem_erase,mem_univ,and_true,mem_filter,true_and]
  constructor
  · exact h a.1
  · intro win he
    rw [he] at win
    exact lose.not_ge win.le

end Arche.Lessons.Astra.ClaimsHelly1.Vote
