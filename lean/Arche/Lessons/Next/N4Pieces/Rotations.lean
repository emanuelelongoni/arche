import Arche.Lessons.Linear.EulerRotation
import Arche.Lessons.Next.N4Pieces.SmallCommute

/-!
# The rotations of space

Certifies `top.connected.eg-rotations`. Euler's theorem, which the prose cites, is taken from
`Arche.Lessons.Linear.EulerRotation`; that a discrete normal subgroup is central is part (b) of
`top.connected.group`, from the file `Group`.
-/

namespace Arche.Lessons.Next.N4Pieces.Rotations

open Topology Set Matrix Real unitInterval
open Arche.Lessons.Linear Arche.Lessons.Next.N4Pieces.SmallCommute

/-- The group `SO(3)` of the real `3 × 3` matrices with `AᵀA = 1` and `det A = 1`, with the topology
of the nine entries. -/
abbrev SO3 := specialOrthogonalGroup (Fin 3) ℝ

/-- Multiplication and inversion, which is transposition, are continuous. -/
instance : IsTopologicalGroup SO3 where
  continuous_mul := (continuous_subtypeVal.comp continuous_fst |>.mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_inv := (continuous_subtypeVal (p := (· ∈ SO3))).star.subtype_mk _

/-- The rotation by the angle `t` about the first axis. -/
noncomputable def about (t : ℝ) : SO3 := ⟨EulerRotation.rot t, by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [EulerRotation.rot, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [sin_sq_add_cos_sq t]
  · simp [EulerRotation.rot, det_fin_three]
    nlinarith [sin_sq_add_cos_sq t]⟩

/-- The entries are continuous functions of the angle. -/
theorem continuous_about : Continuous about := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [EulerRotation.rot] <;> fun_prop

theorem about_zero : about 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [about, EulerRotation.rot]

/-- Euler's theorem: each `A` is a rotation about some axis, the first column of a matrix `P` in
`SO(3)`, through some angle `t`. -/
theorem euler (A : SO3) : ∃ (P : SO3) (t : ℝ), A = P * about t * P⁻¹ := by
  obtain ⟨⟨u, hu, hA⟩, facts⟩ := EulerRotation.eulerRotation A.1 A.2
  obtain ⟨⟨P, hP, hPu⟩, -, -, t, -, -, -, frames⟩ := facts u hu hA
  refine ⟨⟨P, hP⟩, t, eq_mul_inv_of_mul_eq (Subtype.ext ?_)⟩
  exact (frames P hP hPu).1

/-- It is in one piece. Let the angle go from `t` to `0` and keep the axis. -/
theorem path_connected : PathConnectedSpace SO3 := by
  have to_one (A : SO3) : Joined A 1 := by
    obtain ⟨P, t, rfl⟩ := euler A
    refine ⟨{ toFun := fun s : I => P * about ((1 - (s : ℝ)) * t) * P⁻¹
              continuous_toFun := ?_, source' := by simp, target' := by simp [about_zero] }⟩
    exact (continuous_const.mul (continuous_about.comp (by fun_prop))).mul continuous_const
  exact ⟨⟨1⟩, fun A B => (to_one A).trans (to_one B).symm⟩

/-- Every unit vector `v` is `Au` for some rotation `A`. -/
theorem moves {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∃ A : SO3, A.1 *ᵥ u = v := by
  obtain ⟨P, hP, rfl⟩ := EulerRotation.frame u hu
  obtain ⟨Q, hQ, rfl⟩ := EulerRotation.frame v hv
  refine ⟨⟨Q, hQ⟩ * (⟨P, hP⟩ : SO3)⁻¹, ?_⟩
  have e : ((⟨Q, hQ⟩ * (⟨P, hP⟩ : SO3)⁻¹ : SO3) * ⟨P, hP⟩ : SO3) = ⟨Q, hQ⟩ := by group
  have e' := congrArg (fun A : SO3 => A.1.col 0) e
  rw [← col_mul_eq_mulVec_col]
  exact e'

/-- A discrete normal subgroup has one element. Its elements `B` commute with all rotations, and
`Bu = u` for some unit vector `u`, so `B(Au) = A(Bu) = Au` for all `A`. Hence `B` fixes every unit
vector. -/
theorem discrete_normal (N : Subgroup SO3) [N.Normal] [DiscreteTopology N] : N = ⊥ := by
  have := path_connected
  refine (Subgroup.eq_bot_iff_forall N).mpr fun B hB => ?_
  have commutes (A : SO3) : A * B = B * A := Group.central N A hB
  obtain ⟨u, hu, hBu⟩ := (EulerRotation.eulerRotation B.1 B.2).1
  have fixes (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) : B.1 *ᵥ v = v := by
    obtain ⟨A, rfl⟩ := moves hu hv
    calc B.1 *ᵥ (A.1 *ᵥ u) = (B * A).1 *ᵥ u := mulVec_mulVec _ _ _
      _ = (A * B).1 *ᵥ u := by rw [commutes A]
      _ = A.1 *ᵥ (B.1 *ᵥ u) := (mulVec_mulVec _ _ _).symm
      _ = A.1 *ᵥ u := by rw [hBu]
  apply Subtype.ext
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [fixes _ (by simp)]
  exact (one_mulVec _).symm

/-- The rotation of the plane by `120` degrees. -/
noncomputable def third : O2 := turn (2 * π / 3)

theorem third_order : orderOf third = 3 := by
  have ne := turn_ne_inv (t := 2 * π / 3) (by positivity) (by linarith [pi_pos])
  refine orderOf_eq_prime ?_ fun h => ne ?_
  · rw [pow_succ, pow_two, third, ← turn_add, ← turn_add,
      show 2 * π / 3 + 2 * π / 3 + 2 * π / 3 = 2 * π by ring, ← turn_zero]
    apply Subtype.ext
    simp [turn]
  · change third⁻¹ = third
    rw [h, inv_one]

/-- The rotations by `0`, `120` and `240` degrees. -/
theorem three_elements : (Subgroup.zpowers third : Set O2) =
    {turn 0, turn (2 * π / 3), turn (4 * π / 3)} := by
  have square : third ^ 2 = turn (4 * π / 3) := by
    rw [pow_two, third, ← turn_add]
    congr 1
    ring
  have fin : IsOfFinOrder third := orderOf_pos_iff.mp (by rw [third_order]; norm_num)
  ext A
  rw [SetLike.mem_coe, fin.mem_zpowers_iff_mem_range_orderOf, third_order, ← square, turn_zero]
  simp only [Finset.mem_image, Finset.mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    interval_cases n
    · exact .inl (pow_zero _)
    · exact .inr (.inl (pow_one _))
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, pow_zero _⟩
    · exact ⟨1, by norm_num, pow_one _⟩
    · exact ⟨2, by norm_num, rfl⟩

/-- They form a normal subgroup: a rotation commutes with `r` and a reflection changes `r` into
`r⁻¹`. -/
theorem three_normal : (Subgroup.zpowers third).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rw [← conj_zpow]
  refine Subgroup.zpow_mem _ ?_ k
  rcases det_values g with h | h
  · obtain ⟨t, rfl⟩ := rotation_of_det h
    rw [third, turn_comm, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers third
  · rw [third, reflect h]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers third)

/-- The determinant is continuous and has only the values `1` and `-1`, so it is constant along a
continuous map from a connected space to `O(2)`. -/
theorem det_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → O2}
    (hf : Continuous f) (x y : X) : (f x).1.det = (f y).1.det := by
  have image : IsPreconnected (range fun z => (f z).1.det) :=
    isPreconnected_range (continuous_det.comp hf)
  have zero (a b : X) (ha : (f a).1.det = -1) (hb : (f b).1.det = 1) : False := by
    obtain ⟨z, hz⟩ := image.Icc_subset ⟨a, ha⟩ ⟨b, hb⟩ (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
    have hz : (f z).1.det = 0 := hz
    rcases det_values (f z) with h | h <;> rw [h] at hz <;> norm_num at hz
  rcases det_values (f x) with hx | hx <;> rcases det_values (f y) with hy | hy
  · rw [hx, hy]
  · exact (zero y x hy hx).elim
  · exact (zero x y hx hy).elim
  · rw [hx, hy]

/-- Certifies `top.connected.eg-rotations`. `SO(3)` is path connected, hence connected, and a normal
subgroup that is discrete, for example a finite one, has only one element. In `O(2)` the rotations by
`0`, `120` and `240` degrees form a discrete normal subgroup with three elements. For every
reflection `s` and the rotation `r` by `120` degrees `srs⁻¹ = r⁻¹` is the rotation by `240` degrees,
and `r` does not commute with `s`. The determinant is continuous with exactly the values `1` and
`-1`, `O(2)` is not connected, and no path leads from `1` to a reflection. -/
theorem rotations_of_space :
    (PathConnectedSpace SO3 ∧ ConnectedSpace SO3) ∧
    ((∀ N : Subgroup SO3, N.Normal → DiscreteTopology N → N = ⊥) ∧
      ∀ N : Subgroup SO3, N.Normal → Finite N → N = ⊥) ∧
    ((∃ N : Subgroup O2, (N : Set O2) = {turn 0, turn (2 * π / 3), turn (4 * π / 3)} ∧
        N.Normal ∧ Nat.card N = 3 ∧ DiscreteTopology N) ∧
      (∀ s : O2, s.1.det = -1 →
        s * turn (2 * π / 3) * s⁻¹ = (turn (2 * π / 3))⁻¹ ∧
        (turn (2 * π / 3))⁻¹ = turn (4 * π / 3) ∧
        turn (2 * π / 3) * s ≠ s * turn (2 * π / 3) ∧ ¬ Joined (1 : O2) s) ∧
      Continuous (fun A : O2 => A.1.det) ∧ range (fun A : O2 => A.1.det) = {1, -1} ∧
      ¬ ConnectedSpace O2) := by
  have card : Nat.card (Subgroup.zpowers third) = 3 := by rw [Nat.card_zpowers, third_order]
  have finite : Finite (Subgroup.zpowers third) := Nat.finite_of_card_ne_zero (by rw [card]; simp)
  have connected : ConnectedSpace SO3 := by
    have := path_connected
    infer_instance
  refine ⟨⟨path_connected, connected⟩, ⟨fun N _ _ => discrete_normal N,
    fun N _ _ => discrete_normal N⟩, ⟨_, three_elements, three_normal, card, inferInstance⟩,
    fun s hs => ?_, continuous_det, ?_, fun _ => ?_⟩
  · have conj := reflect hs (2 * π / 3)
    have ne := turn_ne_inv (t := 2 * π / 3) (by positivity) (by linarith [pi_pos])
    refine ⟨conj, ?_, fun h => ne (conj.symm.trans (mul_inv_eq_iff_eq_mul.mpr h.symm)), ?_⟩
    · rw [← turn_neg, show 4 * π / 3 = -(2 * π / 3) + 2 * π by ring]
      apply Subtype.ext
      simp [turn]
    · rintro ⟨γ⟩
      have e := det_constant γ.continuous 0 1
      rw [γ.source, γ.target, hs] at e
      norm_num at e
  · ext x
    constructor
    · rintro ⟨A, rfl⟩
      exact det_values A
    · rintro (rfl | rfl)
      · exact ⟨1, det_one⟩
      · exact ⟨mirror, det_mirror⟩
  · have e := det_constant continuous_id (1 : O2) mirror
    rw [id, id, det_mirror] at e
    norm_num at e

end Arche.Lessons.Next.N4Pieces.Rotations
