import Arche.Lessons.Polytopes.DehnEdge

/-! The value of `D` for a cube. -/

open Set Module Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Polytopes.DehnCube
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 DehnAngle DehnLocal
  DehnInvariant DehnEdge

/-- The cube `[0,s]³`. -/
def cube (s : ℝ) : Set Space := {x | ∀ i, 0 ≤ x i ∧ x i ≤ s}

/-- The coordinate as a linear function. -/
noncomputable def co (i : Fin 3) : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap

lemma co_apply (i : Fin 3) (v : Space) : co i v = v i := rfl

noncomputable def wa : Fin 3 ⊕ Fin 3 → Space →ₗ[ℝ] ℝ := Sum.elim (fun i => -co i) co

def wb (s : ℝ) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 0) fun _ => s

lemma cube_eq (s : ℝ) : cube s = poly wa (wb s) := by
  ext x
  constructor
  · rintro h (i | i)
    · exact neg_nonpos.mpr (h i).1
    · exact (h i).2
  · exact fun h i => ⟨neg_nonpos.mp (h (.inl i)), h (.inr i)⟩

lemma cube_polytope (s : ℝ) : IsPolytope (cube s) := by
  refine (twoDescriptions _).1.mpr ⟨?_, by rw [cube_eq]; exact isPolyhedron_poly _ _⟩
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := √(3 * s ^ 2))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]
  have le (i : Fin 3) : ‖x i‖ ^ 2 ≤ s ^ 2 := by
    rw [norm_of_nonneg (hx i).1]
    exact pow_le_pow_left₀ (hx i).1 (hx i).2 2
  linarith [le 0, le 1, le 2]

private lemma others : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j ∧
    ∀ l, l = i ∨ l = j ∨ l = k := by decide

/-- Step 4. All angles at the edges of a cube are `π / 2`. -/
lemma cube_angle {s : ℝ} (hs : 0 < s) {e : Set Space} (he : IsFace (cube s) e) (one : dim e = 1) :
    edgeAngle (cube s) e = π / 2 := by
  obtain ⟨x, hx⟩ := inner_nonempty (cube_polytope s) he
  rw [edgeAngle_eq (cube_polytope s) he hx]
  have xP := he.subset hx.1
  rw [cube_eq] at he hx xP ⊢
  rw [(mem_innerPart_iff he xP).mp hx, dim, span_wall xP] at one
  have low (i) : Sum.inl i ∈ tight wa (wb s) x ↔ x i = 0 := neg_eq_zero
  have high (i) : Sum.inr i ∈ tight wa (wb s) x ↔ x i = s := Iff.rfl
  -- the directions of the edge: the fixed coordinates are `0`
  have dir (v : Space) : v ∈ dirs wa (tight wa (wb s) x) ↔ ∀ i, x i = 0 ∨ x i = s → v i = 0 := by
    constructor
    · rintro h i (k | k)
      · exact neg_eq_zero.mp (h (.inl i) ((low i).mpr k))
      · exact h (.inr i) ((high i).mpr k)
    · rintro h (i | i) k
      · exact neg_eq_zero.mpr (h i (.inl ((low i).mp k)))
      · exact h i (.inr ((high i).mp k))
  let E : Fin 3 → Space := fun i => EuclideanSpace.single i 1
  have EE (i j) : E i j = if j = i then 1 else 0 := by simp [E]
  -- exactly one coordinate is free
  obtain ⟨k, hk⟩ : ∃ k, ¬ (x k = 0 ∨ x k = s) := by
    by_contra! all
    have : dirs wa (tight wa (wb s) x) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
      ext i
      exact (dir v).mp hv i (all i)
    rw [this, finrank_bot] at one
    exact zero_ne_one one
  have mk : E k ∈ dirs wa (tight wa (wb s) x) := (dir _).mpr fun i hi => by
    rw [EE, ite_eq_right fun e : i = k => hk (e ▸ hi)]
  have fixed (j) (hj : j ≠ k) : x j = 0 ∨ x j = s := by
    by_contra n
    have mj : E j ∈ dirs wa (tight wa (wb s) x) := (dir _).mpr fun i hi => by
      rw [EE, ite_eq_right fun e : i = j => n (e ▸ hi)]
    have ne : (⟨E k, mk⟩ : dirs wa (tight wa (wb s) x)) ≠ 0 := fun z => by
      have := congrArg (fun v : Space => v k) (congrArg Subtype.val z)
      simp [E] at this
    obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one one ne ⟨E j, mj⟩
    have := congrArg (fun v : Space => v j) (congrArg Subtype.val ht)
    simp [E, hj] at this
  obtain ⟨i, j, ik, jk, ij, all⟩ : ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k :=
    others k
  -- the direction into the cube
  let σ : Fin 3 → ℝ := fun i => if x i = 0 then 1 else -1
  have σσ (i) : σ i * σ i = 1 := by
    simp only [σ]
    split_ifs <;> norm_num
  have into (l) (hl : l ≠ k) (v : Space) : 0 ≤ σ l * v l ↔
      ((x l = 0 → 0 ≤ v l) ∧ (x l = s → v l ≤ 0)) := by
    rcases fixed l hl with z | z
    · simp [σ, z, hs.ne]
    · simp [σ, z, hs.ne']
  have eq : cone wa (tight wa (wb s) x) = {v | 0 ≤ (σ i • co i) v ∧ 0 ≤ (σ j • co j) v} := by
    ext v
    change _ ↔ 0 ≤ σ i * v i ∧ 0 ≤ σ j * v j
    rw [into i ik, into j jk]
    constructor
    · intro h
      exact ⟨⟨fun z => neg_nonpos.mp (h (.inl i) ((low i).mpr z)), fun z => h (.inr i) z⟩,
        ⟨fun z => neg_nonpos.mp (h (.inl j) ((low j).mpr z)), fun z => h (.inr j) z⟩⟩
    · rintro ⟨h1, h2⟩ (l | l) m
      · have m := (low l).mp m
        refine neg_nonpos.mpr ?_
        rcases all l with rfl | rfl | rfl
        · exact h1.1 m
        · exact h2.1 m
        · exact (hk (.inl m)).elim
      · have m := (high l).mp m
        rcases all l with rfl | rfl | rfl
        · exact h1.2 m
        · exact h2.2 m
        · exact (hk (.inr m)).elim
  have dot (a b : Fin 3) (r t : ℝ) (n : a ≠ b) : ⟪r • E a, t • E b⟫ = 0 := by
    simp [E, inner_smul_left, inner_smul_right, n, EuclideanSpace.inner_single_left]
  have dot' (a b : Fin 3) (r : ℝ) (n : a ≠ b) : ⟪r • E a, E b⟫ = 0 := by
    simpa using dot a b r 1 n
  have ev (a b : Fin 3) (r : ℝ) : (r • E a) b = if b = a then r else 0 := by
    change r * E a b = _
    rw [EE]
    split_ifs <;> simp
  rw [angle_wedge xP (σ i • co i) (σ j • co j) (e := E k) (p := σ i • E i) (q := σ j • E j) eq
    (fun z => by have := congrArg (fun v : Space => v k) z; simp [E] at this)
    (dot' i k _ ik) (dot' j k _ jk)]
  · exact InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mp (dot i j _ _ ij)
  all_goals
    simp only [LinearMap.smul_apply, co_apply, ev, EE, smul_eq_mul]
    simp [ik, jk, ij, ij.symm, σσ]

/-- Step 4. For a cube `D = 0`. -/
lemma cube_value {s : ℝ} (hs : 0 < s) {f : ℝ →ₗ[ℚ] ℚ} (zero : f π = 0) : D f (cube s) = 0 := by
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨he, one⟩ := (mem_edges (cube_polytope s)).mp he
  have : f (π / 2) + f (π / 2) = 0 := by rw [← map_add, add_halves, zero]
  rw [cube_angle hs he one, show f (π / 2) = 0 by linarith, Rat.cast_zero, mul_zero]

end Arche.Lessons.Polytopes.DehnCube
