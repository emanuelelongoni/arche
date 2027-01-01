import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundBase

/-! Average the ordinary Euclidean square over the finite group, then normalize. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.RoundStart

open Shared RoundBase Matrix Module
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

/-- Record every coordinate of every image. The identity block guarantees injectivity. -/
private def images (G : Subgroup (IntGL n)) [Fintype G] :
    Vec n →ₗ[ℝ] EuclideanSpace ℝ (G × Fin n) where
  toFun x := WithLp.toLp 2 fun i => linAct i.1.val x i.2
  map_add' x y := by
    ext i
    simp [linAct, Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [linAct, Matrix.mulVec_smul]

private theorem images_injective (G : Subgroup (IntGL n)) [Fintype G] :
    Function.Injective (images G) := by
  intro x y he
  ext i
  have eq : linAct (1 : IntGL n) x i = linAct 1 y i :=
    congrArg (fun v : EuclideanSpace ℝ (G × Fin n) => v (1, i)) he
  simpa only [linAct_one] using eq

private theorem images_sq (G : Subgroup (IntGL n)) [Fintype G] (x : Vec n) :
    ‖images G x‖ ^ 2 = ∑ g : G, ∑ i, ‖linAct g.val x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem average (G : Subgroup (IntGL n)) (hf : Finite G) :
    ∃ T : OrthCoords n, Invariant G T := by
  let _ := Fintype.ofFinite G
  let F := LinearEquiv.ofInjective (images G) (images_injective G)
  have he : finrank ℝ (LinearMap.range (images G)) = n :=
    F.finrank_eq.symm.trans (by simp [Vec])
  let B := (stdOrthonormalBasis ℝ (LinearMap.range (images G))).reindex (finCongr he)
  let T : OrthCoords n := F.trans B.repr.toLinearEquiv
  have hs (x : Vec n) : sqLen T x = ∑ g : G, ∑ i, ‖linAct g.val x i‖ ^ 2 := by
    change ‖B.repr (F x)‖ ^ 2 = _
    rw [B.repr.norm_map]
    exact images_sq G x
  refine ⟨T, fun g hg x => ?_⟩
  rw [hs, hs]
  simp_rw [← linAct_mul]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : G))
    (fun k : G => ∑ i, ‖linAct k.val x i‖ ^ 2)

private theorem shortest (hn : 1 ≤ n) (T : OrthCoords n) :
    ∃ z : ZVec n, z ≠ 0 ∧ ∀ u : ZVec n, u ≠ 0 → ‖T (embedZ z)‖ ≤ ‖T (embedZ u)‖ := by
  let e : ZVec n := fun _ => 1
  have he : e ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
  let A := {z : ZVec n | z ≠ 0 ∧ ‖T (embedZ z)‖ ≤ ‖T (embedZ e)‖}
  have hf : A.Finite := (finite_ball T ‖T (embedZ e)‖).subset fun _ h => h.2
  obtain ⟨z, hz, hm⟩ := hf.toFinset.exists_min_image (fun u => ‖T (embedZ u)‖)
    ⟨e, hf.mem_toFinset.mpr ⟨he, le_rfl⟩⟩
  have h := hf.mem_toFinset.mp hz
  refine ⟨z, h.1, fun u hu => ?_⟩
  by_cases hle : ‖T (embedZ u)‖ ≤ ‖T (embedZ e)‖
  · exact hm u (hf.mem_toFinset.mpr ⟨hu, hle⟩)
  · exact h.2.trans (le_of_not_ge hle)

/-- Step 1. The minimum over nonzero integer vectors is attained and is positive. -/
theorem normalized (hn : 1 ≤ n) (G : Subgroup (IntGL n)) (hf : Finite G) :
    ∃ T : OrthCoords n, Invariant G T ∧ Lower T ∧ (unitPoints T).Nonempty := by
  obtain ⟨A, hA⟩ := average G hf
  obtain ⟨z, hz, hmin⟩ := shortest hn A
  let m := ‖A (embedZ z)‖
  have hm : 0 < m := norm_pos_iff.mpr (A.map_ne_zero_iff.mpr
    (by rw [← embedZ_zero]; exact embedZ_injective.ne hz))
  let T := A.trans (LinearEquiv.smulOfNeZero ℝ _ m⁻¹ (inv_ne_zero hm.ne'))
  have len (x : Vec n) : sqLen T x = (m⁻¹) ^ 2 * sqLen A x := by
    rw [sqLen, sqLen, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), mul_pow]
  refine ⟨T, ?_, ?_, embedZ z, ⟨z, rfl⟩, ?_⟩
  · intro g hg x
    rw [len, len, hA g hg]
  · intro u hu
    rw [len, sqLen, ← mul_pow]
    have h : 1 ≤ m⁻¹ * ‖A (embedZ u)‖ := (one_le_inv_mul₀ hm).mpr (hmin u hu)
    exact one_le_pow₀ h
  · rw [len, sqLen, ← mul_pow, show ‖A (embedZ z)‖ = m from rfl,
      inv_mul_cancel₀ hm.ne', one_pow]

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.RoundStart
