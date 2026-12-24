import Arche.Lessons.Fibrations.RotationGroups
import Arche.Lessons.Fibrations.PiN

/-! x.top.fibrations.combing.solution: a field on the two-sphere would give a rotation for each
point; the three-sphere has three independent fields. -/

namespace Arche.Lessons.Fibrations.Combing
open Set Topology Matrix Boundary Consequences Frames Normalise Quaternion
open scoped unitInterval Topology.Homotopy
noncomputable section

/-- By top.fibrations.pi-n the group `π₂(S²)` is infinite cyclic, so it is not trivial. -/
lemma nontrivial (e : Std 2) : ¬ Subsingleton (π_ 2 (Std 2) e) := fun h => by
  obtain ⟨⟨f, hf⟩, all⟩ := PiN.piN 1 e
  obtain ⟨-, φ, -⟩ := all f hf
  have := φ.symm.injective (h.elim (φ.symm (Multiplicative.ofAdd 1)) (φ.symm 1))
  exact one_ne_zero (congrArg Multiplicative.toAdd this : (1 : ℤ) = 0)

/-- The matrix with the columns `x`, `v`, `x × v`. -/
def frame (x v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![x, v, x ⨯₃ v])ᵀ

/-- For orthonormal `x` and `v` the frame is a rotation. -/
lemma frame_mem {x v : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ v = 1) (h : x ⬝ᵥ v = 0) :
    frame x v ∈ G ℝ 3 := by
  have h' : v ⬝ᵥ x = 0 := by rw [dotProduct_comm, h]
  have hc : x ⨯₃ v ⬝ᵥ x ⨯₃ v = 1 := by rw [cross_dot_cross, hx, hv, h, h']; norm_num
  have a := dot_self_cross x v
  have b := dot_cross_self x v
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · have e (i j : Fin 3) : (star (frame x v) * frame x v) i j =
        ![x, v, x ⨯₃ v] i ⬝ᵥ ![x, v, x ⨯₃ v] j := rfl
    ext i j
    rw [e]
    fin_cases i <;> fin_cases j <;> simp [hx, hv, h, h', hc, a, b, dotProduct_comm (x ⨯₃ v)]
  · rw [frame, det_transpose]
    change Matrix.det ![x, v, x ⨯₃ v] = 1
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation, hc]

/-- Step 1. There is no field without zeros on the two-sphere. -/
theorem two_sphere : ¬ ∃ v : Std 2 → EuclideanSpace ℝ (Fin 3), Continuous v ∧
    ∀ x, v x ≠ 0 ∧ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (v x) = 0 := by
  rintro ⟨v, cv, hv⟩
  let e : Std 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  -- divide the field by its length
  let w : Std 2 → Std 2 := fun x => nor e (v x)
  have cw : Continuous w := nor_continuous e cv fun x => (hv x).1
  have ip (a b : EuclideanSpace ℝ (Fin 3)) : (a : Fin 3 → ℝ) ⬝ᵥ b = inner ℝ a b := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have unit (x : Std 2) : ((x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ (x : _) = 1 := by
    rw [ip, real_inner_self_eq_norm_sq, norm_std, one_pow]
  have perp (x : Std 2) : ((x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ (w x : _) = 0 := by
    rw [ip, nor_val e (hv x).1, inner_smul_right, (hv x).2, mul_zero]
  -- the rotation that belongs to a point
  let s : C(Std 2, G ℝ 3) := ⟨fun x => ⟨frame (x : _) (w x : _), frame_mem (unit x) (unit _) (perp x)⟩, by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have a (i : Fin 3) : Continuous fun x : Std 2 => (x : EuclideanSpace ℝ (Fin 3)) i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal
    have b (i : Fin 3) : Continuous fun x : Std 2 => (w x : EuclideanSpace ℝ (Fin 3)) i :=
      (a i).comp cw
    fin_cases j <;> fin_cases i <;> simp [frame, cross_apply] <;> fun_prop⟩
  have hs (x) : first (s x) = x := Subtype.ext (PiLp.ext fun i => rfl)
  -- the identity of `π₂(S²)` factors through `π₂(SO(3)) = 0`
  have := RotationGroups.rotationGroups.2.2 3 (by norm_num) (s e)
  refine nontrivial e ⟨fun a b => ?_⟩
  have fac := HomotopyGroup.map_map_of_comp_eq_id (N := Fin 2)
    ⟨first, first_continuous⟩ s rfl (hs e) (ContinuousMap.ext hs)
  rw [← fac a, ← fac b]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The quaternions `i`, `j`, `k`. -/
def unit : Fin 3 → ℍ := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Step 2. For `|q| = 1` the quaternions `q, qi, qj, qk` are orthonormal, since the multiplication
by `q` from the left preserves lengths. -/
lemma orthonormal {q : ℍ} (hq : ‖q‖ = 1) :
    Orthonormal ℝ (Fin.cons q fun i => q * unit i : Fin 4 → ℍ) := by
  let L : ℍ →ₗᵢ[ℝ] ℍ := ⟨LinearMap.mulLeft ℝ q, fun x => by
    change ‖q * x‖ = ‖x‖
    rw [norm_mul, hq, one_mul]⟩
  have one : Orthonormal ℝ (Fin.cons 1 unit : Fin 4 → ℍ) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Quaternion.inner_def]
    fin_cases i <;> fin_cases j <;> simp [unit]
  convert one.comp_linearIsometry L using 1
  funext i
  refine Fin.cases ?_ (fun i => rfl) i
  exact (mul_one q).symm

/-- x.top.fibrations.combing.solution. There is no continuous field `v` on `S²` with
`v(x) ≠ 0` and `v(x) ⊥ x` for all `x`. On `S³` there are three such fields that are linearly
independent at each point. -/
theorem combing :
    (¬ ∃ v : Std 2 → EuclideanSpace ℝ (Fin 3), Continuous v ∧
      ∀ x, v x ≠ 0 ∧ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (v x) = 0) ∧
    ∃ v : Fin 3 → Std 3 → EuclideanSpace ℝ (Fin 4), (∀ i, Continuous (v i) ∧
      ∀ x, v i x ≠ 0 ∧ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (v i x) = 0) ∧
      ∀ x, LinearIndependent ℝ fun i => v i x := by
  let T := Quaternion.linearIsometryEquivTuple
  -- the field `q ↦ q i`, and the others
  let v : Fin 3 → Std 3 → EuclideanSpace ℝ (Fin 4) := fun i x => T (T.symm x * unit i)
  have h (x : Std 3) : Orthonormal ℝ (Fin.cons (x : EuclideanSpace ℝ (Fin 4)) fun i => v i x :
      Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
    have hq : ‖T.symm x‖ = 1 := (T.symm.norm_map _).trans (norm_std x)
    convert (orthonormal hq).comp_linearIsometry T.toLinearIsometry using 1
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    exact (T.apply_symm_apply _).symm
  refine ⟨two_sphere, v, fun i => ⟨?_, fun x => ⟨?_, ?_⟩⟩, fun x => ?_⟩
  · exact T.continuous.comp ((T.symm.continuous.comp continuous_subtypeVal).mul continuous_const)
  · have := (h x).ne_zero i.succ
    rwa [Fin.cons_succ] at this
  · have := (h x).inner_eq_zero (Fin.succ_ne_zero i).symm
    rwa [Fin.cons_zero, Fin.cons_succ] at this
  · exact (h x).linearIndependent.comp Fin.succ (Fin.succ_injective _)

end
end Arche.Lessons.Fibrations.Combing
