import Arche.Lessons.Fibrations.Turns

/-! The full turn in an arbitrary plane, for top.fibrations.rotation-groups.proof. The turn in the
plane of two orthonormal vectors is conjugate, by an orthogonal matrix, to the turn in the plane of
the last two coordinates. -/

namespace Arche.Lessons.Fibrations.PlaneTurns
open Set Topology Matrix Boundary Sequence Consequences Frames Turns
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ}

/-- The matrix that turns the plane of the orthonormal vectors `u`, `v` by the angle `θ` and fixes
the vectors at right angles to `u` and `v`. -/
def turnMat (u v : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + ((Real.cos θ - 1) • (vecMulVec u u + vecMulVec v v) +
    Real.sin θ • (vecMulVec v u - vecMulVec u v))

lemma turnMat_mulVec (u v w : Fin n → ℝ) (θ : ℝ) : turnMat u v θ *ᵥ w =
    w + ((Real.cos θ - 1) • ((u ⬝ᵥ w) • u + (v ⬝ᵥ w) • v) +
      Real.sin θ • ((u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u)) := by
  simp [turnMat, add_mulVec, smul_mulVec, sub_mulVec, vecMulVec_mulVec]

/-- The turn sends `u` to `cos θ u + sin θ v` and `v` to `- sin θ u + cos θ v`, and it fixes the
vectors at right angles to both. -/
lemma turnMat_spec {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (h : u ⬝ᵥ v = 0) (θ : ℝ) :
    turnMat u v θ *ᵥ u = Real.cos θ • u + Real.sin θ • v ∧
    turnMat u v θ *ᵥ v = -Real.sin θ • u + Real.cos θ • v ∧
    ∀ w, u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 → turnMat u v θ *ᵥ w = w := by
  have h' : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, h]
  refine ⟨?_, ?_, fun w h1 h2 => ?_⟩
  · rw [turnMat_mulVec, hu, h']
    module
  · rw [turnMat_mulVec, hv, h]
    module
  · rw [turnMat_mulVec, h1, h2]
    module

lemma conj_turnMat {P : Matrix (Fin n) (Fin n) ℝ} (hP : P * Pᵀ = 1) (u v : Fin n → ℝ) (θ : ℝ) :
    P * turnMat u v θ * Pᵀ = turnMat (P *ᵥ u) (P *ᵥ v) θ := by
  have e (a b : Fin n → ℝ) : P * vecMulVec a b * Pᵀ = vecMulVec (P *ᵥ a) (P *ᵥ b) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  simp only [turnMat, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, e,
    mul_one, hP]

/-- The last but one and the last coordinate vector. -/
def last (n : ℕ) : Fin 2 → Fin (n + 2) := Fin.natAdd n

lemma full_turnMat (n : ℕ) (θ : ℝ) : (full n θ).1 =
    turnMat (Pi.single (last n 0) 1) (Pi.single (last n 1) 1) θ := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [full, QuaternionCover.rot, turnMat, last, vecMulVec_apply]
  | succ n ih =>
    change blk _ = _
    rw [ih]
    have h (a : Fin 2) : last (n + 1) a = (last n a).succ := by
      ext
      simp [last]
      omega
    ext i j
    rw [h, h]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [blk, turnMat, vecMulVec_apply, Matrix.one_apply, Pi.single_apply, Fin.succ_ne_zero,
        (Fin.succ_ne_zero _).symm]

/-- Two orthonormal vectors. -/
def Pair (u v : Fin n → ℝ) : Prop := u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0

/-- Two orthonormal vectors are the last two columns of an orthogonal matrix. -/
lemma exists_frame {u v : Fin (n + 2) → ℝ} (h : Pair u v) :
    ∃ P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, P * Pᵀ = 1 ∧
      P *ᵥ Pi.single (last n 0) 1 = u ∧ P *ᵥ Pi.single (last n 1) 1 = v := by
  obtain ⟨hu, hv, huv⟩ := h
  have ne : last n 0 ≠ last n 1 := fun h => by simp [last, Fin.ext_iff] at h
  let w : Fin (n + 2) → Frames.E ℝ (n + 2) :=
    Function.update (fun _ => WithLp.toLp 2 v) (last n 0) (WithLp.toLp 2 u)
  have w0 : w (last n 0) = WithLp.toLp 2 u := Function.update_self ..
  have w1 : w (last n 1) = WithLp.toLp 2 v := Function.update_of_ne ne.symm ..
  have ip (a b : Fin (n + 2) → ℝ) :
      inner ℝ (WithLp.toLp 2 a : Frames.E ℝ (n + 2)) (WithLp.toLp 2 b) = a ⬝ᵥ b := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hw : Orthonormal ℝ (({last n 0, last n 1} : Set (Fin (n + 2))).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [domRestrict_apply, Subtype.mk.injEq]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [w0, ip, hu, ite_eq_left rfl]
    · rw [w0, w1, ip, huv, ite_eq_right ne]
    · rw [w0, w1, ip, dotProduct_comm, huv, ite_eq_right ne.symm]
    · rw [w1, ip, hv, ite_eq_left rfl]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hP := mem_unitaryGroup_iff.1 (mat_unitary b.orthonormal)
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hP
  refine ⟨mat b, hP, ?_, ?_⟩
  · rw [mulVec_single_one]
    funext i
    change b (last n 0) i = u i
    rw [hb _ (.inl rfl), w0]
  · rw [mulVec_single_one]
    funext i
    change b (last n 1) i = v i
    rw [hb _ (.inr rfl), w1]

lemma conj_mem {P A : Matrix (Fin n) (Fin n) ℝ} (hP : P * Pᵀ = 1) (hA : A ∈ G ℝ n) :
    P * A * Pᵀ ∈ G ℝ n := by
  have hP' : P ∈ unitaryGroup (Fin n) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hP]
  have h : Pᵀ = star P := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [h]
    exact mul_mem (mul_mem hP' hA.1) (Unitary.star_mem hP')
  · rw [det_mul, det_mul, (mem_specialUnitaryGroup_iff.1 hA).2, mul_one, ← det_mul, hP, det_one]

lemma two_le {u v : Fin n → ℝ} (h : Pair u v) : ∃ m, n = m + 2 := by
  obtain ⟨hu, hv, huv⟩ := h
  rcases n with _ | _ | m
  · simp at hu
  · have one (a b : Fin (0 + 1) → ℝ) : a ⬝ᵥ b = a 0 * b 0 := Fin.sum_univ_one _
    rw [one] at hu hv huv
    rcases mul_eq_zero.1 huv with h | h <;> simp [h] at hu hv
  · exact ⟨m, rfl⟩

lemma turnMat_mem {u v : Fin n → ℝ} (h : Pair u v) (θ : ℝ) : turnMat u v θ ∈ G ℝ n := by
  obtain ⟨m, rfl⟩ := two_le h
  obtain ⟨P, hP, rfl, rfl⟩ := exists_frame h
  rw [← conj_turnMat hP, ← full_turnMat]
  exact conj_mem hP (full m θ).2

/-- The full turn in the plane of `u` and `v`, as a loop in `SO(n)`. -/
def planeLoop {u v : Fin n → ℝ} (h : Pair u v) : Ω^ (Fin 1) (G ℝ n) 1 :=
  ⟨⟨fun t => ⟨turnMat u v (2 * Real.pi * t 0), turnMat_mem h _⟩,
    Continuous.subtype_mk (by unfold turnMat; fun_prop) _⟩, by
    rintro t ⟨i, hi⟩
    obtain rfl := Subsingleton.elim i 0
    refine Subtype.ext ?_
    rcases hi with h | h <;> simp [turnMat, h]⟩

/-- For `n ≥ 3` the full turn in a plane represents an element that is not trivial. -/
theorem planeLoop_ne (hn : 3 ≤ n) {u v : Fin n → ℝ} (h : Pair u v) : cl (planeLoop h) ≠ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨P, hP, hu, hv⟩ := exists_frame h
  have hP' : Pᵀ * P = 1 := mul_eq_one_comm.1 hP
  -- the conjugation with `P⁻¹` maps the loop to the full turn of the last two coordinates
  have hc (A : G ℝ (m + 3)) : Pᵀ * A.1 * P ∈ G ℝ (m + 3) := by
    have := conj_mem (P := Pᵀ) (by rwa [transpose_transpose]) A.2
    rwa [transpose_transpose] at this
  let c : C(G ℝ (m + 3), G ℝ (m + 3)) := ⟨fun A => ⟨Pᵀ * A.1 * P, hc A⟩, Continuous.subtype_mk
    ((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul continuous_const) hc⟩
  have c1 : c 1 = 1 := Subtype.ext (by
    change Pᵀ * 1 * P = 1
    rw [mul_one, hP'])
  intro h0
  refine (largeRotations m).2.1 ?_
  have : cl (fullLoop (m + 1)) = HomotopyGroup.map c c1 (cl (planeLoop h)) := by
    refine congrArg cl (GenLoop.ext _ _ fun t => Subtype.ext ?_)
    change (full (m + 1) _).1 = Pᵀ * turnMat u v _ * P
    rw [← hu, ← hv, ← conj_turnMat hP, ← full_turnMat, ← mul_assoc, ← mul_assoc, hP', one_mul,
      mul_assoc _ Pᵀ, hP', mul_one]
  rw [this, h0]
  exact HomotopyGroup.map_one _ _

end
end Arche.Lessons.Fibrations.PlaneTurns
