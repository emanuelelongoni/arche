import Mathlib

namespace Arche.Lessons.Linear.EulerRotation

open Matrix Real

variable {n : ℕ}

/-- grp.linear.fixed-vectors-of-orthogonal-matrices. The two determinant
identities are separated by sign, as are the three conclusions. -/
theorem fixedVectors (A : Matrix (Fin n) (Fin n) ℝ)
    (h : A ∈ orthogonalGroup (Fin n) ℝ) :
    (Odd n → A.det = 1 → ∃ x ≠ 0, A *ᵥ x = x) ∧
    (A.det = -1 → ∃ x ≠ 0, A *ᵥ x = -x) ∧
    (Even n → A.det = -1 → ∃ x ≠ 0, A *ᵥ x = x) := by
  have ha := (mem_orthogonalGroup_iff' _ _).mp h
  have key : A.det * (A - 1).det = (-1 : ℝ)^n * (A - 1).det := by
    have e : Aᵀ * (A - 1) = (-(A - 1))ᵀ := by
      rw [mul_sub, ha, mul_one, neg_sub, transpose_sub, transpose_one]
    simpa only [det_mul, det_transpose, det_neg, Fintype.card_fin] using congrArg det e
  have fixed (hz : (A - 1).det = 0) : ∃ x ≠ 0, A *ᵥ x = x := by
    obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
    exact ⟨x, hx, by simpa [sub_mulVec, sub_eq_zero] using he⟩
  refine ⟨fun ho hd => fixed ?_, fun hd => ?_, fun he hd => fixed ?_⟩
  · rw [hd, ho.neg_one_pow] at key
    linarith
  · have e : Aᵀ * (A + 1) = (A + 1)ᵀ := by
      rw [mul_add, ha, mul_one, transpose_add, transpose_one, add_comm]
    have eq := congrArg det e
    rw [det_mul, det_transpose, det_transpose, hd] at eq
    have hz : (A + 1).det = 0 := by linarith
    obtain ⟨x, hx, hzero⟩ := exists_mulVec_eq_zero_iff.mpr hz
    exact ⟨x, hx, eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using hzero)⟩
  · rw [hd, he.neg_one_pow] at key
    linarith

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ
local notation "SO" => specialOrthogonalGroup (Fin 3) ℝ

/-- grp.linear.euler-rotation-theorem, part 1. Unit length means squared dot norm one. -/
theorem fixedUnit (A : M) (h : A ∈ SO) :
    ∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u := by
  obtain ⟨ha, hd⟩ := mem_specialOrthogonalGroup_iff.mp h
  obtain ⟨x, hx, he⟩ := (fixedVectors A ha).1 (by decide) hd
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, by rw [mulVec_smul, he]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, ← sq, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']


/-- grp.linear.rotation-about-a-fixed-unit-vector. The block in a positive frame. -/
noncomputable def rot (t : ℝ) : M :=
  !![1, 0, 0; 0, cos t, -sin t; 0, sin t, cos t]

/-- grp.linear.rotation-about-a-fixed-unit-vector. Classify the stabiliser of e₁.
We use Mathlib's algebraic SO(2) criterion and take the complex argument. -/
private theorem stabiliser (B : M) (h : B ∈ SO)
    (hf : B.col 0 = Pi.single 0 1) : ∃ t, B = rot t := by
  obtain ⟨hb, hd⟩ := mem_specialOrthogonalGroup_iff.mp h
  have ht := (mem_orthogonalGroup_iff' _ _).mp hb
  have hr : Bᵀ.col 0 = Pi.single 0 1 := by
    rw [← mulVec_single_one, ← hf, ← col_mul_eq_mulVec_col, ht, hf]
    exact (mulVec_single_one 1 0).symm.trans (one_mulVec _)
  have f (i : Fin 3) : B i 0 = (Pi.single 0 1 : V) i := congrFun hf i
  have r (i : Fin 3) : B 0 i = (Pi.single 0 1 : V) i := congrFun hr i
  have shape : B = !![1, 0, 0; 0, B 1 1, B 1 2; 0, B 2 1, B 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, r]
  have sub : !![B 1 1, B 1 2; B 2 1, B 2 2] ∈ specialOrthogonalGroup (Fin 2) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    rw [shape] at ht hd
    constructor
    · ext i j
      have e (k l : Fin 3) := congrFun (congrArg (fun T => T k) ht) l
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_succ, one_apply] using e 1 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_succ, one_apply] using e 1 2
      · simpa [Matrix.mul_apply, Fin.sum_univ_succ, one_apply] using e 2 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_succ, one_apply] using e 2 2
    · simpa [det_fin_two, det_fin_three] using hd
  obtain ⟨ha, hb', hc⟩ := of_mem_specialOrthogonalGroup_fin_two_iff.mp sub
  rw [hb', neg_sq] at hc
  let z : ℂ := ⟨B 1 1, B 2 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(B 1 1 * B 1 1 + B 2 1 * B 2 1) = 1
    rw [← sq, ← sq, hc, Real.sqrt_one]
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  refine ⟨z.arg, shape.trans ?_⟩
  rw [rot, Complex.cos_arg hn, Complex.sin_arg, hz, div_one, div_one]
  simp [z, ha, hb']

variable {A P Q : M}

/-- grp.linear.rotation-about-a-fixed-unit-vector. The columns of P are u,v,w.
Membership in SO says precisely that the frame is orthonormal and positive. -/
private theorem normalForm (ha : A ∈ SO) (hp : P ∈ SO)
    (hu : A *ᵥ P.col 0 = P.col 0) : ∃ t, A * P = P * rot t := by
  have ht := (mem_orthogonalGroup_iff' _ _).mp hp.1
  have hi := (mem_orthogonalGroup_iff _ _).mp hp.1
  have hs : Pᵀ ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, transpose_transpose,
      det_transpose]
    exact ⟨ht, hp.2⟩
  have hf : (Pᵀ * (A * P)).col 0 = Pi.single 0 1 := by
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, hu, ← col_mul_eq_mulVec_col, ht,
      ← mulVec_single_one, one_mulVec]
  obtain ⟨t, h⟩ := stabiliser _ ((SO).mul_mem hs ((SO).mul_mem ha hp)) hf
  exact ⟨t, by rw [← h, ← Matrix.mul_assoc, hi, one_mul]⟩

/-- grp.linear.rotation-about-a-fixed-unit-vector, part 4 in frame coordinates. -/
private theorem axis (t : ℝ) (hc : cos t ≠ 1) (y : V) (hy : rot t *ᵥ y = y) :
    y = y 0 • (Pi.single 0 1 : V) := by
  have e := congrFun hy 1
  have f := congrFun hy 2
  simp [rot, mulVec, dotProduct, Fin.sum_univ_succ] at e f
  have h : 2 - 2 * cos t ≠ 0 := by intro h; apply hc; linarith
  have h₁ : y 1 = 0 := by
    apply (mul_eq_zero.mp (show (2 - 2 * cos t) * y 1 = 0 by
      linear_combination (cos t - 1) * e + sin t * f - y 1 * Real.sin_sq_add_cos_sq t)).resolve_left h
  have h₂ : y 2 = 0 := by
    apply (mul_eq_zero.mp (show (2 - 2 * cos t) * y 2 = 0 by
      linear_combination -sin t * e + (cos t - 1) * f - y 2 * Real.sin_sq_add_cos_sq t)).resolve_left h
  funext i
  fin_cases i <;> simp [h₁, h₂]

/-- grp.linear.rotation-about-a-fixed-unit-vector. The two displayed equations. -/
def turns (A P : M) (t : ℝ) : Prop :=
  A *ᵥ P.col 1 = cos t • P.col 1 + sin t • P.col 2 ∧
  A *ᵥ P.col 2 = (-sin t) • P.col 1 + cos t • P.col 2

/-- grp.linear.rotation-about-a-fixed-unit-vector. Read the columns of the block. -/
private theorem columns {t : ℝ} (h : A * P = P * rot t) : turns A P t := by
  constructor <;> rw [← col_mul_eq_mulVec_col, h] <;> funext i <;>
    simp [col_apply, Matrix.mul_apply, Fin.sum_univ_succ, rot] <;> ring

/-- grp.linear.rotation-about-a-fixed-unit-vector. The trace and fixed line. -/
private theorem consequences (hp : P ∈ SO) (hu : A *ᵥ P.col 0 = P.col 0)
    {t : ℝ} (h : A * P = P * rot t) :
    A.trace = 1 + 2 * cos t ∧ (A = 1 ↔ A.trace = 3) ∧
    (A ≠ 1 → cos t ≠ 1 ∧ ∀ x : V, A *ᵥ x = x ↔ ∃ c : ℝ, x = c • P.col 0) := by
  have ht := (mem_orthogonalGroup_iff' _ _).mp hp.1
  have hi := (mem_orthogonalGroup_iff _ _).mp hp.1
  have tr : A.trace = 1 + 2 * cos t := by
    have e := trace_mul_comm (A * P) Pᵀ
    rw [Matrix.mul_assoc, hi, mul_one, h, ← Matrix.mul_assoc, ht, one_mul] at e
    rw [e]
    simp [trace, rot, Fin.sum_univ_succ]
    ring
  have iden (hc : cos t = 1) : A = 1 := by
    have hs : sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hr : rot t = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rot, hc, hs]
    have e := congrArg (fun T => T * Pᵀ) h
    simpa [hr, Matrix.mul_assoc, hi] using e
  refine ⟨tr, ⟨fun ha => by simp [ha], fun he => iden (by linarith)⟩, fun ha =>
    ⟨mt iden ha, fun x => ⟨fun hx => ?_, ?_⟩⟩⟩
  · have hy : rot t *ᵥ Pᵀ *ᵥ x = Pᵀ *ᵥ x := by
      have e : Pᵀ * A = rot t * Pᵀ := by
        calc
          _ = Pᵀ * (A * P) * Pᵀ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hi, mul_one]
          _ = _ := by rw [h, ← Matrix.mul_assoc, ht, one_mul]
      rw [mulVec_mulVec, ← e, ← mulVec_mulVec, hx]
    have e := congrArg (fun y => P *ᵥ y) (axis t (mt iden ha) _ hy)
    exact ⟨(Pᵀ *ᵥ x) 0, by simpa only [mulVec_mulVec, hi, one_mulVec, mulVec_smul,
      mulVec_single_one] using e⟩
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hu]

/-- grp.linear.rotation-about-a-fixed-unit-vector, part 2. A change of positive
frame fixing the first column commutes with the rotation block. -/
private theorem changeFrame (hp : P ∈ SO) (hq : Q ∈ SO) (hu : Q.col 0 = P.col 0)
    {t : ℝ} (h : A * P = P * rot t) : A * Q = Q * rot t := by
  have ht := (mem_orthogonalGroup_iff' _ _).mp hp.1
  have hi := (mem_orthogonalGroup_iff _ _).mp hp.1
  have hs : Pᵀ ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, transpose_transpose,
      det_transpose]
    exact ⟨ht, hp.2⟩
  have hf : (Pᵀ * Q).col 0 = Pi.single 0 1 := by
    rw [col_mul_eq_mulVec_col, hu, ← col_mul_eq_mulVec_col, ht,
      ← mulVec_single_one, one_mulVec]
  obtain ⟨r, hr⟩ := stabiliser _ ((SO).mul_mem hs hq) hf
  have comm : rot r * rot t = rot t * rot r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  have eq : Q = P * rot r := by rw [← hr, ← Matrix.mul_assoc, hi, one_mul]
  rw [eq, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← comm, Matrix.mul_assoc]

/-- grp.linear.rotation-about-a-fixed-unit-vector, part 2. The displayed
equations determine the angle modulo a full turn. -/
private theorem uniqueAngle (hp : P ∈ SO) {t s : ℝ} (h : A * P = P * rot t)
    (hs : turns A P s) : ∃ k : ℤ, k * (2 * π) = s - t := by
  have ht := (mem_orthogonalGroup_iff' _ _).mp hp.1
  have e : (P * rot t).col 1 = (P * rot s).col 1 := by
    rw [← h, col_mul_eq_mulVec_col, hs.1]
    funext i
    simp [col_apply, Matrix.mul_apply, Fin.sum_univ_succ, rot]
    ring
  have he := congrArg (fun y => Pᵀ *ᵥ y) e
  simp only [← col_mul_eq_mulVec_col, ← Matrix.mul_assoc, ht, one_mul] at he
  have hc : cos t = cos s := congrFun he 1
  have hn : sin t = sin s := congrFun he 2
  rw [← Real.cos_eq_one_iff, Real.cos_sub, hc, hn]
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- grp.linear.rotation-about-a-fixed-unit-vector, part 5. Reverse u and swap v,w. -/
private theorem reverseFrame (hp : P ∈ SO) {t : ℝ} (h : turns A P t) :
    ∃ Q : M, Q ∈ SO ∧ Q.col 0 = -P.col 0 ∧ Q.col 1 = P.col 2 ∧
      Q.col 2 = P.col 1 ∧ turns A Q (-t) := by
  let D : M := !![-1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hd : D ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.mul_apply, Fin.sum_univ_succ]
    · norm_num [D, det_fin_three]
  have h₀ : (P * D).col 0 = -P.col 0 := by
    funext i
    simp [D, col_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have h₁ : (P * D).col 1 = P.col 2 := by
    funext i
    simp [D, col_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have h₂ : (P * D).col 2 = P.col 1 := by
    funext i
    simp [D, col_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨_, (SO).mul_mem hp hd, h₀, h₁, h₂, ?_⟩
  simp only [turns, h₁, h₂, h.1, h.2, Real.cos_neg, Real.sin_neg, neg_neg]
  exact ⟨add_comm _ _, add_comm _ _⟩

set_option maxHeartbeats 800000 in
/-- grp.linear.rotation-about-a-fixed-unit-vector. Construct a positive frame
directly in coordinates, taking the third column to be the cross product. -/
private theorem frame (u : V) (hu : u ⬝ᵥ u = 1) : ∃ P : M, P ∈ SO ∧ P.col 0 = u := by
  let x := u 0
  let y := u 1
  let z := u 2
  have he : x^2 + y^2 + z^2 = 1 := by
    simp [dotProduct, Fin.sum_univ_succ] at hu
    unfold x y z
    linarith
  by_cases h : x^2 + y^2 = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z * z = 1 := by nlinarith
    refine ⟨!![x, 1, 0; y, 0, z; z, 0, 0], ?_, by funext i; fin_cases i <;> rfl⟩
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hx, hy, Matrix.mul_apply, Fin.sum_univ_succ, hz]
    · simp [hx, hy, det_fin_three, hz]
  let r := √(x^2 + y^2)
  have hr : r ^ 2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have hn : r ≠ 0 := by intro e; apply h; rw [← hr, e]; norm_num
  refine ⟨!![x, -y/r, -z*x/r; y, x/r, -z*y/r; z, 0, r], ?_,
    by funext i; fin_cases i <;> rfl⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> grind
  · simp [det_fin_three]
    field_simp
    grind

/-- grp.linear.rotation-about-a-fixed-unit-vector. The columns of each P are
u,v,w in that order. The angle works simultaneously in every positive frame. -/
def RotationFacts (A : M) (u : V) : Prop :=
  (∃ P : M, P ∈ SO ∧ P.col 0 = u) ∧
  (∀ x : V, u ⬝ᵥ (A *ᵥ x) = u ⬝ᵥ x) ∧
  ((-u) ⬝ᵥ (-u) = 1 ∧ A *ᵥ (-u) = -u) ∧
  ∃ t : ℝ, A.trace = 1 + 2 * cos t ∧ (A = 1 ↔ A.trace = 3) ∧
    (A ≠ 1 → (¬ ∃ k : ℤ, k * (2 * π) = t) ∧
      (∀ x : V, A *ᵥ x = x ↔ ∃ c : ℝ, x = c • u) ∧
      (∀ x : V, x ⬝ᵥ x = 1 → A *ᵥ x = x → x = u ∨ x = -u)) ∧
    ∀ P : M, P ∈ SO → P.col 0 = u →
      A * P = P * rot t ∧ turns A P t ∧
      (∀ s, turns A P s → ∃ k : ℤ, k * (2 * π) = s - t) ∧
      ∃ Q : M, Q ∈ SO ∧ Q.col 0 = -u ∧ Q.col 1 = P.col 2 ∧
        Q.col 2 = P.col 1 ∧ turns A Q (-t)

/-- grp.linear.rotation-about-a-fixed-unit-vector, parts 1–5. -/
theorem rotation (A : M) (ha : A ∈ SO) (u : V) (hu : u ⬝ᵥ u = 1)
    (hf : A *ᵥ u = u) : RotationFacts A u := by
  obtain ⟨P, hp, rfl⟩ := frame u hu
  obtain ⟨t, h⟩ := normalForm ha hp hf
  obtain ⟨tr, hi, line⟩ := consequences hp hf h
  refine ⟨⟨P, hp, rfl⟩, ?_, ⟨by simpa using hu, by rw [mulVec_neg, hf]⟩,
    t, tr, hi, fun hn => ?_, fun Q hq eq => ?_⟩
  · intro x
    have e : Aᵀ *ᵥ P.col 0 = P.col 0 := by
      conv => lhs; arg 2; rw [← hf]
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp ha.1, one_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, e]
  · obtain ⟨hc, hx⟩ := line hn
    refine ⟨mt (Real.cos_eq_one_iff _).mpr hc, hx, fun x he hfix => ?_⟩
    obtain ⟨c, rfl⟩ := (hx x).mp hfix
    rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at he
    rcases (show c = 1 ∨ c = -1 by
      exact or_iff_not_imp_left.mpr fun hne => by
        apply sub_eq_zero.mp
        exact (mul_eq_zero.mp (show (c - 1) * (c - -1) = 0 by nlinarith)).resolve_left
          (sub_ne_zero.mpr hne)) with rfl | rfl <;> simp
  · have e := changeFrame hp hq eq h
    refine ⟨e, columns e, fun s => uniqueAngle hq e, ?_⟩
    rw [← eq]
    exact reverseFrame hq (columns e)

/-- grp.linear.euler-rotation-theorem. Part 1 via the determinant argument,
then parts 2–4 for every fixed unit vector. -/
theorem eulerRotation (A : M) (ha : A ∈ SO) :
    (∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u) ∧
    ∀ u : V, u ⬝ᵥ u = 1 → A *ᵥ u = u → RotationFacts A u :=
  ⟨fixedUnit A ha, rotation A ha⟩

/-- grp.linear.false-special-orthogonal-matrices-fix-a-vector.witness.
The negative identity in every even dimension. -/
theorem negIdentity (hn : Even n) :
    (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ specialOrthogonalGroup (Fin n) ℝ ∧
    ∀ x : Fin n → ℝ, (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x → x = 0 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨⟨by simp, by rw [det_neg, Fintype.card_fin, hn.neg_one_pow, det_one, one_mul]⟩, ?_⟩
  intro x hx
  rw [neg_mulVec, one_mulVec] at hx
  funext i
  have he : -x i = x i := congrFun hx i
  change x i = 0
  linarith

end Arche.Lessons.Linear.EulerRotation
