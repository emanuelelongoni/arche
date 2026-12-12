import Mathlib

namespace Arche.Lessons.Linear.EulerRotation

open Matrix Real

variable {n : ℕ}

/-- grp.linear.fixed-vectors-of-orthogonal-matrices.proof-determinant-of-a-minus-identity.
One determinant equation works for both signs. -/
theorem fixedVectors (A : Matrix (Fin n) (Fin n) ℝ)
    (h : A ∈ orthogonalGroup (Fin n) ℝ) :
    (Odd n → A.det = 1 → ∃ x ≠ 0, A *ᵥ x = x) ∧
    (A.det = -1 → ∃ x ≠ 0, A *ᵥ x = -x) ∧
    (Even n → A.det = -1 → ∃ x ≠ 0, A *ᵥ x = x) := by
  have ha := (mem_orthogonalGroup_iff' _ _).mp h
  -- transpose-identity
  have transposeIdentity (ε : ℝ) (hs : ε = 1 ∨ ε = -1) :
      Aᵀ * (A - ε • 1) = ((-ε) • (A - ε • 1))ᵀ := by
    have sqe : ε * ε = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [mul_sub, Matrix.mul_smul, ha, mul_one, neg_smul, smul_sub, smul_smul,
      sqe, one_smul, neg_sub, transpose_sub, transpose_one, transpose_smul]
  -- determinant-equation (core), grp.linear.determinant-laws
  have determinantEquation (ε : ℝ) (hs : ε = 1 ∨ ε = -1) :
      A.det * (A - ε • 1).det = (-ε)^n * (A - ε • 1).det := by
    simpa only [det_mul, det_transpose, det_smul, Fintype.card_fin] using
      congrArg det (transposeIdentity ε hs)
  -- three-cases
  have threeCases :
      (Odd n → A.det = 1 → (A - (1 : ℝ) • 1).det = 0) ∧
      (A.det = -1 → (A - (-1 : ℝ) • 1).det = 0) ∧
      (Even n → A.det = -1 → (A - (1 : ℝ) • 1).det = 0) := by
    refine ⟨fun ho hd => ?_, fun hd => ?_, fun he hd => ?_⟩
    · have e := determinantEquation 1 (.inl rfl)
      rw [hd, ho.neg_one_pow] at e
      linarith
    · have e := determinantEquation (-1) (.inr rfl)
      rw [hd, neg_neg, one_pow] at e
      linarith
    · have e := determinantEquation 1 (.inl rfl)
      rw [hd, he.neg_one_pow] at e
      linarith
  -- kernel-vector
  have kernelVector (ε : ℝ) (hz : (A - ε • 1).det = 0) :
      ∃ x ≠ 0, A *ᵥ x = ε • x := by
    obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
    exact ⟨x, hx, by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using he⟩
  refine ⟨fun ho hd => ?_, fun hd => ?_, fun he hd => ?_⟩
  · simpa only [one_smul] using kernelVector 1 (threeCases.1 ho hd)
  · simpa only [neg_one_smul] using kernelVector (-1) (threeCases.2.1 hd)
  · simpa only [one_smul] using kernelVector 1 (threeCases.2.2 he hd)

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

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- quoted result: grp.linear.o2-rotations-and-reflections, parts 1 and 3
for the linear isometry used in the plane-block step. -/
private theorem planeAlternatives (C : Plane) (hc : Cᵀ * C = 1) :
    (∃ t : ℝ, C = !![cos t, -sin t; sin t, cos t]) ∨
    (∃ φ : ℝ, C = !![cos (2*φ), sin (2*φ); sin (2*φ), -cos (2*φ)] ∧
      (!![cos (2*φ), sin (2*φ); sin (2*φ), -cos (2*φ)] : Plane).det = -1) := by
  have norm : C 0 0 ^ 2 + C 1 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using
      congrArg (fun T => T 0 0) hc
  have perp : C 0 0 * C 0 1 + C 1 0 * C 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, one_apply] using
      congrArg (fun T => T 0 1) hc
  let z : ℂ := ⟨C 0 0, C 1 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(C 0 0 * C 0 0 + C 1 0 * C 1 0) = 1
    rw [← sq, ← sq, norm, Real.sqrt_one]
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have co : cos z.arg = C 0 0 := by rw [Complex.cos_arg hn, hz, div_one]
  have si : sin z.arg = C 1 0 := by rw [Complex.sin_arg, hz, div_one]
  have b : C 0 1 = -(C 1 0) * C.det := by
    rw [det_fin_two]
    linear_combination C 0 0 * perp - C 0 1 * norm
  have d : C 1 1 = C 0 0 * C.det := by
    rw [det_fin_two]
    linear_combination C 1 0 * perp - C 1 1 * norm
  have e := congrArg det hc
  rw [det_mul, det_transpose, det_one] at e
  rcases mul_eq_zero.mp (show (C.det - 1) * (C.det + 1) = 0 by nlinarith) with h | h
  · left
    refine ⟨z.arg, ?_⟩
    rw [sub_eq_zero.mp h, mul_one] at b d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [co, si, b, d]
  · right
    refine ⟨z.arg / 2, ?_, ?_⟩
    · rw [show C.det = -1 by linarith, mul_neg_one] at b d
      rw [show 2 * (z.arg / 2) = z.arg by ring]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [co, si, b, d]
    · simp [det_fin_two]
      nlinarith [Real.sin_sq_add_cos_sq (2 * (z.arg / 2))]

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
The last part of change-basis also applies to the change between two frames. -/
private theorem blockShape (B : M) (h : B ∈ SO)
    (hf : B.col 0 = Pi.single 0 1) :
    B = !![1, 0, 0; 0, B 1 1, B 1 2; 0, B 2 1, B 2 2] := by
  obtain ⟨hb, _⟩ := mem_specialOrthogonalGroup_iff.mp h
  have ht := (mem_orthogonalGroup_iff' _ _).mp hb
  have hr : Bᵀ.col 0 = Pi.single 0 1 := by
    rw [← mulVec_single_one, ← hf, ← col_mul_eq_mulVec_col, ht, hf]
    exact (mulVec_single_one 1 0).symm.trans (one_mulVec _)
  have f (i : Fin 3) : B i 0 = (Pi.single 0 1 : V) i := congrFun hf i
  have r (i : Fin 3) : B 0 i = (Pi.single 0 1 : V) i := congrFun hr i
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f, r]

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
plane-block (core). Read the lower block of BᵀB and expand det B along row one. -/
private theorem planeBlock (B : M) (h : B ∈ SO)
    (shape : B = !![1, 0, 0; 0, B 1 1, B 1 2; 0, B 2 1, B 2 2]) :
    ∃ t, B = rot t := by
  obtain ⟨hb, hd⟩ := mem_specialOrthogonalGroup_iff.mp h
  have ht := (mem_orthogonalGroup_iff' _ _).mp hb
  let C : Plane := !![B 1 1, B 1 2; B 2 1, B 2 2]
  have sub : Cᵀ * C = 1 ∧ C.det = 1 := by
    unfold C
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
  have isometry : C *ᵥ 0 = 0 ∧ ∀ x y : Fin 2 → ℝ,
      (C *ᵥ x - C *ᵥ y) ⬝ᵥ (C *ᵥ x - C *ᵥ y) = (x - y) ⬝ᵥ (x - y) := by
    refine ⟨mulVec_zero _, fun x y => ?_⟩
    rw [← mulVec_sub, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      sub.1, one_mulVec]
  -- Use the linear form of the quoted isometry theorem.
  rcases planeAlternatives C sub.1 with ⟨t, ht'⟩ | ⟨φ, href, hneg⟩
  · refine ⟨t, shape.trans ?_⟩
    have entry (i j : Fin 2) := congrArg (fun T => T i j) ht'
    rw [rot]
    simp [show B 1 1 = cos t from entry 0 0, show B 1 2 = -sin t from entry 0 1,
      show B 2 1 = sin t from entry 1 0, show B 2 2 = cos t from entry 1 1]
  · have hd' := sub.2
    rw [href, hneg] at hd'
    norm_num at hd'

variable {A P Q : M}

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
change-basis. Pᵀ is P⁻¹, and blockShape applies Bᵀ to the fixed column. -/
private theorem changeBasis (ha : A ∈ SO) (hp : P ∈ SO)
    (hu : A *ᵥ P.col 0 = P.col 0) :
    let B := Pᵀ * (A * P)
    B ∈ SO ∧ B = !![1, 0, 0; 0, B 1 1, B 1 2; 0, B 2 1, B 2 2] := by
  have ht := (mem_orthogonalGroup_iff' _ _).mp hp.1
  have hs : Pᵀ ∈ SO := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, transpose_transpose,
      det_transpose]
    exact ⟨ht, hp.2⟩
  have hf : (Pᵀ * (A * P)).col 0 = Pi.single 0 1 := by
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, hu, ← col_mul_eq_mulVec_col, ht,
      ← mulVec_single_one, one_mulVec]
  have hb := (SO).mul_mem hs ((SO).mul_mem ha hp)
  exact ⟨hb, blockShape _ hb hf⟩

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
axis in frame coordinates. A nonzero kernel vector would force determinant zero. -/
private theorem axis (t : ℝ) (hc : cos t ≠ 1) (y : V) (hy : rot t *ᵥ y = y) :
    y = y 0 • (Pi.single 0 1 : V) := by
  let R : Plane := !![cos t, -sin t; sin t, cos t]
  have hk : (R - 1) *ᵥ ![y 1, y 2] = 0 := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    funext i
    fin_cases i
    · simpa [R, rot, mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hy 1
    · simpa [R, rot, mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hy 2
  have hd : (R - 1).det = 2 - 2 * cos t := by
    simp [R, det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hn : (R - 1).det ≠ 0 := by rw [hd]; intro e; apply hc; linarith
  have hz : (![y 1, y 2] : Fin 2 → ℝ) = 0 := by
    by_contra h
    exact hn (exists_mulVec_eq_zero_iff.mp ⟨_, h, hk⟩)
  have h₁ : y 1 = 0 := congrFun hz 0
  have h₂ : y 2 = 0 := congrFun hz 1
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

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
read-off. Matrix.trace_mul_comm gives grp.extensions.elementary-trace-identities. -/
private theorem readOff (hp : P ∈ SO) {t : ℝ} (hb : Pᵀ * (A * P) = rot t) :
    A * P = P * rot t ∧ turns A P t ∧ A.trace = 1 + 2 * cos t := by
  have hi := (mem_orthogonalGroup_iff _ _).mp hp.1
  have h : A * P = P * rot t := by rw [← hb, ← Matrix.mul_assoc, hi, one_mul]
  refine ⟨h, columns h, ?_⟩
  have e := trace_mul_comm (A * P) Pᵀ
  rw [Matrix.mul_assoc, hi, mul_one, hb] at e
  rw [e]
  simp [trace, rot, Fin.sum_univ_succ]
  ring

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
axis. Full turns give the identity. Otherwise use the plane determinant. -/
private theorem fixedLine (hp : P ∈ SO) (hu : A *ᵥ P.col 0 = P.col 0)
    {t : ℝ} (h : A * P = P * rot t) (tr : A.trace = 1 + 2 * cos t) :
    (A = 1 ↔ A.trace = 3) ∧
    (A ≠ 1 → (¬ ∃ k : ℤ, k * (2 * π) = t) ∧
      ∀ x : V, A *ᵥ x = x ↔ ∃ c : ℝ, x = c • P.col 0) := by
  have ht := (mem_orthogonalGroup_iff' _ _).mp hp.1
  have hi := (mem_orthogonalGroup_iff _ _).mp hp.1
  have iden (hc : cos t = 1) : A = 1 := by
    have hs : sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hr : rot t = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rot, hc, hs]
    have e := congrArg (fun T => T * Pᵀ) h
    simpa [hr, Matrix.mul_assoc, hi] using e
  refine ⟨⟨fun ha => by simp [ha], fun he => iden (by linarith)⟩, fun ha => ?_⟩
  have nt := mt (Real.cos_eq_one_iff t).mpr (mt iden ha)
  have hc := mt (Real.cos_eq_one_iff t).mp nt
  refine ⟨nt, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hy : rot t *ᵥ Pᵀ *ᵥ x = Pᵀ *ᵥ x := by
      have e : Pᵀ * A = rot t * Pᵀ := by
        calc
          _ = Pᵀ * (A * P) * Pᵀ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hi, mul_one]
          _ = _ := by rw [h, ← Matrix.mul_assoc, ht, one_mul]
      rw [mulVec_mulVec, ← e, ← mulVec_mulVec, hx]
    have e := congrArg (fun y => P *ᵥ y) (axis t hc _ hy)
    exact ⟨(Pᵀ *ᵥ x) 0, by simpa only [mulVec_mulVec, hi, one_mulVec, mulVec_smul,
      mulVec_single_one] using e⟩
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hu]

/-- quoted result: grp.linear.rotation-reflection-rules (R1), embedded in dimension 3. -/
private theorem rotAdd (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_succ, Real.cos_add, Real.sin_add] <;> ring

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
  have hq' := (SO).mul_mem hs hq
  obtain ⟨r, hr⟩ := planeBlock _ hq' (blockShape _ hq' hf)
  have eq : Q = P * rot r := by rw [← hr, ← Matrix.mul_assoc, hi, one_mul]
  have inv : (rot r)ᵀ = rot (-r) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  have conj : rot (-r) * rot t * rot r = rot t := by
    rw [rotAdd, rotAdd, show -r + t + r = t by ring]
  have normal : Qᵀ * (A * Q) = rot t := by
    rw [eq, transpose_mul, inv, ← Matrix.mul_assoc A, h, Matrix.mul_assoc P,
      Matrix.mul_assoc (rot (-r)), ← Matrix.mul_assoc Pᵀ, ht, one_mul, ← Matrix.mul_assoc, conj]
  rw [← normal, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).mp hq.1, one_mul]

/-- grp.linear.rotation-about-a-fixed-unit-vector, part 2. The displayed
equations determine the angle modulo a full turn. -/
private theorem uniqueAngle (hp : P ∈ SO) {t s : ℝ} (h : A * P = P * rot t)
    (hs : turns A P s) : ∃ k : ℤ, k * (2 * π) = s - t := by
  -- quoted result: grp.linear.o2-rotations-and-reflections, part 3, via Real.cos_eq_one_iff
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
    · -- grp.linear.determinant-laws: a sign change and a swap each contribute -1.
      let S : M := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]
      let T : M := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
      have factor : D = S * T := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [D, S, T, Matrix.mul_apply, Fin.sum_univ_succ]
      rw [factor, det_mul]
      norm_num [S, T, det_fin_three]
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

/-- grp.linear.rotation-about-a-fixed-unit-vector.proof-restrict-to-the-perpendicular-plane.
Parts 1–5. -/
theorem rotation (A : M) (ha : A ∈ SO) (u : V) (hu : u ⬝ᵥ u = 1)
    (hf : A *ᵥ u = u) : RotationFacts A u := by
  obtain ⟨P, hp, rfl⟩ := frame u hu
  -- change-basis
  obtain ⟨hb, shape⟩ := changeBasis ha hp hf
  -- plane-block (core)
  obtain ⟨t, normal⟩ := planeBlock _ hb shape
  -- read-off
  obtain ⟨h, _, tr⟩ := readOff hp normal
  have invariant : ∀ x : V, P.col 0 ⬝ᵥ (A *ᵥ x) = P.col 0 ⬝ᵥ x := by
    intro x
    have e : Aᵀ *ᵥ P.col 0 = P.col 0 := by
      conv => lhs; arg 2; rw [← hf]
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp ha.1, one_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, e]
  -- same-angle
  have sameAngle (Q : M) (hq : Q ∈ SO) (eq : Q.col 0 = P.col 0) :
      A * Q = Q * rot t ∧ turns A Q t ∧
      ∀ s, turns A Q s → ∃ k : ℤ, k * (2 * π) = s - t := by
    have e := changeFrame hp hq eq h
    exact ⟨e, columns e, fun s => uniqueAngle hq e⟩
  -- axis
  obtain ⟨hi, line⟩ := fixedLine hp hf h tr
  have units (hn : A ≠ 1) (x : V) (he : x ⬝ᵥ x = 1) (hfix : A *ᵥ x = x) :
      x = P.col 0 ∨ x = -P.col 0 := by
    have hx := (line hn).2
    obtain ⟨c, rfl⟩ := (hx x).mp hfix
    rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at he
    rcases (show c = 1 ∨ c = -1 by
      exact or_iff_not_imp_left.mpr fun hne => by
        apply sub_eq_zero.mp
        exact (mul_eq_zero.mp (show (c - 1) * (c - -1) = 0 by nlinarith)).resolve_left
          (sub_ne_zero.mpr hne)) with rfl | rfl <;> simp
  -- opposite-vector
  have opposite : (-P.col 0) ⬝ᵥ (-P.col 0) = 1 ∧ A *ᵥ (-P.col 0) = -P.col 0 :=
    ⟨by simpa using hu, by rw [mulVec_neg, hf]⟩
  refine ⟨⟨P, hp, rfl⟩, invariant, opposite, t, tr, hi,
    fun hn => ⟨(line hn).1, (line hn).2, units hn⟩, fun Q hq eq => ?_⟩
  obtain ⟨e, equations, unique⟩ := sameAngle Q hq eq
  refine ⟨e, equations, unique, ?_⟩
  rw [← eq]
  exact reverseFrame hq equations

/-- grp.linear.euler-rotation-theorem.proof-determinant-of-a-minus-identity.
Compute the determinant directly in dimension three. -/
theorem eulerByDeterminant (A : M) (ha : A ∈ SO) :
    (∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u) ∧
    ∀ u : V, u ⬝ᵥ u = 1 → A *ᵥ u = u → RotationFacts A u := by
  -- singular (core), grp.linear.determinant-laws
  have singular : (A - 1).det = 0 := by
    have e : Aᵀ * (A - 1) = (1 - A)ᵀ := by
      rw [mul_sub, (mem_orthogonalGroup_iff' _ _).mp ha.1, mul_one,
        transpose_sub, transpose_one]
    have sign : (1 - A).det = (-1 : ℝ)^3 * (A - 1).det := by
      rw [← neg_sub A 1, det_neg, Fintype.card_fin]
    have d := congrArg det e
    rw [det_mul, det_transpose, show A.det = 1 from ha.2, one_mul, det_transpose, sign] at d
    linarith
  -- unit-vector
  have unitVector : ∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u := by
    obtain ⟨x, hx, hk⟩ := exists_mulVec_eq_zero_iff.mpr singular
    have he : A *ᵥ x = x := by simpa [sub_mulVec, sub_eq_zero] using hk
    have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, by rw [mulVec_smul, he]⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, ← sq, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  -- normal-form, quoted result: grp.linear.rotation-about-a-fixed-unit-vector
  have normalForm : ∀ u : V, u ⬝ᵥ u = 1 → A *ᵥ u = u → RotationFacts A u :=
    rotation A ha
  exact ⟨unitVector, normalForm⟩

/-- grp.linear.euler-rotation-theorem. Part 1 via the determinant argument,
then parts 2–4 for every fixed unit vector. -/
theorem eulerRotation (A : M) (ha : A ∈ SO) :
    (∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u) ∧
    ∀ u : V, u ⬝ᵥ u = 1 → A *ᵥ u = u → RotationFacts A u :=
  eulerByDeterminant A ha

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
