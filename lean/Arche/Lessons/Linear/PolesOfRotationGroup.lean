import Mathlib

namespace Arche.Lessons.Linear.PolesOfRotationGroup

-- Private excerpts of EulerRotation.lean for standalone checking without a project build.

open Matrix Real

variable {n : ℕ}

/-- grp.linear.fixed-vectors-of-orthogonal-matrices. The two determinant
identities are separated by sign, as are the three conclusions. -/
private theorem fixedVectors (A : Matrix (Fin n) (Fin n) ℝ)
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
private theorem fixedUnit (A : M) (h : A ∈ SO) :
    ∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u := by
  obtain ⟨ha, hd⟩ := mem_specialOrthogonalGroup_iff.mp h
  obtain ⟨x, hx, he⟩ := (fixedVectors A ha).1 (by decide) hd
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, by rw [mulVec_smul, he]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, ← sq, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']


/-- grp.linear.rotation-about-a-fixed-unit-vector. The block in a positive frame. -/
private noncomputable def rot (t : ℝ) : M :=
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

noncomputable section

local notation "S" => (specialOrthogonalGroup (Fin 3) ℝ)
local notation "T" => (specialOrthogonalGroup (Fin 2) ℝ)

/-- grp.linear.finite-subgroups-of-o2. The positive planar rotation. -/
def R (t : ℝ) : T :=
  ⟨!![cos t, -sin t; sin t, cos t], of_mem_specialOrthogonalGroup_fin_two_iff.mpr
    ⟨rfl, rfl, by rw [neg_sq, Real.cos_sq_add_sin_sq]⟩⟩

/-- grp.linear.finite-subgroups-of-o2. Write a planar rotation using its first column. -/
private theorem angle (B : T) : ∃ t, B = R t := by
  obtain ⟨ha, hb, hc⟩ := mem_specialOrthogonalGroup_fin_two_iff.mp B.property
  rw [hb, neg_sq] at hc
  let z : ℂ := ⟨B.val 0 0, B.val 1 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(B.val 0 0 * B.val 0 0 + B.val 1 0 * B.val 1 0) = 1
    rw [← sq, ← sq, hc, Real.sqrt_one]
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, Complex.cos_arg hn, Complex.sin_arg, hz] <;> simp [z, ha, hb]

/-- grp.linear.finite-subgroups-of-o2. Powers multiply the angle. -/
private theorem power (t : ℝ) (k : ℕ) : R t ^ k = R (k * t) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    apply Subtype.ext
    change (R _).val * (R t).val = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_succ, Real.cos_add, Real.sin_add] <;> ring

/-- grp.linear.finite-subgroups-of-o2. Identity criterion. -/
private theorem fullTurn (t : ℝ) : R t = 1 ↔ ∃ k : ℤ, k * (2 * π) = t := by
  rw [← Real.cos_eq_one_iff]
  constructor
  · intro h
    exact congrArg (fun B : T => B.val 0 0) h
  · intro h
    have hs : sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    apply Subtype.ext
    change (R t).val = (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, h, hs]

/-- grp.linear.finite-subgroups-of-o2, rotation case. Lagrange forces each
angle into the n prescribed residues. Equality follows by counting. -/
private theorem planar (H : Subgroup T) [Finite H] :
    let n := Nat.card H
    (∀ a, a ∈ H ↔ ∃ k : ℕ, k < n ∧ a = R (k * (2 * π / n))) ∧
    R (2 * π / n) ∈ H := by
  let n := Nat.card H
  have hn : 0 < n := Nat.card_pos
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f (k : ℕ) := R (k * (2 * π / n))
  have sub : (H : Set T) ⊆ f '' Set.Iio n := by
    intro a ha
    have e : a ^ n = 1 := congrArg (fun x : H => x.val) (pow_card_eq_one' (x := ⟨a, ha⟩))
    obtain ⟨t, rfl⟩ := angle a
    rw [power, fullTurn] at e
    obtain ⟨m, hm⟩ := e
    have hpos : (0 : ℤ) < n := by exact_mod_cast hn
    have h₀ := Int.emod_nonneg m hpos.ne'
    have h₁ := Int.emod_lt_of_pos m hpos
    refine ⟨(m % n).toNat, show (m % n).toNat < n by omega, ?_⟩
    have he : ((m % n).toNat : ℝ) + n * (↑(m / n) : ℝ) = m := by
      exact_mod_cast (show ((m % n).toNat : ℤ) + n * (m / n) = m by
        rw [Int.toNat_of_nonneg h₀, Int.emod_add_mul_ediv])
    have ht : t = (m % n).toNat * (2 * π / n) + (↑(m / n) : ℝ) * (2 * π) := by
      apply mul_left_cancel₀ hn'
      rw [← hm, ← he]
      field_simp
    apply Subtype.ext
    simp [f, R, ht, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    refine le_trans (Set.ncard_image_le (s := Set.Iio n) (f := f)) ?_
    rw [← Nat.card_coe_set_eq (H : Set T)]
    simp [n])
  refine ⟨fun a => ?_, ?_⟩
  · change a ∈ (H : Set T) ↔ _
    rw [eq]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
  · change R (2 * π / n) ∈ H
    by_cases h : n = 1
    · rw [h, show R (2 * π / (↑(1 : ℕ) : ℝ)) = 1 from
        (fullTurn _).2 ⟨1, by simp⟩]
      exact H.one_mem
    change _ ∈ (H : Set T)
    rw [eq]
    exact ⟨1, show 1 < n by omega, by simp [f]⟩

/-- grp.linear.poles-of-a-finite-rotation-group. Insert the fixed first coordinate. -/
def diagBlock (B : T) : S :=
  ⟨!![1, 0, 0; 0, B.val 0 0, B.val 0 1; 0, B.val 1 0, B.val 1 1], by
    obtain ⟨t, rfl⟩ := angle B
    change rot t ∈ SO
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rot, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [rot, det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]⟩

/-- grp.linear.poles-of-a-finite-rotation-group. Recover the lower right block. -/
private theorem diag_inj : Function.Injective diagBlock := by
  intro B C h
  apply Subtype.ext
  ext i j
  have e := congrArg (fun A : S => A.val i.succ j.succ) h
  fin_cases i <;> fin_cases j <;> exact e

/-- grp.linear.poles-of-a-finite-rotation-group. Multiply the two diagonal blocks. -/
private theorem diag_mul (B C : T) : diagBlock (B * C) = diagBlock B * diagBlock C := by
  apply Subtype.ext
  change (diagBlock _).val = (diagBlock B).val * (diagBlock C).val
  have e : (B * C).val = B.val * C.val := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagBlock, e, Matrix.mul_apply, Fin.sum_univ_succ]

/-- grp.linear.poles-of-a-finite-rotation-group. The identity block. -/
private theorem diag_one : diagBlock 1 = 1 :=
  mul_left_cancel ((diag_mul 1 1).symm.trans (by simp))

/-- grp.linear.poles-of-a-finite-rotation-group. Matrix action on vectors. -/
def act (g : S) (p : V) := g.val *ᵥ p

/-- grp.linear.poles-of-a-finite-rotation-group. Composition of matrix actions. -/
private theorem act_mul (g h : S) (p : V) : act (g * h) p = act g (act h p) :=
  (mulVec_mulVec _ _ _).symm

/-- grp.linear.poles-of-a-finite-rotation-group. Identity action. -/
private theorem act_one (p : V) : act 1 p = p := one_mulVec _

/-- grp.linear.poles-of-a-finite-rotation-group. Positive frame beginning with p. -/
def basisAt (p : V) (hp : p ⬝ᵥ p = 1) : S :=
  ⟨(frame p hp).choose, (frame p hp).choose_spec.1⟩

/-- grp.linear.poles-of-a-finite-rotation-group. Rotation in a chosen positive frame. -/
def rho (p : V) (hp : p ⬝ᵥ p = 1) (t : ℝ) : S :=
  MulAut.conj (basisAt p hp) (diagBlock (R t))

/-- grp.linear.poles-of-a-finite-rotation-group. Intertwining is conjugacy. -/
private theorem conjugate (g P : S) (t : ℝ) :
    g = MulAut.conj P (diagBlock (R t)) ↔ g.val * P.val = P.val * rot t := by
  change g = P * diagBlock (R t) * P⁻¹ ↔ _
  rw [eq_mul_inv_iff_mul_eq]
  exact Subtype.ext_iff

variable (G : Subgroup S)

/-- grp.linear.poles-of-a-finite-rotation-group. Stabiliser inside G, viewed in SO(3). -/
def stab (p : V) : Subgroup S where
  carrier := {g | g ∈ G ∧ act g p = p}
  one_mem' := ⟨G.one_mem, act_one _⟩
  mul_mem' := by
    rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    exact ⟨G.mul_mem hg hh, by rw [act_mul, eh, eg]⟩
  inv_mem' := by
    rintro g ⟨hg, eg⟩
    exact ⟨G.inv_mem hg, by
      calc
        _ = act g⁻¹ (act g p) := by rw [eg]
        _ = p := by rw [← act_mul, inv_mul_cancel, act_one]⟩

/-- grp.linear.poles-of-a-finite-rotation-group. Unit points fixed by g. -/
def fixed (g : S) : Set (V) := {p | p ⬝ᵥ p = 1 ∧ act g p = p}

/-- grp.linear.poles-of-a-finite-rotation-group. Union over nonidentity elements. -/
def poles : Set (V) := {p | ∃ g ∈ G, g ≠ 1 ∧ p ∈ fixed g}

/-- grp.linear.poles-of-a-finite-rotation-group. Notation and independence. -/
def FrameFacts : Prop :=
  ∀ (p : V) (hp : p ⬝ᵥ p = 1) (t : ℝ),
    act (rho p hp t) p = p ∧
    (∀ P : S, P.val.col 0 = p → rho p hp t = P * diagBlock (R t) * P⁻¹) ∧
    (rho p hp t = 1 ↔ ∃ k : ℤ, k * (2 * π) = t)

/-- grp.linear.poles-of-a-finite-rotation-group. Step notation. -/
private theorem notationStep : FrameFacts := by
  intro p hp t
  let P := basisAt p hp
  have ep : P.val.col 0 = p := (frame p hp).choose_spec.2
  have h := (conjugate (rho p hp t) P t).mp rfl
  refine ⟨?_, fun Q eq => (conjugate _ Q t).mpr
    (changeFrame P.property Q.property (eq.trans ep.symm) h), ?_⟩
  · have e : (rot t).col 0 = Pi.single 0 1 := by
      funext i
      fin_cases i <;> simp [rot]
    have w := congrArg (fun A : M => A.col 0) h
    simpa only [act, col_mul_eq_mulVec_col, ep, e, mulVec_single_one] using w
  · rw [← fullTurn]
    exact ⟨fun e => diag_inj ((MulAut.conj P).injective
      (e.trans (by rw [diag_one, map_one]))), fun e => by simp [rho, e, diag_one]⟩

/-- grp.linear.poles-of-a-finite-rotation-group. Part 1. -/
def AxisFacts : Prop :=
  (∀ g ∈ G, g ≠ 1 → ∃ u : V, u ≠ -u ∧ fixed g = {u, -u}) ∧
  (poles G).Finite ∧ (poles G).ncard ≤ 2 * (Nat.card G - 1) ∧
  ∀ p ∈ poles G, -p ∈ poles G

/-- grp.linear.poles-of-a-finite-rotation-group. Step axis, including the union bound. -/
private theorem axisStep [Finite G] : AxisFacts G := by
  have two (g : S) (_ : g ∈ G) (hg : g ≠ 1) :
      ∃ u : V, u ≠ -u ∧ fixed g = {u, -u} := by
    obtain ⟨u, hu, hf⟩ := fixedUnit _ g.property
    obtain ⟨P, hp, rfl⟩ := frame u hu
    obtain ⟨t, ht⟩ := normalForm g.property hp hf
    obtain ⟨_, line⟩ := (consequences hp hf ht).2.2 (fun e => hg (Subtype.ext e))
    refine ⟨P.col 0, ?_, ?_⟩
    · intro e
      have h := congrArg (fun x : V => x ⬝ᵥ P.col 0) e
      norm_num [hu] at h
    · ext x
      constructor
      · rintro ⟨hx, he⟩
        obtain ⟨c, rfl⟩ := (line x).mp he
        rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at hx
        rcases mul_eq_zero.mp (show (c - 1) * (c - -1) = 0 by nlinarith) with h | h <;>
          rw [sub_eq_zero.mp h] <;> simp
      · rintro (rfl | h)
        · exact ⟨hu, hf⟩
        · change x = -P.col 0 at h
          subst x
          exact ⟨by simpa using hu, by change g.val *ᵥ _ = _; rw [mulVec_neg, hf]⟩
  let D := (G : Set S) \ {1}
  have hd : D.Finite := (Set.toFinite (G : Set S)).sdiff
  choose u _ hu using fun g : D => two g.val g.property.1 g.property.2
  let f (z : Bool × D) := if z.1 then u z.2 else -u z.2
  have sub : poles G ⊆ Set.range f := by
    rintro p ⟨g, hg, hn, h⟩
    let d : D := ⟨g, hg, hn⟩
    change p ∈ fixed d.val at h
    rw [hu d, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h.elim (fun e => ⟨(true, d), e.symm⟩) (fun e => ⟨(false, d), e.symm⟩)
  have := hd.to_subtype
  refine ⟨two, (Set.finite_range f).subset sub, (Set.ncard_le_ncard sub).trans ?_, ?_⟩
  · rw [← Set.image_univ]
    refine le_trans (Set.ncard_image_le (f := f) (s := Set.univ)) ?_
    rw [Set.ncard_univ]
    rw [Nat.card_prod, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem G.one_mem,
      ← Nat.card_coe_set_eq (G : Set S)]
    simp
  · rintro p ⟨g, hg, hn, hp, hf⟩
    exact ⟨g, hg, hn, by simpa using hp, by unfold act at *; rw [mulVec_neg, hf]⟩


/-- grp.linear.poles-of-a-finite-rotation-group. Part 2, including both action laws. -/
def MoveFacts : Prop :=
  (∀ g ∈ G, ∀ p ∈ poles G, act g p ∈ poles G) ∧
  ∀ p ∈ poles G, act 1 p = p ∧ ∀ g ∈ G, ∀ h ∈ G, act (g * h) p = act g (act h p)

/-- grp.linear.poles-of-a-finite-rotation-group. Step move. -/
private theorem moveStep : MoveFacts G := by
  refine ⟨?_, fun p _ => ⟨act_one p, fun g _ h _ => act_mul g h p⟩⟩
  rintro g hg p ⟨h, hh, hn, hp, hf⟩
  refine ⟨g * h * g⁻¹, G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg), ?_, ?_, ?_⟩
  · intro e
    exact hn ((MulAut.conj g).injective (e.trans (map_one _).symm))
  · unfold act
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      (mem_orthogonalGroup_iff' _ _).mp g.property.1, one_mulVec, hp]
  · rw [← act_mul, inv_mul_cancel_right, act_mul, hf]

/-- grp.linear.poles-of-a-finite-rotation-group. The block map in a single frame. -/
def BlockFacts : Prop :=
  ∀ (p : V) (hp : p ⬝ᵥ p = 1), ∃ θ : stab G p →* T, Function.Injective θ ∧
    Nat.card θ.range = Nat.card (stab G p) ∧
    (∀ g, MulAut.conj (basisAt p hp)⁻¹ g.val = diagBlock (θ g)) ∧
    ∀ g t, θ g = R t ↔ g.val = rho p hp t

/-- grp.linear.poles-of-a-finite-rotation-group. Step block. Choose the angle
in one frame, then recover its rotation as the unique lower right block. -/
private theorem blockStep : BlockFacts G := by
  intro p hp
  let P := basisAt p hp
  have ep : P.val.col 0 = p := (frame p hp).choose_spec.2
  have form (g : stab G p) : ∃ t, g.val = MulAut.conj P (diagBlock (R t)) := by
    obtain ⟨t, h⟩ := normalForm g.val.property P.property
      (by rw [ep]; exact g.property.2)
    exact ⟨t, (conjugate _ _ _).mpr h⟩
  choose t ht using form
  let b (g : stab G p) := R (t g)
  have readBlock (g : stab G p) : MulAut.conj P⁻¹ g.val = diagBlock (b g) := by
    rw [ht, MulAut.conj_apply, MulAut.conj_apply]
    simp [b, mul_assoc]
  let θ : stab G p →* T :=
    { toFun := b
      map_one' := diag_inj (by rw [← readBlock, diag_one]; exact map_one (MulAut.conj P⁻¹))
      map_mul' := fun g h => diag_inj (by
        rw [← readBlock, diag_mul, ← readBlock, ← readBlock]
        exact map_mul (MulAut.conj P⁻¹) g.val h.val) }
  have recover (g : stab G p) : g.val = MulAut.conj P (diagBlock (θ g)) := ht g
  have inj : Function.Injective θ := by
    intro g h e
    exact Subtype.ext ((recover g).trans (by rw [e, ← recover]))
  refine ⟨θ, inj, Nat.card_range_of_injective inj, readBlock, fun g a => ?_⟩
  exact ⟨fun h => (recover g).trans (by rw [h]; rfl),
    fun h => diag_inj ((MulAut.conj P).injective ((recover g).symm.trans h))⟩

/-- grp.linear.finite-subgroups-of-o2. The generator and the full list,
including the order-one case. -/
private theorem planarGenerator (H : Subgroup T) [Finite H] :
    let n := Nat.card H
    H = Subgroup.zpowers (R (2 * π / n)) ∧
    ∀ a, a ∈ H ↔ ∃ k : ℕ, k < n ∧ a = R (k * (2 * π / n)) := by
  obtain ⟨list, gen⟩ := planar H
  refine ⟨le_antisymm ?_ (Subgroup.zpowers_le.mpr gen), list⟩
  intro a ha
  obtain ⟨k, _, rfl⟩ := (list a).mp ha
  rw [← power]
  exact Subgroup.pow_mem _ (Subgroup.zpowers_le.mp le_rfl) _

/-- grp.linear.poles-of-a-finite-rotation-group. Finiteness inherited from G. -/
private theorem finiteStab [Finite G] (p : V) : Finite (stab G p) :=
  Finite.of_injective (fun g : stab G p => (⟨g.val, g.property.1⟩ : G))
    (fun _ _ h => Subtype.ext (congrArg (fun x : G => x.val) h))

/-- grp.linear.poles-of-a-finite-rotation-group. Part 3. -/
def CyclicFacts : Prop :=
  ∀ (p : V) (hp : p ⬝ᵥ p = 1),
    let n := Nat.card (stab G p)
    (∀ g : S, g ∈ stab G p ↔ ∃ k : ℕ, k < n ∧ g = rho p hp (k * (2 * π / n))) ∧
    stab G p = Subgroup.zpowers (rho p hp (2 * π / n)) ∧
    (p ∈ poles G ↔ 2 ≤ n) ∧ stab G (-p) = stab G p

/-- grp.linear.poles-of-a-finite-rotation-group. Step cyclic. Transfer the
planar generator and its powers through the injective homomorphism. -/
private theorem cyclicStep [Finite G] (blocks : BlockFacts G) : CyclicFacts G := by
  intro p hp
  have := finiteStab G p
  let n := Nat.card (stab G p)
  let a := 2 * π / (n : ℝ)
  obtain ⟨θ, inj, card, _, readAngle⟩ := blocks p hp
  have : Finite θ.range := Set.finite_range θ |>.to_subtype
  have result := planarGenerator θ.range
  dsimp only at result
  rw [card] at result
  obtain ⟨gen, list⟩ := result
  obtain ⟨r, hr⟩ := MonoidHom.mem_range.mp (Subgroup.zpowers_le.mp gen.ge)
  have er : r.val = rho p hp a := (readAngle r a).mp hr
  have powers (g : stab G p) (k : ℕ) :
      g.val = rho p hp (k * a) ↔ g = r ^ k := by
    rw [← readAngle, ← power, ← show θ r = R a from hr, ← map_pow, inj.eq_iff]
  have enumerate (g : S) :
      g ∈ stab G p ↔ ∃ k : ℕ, k < n ∧ g = rho p hp (k * a) := by
    constructor
    · intro hg
      let x : stab G p := ⟨g, hg⟩
      obtain ⟨k, hk, he⟩ := (list (θ x)).mp (MonoidHom.mem_range.mpr ⟨x, rfl⟩)
      exact ⟨k, hk, (readAngle x _).mp he⟩
    · rintro ⟨k, _, rfl⟩
      rw [← (powers (r ^ k) k).mpr rfl]
      exact (r ^ k).property
  refine ⟨enumerate, le_antisymm ?_ (Subgroup.zpowers_le.mpr (er ▸ r.property)), ?_, ?_⟩
  · intro g hg
    obtain ⟨k, _, he⟩ := (enumerate g).mp hg
    have eq := (powers ⟨g, hg⟩ k).mp he
    change g ∈ Subgroup.zpowers (rho p hp a)
    rw [← er, show g = r.val ^ k from congrArg Subtype.val eq]
    exact Subgroup.pow_mem _ (Subgroup.zpowers_le.mp le_rfl) k
  · change p ∈ poles G ↔ 1 < Nat.card (stab G p)
    rw [Finite.one_lt_card_iff_nontrivial]
    constructor
    · rintro ⟨g, hg, hn, _, hf⟩
      exact ⟨⟨⟨g, hg, hf⟩, 1, fun e => hn (congrArg Subtype.val e)⟩⟩
    · intro h
      obtain ⟨g, hg⟩ := exists_ne (1 : stab G p)
      exact ⟨g.val, g.property.1, fun e => hg (Subtype.ext e), hp, g.property.2⟩
  · ext g
    change (g ∈ G ∧ g.val *ᵥ (-p) = -p) ↔ g ∈ G ∧ g.val *ᵥ p = p
    simp [mulVec_neg]

/-- grp.linear.poles-of-a-finite-rotation-group. Part 4 counts points,
even though opposite points give the same subgroup. -/
def CountFacts : Prop :=
  (∀ g ∈ G, g ≠ 1 → {p : V | p ⬝ᵥ p = 1 ∧ g ∈ stab G p}.ncard = 2) ∧
  ((G : Set S) \ {1} = ⋃ p ∈ poles G, ((stab G p : Set S) \ {1})) ∧
  (G ≠ ⊥ → ∀ g ∈ G, ∃ p ∈ poles G, orderOf g ∣ Nat.card (stab G p))

/-- grp.linear.poles-of-a-finite-rotation-group. Step count. Apply Lagrange
in a pole stabiliser. For the identity take a pole of any nonidentity element. -/
private theorem countStep [Finite G] (axes : AxisFacts G) : CountFacts G := by
  have witness (g : S) (hg : g ∈ G) (hn : g ≠ 1) :
      ∃ p ∈ poles G, g ∈ stab G p := by
    obtain ⟨u, _, he⟩ := axes.1 g hg hn
    have h : u ∈ fixed g := by rw [he]; simp
    exact ⟨u, ⟨g, hg, hn, h⟩, hg, h.2⟩
  refine ⟨fun g hg hn => ?_, ?_, fun hG g hg => ?_⟩
  · obtain ⟨u, hu, he⟩ := axes.1 g hg hn
    have eq : {p : V | p ⬝ᵥ p = 1 ∧ g ∈ stab G p} = fixed g := by
      ext p
      change (_ ∧ g ∈ G ∧ act g p = p) ↔ _ ∧ act g p = p
      simp [hg]
    rw [eq, he, Set.ncard_pair hu]
  · ext g
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · rintro ⟨hg, hn⟩
      obtain ⟨p, hp, h⟩ := witness g hg hn
      exact ⟨p, hp, h, hn⟩
    · rintro ⟨p, _, h, hn⟩
      exact ⟨h.1, hn⟩
  · by_cases hn : g = 1
    · obtain ⟨x, ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hG
      obtain ⟨p, hp, _⟩ := witness x.val x.property (fun e => ne (Subtype.ext e))
      exact ⟨p, hp, by simp [hn]⟩
    obtain ⟨p, hp, h⟩ := witness g hg hn
    let x : stab G p := ⟨g, h⟩
    exact ⟨p, hp, (Subgroup.orderOf_coe x).symm ▸ orderOf_dvd_natCard x⟩

/-- grp.linear.poles-of-a-finite-rotation-group, notation and parts 1–4.
grp.linear.poles-of-a-finite-rotation-group.proof-restrict-the-stabiliser-to-the-perpendicular-plane.
The final infinite-group comparison is outside this finite theorem. -/
theorem polesOfRotationGroup [Finite G] :
    FrameFacts ∧ AxisFacts G ∧ MoveFacts G ∧ CyclicFacts G ∧ CountFacts G := by
  -- notation
  have frames := notationStep
  -- axis
  have axes := axisStep G
  -- move
  have action := moveStep G
  -- block
  have blocks := blockStep G
  -- cyclic
  have cyclic := cyclicStep G blocks
  -- count
  have count := countStep G axes
  exact ⟨frames, axes, action, cyclic, count⟩

end
end Arche.Lessons.Linear.PolesOfRotationGroup
