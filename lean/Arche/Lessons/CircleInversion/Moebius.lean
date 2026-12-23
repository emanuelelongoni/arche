import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! geo.inversion.moebius.proof. A fractional linear map is the class `mk M` in `PGL(2, F)` of an
invertible matrix `M`, which acts on `OnePoint F`. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Moebius
open Matrix Matrix.ProjGenLinGroup OnePoint
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- The number trace squared over determinant. -/
def tau (M : GL (Fin 2) F) : F := M.val.trace ^ 2 / M.val.det

def IsMultiple (M : Matrix (Fin 2) (Fin 2) F) := ∃ c : F, M = c • 1

lemma detNe (M : GL (Fin 2) F) : M.val.det ≠ 0 := M.det_ne_zero

lemma mkOne (M : GL (Fin 2) F) : mk M = 1 ↔ IsMultiple M.val := by
  rw [mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [← h, smul_one_eq_diagonal]; rfl⟩
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [h, smul_one_eq_diagonal]; rfl⟩

lemma mkEq {M N : GL (Fin 2) F} : mk M = mk N ↔ ∃ c : F, c ≠ 0 ∧ N.val = c • M.val := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.ne_zero, by ext i j; simp [mul_comm]⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, Units.ext (by rw [h]; ext i j; simp [mul_comm])⟩

/-- `tau` depends only on the map. -/
lemma tauMk {M N : GL (Fin 2) F} (h : mk M = mk N) : tau M = tau N := by
  obtain ⟨c, hc, e⟩ := mkEq.mp h
  have d := detNe M
  rw [tau, tau, e, trace_smul, det_smul, Fintype.card_fin, smul_eq_mul]
  field_simp

/-! ### Step 1: companion matrices -/

def companion (t d : F) : Matrix (Fin 2) (Fin 2) F := !![0, -d; 1, t]

/-- The matrix with the columns `x` and `M x`. -/
def col (x y : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F := !![x 0, y 0; x 1, y 1]

/-- Some vector is not an eigenvector, so that `x, M x` is a basis. Otherwise `(1,0)`, `(0,1)`
and `(1,1)` are eigenvectors. -/
lemma cyclic {M : Matrix (Fin 2) (Fin 2) F} (h : ¬ IsMultiple M) :
    ∃ x, (col x (M *ᵥ x)).det ≠ 0 := by
  by_contra! k
  have h₁ := k ![1, 0]
  have h₂ := k ![0, 1]
  have h₃ := k ![1, 1]
  simp [col, det_fin_two] at h₁ h₂ h₃
  apply h
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁, h₂]
  rw [h₁, h₂] at h₃
  linear_combination h₃

/-- In the basis `x, M x` the matrix becomes the companion matrix. -/
lemma toCompanion {M : Matrix (Fin 2) (Fin 2) F} (x : Fin 2 → F) :
    M * col x (M *ᵥ x) = col x (M *ᵥ x) * companion M.trace M.det := by
  -- Cayley and Hamilton
  have ch : M * M = M.trace • M - M.det • 1 := by
    have := aeval_self_charpoly M
    rw [charpoly_fin_two] at this
    simp [Algebra.algebraMap_eq_smul_one, sq] at this
    rw [← sub_eq_zero, ← this]; module
  have ch' : M *ᵥ (M *ᵥ x) = M.trace • (M *ᵥ x) - M.det • x := by
    rw [mulVec_mulVec, ch, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  have c (i) : (M * col x (M *ᵥ x)) i 0 = (M *ᵥ x) i := by
    fin_cases i <;> simp [col, Matrix.mul_apply, Fin.sum_univ_two]
  have d (i) : (M * col x (M *ᵥ x)) i 1 = (M *ᵥ (M *ᵥ x)) i := by
    fin_cases i <;> simp [col, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  fin_cases j
  · refine (c i).trans ?_
    fin_cases i <;> simp [col, companion, Matrix.mul_apply, Fin.sum_univ_two]
  · refine (d i).trans ?_
    rw [ch']
    fin_cases i <;> simp [col, companion, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Step 1. The same trace and determinant, and no multiples of the unit matrix: conjugate. -/
theorem conjugate {M N : GL (Fin 2) F} (hM : ¬ IsMultiple M.val) (hN : ¬ IsMultiple N.val)
    (t : M.val.trace = N.val.trace) (d : M.val.det = N.val.det) : IsConj M N := by
  obtain ⟨x, hx⟩ := cyclic hM
  obtain ⟨y, hy⟩ := cyclic hN
  have hC : (companion M.val.trace M.val.det).det ≠ 0 := by
    simpa [companion, det_fin_two] using detNe M
  have a : IsConj (GeneralLinearGroup.mkOfDetNeZero _ hC) M :=
    isConj_iff.mpr ⟨GeneralLinearGroup.mkOfDetNeZero _ hx, by
      rw [mul_inv_eq_iff_eq_mul]; exact Units.ext (toCompanion x).symm⟩
  have b : IsConj (GeneralLinearGroup.mkOfDetNeZero _ hC) N :=
    isConj_iff.mpr ⟨GeneralLinearGroup.mkOfDetNeZero _ hy, by
      rw [mul_inv_eq_iff_eq_mul]
      refine Units.ext (Eq.trans ?_ (toCompanion y).symm)
      rw [← t, ← d]; rfl⟩
  exact a.symm.trans b

/-! ### Step 2: part (a) -/

/-- Conjugate maps: the matrices are conjugate up to a factor. -/
lemma ofConj {M N : GL (Fin 2) F} (h : IsConj (mk M) (mk N)) :
    ∃ c : F, c ≠ 0 ∧ N.val.trace = c * M.val.trace ∧ N.val.det = c ^ 2 * M.val.det := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain ⟨A, rfl⟩ := mk_surjective g
  rw [← map_mul, ← map_inv, ← map_mul] at hg
  obtain ⟨c, hc, e⟩ := mkEq.mp hg
  have tr : (A * M * A⁻¹).val.trace = M.val.trace := by
    rw [Units.val_mul, trace_mul_comm, ← Units.val_mul]; simp
  have dt : (A * M * A⁻¹).val.det = M.val.det := by
    rw [Units.val_mul, det_mul_comm, ← Units.val_mul]; simp
  exact ⟨c, hc, by rw [e, trace_smul, tr, smul_eq_mul],
    by rw [e, det_smul, dt, Fintype.card_fin]⟩

lemma tauConj {M N : GL (Fin 2) F} (h : IsConj (mk M) (mk N)) : tau M = tau N := by
  obtain ⟨c, hc, t, d⟩ := ofConj h
  have := detNe M
  rw [tau, tau, t, d]; field_simp

/-- If after scaling trace and determinant agree, then the maps are conjugate. -/
lemma scaled {M N : GL (Fin 2) F} (hM : mk M ≠ 1) (hN : mk N ≠ 1) {c : F} (hc : c ≠ 0)
    (t : c * M.val.trace = N.val.trace) (d : c ^ 2 * M.val.det = N.val.det) :
    IsConj (mk M) (mk N) := by
  have hd : (c • M.val).det ≠ 0 := by
    rw [det_smul, Fintype.card_fin, d]; exact detNe N
  let L := GeneralLinearGroup.mkOfDetNeZero _ hd
  have e : mk M = mk L := mkEq.mpr ⟨c, hc, rfl⟩
  rw [e] at hM ⊢
  refine mk.map_isConj (conjugate ((mkOne _).not.mp hM) ((mkOne _).not.mp hN) ?_ ?_)
  · rw [← t]; exact trace_smul c M.val
  · rw [← d]; exact (det_smul M.val c).trans (by rw [Fintype.card_fin])

theorem partA {M N : GL (Fin 2) F} (hM : mk M ≠ 1) (hN : mk N ≠ 1) :
    (tau M ≠ 0 → (IsConj (mk M) (mk N) ↔ tau M = tau N)) ∧
    (tau M = 0 → (IsConj (mk M) (mk N) ↔ tau N = 0 ∧ IsSquare (N.val.det / M.val.det))) := by
  have dM := detNe M
  have dN := detNe N
  constructor
  · intro h
    refine ⟨tauConj, fun e => ?_⟩
    have tM : M.val.trace ≠ 0 := fun z => h (by simp [tau, z])
    have tN : N.val.trace ≠ 0 := fun z => h (by rw [e]; simp [tau, z])
    refine scaled hM hN (div_ne_zero tN tM) (by field_simp) ?_
    unfold tau at e
    field_simp at e ⊢
    linear_combination -e
  · intro h
    have tM : M.val.trace = 0 := by simpa [tau, dM] using h
    constructor
    · intro k
      refine ⟨by rw [← tauConj k, h], ?_⟩
      obtain ⟨c, _, _, d⟩ := ofConj k
      exact ⟨c, by rw [d]; field_simp⟩
    · rintro ⟨k, c, hc⟩
      have tN : N.val.trace = 0 := by simpa [tau, dN] using k
      rw [div_eq_iff dM] at hc
      have c0 : c ≠ 0 := by rintro rfl; exact dN (by rw [hc]; ring)
      exact scaled hM hN c0 (by rw [tM, tN, mul_zero]) (by rw [hc]; ring)

/-! ### Fixed points and eigenlines -/

/-- A vector on the line that belongs to a point. -/
def vec (z : OnePoint F) : Fin 2 → F := z.elim ![1, 0] fun x => ![x, 1]

@[simp] lemma vecInfty : vec (∞ : OnePoint F) = ![1, 0] := rfl
@[simp] lemma vecCoe (x : F) : vec (x : OnePoint F) = ![x, 1] := rfl

/-- `z` belongs to an eigenline with the eigenvalue `m`. -/
def Eigen (M : Matrix (Fin 2) (Fin 2) F) (m : F) (z : OnePoint F) := M *ᵥ vec z = m • vec z

lemma fixedIff [DecidableEq F] (M : GL (Fin 2) F) (z : OnePoint F) :
    M • z = z ↔ ∃ m, Eigen M.val m z := by
  have d := detNe M
  rw [det_fin_two] at d
  induction z using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_self_iff]
    constructor
    · intro h
      exact ⟨M.val 0 0, by ext i; fin_cases i <;> simp [h]⟩
    · rintro ⟨m, h⟩
      simpa using congrFun h 1
  | coe x =>
    rw [smul_some_eq_ite]
    constructor
    · intro h
      split_ifs at h with k
      · exact (infty_ne_coe _ h).elim
      · refine ⟨M.val 1 0 * x + M.val 1 1, ?_⟩
        rw [OnePoint.coe_eq_coe, div_eq_iff k] at h
        ext i; fin_cases i
        · simpa [mul_comm] using h
        · simp
    · rintro ⟨m, h⟩
      have h₀ : M.val 0 0 * x + M.val 0 1 = m * x := by simpa using congrFun h 0
      have h₁ : M.val 1 0 * x + M.val 1 1 = m := by simpa using congrFun h 1
      have k : m ≠ 0 := by
        rintro rfl
        apply d
        linear_combination M.val 0 0 * h₁ - M.val 1 0 * h₀
      rw [ite_eq_right (by rw [h₁]; exact k), h₀, h₁]
      rw [OnePoint.coe_eq_coe]; field_simp

lemma colNe {z w : OnePoint F} (h : z ≠ w) : (col (vec z) (vec w)).det ≠ 0 := by
  induction z using OnePoint.rec with
  | infty =>
    induction w using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe y => simp [col, det_fin_two]
  | coe x =>
    induction w using OnePoint.rec with
    | infty => simp [col, det_fin_two]
    | coe y =>
      simp only [col, det_fin_two, vecCoe]
      simpa [sub_eq_zero] using h

lemma eigenCol {M : Matrix (Fin 2) (Fin 2) F} {m n : F} {z w : OnePoint F} (hz : Eigen M m z)
    (hw : Eigen M n w) : M * col (vec z) (vec w) = col (vec z) (vec w) * !![m, 0; 0, n] := by
  unfold Eigen at hz hw
  have a₀ := congrFun hz 0
  have a₁ := congrFun hz 1
  have b₀ := congrFun hw 0
  have b₁ := congrFun hw 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at a₀ a₁ b₀ b₁
  ext i j
  fin_cases i <;> fin_cases j <;> simp [col, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination a₀
  · linear_combination b₀
  · linear_combination a₁
  · linear_combination b₁

/-- Two eigenlines with one eigenvalue: the matrix is a multiple of the unit matrix. -/
lemma twoLines {M : Matrix (Fin 2) (Fin 2) F} {m : F} {z w : OnePoint F} (h : z ≠ w)
    (hz : Eigen M m z) (hw : Eigen M m w) : M = m • 1 := by
  have u : IsUnit (col (vec z) (vec w)) :=
    (isUnit_iff_isUnit_det _).mpr (colNe h).isUnit
  apply u.mul_right_cancel
  rw [eigenCol hz hw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Every root of the characteristic polynomial has an eigenline. -/
lemma lineOf {M : Matrix (Fin 2) (Fin 2) F} {m : F} (h : m ^ 2 - M.trace * m + M.det = 0) :
    ∃ z, Eigen M m z := by
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.mpr (show (M - m • 1).det = 0 by
    rw [det_fin_two, trace_fin_two] at h
    rw [det_fin_two]; simp; linear_combination h)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e
  by_cases k : v 1 = 0
  · have k₀ : v 0 ≠ 0 := fun z => hv (by ext i; fin_cases i <;> assumption)
    refine ⟨∞, ?_⟩
    have : vec (∞ : OnePoint F) = (v 0)⁻¹ • v := by
      ext i; fin_cases i <;> simp [k, k₀]
    rw [Eigen, this, mulVec_smul, e, smul_comm]
  · refine ⟨((v 0 / v 1 : F) : OnePoint F), ?_⟩
    have : vec ((v 0 / v 1 : F) : OnePoint F) = (v 1)⁻¹ • v := by
      ext i; fin_cases i <;> simp [k, div_eq_inv_mul]
    rw [Eigen, this, mulVec_smul, e, smul_comm]

/-- An eigenvalue is a root of the characteristic polynomial. -/
lemma rootOf {M : Matrix (Fin 2) (Fin 2) F} {m : F} {z : OnePoint F} (h : Eigen M m z) :
    m ^ 2 - M.trace * m + M.det = 0 := by
  have hv : vec z ≠ 0 := by
    intro e
    induction z using OnePoint.rec with
    | infty => simpa using congrFun e 0
    | coe x => simpa using congrFun e 1
  have : (M - m • 1).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨_, hv, by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]; exact h⟩
  rw [det_fin_two] at this
  rw [det_fin_two, trace_fin_two]
  simp at this
  linear_combination this

lemma matrixOfFixed [DecidableEq F] (M : GL (Fin 2) F) :
    mk M = 1 ↔ ∀ z : OnePoint F, M • z = z := by
  rw [mkOne]
  constructor
  · rintro ⟨c, h⟩ z
    exact (fixedIff M z).mpr ⟨c, by rw [Eigen, h, smul_mulVec, one_mulVec]⟩
  · intro h
    obtain ⟨m, hm⟩ := (fixedIff M _).mp (h ∞)
    obtain ⟨n, hn⟩ := (fixedIff M _).mp (h (0 : F))
    obtain ⟨k, hk⟩ := (fixedIff M _).mp (h (1 : F))
    have a := congrFun hm 1
    have b := congrFun hn 0
    have c := congrFun hk 0
    have d := congrFun hk 1
    simp at a b c d
    refine ⟨M.val 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b]
    rw [a, zero_add] at d
    rw [b, add_zero] at c
    rw [c, d]

/-- An element of `PGL(2, F)` is determined by its map on the projective line. -/
lemma sameMap [DecidableEq F] (M N : GL (Fin 2) F) :
    mk M = mk N ↔ ∀ z : OnePoint F, M • z = N • z := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, matrixOfFixed]
  refine forall_congr' fun z => ?_
  rw [mul_smul, inv_smul_eq_iff, eq_comm]

/-! ### Step 3: part (b) -/

/-- The matrix of `z ↦ k z`. -/
def scaling (k : F) (h : k ≠ 0) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![k, 0; 0, 1] (by simpa [det_fin_two])

/-- The matrix of `z ↦ z + 1`. -/
def shift : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two])

lemma scalingMap [DecidableEq F] (k : F) (h : k ≠ 0) :
    (∀ z : F, scaling k h • (z : OnePoint F) = ((k * z : F) : OnePoint F)) ∧
      scaling k h • (∞ : OnePoint F) = ∞ := by
  constructor
  · intro z; rw [smul_some_eq_ite]; simp [scaling, GeneralLinearGroup.mkOfDetNeZero]
  · rw [smul_infty_eq_self_iff]; simp [scaling, GeneralLinearGroup.mkOfDetNeZero]

lemma shiftMap [DecidableEq F] :
    (∀ z : F, (shift : GL (Fin 2) F) • (z : OnePoint F) = ((z + 1 : F) : OnePoint F)) ∧
      (shift : GL (Fin 2) F) • (∞ : OnePoint F) = ∞ := by
  constructor
  · intro z; rw [smul_some_eq_ite]; simp [shift, GeneralLinearGroup.mkOfDetNeZero]
  · rw [smul_infty_eq_self_iff]; simp [shift, GeneralLinearGroup.mkOfDetNeZero]

lemma tauScaling (k : F) (h : k ≠ 0) : tau (scaling k h) = k + 1 / k + 2 := by
  have t : (scaling k h).val.trace = k + 1 := by
    simp [scaling, GeneralLinearGroup.mkOfDetNeZero, trace_fin_two]
  have d : (scaling k h).val.det = k := by
    simp [scaling, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]
  rw [tau, t, d]; field_simp; ring

lemma tauShift : tau (shift : GL (Fin 2) F) = 4 := by
  simp [tau, shift, GeneralLinearGroup.mkOfDetNeZero, trace_fin_two, det_fin_two]; norm_num

lemma shiftNe : mk (shift : GL (Fin 2) F) ≠ 1 := by
  rw [Ne, mkOne]
  rintro ⟨c, h⟩
  have := congrFun (congrFun h 0) 1
  simp [shift, GeneralLinearGroup.mkOfDetNeZero] at this

/-- The two eigenvalues; they agree if and only if `tau` is 4. -/
lemma eigenvalues (M : GL (Fin 2) ℂ) : ∃ m n : ℂ, m + n = M.val.trace ∧ m * n = M.val.det ∧
    (m = n ↔ tau M = 4) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.val.trace ^ 2 - 4 * M.val.det) two_pos
  refine ⟨(M.val.trace + s) / 2, (M.val.trace - s) / 2, by ring, by linear_combination hs / -4, ?_⟩
  rw [tau, div_eq_iff (detNe M), ← sub_eq_zero (b := 4 * _), ← hs, pow_eq_zero_iff two_ne_zero]
  constructor <;> intro h
  · linear_combination h
  · rw [h]; ring

lemma pairDet {k l : ℂ} (hk : k ≠ 0) (hl : l ≠ 0) (h : k + 1 / k = l + 1 / l) :
    ({l, l⁻¹} : Set ℂ) = {k, k⁻¹} := by
  have : (l - k) * (l - k⁻¹) = 0 := by
    field_simp at h ⊢; linear_combination -h
  rcases mul_eq_zero.mp this with e | e <;> rw [sub_eq_zero.mp e]
  rw [inv_inv, Set.pair_comm]

theorem parabolic {M : GL (Fin 2) ℂ} (hM : mk M ≠ 1) (h : tau M = 4) :
    (∃! z : OnePoint ℂ, M • z = z) ∧ IsConj (mk M) (mk shift) := by
  constructor
  · obtain ⟨m, n, t, d, e⟩ := eigenvalues M
    obtain rfl := e.mpr h
    obtain ⟨z, hz⟩ := lineOf (M := M.val) (m := m) (by rw [← t, ← d]; ring)
    refine ⟨z, (fixedIff M z).mpr ⟨m, hz⟩, fun w hw => ?_⟩
    obtain ⟨k, hk⟩ := (fixedIff M w).mp hw
    have r := rootOf hk
    have : k = m := by
      have : (k - m) ^ 2 = 0 := by rw [← t, ← d] at r; linear_combination r
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    subst this
    by_contra n
    exact hM ((mkOne M).mpr ⟨_, twoLines n hk hz⟩)
  · exact ((partA hM shiftNe).1 (by rw [h]; norm_num)).mpr (by rw [h, tauShift])

theorem twoFixed {M : GL (Fin 2) ℂ} (h : tau M ≠ 4) :
    {z : OnePoint ℂ | M • z = z}.encard = 2 ∧
    ∃ (k : ℂ) (h₀ : k ≠ 0), k ≠ 1 ∧ IsConj (mk M) (mk (scaling k h₀)) := by
  obtain ⟨m, n, t, d, e⟩ := eigenvalues M
  have mn : m ≠ n := fun k => h (e.mp k)
  have p : m * n ≠ 0 := d ▸ detNe M
  have m₀ := left_ne_zero_of_mul p
  have n₀ := right_ne_zero_of_mul p
  obtain ⟨z, hz⟩ := lineOf (M := M.val) (m := m) (by rw [← t, ← d]; ring)
  obtain ⟨w, hw⟩ := lineOf (M := M.val) (m := n) (by rw [← t, ← d]; ring)
  -- one line for each eigenvalue, else the matrix would be a multiple of the unit matrix
  have one {k : ℂ} {x y : OnePoint ℂ} (hx : Eigen M.val k x) (hy : Eigen M.val k y) : x = y := by
    by_contra q
    have s := twoLines q hx hy
    rw [s] at t d
    simp at t d
    apply mn
    have : (m - n) ^ 2 = 0 := by linear_combination (m + n + 2 * k) * t - 4 * d
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have zw : z ≠ w := by
    rintro rfl
    have : (m - n) • vec z = 0 := by rw [sub_smul, ← hz, ← hw, sub_self]
    rcases smul_eq_zero.mp this with q | q
    · exact mn (sub_eq_zero.mp q)
    · induction z using OnePoint.rec with
      | infty => simpa using congrFun q 0
      | coe x => simpa using congrFun q 1
  constructor
  · rw [show {z : OnePoint ℂ | M • z = z} = {z, w} from ?_, Set.encard_pair zw]
    ext x
    rw [Set.mem_ofPred_eq, fixedIff]
    constructor
    · rintro ⟨k, hk⟩
      have r := rootOf hk
      have : (k - m) * (k - n) = 0 := by rw [← t, ← d] at r; linear_combination r
      rcases mul_eq_zero.mp this with q | q <;> rw [sub_eq_zero.mp q] at hk
      · exact .inl (one hk hz)
      · exact .inr (one hk hw)
    · rintro (rfl | rfl)
      · exact ⟨m, hz⟩
      · exact ⟨n, hw⟩
  · refine ⟨m / n, div_ne_zero m₀ n₀, by rwa [Ne, div_eq_one_iff_eq n₀], ?_⟩
    have hD : (!![m, 0; 0, n] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simpa [det_fin_two] using ⟨m₀, n₀⟩
    have c : IsConj (GeneralLinearGroup.mkOfDetNeZero _ hD) M :=
      isConj_iff.mpr ⟨GeneralLinearGroup.mkOfDetNeZero _ (colNe zw), by
        rw [mul_inv_eq_iff_eq_mul]; exact Units.ext (eigenCol hz hw).symm⟩
    have s : mk (scaling (m / n) (div_ne_zero m₀ n₀)) =
        mk (GeneralLinearGroup.mkOfDetNeZero _ hD) := by
      refine mkEq.mpr ⟨n, n₀, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scaling, GeneralLinearGroup.mkOfDetNeZero]
      field_simp
    rw [s]
    exact (mk.map_isConj c).symm

/-! ### Step 4: part (c) -/

lemma realRoot {k : ℂ} {s : ℝ} (hk : k ≠ 0) (h : k + 1 / k = s) :
    k.re ^ 2 - k.im ^ 2 - s * k.re + 1 = 0 ∧ k.im * (2 * k.re - s) = 0 := by
  have e : k ^ 2 - s * k + 1 = 0 := by field_simp at h; linear_combination h
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp [sq] at a b
  exact ⟨by linear_combination a, by linear_combination b⟩

lemma normOne {k : ℂ} : ‖k‖ = 1 ↔ k.re ^ 2 + k.im ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg k) one_pos.le, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

theorem multiplier {k t : ℂ} (hk : k ≠ 0) (h₁ : k ≠ 1) (h : k + 1 / k = t - 2) :
    (‖k‖ = 1 ↔ ∃ r : ℝ, t = r ∧ 0 ≤ r ∧ r < 4) ∧
    ((∃ q : ℝ, 0 < q ∧ k = q) ↔ ∃ r : ℝ, t = r ∧ 4 < r) := by
  have real {r : ℝ} (e : t = r) := realRoot (s := r - 2) hk (by rw [h, e]; push_cast; ring)
  refine ⟨⟨fun n => ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- the inverse is the conjugate, and the sum is twice the real part
    have c : 1 / k = (starRingEnd ℂ) k := by
      rw [one_div, Complex.inv_def, Complex.normSq_eq_norm_sq, n]; simp
    rw [c, Complex.add_conj] at h
    have m := normOne.mp n
    refine ⟨2 * k.re + 2, by push_cast at h ⊢; linear_combination -h, by nlinarith, ?_⟩
    have : k.re ≠ 1 := fun e => h₁ (Complex.ext e (by
      rw [e] at m; simpa using m))
    have : k.re < 1 := lt_of_le_of_ne (by nlinarith) this
    linarith
  · rintro ⟨r, e, r₀, r₄⟩
    obtain ⟨a, b⟩ := real e
    rw [normOne]
    rcases mul_eq_zero.mp b with b | b
    · rw [b] at a ⊢
      have q : (k.re - (r - 2) / 2) ^ 2 = ((r - 2) ^ 2 - 4) / 4 := by linear_combination a
      have : (k.re - (r - 2) / 2) ^ 2 = 0 := le_antisymm (by rw [q]; nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff two_ne_zero |>.mp this
      linear_combination -a + 2 * k.re * this
    · linear_combination -a + k.re * b
  · rintro ⟨q, q₀, rfl⟩
    have q₁ : q ≠ 1 := fun e => h₁ (by rw [e]; simp)
    refine ⟨q + 1 / q + 2, by push_cast; linear_combination -h, ?_⟩
    have : q + 1 / q + 2 = 4 + (q - 1) ^ 2 / q := by field_simp; ring
    have p : 0 < (q - 1) ^ 2 / q := by
      have := sub_ne_zero.mpr q₁
      positivity
    linarith
  · rintro ⟨r, e, r₄⟩
    obtain ⟨a, b⟩ := real e
    have b₀ : k.im = 0 := by
      rcases mul_eq_zero.mp b with b | b
      · exact b
      · nlinarith [sq_nonneg k.im]
    rw [b₀] at a
    refine ⟨k.re, by nlinarith [sq_nonneg k.re], Complex.ext rfl (by simpa using b₀)⟩

/-- geo.inversion.moebius.proof. The facts on `tau` in the introduction, and parts (a), (b)
and (c). -/
theorem certificate :
    (∀ (F : Type*) [Field F] [DecidableEq F] (M N : GL (Fin 2) F),
      (mk M = mk N ↔ ∀ z : OnePoint F, M • z = N • z) ∧
      (mk M = 1 ↔ ∃ c : F, M.val = c • 1) ∧
      (mk M = mk N → tau M = tau N) ∧
      (mk M ≠ 1 → mk N ≠ 1 →
        (tau M ≠ 0 → (IsConj (mk M) (mk N) ↔ tau M = tau N)) ∧
        (tau M = 0 → (IsConj (mk M) (mk N) ↔
          tau N = 0 ∧ IsSquare (N.val.det / M.val.det))))) ∧
    (∀ z : ℂ, (shift : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = ((z + 1 : ℂ) : OnePoint ℂ)) ∧
    (∀ (k : ℂ) (h : k ≠ 0) (z : ℂ),
      scaling k h • (z : OnePoint ℂ) = ((k * z : ℂ) : OnePoint ℂ)) ∧
    (∀ M : GL (Fin 2) ℂ, mk M ≠ 1 →
      (tau M = 4 → (∃! z : OnePoint ℂ, M • z = z) ∧ IsConj (mk M) (mk shift)) ∧
      (tau M ≠ 4 → {z : OnePoint ℂ | M • z = z}.encard = 2 ∧
        ∃ (k : ℂ) (h : k ≠ 0), k ≠ 1 ∧ IsConj (mk M) (mk (scaling k h)) ∧
          k + 1 / k = tau M - 2 ∧
          (∀ (l : ℂ) (h' : l ≠ 0), IsConj (mk M) (mk (scaling l h')) →
            ({l, l⁻¹} : Set ℂ) = {k, k⁻¹}) ∧
          (‖k‖ = 1 ↔ ∃ r : ℝ, tau M = r ∧ 0 ≤ r ∧ r < 4) ∧
          ((∃ q : ℝ, 0 < q ∧ k = q) ↔ ∃ r : ℝ, tau M = r ∧ 4 < r))) := by
  refine ⟨fun F _ _ M N => ⟨sameMap M N, mkOne M, tauMk, partA⟩, shiftMap.1,
    fun k h => (scalingMap k h).1, fun M hM => ⟨parabolic hM, fun h => ?_⟩⟩
  obtain ⟨c, k, k₀, k₁, hk⟩ := twoFixed h
  have e : k + 1 / k = tau M - 2 := by rw [tauConj hk, tauScaling]; ring
  refine ⟨c, k, k₀, k₁, hk, e, fun l l₀ hl => pairDet k₀ l₀ ?_, multiplier k₀ k₁ e⟩
  rw [e, tauConj hl, tauScaling]; ring

end Arche.Lessons.CircleInversion.Moebius
