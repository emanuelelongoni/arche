import Mathlib
import Arche.Lessons.Linear.EulerRotation
import Arche.Lessons.Linear.PolesOfRotationGroup

namespace Arche.Lessons.Linear.SU2CoversSO3

open Matrix Real PolesOfRotationGroup
open scoped Quaternion ComplexConjugate
noncomputable section

local notation "H" => Quaternion ℝ
local notation "V" => Fin 3 → ℝ
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ
local notation "U" => specialUnitaryGroup (Fin 2) ℂ

/-- grp.linear.quaternions. The unitary subgroup, equivalently normSq one. -/
abbrev Q := ↥(unitary H)

open Quaternion

/-- grp.linear.quaternions. The pure embedding in the i,j,k order. -/
def vec : V →ₗ[ℝ] H where
  toFun x := ⟨0, x 0, x 1, x 2⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- grp.linear.quaternions. Recover the vector part. -/
def part : H →ₗ[ℝ] V where
  toFun q := ![q.imI, q.imJ, q.imK]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

/-- grp.linear.quaternions. Coordinates on the pure subspace. -/
theorem part_vec (x : V) : part (vec x) = x := by
  funext i; fin_cases i <;> rfl

/-- grp.linear.quaternions. The real and vector parts of a product. -/
theorem product (a b : ℝ) (x y : V) :
    ((a : H) + vec x) * ((b : H) + vec y) =
      ((a*b - x ⬝ᵥ y : ℝ) : H) + vec (a • y + b • x + x ⨯₃ y) := by
  ext <;> simp [vec, vecHead, vecTail, cross_apply, dotProduct, Fin.sum_univ_succ] <;> ring

/-- grp.linear.quaternions. Q6. -/
theorem pure_mul (x y : V) : vec x * vec y = -((x ⬝ᵥ y : ℝ) : H) + vec (x ⨯₃ y) := by
  simpa using product 0 0 x y

/-- grp.linear.quaternions. Pure square. -/
theorem square (x : V) (hx : x ⬝ᵥ x = 1) : vec x * vec x = -1 := by
  simp [pure_mul, hx, cross_self]

/-- grp.linear.quaternions. Q3 on pure inputs. -/
theorem norm_vec (x : V) : normSq (vec x) = x ⬝ᵥ x := by
  simp [normSq_def', vec, dotProduct, Fin.sum_univ_succ]; ring

/-- grp.linear.quaternions. Q5. -/
theorem unit_iff (q : H) : q ∈ unitary H ↔ normSq q = 1 := by
  rw [Unitary.mem_iff, Quaternion.self_mul_star, Quaternion.star_mul_self, and_self,
    ← Quaternion.coe_one, Quaternion.coe_inj]

/-- grp.linear.quaternions. Normalisation for a unit. -/
theorem norm_one (q : Q) : normSq q.val = 1 := (unit_iff _).mp q.property

/-- grp.linear.quaternions. The matrix in Q2. -/
def psi : H →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q :=
    let z : ℂ := ⟨q.re, q.imI⟩
    let w : ℂ := ⟨q.imJ, q.imK⟩
    !![z, w; -conj w, conj z]
  map_add' p q := by
    ext i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r q := by
    ext i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;> simp

/-- grp.linear.quaternions. Q2, the first row determines the quaternion. -/
theorem psi_inj : Function.Injective psi := by
  intro p q e
  exact Quaternion.ext p q (congrArg (fun A => (A 0 0).re) e)
    (congrArg (fun A => (A 0 0).im) e) (congrArg (fun A => (A 0 1).re) e)
    (congrArg (fun A => (A 0 1).im) e)

/-- grp.linear.quaternions. Q2, identity. -/
theorem psi_one : psi 1 = 1 := by
  ext i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;> simp [psi]

/-- grp.linear.quaternions. Q2, products. -/
theorem psi_mul (p q : H) : psi (p*q) = psi p * psi q := by
  ext i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [psi, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- grp.linear.quaternions. Q2, conjugation. -/
theorem psi_star (q : H) : psi (star q) = star (psi q) := by
  ext i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [psi]

/-- grp.linear.quaternions. Q2, determinant. -/
theorem psi_det (q : H) : (psi q).det = ↑(normSq q : ℝ) := by
  apply Complex.ext <;> simp [psi, det_fin_two, normSq_def', sq] <;> ring

/-- grp.linear.quaternions. Q5, restrict the matrix representation. -/
def psiHom : Q →* U where
  toFun q := ⟨psi q.val, mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr (by rw [← psi_star, ← psi_mul, q.property.2, psi_one]),
      by rw [psi_det, norm_one]; simp⟩⟩
  map_one' := Subtype.ext psi_one
  map_mul' p q := Subtype.ext (psi_mul p.val q.val)

/-- grp.linear.quaternions. Q5, compare the adjugate with the adjoint. -/
theorem psi_onto : Function.Surjective psiHom := by
  intro B
  obtain ⟨h, d⟩ := mem_specialUnitaryGroup_iff.mp B.property
  have adj : B.val.adjugate = star B.val := by
    calc
      _ = star B.val * (B.val * B.val.adjugate) := by
        rw [← mul_assoc, mem_unitaryGroup_iff'.mp h, one_mul]
      _ = _ := by rw [mul_adjugate, d, one_smul, mul_one]
  rw [adjugate_fin_two, star_eq_conjTranspose] at adj
  have y : B.val 1 1 = conj (B.val 0 0) := congrArg (fun A => A 0 0) adj
  have x : -B.val 1 0 = conj (B.val 0 1) := congrArg (fun A => A 1 0) adj
  let q : H := ⟨(B.val 0 0).re, (B.val 0 0).im, (B.val 0 1).re, (B.val 0 1).im⟩
  have eq : psi q = B.val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (neg_eq_iff_eq_neg.mp x).symm
    · exact y.symm
  have n : normSq q = 1 := by
    apply Complex.ofReal_injective
    rw [← psi_det, eq, d, Complex.ofReal_one]
  exact ⟨⟨q, (unit_iff _).mpr n⟩, Subtype.ext eq⟩

/-- grp.linear.quaternions. Q5, the group isomorphism induced by Psi. -/
def su2 : Q ≃* U :=
  MulEquiv.ofBijective psiHom ⟨fun _ _ h => Subtype.ext (psi_inj (congrArg Subtype.val h)),
    psi_onto⟩

/-- grp.linear.quaternions. Q7, a point on the circle about u. -/
def polar (u : V) (hu : u ⬝ᵥ u = 1) (t : ℝ) : Q :=
  ⟨cos t • (1 : H) + sin t • vec u, (unit_iff _).mpr (by
    simp [normSq_def', vec]
    simp [dotProduct, Fin.sum_univ_succ] at hu
    linear_combination Real.cos_sq_add_sin_sq t + sin t ^ 2 * hu)⟩

/-- grp.linear.quaternions. Q7, angle addition. -/
theorem polar_mul (u : V) (hu : u ⬝ᵥ u = 1) (s t : ℝ) :
    polar u hu s * polar u hu t = polar u hu (s+t) := by
  apply Subtype.ext
  change (cos s • (1 : H) + sin s • vec u) * (cos t • (1 : H) + sin t • vec u) =
    cos (s+t) • (1 : H) + sin (s+t) • vec u
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    square u hu, Real.cos_add, Real.sin_add]
  module

/-- grp.linear.quaternions. Q7, including negative powers. -/
theorem polar_pow (u : V) (hu : u ⬝ᵥ u = 1) (t : ℝ) (n : ℤ) :
    polar u hu t ^ n = polar u hu (n*t) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; apply Subtype.ext; simp [polar]
  | succ n ih =>
    rw [_root_.zpow_add, zpow_one, ih, polar_mul]; push_cast; ring_nf
  | pred n ih =>
    rw [_root_.zpow_sub, zpow_one, mul_inv_eq_iff_eq_mul, ih, polar_mul]; push_cast; ring_nf

/-- grp.linear.quaternions. Q7, existence including both real endpoints. -/
theorem exists_polar (q : Q) : ∃ (u : V) (hu : u ⬝ᵥ u = 1) (t : ℝ), q = polar u hu t := by
  let x := part q.val
  let a := q.val.re
  have split : q.val = a • (1 : H) + vec x := by ext <;> simp [a, x, vec, part]
  have h : a^2 + x ⬝ᵥ x = 1 := by
    have e := norm_one q
    rw [normSq_def'] at e
    simp [a, x, part, dotProduct, Fin.sum_univ_succ]
    linarith
  have pos : 0 ≤ x ⬝ᵥ x := by rw [← norm_vec]; exact normSq_nonneg
  let r := √(x ⬝ᵥ x)
  have ex : ∃ u : V, u ⬝ᵥ u = 1 ∧ r • u = x := by
    by_cases hz : x = 0
    · exact ⟨![1,0,0], by simp [dotProduct, Fin.sum_univ_succ], by simp [r, hz]⟩
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr
      (lt_of_le_of_ne pos (Ne.symm (mt dotProduct_self_eq_zero.mp hz)))).ne'
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr x⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, show r^2 = x ⬝ᵥ x from Real.sq_sqrt pos]
    exact inv_mul_cancel₀ (mt dotProduct_self_eq_zero.mp hz)
  obtain ⟨u, hu, e⟩ := ex
  refine ⟨u, hu, arccos a, Subtype.ext ?_⟩
  change q.val = cos (arccos a) • (1 : H) + sin (arccos a) • vec u
  rw [Real.cos_arccos (by nlinarith) (by nlinarith), Real.sin_arccos,
    show 1 - a^2 = x ⬝ᵥ x by linarith, ← map_smul, show √(x ⬝ᵥ x) • u = x from e, ← split]

/-- grp.linear.quaternions. Q1 and Q5, the signed basis. -/
def basis : Fin 3 → H := fun i => vec (Pi.single i 1)

/-- grp.linear.quaternions. Q1 multiplication rules and Q5 membership. -/
def BasisFacts : Prop :=
  let i := basis 0
  let j := basis 1
  let k := basis 2
  i*i = -1 ∧ j*j = -1 ∧ k*k = -1 ∧
  i*j = k ∧ j*i = -k ∧ j*k = i ∧ k*j = -i ∧ k*i = j ∧ i*k = -j ∧
  ∀ x ∈ ({1,-1,i,-i,j,-j,k,-k} : Set H), x ∈ unitary H

/-- grp.linear.quaternions. Compute on the signed basis. -/
theorem basisFacts : BasisFacts := by
  simp only [BasisFacts, Set.mem_insert_iff, Set.mem_singleton_iff, unit_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro x h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [basis, normSq_def', vec, Pi.single_apply])
    | (ext <;> norm_num [basis, vec, Pi.single_apply])

/-- grp.linear.quaternions. The eight signed basis elements in H. -/
def signedBasis : Set H :=
  {1, -1, basis 0, -basis 0, basis 1, -basis 1, basis 2, -basis 2}

/-- grp.linear.quaternions. Q5, closure of the signed basis by Q1. -/
def q8 : Subgroup Q where
  carrier := {q | q.val ∈ signedBasis}
  one_mem' := by change (1 : H) ∈ signedBasis; simp [signedBasis]
  mul_mem' := by
    intro a b ha hb
    change a.val * b.val ∈ signedBasis
    obtain ⟨ii, jj, kk, ij, ji, jk, kj, ki, ik, _⟩ := basisFacts
    simp only [Set.mem_ofPred_eq, signedBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with h|h|h|h|h|h|h|h <;> rcases hb with g|g|g|g|g|g|g|g <;>
      rw [h, g] <;> simp [signedBasis, ii, jj, kk, ij, ji, jk, kj, ki, ik]
  inv_mem' := by
    intro a ha
    change star a.val ∈ signedBasis
    have neg (i : Fin 3) : star (basis i) = -basis i := by ext <;> simp [basis, vec]
    simp only [Set.mem_ofPred_eq, signedBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with h|h|h|h|h|h|h|h <;> rw [h] <;> simp [signedBasis, neg]

/-- grp.linear.quaternions. Q5, restriction to the matrix group of grp.zoo.q8,
whose matrices are the Psi images of the signed basis. -/
def q8Iso : q8 ≃* q8.map psiHom := q8.equivMapOfInjective psiHom su2.injective

/-- grp.linear.quaternions. Q1–Q8 for Mathlib's real quaternion algebra.
Bilinearity, associativity, identity and the group of nonzero elements use the
Algebra and DivisionRing instances. Q5 includes the signed basis and its table
and the actual SU(2) equivalence. No separate abstract presentation of Q8.
Q8 is expressed as the square criterion. -/
theorem quaternions :
    (∀ (a b : ℝ) (x y : V),
      ((a : H) + vec x) * (((b : ℝ) : H) + vec y) =
      ((a*b - x ⬝ᵥ y : ℝ) : H) + vec (a • y + b • x + x ⨯₃ y)) ∧
    (∀ q : H, q ∈ unitary H ↔ normSq q = 1) ∧
    BasisFacts ∧ (∀ q : q8, (q8Iso q).val = psiHom q.val) ∧ (∀ r : ℝ, ∀ q : H, (r : H) * q = q * r) ∧
    Function.Injective psi ∧ psi 1 = 1 ∧ (∀ p q, psi (p*q) = psi p * psi q) ∧
    (∀ q, psi (star q) = star (psi q)) ∧ (∀ q, (psi q).det = ↑(normSq q : ℝ)) ∧
    (∀ p q : H, star (p*q) = star q * star p ∧ normSq (p*q) = normSq p * normSq q) ∧
    (∀ q : H, q * star q = ↑(normSq q : ℝ) ∧ star q * q = ↑(normSq q : ℝ) ∧
      q⁻¹ = (normSq q)⁻¹ • star q ∧ (q ≠ 0 → q*q⁻¹ = 1 ∧ q⁻¹*q = 1)) ∧
    (∀ p q : H, p*q = 0 → p = 0 ∨ q = 0) ∧
    (∀ q : Q, q.val⁻¹ = star q.val ∧ (su2 q).val = psi q.val) ∧
    (∀ x y, vec x * vec y = -((x ⬝ᵥ y : ℝ) : H) + vec (x ⨯₃ y)) ∧
    (∀ x, vec x * vec x = -((x ⬝ᵥ x : ℝ) : H)) ∧
    (∀ x y : V, x ⬝ᵥ y = 0 → vec x * vec y = vec (x ⨯₃ y) ∧ vec y * vec x = -(vec x * vec y)) ∧
    (∀ u hu s t, polar u hu s * polar u hu t = polar u hu (s+t)) ∧
    (∀ u hu t (n : ℤ), polar u hu t ^ n = polar u hu (n*t)) ∧
    (∀ q : Q, ∃ u hu t, q = polar u hu t) ∧
    ∀ q : H, q^2 = 1 ↔ q = 1 ∨ q = -1 := by
  refine ⟨product, unit_iff, basisFacts, fun _ => rfl, Quaternion.coe_commutes, psi_inj, psi_one, psi_mul,
    psi_star, psi_det, fun p q => ⟨star_mul p q, map_mul normSq p q⟩,
    fun q => ⟨Quaternion.self_mul_star q, Quaternion.star_mul_self q, Quaternion.inv_def q,
      fun h => ⟨mul_inv_cancel₀ h, inv_mul_cancel₀ h⟩⟩, fun _ _ => mul_eq_zero.mp,
    fun q => ⟨by rw [Quaternion.inv_def, norm_one, inv_one, one_smul], rfl⟩,
    pure_mul, fun x => by simp [pure_mul, cross_self], ?_, polar_mul, polar_pow,
    exists_polar, fun _ => sq_eq_one_iff⟩
  intro x y h
  rw [pure_mul, pure_mul, dotProduct_comm y x, h, ← cross_anticomm x y,
    map_neg, Quaternion.coe_zero, neg_zero, zero_add, zero_add]
  exact ⟨rfl, rfl⟩

/-- grp.linear.su2-covers-so3. Matrix of the linear vector part of conjugation. -/
def mat (q : Q) : M :=
  LinearMap.toMatrix' (R := ℝ) (m := Fin 3) (n := Fin 3)
    { toFun := fun x => part (q.val * vec x * star q.val)
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step pure, including orthogonality by polarisation before computing the sign. -/
theorem pureStep (q : Q) :
    (∀ x, vec (mat q *ᵥ x) = q.val * vec x * star q.val) ∧
    (∀ x, (mat q *ᵥ x) ⬝ᵥ (mat q *ᵥ x) = x ⬝ᵥ x) ∧
    mat q ∈ orthogonalGroup (Fin 3) ℝ := by
  have pureEq (x : V) : vec (mat q *ᵥ x) = q.val * vec x * star q.val := by
    have neg : star (vec x) = -vec x := by ext <;> simp [vec]
    let y := q.val * vec x * star q.val
    have hy : star y = -y := by simp [y, star_mul, neg, mul_assoc]
    have zero : y.re = 0 := by
      have e := congrArg (fun z : H => z.re) hy
      rw [re_star, re_neg] at e
      linarith
    rw [mat, LinearMap.toMatrix'_mulVec]
    change vec (part y) = y
    ext <;> simp [vec, part, zero]
  have length (x : V) : (mat q *ᵥ x) ⬝ᵥ (mat q *ᵥ x) = x ⬝ᵥ x := by
    rw [← norm_vec, pureEq, map_mul, map_mul, normSq_star, norm_one, one_mul, mul_one, norm_vec]
  refine ⟨pureEq, length, (mem_orthogonalGroup_iff' _ _).mpr ?_⟩
  have dot (x y : V) : (mat q *ᵥ x) ⬝ᵥ (mat q *ᵥ y) = x ⬝ᵥ y := by
    have e := length (x+y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, length,
      dotProduct_comm y x, dotProduct_comm (mat q *ᵥ y) (mat q *ᵥ x)] at e
    linarith
  ext i j
  change (mat q).col i ⬝ᵥ (mat q).col j = _
  simpa [dotProduct_single, Pi.single_apply, Matrix.one_apply, eq_comm] using
    dot (Pi.single i 1) (Pi.single j 1)

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step hom, still at the matrix level. -/
theorem homStep : mat 1 = 1 ∧ ∀ p q, mat (p*q) = mat p * mat q := by
  have inj : Function.Injective vec := Function.LeftInverse.injective part_vec
  constructor
  · apply ext_iff_mulVec.mpr
    intro x
    apply inj
    rw [(pureStep _).1, one_mulVec]
    change (1 : H) * vec x * star 1 = _
    simp
  · intro p q
    apply ext_iff_mulVec.mpr
    intro x
    apply inj
    rw [(pureStep _).1, ← mulVec_mulVec, (pureStep _).1, (pureStep _).1]
    change p.val * q.val * vec x * star (p.val * q.val) = _
    simp only [star_mul, mul_assoc]

/-- grp.linear.su2-covers-so3. The frame facts are independent of the finite
subgroup parameter in the poles theorem, so specialise it to the trivial group. -/
theorem frames : FrameFacts := (polesOfRotationGroup ⊥).1

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step rotation (a). The third coordinate of the unit normal is the determinant. -/
theorem frameProducts (P : M) (hp : P ∈ S) :
    let u := vec (P.col 0)
    let v := vec (P.col 1)
    let w := vec (P.col 2)
    u*v = w ∧ v*w = u ∧ w*u = v ∧ v*u = -w ∧ w*v = -u ∧ u*w = -v := by
  let u := P.col 0
  let v := P.col 1
  let w := P.col 2
  have orth (i j : Fin 3) : P.col i ⬝ᵥ P.col j = (1 : M) i j :=
    congrArg (fun A => A i j) ((mem_orthogonalGroup_iff' _ _).mp hp.1)
  have hu : u ⬝ᵥ u = 1 := (orth 0 0).trans (by simp)
  have hv : v ⬝ᵥ v = 1 := (orth 1 1).trans (by simp)
  have hw : w ⬝ᵥ w = 1 := (orth 2 2).trans (by simp)
  have huv : u ⬝ᵥ v = 0 := (orth 0 1).trans (by simp)
  have anti (x y : V) (h : x ⬝ᵥ y = 0) : vec y * vec x = -(vec x * vec y) := by
    rw [pure_mul, pure_mul, dotProduct_comm y x, h, ← cross_anticomm x y, map_neg, Quaternion.coe_zero, neg_zero, zero_add, zero_add]
  have uv : vec u * vec v = vec (u ⨯₃ v) := by simp [pure_mul, huv]
  let n := u ⨯₃ v
  have hn : n ⬝ᵥ n = 1 := by
    rw [← norm_vec, show vec n = _ from uv.symm, map_mul, norm_vec, norm_vec, hu, hv, one_mul]
  let d := w ⬝ᵥ n
  have coords : Pᵀ *ᵥ n = Pi.single 2 d := by
    funext i
    change P.col i ⬝ᵥ n = _
    fin_cases i
    · simp [u, n]
    · simp [v, n]
    · simp [d, w]
  have line : n = d • w := by
    have e := congrArg (fun x => P *ᵥ x) coords
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hp.1, one_mulVec, mulVec_single] at e
    exact e.trans (by funext i; exact mul_comm _ _)
  have signs : d = 1 ∨ d = -1 := by
    apply sq_eq_one_iff.mp
    rw [line, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one] at hn
    exact (sq d).trans hn
  have det : P.det = d := by
    simp [det_fin_three, d, n, u, v, w, dotProduct, cross_apply, Fin.sum_univ_succ]; ring
  have pos : d = 1 := signs.resolve_right (by have h : P.det = 1 := hp.2; linarith)
  have e : vec u * vec v = vec w := uv.trans (congrArg vec (by change n = w; rw [line, pos, one_smul]))
  have rev := (anti u v huv).trans (congrArg Neg.neg e)
  have vw : vec v * vec w = vec u := by
    rw [← e, ← mul_assoc, rev, ← e, neg_mul, mul_assoc, square v hv, mul_neg_one, neg_neg]
  have wu : vec w * vec u = vec v := by
    rw [← e, mul_assoc, rev, ← e, mul_neg, ← mul_assoc, square u hu, neg_one_mul, neg_neg]
  exact ⟨e, vw, wu, rev,
    (anti v w ((orth 1 2).trans (by simp))).trans (congrArg Neg.neg vw),
    (anti w u ((orth 2 0).trans (by simp))).trans (congrArg Neg.neg wu)⟩

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step rotation (b)–(d), in a positive frame beginning with u. -/
theorem rotationStep (u : V) (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    mat (polar u hu t) = (rho u hu (2*t)).val := by
  obtain ⟨P, hp, eu⟩ := (EulerRotation.rotation 1 (Submonoid.one_mem _) u hu (one_mulVec _)).1
  obtain ⟨uv, _vw, wu, vu, _wv, uw⟩ := frameProducts P hp
  rw [eu] at uv wu vu uw
  let q := polar u hu t
  let c := cos t
  let s := sin t
  let v := P.col 1
  let w := P.col 2
  have inj : Function.Injective vec := Function.LeftInverse.injective part_vec
  have f : q.val = c • (1 : H) + s • vec u := rfl
  have g : star q.val = c • (1 : H) - s • vec u := by
    rw [f]; ext <;> simp [vec, sub_eq_add_neg]
  -- (b) The axis commutes with q.
  have fixed : mat q *ᵥ u = u := by
    have eq : q.val * vec u = vec u * q.val := by
      rw [f, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, one_mul, mul_one]
    apply inj
    rw [(pureStep _).1, eq, mul_assoc, q.property.2, mul_one]
  -- (c) Multiply from both sides in the perpendicular plane.
  have qv : q.val * vec v = c • vec v + s • vec w := by
    rw [f, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, uv]
  have qw : q.val * vec w = c • vec w - s • vec v := by
    rw [f, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, uw, smul_neg, sub_eq_add_neg]
  have turnV : mat q *ᵥ v = cos (2*t) • v + sin (2*t) • w := by
    apply inj
    rw [(pureStep _).1, qv, g, map_add, map_smul, map_smul, Real.cos_two_mul', Real.sin_two_mul]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, vu, wu, c, s, v, w]
    module
  have turnW : mat q *ᵥ w = (-sin (2*t)) • v + cos (2*t) • w := by
    apply inj
    rw [(pureStep _).1, qw, g, map_add, map_smul, map_smul, Real.cos_two_mul', Real.sin_two_mul]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, vu, wu, c, s, v, w]
    module
  -- (d) Read the three columns, then cancel the frame.
  have block : mat q * P = P * EulerRotation.rot (2*t) := by
    have h (j : Fin 3) : (mat q * P).col j = (P * EulerRotation.rot (2*t)).col j := by
      rw [col_mul_eq_mulVec_col]
      fin_cases j
      · change mat q *ᵥ P.col 0 = (P * EulerRotation.rot (2*t)).col 0
        rw [eu, fixed, ← eu]; funext i; simp [Matrix.mul_apply, EulerRotation.rot, Fin.sum_univ_succ]
      · change mat q *ᵥ v = (P * EulerRotation.rot (2*t)).col 1
        rw [turnV]; funext i; simp [v, w, Matrix.mul_apply, EulerRotation.rot, Fin.sum_univ_succ]; ring
      · change mat q *ᵥ w = (P * EulerRotation.rot (2*t)).col 2
        rw [turnW]; funext i; simp [v, w, Matrix.mul_apply, EulerRotation.rot, Fin.sum_univ_succ]; ring
    exact Matrix.ext fun i j => congrFun (h j) i
  let B : S := ⟨P, hp⟩
  have e := (frames u hu (2*t)).2.1 B eu
  rw [eq_mul_inv_iff_mul_eq] at e
  have eq : (rho u hu (2*t)).val * P = P * EulerRotation.rot (2*t) := congrArg Subtype.val e
  have h := congrArg (fun A => A * Pᵀ) (block.trans eq.symm)
  simpa only [Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).mp hp.1, mul_one] using h

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
End of rotation. The positive determinant comes solely from the block rotation. -/
theorem mat_mem (q : Q) : mat q ∈ S := by
  obtain ⟨u, hu, t, rfl⟩ := exists_polar q
  rw [rotationStep]
  exact (rho u hu (2*t)).property

/-- grp.linear.su2-covers-so3. The covering homomorphism on unit quaternions. -/
def pi : Q →* S where
  toFun q := ⟨mat q, mat_mem q⟩
  map_one' := Subtype.ext homStep.1
  map_mul' p q := Subtype.ext (homStep.2 p q)

/-- grp.linear.su2-covers-so3. Conjugation on pure quaternions. -/
theorem pi_apply (q : Q) (x : V) :
    vec ((pi q).val *ᵥ x) = q.val * vec x * star q.val := (pureStep q).1 x

/-- grp.linear.su2-covers-so3. Doubling in the existing rho convention. -/
theorem pi_polar (u : V) (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    pi (polar u hu t) = rho u hu (2*t) := Subtype.ext (rotationStep u hu t)

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step onto. Euler's fixed axis, the stabiliser block, then the half angle. -/
theorem onto : Function.Surjective pi := by
  intro A
  obtain ⟨u, hu, fixed⟩ := (EulerRotation.eulerRotation A.val A.property).1
  obtain ⟨⟨P, hp, eu⟩, _, _, t, _, _, _, form⟩ :=
    EulerRotation.rotation A.val A.property u hu fixed
  refine ⟨polar u hu (t/2), ?_⟩
  rw [pi_polar, show 2*(t/2) = t by ring, (frames u hu t).2.1 ⟨P, hp⟩ eu]
  exact (eq_mul_inv_iff_mul_eq.mpr (Subtype.ext (form P hp eu).1)).symm

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step kernel. Read full turns in rho before simplifying the polar form. -/
theorem kernel (q : Q) : pi q = 1 ↔ q = 1 ∨ q = -1 := by
  constructor
  · obtain ⟨u, hu, t, rfl⟩ := exists_polar q
    rw [pi_polar, (frames u hu (2*t)).2.2]
    rintro ⟨k, hk⟩
    have hs : sin t = 0 := Real.sin_eq_zero_iff.mpr ⟨k, by linarith⟩
    have hc : cos t ^ 2 = 1 := by simpa [hs] using Real.cos_sq_add_sin_sq t
    rcases sq_eq_one_iff.mp hc with h|h
    · left; apply Subtype.ext; simp [polar, hs, h]
    · right; apply Subtype.ext; simp [polar, hs, h]; rfl
  · rintro (rfl|rfl)
    · exact map_one pi
    · apply Subtype.ext
      apply ext_iff_mulVec.mpr
      intro x
      apply (show Function.LeftInverse part vec from part_vec).injective
      rw [pi_apply]
      change (-1 : H) * vec x * star (-1) = vec ((1 : M) *ᵥ x)
      simp

/-- grp.linear.su2-covers-so3. Step kernel, the two lifts. -/
theorem fibers (p q : Q) : pi p = pi q ↔ p = q ∨ p = -q := by
  rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul, kernel,
    inv_mul_eq_one, eq_comm (a := q), inv_mul_eq_iff_eq_mul]
  have e : q * (-1) = -q := Subtype.ext (show q.val * (-1 : H) = -q.val by simp)
  rw [e]

/-- grp.linear.su2-covers-so3. Step quotient, the first isomorphism theorem. -/
def quotient : Q ⧸ pi.ker ≃* S := QuotientGroup.quotientKerEquivOfSurjective pi onto

/-- grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
Step quotient, normalise a nonzero pure vector and use the kernel. -/
theorem centre (z : Q) : z ∈ Subgroup.center Q ↔ z = 1 ∨ z = -1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    apply (kernel z).mp
    apply Subtype.ext
    apply ext_iff_mulVec.mpr
    intro x
    have comm : vec x * z.val = z.val * vec x := by
      by_cases hx : vec x = 0
      · simp [hx]
      let r := √(normSq (vec x))
      have hr : r ≠ 0 := (Real.sqrt_pos.mpr
        (lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hx)))).ne'
      have hn : normSq (r⁻¹ • vec x) = 1 := by
        rw [normSq_smul, inv_pow, show r^2 = normSq (vec x) from Real.sq_sqrt normSq_nonneg]
        exact inv_mul_cancel₀ (normSq_ne_zero.mpr hx)
      have e : (r⁻¹ • vec x) * z.val = z.val * (r⁻¹ • vec x) :=
        congrArg Subtype.val (h ⟨_, (unit_iff _).mpr hn⟩)
      rw [smul_mul_assoc, mul_smul_comm] at e
      exact smul_right_injective _ (inv_ne_zero hr) e
    apply (show Function.LeftInverse part vec from part_vec).injective
    rw [pi_apply, ← comm, mul_assoc, z.property.2, mul_one]
    exact congrArg vec (one_mulVec x).symm
  · rintro (rfl|rfl) g
    · simp
    · apply Subtype.ext
      change g.val * (-1 : H) = (-1 : H) * g.val
      simp

/-- grp.linear.su2-covers-so3. The two lifts are distinct. -/
theorem ne_neg (q : Q) : q ≠ -q := by
  intro e
  have h : q.val = -q.val := congrArg Subtype.val e
  have zero : q.val = 0 := by
    have a : (2 : ℝ) • q.val = 0 := by rw [two_smul ℝ, ← sub_neg_eq_add, ← h, sub_self]
    exact (smul_eq_zero.mp a).resolve_left (by norm_num)
  have := norm_one q
  simp [zero] at this

/-- grp.linear.su2-covers-so3, parts 1–6, by
grp.linear.su2-covers-so3.proof-compute-the-rotation-of-a-unit-quaternion.
The linear action is matrix multiplication. Its orientation follows from
the doubled-angle block. The quotient map is specified on every class. -/
theorem su2CoversSO3 :
    (∀ q x, vec ((pi q).val *ᵥ x) = q.val * vec x * star q.val ∧
      (pi q).val ∈ S) ∧
    (∀ p q, pi (p*q) = pi p * pi q) ∧
    (∀ u hu t, pi (polar u hu t) = rho u hu (2*t)) ∧
    Function.Surjective pi ∧
    (∀ q, pi q = 1 ↔ q = 1 ∨ q = -1) ∧
    (∀ p q, pi p = pi q ↔ p = q ∨ p = -q) ∧ (∀ q : Q, q ≠ -q) ∧
    (∀ q : Q, quotient (QuotientGroup.mk q) = pi q) ∧
    ∀ z : Q, z ∈ Subgroup.center Q ↔ z = 1 ∨ z = -1 := by
  -- pure: length and orthogonality are proved in pureStep.
  have pureAction := fun q x => (pureStep q).1 x
  -- hom: homStep gives the underlying matrix identity.
  have hom : ∀ p q, pi (p*q) = pi p * pi q := fun p q => Subtype.ext (homStep.2 p q)
  -- rotation: frameProducts, rotationStep and mat_mem supply orientation.
  have rotation := pi_polar
  -- onto: Euler and the half angle.
  have surj := onto
  -- kernel: full turns, then compare the two lifts.
  have ker := kernel
  have lifts := fibers
  -- quotient: first isomorphism theorem and the centre via the kernel.
  have induced : ∀ q : Q, quotient (QuotientGroup.mk q) = pi q := fun _ => rfl
  exact ⟨fun q x => ⟨pureAction q x, mat_mem q⟩, hom, rotation, surj, ker,
    lifts, ne_neg, induced, centre⟩


end
end Arche.Lessons.Linear.SU2CoversSO3
