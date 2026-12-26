import Arche.Lessons.Next.N10Circles.Antipodes
import Arche.Lessons.CircleInversion.Stereographic

/-! geo.circles.turns.proof: the fractional linear maps that are rotations of the sphere. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Turns

open Complex OnePoint Matrix.ProjGenLinGroup SharedD Filter Topology
open Arche.Lessons.CircleInversion.Shared (Plane)
open Arche.Lessons.CircleInversion.Circles (bar bar_coe bar_infty bar_bar)
open Arche.Lessons.CircleInversion.Moebius (tau scaling scalingMap tauScaling tauConj pairDet mkEq
  sameMap fixedIff lineOf eigenvalues)
open Arche.Lessons.CircleInversion.Stereographic
open Antipodes (anti anti_infty anti_zero anti_coe)
open scoped ComplexConjugate MatrixGroups

/-! ### The inverse of the projection, and vectors of the space -/

/-- The inverse of the stereographic projection on the whole extended plane. -/
def Psi (z : Plane) : Space := OnePoint.elim z N psi

lemma Psi_infty : Psi ∞ = N := rfl
lemma Psi_coe (z : ℂ) : Psi z = psi z := rfl

lemma Psi_mem (z : Plane) : Psi z ∈ S := by
  induction z using OnePoint.rec with
  | infty => exact northS
  | coe z => exact psiS z

lemma phi_Psi (z : Plane) : phi (Psi z) = z := by
  induction z using OnePoint.rec with
  | infty => exact phiN
  | coe z => exact phiPsi z

lemma Psi_phi {P : Space} (h : P ∈ S) : Psi (phi P) = P :=
  bijection.injOn (Psi_mem _) h (phi_Psi _)

lemma Psi_injective : Function.Injective Psi := fun x y h => by rw [← phi_Psi x, h, phi_Psi]

def cross (P Q : Space) : Space :=
  !₂[P 1 * Q 2 - P 2 * Q 1, P 2 * Q 0 - P 0 * Q 2, P 0 * Q 1 - P 1 * Q 0]

/-- The rotation by the angle `θ` about the axis through `0` and the point `u` of the sphere. The
part of `P` along `u` stays, and the part perpendicular to `u` is turned by `θ`. -/
def rot (u : Space) (θ : ℝ) (P : Space) : Space :=
  Real.cos θ • P + Real.sin θ • cross u P + ((1 - Real.cos θ) * dot u P) • u

lemma add0 (P Q : Space) (i : Fin 3) : (P + Q) i = P i + Q i := rfl
lemma smul0 (t : ℝ) (P : Space) (i : Fin 3) : (t • P) i = t * P i := rfl
lemma neg0 (P : Space) (i : Fin 3) : (-P) i = -P i := rfl
lemma cross0 (P Q : Space) : cross P Q 0 = P 1 * Q 2 - P 2 * Q 1 := rfl
lemma cross1 (P Q : Space) : cross P Q 1 = P 2 * Q 0 - P 0 * Q 2 := rfl
lemma cross2 (P Q : Space) : cross P Q 2 = P 0 * Q 1 - P 1 * Q 0 := rfl

macro "coords" : tactic =>
  `(tactic| simp only [rot, dot, add0, smul0, neg0, cross0, cross1, cross2])

lemma memS (P : Space) : P ∈ S ↔ dot P P = 1 := by
  change P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 ↔ _
  rw [dot, sq, sq, sq]

lemma dot_comm (P Q : Space) : dot P Q = dot Q P := by coords; ring
lemma dot_add (P Q R : Space) : dot (P + Q) R = dot P R + dot Q R := by coords; ring
lemma dot_smul (t : ℝ) (P R : Space) : dot (t • P) R = t * dot P R := by coords; ring

lemma neg_mem {P : Space} (h : P ∈ S) : -P ∈ S := by
  rw [memS] at h ⊢; rw [← h]; coords; ring

/-- Three orthonormal vectors are a basis. -/
lemma complete {a b c : Space} (aa : dot a a = 1) (bb : dot b b = 1) (cc : dot c c = 1)
    (ab : dot a b = 0) (ac : dot a c = 0) (bc : dot b c = 0) (P : Space) :
    P = dot P a • a + dot P b • b + dot P c • c := by
  let O : Matrix (Fin 3) (Fin 3) ℝ := !![a 0, a 1, a 2; b 0, b 1, b 2; c 0, c 1, c 2]
  simp only [dot] at aa bb cc ab ac bc
  have h : O * O.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [O, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have h' := mul_eq_one_comm.mp h
  have e (i j : Fin 3) := congrFun (congrFun h' i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at e
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e11 := e 1 1
  have e12 := e 1 2
  have e22 := e 2 2
  simp [O] at e00 e01 e02 e11 e12 e22
  refine spaceExt ?_ ?_ ?_ <;> coords
  · linear_combination -P 0 * e00 - P 1 * e01 - P 2 * e02
  · linear_combination -P 0 * e01 - P 1 * e11 - P 2 * e12
  · linear_combination -P 0 * e02 - P 1 * e12 - P 2 * e22

/-- A unit vector perpendicular to `u`. -/
lemma perpendicular {u : Space} (hu : u ∈ S) : ∃ v ∈ S, dot u v = 0 := by
  change u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 at hu
  by_cases h : u 0 ^ 2 + u 1 ^ 2 = 0
  · have : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact ⟨!₂[1, 0, 0], by simp [S], by simp [dot, this]⟩
  · have p : 0 < u 0 ^ 2 + u 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have q := Real.sq_sqrt p.le
    have q0 := (Real.sqrt_pos.mpr p).ne'
    refine ⟨!₂[-u 1 / √(u 0 ^ 2 + u 1 ^ 2), u 0 / √(u 0 ^ 2 + u 1 ^ 2), 0], ?_, ?_⟩
    · change (-u 1 / √(u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (u 0 / √(u 0 ^ 2 + u 1 ^ 2)) ^ 2 + 0 ^ 2 = 1
      rw [div_pow, div_pow, q]; field_simp; ring
    · change u 0 * (-u 1 / √(u 0 ^ 2 + u 1 ^ 2)) + u 1 * (u 0 / √(u 0 ^ 2 + u 1 ^ 2)) + u 2 * 0 = 0
      ring

/-- The third vector of the frame `u, v, u × v`. -/
lemma third {u v : Space} (hu : u ∈ S) (hv : v ∈ S) (h : dot u v = 0) :
    cross u v ∈ S ∧ dot u (cross u v) = 0 ∧ dot v (cross u v) = 0 ∧
      cross u (cross u v) = -v ∧ cross v (cross u v) = u := by
  rw [memS] at hu hv ⊢
  simp only [dot] at hu hv h
  refine ⟨?_, ?_, ?_, spaceExt ?_ ?_ ?_, spaceExt ?_ ?_ ?_⟩ <;> coords
  · linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hu + hv -
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * h
  · ring
  · ring
  · linear_combination u 0 * h - v 0 * hu
  · linear_combination u 1 * h - v 1 * hu
  · linear_combination u 2 * h - v 2 * hu
  · linear_combination u 0 * hv - v 0 * h
  · linear_combination u 1 * hv - v 1 * h
  · linear_combination u 2 * hv - v 2 * h

lemma rot_lin (u : Space) (θ x y z : ℝ) (a b c : Space) : rot u θ (x • a + y • b + z • c) =
    x • rot u θ a + y • rot u θ b + z • rot u θ c := by
  refine spaceExt ?_ ?_ ?_ <;> coords <;> ring

lemma rot_neg (u : Space) (θ : ℝ) (P : Space) : rot u θ (-P) = -rot u θ P := by
  refine spaceExt ?_ ?_ ?_ <;> coords <;> ring

lemma rot_axis {u : Space} (hu : u ∈ S) (θ : ℝ) : rot u θ u = u := by
  rw [memS, dot] at hu
  refine spaceExt ?_ ?_ ?_ <;> coords
  · linear_combination (1 - Real.cos θ) * u 0 * hu
  · linear_combination (1 - Real.cos θ) * u 1 * hu
  · linear_combination (1 - Real.cos θ) * u 2 * hu

lemma rot_v {u v : Space} (h : dot u v = 0) (θ : ℝ) :
    rot u θ v = Real.cos θ • v + Real.sin θ • cross u v := by
  rw [rot, h, mul_zero, zero_smul, add_zero]

lemma rot_dot {u : Space} (hu : u ∈ S) (θ : ℝ) (P Q : Space) :
    dot (rot u θ P) (rot u θ Q) = dot P Q := by
  rw [memS, dot] at hu
  have t := Real.sin_sq_add_cos_sq θ
  coords
  linear_combination (Real.sin θ ^ 2 * (P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2) +
      (1 - Real.cos θ) ^ 2 * (u 0 * P 0 + u 1 * P 1 + u 2 * P 2) *
        (u 0 * Q 0 + u 1 * Q 1 + u 2 * Q 2)) * hu +
    ((P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2) - (u 0 * P 0 + u 1 * P 1 + u 2 * P 2) *
      (u 0 * Q 0 + u 1 * Q 1 + u 2 * Q 2)) * t

lemma rot_mem {u : Space} (hu : u ∈ S) (θ : ℝ) {P : Space} (hP : P ∈ S) : rot u θ P ∈ S := by
  rw [memS] at hP ⊢; rw [rot_dot hu, hP]

lemma cross_lin (x y z x' y' z' : ℝ) (a b c : Space) :
    cross (x • a + y • b + z • c) (x' • a + y' • b + z' • c) =
      (y * z' - z * y') • cross b c + (z * x' - x * z') • cross c a +
        (x * y' - y * x') • cross a b := by
  refine spaceExt ?_ ?_ ?_ <;> coords <;> ring

/-- A rotation keeps the cross product. -/
lemma rot_cross {u : Space} (hu : u ∈ S) (θ : ℝ) (P Q : Space) :
    rot u θ (cross P Q) = cross (rot u θ P) (rot u θ Q) := by
  obtain ⟨v, hv, uv⟩ := perpendicular hu
  obtain ⟨hw, uw, vw, cuw, cvw⟩ := third hu hv uv
  set w := cross u v with w_def
  have wu : cross w u = v := by
    have : cross w u = -cross u w := by refine spaceExt ?_ ?_ ?_ <;> coords <;> ring
    rw [this, cuw, neg_neg]
  have basis := complete ((memS _).mp hu) ((memS _).mp hv) ((memS _).mp hw) uv uw vw
  have t := Real.sin_sq_add_cos_sq θ
  have Rv := rot_v uv θ
  have Rw := rot_v uw θ
  rw [← w_def] at Rv
  rw [cuw] at Rw
  have Ru := rot_axis hu θ
  -- the images of the frame
  have i1 : cross (rot u θ v) (rot u θ w) = u := by
    rw [Rv, Rw]
    have : cross (Real.cos θ • v + Real.sin θ • w) (Real.cos θ • w + Real.sin θ • -v) =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) • cross v w := by
      refine spaceExt ?_ ?_ ?_ <;> coords <;> ring
    rw [this, t, one_smul, cvw]
  have i2 : cross (rot u θ w) u = rot u θ v := by
    rw [Rv, Rw]
    have : cross (Real.cos θ • w + Real.sin θ • -v) u =
        Real.cos θ • cross w u + Real.sin θ • cross u v := by
      refine spaceExt ?_ ?_ ?_ <;> coords <;> ring
    rw [this, wu, ← w_def]
  have i3 : cross u (rot u θ v) = rot u θ w := by
    rw [Rv, Rw]
    have : cross u (Real.cos θ • v + Real.sin θ • w) =
        Real.cos θ • cross u v + Real.sin θ • cross u w := by
      refine spaceExt ?_ ?_ ?_ <;> coords <;> ring
    rw [this, cuw, ← w_def]
  rw [basis P, basis Q, cross_lin, rot_lin, rot_lin, rot_lin, cross_lin, Ru, i1, i2, i3, cvw, wu,
    ← w_def, Ru]

/-- The rotation about the axis through `R u`, conjugated by the rotation `R`. -/
lemma rot_conj {a : Space} (ha : a ∈ S) (α : ℝ) (u : Space) (θ : ℝ) (P : Space) :
    rot a α (rot u θ P) = rot (rot a α u) θ (rot a α P) := by
  conv_rhs => rw [rot, ← rot_cross ha, rot_dot ha]
  conv_lhs => rw [show rot u θ P =
    Real.cos θ • P + Real.sin θ • cross u P + ((1 - Real.cos θ) * dot u P) • u from rfl]
  rw [rot_lin]

/-! ### Step 1: opposite points -/

lemma neg_north : -N = psi 0 := by refine spaceExt ?_ ?_ ?_ <;> simp [N, psi]

lemma opposite {P : Space} (h : P ∈ S) : phi (-P) = anti (phi P) := by
  by_cases n : P = N
  · rw [n, neg_north, phiPsi, phiN, anti_infty]
  by_cases m : -P = N
  · have : P = psi 0 := by rw [← neg_north, ← m, neg_neg]
    rw [m, phiN, this, phiPsi, anti_zero]
  have h1 : 1 - P 2 ≠ 0 := fun e => n ((ofN h).mpr (by linarith))
  have h2 : 1 + P 2 ≠ 0 := fun e => m ((ofN (neg_mem h)).mpr (by rw [neg0]; linarith))
  have s : (P 0 : ℂ) ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 := by exact_mod_cast h
  have c1 : (1 : ℂ) - P 2 ≠ 0 := by exact_mod_cast h1
  have c2 : (1 : ℂ) + P 2 ≠ 0 := by exact_mod_cast h2
  have key : plane (-P) * conj (plane P) = -1 := by
    have e : conj (plane P) = (P 0 - P 1 * I) / (1 - P 2) := by simp [plane]; ring
    rw [e, plane, neg0, neg0, neg0]
    push_cast
    rw [sub_neg_eq_add]
    field_simp
    linear_combination -s + (P 1 : ℂ) ^ 2 * I_sq
  have p0 : plane P ≠ 0 := by intro z; rw [z, map_zero, mul_zero] at key; norm_num at key
  rw [phiCoe n, phiCoe m, anti_coe p0, OnePoint.coe_eq_coe, eq_div_iff ((map_ne_zero _).mpr p0),
    key]

lemma Psi_anti (z : Plane) : Psi (anti z) = -Psi z := by
  rw [← phi_Psi z, ← opposite (Psi_mem z), Psi_phi (neg_mem (Psi_mem z)), phi_Psi]

/-! ### Special matrices -/

/-- The matrix with the rows `(a, b)` and `(-conj b, conj a)`. -/
def sp (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : GL (Fin 2) ℂ := gl a b (-conj b) (conj a) (by
  have : a * conj a - b * -conj b = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_neg, sub_neg_eq_add, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]
    push_cast; ring
  rw [this, h]; norm_num)

lemma unitC {a b : ℂ} : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ↔ a * conj a + b * conj b = 1 := by
  rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]; norm_cast

def IsSpecial (M : GL (Fin 2) ℂ) : Prop := ∃ a b h, M = sp a b h

lemma IsSpecial.mul {M K : GL (Fin 2) ℂ} (hM : IsSpecial M) (hK : IsSpecial K) :
    IsSpecial (M * K) := by
  obtain ⟨a, b, h, rfl⟩ := hM
  obtain ⟨c, d, k, rfl⟩ := hK
  refine ⟨a * c - b * conj d, a * d + b * conj c, ?_, Units.ext ?_⟩
  · rw [unitC] at h k ⊢
    simp only [map_sub, map_add, map_mul, conj_conj]
    linear_combination (c * conj c + d * conj d) * h + k
  · rw [Units.val_mul, sp, sp, sp, gl_val, gl_val, gl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma IsSpecial.inv {M : GL (Fin 2) ℂ} (hM : IsSpecial M) : IsSpecial M⁻¹ := by
  obtain ⟨a, b, h, rfl⟩ := hM
  refine ⟨conj a, -b, by rwa [norm_conj, norm_neg], inv_eq_of_mul_eq_one_right (Units.ext ?_)⟩
  rw [unitC] at h
  rw [Units.val_mul, sp, sp, gl_val, gl_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

/-! ### Step 2: (i) implies (ii) -/

/-- The matrix of `z ↦ -1 / z`. -/
def J : GL (Fin 2) ℂ := gl 0 (-1) 1 0 (by norm_num)

lemma anti_eq (z : Plane) : anti z = J • bar z := by
  induction z using OnePoint.rec with
  | infty => rw [bar_infty, J, gl_infty, anti_infty]; simp
  | coe x =>
    rw [bar_coe, J, gl_coe]
    by_cases h : x = 0
    · subst h; rw [anti_zero]; simp
    · rw [anti_coe h]; simp [h]

/-- A matrix of determinant 1 whose map commutes with `anti` is special. -/
lemma special_of_det {a b c d : ℂ} (h) (e : a * d - b * c = 1)
    (k : ∀ z, gl a b c d h • anti z = anti (gl a b c d h • z)) : IsSpecial (gl a b c d h) := by
  have same : mk (gl a b c d h * J) = mk (J * cj (gl a b c d h)) := by
    refine (sameMap _ _).mpr fun z => ?_
    have := k (bar z)
    rw [anti_eq, anti_eq, bar_smul, bar_bar] at this
    rw [mul_smul, mul_smul, this]
  obtain ⟨ε, -, E⟩ := mkEq.mp same
  have E' (i j : Fin 2) := congrFun (congrFun E i) j
  have cv : (cj (gl a b c d h)).val = !![conj a, conj b; conj c, conj d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Units.val_mul, Units.val_mul, cv, J, gl_val, gl_val] at E'
  have e1 := E' 0 0
  have e2 := E' 0 1
  have e3 := E' 1 0
  have e4 := E' 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3 e4
  -- the determinants are both 1
  have ce : conj a * conj d - conj b * conj c = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, e, map_one]
  have sq : ε * ε = 1 := by
    have x1 : conj c = -(ε * b) := by linear_combination -e1
    have x2 : conj d = ε * a := by linear_combination e2
    rw [x1, x2, e3, e4] at ce
    linear_combination ce - ε ^ 2 * e
  have hd : d = ε * conj a := by rw [e3]; linear_combination -d * sq
  have hc : c = -(ε * conj b) := by rw [e4]; linear_combination -c * sq
  have norm : ε * ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← ofReal_pow, ← ofReal_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← mul_conj,
      ← mul_conj, ← e]
    linear_combination -a * hd + b * hc
  rcases mul_self_eq_one_iff.mp sq with rfl | rfl
  · refine ⟨a, b, by exact_mod_cast (one_mul _).symm.trans norm, ?_⟩
    rw [one_mul] at hd hc
    exact Units.ext (by rw [sp, gl_val, gl_val, hd, hc])
  · exfalso
    have : -(‖a‖ ^ 2 + ‖b‖ ^ 2) = 1 := by
      have := norm; rw [neg_one_mul] at this; exact_mod_cast this
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]

lemma one_two {M : GL (Fin 2) ℂ} {u : Space} {θ : ℝ}
    (h : ∀ P ∈ S, Psi (M • phi P) = rot u θ P) : ∃ K, IsSpecial K ∧ ∀ z : Plane, M • z = K • z := by
  have com (z : Plane) : M • anti z = anti (M • z) := by
    apply Psi_injective
    have a := h _ (Psi_mem (anti z))
    have b := h _ (Psi_mem z)
    rw [phi_Psi] at a b
    rw [a, Psi_anti, rot_neg, ← b, Psi_anti]
  obtain ⟨a, b, c, d, hd, rfl⟩ := gl_eta M
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a * d - b * c)⁻¹ two_pos
  have e : s * a * (s * d) - s * b * (s * c) = 1 := by
    have : s * a * (s * d) - s * b * (s * c) = s ^ 2 * (a * d - b * c) := by ring
    rw [this, hs, inv_mul_cancel₀ hd]
  have s0 : s ≠ 0 := by rintro rfl; simp at e
  have same (z : Plane) : gl a b c d hd • z = gl _ _ _ _ (e ▸ one_ne_zero) • z :=
    (sameMap _ _).mp (mkEq.mpr ⟨s, s0, by rw [gl_val, gl_val]; simp⟩) z
  refine ⟨_, special_of_det _ e fun z => ?_, same⟩
  rw [← same, ← same, com]

/-! ### Continuity -/

lemma cont_Psi : Continuous Psi := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have t : Tendsto (fun z : ℂ => ‖z‖) (coclosedCompact ℂ) atTop := by
      rw [coclosedCompact_eq_cocompact]; exact tendsto_norm_cocompact_atTop
    filter_upwards [t.eventually_gt_atTop (2 / ε)] with z hz
    change dist (psi z) N < ε
    rw [distN]
    have : ‖z‖ < √(1 + ‖z‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have p : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (den z)
    rw [div_lt_iff₀ p]
    rw [div_lt_iff₀ hε] at hz
    nlinarith
  · exact continuous_iff_continuousAt.mpr fun z => (differentiable z).continuousAt

lemma cont_affine {a b : ℂ} (h) : Continuous fun z : Plane => gl a b 0 1 h • z := by
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have e : (fun z : Plane => gl a b 0 1 h • z) = OnePoint.map fun x => a * x + b := by
    funext z
    induction z using OnePoint.rec with
    | infty => rw [gl_infty]; simp
    | coe x => rw [gl_coe]; simp
  rw [e]
  refine OnePoint.continuous_map (by fun_prop) ?_
  rw [coclosedCompact_eq_cocompact]
  exact (affineHomeomorph a b a0).isClosedEmbedding.tendsto_cocompact

lemma cont_recip : Continuous fun z : Plane => recip • z := by
  have v (x : ℂ) (h : x ≠ 0) : recip • (x : Plane) = ((x⁻¹ : ℂ) : Plane) := by
    rw [recip, gl_coe]; simp [h]
  have v0 : recip • ((0 : ℂ) : Plane) = ∞ := by rw [recip, gl_coe]; simp
  have vi : recip • (∞ : Plane) = ((0 : ℂ) : Plane) := by rw [recip, gl_infty]; simp
  rw [OnePoint.continuous_iff]
  constructor
  · rw [vi, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine ((OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with x hx
    exact (v x hx).symm
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x = 0
    · subst h
      rw [continuousAt_iff_punctured_nhds]
      rw [v0]
      have t : Tendsto (fun x : ℂ => ((x⁻¹ : ℂ) : Plane)) (𝓝[≠] 0) (𝓝 ∞) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (v x hx).symm
    · have c : ContinuousAt (fun x : ℂ => ((x⁻¹ : ℂ) : Plane)) x :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)
      refine c.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with y hy using (v y hy).symm

/-- Fractional linear maps are continuous. -/
lemma cont_smul (M : GL (Fin 2) ℂ) : Continuous fun z : Plane => M • z := by
  rcases factor M with ⟨a, b, h, -, e⟩ | ⟨a, b, h, c, d, k, -, -, e⟩
  · rw [funext e]; exact cont_affine h
  · rw [funext e]; exact (cont_affine h).comp (cont_recip.comp (cont_affine k))

/-! ### Step 3: the special form keeps distances -/

lemma finite_distance {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z w : ℂ}
    (hz : -conj b * z + conj a ≠ 0) (hw : -conj b * w + conj a ≠ 0) :
    dist (Psi (sp a b h • (z : Plane))) (Psi (sp a b h • (w : Plane))) =
      dist (Psi z) (Psi w) := by
  rw [sp, gl_coe, gl_coe, ite_eq_right hz, ite_eq_right hw, Psi_coe, Psi_coe, Psi_coe, Psi_coe]
  have h' := unitC.mp h
  -- the two formulas of the prose
  have diff : ‖(a * z + b) / (-conj b * z + conj a) - (a * w + b) / (-conj b * w + conj a)‖ =
      ‖z - w‖ / (‖-conj b * z + conj a‖ * ‖-conj b * w + conj a‖) := by
    rw [← norm_mul, ← norm_div, div_sub_div _ _ hz hw]; congr 2
    linear_combination (z - w) * h'
  have one {x : ℂ} (hx : -conj b * x + conj a ≠ 0) :
      1 + ‖(a * x + b) / (-conj b * x + conj a)‖ ^ 2 =
        (1 + ‖x‖ ^ 2) / ‖-conj b * x + conj a‖ ^ 2 := by
    have n := norm_ne_zero_iff.mpr hx
    have : ‖a * x + b‖ ^ 2 + ‖-conj b * x + conj a‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
      apply ofReal_injective
      push_cast
      simp only [← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj]
      simp only [map_add, map_mul, map_neg, conj_conj]
      linear_combination (1 + x * conj x) * h'
    rw [norm_div, div_pow, ← this]
    generalize ‖-conj b * x + conj a‖ = y at n
    field_simp; ring
  have nz := norm_pos_iff.mpr hz
  have nw := norm_pos_iff.mpr hw
  rw [distPsi, distPsi, diff, one hz, one hw, div_mul_div_comm, ← mul_pow,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  generalize ‖-conj b * z + conj a‖ = y at nz
  generalize ‖-conj b * w + conj a‖ = y' at nw
  field_simp

/-- The map is continuous, so the claim holds also for the points that were left out. -/
lemma distances {K : GL (Fin 2) ℂ} (hK : IsSpecial K) (z w : Plane) :
    dist (Psi (K • z)) (Psi (K • w)) = dist (Psi z) (Psi w) := by
  obtain ⟨a, b, h, rfl⟩ := hK
  set K := sp a b h with hK
  let D : Set Plane := {∞, K⁻¹ • ∞}ᶜ
  have dense : Dense D := by
    have := (dense_univ (X := Plane)).sdiff_finite (Set.toFinite {(∞ : Plane), K⁻¹ • ∞})
    rwa [← Set.compl_eq_univ_sdiff] at this
  have fin {z : Plane} (hz : z ∈ D) : ∃ x : ℂ, z = x ∧ -conj b * x + conj a ≠ 0 := by
    simp only [D, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨x, rfl⟩ := ne_infty_iff_exists.mp hz.1
    refine ⟨x, rfl, fun e => hz.2 ?_⟩
    rw [eq_inv_smul_iff, hK, sp, gl_coe, ite_eq_left e]
  have cK := cont_Psi.comp (cont_smul K)
  have first {w : Plane} (hw : w ∈ D) (z : Plane) :
      dist (Psi (K • z)) (Psi (K • w)) = dist (Psi z) (Psi w) := by
    refine congrFun (Continuous.ext_on dense (cK.dist continuous_const)
      (cont_Psi.dist continuous_const) fun z hz => ?_) z
    obtain ⟨x, rfl, hx⟩ := fin hz
    obtain ⟨y, rfl, hy⟩ := fin hw
    exact finite_distance h hx hy
  exact congrFun (Continuous.ext_on dense (continuous_const.dist cK)
    (continuous_const.dist cont_Psi) fun w hw => first hw z) w

/-! ### Step 4: (ii) implies (i) -/

lemma keeps_dot {K : GL (Fin 2) ℂ} (hK : IsSpecial K) (z w : Plane) :
    dot (Psi (K • z)) (Psi (K • w)) = dot (Psi z) (Psi w) := by
  have a := distSq (Psi_mem (K • z)) (Psi_mem (K • w))
  have b := distSq (Psi_mem z) (Psi_mem w)
  rw [distances hK] at a
  linarith

/-- The linear map with the given values at the three unit vectors of the axes. -/
def lin (a b c : Space) (P : Space) : Space := P 0 • a + P 1 • b + P 2 • c

/-- The map of the sphere is the restriction of a linear map that keeps inner products. -/
lemma linear {K : GL (Fin 2) ℂ} (hK : IsSpecial K) : ∃ a b c : Space,
    (∀ P Q, dot (lin a b c P) (lin a b c Q) = dot P Q) ∧
      ∀ z : Plane, Psi (K • z) = lin a b c (Psi z) := by
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  have eS (i) : e i ∈ S := by rw [memS]; fin_cases i <;> simp [e, dot]
  let G (P : Space) : Space := Psi (K • phi P)
  have dG {P Q : Space} (hP : P ∈ S) (hQ : Q ∈ S) : dot (G P) (G Q) = dot P Q := by
    rw [keeps_dot hK, Psi_phi hP, Psi_phi hQ]
  have aa : dot (G (e 0)) (G (e 0)) = 1 := by rw [dG (eS 0) (eS 0)]; exact (memS _).mp (eS 0)
  have bb : dot (G (e 1)) (G (e 1)) = 1 := by rw [dG (eS 1) (eS 1)]; exact (memS _).mp (eS 1)
  have cc : dot (G (e 2)) (G (e 2)) = 1 := by rw [dG (eS 2) (eS 2)]; exact (memS _).mp (eS 2)
  have ab : dot (G (e 0)) (G (e 1)) = 0 := by rw [dG (eS 0) (eS 1)]; simp [e, dot]
  have ac : dot (G (e 0)) (G (e 2)) = 0 := by rw [dG (eS 0) (eS 2)]; simp [e, dot]
  have bc : dot (G (e 1)) (G (e 2)) = 0 := by rw [dG (eS 1) (eS 2)]; simp [e, dot]
  refine ⟨G (e 0), G (e 1), G (e 2), fun P Q => ?_, fun z => ?_⟩
  · have : dot (lin (G (e 0)) (G (e 1)) (G (e 2)) P) (lin (G (e 0)) (G (e 1)) (G (e 2)) Q) =
        P 0 * Q 0 * dot (G (e 0)) (G (e 0)) + P 1 * Q 1 * dot (G (e 1)) (G (e 1)) +
        P 2 * Q 2 * dot (G (e 2)) (G (e 2)) + (P 0 * Q 1 + P 1 * Q 0) * dot (G (e 0)) (G (e 1)) +
        (P 0 * Q 2 + P 2 * Q 0) * dot (G (e 0)) (G (e 2)) +
        (P 1 * Q 2 + P 2 * Q 1) * dot (G (e 1)) (G (e 2)) := by
      simp only [lin]; coords; ring
    rw [this, aa, bb, cc, ab, ac, bc, dot]; ring
  · -- both sides have the same inner products with the basis
    have hP := Psi_mem z
    have key (i) : dot (Psi (K • z)) (G (e i)) = Psi z i := by
      rw [keeps_dot hK, Psi_phi (eS i)]; fin_cases i <;> simp [e, dot]
    rw [complete aa bb cc ab ac bc (Psi (K • z)), key, key, key, lin]

lemma lin_lin (a b c : Space) (x y z : ℝ) (u v w : Space) : lin a b c (x • u + y • v + z • w) =
    x • lin a b c u + y • lin a b c v + z • lin a b c w := by
  refine spaceExt ?_ ?_ ?_ <;> simp only [lin] <;> coords <;> ring

lemma angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ θ, Real.cos θ = c ∧ Real.sin θ = s := by
  have n : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    have := sqXY ⟨c, s⟩
    rw [h] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have z : (⟨c, s⟩ : ℂ) ≠ 0 := by rintro e; rw [e, norm_zero] at n; norm_num at n
  exact ⟨arg ⟨c, s⟩, by rw [cos_arg z, n, div_one], by rw [sin_arg, n, div_one]⟩

/-- On the plane perpendicular to `u` the map is a rotation or a reflection. A reflection fixes a
second vector, which is perpendicular to `u`. -/
lemma rotation_or_reflection {e₀ e₁ e₂ : Space}
    (hd : ∀ P Q, dot (lin e₀ e₁ e₂ P) (lin e₀ e₁ e₂ Q) = dot P Q) {u : Space} (hu : u ∈ S)
    (fu : lin e₀ e₁ e₂ u = u) : (∃ θ, ∀ P, lin e₀ e₁ e₂ P = rot u θ P) ∨
      ∃ v ∈ S, dot u v = 0 ∧ lin e₀ e₁ e₂ v = v := by
  obtain ⟨v, hv, uv⟩ := perpendicular hu
  obtain ⟨hw, uw, vw, cuw, cvw⟩ := third hu hv uv
  set w := cross u v with w_def
  have uu := (memS _).mp hu
  have vv := (memS _).mp hv
  have ww := (memS _).mp hw
  have basis := complete uu vv ww uv uw vw
  set T := lin e₀ e₁ e₂ with hT
  have plane {x : Space} (hx : dot u x = 0) : ∃ c s : ℝ, T x = c • v + s • w := by
    refine ⟨dot (T x) v, dot (T x) w, ?_⟩
    have : dot (T x) u = 0 := by rw [dot_comm, ← hx, ← hd u x, fu]
    conv_lhs => rw [basis (T x), this, zero_smul, zero_add]
  obtain ⟨c, s, ev⟩ := plane uv
  obtain ⟨c', s', ew⟩ := plane uw
  have ex (p q p' q' : ℝ) : dot (p • v + q • w) (p' • v + q' • w) = p * p' + q * q' := by
    have : dot (p • v + q • w) (p' • v + q' • w) =
        p * p' * dot v v + q * q' * dot w w + (p * q' + q * p') * dot v w := by
      coords; ring
    rw [this, vv, ww, vw]; ring
  have n1 : c * c + s * s = 1 := by rw [← ex, ← ev, hd, vv]
  have n2 : c' * c' + s' * s' = 1 := by rw [← ex, ← ew, hd, ww]
  have n3 : c * c' + s * s' = 0 := by rw [← ex, ← ev, ← ew, hd, vw]
  -- the determinant is 1 or -1
  set l := c * s' - s * c' with hl
  have l2 : l * l = 1 := by
    rw [hl]; linear_combination (c' * c' + s' * s') * n1 + n2 - (c * c' + s * s') * n3
  have hc' : c' = -(l * s) := by rw [hl]; linear_combination -c' * n1 + c * n3
  have hs' : s' = l * c := by rw [hl]; linear_combination -s' * n1 + s * n3
  rcases mul_self_eq_one_iff.mp l2 with h | h
  · left
    obtain ⟨θ, hc, hs⟩ := angle (c := c) (s := s) (by linear_combination n1)
    refine ⟨θ, fun P => ?_⟩
    have Rw := rot_v uw θ
    rw [cuw, hc, hs] at Rw
    have Rv := rot_v uv θ
    rw [← w_def, hc, hs] at Rv
    have : T w = rot u θ w := by
      rw [ew, Rw, hc', hs', h]; module
    rw [basis P, hT, lin_lin, ← hT, rot_lin, fu, rot_axis hu, ev, Rv, this]
  · right
    rw [h] at hc' hs'
    by_cases k : c = -1
    · have s0 : s = 0 := by rw [k] at n1; nlinarith
      exact ⟨w, hw, uw, by rw [ew, hc', hs', k, s0]; module⟩
    · -- the vector `(1 + c) v + s w` is fixed
      set x := (1 + c) • v + s • w with hx
      have Tx : T x = x := by
        have := lin_lin e₀ e₁ e₂ 0 (1 + c) s u v w
        rw [zero_smul, zero_smul, zero_add, zero_add] at this
        rw [hx, hT, this, ← hT, ev, ew, hc', hs']
        have : (1 + c) • (c • v + s • w) + s • (-(-1 * s) • v + (-1 * c) • w) =
            (c + (c * c + s * s)) • v + s • w := by module
        rw [this, n1, add_comm c 1]
      have xx : dot x x = 2 * (1 + c) := by rw [hx, ex]; linear_combination n1
      have cp : 0 < 1 + c := lt_of_le_of_ne (by nlinarith [mul_self_nonneg s])
        fun e => k (by linarith)
      have pos : 0 < dot x x := by rw [xx]; positivity
      have q := Real.sq_sqrt pos.le
      have q0 := (Real.sqrt_pos.mpr pos).ne'
      refine ⟨(√(dot x x))⁻¹ • x, ?_, ?_, ?_⟩
      · rw [memS, dot_smul, dot_comm x (_ • x), dot_smul]
        field_simp; exact q.symm
      · have : dot x u = 0 := by
          rw [hx, dot_add, dot_smul, dot_smul, dot_comm v, dot_comm w, uv, uw]; ring
        rw [dot_comm, dot_smul, this, mul_zero]
      · have := lin_lin e₀ e₁ e₂ (√(dot x x))⁻¹ 0 0 x x x
        simp only [zero_smul, add_zero] at this
        rw [hT, this, ← hT, Tx]

/-- A map with a special matrix is a rotation, or the identity, which is the rotation by `0`. -/
lemma two_one {K : GL (Fin 2) ℂ} (hK : IsSpecial K) :
    ∃ u ∈ S, ∃ θ, ∀ z : Plane, Psi (K • z) = rot u θ (Psi z) := by
  obtain ⟨a, b, c, hd, hT⟩ := linear hK
  -- a fixed point, because the matrix has an eigenvector
  obtain ⟨p, hp⟩ : ∃ p : Plane, K • p = p := by
    obtain ⟨m, n, t, d, -⟩ := eigenvalues K
    obtain ⟨p, hp⟩ := lineOf (M := K.val) (m := m) (by rw [← t, ← d]; ring)
    exact ⟨p, (fixedIff K p).mpr ⟨m, hp⟩⟩
  have hu := Psi_mem p
  have fu : lin a b c (Psi p) = Psi p := by rw [← hT, hp]
  refine ⟨Psi p, hu, ?_⟩
  rcases rotation_or_reflection hd hu fu with ⟨θ, h⟩ | ⟨v, hv, uv, fv⟩
  · exact ⟨θ, fun z => by rw [hT, h]⟩
  · -- three fixed points: the map is the identity
    have fm : lin a b c (-Psi p) = -Psi p := by
      have : lin a b c (-Psi p) = -lin a b c (Psi p) := by
        refine spaceExt ?_ ?_ ?_ <;> simp only [lin] <;> coords <;> ring
      rw [this, fu]
    have fix {P : Space} (hP : P ∈ S) (h : lin a b c P = P) : K • phi P = phi P := by
      apply Psi_injective; rw [hT, Psi_phi hP, h]
    have ne {P Q : Space} (hP : P ∈ S) (hQ : Q ∈ S) (h : P ≠ Q) : phi P ≠ phi Q :=
      fun e => h (bijection.injOn hP hQ e)
    have uu := (memS _).mp hu
    have n1 : Psi p ≠ -Psi p := by
      intro e
      have : dot (Psi p) (-Psi p) = -dot (Psi p) (Psi p) := by coords; ring
      rw [← e, uu] at this; norm_num at this
    have n2 : Psi p ≠ v := by rintro e; rw [← e, uu] at uv; norm_num at uv
    have n3 : -Psi p ≠ v := by
      rintro e
      have : dot (Psi p) (-Psi p) = -dot (Psi p) (Psi p) := by coords; ring
      rw [e, uv, uu] at this; norm_num at this
    have id := three_fixed K (ne hu (neg_mem hu) n1) (ne hu hv n2) (ne (neg_mem hu) hv n3)
      (fix hu fu) (fix (neg_mem hu) fm) (fix hv fv)
    exact ⟨0, fun z => by rw [id, rot]; simp⟩

/-! ### Step 5: (i) implies (iii) -/

lemma anti_ne (p : Plane) : anti p ≠ p := Antipodes.no_fixed p

/-- With the fixed points `x` and `y` the map is conjugate to `z ↦ k z`. -/
lemma diagonal {M : GL (Fin 2) ℂ} {x y : Plane} (xy : x ≠ y) (hx : M • x = x) (hy : M • y = y) :
    ∃ (k : ℂ) (h : k ≠ 0), mk ((frame xy)⁻¹ * M * frame xy) = mk (scaling k h) := by
  refine of_fixes ?_ ?_
  · rw [mul_smul, mul_smul, frame_infty, hx, inv_smul_eq_iff, frame_infty]
  · rw [mul_smul, mul_smul, frame_zero, hy, inv_smul_eq_iff, frame_zero]

lemma one_three {M : GL (Fin 2) ℂ} {u : Space} (hu : u ∈ S) {θ : ℝ}
    (h : ∀ P ∈ S, Psi (M • phi P) = rot u θ P) : ∃ p : Plane, M • p = p ∧ M • anti p = anti p ∧
      ∃ (k : ℂ) (hk : k ≠ 0), ‖k‖ = 1 ∧ IsConj (mk M) (mk (scaling k hk)) := by
  have fix {P : Space} (hP : P ∈ S) (e : rot u θ P = P) : M • phi P = phi P := by
    apply Psi_injective; rw [h P hP, e, Psi_phi hP]
  have ax := rot_axis hu θ
  have ax' : rot u θ (-u) = -u := by rw [rot_neg, ax]
  have f1 := fix hu ax
  have f2 := fix (neg_mem hu) ax'
  rw [opposite hu] at f2
  refine ⟨phi u, f1, f2, ?_⟩
  set p := phi u with hp
  obtain ⟨k, k0, e⟩ := diagonal (anti_ne p) f2 f1
  set H := frame (anti_ne p) with hH
  have move (z : Plane) : M • H • z = H • scaling k k0 • z := by
    have := (sameMap _ _).mp e z
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact this
  refine ⟨k, k0, ?_, ?_⟩
  swap
  · refine isConj_iff.mpr ⟨(mk H)⁻¹, ?_⟩
    rw [← e, map_mul, map_mul, map_inv, inv_inv]
  -- the points `k ^ n`, moved to the sphere, keep their distances from the axis
  let Q (n : ℕ) : Space := Psi (H • ((k ^ n : ℂ) : Plane))
  have step (n : ℕ) : Q (n + 1) = rot u θ (Q n) := by
    have := h (Q n) (Psi_mem _)
    rw [phi_Psi, move, (scalingMap k k0).1, ← pow_succ'] at this
    exact this
  have keep {A : Space} (hA : A ∈ S) (fA : rot u θ A = A) (n : ℕ) :
      dist (Q n) A = dist (Q 0) A := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, step, ← sq_eq_sq₀ dist_nonneg dist_nonneg, distSq (rot_mem hu θ (Psi_mem _)) hA,
        distSq (Psi_mem _) hA]
      nth_rw 1 [← fA]
      rw [rot_dot hu]
  have cH := cont_Psi.comp (cont_smul H)
  -- a limit of the points `k ^ n` that is on the axis is impossible
  have no {A : Space} (hA : A ∈ S) (fA : rot u θ A = A) {q : Plane} (hq : Psi (H • q) = A)
      (q1 : q ≠ ((1 : ℂ) : Plane))
      (lim : Tendsto (fun n : ℕ => ((k ^ n : ℂ) : Plane)) atTop (𝓝 q)) : False := by
    have l1 : Tendsto Q atTop (𝓝 A) := by
      have := (cH.tendsto q).comp lim
      rwa [Function.comp_apply, hq] at this
    have l2 : Tendsto (fun n => dist (Q n) A) atTop (𝓝 (dist A A)) := l1.dist tendsto_const_nhds
    rw [funext (keep hA fA), dist_self] at l2
    have z : dist (Q 0) A = 0 := tendsto_nhds_unique tendsto_const_nhds l2
    have := dist_eq_zero.mp z
    rw [← hq] at this
    have := MulAction.injective H (Psi_injective this)
    rw [pow_zero] at this
    exact q1 this.symm
  rcases lt_trichotomy ‖k‖ 1 with lt | eq | gt
  · refine (no hu ax (q := ((0 : ℂ) : Plane)) ?_ ?_ ?_).elim
    · rw [hH, frame_zero, hp, Psi_phi hu]
    · rw [Ne, OnePoint.coe_eq_coe]; exact zero_ne_one
    · exact (OnePoint.continuous_coe.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt)
  · exact eq
  · refine (no (neg_mem hu) ax' (q := ∞) ?_ (infty_ne_coe _) ?_).elim
    · rw [hH, frame_infty, Psi_anti, hp, Psi_phi hu]
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_pow]
      exact tendsto_pow_atTop_atTop_of_one_lt gt

/-! ### Step 6: (iii) implies (ii) -/

/-- The special matrix `U` sends `∞` to `p` and `0` to `-1 / conj p`. -/
lemma carrier (p : ℂ) : ∃ U, IsSpecial U ∧ U • (∞ : Plane) = p ∧
    U • ((0 : ℂ) : Plane) = anti p := by
  have s0 : 0 < 1 + ‖p‖ ^ 2 := den p
  set s := √(1 + ‖p‖ ^ 2) with hs
  have sp0 : 0 < s := Real.sqrt_pos.mpr s0
  have sc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr sp0.ne'
  have ss : s ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt s0.le
  have h : ‖p / s‖ ^ 2 + ‖(-1 / s : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, norm_div, norm_neg, norm_one, norm_real, Real.norm_of_nonneg sp0.le, div_pow,
      div_pow, ss]
    field_simp; ring
  refine ⟨sp _ _ h, ⟨_, _, h, rfl⟩, ?_, ?_⟩
  · rw [sp, gl_infty, ite_eq_right (by simp [sc])]
    simp only [map_div₀, map_neg, map_one, conj_ofReal, OnePoint.coe_eq_coe]
    field_simp
  · rw [sp, gl_coe]
    by_cases p0 : p = 0
    · subst p0; rw [anti_zero]; simp
    · have p' : conj p ≠ 0 := (map_ne_zero _).mpr p0
      rw [ite_eq_right (by simp [sc, p0]), anti_coe p0]
      simp only [map_div₀, conj_ofReal, OnePoint.coe_eq_coe, mul_zero, zero_add]
      field_simp

/-- `z ↦ k z` with `|k| = 1` has a special matrix. -/
lemma special_scaling {k : ℂ} (hk : k ≠ 0) (h : ‖k‖ = 1) :
    ∃ D, IsSpecial D ∧ mk (scaling k hk) = mk D := by
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq k two_pos
  have n2 : ‖m‖ ^ 2 = 1 := by rw [← norm_pow, hm, h]
  have c : m * conj m = 1 := by rw [mul_conj, normSq_eq_norm_sq, n2, ofReal_one]
  refine ⟨sp m 0 (by simp [n2]), ⟨_, _, _, rfl⟩,
    mkEq.mpr ⟨conj m, right_ne_zero_of_mul (c ▸ one_ne_zero), ?_⟩⟩
  rw [sp, gl_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaling, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [← hm]; linear_combination -m * c

lemma three_two {M : GL (Fin 2) ℂ} {p : Plane} (h1 : M • p = p) (h2 : M • anti p = anti p)
    {k : ℂ} (k0 : k ≠ 0) (hk : ‖k‖ = 1) (c : IsConj (mk M) (mk (scaling k k0))) :
    ∃ K, IsSpecial K ∧ ∀ z : Plane, M • z = K • z := by
  -- if `p = ∞`, take `p = 0` instead
  obtain ⟨q, q1, q2⟩ : ∃ q : ℂ, M • (q : Plane) = q ∧ M • anti q = anti q := by
    induction p using OnePoint.rec with
    | infty => exact ⟨0, h2, by rw [anti_zero]; exact h1⟩
    | coe q => exact ⟨q, h1, h2⟩
  obtain ⟨U, hU, ui, u0⟩ := carrier q
  obtain ⟨l, l0, e⟩ := of_fixes (M := U⁻¹ * M * U)
    (by rw [mul_smul, mul_smul, ui, q1, inv_smul_eq_iff, ui])
    (by rw [mul_smul, mul_smul, u0, q2, inv_smul_eq_iff, u0])
  have c' : IsConj (mk M) (mk (scaling l l0)) := by
    refine isConj_iff.mpr ⟨(mk U)⁻¹, ?_⟩
    rw [← e, map_mul, map_mul, map_inv, inv_inv]
  -- `l` is `k` or `1 / k`
  have t := (tauConj c).symm.trans (tauConj c')
  rw [tauScaling, tauScaling] at t
  have pair := pairDet k0 l0 (by linear_combination t)
  have hl : ‖l‖ = 1 := by
    have : l ∈ ({k, k⁻¹} : Set ℂ) := by rw [← pair]; exact Set.mem_insert _ _
    rcases this with rfl | this
    · exact hk
    · rw [Set.mem_singleton_iff.mp this, norm_inv, hk, inv_one]
  obtain ⟨D, hD, eD⟩ := special_scaling l0 hl
  refine ⟨U * D * U⁻¹, (hU.mul hD).mul hU.inv, fun z => ?_⟩
  have := (sameMap _ _).mp (e.trans eD) (U⁻¹ • z)
  rw [mul_smul, mul_smul, smul_inv_smul, inv_smul_eq_iff] at this
  rw [this, mul_smul, mul_smul]

/-! ### Step 7: every rotation occurs, and only once -/

/-- The rotation about the vertical axis belongs to `z ↦ exp (i θ) z`. -/
lemma vertical (θ : ℝ) (z : Plane) :
    Psi (scaling (exp (θ * I)) (exp_ne_zero _) • z) = rot N θ (Psi z) := by
  obtain ⟨s, si⟩ := scalingMap (exp (θ * I)) (exp_ne_zero _)
  induction z using OnePoint.rec with
  | infty => rw [si, Psi_infty, rot_axis northS]
  | coe z =>
    have n : ‖exp (θ * I) * z‖ = ‖z‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    have a : (exp (θ * I) * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
      rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have b : (exp (θ * I) * z).im = Real.cos θ * z.im + Real.sin θ * z.re := by
      rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have N0 : N 0 = 0 := rfl
    have N1 : N 1 = 0 := rfl
    have N2 : N 2 = 1 := rfl
    rw [s, Psi_coe, Psi_coe]
    refine spaceExt ?_ ?_ ?_ <;> coords <;> simp only [N0, N1, N2, psi0, psi1, psi2, n, a, b] <;>
      ring

lemma every {u : Space} (hu : u ∈ S) (θ : ℝ) :
    ∃ M : GL (Fin 2) ℂ, ∀ P ∈ S, Psi (M • phi P) = rot u θ P := by
  obtain ⟨U, hU, ui⟩ : ∃ U, IsSpecial U ∧ U • (∞ : Plane) = phi u := by
    by_cases h : u = N
    · refine ⟨sp 1 0 (by simp), ⟨_, _, _, rfl⟩, ?_⟩
      rw [h, phiN, sp, gl_infty]; simp
    · obtain ⟨U, hU, ui, -⟩ := carrier (plane u)
      exact ⟨U, hU, by rw [ui, phiCoe h]⟩
  obtain ⟨a, ha, α, hR⟩ := two_one hU
  -- the rotation of `U` carries the vertical axis to the given one
  have RN : rot a α N = u := by rw [← Psi_infty, ← hR, ui, Psi_phi hu]
  refine ⟨U * scaling (exp (θ * I)) (exp_ne_zero _) * U⁻¹, fun P hP => ?_⟩
  rw [mul_smul, mul_smul, hR, vertical, rot_conj ha, RN, ← hR, smul_inv_smul, Psi_phi hP]

/-- geo.circles.turns.proof. `phi` is the stereographic projection and `Psi` its inverse, so that
`P ↦ Psi (M • phi P)` is the map `F` of the sphere. `rot u θ` is the rotation by `θ` about the axis
through `u` and `-u`, and `anti p` is `-1 / conj p`. -/
theorem turns :
    (∀ z, Psi z ∈ S ∧ phi (Psi z) = z) ∧ (∀ P ∈ S, Psi (phi P) = P) ∧
    (∀ M : GL (Fin 2) ℂ, (fun z : Plane => M • z) ≠ id → List.TFAE [
      -- (i)
      ∃ u ∈ S, ∃ θ : ℝ, ∀ P ∈ S, Psi (M • phi P) = rot u θ P,
      -- (ii)
      ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
        (∀ z : ℂ, M • (z : Plane) = if -conj b * z + conj a = 0 then ∞ else
          (((a * z + b) / (-conj b * z + conj a) : ℂ) : Plane)) ∧
        M • (∞ : Plane) = if -conj b = 0 then ∞ else ((a / -conj b : ℂ) : Plane),
      -- (iii)
      ∃ p : Plane, M • p = p ∧ M • anti p = anti p ∧
        ∃ (k : ℂ) (hk : k ≠ 0), ‖k‖ = 1 ∧ IsConj (mk M) (mk (scaling k hk))]) ∧
    (∀ (k : ℂ) (hk : k ≠ 0) (z : ℂ), scaling k hk • (z : Plane) = ((k * z : ℂ) : Plane)) ∧
    -- every rotation occurs exactly once
    ∀ u ∈ S, ∀ θ : ℝ, ∃! f : Plane → Plane, IsFrac f ∧ ∀ P ∈ S, Psi (f (phi P)) = rot u θ P := by
  refine ⟨fun z => ⟨Psi_mem z, phi_Psi z⟩, fun P => Psi_phi, fun M _ => ?_,
    fun k hk => (scalingMap k hk).1, fun u hu θ => ?_⟩
  · have two {M : GL (Fin 2) ℂ} : (∃ K, IsSpecial K ∧ ∀ z : Plane, M • z = K • z) →
        ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
          (∀ z : ℂ, M • (z : Plane) = if -conj b * z + conj a = 0 then ∞ else
            (((a * z + b) / (-conj b * z + conj a) : ℂ) : Plane)) ∧
          M • (∞ : Plane) = if -conj b = 0 then ∞ else ((a / -conj b : ℂ) : Plane) := by
      rintro ⟨_, ⟨a, b, h, rfl⟩, e⟩
      exact ⟨a, b, h, fun z => by rw [e, sp, gl_coe], by rw [e, sp, gl_infty]⟩
    tfae_have 1 → 2 := fun ⟨_, _, _, h⟩ => two (one_two h)
    tfae_have 2 → 1 := by
      rintro ⟨a, b, h, e, ei⟩
      obtain ⟨u, hu, θ, k⟩ := two_one (K := sp a b h) ⟨a, b, h, rfl⟩
      refine ⟨u, hu, θ, fun P hP => ?_⟩
      have (z : Plane) : M • z = sp a b h • z := by
        induction z using OnePoint.rec with
        | infty => rw [ei, sp, gl_infty]
        | coe z => rw [e, sp, gl_coe]
      rw [this, k, Psi_phi hP]
    tfae_have 1 → 3 := fun ⟨_, hu, _, h⟩ => one_three hu h
    tfae_have 3 → 2 := fun ⟨_, h1, h2, _, k0, hk, c⟩ => two (three_two h1 h2 k0 hk c)
    tfae_finish
  · obtain ⟨M, hM⟩ := every hu θ
    refine ⟨fun z => M • z, ⟨⟨M, fun _ => rfl⟩, hM⟩, ?_⟩
    rintro f ⟨-, hf⟩
    funext z
    apply Psi_injective
    have := (hf _ (Psi_mem z)).trans (hM _ (Psi_mem z)).symm
    rwa [phi_Psi] at this

end Arche.Lessons.Next.N10Circles.Turns
end
