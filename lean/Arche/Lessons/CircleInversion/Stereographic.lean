import Arche.Lessons.CircleInversion.Shared
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! geo.inversion.stereographic.proof. The sphere is a set of points of Euclidean space, and the
projection has its values in the extended plane. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Stereographic
open Complex OnePoint Shared Filter Topology
open scoped ComplexConjugate

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere. -/
def S : Set Space := {P | P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1}
/-- The north pole. -/
def N : Space := !₂[0, 0, 1]

/-- The coordinate `(x + i y) / (1 - t)`. -/
def plane (P : Space) : ℂ := (P 0 + P 1 * I) / (1 - P 2)

open Classical in
/-- Stereographic projection. -/
def phi (P : Space) : Plane := if P = N then ∞ else (plane P : Plane)

/-- The formula for the inverse. -/
def psi (z : ℂ) : Space :=
  !₂[2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)]

lemma sqXY (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; ring

lemma den (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

lemma psi0 (z : ℂ) : psi z 0 = 2 * z.re / (1 + ‖z‖ ^ 2) := rfl
lemma psi1 (z : ℂ) : psi z 1 = 2 * z.im / (1 + ‖z‖ ^ 2) := rfl
lemma psi2 (z : ℂ) : psi z 2 = (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) := rfl

lemma spaceExt {P Q : Space} (h₀ : P 0 = Q 0) (h₁ : P 1 = Q 1) (h₂ : P 2 = Q 2) : P = Q := by
  ext i; fin_cases i <;> assumption

/-! ### Step 1: the inverse -/

lemma psiS (z : ℂ) : psi z ∈ S := by
  have := den z
  have e := sqXY z
  change psi z 0 ^ 2 + psi z 1 ^ 2 + psi z 2 ^ 2 = 1
  rw [psi0, psi1, psi2]; field_simp
  linear_combination -4 * e

/-- `1 - t = 2 / (1 + |z|²)`. -/
lemma oneSub (z : ℂ) : 1 - psi z 2 = 2 / (1 + ‖z‖ ^ 2) := by
  have := den z
  rw [psi2]; field_simp; ring

lemma northS : N ∈ S := by simp [S, N]

lemma psiN (z : ℂ) : psi z ≠ N := by
  intro h
  have a := oneSub z
  have b : psi z 2 = 1 := by rw [h]; rfl
  rw [b, sub_self] at a
  exact (div_pos two_pos (den z)).ne a

lemma ofN {P : Space} (h : P ∈ S) : P = N ↔ P 2 = 1 := by
  constructor
  · rintro rfl; rfl
  · intro e
    change P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 at h
    rw [e] at h
    refine spaceExt ?_ ?_ e
    · change P 0 = 0; nlinarith [sq_nonneg (P 1), sq_nonneg (P 0)]
    · change P 1 = 0; nlinarith [sq_nonneg (P 1), sq_nonneg (P 0)]

lemma planeRe (P : Space) : (plane P).re = P 0 / (1 - P 2) := by
  rw [plane, ← ofReal_one, ← ofReal_sub, div_ofReal_re]; simp
lemma planeIm (P : Space) : (plane P).im = P 1 / (1 - P 2) := by
  rw [plane, ← ofReal_one, ← ofReal_sub, div_ofReal_im]; simp

lemma phiPsi (z : ℂ) : phi (psi z) = z := by
  rw [phi, ite_eq_right (psiN z), OnePoint.coe_eq_coe]
  have := den z
  apply Complex.ext
  · rw [planeRe, oneSub, psi0]; field_simp
  · rw [planeIm, oneSub, psi1]; field_simp

/-- `1 + |z|² = 2 / (1 - t)`. -/
lemma onePlus {P : Space} (h : P ∈ S) (n : P ≠ N) : 1 + ‖plane P‖ ^ 2 = 2 / (1 - P 2) := by
  have t : 1 - P 2 ≠ 0 := fun e => n ((ofN h).mpr (by linarith))
  change P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 at h
  rw [sqXY, planeRe, planeIm]; field_simp; linear_combination h

lemma psiPlane {P : Space} (h : P ∈ S) (n : P ≠ N) : psi (plane P) = P := by
  have t : 1 - P 2 ≠ 0 := fun e => n ((ofN h).mpr (by linarith))
  have o := onePlus h n
  refine spaceExt ?_ ?_ ?_
  · rw [psi0, o, planeRe]; field_simp
  · rw [psi1, o, planeIm]; field_simp
  · rw [psi2, show ‖plane P‖ ^ 2 - 1 = 2 / (1 - P 2) - 2 by linarith, o]; field_simp; ring

@[simp] lemma phiN : phi N = ∞ := by simp [phi]
lemma phiCoe {P : Space} (n : P ≠ N) : phi P = plane P := by simp [phi, n]

/-- `phi` is a bijection of the sphere and the extended plane. -/
theorem bijection : Set.BijOn phi S Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro P hP Q hQ h
    by_cases p : P = N <;> by_cases q : Q = N
    · rw [p, q]
    · rw [p, phiN, phiCoe q] at h; exact (infty_ne_coe _ h).elim
    · rw [q, phiN, phiCoe p] at h; exact (coe_ne_infty _ h).elim
    · rw [phiCoe p, phiCoe q, OnePoint.coe_eq_coe] at h
      rw [← psiPlane hP p, h, psiPlane hQ q]
  · intro z _
    induction z using OnePoint.rec with
    | infty => exact ⟨N, northS, phiN⟩
    | coe z => exact ⟨psi z, psiS z, phiPsi z⟩

/-- The points `N`, `P` and `(Re phi P, Im phi P, 0)` lie on a line. -/
lemma onLine {P : Space} (h : P ∈ S) (n : P ≠ N) :
    Collinear ℝ {N, P, !₂[(plane P).re, (plane P).im, 0]} := by
  have t : 1 - P 2 ≠ 0 := fun e => n ((ofN h).mpr (by linarith))
  rw [collinear_iff_of_mem (p₀ := N) (by simp)]
  refine ⟨P - N, ?_⟩
  rintro Q (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨1 / (1 - P 2), spaceExt ?_ ?_ ?_⟩
    · simp [N, planeRe]; ring
    · simp [N, planeIm]; ring
    · simp [N]; field_simp; ring

/-! ### Step 2: distances -/

def dot (P Q : Space) : ℝ := P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2

lemma distSq {P Q : Space} (hP : P ∈ S) (hQ : Q ∈ S) : dist P Q ^ 2 = 2 - 2 * dot P Q := by
  change P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 at hP
  change Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 = 1 at hQ
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, dot]
  linear_combination hP + hQ

lemma oneSubDot (z w : ℂ) :
    1 - dot (psi z) (psi w) = 2 * ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have a := den z
  have b := den w
  rw [dot, psi0, psi0, psi1, psi1, psi2, psi2]
  field_simp
  rw [sqXY z, sqXY w, sqXY (z - w), sub_re, sub_im]; ring

theorem distPsi (z w : ℂ) :
    dist (psi z) (psi w) = 2 * ‖z - w‖ / √((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have a := den z
  have b := den w
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), distSq (psiS z) (psiS w), div_pow,
    Real.sq_sqrt (by positivity), show 2 - 2 * dot (psi z) (psi w) =
      2 * (1 - dot (psi z) (psi w)) by ring, oneSubDot]
  ring

theorem distN (z : ℂ) : dist (psi z) N = 2 / √(1 + ‖z‖ ^ 2) := by
  have a := den z
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), distSq (psiS z) northS, div_pow,
    Real.sq_sqrt a.le]
  have : dot (psi z) N = psi z 2 := by simp [dot, N]
  rw [this, show 2 - 2 * psi z 2 = 2 * (1 - psi z 2) by ring, oneSub]; ring

/-! ### Step 3: circles -/

/-- The plane with the equation `n₀ x + n₁ y + n₂ t = d`. -/
def flat (n₀ n₁ n₂ d : ℝ) : Set Space := {P | n₀ * P 0 + n₁ * P 1 + n₂ * P 2 = d}

/-- A circle on the sphere: the intersection with a plane, with more than one point. -/
def SphereCircle (C : Set Space) :=
  ∃ n₀ n₁ n₂ d : ℝ, (n₀, n₁, n₂) ≠ (0, 0, 0) ∧ C = S ∩ flat n₀ n₁ n₂ d ∧ C.Nontrivial

/-- A plane that contains two points of the sphere has a distance less than 1 from 0. -/
lemma distance {n₀ n₁ n₂ d : ℝ} (n : (n₀, n₁, n₂) ≠ (0, 0, 0))
    (h : (S ∩ flat n₀ n₁ n₂ d).Nontrivial) : d ^ 2 < n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 := by
  obtain ⟨P, ⟨hP, fP⟩, Q, ⟨hQ, fQ⟩, PQ⟩ := h
  change P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 at hP
  change Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 = 1 at hQ
  change n₀ * P 0 + n₁ * P 1 + n₂ * P 2 = d at fP
  change n₀ * Q 0 + n₁ * Q 1 + n₂ * Q 2 = d at fQ
  have pos : 0 < n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 := by
    by_contra! k
    apply n
    have a : n₀ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg n₂]
    have b : n₁ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg n₂]
    have c : n₂ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg n₂]
    rw [a, b, c]
  -- the middle of the two points has a distance less than 1 from 0
  have far : 0 < (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2 := by
    by_contra! k
    apply PQ
    refine spaceExt ?_ ?_ ?_ <;> nlinarith [sq_nonneg (P 0 - Q 0), sq_nonneg (P 1 - Q 1),
      sq_nonneg (P 2 - Q 2)]
  have mid : (P 0 + Q 0) ^ 2 + (P 1 + Q 1) ^ 2 + (P 2 + Q 2) ^ 2 < 4 := by nlinarith
  have cs : (2 * d) ^ 2 ≤ (n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2) *
      ((P 0 + Q 0) ^ 2 + (P 1 + Q 1) ^ 2 + (P 2 + Q 2) ^ 2) := by
    have e : 2 * d = n₀ * (P 0 + Q 0) + n₁ * (P 1 + Q 1) + n₂ * (P 2 + Q 2) := by linarith
    rw [e]
    nlinarith [sq_nonneg (n₀ * (P 1 + Q 1) - n₁ * (P 0 + Q 0)),
      sq_nonneg (n₀ * (P 2 + Q 2) - n₂ * (P 0 + Q 0)),
      sq_nonneg (n₁ * (P 2 + Q 2) - n₂ * (P 1 + Q 1))]
  nlinarith [mul_lt_mul_of_pos_left mid pos]

/-- The vector `(k, w, m)` of a plane. -/
def toVec (n₀ n₁ n₂ d : ℝ) : E := (n₂ - d, ⟨-n₀, -n₁⟩, -(n₂ + d))

/-- The equation of the plane section in the coordinate `z`. -/
lemma equation (n₀ n₁ n₂ d : ℝ) :
    phi '' (S ∩ flat n₀ n₁ n₂ d) = K (toVec n₀ n₁ n₂ d) := by
  have inf : N ∈ flat n₀ n₁ n₂ d ↔ (∞ : Plane) ∈ K (toVec n₀ n₁ n₂ d) := by
    rw [mem_K, form_p_infty]
    have : N ∈ flat n₀ n₁ n₂ d ↔ n₂ = d := by simp [flat, N]
    rw [this]; simp only [toVec]
    constructor <;> intro h <;> linarith
  have fin (z : ℂ) : psi z ∈ flat n₀ n₁ n₂ d ↔ (z : Plane) ∈ K (toVec n₀ n₁ n₂ d) := by
    have a := den z
    rw [mem_K, form_p_coe]
    change n₀ * psi z 0 + n₁ * psi z 1 + n₂ * psi z 2 = d ↔ _
    rw [psi0, psi1, psi2, ← sqXY]
    simp only [toVec]
    constructor
    · intro h; field_simp at h; linear_combination -h / 2
    · intro h; field_simp; linear_combination -2 * h
  ext z
  constructor
  · rintro ⟨P, ⟨hP, h⟩, rfl⟩
    by_cases n : P = N
    · rw [n, phiN]; rw [n] at h; exact inf.mp h
    · rw [phiCoe n, ← fin, psiPlane hP n]; exact h
  · intro h
    induction z using OnePoint.rec with
    | infty => exact ⟨N, ⟨northS, inf.mpr h⟩, phiN⟩
    | coe z => exact ⟨psi z, ⟨psiS z, (fin z).mpr h⟩, phiPsi z⟩

lemma genNontrivial {C : Set Plane} (h : GenCircle C) : C.Nontrivial := by
  rcases h with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · refine ⟨((a + s : ℂ) : Plane), by simp [abs_of_pos hs], ((a - s : ℂ) : Plane),
      by simp [abs_of_pos hs], ?_⟩
    rw [Ne, OnePoint.coe_eq_coe]
    intro e
    have : (s : ℂ) = 0 := by linear_combination e / 2
    exact hs.ne' (ofReal_eq_zero.mp this)
  · refine ⟨∞, infty_mem_line _ _, ((t / conj w : ℂ) : Plane), ?_, infty_ne_coe _⟩
    have : conj w ≠ 0 := (map_ne_zero _).mpr hw
    rw [mem_line_coe, mul_div_cancel₀ _ this, ofReal_re]

/-- Part (c): a bijection of the circles on the sphere and the generalised circles. -/
theorem circles : Set.BijOn (fun C => phi '' C) {C | SphereCircle C} {C | GenCircle C} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n₀, n₁, n₂, d, n, rfl, h⟩
    have D := sub_pos.mpr (distance n h)
    -- multiply by a positive number to get an oriented circle
    set q := √(n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 - d ^ 2)
    have q₀ : 0 < q := Real.sqrt_pos.mpr D
    have q₂ : q ^ 2 = n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 - d ^ 2 := Real.sq_sqrt D.le
    have e : K (toVec n₀ n₁ n₂ d) = K (q⁻¹ • toVec n₀ n₁ n₂ d) := by
      ext z; rw [mem_K, mem_K, form_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero q₀.ne')]
    change GenCircle (phi '' _)
    rw [equation, e]
    apply K_genCircle
    have f : form (toVec n₀ n₁ n₂ d) (toVec n₀ n₁ n₂ d) = q ^ 2 := by
      rw [form_eq, q₂]; simp only [toVec]; ring
    rw [Oriented, form_smul_left, form_smul_right, f]; field_simp
  · rintro _ ⟨n₀, n₁, n₂, d, _, rfl, _⟩ _ ⟨m₀, m₁, m₂, e, _, rfl, _⟩ h
    exact (bijection.injOn.image_eq_image_iff Set.inter_subset_left Set.inter_subset_left).mp h
  · intro C hC
    obtain ⟨v, hv, rfl⟩ := exists_oriented hC
    have e : toVec (-v.2.1.re) (-v.2.1.im) ((v.1 - v.2.2) / 2) (-(v.1 + v.2.2) / 2) = v := by
      apply E_ext <;> simp only [toVec] <;> ring
    have i := equation (-v.2.1.re) (-v.2.1.im) ((v.1 - v.2.2) / 2) (-(v.1 + v.2.2) / 2)
    rw [e] at i
    refine ⟨S ∩ flat _ _ _ _, ⟨_, _, _, _, ?_, rfl, ?_⟩, i⟩
    · intro z
      simp only [Prod.mk.injEq] at z
      obtain ⟨z₀, z₁, z₂⟩ := z
      rw [oriented_iff] at hv
      nlinarith [sq_nonneg (v.1 + v.2.2)]
    · have := genNontrivial hC
      rw [← i] at this
      exact Set.nontrivial_of_image _ _ this

/-- The circles through `N` belong to the lines. -/
theorem circlesThroughN {C : Set Space} (h : SphereCircle C) : N ∈ C ↔ IsLine (phi '' C) := by
  have g : GenCircle (phi '' C) := circles.mapsTo h
  have sub : C ⊆ S := by obtain ⟨_, _, _, _, _, rfl, _⟩ := h; exact Set.inter_subset_left
  have a : N ∈ C ↔ (∞ : Plane) ∈ phi '' C := by
    rw [← phiN, bijection.injOn.mem_image_iff sub northS]
  rw [a]
  constructor
  · intro i
    rcases g with ⟨c, s, _, e⟩ | l
    · rw [e] at i; exact (infty_notMem_circle _ _ i).elim
    · exact l
  · rintro ⟨w, t, _, e⟩
    rw [e]; exact infty_mem_line _ _

/-! ### Step 4: angles -/

lemma differentiable (z : ℂ) : DifferentiableAt ℝ psi z := by
  have r : DifferentiableAt ℝ (fun z : ℂ => z.re) z := reCLM.differentiableAt
  have i : DifferentiableAt ℝ (fun z : ℂ => z.im) z := imCLM.differentiableAt
  have q : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) z := by
    simp only [sqXY]; exact (r.pow 2).add (i.pow 2)
  have d : DifferentiableAt ℝ (fun z : ℂ => 1 + ‖z‖ ^ 2) z := q.const_add 1
  have quot {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f z) :
      DifferentiableAt ℝ (fun z => f z / (1 + ‖z‖ ^ 2)) z := by
    simp only [div_eq_mul_inv]; exact hf.fun_mul (d.fun_inv (den z).ne')
  rw [differentiableAt_euclidean]
  intro j
  fin_cases j
  · exact quot (r.const_mul 2)
  · exact quot (i.const_mul 2)
  · exact quot (q.sub_const 1)

/-- The derivative multiplies lengths by `2 / (1 + |z|²)`. This is the limit of the formula
for distances. -/
theorem lengths (z h : ℂ) : ‖fderiv ℝ psi z h‖ = 2 / (1 + ‖z‖ ^ 2) * ‖h‖ := by
  have c : HasDerivAt (fun s : ℝ => psi (z + s • h)) (fderiv ℝ psi z h) 0 := by
    have l : HasDerivAt (fun s : ℝ => z + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
    have f : HasFDerivAt psi (fderiv ℝ psi z) (z + (0 : ℝ) • h) := by
      simpa using (differentiable z).hasFDerivAt
    exact f.comp_hasDerivAt 0 l
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp c).norm
  have eq (s : ℝ) (hs : s ≠ 0) : ‖s⁻¹ • (psi (z + (0 + s) • h) - psi (z + (0 : ℝ) • h))‖ =
      2 * ‖h‖ / √((1 + ‖z + s • h‖ ^ 2) * (1 + ‖z‖ ^ 2)) := by
    have := abs_pos.mpr hs
    rw [norm_smul, ← dist_eq_norm, distPsi, zero_add, zero_smul, add_zero, add_sub_cancel_left,
      norm_smul, norm_inv, Real.norm_eq_abs]
    field_simp
  have lim' : Tendsto (fun s : ℝ => 2 * ‖h‖ / √((1 + ‖z + s • h‖ ^ 2) * (1 + ‖z‖ ^ 2))) (𝓝[≠] 0)
      (𝓝 (2 / (1 + ‖z‖ ^ 2) * ‖h‖)) := by
    have cont : ContinuousAt
        (fun s : ℝ => 2 * ‖h‖ / √((1 + ‖z + s • h‖ ^ 2) * (1 + ‖z‖ ^ 2))) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      positivity
    have v : 2 * ‖h‖ / √((1 + ‖z + (0 : ℝ) • h‖ ^ 2) * (1 + ‖z‖ ^ 2)) =
        2 / (1 + ‖z‖ ^ 2) * ‖h‖ := by
      rw [zero_smul, add_zero, Real.sqrt_mul_self (den z).le]; ring
    rw [← v]
    exact cont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (lim.congr' ?_) lim'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact eq s hs

lemma polar {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
    inner ℝ x y = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

/-- The inner product is determined by lengths. -/
theorem inners (z h k : ℂ) :
    inner ℝ (fderiv ℝ psi z h) (fderiv ℝ psi z k) = (2 / (1 + ‖z‖ ^ 2)) ^ 2 * inner ℝ h k := by
  rw [polar, ← map_add, ← map_sub, lengths, lengths, polar h k]
  ring

theorem angles (z h k : ℂ) : InnerProductGeometry.angle (fderiv ℝ psi z h) (fderiv ℝ psi z k) =
    InnerProductGeometry.angle h k := by
  have a : 2 / (1 + ‖z‖ ^ 2) ≠ 0 := (div_pos two_pos (den z)).ne'
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, inners, lengths, lengths]
  congr 1
  rw [show 2 / (1 + ‖z‖ ^ 2) * ‖h‖ * (2 / (1 + ‖z‖ ^ 2) * ‖k‖) =
    (2 / (1 + ‖z‖ ^ 2)) ^ 2 * (‖h‖ * ‖k‖) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 a)]

/-! ### Step 5: the reflection -/

def reflection (P : Space) : Space := !₂[P 0, P 1, -P 2]

lemma reflectionS {P : Space} (h : P ∈ S) : reflection P ∈ S := by
  change P 0 ^ 2 + P 1 ^ 2 + (-P 2) ^ 2 = 1
  change P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 at h
  linarith

lemma south : reflection N = psi 0 := by
  refine spaceExt ?_ ?_ ?_ <;> simp [reflection, N, psi]

lemma reflectionTwice (P : Space) : reflection (reflection P) = P := by
  refine spaceExt ?_ ?_ ?_ <;> simp [reflection]

/-- Insert `1 / conj z` in the formula for the inverse. -/
lemma insert {z : ℂ} (hz : z ≠ 0) : psi (1 / conj z) = reflection (psi z) := by
  have n : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have m : ‖1 / conj z‖ ^ 2 = 1 / ‖z‖ ^ 2 := by
    rw [norm_div, RCLike.norm_conj, norm_one, div_pow, one_pow]
  have e : 1 / conj z = ((1 / ‖z‖ ^ 2 : ℝ) : ℂ) * z := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hz
    rw [← normSq_eq_norm_sq, ofReal_div, normSq_eq_conj_mul_self]; push_cast; field_simp
  refine spaceExt ?_ ?_ ?_
  · rw [psi0, m, e, re_ofReal_mul]; change _ = psi z 0; rw [psi0]; field_simp; ring
  · rw [psi1, m, e, im_ofReal_mul]; change _ = psi z 1; rw [psi1]; field_simp; ring
  · rw [psi2, m]; change _ = -psi z 2; rw [psi2]; field_simp; ring

theorem reflect {P : Space} (h : P ∈ S) : phi (reflection P) = inv 0 1 (phi P) := by
  by_cases n : P = N
  · rw [n, south, phiPsi, phiN, inv_infty]
  by_cases o : plane P = 0
  · have : P = reflection N := by rw [south, ← o, psiPlane h n]
    rw [this, reflectionTwice, phiN, south, phiPsi, inv_centre]
  · rw [phiCoe n, inv_coe 1 o]
    nth_rw 1 [← psiPlane h n]
    rw [← insert o, phiPsi]; simp

/-- geo.inversion.stereographic.proof. The line in the introduction, and parts (a) to (e). -/
theorem certificate :
    (∀ P ∈ S, P ≠ N → ∃ z : ℂ, phi P = z ∧ Collinear ℝ {N, P, !₂[z.re, z.im, 0]}) ∧
    (Set.BijOn phi S Set.univ ∧ phi N = ∞ ∧ ∀ z : ℂ, psi z ∈ S ∧ phi (psi z) = z ∧
      psi z = (1 / (1 + ‖z‖ ^ 2)) • !₂[2 * z.re, 2 * z.im, ‖z‖ ^ 2 - 1]) ∧
    (∀ z w : ℂ, dist (psi z) (psi w) = 2 * ‖z - w‖ / √((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) ∧
      dist (psi z) N = 2 / √(1 + ‖z‖ ^ 2)) ∧
    (Set.BijOn (fun C => phi '' C) {C | SphereCircle C} {C | GenCircle C} ∧
      ∀ C, SphereCircle C → (N ∈ C ↔ IsLine (phi '' C))) ∧
    (∀ z : ℂ, ∃ A : ℂ →L[ℝ] Space, HasFDerivAt psi A z ∧
      (∀ h, ‖A h‖ = 2 / (1 + ‖z‖ ^ 2) * ‖h‖) ∧
      ∀ h k, InnerProductGeometry.angle (A h) (A k) = InnerProductGeometry.angle h k) ∧
    (∀ P ∈ S, reflection P ∈ S ∧ phi (reflection P) = inv 0 1 (phi P)) := by
  refine ⟨fun P h n => ⟨_, phiCoe n, onLine h n⟩, ⟨bijection, phiN, fun z => ⟨psiS z, phiPsi z, ?_⟩⟩,
    fun z w => ⟨distPsi z w, distN z⟩, ⟨circles, fun C => circlesThroughN⟩,
    fun z => ⟨_, (differentiable z).hasFDerivAt, lengths z, angles z⟩,
    fun P h => ⟨reflectionS h, reflect h⟩⟩
  refine spaceExt ?_ ?_ ?_ <;> simp [psi] <;> ring

end Arche.Lessons.CircleInversion.Stereographic
