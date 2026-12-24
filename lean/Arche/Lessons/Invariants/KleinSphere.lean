import Arche.Lessons.Invariants.KleinGroup
namespace Arche.Lessons.Invariants.KleinSphere
noncomputable section
open Matrix Arche.Lessons.Invariants.KleinGroup
open scoped ComplexConjugate

/-! ### The sphere and the rotations -/

/-- The point of the unit sphere in `ℝ³` that belongs to the point `z = x / y` of `ℂ ∪ {∞}` under
the stereographic projection: `(2 Re z, 2 Im z, |z|² - 1) / (|z|² + 1)`, in the coordinates `x, y`. -/
def sphere (v : Fin 2 → ℂ) : Fin 3 → ℝ :=
  (Complex.normSq (v 0) + Complex.normSq (v 1))⁻¹ •
    ![2 * (v 0 * conj (v 1)).re, 2 * (v 0 * conj (v 1)).im,
      Complex.normSq (v 0) - Complex.normSq (v 1)]

lemma sphere_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 2 → ℂ) : sphere (c • v) = sphere v := by
  have h : Complex.normSq c ≠ 0 := Complex.normSq_eq_zero.not.mpr hc
  have e1 : (c * v 0 * conj (c * v 1)) = (Complex.normSq c : ℂ) * (v 0 * conj (v 1)) := by
    rw [map_mul, ← Complex.mul_conj]; ring
  have e2 : ![2 * (c * v 0 * conj (c * v 1)).re, 2 * (c * v 0 * conj (c * v 1)).im,
      Complex.normSq (c * v 0) - Complex.normSq (c * v 1)] = Complex.normSq c •
        ![2 * (v 0 * conj (v 1)).re, 2 * (v 0 * conj (v 1)).im,
          Complex.normSq (v 0) - Complex.normSq (v 1)] := by
    rw [e1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, map_mul, map_mul]
    ext i; fin_cases i <;> simp <;> ring
  simp only [sphere, Pi.smul_apply, smul_eq_mul]
  rw [e2, map_mul, map_mul, ← mul_add, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ h, one_mul]

/-- The rotation that belongs to the unitary matrix with the first row `a, b`. -/
def rot (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a.re ^ 2 - a.im ^ 2 - b.re ^ 2 + b.im ^ 2, -2 * a.re * a.im - 2 * b.re * b.im,
      -2 * (a.re * b.re - a.im * b.im);
    2 * a.re * a.im - 2 * b.re * b.im, a.re ^ 2 - a.im ^ 2 + b.re ^ 2 - b.im ^ 2,
      -2 * (a.re * b.im + a.im * b.re);
    2 * (a.re * b.re + a.im * b.im), -2 * (a.im * b.re - a.re * b.im),
      a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2]

lemma rot_mem {a b : ℂ} (h : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1) :
    rot a b ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
      | ring1
      | linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 + 1) * h
  · rw [rot, Matrix.det_fin_three]
    simp
    linear_combination ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) ^ 2 +
      (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) + 1) * h

lemma rot_mul (a b a' b' : ℂ) :
    rot (a * a' - b * conj b') (a * b' + b * conj a') = rot a b * rot a' b' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The unitary elements of `SL₂(ℂ)`. -/
def unitary : Subgroup SL where
  carrier := {g | g.val 1 0 = - conj (g.val 0 1) ∧ g.val 1 1 = conj (g.val 0 0)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    obtain ⟨g1, g2⟩ := hg
    obtain ⟨h1, h2⟩ := hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, g1, g2, h1, h2, map_add, map_mul, map_neg, Complex.conj_conj]
    constructor <;> ring
  inv_mem' {g} hg := by
    obtain ⟨g1, g2⟩ := hg
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, g1, g2]

lemma conj_eps : conj ε = ε ^ 4 := by
  have h : ε * conj ε = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, prim.norm'_eq_one (by norm_num)]; simp
  apply mul_left_cancel₀ eps_ne
  rw [h]; linear_combination -eps_pow

/-- Both generators are unitary. -/
lemma G_le : G ≤ unitary := by
  rw [G, Subgroup.closure_le]
  have p8 : ε ^ 8 = ε ^ 3 := by linear_combination ε ^ 3 * eps_pow
  have p12 : ε ^ 12 = ε ^ 2 := by linear_combination (ε ^ 7 + ε ^ 2) * eps_pow
  have p16 : ε ^ 16 = ε := by linear_combination (ε ^ 11 + ε ^ 6 + ε) * eps_pow
  rintro g (rfl | rfl)
  · constructor
    · simp [matA]
    · simp [matA, conj_eps, ← pow_mul, p12]
  · constructor
    · simp [matB, conj_eps, ← pow_mul, p8, p12, Complex.conj_ofReal]; ring
    · simp [matB, conj_eps, ← pow_mul, p16, Complex.conj_ofReal]

lemma norm_row {g : SL} (hg : g ∈ unitary) :
    (g.val 0 0).re ^ 2 + (g.val 0 0).im ^ 2 + (g.val 0 1).re ^ 2 + (g.val 0 1).im ^ 2 = 1 := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two, hg.1, hg.2] at hd
  have := congrArg Complex.re hd
  simp at this
  linear_combination this

/-- The action of `G` on the sphere by rotations. -/
def R : G →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun g := ⟨rot (g.1.val 0 0) (g.1.val 0 1), rot_mem (norm_row (G_le g.2))⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  map_mul' g h := by
    apply Subtype.ext
    change rot _ _ = rot _ _ * rot _ _
    rw [← rot_mul]
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      (G_le h.2).1, (G_le h.2).2, mul_neg, sub_eq_add_neg]

/-- `R g` moves the points of the sphere as `g` moves the numbers `x / y`. -/
lemma sphere_act (g : G) (v : Fin 2 → ℂ) :
    sphere (g.1.val.mulVec v) = (R g).1.mulVec (sphere v) := by
  have h := norm_row (G_le g.2)
  obtain ⟨h1, h2⟩ := G_le g.2
  change _ = (rot (g.1.val 0 0) (g.1.val 0 1)).mulVec _
  have e0 : g.1.val.mulVec v 0 = g.1.val 0 0 * v 0 + g.1.val 0 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : g.1.val.mulVec v 1 = - conj (g.1.val 0 1) * v 0 + conj (g.1.val 0 0) * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2]
  unfold sphere
  rw [e0, e1, Matrix.mulVec_smul]
  generalize g.1.val 0 0 = a at *
  generalize g.1.val 0 1 = b at *
  have n : Complex.normSq (a * v 0 + b * v 1) + Complex.normSq (-conj b * v 0 + conj a * v 1) =
      Complex.normSq (v 0) + Complex.normSq (v 1) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    linear_combination ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2) * h
  rw [n]
  congr 1
  ext i
  fin_cases i <;>
    simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.normSq_apply] <;> ring

/-- Only `1` and `-1` act trivially on the sphere. -/
lemma R_eq_one (g : G) : R g = 1 ↔ g.1 = 1 ∨ g.1 = -1 := by
  constructor
  · intro h
    have h := congrArg Subtype.val h
    change rot (g.1.val 0 0) (g.1.val 0 1) = 1 at h
    have n := norm_row (G_le g.2)
    obtain ⟨h1, h2⟩ := G_le g.2
    have z := congrFun (congrFun h 2) 2
    have x := congrFun (congrFun h 0) 0
    simp [rot] at z x
    have b1 : (g.1.val 0 1).re = 0 := by nlinarith [sq_nonneg (g.1.val 0 1).re, sq_nonneg (g.1.val 0 1).im]
    have b2 : (g.1.val 0 1).im = 0 := by nlinarith [sq_nonneg (g.1.val 0 1).re, sq_nonneg (g.1.val 0 1).im]
    have a2 : (g.1.val 0 0).im = 0 := by
      rw [b1, b2] at x n
      nlinarith [sq_nonneg (g.1.val 0 0).im]
    have a1 : (g.1.val 0 0).re = 1 ∨ (g.1.val 0 0).re = -1 := by
      rw [b1, b2, a2] at n
      exact mul_self_eq_one_iff.mp (by linarith)
    have b : g.1.val 0 1 = 0 := Complex.ext b1 b2
    rw [b, map_zero, neg_zero] at h1
    rcases a1 with a1 | a1
    · have a : g.1.val 0 0 = 1 := Complex.ext a1 a2
      rw [a, map_one] at h2
      left; apply Matrix.SpecialLinearGroup.ext
      intro i j; fin_cases i <;> fin_cases j <;> simp [a, b, h1, h2]
    · have a : g.1.val 0 0 = -1 := Complex.ext (by simpa using a1) (by simpa using a2)
      rw [a, map_neg, map_one] at h2
      right; apply Matrix.SpecialLinearGroup.ext
      intro i j; fin_cases i <;> fin_cases j <;> simp [a, b, h1, h2]
  · intro h
    apply Subtype.ext
    change rot (g.1.val 0 0) (g.1.val 0 1) = 1
    rcases h with h | h <;> rw [h] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot]

end
end Arche.Lessons.Invariants.KleinSphere
