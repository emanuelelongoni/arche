import Arche.Lessons.CliffordAlgebras.Spin

/-! The elements `x_t = cos (t/2) + sin (t/2) e_1 e_2` of `Spin(n)`, `n ≥ 2`
(atom `ring.clifford.eg-full-turn`). The indices `1, 2` of the text are `0, 1` in `Fin n`. -/

namespace Arche.Lessons.CliffordAlgebras.FullTurn

open Defs Spin CliffordAlgebra Matrix

noncomputable section

variable {n : ℕ}

/-- The index of `e_1`. -/
def one (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The index of `e_2`. -/
def two (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

lemma one_ne_two (hn : 2 ≤ n) : one hn ≠ two hn := by simp [one, two]

/-- The standard basis vector of `ℝⁿ` with the index `i`. -/
abbrev vec (i : Fin n) : E n := EuclideanSpace.single i 1

/-- `x_t = cos (t/2) + sin (t/2) e_1 e_2`. -/
def x (hn : 2 ≤ n) (t : ℝ) : C n :=
  Real.cos (t / 2) • 1 + Real.sin (t / 2) • (e (one hn) * e (two hn))

/-- `(e_1 e_2)² = -e_1² e_2² = -1`. -/
lemma plane_sq (hn : 2 ≤ n) :
    (e (one hn) * e (two hn) : C n) * (e (one hn) * e (two hn)) = -1 := by
  calc _ = e (one hn) * (e (two hn) * e (one hn)) * e (two hn) := by simp only [mul_assoc]
    _ = -((e (one hn) * e (one hn)) * (e (two hn) * e (two hn))) := by
        rw [e_anticomm (one_ne_two hn).symm]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [e_sq, e_sq]; simp

/-- `x_s x_t = x_{s+t}`, by the addition formulas. -/
lemma x_mul (hn : 2 ≤ n) (s t : ℝ) : x hn s * x hn t = x hn (s + t) := by
  simp only [x, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, plane_sq hn,
    add_div, Real.cos_add, Real.sin_add]
  module

lemma x_zero (hn : 2 ≤ n) : x hn 0 = 1 := by simp [x]

/-- The second factor `-cos (t/2) e_1 + sin (t/2) e_2`. -/
def v (hn : 2 ≤ n) (t : ℝ) : E n :=
  -Real.cos (t / 2) • vec (one hn) + Real.sin (t / 2) • vec (two hn)

lemma v_norm (hn : 2 ≤ n) (t : ℝ) : ‖v hn t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, v, @norm_add_sq_real, inner_smul_left,
    inner_smul_right, single_inner (one_ne_two hn), norm_smul, norm_smul]
  simp

/-- `x_t = e_1 (-cos (t/2) e_1 + sin (t/2) e_2)`. -/
lemma x_eq (hn : 2 ≤ n) (t : ℝ) :
    x hn t = ι (negForm n) (vec (one hn)) * ι (negForm n) (v hn t) := by
  simp only [v, map_add, map_smul, mul_add, mul_smul_comm, x]
  change _ = -Real.cos (t / 2) • (e (one hn) * e (one hn)) +
    Real.sin (t / 2) • (e (one hn) * e (two hn))
  rw [e_sq]; simp

lemma x_mem (hn : 2 ≤ n) (t : ℝ) : x hn t ∈ SpinGroup n :=
  ⟨[vec (one hn), v hn t], by simp, by simp [Spin.Unit, v_norm], by simp [x_eq]⟩

/-- `x_t` as an element of the group `Spin(n)`. -/
def X (hn : 2 ≤ n) (t : ℝ) : SpinGroup n := ⟨x hn t, x_mem hn t⟩

/-- `x_t⁻¹ = x_{-t}`. -/
lemma X_inv (hn : 2 ≤ n) (t : ℝ) : (X hn t)⁻¹ = X hn (-t) :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (by
    change x hn t * x hn (-t) = 1
    rw [x_mul, add_neg_cancel, x_zero]))

/-- `e_1` anticommutes with `e_1 e_2`. -/
lemma e_one_plane (hn : 2 ≤ n) : (e (one hn) : C n) * (e (one hn) * e (two hn)) =
    -(e (one hn) * e (two hn) * e (one hn)) := by
  rw [mul_assoc (e (one hn)) (e (two hn)), e_anticomm (one_ne_two hn).symm, mul_neg, neg_neg]

/-- `e_2` anticommutes with `e_1 e_2`. -/
lemma e_two_plane (hn : 2 ≤ n) : (e (two hn) : C n) * (e (one hn) * e (two hn)) =
    -(e (one hn) * e (two hn) * e (two hn)) := by
  rw [← mul_assoc, e_anticomm (one_ne_two hn).symm, neg_mul]

/-- The other `e_i` commute with `e_1 e_2`. -/
lemma e_other_plane (hn : 2 ≤ n) {i : Fin n} (h1 : i ≠ one hn) (h2 : i ≠ two hn) :
    (e i : C n) * (e (one hn) * e (two hn)) = e (one hn) * e (two hn) * e i := by
  rw [← mul_assoc, e_anticomm h1, neg_mul, mul_assoc, e_anticomm h2, mul_neg, neg_neg, mul_assoc]

/-- If `w` anticommutes with `e_1 e_2`, then `x_t w x_t⁻¹ = x_t x_t w = x_{2t} w`. -/
lemma conj_anti (hn : 2 ≤ n) (t : ℝ) {w : C n}
    (h : w * (e (one hn) * e (two hn)) = -(e (one hn) * e (two hn) * w)) :
    x hn t * w * x hn (-t) = x hn (2 * t) * w := by
  have c : w * x hn (-t) = x hn t * w := by
    simp only [x, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h, neg_div, Real.cos_neg,
      Real.sin_neg, mul_one, one_mul, smul_neg, neg_smul, mul_neg, neg_neg]
  rw [mul_assoc, c, ← mul_assoc, x_mul, two_mul]

/-- `π(x_t) w = x_t w x_{-t}` for vectors `w`. -/
lemma pi_X (hn : 2 ≤ n) (t : ℝ) (w : E n) :
    ι (negForm n) (toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) w) =
      x hn t * ι (negForm n) w * x hn (-t) := by
  rw [pi_apply, X_inv]; rfl

lemma pi_one (hn : 2 ≤ n) (t : ℝ) :
    toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) (vec (one hn)) =
      Real.cos t • vec (one hn) + Real.sin t • vec (two hn) := by
  apply ι_inj
  -- `e_1 e_2 e_1 = -e_1² e_2 = e_2`
  have h : (e (one hn) * e (two hn) * e (one hn) : C n) = e (two hn) := by
    rw [mul_assoc, e_anticomm (one_ne_two hn).symm, mul_neg, ← mul_assoc, e_sq]; simp
  rw [pi_X, map_add, map_smul, map_smul]
  change x hn t * e (one hn) * x hn (-t) = Real.cos t • e (one hn) + Real.sin t • e (two hn)
  rw [conj_anti hn t (e_one_plane hn), x, mul_div_cancel_left₀ t two_ne_zero, add_mul,
    smul_mul_assoc, smul_mul_assoc, h, one_mul]

lemma pi_two (hn : 2 ≤ n) (t : ℝ) :
    toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) (vec (two hn)) =
      Real.cos t • vec (two hn) - Real.sin t • vec (one hn) := by
  apply ι_inj
  -- `e_1 e_2 e_2 = -e_1`
  have h : (e (one hn) * e (two hn) * e (two hn) : C n) = -e (one hn) := by
    rw [mul_assoc, e_sq, mul_neg_one]
  rw [pi_X, map_sub, map_smul, map_smul]
  change x hn t * e (two hn) * x hn (-t) = Real.cos t • e (two hn) - Real.sin t • e (one hn)
  rw [conj_anti hn t (e_two_plane hn), x, mul_div_cancel_left₀ t two_ne_zero, add_mul,
    smul_mul_assoc, smul_mul_assoc, h, one_mul, smul_neg, sub_eq_add_neg]

lemma pi_other (hn : 2 ≤ n) (t : ℝ) {i : Fin n} (h1 : i ≠ one hn) (h2 : i ≠ two hn) :
    toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) (vec i) = vec i := by
  apply ι_inj
  have c : (e i : C n) * x hn (-t) = x hn (-t) * e i := by
    simp only [x, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e_other_plane hn h1 h2,
      mul_one, one_mul]
  rw [pi_X]
  change x hn t * e i * x hn (-t) = e i
  rw [mul_assoc, c, ← mul_assoc, x_mul, add_neg_cancel, x_zero, one_mul]

/-- `π(x_{2π}) = 1`, because all basis vectors are fixed. -/
lemma pi_full (hn : 2 ≤ n) : pi n (X hn (2 * Real.pi)) = 1 := by
  apply Subtype.ext
  apply toEuclideanLin.injective
  refine (stdBasis n).ext fun i => ?_
  rw [stdBasis_apply]
  have r : toEuclideanLin ((1 : SO n) : Matrix (Fin n) (Fin n) ℝ) (vec i) = vec i := by simp
  refine Eq.trans ?_ r.symm
  by_cases h1 : i = one hn
  · rw [h1, pi_one]; simp
  by_cases h2 : i = two hn
  · rw [h2, pi_two]; simp
  exact pi_other hn _ h1 h2

lemma x_full (hn : 2 ≤ n) : x hn (2 * Real.pi) = -1 := by
  rw [x, mul_div_cancel_left₀ _ two_ne_zero]; simp

lemma neg_one_ne : (-1 : C n) ≠ 1 := fun h => by
  have : (2 : ℝ) • (1 : C n) = 0 := by rw [two_smul]; nth_rw 1 [← h]; simp
  simp at this

/-- `x_{4π} = x_{2π}² = 1`. -/
lemma x_two_full (hn : 2 ≤ n) : x hn (4 * Real.pi) = 1 := by
  rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, ← x_mul, x_full]; simp

/-- Before two full turns the element `1` does not come back. -/
lemma x_ne_one (hn : 2 ≤ n) {t : ℝ} (h0 : 0 < t) (h1 : t < 4 * Real.pi) : x hn t ≠ 1 := by
  intro h
  -- the rotation is trivial, so `cos t = 1`
  have hX : X hn t = 1 := Subtype.ext h
  have c := pi_one hn t
  rw [hX, map_one] at c
  have c' := congrArg (fun w : E n => w (one hn)) c
  have hc : Real.cos t = 1 := by simpa [one_ne_two hn] using c'.symm
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).1 hc
  have k0 : (0 : ℝ) < k := by
    by_contra hh; nlinarith [Real.pi_pos]
  have k2 : (k : ℝ) < 2 := by
    by_contra hh; nlinarith [Real.pi_pos]
  have k1 : k = 1 := by
    have a : 0 < k := by exact_mod_cast k0
    have b : k < 2 := by exact_mod_cast k2
    omega
  rw [← hk, k1, Int.cast_one, one_mul, x_full] at h
  exact neg_one_ne h

lemma x_quarter (hn : 2 ≤ n) :
    x hn (Real.pi / 2) = (1 / √2 : ℝ) • (1 + e (one hn) * e (two hn)) := by
  have h : √2 / 2 = 1 / √2 := by
    rw [div_eq_div_iff two_ne_zero (by positivity)]; simp
  rw [x, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
    h, smul_add]

/-- ring.clifford.eg-full-turn. Let `n ≥ 2`, and let `x_t = cos (t/2) + sin (t/2) e_1 e_2` in
`C_n`; `X hn t` is this element of `Spin(n)`. The conjuncts are, in the order of the text:
`(e_1 e_2)² = -e_1² e_2² = -1`; `x_s x_t = x_{s+t}`; `x_t = e_1 (-cos (t/2) e_1 + sin (t/2) e_2)` with
two unit vectors, so `x_t` is in `Spin(n)`; `x_t⁻¹ = x_{-t}`; the values of the rotation `π(x_t)` on
the basis vectors; the full turn, where `π(x_{2π}) = 1` and `x_{2π} = -1 ≠ 1`; two full turns, where
`x_t = 1` for the first time; and the quarter turn. -/
theorem full_turn (n : ℕ) (hn : 2 ≤ n) :
    ((e (one hn) * e (two hn) : C n) * (e (one hn) * e (two hn)) =
        -((e (one hn) * e (one hn)) * (e (two hn) * e (two hn))) ∧
      (e (one hn) * e (two hn) : C n) * (e (one hn) * e (two hn)) = -1) ∧
    (∀ s t : ℝ, x hn s * x hn t = x hn (s + t)) ∧
    (∀ t : ℝ, x hn t = ι (negForm n) (vec (one hn)) * ι (negForm n)
        (-Real.cos (t / 2) • vec (one hn) + Real.sin (t / 2) • vec (two hn)) ∧
      ‖vec (one hn)‖ = 1 ∧
      ‖-Real.cos (t / 2) • vec (one hn) + Real.sin (t / 2) • vec (two hn)‖ = 1 ∧
      x hn t ∈ SpinGroup n ∧ (X hn t : C n) = x hn t) ∧
    (∀ t : ℝ, (X hn t)⁻¹ = X hn (-t) ∧ x hn t * x hn (-t) = 1 ∧ x hn (-t) * x hn t = 1) ∧
    (∀ t : ℝ,
      toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) (vec (one hn)) =
        Real.cos t • vec (one hn) + Real.sin t • vec (two hn) ∧
      toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) (vec (two hn)) =
        Real.cos t • vec (two hn) - Real.sin t • vec (one hn) ∧
      ∀ i : Fin n, i ≠ one hn → i ≠ two hn →
        toEuclideanLin (pi n (X hn t) : Matrix (Fin n) (Fin n) ℝ) (vec i) = vec i) ∧
    (pi n (X hn (2 * Real.pi)) = 1 ∧ x hn (2 * Real.pi) = -1 ∧ (-1 : C n) ≠ 1) ∧
    (x hn (4 * Real.pi) = 1 ∧ ∀ t : ℝ, 0 < t → t < 4 * Real.pi → x hn t ≠ 1) ∧
    (x hn (Real.pi / 2) = (1 / √2 : ℝ) • (1 + e (one hn) * e (two hn)) ∧
      toEuclideanLin (pi n (X hn (Real.pi / 2)) : Matrix (Fin n) (Fin n) ℝ) (vec (one hn)) =
        vec (two hn)) := by
  refine ⟨⟨?_, plane_sq hn⟩, x_mul hn,
    fun t => ⟨x_eq hn t, by simp, v_norm hn t, x_mem hn t, rfl⟩,
    fun t => ⟨X_inv hn t, ?_, ?_⟩,
    fun t => ⟨pi_one hn t, pi_two hn t, fun _ => pi_other hn t⟩,
    ⟨pi_full hn, x_full hn, neg_one_ne⟩,
    ⟨x_two_full hn, fun _ => x_ne_one hn⟩, x_quarter hn, ?_⟩
  · rw [plane_sq, e_sq, e_sq]; simp
  · rw [x_mul, add_neg_cancel, x_zero]
  · rw [x_mul, neg_add_cancel, x_zero]
  · rw [pi_one]; simp

end
end Arche.Lessons.CliffordAlgebras.FullTurn
