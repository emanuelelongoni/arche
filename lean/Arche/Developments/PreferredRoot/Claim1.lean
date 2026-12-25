import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.PreferredRoot.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.spectral.root.the-preferred-root`, stated in the
opening, in the guess and in the section "The root". A real matrix is positive if it is symmetric
and its form has no negative value; this is Mathlib's `Matrix.PosSemidef`.
-/

/-- The matrix with the rows `(cos t, sin t)` and `(sin t, -cos t)`. -/
noncomputable def mirror (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]

/-- The matrix of the guess. -/
def T : Matrix (Fin 2) (Fin 2) ℝ := !![5, 4; 4, 5]

/-- The square of every `mirror t` is the identity. -/
theorem mirror_sq (t : ℝ) : mirror t * mirror t = 1 := by
  have h := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- There are infinitely many matrices `mirror t`. -/
theorem infinite_mirrors : (Set.range mirror).Infinite := by
  refine Set.infinite_of_injOn_mapsTo (s := Set.Icc 0 Real.pi) (f := mirror) ?_
    (fun t _ => ⟨t, rfl⟩) (Set.Icc_infinite Real.pi_pos)
  intro s hs t ht h
  refine Real.injOn_cos hs ht ?_
  simpa [mirror] using congrFun (congrFun h 0) 0

/-- The real square roots of `T` are the four matrices of the page. -/
theorem root_iff (R : Matrix (Fin 2) (Fin 2) ℝ) :
    R * R = T ↔ R = !![2, 1; 1, 2] ∨ R = !![1, 2; 2, 1] ∨
      R = -!![2, 1; 1, 2] ∨ R = -!![1, 2; 2, 1] := by
  constructor
  · intro h
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℝ, R = !![a, b; c, d] :=
      ⟨_, _, _, _, Matrix.eta_fin_two R⟩
    have h00 : a * a + b * c = 5 := by
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
    have h01 : a * b + b * d = 4 := by
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    have h10 : c * a + d * c = 4 := by
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
    have h11 : c * b + d * d = 5 := by
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
    have hs : a + d ≠ 0 := by
      intro hs
      have : (4 : ℝ) = 0 := by linear_combination -h01 + b * hs
      norm_num at this
    obtain rfl : b = c := mul_right_cancel₀ hs (by linear_combination h01 - h10)
    obtain rfl : a = d := by
      have : (a - d) * (a + d) = 0 := by linear_combination h00 - h11
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs)
    have hp : (a + b - 3) * (a + b + 3) = 0 := by linear_combination h00 + h01
    have hm : (a - b - 1) * (a - b + 1) = 0 := by linear_combination h00 - h01
    rcases mul_eq_zero.1 hp with hp | hp <;> rcases mul_eq_zero.1 hm with hm | hm
    · obtain rfl : a = 2 := by linarith
      obtain rfl : b = 1 := by linarith
      exact Or.inl rfl
    · obtain rfl : a = 1 := by linarith
      obtain rfl : b = 2 := by linarith
      exact Or.inr (Or.inl rfl)
    · obtain rfl : a = -1 := by linarith
      obtain rfl : b = -2 := by linarith
      refine Or.inr (Or.inr (Or.inr ?_))
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · obtain rfl : a = -2 := by linarith
      obtain rfl : b = -1 := by linarith
      refine Or.inr (Or.inr (Or.inl ?_))
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first of the four is positive. -/
theorem first_pos : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · unfold IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]

/-- The form of a positive matrix has no negative value at `(1, -1)`. -/
theorem test_vector {R : Matrix (Fin 2) (Fin 2) ℝ} (h : R.PosSemidef) :
    0 ≤ R 0 0 - R 0 1 - R 1 0 + R 1 1 := by
  have := (posSemidef_iff_dotProduct_mulVec.mp h).2 ![1, -1]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at this
  linarith

/-- The claim `m1`. -/
theorem certificate :
    -- the reflections are roots of the identity, and there are infinitely many
    (∀ t : ℝ, mirror t * mirror t = 1) ∧ (Set.range mirror).Infinite ∧
    -- the real square roots of `T` are exactly these four matrices
    (∀ R : Matrix (Fin 2) (Fin 2) ℝ, R * R = T ↔ R = !![2, 1; 1, 2] ∨ R = !![1, 2; 2, 1] ∨
      R = -!![2, 1; 1, 2] ∨ R = -!![1, 2; 2, 1]) ∧
    -- the four are different
    [(!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ), !![1, 2; 2, 1],
      -!![2, 1; 1, 2], -!![1, 2; 2, 1]].Nodup ∧
    -- the first is `(T + 3 I) / 4`
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) = (1 / 4 : ℝ) • (T + (3 : ℝ) • 1) ∧
    -- among the roots exactly the first is positive
    (∀ R : Matrix (Fin 2) (Fin 2) ℝ, R * R = T → (R.PosSemidef ↔ R = !![2, 1; 1, 2])) := by
  refine ⟨mirror_sq, infinite_mirrors, root_iff, ?_, ?_, fun R hR => ⟨fun h => ?_, ?_⟩⟩
  · have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A 0 0 ≠ B 0 0 → A ≠ B :=
      fun A B h e => h (by rw [e])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> apply key <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T]
  · have ht := test_vector h
    have hd := h.diag_nonneg (i := 0)
    rcases (root_iff R).1 hR with rfl | rfl | rfl | rfl
    · rfl
    · norm_num at ht
    · norm_num at hd
    · norm_num at hd
  · rintro rfl
    exact first_pos

end Arche.Developments.PreferredRoot.Claim1
