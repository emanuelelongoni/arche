import Arche.Drills.Items.Factorisation

set_option autoImplicit false

namespace Arche.Developments.Factorisation.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.pivot.lu.factorisation`, stated in two pauses of the section
"Where it breaks down".

`minor A k _` is the determinant of the block in the first `k` rows and columns, and `LU A L U` says
that `A = L * U` is an LU factorisation. Lean counts rows from `0`.
-/

open Matrix Arche.Pivots Arche.Lessons.Linear.LUMinors Arche.Drills.Items.Factorisation

/-- The claim `m3`, over every field. -/
theorem certificate (K : Type*) [Field K] :
    -- subtracting `c` times row `j` from a lower row `i` changes no determinant of a corner block
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) (c : K), j < i →
      ∀ k hk, minor (A.updateRow i (A i - c • A j)) k hk = minor A k hk) ∧
    -- the matrix with the parameter `t`
    (∀ t : K, let A : Matrix (Fin 3) (Fin 3) K := !![1, 2, 1; 2, t, 3; 1, 1, 1]
      A.det = 1 ∧
      -- its corner blocks have the determinants `1`, `t - 4`, `1`
      (minor A 1 (by omega) = 1 ∧ minor A 2 (by omega) = t - 4 ∧ minor A 3 (by omega) = 1) ∧
      ((∃ L U, LU A L U) ↔ t ≠ 4)) := by
  refine ⟨fun n A i j c h k hk => minor_clearsTo (.single ⟨i, j, c, h, rfl⟩) k hk, ?_⟩
  intro t A
  have d : A.det = 1 := by
    simp only [A, det_fin_three]
    simp
    ring
  have m1 : minor A 1 (by omega) = 1 := by rw [minor_one]; rfl
  have m2 : minor A 2 (by omega) = t - 4 := by
    rw [minor_two]
    simp [A]
    norm_num
  have m3 : minor A 3 (by omega) = 1 := d
  have u : IsUnit A := (isUnit_iff_isUnit_det A).2 (by rw [d]; exact isUnit_one)
  refine ⟨d, ⟨m1, m2, m3⟩, (lu_minors (by omega) u).1.trans ⟨fun h e => ?_, fun h k hk h1 => ?_⟩⟩
  · exact h 2 (by omega) (by omega) (by rw [m2, e, sub_self])
  · interval_cases k
    · rw [m1]; exact one_ne_zero
    · rw [m2]; exact sub_ne_zero.2 h
    · rw [m3]; exact one_ne_zero

end Arche.Developments.Factorisation.Claim3
