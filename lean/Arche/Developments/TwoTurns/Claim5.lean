import Arche.Lessons.Linear.CrystallographicRestriction

set_option autoImplicit false

namespace Arche.Developments.TwoTurns.Claim5

open Matrix Module Arche.Lessons.Linear

/-!
Certificate for the claim `m5` of `dev.lin.spectral.orthogonal.two-turns`: the turns that a crystal
allows. The order of such a turn is taken from `Arche.Lessons.Linear.CrystallographicRestriction`,
which uses Euler's theorem on the axis.
-/

/-- All combinations of the three vectors `b 0`, `b 1`, `b 2` with whole numbers. -/
def lattice (b : Fin 3 → Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {v | ∃ m : Fin 3 → ℤ, v = ∑ i, (m i : ℝ) • b i}

/-- The set `lattice b` in the words of the lesson on the crystallographic restriction. -/
theorem lattice_eq (b : Fin 3 → Fin 3 → ℝ) :
    lattice b = CrystallographicRestriction.lattice (Matrix.of b)ᵀ := by
  ext v
  have h : ∀ m : Fin 3 → ℤ, (Matrix.of b)ᵀ *ᵥ (Int.castRingHom ℝ ∘ m) = ∑ i, (m i : ℝ) • b i := by
    intro m
    ext j
    simp [mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, h m⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, h m⟩

/-- The matrix whose columns form a basis has a determinant other than 0. -/
theorem det_ne_zero (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) : (Matrix.of ⇑b)ᵀ.det ≠ 0 := by
  rw [det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_row_iff_isUnit.1 b.linearIndependent

/-- Three vectors whose matrix has a determinant other than 0 form a basis. -/
theorem exists_basis (b : Fin 3 → Fin 3 → ℝ) (h : (Matrix.of b).det ≠ 0) :
    ∃ B : Basis (Fin 3) ℝ (Fin 3 → ℝ), ⇑B = b := by
  have li : LinearIndependent ℝ b :=
    Matrix.linearIndependent_row_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp),
    coe_basisOfLinearIndependentOfCardEqFinrank li (by simp)⟩

/-- A matrix that sends each of the three vectors into the lattice maps the lattice into itself. -/
theorem mapsTo {A : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → Fin 3 → ℝ} (M : Fin 3 → Fin 3 → ℤ)
    (h : ∀ j, A *ᵥ b j = ∑ i, (M j i : ℝ) • b i) :
    ∀ v ∈ lattice b, A *ᵥ v ∈ lattice b := by
  rintro v ⟨m, rfl⟩
  refine ⟨fun i => ∑ j, m j * M j i, ?_⟩
  simp only [mulVec_sum, mulVec_smul, h]
  simp only [Fin.sum_univ_three]
  push_cast
  module

/-- The trace and the order of a rotation that maps a lattice into itself. -/
theorem restriction (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ) (h : ∀ v ∈ lattice b, A *ᵥ v ∈ lattice b) :
    (A.trace = -1 ∨ A.trace = 0 ∨ A.trace = 1 ∨ A.trace = 2 ∨ A.trace = 3) ∧
    (A ^ 1 = 1 ∨ A ^ 2 = 1 ∨ A ^ 3 = 1 ∨ A ^ 4 = 1 ∨ A ^ 6 = 1) := by
  have h' : Set.MapsTo A.mulVec (CrystallographicRestriction.lattice (Matrix.of ⇑b)ᵀ)
      (CrystallographicRestriction.lattice (Matrix.of ⇑b)ᵀ) := by
    rw [← lattice_eq]; exact h
  obtain ⟨⟨M, -, -, -, tr⟩, -, ord⟩ :=
    CrystallographicRestriction.crystallographicRestriction.2.1.1 ⟨A, hA⟩ _ (det_ne_zero b) h'
  constructor
  · -- the trace is a whole number, and by Euler's theorem it is `1 + 2 cos t`
    obtain ⟨⟨u, hu, hAu⟩, all⟩ := EulerRotation.eulerRotation A hA
    obtain ⟨-, -, -, t, ht, -⟩ := all u hu hAu
    change A.trace = (M.trace : ℝ) at tr
    have lo : (-1 : ℝ) ≤ (M.trace : ℝ) := by rw [← tr, ht]; linarith [Real.neg_one_le_cos t]
    have hi : (M.trace : ℝ) ≤ 3 := by rw [← tr, ht]; linarith [Real.cos_le_one t]
    have lo' : -1 ≤ M.trace := by exact_mod_cast lo
    have hi' : M.trace ≤ 3 := by exact_mod_cast hi
    rw [tr]
    generalize M.trace = m at lo' hi'
    interval_cases m <;> norm_num
  · have pow : ∀ k : ℕ, orderOf (⟨A, hA⟩ : specialOrthogonalGroup (Fin 3) ℝ) = k → A ^ k = 1 := by
      rintro k rfl
      exact congrArg Subtype.val
        (pow_orderOf_eq_one (⟨A, hA⟩ : specialOrthogonalGroup (Fin 3) ℝ))
    rcases ord with o | o | o | o | o
    · exact Or.inl (pow _ o)
    · exact Or.inr (Or.inl (pow _ o))
    · exact Or.inr (Or.inr (Or.inl (pow _ o)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (pow _ o))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pow _ o))))

/-- The quarter turn about the third axis. -/
def quarter : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The turn by 60 degrees about the third axis. -/
noncomputable def sixth : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, -(√3 / 2), 0; √3 / 2, 1 / 2, 0; 0, 0, 1]

/-- The lattice of all vectors with whole entries. -/
def cubic : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Two vectors of length 1 with an angle of 60 degrees, and a third one perpendicular to both. -/
noncomputable def hexagonal : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1 / 2, √3 / 2, 0], ![0, 0, 1]]

/-- The quarter turn has the smallest exponent 4. -/
theorem quarter_example : ∃ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (A : Matrix (Fin 3) (Fin 3) ℝ),
    A ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ (∀ v ∈ lattice b, A *ᵥ v ∈ lattice b) ∧
    A ^ 4 = 1 ∧ ∀ k : ℕ, 0 < k → k < 4 → A ^ k ≠ 1 := by
  obtain ⟨B, hB⟩ := exists_basis cubic (by simp [cubic, det_fin_three])
  have h2 : quarter ^ 2 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quarter, Matrix.mul_apply, Fin.sum_univ_three]
  have h3 : quarter ^ 3 = !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
    rw [pow_succ, h2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quarter, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨B, quarter, ?_, ?_, ?_, ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [quarter, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [quarter, det_fin_three]
  · rw [hB]
    refine mapsTo ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]] fun j => ?_
    ext i; fin_cases j <;> fin_cases i <;>
      simp [quarter, cubic, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [pow_succ, h3]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quarter, Matrix.mul_apply, Fin.sum_univ_three]
  · intro k h0 h4 h
    have e := congrFun (congrFun h 0) 0
    interval_cases k
    · simp [quarter] at e
    · rw [h2] at e; norm_num at e
    · rw [h3] at e; norm_num at e

/-- The turn by 60 degrees has the smallest exponent 6. -/
theorem sixth_example : ∃ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (A : Matrix (Fin 3) (Fin 3) ℝ),
    A ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ (∀ v ∈ lattice b, A *ᵥ v ∈ lattice b) ∧
    A ^ 6 = 1 ∧ ∀ k : ℕ, 0 < k → k < 6 → A ^ k ≠ 1 := by
  have s : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  obtain ⟨B, hB⟩ := exists_basis hexagonal (by simp [hexagonal, det_fin_three])
  have h2 : sixth ^ 2 = !![-1 / 2, -(√3 / 2), 0; √3 / 2, -1 / 2, 0; 0, 0, 1] := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sixth, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have h3 : sixth ^ 3 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
    rw [pow_succ, h2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sixth, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have h6 : sixth ^ 6 = 1 := by
    rw [show 6 = 3 + 3 from rfl, pow_add, h3]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have n2 : sixth ^ 2 ≠ 1 := by
    intro h
    have e := congrFun (congrFun h 0) 0
    rw [h2] at e; norm_num at e
  have n3 : sixth ^ 3 ≠ 1 := by
    intro h
    have e := congrFun (congrFun h 0) 0
    rw [h3] at e; norm_num at e
  refine ⟨B, sixth, ?_, ?_, h6, ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [sixth, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [sixth, det_fin_three]; linarith
  · rw [hB]
    refine mapsTo ![![0, 1, 0], ![-1, 1, 0], ![0, 0, 1]] fun j => ?_
    ext i; fin_cases j <;> fin_cases i <;>
      simp [sixth, hexagonal, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  · intro k h0 h6' h
    interval_cases k
    · exact n2 (by rw [show 2 = 1 * 2 from rfl, pow_mul, h, one_pow])
    · exact n2 h
    · exact n3 h
    · exact n2 (by rw [← one_mul (sixth ^ 2), ← h, ← pow_add, h6]; exact h.symm ▸ rfl)
    · exact n2 (by
        have h1 : sixth = 1 := by rw [pow_succ, h, one_mul] at h6; exact h6
        rw [h1, one_pow])

/-- The claim `m5`. -/
theorem certificate :
    -- a rotation `A` that maps the lattice of a basis into itself
    (∀ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A ∈ specialOrthogonalGroup (Fin 3) ℝ → (∀ v ∈ lattice b, A *ᵥ v ∈ lattice b) →
      (A.trace = -1 ∨ A.trace = 0 ∨ A.trace = 1 ∨ A.trace = 2 ∨ A.trace = 3) ∧
      (A ^ 1 = 1 ∨ A ^ 2 = 1 ∨ A ^ 3 = 1 ∨ A ^ 4 = 1 ∨ A ^ 6 = 1) ∧
      -- it is not a turn by a fifth of the full turn
      A.trace ≠ 1 + 2 * Real.cos (2 * Real.pi / 5)) ∧
    -- an example with the smallest exponent 4
    (∃ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ (∀ v ∈ lattice b, A *ᵥ v ∈ lattice b) ∧
      A ^ 4 = 1 ∧ ∀ k : ℕ, 0 < k → k < 4 → A ^ k ≠ 1) ∧
    -- an example with the smallest exponent 6
    (∃ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ (∀ v ∈ lattice b, A *ᵥ v ∈ lattice b) ∧
      A ^ 6 = 1 ∧ ∀ k : ℕ, 0 < k → k < 6 → A ^ k ≠ 1) := by
  refine ⟨fun b A hA h => ?_, quarter_example, sixth_example⟩
  obtain ⟨tr, pow⟩ := restriction b hA h
  refine ⟨tr, pow, fun e => ?_⟩
  -- `2 cos 72°` lies strictly between 0 and 1
  have hp := Real.pi_pos
  have pos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have lt : Real.cos (2 * Real.pi / 5) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rcases tr with t | t | t | t | t <;> rw [t] at e <;> linarith

end Arche.Developments.TwoTurns.Claim5
