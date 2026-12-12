import Mathlib

/-! Certificates for selected linear algebra steps in the GL₂ conjugacy atoms. -/

namespace Arche.Lessons.Linear.ConjugacyInGL2

open Matrix

/-- Source: grp.linear.general-linear-group-over-a-commutative-ring.
Mathlib's matrix inverse and unit criterion already use the atom's adjugate argument. -/
theorem matrixUnitAndInverse {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) :
    (IsUnit A ↔ IsUnit A.det) ∧
      ∀ h : IsUnit A.det, A⁻¹ = (↑h.unit⁻¹ : R) • A.adjugate :=
  ⟨A.isUnit_iff_isUnit_det, A.nonsing_inv_apply⟩

/-- Source: grp.linear.general-linear-group-over-a-commutative-ring.
The determinant restricted to matrix units takes values in the units of the ring. -/
def determinantOnUnits {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι R)ˣ →* Rˣ :=
  Units.map Matrix.detMonoidHom

/-- Source: grp.linear.false-same-characteristic-polynomial-means-conjugate.witness.
The displayed matrix represents a unit with the identity's characteristic polynomial.
Taking conjugacy in the group of matrix units makes the ambient group explicit. -/
theorem sameCharpolyWitness (F : Type*) [Field F] :
    ∃ u : (Matrix (Fin 2) (Fin 2) F)ˣ,
      (u : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1] ∧
      (u : Matrix (Fin 2) (Fin 2) F).charpoly = (1 : Matrix (Fin 2) (Fin 2) F).charpoly ∧
      ¬ IsConj (1 : (Matrix (Fin 2) (Fin 2) F)ˣ) u := by
  let U : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]
  have hdet : U.det = 1 := by simp [U, Matrix.det_fin_two]
  have hunit : IsUnit U := U.isUnit_iff_isUnit_det.mpr (hdet ▸ isUnit_one)
  have htrace : U.trace = (1 : Matrix (Fin 2) (Fin 2) F).trace := by
    norm_num [U, Matrix.trace, Fin.sum_univ_two]
  have hne : U ≠ 1 := by
    intro h
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 1) h
    simp [U] at this
  refine ⟨hunit.unit, hunit.unit_spec, ?_, ?_⟩
  · rw [hunit.unit_spec, charpoly_fin_two, charpoly_fin_two]
    simp [hdet, htrace]
  · intro h
    have hu : hunit.unit = 1 := by simpa [eq_comm] using h
    exact hne (hunit.unit_spec.symm.trans (congrArg Units.val hu))

/-- Source: grp.linear.singer-cycle, parts 1 and 2.
Mathlib's multiplication homomorphism supplies the linear equivalences and their inverses. -/
theorem singerMultiplication (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] :
    let m : Kˣ →* K ≃ₗ[F] K := Units.mulLeftLinearEquiv F K
    Function.Injective m ∧ IsCyclic m.range ∧
      (∀ s : m.range, ∀ x : K, x ≠ 0 → s.val x = x → s = 1) ∧
      (∀ x y : K, x ≠ 0 → y ≠ 0 → ∃ s : m.range, s.val x = y) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Units.ext
    simpa using congrArg (fun f : K ≃ₗ[F] K => f 1) hab
  · exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  · intro s x hx hfix
    obtain ⟨a, ha⟩ := s.property
    rw [← ha, Units.mulLeftLinearEquiv_apply] at hfix
    have ha1 : a = 1 := Units.ext (mul_right_cancel₀ hx (hfix.trans (one_mul x).symm))
    apply Subtype.ext
    rw [← ha, ha1, map_one]
    rfl
  · intro x y hx hy
    let a : Kˣ := Units.mk0 (y / x) (div_ne_zero hy hx)
    exact ⟨⟨Units.mulLeftLinearEquiv F K a, ⟨a, rfl⟩⟩, div_mul_cancel₀ y hx⟩

/-- Source: grp.linear.singer-cycle, parts 1 and 2.
In a finite extension the prescribed field cardinalities give the dimension and image order. -/
theorem singerDimensionAndCard (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Finite F] [Finite K] (n : ℕ) (hK : Nat.card K = Nat.card F ^ n) :
    Module.finrank F K = n ∧
      Nat.card (Units.mulLeftLinearEquiv F K).range = Nat.card F ^ n - 1 := by
  have hd : Nat.card F ^ Module.finrank F K = Nat.card F ^ n :=
    (Module.natCard_eq_pow_finrank (K := F) (V := K)).symm.trans hK
  have hF : 1 < Nat.card F := Finite.one_lt_card
  refine ⟨pow_right_injective₀ (Nat.zero_lt_of_lt hF) hF.ne' hd, ?_⟩
  let m := Units.mulLeftLinearEquiv F K
  let e := Equiv.ofBijective m.rangeRestrict
    ⟨fun _ _ h => (singerMultiplication F K).1 (congrArg Subtype.val h),
     m.rangeRestrict_surjective⟩
  rw [← Nat.card_congr e, Nat.card_units, hK]

/-- Source: grp.linear.nonsplit-torus-of-gl2, part 1.
The determinant expansion is obtained directly from the two-by-two determinant formula. -/
theorem nonsplitDeterminant {F : Type*} [Field F] (g : Matrix (Fin 2) (Fin 2) F)
    (hroot : ∀ t : F, t ^ 2 - g.trace * t + g.det ≠ 0)
    (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • g).det ≠ 0 := by
  have hd : (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • g).det =
      a ^ 2 + g.trace * a * b + g.det * b ^ 2 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  rw [hd]
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    simpa [hb] using pow_ne_zero 2 ha
  · have hfactor : a ^ 2 + g.trace * a * b + g.det * b ^ 2 =
        b ^ 2 * ((-a / b) ^ 2 - g.trace * (-a / b) + g.det) := by
      field_simp
      ring
    rw [hfactor]
    exact mul_ne_zero (pow_ne_zero 2 hb) (hroot (-a / b))

/-- Source: grp.linear.nonsplit-torus-of-gl2, part 2.
For an upper off-diagonal pivot, the commutation equations determine the remaining entries. -/
private theorem commutingWithUpperPivot {F : Type*} [Field F]
    (g x : Matrix (Fin 2) (Fin 2) F) (hp : g 0 1 ≠ 0) (h : x * g = g * x) :
    ∃ a b : F, x = a • (1 : Matrix (Fin 2) (Fin 2) F) + b • g := by
  let b := x 0 1 / g 0 1
  let a := x 0 0 - b * g 0 0
  have hb : b * g 0 1 = x 0 1 := div_mul_cancel₀ _ hp
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have h10 : x 1 0 = b * g 1 0 := by
    apply mul_left_cancel₀ hp
    linear_combination -h00 - g 1 0 * hb
  have h11 : x 1 1 = a + b * g 1 1 := by
    apply mul_left_cancel₀ hp
    dsimp only [a]
    linear_combination -h01 - (g 1 1 - g 0 0) * hb
  refine ⟨a, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, ← hb, h10, h11]

/-- Source: grp.linear.nonsplit-torus-of-gl2, part 2.
The atom invokes the general non-scalar normal form. Here entrywise comparison suffices:
the no-root hypothesis guarantees an off-diagonal pivot, possibly after transposing. -/
theorem nonsplitCommute {F : Type*} [Field F] (g x : Matrix (Fin 2) (Fin 2) F)
    (hroot : ∀ t : F, t ^ 2 - g.trace * t + g.det ≠ 0) :
    x * g = g * x ↔ ∃ a b : F, x = a • (1 : Matrix (Fin 2) (Fin 2) F) + b • g := by
  constructor
  · intro h
    by_cases h01 : g 0 1 = 0
    · have h10 : g 1 0 ≠ 0 := by
        intro hz
        apply hroot (g 0 0)
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, h01, hz, mul_zero, sub_zero]
        ring
      have ht : xᵀ * gᵀ = gᵀ * xᵀ := by
        simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h.symm
      obtain ⟨a, b, he⟩ := commutingWithUpperPivot gᵀ xᵀ h10 ht
      exact ⟨a, b, by simpa using congrArg Matrix.transpose he⟩
    · exact commutingWithUpperPivot g x h01 h
  · rintro ⟨a, b, rfl⟩
    simp [add_mul, mul_add]

/-- Source: grp.linear.element-order-in-gl2-by-eigenvalues, case 3.
Induction gives the truncated binomial formula using the same cancellation of `N²` terms. -/
theorem squareZeroPower {F : Type*} [Field F] (N : Matrix (Fin 2) (Fin 2) F)
    (hN : N ^ 2 = 0) (a : F) (k : ℕ) (hk : 1 ≤ k) :
    (a • (1 : Matrix (Fin 2) (Fin 2) F) + N) ^ k =
      a ^ k • (1 : Matrix (Fin 2) (Fin 2) F) + ((k : F) * a ^ (k - 1)) • N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, pow_succ, ih (by omega), add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, ← pow_two N, hN, smul_zero, add_zero]
    have hj : 1 + j - 1 = j := by omega
    have hc : a ^ (1 + j) + a * ((↑(1 + j) : F) * a ^ j) =
        (↑(1 + j).succ : F) * a ^ (1 + j) := by
      rw [Nat.one_add, pow_succ a j]
      push_cast
      ring
    rw [hj, Nat.succ_sub_one, add_assoc, ← add_smul, hc, pow_succ']

/-- Source: grp.linear.element-order-in-gl2-by-eigenvalues, case 3.
Multiplication by `N` extracts the scalar coefficient of the identity, and a nonzero entry
of `N` then extracts the other coefficient. -/
theorem squareZeroPowerEqOne {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (N : Matrix (Fin 2) (Fin 2) F) (hN : N ^ 2 = 0) (hne : N ≠ 0)
    (a : F) (ha : a ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    (a • (1 : Matrix (Fin 2) (Fin 2) F) + N) ^ k = 1 ↔ a ^ k = 1 ∧ p ∣ k := by
  rw [squareZeroPower N hN a k hk, ← CharP.cast_eq_zero_iff F p k]
  constructor
  · intro h
    have hmul := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A * N) h
    simp only [add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_two N, hN, smul_zero,
      add_zero] at hmul
    have ha' : a ^ k = 1 := by
      have hz : (a ^ k - 1) • N = 0 := by rw [sub_smul, hmul, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
    have hcoeff : ((k : F) * a ^ (k - 1)) • N = 0 := by
      rw [ha', one_smul, add_eq_left] at h
      exact h
    exact ⟨ha', (mul_eq_zero.mp ((smul_eq_zero.mp hcoeff).resolve_right hne)).resolve_right
      (pow_ne_zero _ ha)⟩
  · rintro ⟨ha', hk'⟩
    simp [ha', hk']

/-- Source: grp.linear.split-torus-of-gl2.
Comparing entries with the two distinct diagonal entries forces the off-diagonal entries to vanish. -/
theorem commuteWithDistinctDiagonal {F : Type*} [Field F]
    (x : Matrix (Fin 2) (Fin 2) F) (a b : F) (hab : a ≠ b) :
    x * diagonal ![a, b] = diagonal ![a, b] * x ↔ ∃ d : Fin 2 → F, x = diagonal d := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01 h10
    have z01 : x 0 1 * (a - b) = 0 := by linear_combination -h01
    have z10 : x 1 0 * (a - b) = 0 := by linear_combination h10
    have hz := sub_ne_zero.mpr hab
    refine ⟨fun i => x i i, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [(mul_eq_zero.mp z01).resolve_right hz,
        (mul_eq_zero.mp z10).resolve_right hz]
  · rintro ⟨d, rfl⟩
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _

end Arche.Lessons.Linear.ConjugacyInGL2
