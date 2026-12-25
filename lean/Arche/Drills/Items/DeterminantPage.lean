import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.DeterminantPage

/-!
Certificates for the drills of `library/drills/lin.exterior.determinant.yaml`.

The determinant is Mathlib's `Matrix.det`. Rows and columns are counted from `0`, so the entry `a₂₁` of a
drill is `A 1 0`.
-/

open Matrix MeasureTheory

/-! ### One term at a time -/

/-- `[P, Q] = x y' - x' y` for `P = (x, y)` and `Q = (x', y')`. -/
def br (P Q : ℝ × ℝ) : ℝ := P.1 * Q.2 - Q.1 * P.2

/-- The sum for a walk round the triangle with the corners `P`, `Q`, `R`. -/
def walk (P Q R : ℝ × ℝ) : ℝ := br P Q + br Q R + br R P

/-- The triangle with the corners `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def unitTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Its area is `1 / 2`. -/
theorem volume_unitTriangle : volume unitTriangle = ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet unitTriangle := by
    refine IsClosed.measurableSet ?_
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hs (x : ℝ) : volume (Prod.mk x ⁻¹' unitTriangle) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' unitTriangle = Set.Icc 0 (1 - x) := by
        ext y
        simp only [unitTriangle, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      rw [this, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' unitTriangle = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y hy => hx ?_
        have h : 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 := hy
        exact ⟨h.1, by linarith [h.2.1, h.2.2]⟩
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.2 hx.2

/-- The linear map that sends `(1, 0)` to `u` and `(0, 1)` to `v`. -/
def frame (u v : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v

/-- Its determinant is `[u, v]`. -/
theorem det_frame (u v : ℝ × ℝ) : LinearMap.det (frame u v) = br u v := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, frame, br]

/-- A triangle is a moved image of the unit triangle. -/
theorem hull_eq (P Q R : ℝ × ℝ) :
    convexHull ℝ {P, Q, R} = (fun x => P + x) '' (frame (Q - P) (R - P) '' unitTriangle) := by
  have hc : Convex ℝ unitTriangle := by
    rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ ⟨c, d⟩ ⟨h4, h5, h6⟩ s t hs ht hst
    simp only at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    · positivity
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left h3 hs, mul_le_mul_of_nonneg_left h6 ht]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((hc.linear_image _).translate P)
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, ⟨0, by simp [unitTriangle], by simp⟩, by simp⟩
    · exact ⟨x - P, ⟨(1, 0), by simp [unitTriangle], by simp [frame]⟩, by simp⟩
    · exact ⟨x - P, ⟨(0, 1), by simp [unitTriangle], by simp [frame]⟩, by simp⟩
  · rintro _ ⟨_, ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    simp only at h1 h2 h3
    have h := (convex_convexHull ℝ ({P, Q, R} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![1 - a - b, a, b]) (z := ![P, Q, R])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    convert h using 1
    simp only [Fin.sum_univ_three, frame]
    ext <;> simp <;> ring

/-- The sum for a walk round a triangle is twice its area, up to the sign. -/
theorem area (P Q R : ℝ × ℝ) :
    volume (convexHull ℝ {P, Q, R}) = ENNReal.ofReal (|walk P Q R| / 2) := by
  have h : br (Q - P) (R - P) = walk P Q R := by
    simp only [br, walk, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hull_eq, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    volume_unitTriangle, det_frame, h, ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

/-- Drill `lin.exterior.determinant/walk-round`. The sum is `11`, and it is again `11` when all six
coordinates are made larger by `10`. The three numbers are `-2`, `16` and `-3`. For any three points the sum
does not change under a shift, and it is twice the area of the triangle, up to the sign; here the area is
`11 / 2`. -/
theorem walk_round :
    walk (1, 1) (4, 2) (2, 5) = 11 ∧
    walk (1 + 10, 1 + 10) (4 + 10, 2 + 10) (2 + 10, 5 + 10) = 11 ∧
    (br (1, 1) (4, 2) = -2 ∧ br (4, 2) (2, 5) = 16 ∧ br (2, 5) (1, 1) = -3) ∧
    (∀ P Q R c : ℝ × ℝ, walk (P + c) (Q + c) (R + c) = walk P Q R) ∧
    (∀ P Q R : ℝ × ℝ, volume (convexHull ℝ {P, Q, R}) = ENNReal.ofReal (|walk P Q R| / 2)) ∧
    volume (convexHull ℝ {((1, 1) : ℝ × ℝ), (4, 2), (2, 5)}) = ENNReal.ofReal (11 / 2) := by
  have h : walk (1, 1) (4, 2) (2, 5) = 11 := by norm_num [walk, br]
  refine ⟨h, by norm_num [walk, br], ⟨?_, ?_, ?_⟩, fun P Q R c => ?_, area, ?_⟩
  · norm_num [br]
  · norm_num [br]
  · norm_num [br]
  · simp only [walk, br, Prod.fst_add, Prod.snd_add]
    ring
  · rw [area, h]
    norm_num

/-- The monomial of the product that takes from each column `j` the entry in row `r j`. -/
noncomputable def cells {n : ℕ} (r : Fin n → Fin n) : Fin n × Fin n →₀ ℕ :=
  ∑ j, Finsupp.single (r j, j) 1

/-- The coefficient of that product in the determinant, as a polynomial in the entries. -/
noncomputable def coeffInDet {n : ℕ} (r : Fin n → Fin n) : ℤ :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det.coeff (cells r)

/-- `cells r` is the monomial of the product. -/
theorem prod_entries {n : ℕ} (r : Fin n → Fin n) :
    ∏ j, Matrix.mvPolynomialX (Fin n) (Fin n) ℤ (r j) j = MvPolynomial.monomial (cells r) 1 := by
  simp only [Matrix.mvPolynomialX_apply, MvPolynomial.X, cells]
  rw [MvPolynomial.monomial_sum_one]

/-- Different choices of rows give different products. -/
theorem cells_injective {n : ℕ} : Function.Injective (cells (n := n)) := by
  intro r s h
  funext j
  by_contra hne
  have h1 := DFunLike.congr_fun h (r j, j)
  have a : cells r (r j, j) = 1 := by
    rw [cells, sum_apply, Finset.sum_eq_single j] <;>
      simp +contextual
  have b : cells s (r j, j) = 0 := by
    rw [cells, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, ite_eq_right]
    rintro h
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h
    exact hne h2
  omega

/-- The coefficient, as a sum over the permutations. -/
theorem coeffInDet_eq {n : ℕ} (r : Fin n → Fin n) :
    coeffInDet r = ∑ σ : Equiv.Perm (Fin n), if ⇑σ = r then (Equiv.Perm.sign σ : ℤ) else 0 := by
  rw [coeffInDet, Matrix.det_apply', MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_entries, ← map_intCast (MvPolynomial.C (R := ℤ) (σ := Fin n × Fin n)),
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  simp [cells_injective.eq_iff, eq_comm]

/-- The rows are those of a permutation: the coefficient is its sign. -/
theorem coeffInDet_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    coeffInDet σ = Equiv.Perm.sign σ := by
  rw [coeffInDet_eq, Finset.sum_eq_single σ] <;> simp +contextual

/-- A row occurs twice: the coefficient is `0`. -/
theorem coeffInDet_zero {n : ℕ} (r : Fin n → Fin n) (h : ¬ Function.Injective r) :
    coeffInDet r = 0 := by
  rw [coeffInDet_eq]
  refine Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
  rintro rfl
  exact h σ.injective

/-- Drill `lin.exterior.determinant/which-are-terms`. The first and the third product occur in the
determinant, the second and the fourth do not. The four products take from the columns `1, 2, 3, 4` the
entries in the rows `2, 1, 3, 4`, then `1, 2, 3, 1`, then `4, 3, 2, 1`, then `2, 4, 2, 3`. For every size, a
product of one entry from each column has the sign of the permutation as its coefficient if the rows are
those of a permutation, and `0` if a row occurs twice. -/
theorem which_are_terms :
    (coeffInDet ![1, 0, 2, 3] ≠ 0 ∧ coeffInDet ![0, 1, 2, 0] = 0 ∧
      coeffInDet ![3, 2, 1, 0] ≠ 0 ∧ coeffInDet ![1, 3, 1, 2] = 0) ∧
    (let a := Matrix.mvPolynomialX (Fin 4) (Fin 4) ℤ;
      a 1 0 * a 0 1 * a 2 2 * a 3 3 = MvPolynomial.monomial (cells ![1, 0, 2, 3]) 1 ∧
      a 0 0 * a 1 1 * a 2 2 * a 0 3 = MvPolynomial.monomial (cells ![0, 1, 2, 0]) 1 ∧
      a 3 0 * a 2 1 * a 1 2 * a 0 3 = MvPolynomial.monomial (cells ![3, 2, 1, 0]) 1 ∧
      a 1 0 * a 3 1 * a 1 2 * a 2 3 = MvPolynomial.monomial (cells ![1, 3, 1, 2]) 1) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), coeffInDet σ = Equiv.Perm.sign σ) ∧
    ∀ (n : ℕ) (r : Fin n → Fin n), ¬ Function.Injective r → coeffInDet r = 0 := by
  have h1 : (![1, 0, 2, 3] : Fin 4 → Fin 4) = Equiv.swap (0 : Fin 4) 1 := by decide
  have h3 : (![3, 2, 1, 0] : Fin 4 → Fin 4) = (Fin.revPerm : Equiv.Perm (Fin 4)) := by decide
  refine ⟨⟨?_, coeffInDet_zero _ (by decide), ?_, coeffInDet_zero _ (by decide)⟩, ?_,
    fun n => coeffInDet_perm, fun n => coeffInDet_zero⟩
  · rw [h1, coeffInDet_perm]
    exact Units.ne_zero _
  · rw [h3, coeffInDet_perm]
    exact Units.ne_zero _
  · simp only [← prod_entries, Fin.prod_univ_four]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The `n` by `n` matrix with `1` on the diagonal from the top right to the bottom left corner, and `0`
everywhere else. -/
def other (K : Type*) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = Fin.rev j then 1 else 0

/-- Drill `lin.exterior.determinant/other-diagonal`, over any commutative ring. The determinants are `-1`,
`-1` and `1`. For every size, a term whose rows are not in the reversed order is `0`, and the determinant is
the sign of the reversal. For `2` and `3` things the reversal is one exchange, of the first and the last;
for `4` it is a product of two exchanges and not a single one. -/
theorem other_diagonal (K : Type*) [CommRing K] :
    (other K 2).det = -1 ∧ (other K 3).det = -1 ∧ (other K 4).det = 1 ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), σ ≠ Fin.revPerm → ∏ j, other K n (σ j) j = 0) ∧
    (∀ n : ℕ, (other K n).det = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K)) ∧
    (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 ∧
    (Fin.revPerm : Equiv.Perm (Fin 3)) = Equiv.swap 0 2 ∧
    (Fin.revPerm : Equiv.Perm (Fin 4)) = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
    ¬ (Fin.revPerm : Equiv.Perm (Fin 4)).IsSwap := by
  have z : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), σ ≠ Fin.revPerm →
      ∏ j, other K n (σ j) j = 0 := by
    intro n σ h
    obtain ⟨j, hj⟩ : ∃ j, σ j ≠ Fin.rev j := by
      by_contra hc
      push Not at hc
      exact h (Equiv.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have d : ∀ n : ℕ, (other K n).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) := by
    intro n
    rw [Matrix.det_apply', Finset.sum_eq_single Fin.revPerm]
    · simp [other]
    · intro σ _ h
      rw [z n σ h, mul_zero]
    · simp
  have s2 : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 2)) = -1 := by decide
  have s3 : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 3)) = -1 := by decide
  have s4 : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 4)) = 1 := by decide
  refine ⟨by simp [d, s2], by simp [d, s3], by simp [d, s4], z, d, by decide, by decide,
    by decide, fun h => ?_⟩
  have := h.sign_eq
  rw [s4] at this
  exact absurd this (by decide)

/-! ### Change and compare -/

/-- Drill `lin.exterior.determinant/after-changes`. If a real `3` by `3` matrix has the determinant `5`,
then `2A` has the determinant `40`, the matrix with the first two columns exchanged has `-5`, and `A²` has
`25`. There is such a matrix. The rules behind this hold for all real `3` by `3` matrices. -/
theorem after_changes :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.det = 5 →
      ((2 : ℝ) • A).det = 40 ∧ (A.submatrix id (Equiv.swap 0 1)).det = -5 ∧ (A ^ 2).det = 25) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det = 5) ∧
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ c : ℝ, (c • A).det = c ^ 3 * A.det) ∧
      (A.submatrix id (Equiv.swap 0 1)).det = -A.det ∧ (A * A).det = A.det * A.det := by
  have g : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ c : ℝ, (c • A).det = c ^ 3 * A.det) ∧
      (A.submatrix id (Equiv.swap 0 1)).det = -A.det ∧ (A * A).det = A.det * A.det := by
    refine fun A => ⟨fun c => by simp, ?_, Matrix.det_mul A A⟩
    rw [Matrix.det_permute']
    simp
  refine ⟨fun A h => ?_, ⟨Matrix.diagonal ![5, 1, 1], ?_⟩, g⟩
  · obtain ⟨h1, h2, h3⟩ := g A
    rw [h1, h2, pow_two, h3, h]
    norm_num
  · simp [Matrix.det_diagonal, Fin.prod_univ_three]

/-- The determinant of the matrix of the drill `one-unknown-entry`. -/
def d (x : ℝ) : ℝ := !![x, 1, 2; 3, 1, 0; 1, 0, 1].det

/-- Drill `lin.exterior.determinant/one-unknown-entry`. `d x = 0` exactly for `x = 5`, and `d 7 = 2`. The
three terms with the sign `+` are `x · 1 · 1`, `1 · 0 · 1` and `2 · 3 · 0`, and those with the sign `-` are
`1 · 3 · 1`, `2 · 1 · 1` and `x · 0 · 0`. So `d x = x - 5`. For square matrices of every size over a
commutative ring, the determinant as a function of one entry has the form `p x + q`. -/
theorem one_unknown_entry :
    (∀ x, d x = 0 ↔ x = 5) ∧ d 7 = 2 ∧
    (∀ x, d x = x * 1 * 1 + 1 * 0 * 1 + 2 * 3 * 0 - 1 * 3 * 1 - 2 * 1 * 1 - x * 0 * 0) ∧
    (∀ x, d x = x - 5) ∧
    ∀ (K : Type*) [CommRing K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n),
      ∃ p q : K, ∀ x, (A.updateRow i (Function.update (A i) j x)).det = p * x + q := by
  have h (x : ℝ) : d x = x - 5 := by
    simp [d, Matrix.det_fin_three]
    ring
  refine ⟨fun x => ?_, ?_, fun x => ?_, h, fun K _ n A i j => ?_⟩
  · rw [h, sub_eq_zero]
  · rw [h]
    norm_num
  · rw [h]
    ring
  · refine ⟨(A.updateRow i (Pi.single j 1)).det,
      (A.updateRow i (Function.update (A i) j 0)).det, fun x => ?_⟩
    have e : Function.update (A i) j x = x • Pi.single j 1 + Function.update (A i) j 0 := by
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [e, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, mul_comm]

/-- All entries of the matrix are `0` or `1`. -/
def ZeroOne (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

/-- A product of three numbers `0` or `1` is `0`, or all three are `1`. -/
theorem three {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    a * b * c = 0 ∨ (a = 1 ∧ b = 1 ∧ c = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- If the three products with the sign `+` are `1`, all entries are `1`. -/
theorem all_one {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ZeroOne A)
    (h1 : A 0 0 * A 1 1 * A 2 2 = 1) (h2 : A 0 1 * A 1 2 * A 2 0 = 1)
    (h3 : A 0 2 * A 1 0 * A 2 1 = 1) : (∀ i j, A i j = 1) ∧ A.det = 0 := by
  have g1 := (three (h 0 0) (h 1 1) (h 2 2)).resolve_left (by rw [h1]; exact one_ne_zero)
  have g2 := (three (h 0 1) (h 1 2) (h 2 0)).resolve_left (by rw [h2]; exact one_ne_zero)
  have g3 := (three (h 0 2) (h 1 0) (h 2 1)).resolve_left (by rw [h3]; exact one_ne_zero)
  have ho : ∀ i j, A i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g1, g2, g3]
  refine ⟨ho, ?_⟩
  rw [Matrix.det_fin_three]
  simp [ho]

/-- The determinant is at most `2`. -/
theorem det_le_two {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ZeroOne A) : A.det ≤ 2 := by
  have p (a b c : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
      a * b * c = 0 ∨ a * b * c = 1 := by
    rcases three ha hb hc with h | ⟨rfl, rfl, rfl⟩
    · exact Or.inl h
    · right; norm_num
  have n1 := p _ _ _ (h 0 0) (h 1 2) (h 2 1)
  have n2 := p _ _ _ (h 0 1) (h 1 0) (h 2 2)
  have n3 := p _ _ _ (h 0 2) (h 1 1) (h 2 0)
  have m1 : 0 ≤ A 0 0 * A 1 2 * A 2 1 := by rcases n1 with h | h <;> rw [h]; exact zero_le_one
  have m2 : 0 ≤ A 0 1 * A 1 0 * A 2 2 := by rcases n2 with h | h <;> rw [h]; exact zero_le_one
  have m3 : 0 ≤ A 0 2 * A 1 1 * A 2 0 := by rcases n3 with h | h <;> rw [h]; exact zero_le_one
  have hd := Matrix.det_fin_three A
  rcases p _ _ _ (h 0 0) (h 1 1) (h 2 2) with h1 | h1 <;>
    rcases p _ _ _ (h 0 1) (h 1 2) (h 2 0) with h2 | h2 <;>
    rcases p _ _ _ (h 0 2) (h 1 0) (h 2 1) with h3 | h3
  on_goal 8 => rw [(all_one h h1 h2 h3).2]; norm_num
  all_goals linarith

/-- The matrix of the explanation of `zeros-and-ones`. -/
def best : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1; 1, 0, 1]

/-- Drill `lin.exterior.determinant/zeros-and-ones`. Among the determinants of the `3` by `3` matrices with
entries `0` and `1` the smallest is `-2` and the largest is `2`. Three of the six terms have the sign `+`.
If these three products are `1`, all entries are `1`, and the determinant is `0`. The matrix `best` has the
determinant `2`, and with the first two columns exchanged `-2`. -/
theorem zeros_and_ones :
    IsLeast {t : ℝ | ∃ A, ZeroOne A ∧ A.det = t} (-2) ∧
    IsGreatest {t : ℝ | ∃ A, ZeroOne A ∧ A.det = t} 2 ∧
    (Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = 1).card = 3) ∧
    (∀ A, ZeroOne A → A 0 0 * A 1 1 * A 2 2 = 1 → A 0 1 * A 1 2 * A 2 0 = 1 →
      A 0 2 * A 1 0 * A 2 1 = 1 → (∀ i j, A i j = 1) ∧ A.det = 0) ∧
    ZeroOne best ∧ best.det = 2 ∧ (best.submatrix id (Equiv.swap 0 1)).det = -2 := by
  have sw (A : Matrix (Fin 3) (Fin 3) ℝ) :
      (A.submatrix id (Equiv.swap 0 1)).det = -A.det := by
    rw [Matrix.det_permute']
    simp
  have hb : ZeroOne best := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [best]
  have hd : best.det = 2 := by
    simp [best, Matrix.det_fin_three]
    norm_num
  have hs : (best.submatrix id (Equiv.swap 0 1)).det = -2 := by rw [sw, hd]
  refine ⟨⟨⟨_, fun i j => hb _ _, hs⟩, ?_⟩, ⟨⟨best, hb, hd⟩, ?_⟩, by decide,
    fun A h => all_one h, hb, hd, hs⟩
  · rintro _ ⟨A, hA, rfl⟩
    have := det_le_two (A := A.submatrix id (Equiv.swap 0 1)) fun i j => hA _ _
    rw [sw] at this
    linarith
  · rintro _ ⟨A, hA, rfl⟩
    exact det_le_two hA

/-! ### Which rules hold -/

/-- Drill `lin.exterior.determinant/which-rules-hold`. For all real `2` by `2` matrices the first and the
third rule hold, the second and the fourth do not. The reasons: `det (A B) = det A · det B`,
`det (Aᵀ A) = (det A)²` and `det (-A) = det A`; for `A = B = I` the second rule would say `4 = 2`, and for
`A = I` the fourth `1 = -1`. -/
theorem which_rules_hold :
    ((∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).det = (B * A).det) ∧
      (¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A + B).det = A.det + B.det) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ (Aᵀ * A).det) ∧
      ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (-A).det = -A.det) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).det = A.det * B.det) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, (Aᵀ * A).det = A.det ^ 2) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, (-A).det = A.det) ∧
    (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ).det = 4 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).det + (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 2 := by
  have sq (A : Matrix (Fin 2) (Fin 2) ℝ) : (Aᵀ * A).det = A.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
  have ng (A : Matrix (Fin 2) (Fin 2) ℝ) : (-A).det = A.det := by simp [Matrix.det_neg]
  have h4 : (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by
    simp [Matrix.det_fin_two]
    norm_num
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).det + (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 2 := by
    rw [Matrix.det_one]
    norm_num
  refine ⟨⟨Matrix.det_mul_comm, fun h => ?_, fun A => ?_, fun h => ?_⟩, Matrix.det_mul, sq, ng,
    h4, h2⟩
  · have := h 1 1
    rw [h4, h2] at this
    norm_num at this
  · rw [sq]
    exact sq_nonneg _
  · have := h 1
    rw [ng, Matrix.det_one] at this
    norm_num at this

/-- Drill `lin.exterior.determinant/rows-that-cancel`. Yes: if the entries of each row add up to `0`, the
determinant is `0`. Adding the first two columns to the third never changes the determinant, and here the
third column becomes `0`. -/
theorem rows_that_cancel :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i, ∑ j, A i j = 0) → A.det = 0) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (A.updateCol 2 fun i => A i 2 + A i 0 + A i 1).det = A.det) ∧
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i, ∑ j, A i j = 0) →
      ∀ i, (A.updateCol 2 fun i => A i 2 + A i 0 + A i 1) i 2 = 0 := by
  have h1 (A : Matrix (Fin 3) (Fin 3) ℝ) :
      (A.updateCol 2 fun i => A i 2 + A i 0 + A i 1).det = A.det := by
    simp [Matrix.det_fin_three]
    ring
  have h2 (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i, ∑ j, A i j = 0) (i : Fin 3) :
      (A.updateCol 2 fun i => A i 2 + A i 0 + A i 1) i 2 = 0 := by
    have := h i
    rw [Fin.sum_univ_three] at this
    rw [Matrix.updateCol_self]
    linarith
  exact ⟨fun A h => by rw [← h1, Matrix.det_eq_zero_of_column_eq_zero 2 (h2 A h)], h1, h2⟩

/-- The matrix `A` of the drill `without-signs`. -/
def A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- The matrix `B` of the drill `without-signs`. -/
def B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- Drill `lin.exterior.determinant/without-signs`. The permanents of `A`, `B` and `AB` are `1`, `1` and
`3`. The permanent of a `2` by `2` matrix is `ad + bc`. The product `AB` has the rows `2, 1` and `1, 1`, and
the three determinants are `1`. The rule for products holds for the determinant and not for the
permanent. -/
theorem without_signs :
    (A₁.permanent = 1 ∧ B₁.permanent = 1 ∧ (A₁ * B₁).permanent = 3) ∧
    (∀ a b c d : ℝ, !![a, b; c, d].permanent = a * d + b * c) ∧
    A₁ * B₁ = !![2, 1; 1, 1] ∧ (A₁.det = 1 ∧ B₁.det = 1 ∧ (A₁ * B₁).det = 1) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).det = A.det * B.det) ∧
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).permanent = A.permanent * B.permanent := by
  have per (a b c d : ℝ) : !![a, b; c, d].permanent = a * d + b * c := by
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [Matrix.permanent, hu, Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two]
    ring
  have hab : A₁ * B₁ = !![2, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  have p1 : A₁.permanent = 1 := by rw [A₁, per]; norm_num
  have p2 : B₁.permanent = 1 := by rw [B₁, per]; norm_num
  have p3 : (A₁ * B₁).permanent = 3 := by rw [hab, per]; norm_num
  refine ⟨⟨p1, p2, p3⟩, per, hab, ⟨?_, ?_, ?_⟩, Matrix.det_mul, fun h => ?_⟩
  · simp [A₁, Matrix.det_fin_two]
  · simp [B₁, Matrix.det_fin_two]
  · rw [hab, Matrix.det_fin_two]
    norm_num
  · have := h A₁ B₁
    rw [p1, p2, p3] at this
    norm_num at this

end Arche.Drills.Items.DeterminantPage
