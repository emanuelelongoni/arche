import Arche.Lessons.ModulesPid.RationalForm

set_option autoImplicit false

/-!
# From a complex change of basis to a real one

The problem `x.lin.canonical.real-similar`.
-/

namespace Arche.Lessons.Next.LinCanonical.RealSimilar

open Polynomial Matrix

section Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial `det (X + z Y)` in the variable `z`. -/
noncomputable def family {R : Type*} [CommRing R] (X Y : Matrix ι ι R) : R[X] :=
  (X.map C + (Polynomial.X : R[X]) • Y.map C).det

/-- The value of the polynomial at `r`, in any larger ring, is the determinant of `X + r Y`. -/
lemma family_eval₂ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (X Y : Matrix ι ι R)
    (r : S) : (family X Y).eval₂ φ r = (X.map φ + r • Y.map φ).det := by
  rw [family, ← coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp
  exact mul_comm _ _

lemma family_eval {R : Type*} [CommRing R] (X Y : Matrix ι ι R) (r : R) :
    (family X Y).eval r = (X + r • Y).det := by
  exact family_eval₂ (RingHom.id R) X Y r

/-- The complex matrix with the real part `X` and the imaginary part `Y`. -/
noncomputable def join (X Y : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  X.map Complex.ofRealHom + Complex.I • Y.map Complex.ofRealHom

omit [Fintype ι] [DecidableEq ι] in
/-- Every complex matrix is `X + iY` with real matrices `X` and `Y`. -/
lemma exists_join (P : Matrix ι ι ℂ) : ∃ X Y, P = join X Y :=
  ⟨P.map Complex.re, P.map Complex.im, by
    ext i j
    simp [join, mul_comm Complex.I, Complex.re_add_im]⟩

omit [DecidableEq ι] in
/-- Step 1. Both parts are intertwiners: compare the real and the imaginary parts. -/
theorem parts {A B X Y : Matrix ι ι ℝ}
    (h : A.map Complex.ofRealHom * join X Y = join X Y * B.map Complex.ofRealHom) :
    A * X = X * B ∧ A * Y = Y * B := by
  have e : join (A * X) (A * Y) = join (X * B) (Y * B) := by
    simp only [join, Matrix.map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul] at h ⊢
    exact h
  have re (M N : Matrix ι ι ℝ) (i j : ι) : (join M N i j).re = M i j := by simp [join]
  have im (M N : Matrix ι ι ℝ) (i j : ι) : (join M N i j).im = N i j := by simp [join]
  constructor <;> ext i j
  · rw [← re (A * X) (A * Y), e, re]
  · rw [← im (A * X) (A * Y), e, im]

/-- Step 2. The polynomial `det (X + z Y)` is not zero, because its value at `i` is `det P`. It has
only finitely many roots, so some real number is not a root. -/
theorem real_member {X Y : Matrix ι ι ℝ} (h : IsUnit (join X Y)) :
    (family X Y).eval₂ Complex.ofRealHom Complex.I ≠ 0 ∧ family X Y ≠ 0 ∧
      {r : ℝ | ¬ IsUnit (X + r • Y)}.Finite ∧ ∃ r : ℝ, IsUnit (X + r • Y) := by
  have h1 : (family X Y).eval₂ Complex.ofRealHom Complex.I ≠ 0 := by
    rw [family_eval₂]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  have h2 : family X Y ≠ 0 := fun h0 => h1 (by rw [h0, eval₂_zero])
  have h3 : {r : ℝ | ¬ IsUnit (X + r • Y)}.Finite := by
    refine (family X Y).roots.toFinset.finite_toSet.subset fun r hr => ?_
    rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← family_eval] at hr
    simpa [h2] using hr
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨r, hr⟩ := h3.exists_notMem
  exact ⟨r, not_not.mp hr⟩

end Real

section Four

/-- The field with two elements. -/
abbrev K := ZMod 2

/-- The matrix `X` of part (b). -/
def X₀ : Matrix (Fin 3) (Fin 3) K := diagonal ![1, 0, 1]

/-- The matrix `Y` of part (b). -/
def Y₀ : Matrix (Fin 3) (Fin 3) K := diagonal ![0, 1, 1]

/-- The field with four elements consists of `0, 1, ω, ω²`, where `ω² = ω + 1`. -/
theorem four_elements {L : Type*} [Field L] [Algebra K L] (hL : Nat.card L = 4) :
    ∃ ω : L, ω ^ 2 = ω + 1 ∧ ∀ x : L, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
  classical
  have : Finite L := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype L := Fintype.ofFinite L
  have hc : Fintype.card L = 4 := by rw [← Nat.card_eq_fintype_card, hL]
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have two : (2 : L) = 0 := CharP.cast_eq_zero L 2
  obtain ⟨ω, hω⟩ : ∃ ω : L, ω ∉ ({0, 1} : Finset L) := by
    by_contra! h
    have := (Finset.card_le_card (fun x _ => h x : Finset.univ ⊆ ({0, 1} : Finset L))).trans
      Finset.card_le_two
    rw [Finset.card_univ, hc] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  have e : ω ^ 4 = ω := by rw [← hc]; exact FiniteField.pow_card ω
  have h1 : ω * (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination e
  have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hω.1 (sub_ne_zero.mpr hω.2))
  have h3 : ω ^ 2 = ω + 1 := by linear_combination h2 - (ω + 1) * two
  refine ⟨ω, h3, ?_⟩
  have h4 : ({0, 1, ω, ω ^ 2} : Finset L) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hc]
    have a1 : (0 : L) ≠ ω ^ 2 := (pow_ne_zero 2 hω.1).symm
    have a2 : (1 : L) ≠ ω ^ 2 := fun h => hω.1 (by linear_combination -h3 - h)
    have a3 : ω ≠ ω ^ 2 := fun h => one_ne_zero (α := L) (by linear_combination -h - h3)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using a3
    · simpa using ⟨Ne.symm hω.2, a2⟩
    · simpa using ⟨Ne.symm hω.1, a1⟩
  intro x
  have h5 := Finset.mem_univ x
  rw [← h4] at h5
  simpa using h5

/-- Step 3. The matrix with `1, ω, ω²` on the diagonal is `X₀ + ω Y₀`, and in no other way. -/
theorem split {L : Type*} [Field L] [Algebra K L] {ω : L} (hω : ω ^ 2 = ω + 1)
    (X Y : Matrix (Fin 3) (Fin 3) K) :
    diagonal ![1, ω, ω ^ 2] = X.map (algebraMap K L) + ω • Y.map (algebraMap K L) ↔
      X = X₀ ∧ Y = Y₀ := by
  have h0 : ω ≠ 0 := fun h => by simp [h] at hω
  have h1 : ω ≠ 1 := fun h => by simp [h] at hω
  have indep (a b c d : K) (h : algebraMap K L a + ω * algebraMap K L b =
      algebraMap K L c + ω * algebraMap K L d) : a = c ∧ b = d := by
    have hb : b = d := by
      by_contra hn
      have hs : b - d ≠ 0 := sub_ne_zero.mpr hn
      have hs1 : b - d = 1 := by
        revert hs
        generalize b - d = t
        revert t
        decide
      have e : ω = algebraMap K L (c - a) := by
        have h2 := congrArg (algebraMap K L) hs1
        rw [map_sub, map_one] at h2
        rw [map_sub]
        linear_combination h - ω * h2
      have : ∀ t : K, t = 0 ∨ t = 1 := by decide
      rcases this (c - a) with h2 | h2
      · exact h0 (by rw [e, h2, map_zero])
      · exact h1 (by rw [e, h2, map_one])
    refine ⟨(algebraMap K L).injective ?_, hb⟩
    rw [hb] at h
    exact add_right_cancel h
  have base : diagonal ![1, ω, ω ^ 2] = X₀.map (algebraMap K L) + ω • Y₀.map (algebraMap K L) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X₀, Y₀, hω, add_comm]
  constructor
  · intro h
    rw [base] at h
    have key (i j : Fin 3) := indep _ _ _ _ (congrFun (congrFun h i) j)
    exact ⟨ext fun i j => (key i j).1.symm, ext fun i j => (key i j).2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact base

/-- Step 3. The determinant of `x X₀ + y Y₀`. -/
theorem det_family (x y : K) : (x • X₀ + y • Y₀).det = x * y * (x + y) := by
  revert x y
  decide

/-- Step 3. No matrix of the family is invertible. -/
theorem no_member (x y : K) : ¬ IsUnit (x • X₀ + y • Y₀) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_family]
  revert x y
  decide

/-- Step 4. The polynomial `det (X₀ + z Y₀)` is `z (1 + z)`. -/
theorem family_two : family X₀ Y₀ = X * (1 + X) := by
  rw [family, Matrix.det_fin_three]
  simp [X₀, Y₀]

end Four

/-- x.lin.canonical.real-similar.solution, part (a). -/
theorem partA {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (P : Matrix ι ι ℂ)
    (hP : IsUnit P) (h : A.map Complex.ofRealHom * P = P * B.map Complex.ofRealHom)
    (X Y : Matrix ι ι ℝ) (hXY : P = join X Y) :
    (∀ r : ℝ, A * (X + r • Y) = (X + r • Y) * B) ∧ ∃ r : ℝ, IsUnit (X + r • Y) := by
  subst hXY
  obtain ⟨h1, h2⟩ := parts h
  refine ⟨fun r => ?_, (real_member hP).2.2.2⟩
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]

/-- x.lin.canonical.real-similar.solution, part (b). -/
theorem partB {L : Type*} [Field L] [Algebra K L] {ω : L} (hω : ω ^ 2 = ω + 1) :
    let P : Matrix (Fin 3) (Fin 3) L := diagonal ![1, ω, ω ^ 2]
    IsUnit P ∧ 1 * P = P * 1 ∧
    (∃ X Y : Matrix (Fin 3) (Fin 3) K, P = X.map (algebraMap K L) + ω • Y.map (algebraMap K L)) ∧
    ∀ X Y : Matrix (Fin 3) (Fin 3) K, P = X.map (algebraMap K L) + ω • Y.map (algebraMap K L) →
      ∀ x y : K, ¬ IsUnit (x • X + y • Y) := by
  have h0 : ω ≠ 0 := fun h => by simp [h] at hω
  refine ⟨?_, by rw [one_mul, mul_one], ⟨X₀, Y₀, (split hω _ _).mpr ⟨rfl, rfl⟩⟩, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_diagonal, Fin.prod_univ_three]
    simp [h0]
  · intro X Y h
    obtain ⟨rfl, rfl⟩ := (split hω X Y).mp h
    exact no_member

/-- x.lin.canonical.real-similar.solution, part (c). -/
theorem partC :
    -- the polynomial of the example is not zero, but it vanishes at both elements of the field
    (family X₀ Y₀ = X * (1 + X) ∧ family X₀ Y₀ ≠ 0 ∧ ∀ r : K, (family X₀ Y₀).eval r = 0) ∧
    -- over every finite field a nonzero polynomial can vanish everywhere
    (∀ (F : Type*) [Field F] [Finite F], ∃ f : F[X], f ≠ 0 ∧ ∀ r, f.eval r = 0) ∧
    -- similarity over a larger field implies similarity over the smaller one
    (∀ (F L : Type*) [Field F] [Field L] [Algebra F L] (ι : Type*) [Fintype ι] [DecidableEq ι]
      (A B : Matrix ι ι F),
      (∃ P : Matrix ι ι L, IsUnit P ∧
        A.map (algebraMap F L) * P = P * B.map (algebraMap F L)) →
      ∃ Q : Matrix ι ι F, IsUnit Q ∧ A * Q = Q * B) ∧
    -- in the example the unit matrix is similar to itself
    ∃ Q : Matrix (Fin 3) (Fin 3) K, IsUnit Q ∧ 1 * Q = Q * 1 := by
  refine ⟨⟨family_two, ?_, fun r => ?_⟩, fun F _ _ => ?_, ?_, 1, isUnit_one, rfl⟩
  · rw [family_two]
    refine mul_ne_zero X_ne_zero ?_
    rw [add_comm, ← C_1]
    exact X_add_C_ne_zero 1
  · rw [family_two, eval_mul, eval_add, eval_X, eval_one]
    revert r
    decide
  · have := Fintype.ofFinite F
    refine ⟨X ^ Fintype.card F - X, X_pow_sub_X_ne_zero Fintype.one_lt_card,
      fun r => ?_⟩
    rw [eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
  · rintro F L _ _ _ ι _ _ A B ⟨P, hP, h⟩
    have hd := (Matrix.isUnit_iff_isUnit_det P).mp hP
    obtain ⟨Q, R, h1, h2, h3⟩ := Arche.Lessons.ModulesPid.RationalForm.descent
      (algebraMap F L) (A := A) (B := B)
      ⟨P, P⁻¹, Matrix.mul_nonsing_inv P hd, Matrix.nonsing_inv_mul P hd, h⟩
    exact ⟨Q, ⟨⟨Q, R, h1, h2⟩, rfl⟩, h3⟩

/-- x.lin.canonical.real-similar.solution, all three parts. The field `L` with four elements and
its element `ω` are arbitrary; `four_elements` gives such an `ω`. -/
theorem solution :
    -- (a)
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P →
      A.map Complex.ofRealHom * P = P * B.map Complex.ofRealHom →
      ∀ X Y : Matrix (Fin n) (Fin n) ℝ, P = join X Y →
        (∀ r : ℝ, A * (X + r • Y) = (X + r • Y) * B) ∧ ∃ r : ℝ, IsUnit (X + r • Y)) ∧
    -- (b)
    (∀ (L : Type*) [Field L] [Algebra K L], Nat.card L = 4 →
      ∃ ω : L, ω ^ 2 = ω + 1 ∧ (∀ x : L, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω ^ 2) ∧
        IsUnit (diagonal ![1, ω, ω ^ 2]) ∧
        diagonal ![1, ω, ω ^ 2] = X₀.map (algebraMap K L) + ω • Y₀.map (algebraMap K L) ∧
        ∀ X Y : Matrix (Fin 3) (Fin 3) K,
          diagonal ![1, ω, ω ^ 2] = X.map (algebraMap K L) + ω • Y.map (algebraMap K L) →
          ∀ x y : K, ¬ IsUnit (x • X + y • Y)) ∧
    -- (c), the step that fails
    (family X₀ Y₀ ≠ 0 ∧ ∀ r : K, (family X₀ Y₀).eval r = 0) ∧
    -- (c), the theorem holds over every field
    (∀ (F L : Type*) [Field F] [Field L] [Algebra F L] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
      (∃ P : Matrix (Fin n) (Fin n) L, IsUnit P ∧
        A.map (algebraMap F L) * P = P * B.map (algebraMap F L)) →
      ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ A * Q = Q * B) := by
  refine ⟨fun n A B P hP h X Y e => partA A B P hP h X Y e, fun L _ _ hL => ?_, partC.{0, 0, 0, 0}.1.2,
    fun F L _ _ _ n A B h => partC.{0}.2.2.1 F L (Fin n) A B h⟩
  obtain ⟨ω, h, all⟩ := four_elements hL
  exact ⟨ω, h, all, (partB h).1, (split h _ _).mpr ⟨rfl, rfl⟩, (partB h).2.2.2⟩

end Arche.Lessons.Next.LinCanonical.RealSimilar
