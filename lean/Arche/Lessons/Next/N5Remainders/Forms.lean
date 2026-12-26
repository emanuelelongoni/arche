import Arche.Lessons.Modular.PowerSums

/-! A form of degree `n` in `n` variables without a zero, from multiplication in a field. -/

namespace Arche.Lessons.Next.N5Remainders.Forms
open Finset MvPolynomial Module

section General
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- `ν(x)`, the determinant of `y ↦ (x_1 e_1 + ⋯ + x_n e_n) y`. -/
noncomputable def nu (e : Basis (Fin n) K L) (x : Fin n → K) : K :=
  LinearMap.det (LinearMap.mulLeft K (∑ i, x i • e i))

/-- The matrix `X_1 M_1 + ⋯ + X_n M_n`, where `M_i` is the matrix of `y ↦ e_i y`. -/
noncomputable def matrixForm (e : Basis (Fin n) K L) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
  Matrix.of fun r c => ∑ i, C (LinearMap.toMatrix e e (LinearMap.mulLeft K (e i)) r c) * X i

/-- Step 1: `ν(x) = det(x_1 M_1 + ⋯ + x_n M_n)`. -/
lemma eval_form (e : Basis (Fin n) K L) (x : Fin n → K) :
    eval x (matrixForm e).det = nu e x := by
  rw [RingHom.map_det, nu, ← LinearMap.det_toMatrix e]
  congr 1
  ext r c
  simp [matrixForm, LinearMap.toMatrix_apply, sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Step 1: each monomial is a product of `n` entries, and the entries have degree `1`. -/
lemma form_homogeneous (e : Basis (Fin n) K L) : (matrixForm e).det.IsHomogeneous n := by
  have entry (r c : Fin n) : (matrixForm e r c).IsHomogeneous 1 := by
    rw [matrixForm, Matrix.of_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp : (∏ i, matrixForm e (σ i) i).IsHomogeneous n := by
    simpa using IsHomogeneous.prod univ (fun i => matrixForm e (σ i) i) (fun _ => 1)
      fun i _ => entry _ _
  have hs : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) K) =
      C ((Equiv.Perm.sign σ : ℤ) : K) := (map_intCast (C : K →+* MvPolynomial (Fin n) K) _).symm
  rw [hs]
  have h := (isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ) : K)).mul hp
  rwa [zero_add] at h

/-- Step 2: multiplication by `a⁻¹` undoes multiplication by `a`. -/
lemma nu_ne_zero (e : Basis (Fin n) K L) {x : Fin n → K} (hx : x ≠ 0) : nu e x ≠ 0 := by
  have ha : ∑ i, x i • e i ≠ 0 := fun h =>
    hx (funext (Fintype.linearIndependent_iff.mp e.linearIndependent x h))
  intro h0
  have hc : LinearMap.mulLeft K (∑ i, x i • e i)⁻¹ ∘ₗ LinearMap.mulLeft K (∑ i, x i • e i)
      = LinearMap.id := by
    ext y
    simp [inv_mul_cancel_left₀ ha]
  have := congrArg LinearMap.det hc
  rw [LinearMap.det_comp, LinearMap.det_id] at this
  change _ * nu e x = 1 at this
  rw [h0, mul_zero] at this
  exact zero_ne_one this

end General

/-- Certifies `nt.remainders.norm-form.proof`. The basis with `n` elements says that `L` has the
degree `n` over `K`. -/
theorem normForm.{u, v} :
    (∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {n : ℕ}
      (e : Basis (Fin n) K L),
      (∃ P : MvPolynomial (Fin n) K, P.IsHomogeneous n ∧ ∀ x, eval x P = nu e x) ∧
      ∀ x, nu e x = 0 → x = 0) ∧
    ∀ (K : Type u) [Field K] [Finite K] (n : ℕ), 1 ≤ n →
      ∃ P : MvPolynomial (Fin n) K, P.IsHomogeneous n ∧ P.totalDegree = n ∧
        ∀ x, eval x P = 0 ↔ x = 0 := by
  have ab {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {n : ℕ}
      (e : Basis (Fin n) K L) := And.intro (form_homogeneous e) (eval_form e)
  refine ⟨fun e => ⟨⟨_, ab e⟩, fun x h => by_contra fun hx => nu_ne_zero e hx h⟩, ?_⟩
  -- Step 3
  intro K _ _ n hn
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero n := ⟨by omega⟩
  let e : Basis (Fin n) K (FiniteField.Extension K p n) :=
    finBasisOfFinrankEq K _ (FiniteField.finrank_extension K p n)
  have hz (x : Fin n → K) (hx : x ≠ 0) : eval x (matrixForm e).det ≠ 0 := by
    rw [eval_form]; exact nu_ne_zero e hx
  have h0 : (matrixForm e).det ≠ 0 := by
    intro h
    refine hz (fun _ => 1) (fun h1 => one_ne_zero (congrFun h1 ⟨0, hn⟩)) ?_
    rw [h, map_zero]
  refine ⟨(matrixForm e).det, form_homogeneous e, (form_homogeneous e).totalDegree h0,
    fun x => ⟨fun h => by_contra fun hx => hz x hx h, ?_⟩⟩
  rintro rfl
  rw [eval_form, nu]
  simp only [Pi.zero_apply, zero_smul, sum_const_zero, LinearMap.mulLeft_zero_eq_zero]
  rw [LinearMap.det_zero, finrank_eq_card_basis e, Fintype.card_fin, zero_pow (by omega)]

section Seven
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The polynomial `X ^ 3 - 2` modulo `7`. -/
noncomputable abbrev f : Polynomial (ZMod 7) := Polynomial.X ^ 3 - Polynomial.C 2

lemma f_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
lemma f_degree : f.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C _

lemma cubes : ∀ x : ZMod 7, x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = -1 := by decide

lemma no_root (x : ZMod 7) : ¬ f.IsRoot x := by
  intro h
  have h1 : x ^ 3 - 2 = 0 := by simpa [Polynomial.IsRoot] using h
  rcases cubes x with h | h | h <;> rw [h] at h1 <;> revert h1 <;> decide

lemma f_irreducible : Irreducible f :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [f_degree]; decide) no_root

instance : Fact (Irreducible f) := ⟨f_irreducible⟩

/-- The field `(ℤ/7)[X]/(X ^ 3 - 2)`. -/
abbrev L := AdjoinRoot f
/-- The class of `X`. -/
noncomputable abbrev θ : L := AdjoinRoot.root f

/-- The basis `1, θ, θ ^ 2`. -/
noncomputable def e : Basis (Fin 3) (ZMod 7) L :=
  (AdjoinRoot.powerBasis' f_monic).basis.reindex (finCongr f_degree)

lemma e_apply (i : Fin 3) : e i = θ ^ (i : ℕ) := by
  simp [e, PowerBasis.coe_basis]
  rfl

lemma θ_cube : θ ^ 3 = 2 := by
  have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  have h1 : AdjoinRoot.mk f f = θ ^ 3 - 2 := by
    change AdjoinRoot.mk f (Polynomial.X ^ 3 - Polynomial.C 2) = _
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat]
  rw [h1] at h
  exact sub_eq_zero.mp h

/-- The element `x + y θ + z θ ^ 2`. -/
noncomputable def el (x y z : ZMod 7) : L :=
  algebraMap _ L x + algebraMap _ L y * θ + algebraMap _ L z * θ ^ 2

lemma el_eq (x y z : ZMod 7) : el x y z = ∑ i, ![x, y, z] i • e i := by
  simp [Fin.sum_univ_three, e_apply, Algebra.smul_def, el]

lemma repr_el (x y z : ZMod 7) (i : Fin 3) : e.repr (el x y z) i = ![x, y, z] i := by
  rw [el_eq, e.repr_sum_self]

lemma times_θ (x y z : ZMod 7) : el x y z * θ = el (2 * z) x y := by
  simp only [el, map_mul, map_ofNat]
  linear_combination (algebraMap _ L z) * θ_cube

lemma times_θ_sq (x y z : ZMod 7) : el x y z * θ ^ 2 = el (2 * y) (2 * z) x := by
  rw [pow_two, ← mul_assoc, times_θ, times_θ]

lemma matrix_el (x y z : ZMod 7) :
    LinearMap.toMatrix e e (LinearMap.mulLeft (ZMod 7) (el x y z)) =
      !![x, 2 * z, 2 * y; y, x, 2 * z; z, y, x] := by
  have h (r c : Fin 3) : LinearMap.toMatrix e e (LinearMap.mulLeft (ZMod 7) (el x y z)) r c =
      e.repr (el x y z * θ ^ (c : ℕ)) r := by
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, e_apply]
  ext r c
  rw [h]
  fin_cases c
  · simp only [Fin.zero_eta, pow_zero, mul_one, repr_el]
    fin_cases r <;> rfl
  · simp only [Fin.mk_one, pow_one, times_θ, repr_el]
    fin_cases r <;> rfl
  · simp only [Fin.reduceFinMk, times_θ_sq, repr_el]
    fin_cases r <;> rfl

lemma nu_seven (x y z : ZMod 7) :
    nu e ![x, y, z] = x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z := by
  rw [nu, ← el_eq, ← LinearMap.det_toMatrix e, matrix_el, Matrix.det_fin_three]
  simp
  ring

/-- Certifies `nt.remainders.eg-cubic-form`. -/
theorem cubicForm.{u} :
    ((∀ x : ZMod 7, x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = -1) ∧ (∀ x, ¬ f.IsRoot x) ∧ Irreducible f) ∧
    (finrank (ZMod 7) L = 3 ∧ e 0 = 1 ∧ e 1 = θ ∧ e 2 = θ ^ 2 ∧ θ ^ 3 = 2) ∧
    (∀ x y z : ZMod 7,
      el x y z * θ = el (2 * z) x y ∧ el x y z * θ ^ 2 = el (2 * y) (2 * z) x ∧
      LinearMap.toMatrix e e (LinearMap.mulLeft (ZMod 7) (el x y z)) =
        !![x, 2 * z, 2 * y; y, x, 2 * z; z, y, x] ∧
      nu e ![x, y, z] = x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) ∧
    (∀ x y z : ℤ, x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 ≡ 6 * x * y * z [ZMOD 7] →
      7 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∧
    ∀ (F : Type u) [Field F] [Finite F] (P : MvPolynomial (Fin 4) F), P.IsHomogeneous 3 →
      ∃ x, x ≠ 0 ∧ eval x P = 0 := by
  refine ⟨⟨cubes, no_root, f_irreducible⟩, ⟨?_, ?_, ?_, ?_, θ_cube⟩, fun x y z =>
    ⟨times_θ x y z, times_θ_sq x y z, matrix_el x y z, nu_seven x y z⟩, ?_, ?_⟩
  · simpa using finrank_eq_card_basis e
  · simp [e_apply]
  · simp [e_apply]
  · simp [e_apply]
  · intro x y z h
    have h1 : nu e ![(x : ZMod 7), y, z] = 0 := by
      have h2 := (ZMod.intCast_eq_intCast_iff _ _ 7).mpr h
      push_cast at h2
      rw [nu_seven, h2, sub_self]
    have h3 := (normForm.1 e).2 _ h1
    have d (a : ℤ) (ha : (a : ZMod 7) = 0) : 7 ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha
    exact ⟨d x (congrFun h3 0), d y (congrFun h3 1), d z (congrFun h3 2)⟩
  · intro F _ _ P hP
    have := Fintype.ofFinite F
    have h0 : eval 0 P = 0 := by simpa using hP.eval_smul 0 0
    obtain ⟨x, hx, h⟩ := Arche.Lessons.Modular.PowerSums.chevalley (fun _ : Unit => P)
      (by simpa using Nat.lt_succ_of_le hP.totalDegree_le) (fun _ => h0)
    exact ⟨x, hx, h ()⟩
end Seven

end Arche.Lessons.Next.N5Remainders.Forms
