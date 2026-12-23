import Arche.Lessons.PlaneCurves.Basic
import Arche.Lessons.PlaneCurves.NoParametrisation

/-!
Lines and smooth cubics in the projective plane: the linear form with given coefficients, the line
through two points, and the irreducibility of a smooth cubic form.
-/

namespace Arche.Lessons.PlaneCurves.Lines

open MvPolynomial Basic Matrix

variable {k : Type*} [Field k]

/-- The partial derivatives of `F` have no common zero except `0`. -/
def Smooth (F : Hom k) : Prop := ∀ v : Fin 3 → k, (∀ i, eval v (pderiv i F) = 0) → v = 0

/-- The linear form with the coefficients `a`. -/
noncomputable def lin (a : Fin 3 → k) : Hom k := ∑ i, C (a i) * X i

@[simp] lemma eval_lin (a v : Fin 3 → k) : eval v (lin a) = a ⬝ᵥ v := by
  simp [lin, dotProduct]

lemma lin_homogeneous (a : Fin 3 → k) : (lin a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

@[simp] lemma pderiv_lin (a : Fin 3 → k) (i : Fin 3) : pderiv i (lin a) = C (a i) := by
  simp [lin, pderiv_X, Pi.single_apply]

lemma lin_injective : Function.Injective (lin (k := k)) := by
  intro a b h
  ext i
  exact C_injective _ _ (by rw [← pderiv_lin a i, h, pderiv_lin])

lemma lin_zero : lin (0 : Fin 3 → k) = 0 := by simp [lin]

lemma lin_ne_zero {a : Fin 3 → k} (ha : a ≠ 0) : lin a ≠ 0 := fun h =>
  ha (lin_injective (h.trans lin_zero.symm))

lemma lin_smul (c : k) (a : Fin 3 → k) : lin (c • a) = C c * lin a := by
  simp [lin, Finset.mul_sum, mul_assoc]

lemma eq_C_of_homogeneous {F : Hom k} (h : F.IsHomogeneous 0) : F = C (F.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)

/-- Each form of degree one is `lin a`. -/
lemma exists_lin {L : Hom k} (hL : L.IsHomogeneous 1) : ∃ a, L = lin a := by
  have e := hL.sum_X_mul_pderiv
  rw [one_smul] at e
  refine ⟨fun i => (pderiv i L).coeff 0, ?_⟩
  conv_lhs => rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (pderiv i L).IsHomogeneous 0 := hL.pderiv
  conv_lhs => rw [eq_C_of_homogeneous h, mul_comm]

/-! ### Factors of forms -/

/-- The substitution `x ↦ t x`. -/
noncomputable def scale : Hom k →ₐ[k] Polynomial (Hom k) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

lemma scale_coeff (F : Hom k) (n : ℕ) : (scale F).coeff n = homogeneousComponent n F := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial s c =>
    have h : scale (monomial s c) = Polynomial.C (monomial s c) * Polynomial.X ^ s.degree := by
      rw [scale, (isHomogeneous_monomial c rfl).aeval_C_mul_X]
      congr 2
      exact aeval_X_left_apply _
    rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs <;> simp

/-- A factor of a form is a form. -/
lemma factor_homogeneous {A B : Hom k} {d : ℕ} (h : (A * B).IsHomogeneous d) (h0 : A * B ≠ 0) :
    ∃ a b, a + b = d ∧ A.IsHomogeneous a ∧ B.IsHomogeneous b := by
  have hA := left_ne_zero_of_mul h0
  have hB := right_ne_zero_of_mul h0
  have hs : scale A * scale B = Polynomial.C (A * B) * Polynomial.X ^ d := by
    rw [← map_mul]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    change (scale (A * B)).coeff n = (Polynomial.C (A * B) * Polynomial.X ^ d).coeff n
    rw [scale_coeff, homogeneousComponent_of_mem h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have inj {F : Hom k} (hF : F ≠ 0) : scale F ≠ 0 := by
    intro hc
    apply hF
    rw [← sum_homogeneousComponent F]
    exact Finset.sum_eq_zero fun n _ => by rw [← scale_coeff, hc, Polynomial.coeff_zero]
  have key {F : Hom k} (h : (scale F).natDegree = (scale F).natTrailingDegree) :
      F.IsHomogeneous (scale F).natDegree := by
    have : F = homogeneousComponent (scale F).natDegree F := by
      conv_lhs => rw [← sum_homogeneousComponent F]
      rw [Finset.sum_eq_single (scale F).natDegree]
      · intro n _ hn
        rw [← scale_coeff]
        rcases lt_or_gt_of_ne hn with h1 | h1
        · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (h ▸ h1)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt h1
      · intro hn
        rw [Finset.mem_range, not_lt] at hn
        exact homogeneousComponent_eq_zero _ _ (by omega)
    have h' := homogeneousComponent_isHomogeneous (scale F).natDegree F
    rw [← this] at h'
    exact h'
  have d1 := Polynomial.natDegree_mul (inj hA) (inj hB)
  have d2 := Polynomial.natTrailingDegree_mul (inj hA) (inj hB)
  rw [hs, Polynomial.natDegree_C_mul_X_pow _ _ h0] at d1
  rw [hs, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.natTrailingDegree_monomial h0] at d2
  have l1 := Polynomial.natTrailingDegree_le_natDegree (scale A)
  have l2 := Polynomial.natTrailingDegree_le_natDegree (scale B)
  exact ⟨_, _, d1.symm, key (by omega), key (by omega)⟩

/-! ### A line and a curve have a common point -/

lemma common_zero_aux [IsAlgClosed k] {M : Hom k} {m : ℕ} (hM : M.IsHomogeneous m) (hm : 1 ≤ m)
    (p q : Fin 3 → k) :
    (eval q M = 0) ∨ ∃ t : k, eval (p + t • q) M = 0 := by
  let γ : Fin 3 → Polynomial k := fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X
  have hγ (i) : (γ i).natDegree ≤ 1 := by
    simp only [γ]; compute_degree
  have h := NoParametrisation.coeff_form hM hγ
  have hc : (fun i => (γ i).coeff 1) = q := by ext i; simp [γ]
  rw [hc, mul_one] at h
  by_cases h0 : eval q M = 0
  · exact Or.inl h0
  · right
    rw [← h] at h0
    have hd := Polynomial.le_natDegree_of_ne_zero h0
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (aeval γ M) (by
      intro hz
      have : (aeval γ M).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hz
      omega)
    refine ⟨t, ?_⟩
    have e := MvPolynomial.map_aeval γ (Polynomial.evalRingHom t) M
    simp only [Polynomial.coe_evalRingHom] at e
    rw [Polynomial.IsRoot.def, e] at ht
    rw [← ht, MvPolynomial.eval]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [Polynomial.algebraMap_eq]
    · simp only [γ, coe_eval₂Hom, eval₂_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm (q i)]

/-- A linear form and a form of positive degree have a common zero. -/
lemma common_zero [IsAlgClosed k] {M : Hom k} {m : ℕ} (hM : M.IsHomogeneous m) (hm : 1 ≤ m)
    (a : Fin 3 → k) : ∃ v ≠ 0, a ⬝ᵥ v = 0 ∧ eval v M = 0 := by
  have core (p q : Fin 3 → k) (i j : Fin 3) (hp : a ⬝ᵥ p = 0) (hq : a ⬝ᵥ q = 0) (hj : q j ≠ 0)
      (hi : p i ≠ 0) (hi' : q i = 0) : ∃ v ≠ 0, a ⬝ᵥ v = 0 ∧ eval v M = 0 := by
    have q0 : q ≠ 0 := fun h => hj (by simp [h])
    have pq (t : k) : p + t • q ≠ 0 := fun h => hi (by simpa [hi'] using congrFun h i)
    rcases common_zero_aux hM hm p q with h | ⟨t, h⟩
    · exact ⟨q, q0, hq, h⟩
    · exact ⟨_, pq t, by simp [dotProduct_add, dotProduct_smul, hp, hq], h⟩
  by_cases h0 : a 0 = 0
  · by_cases h1 : a 1 = 0
    · refine core ![1, 0, 0] ![0, 1, 0] 0 1 ?_ ?_ ?_ ?_ ?_ <;>
        simp [dotProduct, Fin.sum_univ_three, h0, h1]
    · refine core ![1, 0, 0] ![0, -a 2, a 1] 0 2 ?_ ?_ ?_ ?_ ?_ <;>
        simp [dotProduct, Fin.sum_univ_three, h0, h1]
      ring
  · refine core ![-a 1, a 0, 0] ![-a 2, 0, a 0] 1 2 ?_ ?_ ?_ ?_ ?_ <;>
      simp [dotProduct, Fin.sum_univ_three, h0] <;> ring

/-! ### Smooth cubics -/

section smooth
variable [IsAlgClosed k] {F : Hom k} (hF : F.IsHomogeneous 3) (hs : Smooth F)
include hF hs

omit [IsAlgClosed k] in
lemma smooth_ne_zero : F ≠ 0 := by
  rintro rfl
  have := hs (fun _ => 1) (by simp)
  exact one_ne_zero (congrFun this 0)

/-- A line is not a part of a smooth cubic: the common points of the line and the rest would be
common zeros of the partial derivatives. -/
lemma line_not_dvd {a : Fin 3 → k} : ¬ lin a ∣ F := by
  rintro ⟨M, hM⟩
  have h0 := smooth_ne_zero hF hs
  obtain ⟨p, q, hpq, h1, h2⟩ := factor_homogeneous (hM ▸ hF) (hM ▸ h0)
  have hl : lin a ≠ 0 := left_ne_zero_of_mul (hM ▸ h0)
  have hp : p = 1 := h1.inj_right (lin_homogeneous a) hl
  obtain ⟨v, hv, hv1, hv2⟩ := common_zero h2 (by omega) a
  refine hv (hs v fun i => ?_)
  rw [hM, Derivation.leibniz]
  simp [hv1, hv2]

/-- A smooth cubic form is irreducible. -/
theorem smooth_irreducible : Irreducible F := by
  have h0 := smooth_ne_zero hF hs
  have unit {A : Hom k} (h : A.IsHomogeneous 0) (hA : A ≠ 0) : IsUnit A := by
    rw [eq_C_of_homogeneous h] at hA ⊢
    exact (isUnit_iff_ne_zero.2 fun hc => hA (by rw [hc, C_0])).map C
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    have := hF.inj_right (hc ▸ isHomogeneous_C _ c) h0
    omega
  · obtain ⟨a, b, hab, hA, hB⟩ := factor_homogeneous (hAB ▸ hF) (hAB ▸ h0)
    have A0 := left_ne_zero_of_mul (hAB ▸ h0)
    have B0 := right_ne_zero_of_mul (hAB ▸ h0)
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    · exact Or.inl (unit hA A0)
    · obtain ⟨v, rfl⟩ := exists_lin hA
      exact absurd (Dvd.intro _ hAB.symm) (line_not_dvd hF hs)
    · obtain rfl : b = 1 := by omega
      obtain ⟨v, rfl⟩ := exists_lin hB
      exact absurd (Dvd.intro_left _ hAB.symm) (line_not_dvd hF hs)
    · obtain rfl : b = 0 := by omega
      exact Or.inr (unit hB B0)

/-- A smooth cubic and a line have no common factor. -/
lemma line_relPrime {a : Fin 3 → k} (ha : a ≠ 0) : IsRelPrime F (lin a) := by
  rw [(smooth_irreducible hF hs).isRelPrime_iff_not_dvd]
  rintro ⟨M, hM⟩
  have h0 := lin_ne_zero ha
  obtain ⟨p, q, hpq, h1, h2⟩ := factor_homogeneous (hM ▸ lin_homogeneous a) (hM ▸ h0)
  have := h1.inj_right hF (smooth_ne_zero hF hs)
  omega

end smooth

/-! ### The line through two points -/

lemma parallel {a n : Fin 3 → k} (hn : n ≠ 0) (h : a ⨯₃ n = 0) : ∃ c : k, a = c • n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  rw [Pi.zero_apply] at hi
  refine ⟨a i / n i, ?_⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [cross_apply] at h0 h1 h2
  ext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | linear_combination h0
    | linear_combination h1
    | linear_combination h2
    | linear_combination -h0
    | linear_combination -h1
    | linear_combination -h2

lemma cross_rep_ne_zero {P Q : Plane k} (h : P ≠ Q) : P.rep ⨯₃ Q.rep ≠ 0 := by
  intro hc
  obtain ⟨c, hc⟩ := parallel Q.rep_ne_zero hc
  apply h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨c, hc.symm⟩

/-- Two lines through two different points agree. -/
lemma line_unique {P Q : Plane k} (h : P ≠ Q) {a : Fin 3 → k} (hP : Vanishes (lin a) P)
    (hQ : Vanishes (lin a) Q) : ∃ c : k, a = c • (P.rep ⨯₃ Q.rep) := by
  refine parallel (cross_rep_ne_zero h) ?_
  rw [Vanishes, eval_lin] at hP hQ
  rw [cross_cross_eq_smul_sub_smul']
  rw [dotProduct_comm P.rep, hP, hQ, zero_smul, zero_smul, sub_zero]

lemma cross_vanishes (P Q : Plane k) :
    Vanishes (lin (P.rep ⨯₃ Q.rep)) P ∧ Vanishes (lin (P.rep ⨯₃ Q.rep)) Q := by
  constructor
  · rw [Vanishes, eval_lin]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  · rw [Vanishes, eval_lin]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

end Arche.Lessons.PlaneCurves.Lines
