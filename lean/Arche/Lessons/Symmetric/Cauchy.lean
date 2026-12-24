import Mathlib

/-!
# Differences and Cauchy's determinant

The product of the differences as an alternating sum, and the determinant of the `1/(1 - x_i y_j)`
with the coefficient that `grp.symmetric.frobenius.proof` reads off.
-/
namespace Arche.Lessons.Symmetric.Cauchy
open Finset Equiv Matrix
noncomputable section
variable {m : ℕ}

/-! ### The product of the differences -/

/-- `Δ = ∏_{i<j} (x_i - x_j)`. -/
def diff {A : Type} [CommRing A] (x : Fin m → A) : A := ∏ i, ∏ j ∈ Ioi i, (x i - x j)

lemma diff_hom {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : Fin m → A) :
    g (diff x) = diff fun i => g (x i) := by
  simp only [diff, map_prod, map_sub]

/-- `δ = (m-1, m-2, …, 0)`. -/
def delta (i : Fin m) : ℕ := (Fin.rev i).val

lemma delta_eq (i : Fin m) : delta i = m - 1 - i.val := by
  simp only [delta, Fin.val_rev]
  omega

lemma sum_delta : ∑ i : Fin m, delta i = ∑ i : Fin m, i.val :=
  Equiv.sum_comp Fin.revPerm fun i : Fin m => i.val

/-- `Δ = ∑_w sgn(w) x^{wδ}`. -/
lemma diff_sum {A : Type} [CommRing A] (x : Fin m → A) :
    diff x = ∑ w : Perm (Fin m), ((Perm.sign w : ℤ) : A) * ∏ i, x i ^ delta (w i) := by
  have h : diff x = det (of fun i j : Fin m => x i ^ delta j) := by
    have e : (of fun i j : Fin m => x i ^ delta j) =
        (vandermonde fun i => x (Fin.rev i)).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      simp [vandermonde, delta]
    rw [e, det_submatrix_equiv_self, det_vandermonde, diff, prod_sigma', prod_sigma']
    refine prod_bij' (fun p _ => ⟨Fin.rev p.2, Fin.rev p.1⟩) (fun p _ => ⟨Fin.rev p.2, Fin.rev p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p hp
      simpa using hp
    · intro p _; simp
    · intro p _; simp
    · intro p _; simp
  rw [h, ← det_transpose, det_apply']
  rfl

lemma diff_vandermonde {A : Type} [CommRing A] (x y : Fin m → A) :
    diff x * diff y = det (vandermonde x) * det (vandermonde y) := by
  rw [det_vandermonde, det_vandermonde, diff, diff, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by ring

/-! ### The determinant -/
section Field
variable {F : Type} [Field F] (x y : Fin m → F)

open Polynomial in
/-- The polynomial `∏_{k ≠ j} (1 - T y_k)`. -/
def P (j : Fin m) : F[X] := ∏ k ∈ ({j}ᶜ : Finset (Fin m)), (1 - Polynomial.C (y k) * Polynomial.X)

lemma P_degree (j : Fin m) : (P y j).natDegree < m := by
  have h : (P y j).natDegree ≤ ∑ k ∈ ({j}ᶜ : Finset (Fin m)), 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun k _ => ?_)
    compute_degree
  rw [sum_const, card_compl, card_singleton, Fintype.card_fin, smul_eq_mul, mul_one] at h
  have := j.isLt
  omega

/-- After multiplication by `∏ (1 - x_i y_j)` the determinant is a polynomial, and the product of
the differences of the `x_i` splits off. -/
lemma split_off : (of fun i j => ∏ k ∈ ({j}ᶜ : Finset (Fin m)), (1 - x i * y k)) =
    vandermonde x * of fun (l j : Fin m) => (P y j).coeff l := by
  ext i j
  have h := Polynomial.eval_eq_sum_range' (P_degree y j) (x i)
  rw [Matrix.mul_apply, of_apply]
  simp only [vandermonde_apply, of_apply]
  have e : (P y j).eval (x i) = ∏ k ∈ ({j}ᶜ : Finset (Fin m)), (1 - x i * y k) := by
    rw [P, Polynomial.eval_prod]
    refine prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm (x i)]
  rw [← e, h, ← Fin.sum_univ_eq_sum_range (fun l => (P y j).coeff l * x i ^ l)]
  exact sum_congr rfl fun l _ => mul_comm _ _

variable (inj : Function.Injective y) (ne : ∀ i, y i ≠ 0)
include inj ne

/-- The rest does not depend on the `x_i`; for `x_i = 1/y_i` only the diagonal remains. -/
lemma rest : det (of fun (l j : Fin m) => (P y j).coeff l) = det (vandermonde y) := by
  have h := congrArg det (split_off (fun i => (y i)⁻¹) y)
  have diag : (of fun i j => ∏ k ∈ ({j}ᶜ : Finset (Fin m)), (1 - (y i)⁻¹ * y k)) =
      diagonal fun i => ∏ k ∈ ({i}ᶜ : Finset (Fin m)), (1 - (y i)⁻¹ * y k) := by
    ext i j
    rw [of_apply, diagonal_apply]
    split_ifs with e
    · rw [e]
    · exact prod_eq_zero (i := i) (by simpa using e) (by rw [inv_mul_cancel₀ (ne i), sub_self])
  rw [diag, det_diagonal, det_mul,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun k i => 1 - (y i)⁻¹ * y k)] at h
  have v : ∏ i : Fin m, ∏ j ∈ Ioi i, ((1 - (y i)⁻¹ * y j) * (1 - (y j)⁻¹ * y i)) =
      det (vandermonde fun i => (y i)⁻¹) * det (vandermonde y) := by
    rw [det_vandermonde, det_vandermonde, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := ne i
    have := ne j
    field_simp
  rw [v] at h
  have nz : det (vandermonde fun i => (y i)⁻¹) ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr fun i j e => inj (inv_injective e)
  exact (mul_left_cancel₀ nz h).symm

/-- Cauchy's identity. -/
theorem cauchy (nz : ∀ i j, 1 - x i * y j ≠ 0) :
    det (of fun i j => (1 - x i * y j)⁻¹) =
      diff x * diff y * ∏ i, ∏ j, (1 - x i * y j)⁻¹ := by
  have h := congrArg det (split_off x y)
  rw [det_mul, rest y inj ne, ← diff_vandermonde] at h
  have e : (of fun i j => ∏ k ∈ ({j}ᶜ : Finset (Fin m)), (1 - x i * y k)) =
      of fun i j => (∏ k, (1 - x i * y k)) * (of fun i j => (1 - x i * y j)⁻¹) i j := by
    ext i j
    simp only [of_apply]
    rw [Fintype.prod_eq_mul_prod_compl j, mul_right_comm, mul_inv_cancel₀ (nz i j), one_mul]
  rw [e, det_mul_column] at h
  rw [← h]
  have : ∏ i, ∏ j, (1 - x i * y j) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun j _ => nz i j
  simp only [prod_inv_distrib]
  field_simp
end Field

/-! ### The coefficient -/
section Coefficient
variable (K : Type) [Field K]
open PowerSeries

/-- Polynomials in `x_1, …, x_m` with polynomials in `y_1, …, y_m` as coefficients. -/
abbrev R (m : ℕ) := MvPolynomial (Fin m) (MvPolynomial (Fin m) K)

def xs (i : Fin m) : R K m := MvPolynomial.X i
def ys (i : Fin m) : R K m := MvPolynomial.C (MvPolynomial.X i)

/-- The series `1/(1 - x_i y_j u)`. -/
def G (i j : Fin m) : (R K m)⟦X⟧ := PowerSeries.mk fun n => (xs K i * ys K j) ^ n

lemma G_inv (i j : Fin m) : G K i j * (1 - C (xs K i) * (C (ys K j) * X)) = 1 := by
  have h := PowerSeries.mk_one_mul_one_sub_eq_one (R K m)
  have h' := congrArg (rescale (xs K i * ys K j)) h
  rw [map_mul, map_sub, map_one, rescale_X] at h'
  rw [← mul_assoc, ← map_mul]
  refine Eq.trans ?_ h'
  congr 1
  ext n
  simp [G, coeff_rescale]

/-- Cauchy's identity for power series in `u`, with `y_j u` for `y_j`. -/
lemma cauchy_series : det (of fun i j => G K (m := m) i j) =
    C (diff (xs K (m := m)) * diff (ys K)) * X ^ (∑ i : Fin m, i.val) * ∏ i, ∏ j, G K i j := by
  let F := FractionRing (R K m)⟦X⟧
  let φ : (R K m)⟦X⟧ →+* F := algebraMap _ _
  have φi : Function.Injective φ := IsFractionRing.injective _ _
  apply φi
  let y (j : Fin m) : (R K m)⟦X⟧ := C (ys K j) * X
  have inj : Function.Injective fun j => φ (y j) := by
    intro i j e
    have h : C (ys K i) = C (ys K j) := mul_right_cancel₀ X_ne_zero (φi e)
    exact MvPolynomial.X_injective (MvPolynomial.C_injective _ _ (C_injective h))
  have ne (j) : φ (y j) ≠ 0 := by
    intro e
    rw [← map_zero φ] at e
    have h : C (ys K j) = 0 := (mul_eq_zero.mp (φi e)).resolve_right X_ne_zero
    rw [← map_zero (C (R := R K m))] at h
    have := C_injective h
    rw [ys, ← map_zero MvPolynomial.C] at this
    exact MvPolynomial.X_ne_zero j (MvPolynomial.C_injective _ _ this)
  have g (i j) : φ (G K i j) = (1 - φ (C (xs K i)) * φ (y j))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one φ, ← map_sub, ← map_mul, G_inv]
  have nz (i j) : 1 - φ (C (xs K i)) * φ (y j) ≠ 0 := by
    intro e
    have h := congrArg φ (G_inv K i j)
    rw [map_mul, map_sub, map_one, map_mul] at h
    change _ * (1 - φ (C (xs K i)) * φ (y j)) = 1 at h
    rw [e, mul_zero] at h
    exact zero_ne_one h
  have h := cauchy (fun i => φ (C (xs K i))) (fun j => φ (y j)) inj ne nz
  have dy : diff y = C (diff (ys K)) * X ^ (∑ i : Fin m, i.val) := by
    rw [diff_sum, diff_sum, map_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    simp only [y, mul_pow, prod_mul_distrib, map_mul, map_prod, map_pow, map_intCast]
    rw [prod_pow_eq_pow_sum, Equiv.sum_comp w delta, sum_delta, mul_assoc]
  rw [RingHom.map_det, map_mul, map_mul, map_mul, map_mul, mul_assoc (φ (C (diff (xs K)))),
    ← map_mul φ (C (diff (ys K))), ← dy, diff_hom, diff_hom, diff_hom, map_prod]
  simp only [map_prod, g]
  rw [← h]
  congr 1
  ext i j
  simp [g]

/-- The coefficient of `x^a y^b`. -/
def pick (a b : Fin m →₀ ℕ) : R K m →+ K where
  toFun q := (q.coeff a).coeff b
  map_zero' := by simp
  map_add' p q := by simp

lemma pick_mul (a b : Fin m →₀ ℕ) (p q : MvPolynomial (Fin m) K) :
    pick K a b (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) = p.coeff a * q.coeff b := by
  change ((MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q).coeff a).coeff b = _
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm,
    MvPolynomial.coeff_C_mul]

/-- In the determinant the member `x^a y^a` occurs only for `w = 1` if the exponents are
different. -/
lemma pick_det (a : Fin m →₀ ℕ) (inj : Function.Injective a) :
    pick K a a (coeff (∑ i, a i) (det (of fun i j => G K (m := m) i j))) = 1 := by
  have mono (w : Perm (Fin m)) (l : Fin m →₀ ℕ) :
      pick K a a (∏ i, coeff (l i) (G K (w i) i)) =
        if l = a ∧ ∀ i, a (w i) = a i then 1 else 0 := by
    have e : ∏ i, coeff (l i) (G K (w i) i) =
        MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (l.mapDomain w) (1 : K)) *
          MvPolynomial.C (MvPolynomial.monomial l 1) := by
      simp only [G, coeff_mk, mul_pow, prod_mul_distrib]
      congr 1
      · rw [MvPolynomial.map_monomial, map_one, MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_mapDomain_index_inj w.injective, Finsupp.prod_fintype _ _ (by simp)]
        rfl
      · rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
          map_prod]
        simp only [map_pow, ys]
    rw [e, pick_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have key : (l.mapDomain w = a ∧ l = a) ↔ (l = a ∧ ∀ i, a (w i) = a i) := by
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨rfl, fun i => ?_⟩
        conv_lhs => rw [← h]
        exact Finsupp.mapDomain_apply_of_injective w.injective _ _
      · rintro ⟨rfl, h⟩
        refine ⟨?_, rfl⟩
        ext i
        obtain ⟨j, rfl⟩ := w.surjective i
        rw [Finsupp.mapDomain_apply_of_injective w.injective, h]
    by_cases h : l.mapDomain w = a ∧ l = a
    · rw [ite_eq_left (key.mp h), ite_eq_left h.1.symm,
        ite_eq_left h.2.symm, mul_one]
    · rw [ite_eq_right fun g => h (key.mpr g)]
      by_cases h1 : l = a
      · have h2 : l.mapDomain w ≠ a := fun e => h ⟨e, h1⟩
        rw [ite_eq_right h2.symm, zero_mul]
      · rw [show (if a = l then (1 : K) else 0) = 0 from ite_eq_right fun e => h1 e.symm, mul_zero]
  rw [det_apply, map_sum, map_sum, sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [Perm.sign_one, one_smul]
    simp only [of_apply]
    rw [coeff_prod, map_sum, sum_eq_single_of_mem a]
    · rw [mono]
      simp
    · simp
    · intro l _ ne
      rw [mono, ite_eq_right fun h => ne h.1]
  · intro w _ ne
    have z : pick K a a (coeff (∑ i, a i) (∏ i, G K (w i) i)) = 0 := by
      rw [coeff_prod, map_sum]
      refine sum_eq_zero fun l _ => ?_
      rw [mono, ite_eq_right fun h => ne (Equiv.ext fun i => inj (h.2 i))]
    simp only [of_apply]
    rcases Int.units_eq_one_or (Perm.sign w) with h | h
    · rw [h, one_smul, z]
    · rw [h, Units.neg_smul, one_smul, map_neg, map_neg, z, neg_zero]

/-- The coefficient of `x^a y^a` in `Δ(x) Δ(y) ∏ 1/(1 - x_i y_j)`. -/
theorem pick_cauchy (a : Fin m →₀ ℕ) (inj : Function.Injective a) (n : ℕ)
    (sum : ∑ i, a i = n + ∑ i : Fin m, i.val) :
    pick K a a (diff (xs K) * diff (ys K) * coeff n (∏ i, ∏ j, G K i j)) = 1 := by
  rw [← pick_det K a inj, cauchy_series, sum, mul_assoc (C _), coeff_C_mul, coeff_X_pow_mul]
end Coefficient

end
end Arche.Lessons.Symmetric.Cauchy
