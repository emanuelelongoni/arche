import Arche.Lessons.Next.N1Near.Idempotent
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.Ideal.Maps

/-!
# A matrix that measures its own rank

Certificate for `ring.near.rank-idempotents.proof`: the polynomial `det (1 + (T - 1) E)` of an
idempotent matrix is multiplicative in `T`, and its coefficients are idempotents.
-/

open Polynomial Matrix
open Arche.Lessons.Next.N1Near.Idempotent

namespace Arche.Lessons.Next.N1Near.RankIdempotents

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `φ(T) = det (1 + (T - 1) E)` in `R[T]`. -/
noncomputable def phi (E : Matrix (Fin n) (Fin n) R) : R[X] :=
  (1 + (X - 1 : R[X]) • E.map C).det

/-- The polynomial has degree at most `n`. -/
theorem phi_degree (E : Matrix (Fin n) (Fin n) R) : (phi E).natDegree ≤ n := by
  have : (1 + (X - 1 : R[X]) • E.map C) = (X : R[X]) • E.map C + (1 - E).map C := by
    ext1 i j
    by_cases h : i = j <;> simp [h] <;> ring
  rw [phi, this]
  simpa using natDegree_det_X_add_C_le E (1 - E)

/-- The value of `φ` at an element `t` of an `R`-algebra. -/
theorem phi_value {A : Type*} [CommRing A] [Algebra R A] (E : Matrix (Fin n) (Fin n) R) (t : A) :
    aeval t (phi E) = (1 + (t - 1) • E.map (algebraMap R A)).det := by
  rw [phi, AlgHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Step 1. -/
theorem product {A : Type*} [CommRing A] {E : Matrix (Fin n) (Fin n) A} (h : E * E = E) (s t : A) :
    (1 + (t - 1) • E) * (1 + (s - 1) • E) = 1 + (t * s - 1) • E := by
  have : (1 + (t - 1) • E) * (1 + (s - 1) • E) =
      1 + ((t - 1) + (s - 1) + (t - 1) * (s - 1)) • E := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, h, add_smul,
      add_smul]
    abel
  rw [this]
  congr 2
  ring

/-- Step 2, the determinant is multiplicative: `φ(T) φ(S) = φ(TS)`. -/
theorem multiplicative {A : Type*} [CommRing A] [Algebra R A] {E : Matrix (Fin n) (Fin n) R}
    (h : E * E = E) (s t : A) :
    aeval t (phi E) * aeval s (phi E) = aeval (t * s) (phi E) := by
  rw [phi_value, phi_value, phi_value, ← Matrix.det_mul, product]
  rw [← Matrix.map_mul, h]

/-- Step 2, comparing the coefficients of `T^r S^s` in `R[T][S]`. -/
theorem orthogonal {E : Matrix (Fin n) (Fin n) R} (h : E * E = E) (r s : ℕ) :
    (phi E).coeff r * (phi E).coeff s = if r = s then (phi E).coeff r else 0 := by
  have key := multiplicative (A := R[X][X]) h X (C X)
  have hT : aeval (C X : R[X][X]) (phi E) = C (phi E) := by
    have := aeval_algebraMap_apply (R := R) (A := R[X]) R[X][X] X (phi E)
    rwa [aeval_X_left_apply] at this
  have hS : (aeval (X : R[X][X]) (phi E)).coeff s = C ((phi E).coeff s) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (phi_degree E)), finsetSum_coeff]
    simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hs
    · rw [← C_1, smul_C, smul_eq_mul, mul_one]
    · rw [coeff_eq_zero_of_natDegree_lt, C_0]
      have := phi_degree E
      simp at hs; omega
  have hTS : (aeval (C X * X : R[X][X]) (phi E)).coeff s = C ((phi E).coeff s) * X ^ s := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (phi_degree E)), finsetSum_coeff]
    simp only [mul_pow, ← C_pow, AddMonoidAlgebra.coeff_smul_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      smul_ite, smul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hs
    · rw [smul_eq_C_mul]
    · rw [coeff_eq_zero_of_natDegree_lt, C_0, zero_mul]
      have := phi_degree E
      simp at hs; omega
  have hc := congrArg (fun q => (q.coeff s).coeff r) key
  simp only [hT, coeff_C_mul, hS, hTS, coeff_mul_C, coeff_X_pow] at hc
  rw [hc]
  split_ifs with hrs
  · rw [hrs, mul_one]
  · rw [mul_zero]

/-- Step 2, the sum of the coefficients is `φ(1) = 1`. -/
theorem total (E : Matrix (Fin n) (Fin n) R) :
    ∑ r ∈ Finset.range (n + 1), (phi E).coeff r = 1 := by
  have h1 : aeval (1 : R) (phi E) = 1 := by rw [phi_value, sub_self, zero_smul, add_zero, det_one]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (phi_degree E))] at h1
  simpa using h1

/-- Step 3: over a field an idempotent matrix is similar to a diagonal matrix with ones and zeros. -/
theorem similar {k : Type*} [Field k] (E : Matrix (Fin n) (Fin n) k) (h : E * E = E) :
    ∃ V : Matrix (Fin n) (Fin n) k, V.det ≠ 0 ∧ E * V = V * ones k n E.rank := by
  obtain ⟨v, hv⟩ := eigenbasis E h
  refine ⟨Matrix.of fun j i => v i j, ?_, ?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_col_iff_isUnit.1 v.linearIndependent)).ne_zero
  · ext j i
    rw [ones, Matrix.mul_diagonal]
    change (E *ᵥ v i) j = v i j * _
    rw [hv]
    split_ifs <;> simp

/-- Step 3: over a field `φ(T) = T^r`, where `r` is the rank. -/
theorem phi_field {k : Type*} [Field k] (E : Matrix (Fin n) (Fin n) k) (h : E * E = E) :
    phi E = X ^ E.rank := by
  obtain ⟨V, hV, hEV⟩ := similar E h
  have hV' : (V.map (C : k →+* k[X])).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ C_injective).2 hV
  have conj : (1 + (X - 1 : k[X]) • E.map C) * V.map C =
      V.map C * (1 + (X - 1 : k[X]) • ones k[X] n E.rank) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, hEV,
      Matrix.map_mul, ones_map]
  have hd := congrArg Matrix.det conj
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at hd
  rw [phi, mul_left_cancel₀ hV' hd]
  have : (1 + (X - 1 : k[X]) • ones k[X] n E.rank) =
      Matrix.diagonal fun i : Fin n => if i.1 < E.rank then X else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.1 < E.rank <;> simp [ones, hi]
    · simp [ones, hij]
  rw [this, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Fin.card_filter_val_lt, min_eq_right (rank_le E)]

/-- Step 3: the image of `e_s` in a field is `1` if `s` is the rank over this field, and `0`
otherwise. -/
theorem at_field {k : Type*} [Field k] (φ : R →+* k) {E : Matrix (Fin n) (Fin n) R}
    (h : E * E = E) (s : ℕ) :
    φ ((phi E).coeff s) = if s = (E.map φ).rank then 1 else 0 := by
  have h' : E.map φ * E.map φ = E.map φ := by rw [← Matrix.map_mul, h]
  have : (phi E).map φ = phi (E.map φ) := by
    rw [phi, phi, ← coe_mapRingHom, RingHom.map_det]
    congr 1
    ext1 i j
    by_cases hij : i = j <;> simp [hij]
  rw [← coeff_map, this, phi_field _ h', coeff_X_pow]

/-- `ring.near.rank-idempotents.proof`. The elements `e_0, …, e_n` are given by the equation in
`R[T]`; they exist. The last part is the example over `ℤ/6`. -/
theorem rank_idempotents :
    (∀ (R : Type*) [CommRing R] (n : ℕ) (E : Matrix (Fin n) (Fin n) R), E * E = E →
      (∃! e : Fin (n + 1) → R,
        (1 + (X - 1 : R[X]) • E.map C).det = ∑ r, C (e r) * X ^ r.1) ∧
      ∀ e : Fin (n + 1) → R, (1 + (X - 1 : R[X]) • E.map C).det = ∑ r, C (e r) * X ^ r.1 →
        (∑ r, e r = 1 ∧ (∀ r, e r * e r = e r) ∧ ∀ r s, r ≠ s → e r * e s = 0) ∧
        (∀ (P : Ideal R) [P.IsPrime] (r : Fin (n + 1)),
          (E.map (algebraMap R P.ResidueField)).rank = r →
            algebraMap R P.ResidueField (e r) = 1 ∧
              ∀ s, s ≠ r → algebraMap R P.ResidueField (e s) = 0) ∧
        (Nontrivial R → (∀ x : R, x * x = x → x = 0 ∨ x = 1) →
          ∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
            (E.map (algebraMap R P.ResidueField)).rank =
              (E.map (algebraMap R Q.ResidueField)).rank)) ∧
    ((1 + (X - 1 : (ZMod 6)[X]) • (!![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)).map C).det =
        C 4 + C 3 * X ∧
      (!![3] * !![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)) = !![3] ∧
      (∃ _ : (Ideal.span {(3 : ZMod 6)}).IsPrime, ((!![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)).map
        (algebraMap _ (Ideal.span {(3 : ZMod 6)}).ResidueField)).rank = 0) ∧
      (∃ _ : (Ideal.span {(2 : ZMod 6)}).IsPrime, ((!![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)).map
        (algebraMap _ (Ideal.span {(2 : ZMod 6)}).ResidueField)).rank = 1) ∧
      ∀ x : ZMod 6, x * x = x ∧ x ≠ 0 ∧ x ≠ 1 ↔ x = 4 ∨ x = 3) := by
  refine ⟨fun R _ n E h => ?_, ?_⟩
  · have coeffs (e : Fin (n + 1) → R)
        (he : (1 + (X - 1 : R[X]) • E.map C).det = ∑ r, C (e r) * X ^ r.1) (s : Fin (n + 1)) :
        e s = (phi E).coeff s := by
      rw [phi, he, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Fin.val_inj]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    refine ⟨⟨fun r => (phi E).coeff r, ?_, fun e he => funext (coeffs e he)⟩, fun e he => ?_⟩
    · change phi E = _
      rw [Fin.sum_univ_eq_sum_range fun r => C ((phi E).coeff r) * X ^ r]
      exact as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (phi_degree E))
    have hc := coeffs e he
    have sum : ∑ r, e r = 1 := by
      simp only [hc]
      rw [Fin.sum_univ_eq_sum_range fun r => (phi E).coeff r]
      exact total E
    have idem (r) : e r * e r = e r := by rw [hc, orthogonal h, ite_eq_left rfl]
    have orth (r s) (hrs : r ≠ s) : e r * e s = 0 := by
      rw [hc, hc, orthogonal h, ite_eq_right (Fin.val_ne_of_ne hrs)]
    have rank (P : Ideal R) [P.IsPrime] (r : Fin (n + 1))
        (hr : (E.map (algebraMap R P.ResidueField)).rank = r) :
        algebraMap R P.ResidueField (e r) = 1 ∧
          ∀ s, s ≠ r → algebraMap R P.ResidueField (e s) = 0 := by
      refine ⟨by rw [hc, at_field _ h, hr, ite_eq_left rfl], fun s hs => ?_⟩
      rw [hc, at_field _ h, hr, ite_eq_right (Fin.val_ne_of_ne hs)]
    refine ⟨⟨sum, idem, orth⟩, rank, fun _ hR => ?_⟩
    -- Step 4
    obtain ⟨r, hr⟩ : ∃ r, e r = 1 := by
      by_contra! hne
      have : ∑ r, e r = 0 := Finset.sum_eq_zero fun r _ => (hR _ (idem r)).resolve_right (hne r)
      exact zero_ne_one (this.symm.trans sum)
    have zero (s) (hs : s ≠ r) : e s = 0 := by rw [← one_mul (e s), ← hr, orth r s hs.symm]
    have all (P : Ideal R) [P.IsPrime] : (E.map (algebraMap R P.ResidueField)).rank = r := by
      let t : Fin (n + 1) := ⟨_, Nat.lt_succ_of_le (rank_le (E.map (algebraMap R P.ResidueField)))⟩
      by_contra hne
      have := (rank P t rfl).1
      rw [zero t fun ht => hne (congrArg Fin.val ht), map_zero] at this
      exact zero_ne_one this
    intro P Q _ _
    rw [all P, all Q]
  · have hE : (!![3] * !![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)) = !![3] := by decide
    have hp : (1 + (X - 1 : (ZMod 6)[X]) • (!![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)).map C).det =
        C 4 + C 3 * X := by
      have : (C 4 : (ZMod 6)[X]) = 1 - C 3 := by rw [← C_1, ← C_sub]; congr 1
      rw [Matrix.det_fin_one, this]
      simp
      ring
    have prime (d : ℕ) (hd' : d.Prime) (hd : d ∣ 6)
        (h : ∀ x : ZMod 6, ZMod.castHom hd (ZMod d) x = 0 ↔ ∃ c, (d : ZMod 6) * c = x) :
        (Ideal.span {(d : ZMod 6)}).IsPrime := by
      have : Fact d.Prime := ⟨hd'⟩
      have : Ideal.span {(d : ZMod 6)} = RingHom.ker (ZMod.castHom hd (ZMod d)) := by
        ext x
        rw [Ideal.mem_span_singleton, RingHom.mem_ker, h]
        exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
      rw [this]
      exact RingHom.ker_isPrime _
    have p3 : (Ideal.span {(3 : ZMod 6)}).IsPrime := prime 3 (by norm_num) (by norm_num) (by decide)
    have p2 : (Ideal.span {(2 : ZMod 6)}).IsPrime := prime 2 (by norm_num) (by norm_num) (by decide)
    -- the coefficient that does not lie in `P` tells the rank
    have rank (P : Ideal (ZMod 6)) [P.IsPrime] (s : ℕ) (hs : (C 4 + C 3 * X : (ZMod 6)[X]).coeff s ∉ P) :
        ((!![3] : Matrix (Fin 1) (Fin 1) (ZMod 6)).map (algebraMap _ P.ResidueField)).rank = s := by
      by_contra hne
      have := at_field (algebraMap _ P.ResidueField) hE s
      rw [ite_eq_right (Ne.symm hne), Ideal.algebraMap_residueField_eq_zero, phi, hp] at this
      exact hs this
    refine ⟨hp, hE, ⟨p3, rank _ 0 ?_⟩, ⟨p2, rank _ 1 ?_⟩, by decide⟩
    · rw [Ideal.mem_span_singleton]
      simp only [coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, add_zero]
      rintro ⟨c, hc⟩
      revert c; decide
    · rw [Ideal.mem_span_singleton]
      simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, zero_add]
      rintro ⟨c, hc⟩
      revert c; decide

end Arche.Lessons.Next.N1Near.RankIdempotents
