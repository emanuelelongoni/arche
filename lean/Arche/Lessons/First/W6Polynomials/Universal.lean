import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Maps out of a polynomial ring

Certificates for `ring.free.universal.proof` and `ring.free.false-substitution.witness`.
Rings have a `1` and need not be commutative.  The homomorphism is built from its formula; the
evaluation maps of Mathlib are not used.
-/

universe u v

namespace Arche.Lessons.First.W6Polynomials.Universal

open Polynomial

section Universal

variable {R S : Type*} [Ring R] [Ring S]

/-- The formula `∑ φ(a_i) s^i`. -/
noncomputable def formula (φ : R →+* S) (s : S) (p : R[X]) : S :=
  ∑ i ∈ p.support, φ (p.coeff i) * s ^ i

/-- Step 1: `s` commutes with the values of `φ`, because `X` commutes with the coefficients. -/
theorem commutes {φ : R →+* S} {s : S} {F : R[X] →+* S} (hC : ∀ r, F (C r) = φ r) (hX : F X = s)
    (r : R) : s * φ r = φ r * s := by
  rw [← hC, ← hX, ← map_mul, ← map_mul, X_mul_C]

/-- Step 1: the formula is forced. -/
theorem forced {φ : R →+* S} {s : S} {F : R[X] →+* S} (hC : ∀ r, F (C r) = φ r) (hX : F X = s)
    (p : R[X]) : F p = formula φ s p := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, hC, hX, formula]

/-- Step 2: the formula respects sums, for every `s`. -/
theorem formula_add (φ : R →+* S) (s : S) (p q : R[X]) :
    formula φ s (p + q) = formula φ s p + formula φ s q :=
  sum_add_index p q (fun i a => φ a * s ^ i) (fun i => by rw [map_zero, zero_mul])
    fun i a b => by rw [map_add, add_mul]

theorem formula_term (φ : R →+* S) (s : S) (a : R) (i : ℕ) :
    formula φ s (C a * X ^ i) = φ a * s ^ i := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index a (fun i a => φ a * s ^ i) (by rw [map_zero, zero_mul])

theorem formula_C (φ : R →+* S) (s : S) (a : R) : formula φ s (C a) = φ a := by
  simpa using formula_term φ s a 0

theorem formula_X (φ : R →+* S) (s : S) : formula φ s X = s := by
  simpa using formula_term φ s 1 1

/-- Step 2: products of two terms. -/
theorem formula_term_mul {φ : R →+* S} {s : S} (h : ∀ r, s * φ r = φ r * s) (a b : R) (i j : ℕ) :
    formula φ s ((C a * X ^ i) * (C b * X ^ j))
      = formula φ s (C a * X ^ i) * formula φ s (C b * X ^ j) := by
  have hs : s ^ i * φ b = φ b * s ^ i := ((show Commute s (φ b) from h b).pow_left i).eq
  have hX : (C a * X ^ i) * (C b * X ^ j) = C (a * b) * X ^ (i + j) := by
    rw [mul_assoc, ← mul_assoc (X ^ i), X_pow_mul_C, mul_assoc, ← pow_add, ← mul_assoc, C_mul]
  calc formula φ s ((C a * X ^ i) * (C b * X ^ j)) = φ (a * b) * s ^ (i + j) := by
        rw [hX, formula_term]
    _ = φ a * φ b * s ^ (i + j) := by rw [map_mul]
    _ = φ a * s ^ i * (φ b * s ^ j) := by
        rw [mul_assoc (φ a) (s ^ i), ← mul_assoc (s ^ i), hs, mul_assoc (φ b), ← pow_add,
          ← mul_assoc]
    _ = _ := by rw [formula_term, formula_term]

/-- Step 2: all products, by the distributive laws. -/
theorem formula_mul {φ : R →+* S} {s : S} (h : ∀ r, s * φ r = φ r * s) (p q : R[X]) :
    formula φ s (p * q) = formula φ s p * formula φ s q := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, formula_add, formula_add, add_mul, hp, hp']
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, formula_add, formula_add, mul_add, hq, hq']
    | monomial j b =>
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, formula_term_mul h]

/-- Step 2: the homomorphism given by the formula. -/
noncomputable def hom (φ : R →+* S) (s : S) (h : ∀ r, s * φ r = φ r * s) : R[X] →+* S :=
  RingHom.mk'
    { toFun := formula φ s
      map_one' := by rw [← C_1, formula_C, map_one]
      map_mul' := formula_mul h }
    (formula_add φ s)

theorem hom_apply (φ : R →+* S) (s : S) (h : ∀ r, s * φ r = φ r * s) (p : R[X]) :
    hom φ s h p = formula φ s p := rfl

theorem hom_C (φ : R →+* S) (s : S) (h : ∀ r, s * φ r = φ r * s) (r : R) :
    hom φ s h (C r) = φ r := formula_C φ s r

theorem hom_X (φ : R →+* S) (s : S) (h : ∀ r, s * φ r = φ r * s) : hom φ s h X = s :=
  formula_X φ s

/-- The uniqueness in (a). -/
theorem unique {F G : R[X] →+* S} (hC : ∀ r, F (C r) = G (C r)) (hX : F X = G X) : F = G :=
  RingHom.ext fun p => by
    rw [forced (φ := G.comp C) (s := G X) hC hX p,
      forced (φ := G.comp C) (s := G X) (F := G) (fun _ => rfl) rfl p]

/-- Part (a). -/
theorem partA (φ : R →+* S) (s : S) :
    ((∃ F : R[X] →+* S, (∀ r, F (C r) = φ r) ∧ F X = s) ↔ ∀ r, s * φ r = φ r * s) ∧
    ((∀ r, s * φ r = φ r * s) → ∃! F : R[X] →+* S, (∀ r, F (C r) = φ r) ∧ F X = s) ∧
    ∀ F : R[X] →+* S, (∀ r, F (C r) = φ r) → F X = s →
      ∀ p, F p = ∑ i ∈ p.support, φ (p.coeff i) * s ^ i :=
  ⟨⟨fun ⟨_, hC, hX⟩ => commutes hC hX, fun h => ⟨hom φ s h, hom_C φ s h, hom_X φ s h⟩⟩,
    fun h => ⟨hom φ s h, ⟨hom_C φ s h, hom_X φ s h⟩, fun _ hF =>
      unique (fun r => (hF.1 r).trans (hom_C φ s h r).symm) (hF.2.trans (hom_X φ s h).symm)⟩,
    fun _ hC hX => forced hC hX⟩

end Universal

/-- Step 3 and part (b): two rings with the same property. -/
theorem partB {R P : Type u} [Ring R] [Ring P] (ι : R →+* P) (x : P)
    (hx : ∀ r, x * ι r = ι r * x)
    (H : ∀ (S : Type u) [Ring S] (φ : R →+* S) (s : S), (∀ r, s * φ r = φ r * s) →
      ∃! F : P →+* S, F.comp ι = φ ∧ F x = s) :
    ∃! θ : R[X] ≃+* P, (∀ r, θ (C r) = ι r) ∧ θ X = x := by
  obtain ⟨η, ⟨hη, hηx⟩, -⟩ := H R[X] C X fun r => X_mul_C r
  have hθC := hom_C ι x hx
  have hθX := hom_X ι x hx
  have h₁ : η.comp (hom ι x hx) = RingHom.id R[X] := unique
    (fun r => by
      rw [RingHom.comp_apply, hθC]
      exact RingHom.congr_fun hη r)
    (by rw [RingHom.comp_apply, hθX, hηx]; rfl)
  have h₂ : (hom ι x hx).comp η = RingHom.id P := by
    refine (H P ι x hx).unique ⟨RingHom.ext fun r => ?_, ?_⟩ ⟨RingHom.id_comp ι, rfl⟩
    · rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply η ι, hη, hθC]
    · rw [RingHom.comp_apply, hηx, hθX]
  refine ⟨RingEquiv.ofRingHom (hom ι x hx) η h₂ h₁, ⟨hθC, hθX⟩, fun θ hθ => ?_⟩
  refine RingEquiv.ext fun p => ?_
  exact RingHom.congr_fun (unique (F := (θ : R[X] →+* P)) (G := hom ι x hx)
    (fun r => (hθ.1 r).trans (hθC r).symm) (hθ.2.trans hθX.symm)) p

/-- `ring.free.universal.proof`.  Parts (a) and (b), and the last remark. -/
theorem certificate :
    (∀ (R : Type u) (S : Type v) [Ring R] [Ring S] (φ : R →+* S) (s : S),
      ((∃ F : R[X] →+* S, (∀ r, F (C r) = φ r) ∧ F X = s) ↔ ∀ r, s * φ r = φ r * s) ∧
      ((∀ r, s * φ r = φ r * s) → ∃! F : R[X] →+* S, (∀ r, F (C r) = φ r) ∧ F X = s) ∧
      ∀ F : R[X] →+* S, (∀ r, F (C r) = φ r) → F X = s →
        ∀ p, F p = ∑ i ∈ p.support, φ (p.coeff i) * s ^ i) ∧
    (∀ (R P : Type u) [Ring R] [Ring P] (ι : R →+* P) (x : P), (∀ r, x * ι r = ι r * x) →
      (∀ (S : Type u) [Ring S] (φ : R →+* S) (s : S), (∀ r, s * φ r = φ r * s) →
        ∃! F : P →+* S, F.comp ι = φ ∧ F x = s) →
      ∃! θ : R[X] ≃+* P, (∀ r, θ (C r) = ι r) ∧ θ X = x) ∧
    ∀ (R : Type u) (S : Type v) [Ring R] [CommRing S] (φ : R →+* S) (s : S) (r : R),
      s * φ r = φ r * s :=
  ⟨fun _ _ _ _ φ s => partA φ s, fun _ _ _ _ ι x hx H => partB ι x hx H,
    fun _ _ _ _ φ s r => mul_comm s (φ r)⟩

section Witness

/-- The matrix `s` of the witness. -/
def s (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/-- The matrix `c` of the witness. -/
def c (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]

theorem s_mul_c (K : Type*) [Field K] : s K * c K = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s, c, Matrix.mul_apply]

theorem c_mul_s (K : Type*) [Field K] : c K * s K = s K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s, c, Matrix.mul_apply]

theorem s_ne_zero (K : Type*) [Field K] : s K ≠ 0 := fun h => by
  have := congrFun (congrFun h 0) 1
  simp [s] at this

/-- No homomorphism fixes the matrices and sends `X` to `s`, by the two values of `Xc = cX`. -/
theorem no_hom (K : Type*) [Field K] :
    ¬∃ F : (Matrix (Fin 2) (Fin 2) K)[X] →+* Matrix (Fin 2) (Fin 2) K,
      (∀ r, F (C r) = r) ∧ F X = s K := by
  rintro ⟨F, hC, hX⟩
  have h : s K * c K = c K * s K :=
    calc s K * c K = F (X * C (c K)) := by rw [map_mul, hC, hX]
      _ = F (C (c K) * X) := by rw [X_mul_C]
      _ = c K * s K := by rw [map_mul, hC, hX]
  rw [s_mul_c, c_mul_s] at h
  exact s_ne_zero K h.symm

/-- The claim `ring.free.false-substitution` is false. -/
theorem refuted : ¬∀ (R : Type) [Ring R] (s : R),
    ∃ F : R[X] →+* R, (∀ r, F (C r) = r) ∧ F X = s :=
  fun h => no_hom ℚ (h _ (s ℚ))

/-- `ring.free.false-substitution.witness`. -/
theorem falseSubstitution :
    (∀ (K : Type u) [Field K],
      s K * c K = 0 ∧ c K * s K = s K ∧ s K ≠ 0 ∧ X * C (c K) = C (c K) * X ∧
      ¬∃ F : (Matrix (Fin 2) (Fin 2) K)[X] →+* Matrix (Fin 2) (Fin 2) K,
        (∀ r, F (C r) = r) ∧ F X = s K) ∧
    (¬∀ (R : Type) [Ring R] (s : R), ∃ F : R[X] →+* R, (∀ r, F (C r) = r) ∧ F X = s) ∧
    -- where the argument breaks
    (∀ (R : Type u) [Ring R] (s : R), ∃ F : R[X] →+ R,
      (∀ p, F p = ∑ i ∈ p.support, p.coeff i * s ^ i) ∧
      ∀ c : R, F (X * C c) = F X * F (C c) ↔ s * c = c * s) ∧
    -- what is true
    (∀ (R : Type u) [Ring R] (s : R),
      (∃ F : R[X] →+* R, (∀ r, F (C r) = r) ∧ F X = s) ↔ ∀ r, s * r = r * s) ∧
    ∀ (R : Type u) [CommRing R] (s : R), ∃ F : R[X] →+* R, (∀ r, F (C r) = r) ∧ F X = s := by
  refine ⟨fun K _ => ⟨s_mul_c K, c_mul_s K, s_ne_zero K, X_mul_C _, no_hom K⟩, refuted,
    fun R _ s => ⟨AddMonoidHom.mk' (formula (RingHom.id R) s) (formula_add _ s),
      fun p => rfl, fun c => ?_⟩,
    fun R _ s => (partA (RingHom.id R) s).1,
    fun R _ s => (partA (RingHom.id R) s).1.2 fun r => mul_comm s r⟩
  have h : formula (RingHom.id R) s (X * C c) = c * s := by
    rw [X_mul_C]
    simpa using formula_term (RingHom.id R) s c 1
  show formula (RingHom.id R) s (X * C c)
    = formula (RingHom.id R) s X * formula (RingHom.id R) s (C c) ↔ _
  rw [h, formula_X, formula_C]
  exact eq_comm

end Witness

end Arche.Lessons.First.W6Polynomials.Universal
