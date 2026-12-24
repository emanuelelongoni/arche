import Mathlib
open Polynomial Matrix
namespace Arche.Lessons.CharPoly.Commutator
variable {K : Type*} [Field K] {n : ℕ}

private lemma traceObstruction (A B : Matrix (Fin n) (Fin n) K)
    (h : A*B-B*A = 1) : (n : K) = 0 := by
  simpa [trace_mul_comm A B] using (congrArg Matrix.trace h).symm

/-- lin.charpoly.commutator.proof-by-the-trace -/
theorem byTrace [CharZero K] (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) K) :
    A*B-B*A ≠ 1 :=
  fun h => (Nat.cast_ne_zero.mpr hn.ne') (traceObstruction A B h)

private lemma powers (A B : Matrix (Fin n) (Fin n) K) (h : A*B-B*A = 1) (k : ℕ) :
    A*B^k-B^k*A = (k : K) • B^(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      calc
        _ = (A*B^(k+1)-B^(k+1)*A)*B + B^(k+1)*(A*B-B*A) := by
          rw [pow_succ B (k+1)]
          noncomm_ring
        _ = _ := by
          rw [ih, h, smul_mul_assoc, mul_one, Nat.succ_sub_one, ← pow_succ,
            Nat.succ_sub_one, Nat.cast_succ (k+1), add_smul, one_smul]

private lemma differentiate (A B : Matrix (Fin n) (Fin n) K) (h : A*B-B*A = 1)
    (f : K[X]) : A*aeval B f-aeval B f*A = aeval B (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, ← hp, ← hq, mul_add, add_mul]
    abel
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, derivative_X_pow]
    simp only [map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, powers A B h]
    exact smul_comm _ _ _

/-- lin.charpoly.commutator.proof-by-differentiation -/
theorem byDifferentiation [CharZero K] (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) K) :
    A*B-B*A ≠ 1 := by
  intro h
  let : NeZero n := ⟨hn.ne'⟩
  let μ := minpoly K B
  have vanish : aeval B (derivative μ) = 0 := by
    rw [← differentiate A B h, show aeval B μ = 0 from minpoly.aeval _ _, mul_zero,
      zero_mul, sub_zero]
  have hi : IsIntegral K B := .of_finite K B
  have hd : 0 < μ.natDegree := minpoly.natDegree_pos hi
  have lead : (derivative μ).coeff (μ.natDegree-1) = μ.natDegree := by
    rw [coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel hd, ← leadingCoeff,
      show μ.leadingCoeff = 1 from minpoly.monic hi, one_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  have ne : derivative μ ≠ 0 := by
    intro hz
    rw [hz, coeff_zero] at lead
    exact (Nat.cast_ne_zero.mpr hd.ne') lead.symm
  exact (natDegree_derivative_lt hd.ne').not_ge
    (natDegree_le_of_dvd (minpoly.dvd K B vanish) ne)

/-- lin.charpoly.false-never-a-commutator.witness, on the polynomial space. -/
theorem infinite (K : Type*) [Field K] :
    ¬ Module.Finite K K[X] ∧
    (derivative : Module.End K K[X]) * LinearMap.mul K K[X] X -
      LinearMap.mul K K[X] X * derivative = 1 := by
  refine ⟨Polynomial.not_finite, ?_⟩
  apply LinearMap.ext
  intro f
  change derivative (X*f) - X*derivative f = f
  simp [derivative_mul]

/-- lin.charpoly.false-never-a-commutator.witness, on K[X]/(X^p). -/
theorem truncated (K : Type*) [Field K] (p : ℕ) [CharP K p] (_hp : 0 < p) :
    let V := AdjoinRoot (X ^ p : K[X])
    Module.finrank K V = p ∧ (∃ A B : Module.End K V, A*B-B*A = 1) ∧
    ∀ m : ℕ, ∀ A B : Matrix (Fin m) (Fin m) K, A*B-B*A = 1 → p ∣ m := by
  let F : K[X] := X ^ p
  let q := (AdjoinRoot.mkₐ F).toLinearMap
  have sur : Function.Surjective q := AdjoinRoot.mk_surjective
  let D : Module.End K K[X] := derivative
  let M : Module.End K K[X] := LinearMap.mul K K[X] X
  have zero (f : K[X]) : q f = 0 ↔ F ∣ f := AdjoinRoot.mk_eq_zero
  have hm : q.ker ≤ (q.comp M).ker := by
    intro f hf
    exact (zero (X*f)).mpr (dvd_mul_of_dvd_right ((zero f).mp hf) _)
  have hd : q.ker ≤ (q.comp D).ker := by
    intro f hf
    apply (zero (derivative f)).mpr
    obtain ⟨g,rfl⟩ := (zero f).mp hf
    rw [derivative_mul, show derivative F = 0 by
      simp [F, derivative_X_pow], zero_mul, zero_add]
    exact dvd_mul_right _ _
  let A := q.liftOfSurjective sur ⟨q.comp D,hd⟩
  let B := q.liftOfSurjective sur ⟨q.comp M,hm⟩
  have ha (f) : A (q f) = q (D f) := LinearMap.equivOfSurjective_apply _ _
  have hb (f) : B (q f) = q (M f) := LinearMap.equivOfSurjective_apply _ _
  have dim := (AdjoinRoot.powerBasis' (monic_X_pow (R := K) p)).finrank
  refine ⟨by simpa using dim, ⟨A,B,?_⟩, fun m a b h =>
    (CharP.cast_eq_zero_iff K p m).mp (traceObstruction a b h)⟩
  apply LinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := sur v
  change A (B (q f)) - B (A (q f)) = q f
  rw [hb, ha, ha, hb, ← map_sub]
  exact congrArg q (LinearMap.congr_fun (infinite K).2 f)

/-- lin.charpoly.false-never-a-commutator.witness, both constructions. -/
theorem witnesses (K : Type*) [Field K] :
    (¬ Module.Finite K K[X] ∧
      (derivative : Module.End K K[X]) * LinearMap.mul K K[X] X -
        LinearMap.mul K K[X] X * derivative = 1) ∧
    ∀ p : ℕ, [CharP K p] → 0 < p →
      let V := AdjoinRoot (X ^ p : K[X])
      Module.finrank K V = p ∧ (∃ A B : Module.End K V, A*B-B*A = 1) ∧
      ∀ m : ℕ, ∀ A B : Matrix (Fin m) (Fin m) K, A*B-B*A = 1 → p ∣ m :=
  ⟨infinite K, fun p _ hp => truncated K p hp⟩
end Arche.Lessons.CharPoly.Commutator
