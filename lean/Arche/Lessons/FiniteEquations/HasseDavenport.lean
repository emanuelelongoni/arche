import Arche.Lessons.FiniteEquations.Weights
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
open Finset Polynomial
open scoped Classical
namespace Arche.Lessons.FiniteEquations.HasseDavenport
open Shared Weights

variable {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (χ : MulChar F ℂ)

local notation "δ" => PowerSeries.derivative

/-- `Y` times the derivative of `-log(1 - λ(P)Y^d)`: the series `∑ d λ(P)^j Y^{dj}` over `j ≥ 1`. -/
def logs (P : F[X]) : PowerSeries ℂ := PowerSeries.mk fun n =>
  if P.natDegree ∣ n ∧ n ≠ 0 then P.natDegree * lam ψ χ P ^ (n / P.natDegree) else 0

omit [Fintype F] in
/-- The logarithmic derivative of one factor. -/
lemma logFactor {P : F[X]} (hP : 0 < P.natDegree) :
    PowerSeries.X * δ (fac ψ χ P) = -(logs ψ χ P * fac ψ χ P) := by
  have left : PowerSeries.X * δ (fac ψ χ P) =
      -(PowerSeries.C (P.natDegree * lam ψ χ P) * PowerSeries.X ^ P.natDegree) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
    rw [fac, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_C_mul_X_pow, hd,
      Nat.succ_sub_one, pow_succ, mul_comm (lam ψ χ P)]
    ring
  rw [left]
  congr 1
  ext n
  rw [fac, mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C]
  simp only [logs, PowerSeries.coeff_mk]
  by_cases hn : P.natDegree ∣ n
  · obtain ⟨j, rfl⟩ := hn
    rcases j with _ | _ | j
    · simp [hP.ne]
    · simp [hP.ne', Nat.div_self hP]
    · have e : P.natDegree * (j + 1 + 1) - P.natDegree = P.natDegree * (j + 1) := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      have le : P.natDegree ≤ P.natDegree * (j + 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have ne : P.natDegree * (j + 1 + 1) ≠ P.natDegree := by nlinarith
      rw [ite_eq_right ne, ite_eq_left le, e]
      simp [hP.ne', Nat.mul_div_cancel_left _ hP, pow_succ]
      ring
  · have ne : n ≠ P.natDegree := fun e => hn (e ▸ dvd_rfl)
    rw [ite_eq_right ne, ite_eq_right fun h => hn h.1]
    split_ifs with h1 h2
    · obtain ⟨j, hj⟩ := h2.1
      exact absurd ⟨j + 1, by rw [mul_add, mul_one, ← hj]; omega⟩ hn
    · simp
    · simp

/-- Step 3: the logarithmic derivative of a finite part of the product. -/
lemma logProduct (S : Finset F[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    PowerSeries.X * δ (W ψ χ S) = (∑ P ∈ S, logs ψ χ P) * W ψ χ S := by
  have derived : PowerSeries.X * δ (∏ P ∈ S, fac ψ χ P) =
      -((∑ P ∈ S, logs ψ χ P) * ∏ P ∈ S, fac ψ χ P) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert P S hP ih =>
      have one := logFactor ψ χ (hS P (mem_insert_self P S)).2.natDegree_pos
      have rest := ih fun Q hQ => hS Q (mem_insert_of_mem hQ)
      rw [prod_insert hP, sum_insert hP, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination fac ψ χ P * rest + (∏ P ∈ S, fac ψ χ P) * one
  have e := finiteProduct ψ χ S hS
  have d := congrArg (PowerSeries.X * δ ·) e
  simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_one, mul_zero] at d
  linear_combination W ψ χ S * d - PowerSeries.X * δ (W ψ χ S) * e - W ψ χ S ^ 2 * derived +
    (∑ P ∈ S, logs ψ χ P) * W ψ χ S * e

/-- Step 3: compare the coefficients of `Y^s`. -/
lemma compare (hχ : χ ≠ 1) {s : ℕ} (hs : 0 < s) :
    ∑ P ∈ irr F s with P.natDegree ∣ s, (P.natDegree : ℂ) * lam ψ χ P ^ (s / P.natDegree) =
      (-1) ^ (s - 1) * g ψ χ ^ s := by
  let L := ∑ P ∈ irr F s, logs ψ χ P
  have eq := logProduct ψ χ (irr F s) fun P hP => ⟨(mem_irr.mp hP).1, (mem_irr.mp hP).2.1⟩
  have L0 : PowerSeries.coeff 0 L = 0 := by simp [L, logs]
  have step (n : ℕ) (hn : n + 1 ≤ s) : PowerSeries.coeff (n + 1) L + g ψ χ * PowerSeries.coeff n L =
      if n = 0 then g ψ χ else 0 := by
    have right : PowerSeries.coeff (n + 1) (L * W ψ χ (irr F s)) =
        PowerSeries.coeff (n + 1) (L * (1 + PowerSeries.C (g ψ χ) * PowerSeries.X)) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [coefficients ψ χ hχ (Subset.refl _) (by have := mem_antidiagonal.mp hz; omega)]
    have expand : PowerSeries.coeff (n + 1) (L * (1 + PowerSeries.C (g ψ χ) * PowerSeries.X)) =
        PowerSeries.coeff (n + 1) L + g ψ χ * PowerSeries.coeff n L := by
      rw [mul_add, mul_one, ← mul_assoc, map_add, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_C, mul_comm (g ψ χ)]
    rw [← expand, ← right, ← eq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coefficients ψ χ hχ (Subset.refl _) hn, map_add, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_C, PowerSeries.coeff_one]
    by_cases h : n = 0 <;> simp [h]
  have value (n : ℕ) (hn : n + 1 ≤ s) : PowerSeries.coeff (n + 1) L = (-1) ^ n * g ψ χ ^ (n + 1) := by
    induction n with
    | zero => simpa [L0] using step 0 hn
    | succ n ih =>
      have := step (n + 1) hn
      rw [ih (by omega), ite_eq_right n.succ_ne_zero] at this
      linear_combination this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [Nat.succ_sub_one, ← value n le_rfl, map_sum, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  simp [logs]

section extension
variable {K : Type*} [Field K] [Fintype K] [Algebra F K]

/-- Step 3: norm and trace of `x` are coefficients of the polynomial of `x`, with multiplicity. -/
lemma member (x : K) : val χ (Algebra.norm F x) * ψ (Algebra.trace F K x) =
    lam ψ χ (minpoly F x) ^ (Module.finrank F K / (minpoly F x).natDegree) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have deg := IntermediateField.adjoin.finrank hx
  have mult : Module.finrank F K / (minpoly F x).natDegree = Module.finrank (IntermediateField.adjoin F {x}) K := by
    rw [← deg, ← Module.finrank_mul_finrank F (IntermediateField.adjoin F {x}) K,
      Nat.mul_div_cancel_left _ Module.finrank_pos]
  have norm : Algebra.norm F x = ((-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0) ^
      Module.finrank (IntermediateField.adjoin F {x}) K := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hx)
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      IntermediateField.adjoin.powerBasis_dim] at this
    rw [Algebra.norm_eq_norm_adjoin, this]
  rw [mult, norm, trace_eq_finrank_mul_minpoly_nextCoeff, lam]
  generalize (-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0 = u
  rw [mul_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, val_pow]

/-- Step 3: a polynomial `P` whose degree divides `s` has `deg P` different roots in `F_s`. -/
lemma fibre {P : F[X]} (hm : P.Monic) (hi : Irreducible P) (hd : P.natDegree ∣ Module.finrank F K) :
    #{x : K | minpoly F x = P} = P.natDegree := by
  have dvd := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp hd
  rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank] at dvd
  have sp : (P.map (algebraMap F K)).Splits :=
    (FiniteField.isSplittingField_sub K F).splits.of_dvd
      (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (Polynomial.map_dvd _ dvd)
  rw [← card_rootSet_eq_natDegree (K := K) (PerfectField.separable_of_irreducible hi) sp,
    ← Set.toFinset_card]
  congr 1
  ext x
  rw [mem_filter, Set.mem_toFinset, mem_rootSet]
  constructor
  · rintro ⟨_, rfl⟩; exact ⟨hm.ne_zero, minpoly.aeval F x⟩
  · rintro ⟨_, h⟩; exact ⟨mem_univ x, (minpoly.eq_of_irreducible_of_monic hi h hm).symm⟩

/-- Step 3: the sum over `F_s`, ordered by the polynomials of its elements. -/
lemma collect : ∑ x : K, val χ (Algebra.norm F x) * ψ (Algebra.trace F K x) =
    ∑ P ∈ irr F (Module.finrank F K) with P.natDegree ∣ Module.finrank F K,
      (P.natDegree : ℂ) * lam ψ χ P ^ (Module.finrank F K / P.natDegree) := by
  have maps (x : K) (_ : x ∈ univ) : minpoly F x ∈
      (irr F (Module.finrank F K)).filter fun P => P.natDegree ∣ Module.finrank F K := by
    have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    have d := minpoly.degree_dvd hx
    exact mem_filter.mpr ⟨mem_irr.mpr ⟨minpoly.monic hx, minpoly.irreducible hx,
      Nat.le_of_dvd Module.finrank_pos d⟩, d⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨hP, d⟩ := mem_filter.mp hP
  obtain ⟨hm, hi, _⟩ := mem_irr.mp hP
  rw [sum_congr rfl fun x hx => by rw [member, (mem_filter.mp hx).2], sum_const, fibre hm hi d,
    nsmul_eq_mul]

/-- The theorem for every additive character. -/
theorem general (hχ : χ ≠ 1) :
    -∑ x : K, val χ (Algebra.norm F x) * ψ (Algebra.trace F K x) =
      (-g ψ χ) ^ Module.finrank F K := by
  have pos : 0 < Module.finrank F K := Module.finrank_pos
  rw [collect, compare ψ χ hχ pos]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hn, Nat.succ_sub_one, neg_pow (g ψ χ), pow_succ (-1 : ℂ)]
  ring
end extension

/-- nt.finite-equations.hasse-davenport.proof. Here `K` is any field of degree `s` over `F`; norm and
trace are given by the powers in the atom, and `ψ(x) = e^{2πi Tr(x)/p}`. -/
theorem hasseDavenport (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (s : ℕ) (hs : Module.finrank F K = s)
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) :
    Fintype.card K = Fintype.card F ^ s ∧
    (∀ x : K, algebraMap F K (Algebra.norm F x) = x ^ ∑ i ∈ range s, Fintype.card F ^ i) ∧
    (∀ x : K, algebraMap F K (Algebra.trace F K x) = ∑ i ∈ range s, x ^ Fintype.card F ^ i) ∧
    -∑ x : K, val χ (Algebra.norm F x) * psi F p (Algebra.trace F K x) = (-g (psi F p) χ) ^ s := by
  subst hs
  refine ⟨Module.card_eq_pow_finrank, fun x => ?_, fun x => ?_, general _ χ hχ⟩
  · simpa using FiniteField.algebraMap_norm_eq_pow_sum F K x
  · simpa using FiniteField.algebraMap_trace_eq_sum_pow F K x

end Arche.Lessons.FiniteEquations.HasseDavenport
