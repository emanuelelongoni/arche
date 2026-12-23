import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-!
Characters of a finite field with the conventions of the atoms `nt.finite-equations.*`.

A multiplicative character is a homomorphism `Fˣ → ℂˣ`, here a `MulChar F ℂ`. Mathlib gives every
`MulChar` the value `0` at `0`. In the atoms the constant character `ε` has `ε(0) = 1`. The function
`val` has the values of the atoms.
-/

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.FiniteEquations.Shared

variable {F : Type*} [Field F]

/-- The value of a multiplicative character: `ε(0) = 1` and `χ(0) = 0` for `χ ≠ ε`. -/
def val (χ : MulChar F ℂ) (t : F) : ℂ := if χ = 1 then 1 else χ t

@[simp] lemma val_eps (t : F) : val (1 : MulChar F ℂ) t = 1 := ite_eq_left rfl

lemma val_ne {χ : MulChar F ℂ} (h : χ ≠ 1) (t : F) : val χ t = χ t := ite_eq_right h

lemma val_unit (χ : MulChar F ℂ) {a : F} (ha : a ≠ 0) : val χ a = χ a := by
  by_cases h : χ = 1
  · subst h; rw [val_eps, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
  · exact val_ne h a

lemma val_zero {χ : MulChar F ℂ} (h : χ ≠ 1) : val χ 0 = 0 := by
  rw [val_ne h, MulChar.map_zero]

lemma val_mul (χ : MulChar F ℂ) (a b : F) : val χ (a * b) = val χ a * val χ b := by
  by_cases h : χ = 1
  · subst h; simp
  · simp only [val_ne h, map_mul]

@[simp] lemma val_one (χ : MulChar F ℂ) : val χ 1 = 1 := by
  rw [val_unit χ one_ne_zero, map_one]

lemma val_pow (χ : MulChar F ℂ) (n : ℕ) (a : F) : val χ (a ^ n) = val χ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, val_mul, ih, pow_succ]

lemma val_prod {ι : Type*} (s : Finset ι) (χ : ι → MulChar F ℂ) {a : F} (ha : a ≠ 0) :
    val (∏ i ∈ s, χ i) a = ∏ i ∈ s, val (χ i) a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih, val_unit _ ha, val_unit _ ha, val_unit _ ha,
      MulChar.mul_apply]

variable [Fintype F]

lemma conj_val (χ : MulChar F ℂ) (a : F) : conj (val χ a) = val χ⁻¹ a := by
  by_cases h : χ = 1
  · subst h; simp
  · rw [val_ne h, val_ne (inv_ne_one.mpr h)]
    exact MulChar.star_apply' χ a

lemma norm_val (χ : MulChar F ℂ) {a : F} (ha : a ≠ 0) : ‖val χ a‖ = 1 := by
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card F - 1) ?_ hq.ne'
  rw [← val_pow, FiniteField.pow_card_sub_one_eq_one a ha, val_one]

lemma val_inv (χ : MulChar F ℂ) {a : F} (ha : a ≠ 0) : val χ a⁻¹ = conj (val χ a) := by
  have h : val χ a⁻¹ * val χ a = 1 := by rw [← val_mul, inv_mul_cancel₀ ha, val_one]
  have n : conj (val χ a) * val χ a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_val χ ha]; simp
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (h.trans n.symm)

lemma sum_val {χ : MulChar F ℂ} (h : χ ≠ 1) : ∑ t, val χ t = 0 := by
  simp only [val_ne h]
  exact MulChar.sum_eq_zero_of_ne_one h

/-- The Gauss sum `g(χ) = ∑ χ(t) ψ(t)` over all `t ∈ F`. -/
def g (ψ : AddChar F ℂ) (χ : MulChar F ℂ) : ℂ := ∑ t, val χ t * ψ t

/-- `J_b(χ₁, …, χ_k)`: the sum of `χ₁(t₁)⋯χ_k(t_k)` over `t₁ + ⋯ + t_k = b`. -/
def J {ι : Type*} [Fintype ι] (b : F) (χ : ι → MulChar F ℂ) : ℂ :=
  ∑ t : ι → F with ∑ i, t i = b, ∏ i, val (χ i) (t i)

section psi
variable (p : ℕ) [Fact p.Prime] (F) [Algebra (ZMod p) F]

/-- The additive character `ψ(x) = e^{2πi Tr(x)/p}` of the atoms. -/
def psi : AddChar F ℂ :=
  (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

omit [Fintype F] in
lemma psi_apply (x : F) :
    psi F p x = Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F x).val : ℂ) / p) := by
  have h := ZMod.stdAddChar_coe (N := p) ((Algebra.trace (ZMod p) F x).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact_mod_cast h

/-- `Tr(x) = x + x^p + ⋯ + x^{p^{r-1}}`, where `q = p^r`. -/
lemma trace_formula (x : F) : algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x) =
    ∑ i ∈ range (Module.finrank (ZMod p) F), x ^ p ^ i := by
  simpa using FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F x

/-- `ψ` is not constant, because `Tr` is a polynomial of degree `p^{r-1} < q`. -/
lemma psi_ne_one : psi F p ≠ 1 := by
  intro h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have zero (x : F) : Algebra.trace (ZMod p) F x = 0 := by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    exact DFunLike.congr_fun h x
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank (ZMod p) F = r + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  let T : Polynomial F := ∑ i ∈ range (r + 1), Polynomial.X ^ p ^ i
  have deg : (∑ i ∈ range r, (Polynomial.X : Polynomial F) ^ p ^ i).degree < ((p ^ r : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    intro i hi
    rw [Polynomial.degree_X_pow]
    exact_mod_cast Nat.pow_lt_pow_right hp (mem_range.mp hi)
  have td : T.degree = ((p ^ r : ℕ) : WithBot ℕ) := by
    change (∑ i ∈ range (r + 1), (Polynomial.X : Polynomial F) ^ p ^ i).degree = _
    rw [sum_range_succ, Polynomial.degree_add_eq_right_of_degree_lt, Polynomial.degree_X_pow]
    rwa [Polynomial.degree_X_pow]
  have t0 : T ≠ 0 := by intro e; rw [e, Polynomial.degree_zero] at td; exact WithBot.bot_ne_coe td
  have bound := Polynomial.card_le_degree_of_subset_roots (p := T) (Z := univ) fun x _ => by
    rw [Polynomial.mem_roots t0, Polynomial.IsRoot, ← Polynomial.coe_evalRingHom, map_sum]
    simpa [hr, zero x] using (trace_formula F p x).symm
  rw [card_univ, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hr,
    Polynomial.natDegree_eq_of_degree_eq_some td] at bound
  exact absurd bound (not_le_of_gt (Nat.pow_lt_pow_right hp (Nat.lt_succ_self r)))
end psi

end Arche.Lessons.FiniteEquations.Shared
