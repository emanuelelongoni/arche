import Arche.Lessons.FiniteEquations.Diagonal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.FiniteEquations.Cubic
open Shared

variable (p : ℕ) [Fact p.Prime]

/-- The number of the pairs `(x, y)` modulo `p` with `x³ + y³ = 1`. -/
def N : ℕ := Nat.card {z : ZMod p × ZMod p // z.1 ^ 3 + z.2 ^ 3 = 1}

/-- Step 1. For `p ≡ 2` the cube map is a bijection, and `u + v = 1` has `p` solutions. -/
lemma remainderTwo (h : p % 3 = 2) : N p = p := by
  have inj : Function.Injective fun x : ZMod p => x ^ 3 := by
    obtain ⟨m, hm⟩ : ∃ m, 3 * m + 1 = 2 * p := ⟨(2 * p - 1) / 3, by omega⟩
    have back (x : ZMod p) (hx : x ≠ 0) : (x ^ 3) ^ m = x := by
      apply mul_right_cancel₀ hx
      rw [← pow_mul, ← pow_succ, hm, mul_comm 2 p, pow_mul, ZMod.pow_card, sq]
    intro x y e
    change x ^ 3 = y ^ 3 at e
    by_cases hx : x = 0
    · rw [hx, zero_pow three_ne_zero] at e
      rw [hx, eq_comm, ← pow_eq_zero_iff three_ne_zero, ← e]
    · have hy : y ≠ 0 := fun hy => hx (by rwa [hy, zero_pow three_ne_zero, pow_eq_zero_iff three_ne_zero] at e)
      rw [← back x hx, e, back y hy]
  let c : ZMod p ≃ ZMod p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  have e₁ : {z : ZMod p × ZMod p // z.1 ^ 3 + z.2 ^ 3 = 1} ≃ {z : ZMod p × ZMod p // z.1 + z.2 = 1} :=
    (c.prodCongr c).subtypeEquiv fun z => Iff.rfl
  have e₂ : {z : ZMod p × ZMod p // z.1 + z.2 = 1} ≃ ZMod p :=
    ⟨fun z => z.1.1, fun u => ⟨(u, 1 - u), by simp⟩,
      fun z => Subtype.ext (Prod.ext rfl (sub_eq_of_eq_add' z.2.symm)), fun _ => rfl⟩
  rw [N, Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, ZMod.card]

/-- `ω = e^{2πi/3}`. -/
def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma primitive : IsPrimitiveRoot ω 3 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 3 three_ne_zero

lemma cube : ω ^ 3 = 1 := primitive.pow_eq_one

lemma quadratic : ω ^ 2 + ω + 1 = 0 := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination cube
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (primitive.ne_one (by norm_num)))

lemma conj_ω : conj ω = ω ^ 2 := by
  have n : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one cube three_ne_zero]
    simp
  linear_combination ω ^ 2 * n - conj ω * cube

/-- The numbers `a + bω` with integers `a`, `b`. -/
def E (z : ℂ) : Prop := ∃ a b : ℤ, z = a + b * ω

lemma E_add {z w : ℂ} : E z → E w → E (z + w) := by
  rintro ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
  exact ⟨a + c, b + d, by push_cast; ring⟩

lemma E_mul {z w : ℂ} : E z → E w → E (z * w) := by
  rintro ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
  exact ⟨a * c - b * d, a * d + b * c - b * d, by push_cast; linear_combination (b * d : ℂ) * quadratic⟩

lemma E_int (a : ℤ) : E a := ⟨a, 0, by simp⟩
lemma E_ω : E ω := ⟨0, 1, by simp⟩

/-- In the algebraic integers the cube of a sum is modulo `3` the sum of the cubes. -/
lemma cubes {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, IsIntegral ℤ (f i)) :
    ∃ w, IsIntegral ℤ w ∧ (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, f i ^ 3 + 3 * w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp⟩
  | insert i s hi ih =>
    obtain ⟨w, hw, e⟩ := ih
    have hs : IsIntegral ℤ (∑ i ∈ s, f i) := IsIntegral.sum _ fun i _ => hf i
    refine ⟨w + (f i ^ 2 * (∑ i ∈ s, f i) + f i * (∑ i ∈ s, f i) ^ 2),
      hw.add ((((hf i).pow 2).mul hs).add ((hf i).mul (hs.pow 2))), ?_⟩
    rw [sum_insert hi, sum_insert hi]
    linear_combination e

/-- A rational number that is an algebraic integer is an integer. -/
lemma quotient {c m : ℤ} (hm : m ≠ 0) (h : IsIntegral ℤ ((c : ℂ) / m)) : m ∣ c := by
  have h' : IsIntegral ℤ (algebraMap ℚ ℂ ((c : ℚ) / m)) := by simpa using h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp h')
  refine ⟨n, ?_⟩
  have m' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  rw [eq_div_iff m'] at hn
  have : (n : ℚ) * m = c := hn
  rw [mul_comm]; exact_mod_cast this.symm

/-- Step 3, the end: if `(c + bω)/3` is an algebraic integer, `3` divides `c` and `b`. -/
lemma divide {c b : ℤ} {α : ℂ} (hα : IsIntegral ℤ α) (e : (c : ℂ) + b * ω = 3 * α) :
    3 ∣ c ∧ 3 ∣ b := by
  have hα' : IsIntegral ℤ (conj α) := hα.map (starRingEnd ℂ).toIntAlgHom
  have e' : (c : ℂ) + b * ω ^ 2 = 3 * conj α := by
    have := congrArg conj e
    simp only [map_add, map_mul, map_intCast, map_ofNat, conj_ω] at this
    exact this
  have t : 3 ∣ 2 * c - b := by
    refine quotient (by norm_num) ?_
    convert hα.add hα' using 1
    push_cast
    linear_combination (1 / 3 : ℂ) * e + (1 / 3 : ℂ) * e' - (b / 3 : ℂ) * quadratic
  have n : 9 ∣ c ^ 2 - c * b + b ^ 2 := by
    refine quotient (by norm_num) ?_
    convert hα.mul hα' using 1
    push_cast
    linear_combination (1 / 9 : ℂ) * (c + b * ω) * e' + (1 / 3 : ℂ) * conj α * e
      - (c * b / 9 : ℂ) * quadratic - (b ^ 2 / 9 : ℂ) * cube
  obtain ⟨k, hk⟩ := t
  obtain ⟨l, hl⟩ := n
  have hb : b = 2 * c - 3 * k := by linarith
  subst hb
  have c2 : 3 ∣ c ^ 2 := ⟨l + c * k * 1 - k ^ 2, by linarith [hl]⟩
  have hc := Int.prime_three.dvd_of_dvd_pow c2
  exact ⟨hc, dvd_sub (dvd_mul_of_dvd_right hc 2) (dvd_mul_right 3 k)⟩

/-- Step 4. The number `A` is determined. -/
lemma determined {A B C D : ℤ} (h₁ : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2)
    (h₂ : 4 * (p : ℤ) = C ^ 2 + 27 * D ^ 2) (hA : A ≡ 1 [ZMOD 3]) (hC : C ≡ 1 [ZMOD 3]) : A = C := by
  have pp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key (D : ℤ) (h₂ : 4 * (p : ℤ) = C ^ 2 + 27 * D ^ 2) (d : (p : ℤ) ∣ A * D - B * C) :
      C ^ 2 = A ^ 2 := by
    have square : 16 * (p : ℤ) ^ 2 = (A * C + 27 * B * D) ^ 2 + 27 * (A * D - B * C) ^ 2 := by
      linear_combination (4 * (p : ℤ)) * h₁ + (A ^ 2 + 27 * B ^ 2) * h₂
    have eq : A * D = B * C := by
      obtain ⟨m, hm⟩ := d
      have m0 : m = 0 := by
        by_contra hm0
        have : 0 < m ^ 2 := by positivity
        rw [hm] at square
        nlinarith [sq_nonneg (A * C + 27 * B * D), mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt this) (sq_nonneg (p : ℤ)), sq_pos_of_pos pp]
      rw [m0, mul_zero] at hm
      linarith
    have : (p : ℤ) * (C ^ 2 - A ^ 2) = 0 := by
      have : 4 * ((p : ℤ) * (C ^ 2 - A ^ 2)) = 0 := by
        linear_combination C ^ 2 * h₁ - A ^ 2 * h₂ - 27 * (A * D + B * C) * eq
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left pp.ne')
  have d : (p : ℤ) ∣ (A * D - B * C) * (A * D + B * C) :=
    ⟨4 * (D ^ 2 - B ^ 2), by linear_combination -D ^ 2 * h₁ + B ^ 2 * h₂⟩
  have squares : C ^ 2 = A ^ 2 := by
    rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_or_dvd d with d | d
    · exact key D h₂ d
    · refine key (-D) (by rw [h₂]; ring) ?_
      have : A * -D - B * C = -(A * D + B * C) := by ring
      rw [this]; exact d.neg_right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with h | h
  · exact h.symm
  · unfold Int.ModEq at hA hC
    omega

section one
variable {p} (h : p % 3 = 1) {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (h3 : χ ^ 3 = 1)
include hχ h3

omit [Fact p.Prime] in
lemma inv_ne : χ⁻¹ ≠ χ := by
  intro e
  have h2 : χ * χ = 1 := by nth_rewrite 1 [← e]; exact inv_mul_cancel χ
  exact hχ (by rw [← h3, pow_succ, sq, h2, one_mul])

omit [Fact p.Prime] hχ in
lemma square : χ * χ = χ⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← sq, ← pow_succ, h3]

omit hχ in
lemma minusOne : val χ (-1) = 1 := by
  have := Diagonal.val_npow h3 (neg_ne_zero.mpr one_ne_zero : (-1 : ZMod p) ≠ 0)
  rwa [Odd.neg_one_pow (by decide)] at this

omit hχ in
lemma values (t : ZMod p) : E (val χ t) := by
  by_cases h1 : χ = 1
  · subst h1; rw [val_eps]; exact_mod_cast E_int 1
  · by_cases ht : t = 0
    · rw [ht, val_zero h1]; exact_mod_cast E_int 0
    · have c : val χ t ^ 3 = 1 := by rw [← val_pow, Diagonal.val_npow h3 ht]
      obtain ⟨i, hlt, hi⟩ := primitive.eq_pow_of_pow_eq_one c
      rw [← hi]
      clear hi hlt
      induction i with
      | zero => exact_mod_cast E_int 1
      | succ i ih => rw [pow_succ]; exact E_mul ih E_ω

omit hχ in
/-- `J₁(χ, χ) = a + bω` with integers `a`, `b`. -/
lemma jacobiValue : E (J 1 ![χ, χ]) := by
  have sums {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, E (f i)) : E (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => exact_mod_cast E_int 0
    | insert i s hi ih => rw [sum_insert hi]; exact E_add (hf i) ih
  refine sums _ _ fun t => ?_
  rw [Fin.prod_univ_two]
  exact E_mul (values h3 _) (values h3 _)

omit hχ h3 in
lemma jacobiConj : J 1 ![χ⁻¹, χ⁻¹] = conj (J 1 ![χ, χ]) := by
  simp [J, conj_val, Fin.prod_univ_two]

/-- Step 2: `J₁(χ, χ̄) = -χ(-1) = -1`. -/
lemma mixedOne : J 1 ![χ, χ⁻¹] = -1 := by
  have hψ := psi_ne_one (ZMod p) p
  have hi : ∀ i, ![χ, χ⁻¹] i ≠ 1 := by
    intro i; fin_cases i
    · exact hχ
    · exact inv_ne_one.mpr hχ
  have e := ((JacobiSums.general hψ hi).2 (by simp)).2.1 1 one_ne_zero
  have q0 := JacobiSums.q_ne (F := ZMod p)
  rw [e, Fin.prod_univ_two]
  change -(1 / _) * (g _ χ * g _ χ⁻¹) = _
  rw [GaussSums.product hψ hχ, minusOne h3, one_mul]
  field_simp

lemma mixedOne' : J 1 ![χ⁻¹, χ] = -1 := by
  have := mixedOne (inv_ne_one.mpr hχ) (by rw [inv_pow, h3, inv_one] : χ⁻¹ ^ 3 = 1)
  rwa [inv_inv] at this

include h in
/-- The two characters besides `ε` with third power `ε`, in two places. -/
lemma families_eq : Diagonal.families (ZMod p) (fun _ : Fin 2 => 3) =
    {![χ, χ], ![χ, χ⁻¹], ![χ⁻¹, χ], ![χ⁻¹, χ⁻¹]} := by
  have h3' : χ⁻¹ ^ 3 = 1 := by rw [inv_pow, h3, inv_one]
  have three : Diagonal.chars (ZMod p) 3 = {1, χ, χ⁻¹} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro η hη
      simp only [mem_insert, mem_singleton] at hη
      rcases hη with rfl | rfl | rfl <;> simp [h3, h3']
    · rw [Diagonal.card_chars (by rw [ZMod.card]; omega), card_eq_three.mpr
        ⟨1, χ, χ⁻¹, hχ.symm, (inv_ne_one.mpr hχ).symm, (inv_ne hχ h3).symm, rfl⟩]
  have two (η : MulChar (ZMod p) ℂ) : η ≠ 1 ∧ η ^ 3 = 1 ↔ η = χ ∨ η = χ⁻¹ := by
    rw [← Diagonal.mem_chars, three]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, b⟩; exact b.resolve_left a
    · rintro (rfl | rfl)
      · exact ⟨hχ, by simp⟩
      · exact ⟨inv_ne_one.mpr hχ, by simp⟩
  ext η
  have vec (a b : MulChar (ZMod p) ℂ) : η = ![a, b] ↔ η 0 = a ∧ η 1 = b := by
    rw [funext_iff, Fin.forall_fin_two]; rfl
  simp only [Diagonal.mem_families, Fin.forall_fin_two, two, mem_insert, mem_singleton, vec]
  tauto

include h in
/-- Step 2: `N = p + J₁(χ,χ) + J₁(χ̄,χ̄) + 2J₁(χ,χ̄) = p - 2 + J + J̄`. -/
lemma number : (N p : ℂ) = p - 2 + (J 1 ![χ, χ] + conj (J 1 ![χ, χ])) := by
  have e : N p = Nat.card {x : Fin 2 → ZMod p // ∑ i, (fun _ => (1 : ZMod p)) i * x i ^ 3 = 1} :=
    Nat.card_congr ((finTwoArrowEquiv _).symm.subtypeEquiv fun z => by simp [Fin.sum_univ_two])
  have ne := inv_ne hχ h3
  have d₁ : ![χ, χ] ∉ ({![χ, χ⁻¹], ![χ⁻¹, χ], ![χ⁻¹, χ⁻¹]} : Finset (Fin 2 → MulChar (ZMod p) ℂ)) := by
    simp [ne.symm]
  have d₂ : ![χ, χ⁻¹] ∉ ({![χ⁻¹, χ], ![χ⁻¹, χ⁻¹]} : Finset (Fin 2 → MulChar (ZMod p) ℂ)) := by
    simp [ne.symm]
  have d₃ : ![χ⁻¹, χ] ∉ ({![χ⁻¹, χ⁻¹]} : Finset (Fin 2 → MulChar (ZMod p) ℂ)) := by
    simp [ne.symm]
  rw [e, (Diagonal.diagonal (ZMod p) le_rfl (fun _ => 3) (fun _ => by rw [ZMod.card]; omega)
    (fun _ => 1) (fun _ => one_ne_zero) 1 one_ne_zero).1, families_eq h hχ h3, sum_insert d₁,
    sum_insert d₂, sum_insert d₃, sum_singleton, mixedOne hχ h3, mixedOne' hχ h3, jacobiConj]
  simp only [val_one, map_one, prod_const_one, ZMod.card]
  ring

/-- Step 2: `|J|² = p`. -/
lemma absolute : J 1 ![χ, χ] * conj (J 1 ![χ, χ]) = p := by
  have hi : ∀ i, ![χ, χ] i ≠ 1 := by intro i; fin_cases i <;> exact hχ
  have pr : ∏ i, ![χ, χ] i ≠ 1 := by
    rw [Fin.prod_univ_two]; change χ * χ ≠ 1; rw [square h3]; exact inv_ne_one.mpr hχ
  have e := ((JacobiSums.general (psi_ne_one (ZMod p) p) hi).1 pr).2.2 1 one_ne_zero
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [ZMod.card]

/-- Step 3: `g(χ)³ = pJ`. -/
lemma gaussCube : g (psi (ZMod p) p) χ ^ 3 = p * J 1 ![χ, χ] := by
  have hψ := psi_ne_one (ZMod p) p
  have hi : ∀ i, ![χ, χ] i ≠ 1 := by intro i; fin_cases i <;> exact hχ
  have e : g (psi (ZMod p) p) χ * g (psi (ZMod p) p) χ = J 1 ![χ, χ] * g (psi (ZMod p) p) χ⁻¹ := by
    have := (JacobiSums.nontrivialProduct (psi (ZMod p) p) hi (by
      rw [Fin.prod_univ_two]; change χ * χ ≠ 1; rw [square h3]; exact inv_ne_one.mpr hχ)).2
    rw [Fin.prod_univ_two, Fin.prod_univ_two] at this
    change _ = J 1 ![χ, χ] * g _ (χ * χ) at this
    rwa [square h3] at this
  have pr := GaussSums.product hψ hχ
  rw [minusOne h3, one_mul, ZMod.card] at pr
  linear_combination g (psi (ZMod p) p) χ * e + J 1 ![χ, χ] * pr

include h in
/-- Step 3: `J + 1` is `3` times an algebraic integer. -/
lemma congruence : ∃ α, IsIntegral ℤ α ∧ J 1 ![χ, χ] + 1 = 3 * α := by
  have hω : IsIntegral ℤ ω := IsIntegral.of_pow (n := 3) (by norm_num) (by rw [cube]; exact isIntegral_one)
  have hE {z : ℂ} : E z → IsIntegral ℤ z := by
    rintro ⟨a, b, rfl⟩
    exact (isIntegral_algebraMap (R := ℤ) (x := a)).add ((isIntegral_algebraMap (R := ℤ) (x := b)).mul hω)
  have ip (t : ZMod p) : IsIntegral ℤ (psi (ZMod p) p t) := by
    refine IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
    exact isIntegral_one
  obtain ⟨w, hw, e⟩ := cubes univ (fun t : ZMod p => val χ t * psi (ZMod p) p t)
    fun t => (hE (values h3 t)).mul (ip t)
  have three : (3 : ZMod p) ≠ 0 := by
    intro e
    have : (p : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast e)
    have lt := (Fact.out : p.Prime).one_lt
    rcases (Nat.dvd_prime Nat.prime_three).mp this with h' | h' <;> omega
  have s : ∑ t : ZMod p, (val χ t * psi (ZMod p) p t) ^ 3 = -1 := by
    have all : ∑ t : ZMod p, psi (ZMod p) p (t * 3) = 0 := by
      rw [GaussSums.idea (psi_ne_one (ZMod p) p), ite_eq_right three]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul, AddChar.map_zero_eq_one] at all
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), val_zero hχ, zero_mul, zero_pow three_ne_zero,
      zero_add, ← eq_neg_of_add_eq_zero_right all]
    refine sum_congr rfl fun t ht => ?_
    rw [mul_pow, ← val_pow, Diagonal.val_npow h3 (ne_of_mem_erase ht), one_mul,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
    rfl
  rw [s] at e
  change g _ χ ^ 3 = _ at e
  rw [gaussCube hχ h3] at e
  have hm : (p : ℂ) = 3 * (p / 3 : ℕ) + 1 := by
    have : p = 3 * (p / 3) + 1 := by omega
    exact_mod_cast this
  refine ⟨w - (p / 3 : ℕ) * J 1 ![χ, χ],
    hw.sub ((isIntegral_algebraMap (R := ℤ) (x := ((p / 3 : ℕ) : ℤ))).mul (hE (jacobiValue h3))) , ?_⟩
  linear_combination e - J 1 ![χ, χ] * hm
end one

/-- Steps 2 and 3 together. -/
lemma exists_representation (h : p % 3 = 1) : ∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧
    A ≡ 1 [ZMOD 3] ∧ (N p : ℤ) = p - 2 + A := by
  have d3 : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) d3 primitive
  have h3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have h1 : χ ≠ 1 := fun e => by rw [e, orderOf_one] at hχ; omega
  obtain ⟨a, b, e⟩ := jacobiValue h3
  obtain ⟨α, hα, d⟩ := congruence h h1 h3
  have num := number h h1 h3
  have abs := absolute h1 h3
  have ec : conj (J 1 ![χ, χ]) = a + b * ω ^ 2 := by rw [e, ← conj_ω]; simp
  rw [ec, e] at num abs
  obtain ⟨da, m, rfl⟩ := divide (c := a + 1) (b := b) hα (by rw [← d, e]; push_cast; ring)
  have norm : a ^ 2 - a * (3 * m) + (3 * m) ^ 2 = (p : ℤ) := by
    have : ((a ^ 2 - a * (3 * m) + (3 * m) ^ 2 : ℤ) : ℂ) = p := by
      rw [← abs]
      push_cast
      linear_combination -(3 * a * m : ℂ) * quadratic - (9 * m ^ 2 : ℂ) * cube
    exact_mod_cast this
  refine ⟨2 * a - 3 * m, m, by rw [← norm]; ring, ?_, ?_⟩
  · unfold Int.ModEq; omega
  · have : (N p : ℂ) = ((p - 2 + (2 * a - 3 * m) : ℤ) : ℂ) := by
      rw [num]; push_cast; linear_combination (3 * m : ℂ) * quadratic
    exact_mod_cast this

/-- nt.finite-equations.cubic.proof. In (b) such integers `A`, `B` exist, `N = p - 2 + A` for all
such integers, and `A` is determined. -/
theorem cubic (_hp : p ≠ 3) :
    (p ≡ 2 [MOD 3] → N p = p) ∧
    (p ≡ 1 [MOD 3] →
      (∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧ A ≡ 1 [ZMOD 3]) ∧
      (∀ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 → A ≡ 1 [ZMOD 3] → (N p : ℤ) = p - 2 + A) ∧
      ∀ A B C D : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 → A ≡ 1 [ZMOD 3] →
        4 * (p : ℤ) = C ^ 2 + 27 * D ^ 2 → C ≡ 1 [ZMOD 3] → A = C) := by
  refine ⟨remainderTwo p, fun h => ?_⟩
  obtain ⟨A, B, e, hA, hN⟩ := exists_representation p h
  exact ⟨⟨A, B, e, hA⟩, fun C D e' hC => determined p e e' hA hC ▸ hN,
    fun _ _ _ _ e hA e' hC => determined p e e' hA hC⟩

end Arche.Lessons.FiniteEquations.Cubic
