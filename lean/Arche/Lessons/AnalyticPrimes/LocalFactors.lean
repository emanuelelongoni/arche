import Mathlib

/-! Step 1 of nt.analytic.l-one.proof-by-all-characters: the coefficients of the product of
the series of all characters modulo q. The proof is finished in `LOneAll.lean`. -/

namespace Arche.Lessons.AnalyticPrimes.LocalFactors
open Finset
open scoped ComplexOrder PowerSeries
noncomputable section

variable {q : ℕ} [NeZero q]

/-- The value of a character at a fixed unit, as a homomorphism on the characters. -/
private def ev (u : (ZMod q)ˣ) : DirichletCharacter ℂ q →* ℂˣ where
  toFun ψ := MulChar.toUnitHom ψ u
  map_one' := by ext; simp
  map_mul' ψ φ := by ext; simp

omit [NeZero q] in
private lemma ev_coe (u : (ZMod q)ˣ) (ψ : DirichletCharacter ℂ q) :
    ((ev u ψ : ℂˣ) : ℂ) = ψ u := MulChar.coe_toUnitHom ψ u

/-- nt.analytic.l-one.proof-by-all-characters, step 1. The values at u are exactly the
roots of unity of order dividing the order f of u, and each appears for m/f characters. -/
theorem multiplicity (u : (ZMod q)ˣ) :
    univ.image (fun ψ : DirichletCharacter ℂ q => ψ u) =
      Polynomial.nthRootsFinset (orderOf u) (1 : ℂ) ∧
    ∀ ζ ∈ univ.image (fun ψ : DirichletCharacter ℂ q => ψ u),
      #{ψ : DirichletCharacter ℂ q | ψ u = ζ} = Fintype.card (ZMod q)ˣ / orderOf u := by
  classical
  set f := orderOf u
  have hf : 0 < f := orderOf_pos u
  set A := univ.image (fun ψ : DirichletCharacter ℂ q => ψ u)
  have sub : A ⊆ Polynomial.nthRootsFinset f (1 : ℂ) := by
    intro ζ hζ
    obtain ⟨ψ, -, rfl⟩ := mem_image.mp hζ
    rw [Polynomial.mem_nthRootsFinset hf, ← map_pow, ← Units.val_pow_eq_pow_val,
      pow_orderOf_eq_one, Units.val_one, map_one]
  have cardRoots : #(Polynomial.nthRootsFinset f (1 : ℂ)) = f :=
    (Complex.isPrimitiveRoot_exp f hf.ne').card_nthRootsFinset
  have cardA : Nat.card (ev u).range = #A := by
    have : A = (univ.image (ev u)).image (fun z : ℂˣ => (z : ℂ)) := by
      rw [image_image]
      exact image_congr fun ψ _ => (ev_coe u ψ).symm
    rw [this, card_image_of_injective _ Units.val_injective,
      ← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]
    rfl
  have big : f ≤ #A := by
    apply Nat.le_of_dvd (card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ 1)⟩)
    apply orderOf_dvd_of_pow_eq_one
    by_contra hne
    obtain ⟨ψ, hψ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
      (a := ((u ^ #A : (ZMod q)ˣ) : ZMod q)) (fun h => hne (Units.val_eq_one.mp h))
    apply hψ
    have : (⟨ev u ψ, ψ, rfl⟩ : (ev u).range) ^ #A = 1 := by rw [← cardA, pow_card_eq_one']
    have := congrArg (fun z : (ev u).range => ((z : ℂˣ) : ℂ)) this
    simpa [ev_coe] using this
  have eq : A = Polynomial.nthRootsFinset f (1 : ℂ) :=
    eq_of_subset_of_card_le sub (by rw [cardRoots]; exact big)
  refine ⟨eq, ?_⟩
  have fib (ζ : ℂ) (hζ : ζ ∈ A) : #{ψ : DirichletCharacter ℂ q | ψ u = ζ} =
      #{ψ : DirichletCharacter ℂ q | ψ u = 1} := by
    obtain ⟨φ, -, rfl⟩ := mem_image.mp hζ
    have := MonoidHom.card_fiber_eq_of_mem_range (ev u) (x := ev u φ) (y := 1) ⟨φ, rfl⟩ ⟨1, map_one _⟩
    simpa only [Units.ext_iff, ev_coe, Units.val_one] using this
  have total : Fintype.card (ZMod q)ˣ = f * #{ψ : DirichletCharacter ℂ q | ψ u = 1} := by
    rw [← Nat.card_eq_fintype_card, ← MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (ZMod q) ℂ,
      Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_image (fun ψ : DirichletCharacter ℂ q => ψ u),
      sum_congr rfl fib, sum_const, smul_eq_mul]
    congr 1
    exact (congrArg card eq).trans cardRoots
  intro ζ hζ
  rw [fib ζ hζ, total, Nat.mul_div_cancel_left _ hf]

/-- The geometric series with ratio c. -/
def geom (c : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun k => c ^ k

lemma geom_mul (c : ℂ) : geom c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  cases n with
  | zero => simp [geom]
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, mul_comm (geom c), PowerSeries.coeff_C_mul]
    simp [geom, pow_succ', PowerSeries.coeff_one]

/-- The series in the f-th power of the variable. -/
def geomPow (f : ℕ) : ℂ⟦X⟧ := PowerSeries.mk fun k => if f ∣ k then 1 else 0

lemma geomPow_mul {f : ℕ} (hf : 0 < f) : geomPow f * (1 - PowerSeries.X ^ f) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [geomPow, PowerSeries.coeff_mk]
  by_cases h : f ≤ n
  · rw [ite_eq_left h, ite_eq_right (show n ≠ 0 by omega)]
    simp [Nat.dvd_sub_iff_left h dvd_rfl]
  · rw [ite_eq_right h, sub_zero]
    congr 1
    exact propext ⟨fun hd => by_contra fun hn => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd),
      fun hn => hn ▸ dvd_zero f⟩

/-- nt.analytic.l-one.proof-by-all-characters, step 1. The local factor at a prime
that does not divide q. -/
theorem localProduct (u : (ZMod q)ˣ) :
    ∏ ψ : DirichletCharacter ℂ q, geom (ψ u) =
      geomPow (orderOf u) ^ (Fintype.card (ZMod q)ˣ / orderOf u) := by
  classical
  have hf : 0 < orderOf u := orderOf_pos u
  obtain ⟨roots, mult⟩ := multiplicity u
  have poly : ∏ ζ ∈ Polynomial.nthRootsFinset (orderOf u) (1 : ℂ),
      (1 - Polynomial.C ζ * Polynomial.X) = (1 - Polynomial.X ^ orderOf u : Polynomial ℂ) := by
    apply Polynomial.funext
    intro x
    have := (Complex.isPrimitiveRoot_exp _ hf.ne').pow_sub_pow_eq_prod_sub_mul 1 x hf
    simpa [Polynomial.eval_prod] using this.symm
  have series : ∏ ζ ∈ Polynomial.nthRootsFinset (orderOf u) (1 : ℂ),
      (1 - PowerSeries.C ζ * PowerSeries.X) = (1 - PowerSeries.X ^ orderOf u : ℂ⟦X⟧) := by
    simpa using congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) poly
  have den : ∏ ψ : DirichletCharacter ℂ q, (1 - PowerSeries.C (ψ u) * PowerSeries.X) =
      (1 - PowerSeries.X ^ orderOf u : ℂ⟦X⟧) ^ (Fintype.card (ZMod q)ˣ / orderOf u) := by
    rw [prod_comp (fun ζ : ℂ => (1 - PowerSeries.C ζ * PowerSeries.X : ℂ⟦X⟧))
      (fun ψ : DirichletCharacter ℂ q => ψ u), prod_congr rfl
      (fun ζ hζ => by rw [mult ζ hζ]), prod_pow, roots, series]
  have a : (∏ ψ : DirichletCharacter ℂ q, geom (ψ u)) *
      (1 - PowerSeries.X ^ orderOf u : ℂ⟦X⟧) ^ (Fintype.card (ZMod q)ˣ / orderOf u) = 1 := by
    rw [← den, ← prod_mul_distrib]
    exact prod_eq_one fun ψ _ => geom_mul _
  have b : (1 - PowerSeries.X ^ orderOf u : ℂ⟦X⟧) ^ (Fintype.card (ZMod q)ˣ / orderOf u) *
      geomPow (orderOf u) ^ (Fintype.card (ZMod q)ˣ / orderOf u) = 1 := by
    rw [← mul_pow, mul_comm, geomPow_mul hf, one_pow]
  exact left_inv_eq_right_inv a b

/-- Expanding the power gives nonnegative coefficients, at least one at multiples of f. -/
lemma expand (f t : ℕ) (n : ℕ) : 0 ≤ PowerSeries.coeff n (geomPow f ^ t) ∧
    (0 < t → f ∣ n → 1 ≤ PowerSeries.coeff n (geomPow f ^ t)) := by
  have base (n : ℕ) : 0 ≤ PowerSeries.coeff n (geomPow f) := by
    simp only [geomPow, PowerSeries.coeff_mk]; split <;> simp
  induction t generalizing n with
  | zero => simp only [pow_zero, PowerSeries.coeff_one, lt_irrefl, false_imp_iff, and_true]
            split <;> simp
  | succ t ih =>
    have nn (x : ℕ × ℕ) (_ : x ∈ antidiagonal n) :
        0 ≤ PowerSeries.coeff x.1 (geomPow f ^ t) * PowerSeries.coeff x.2 (geomPow f) :=
      mul_nonneg (ih x.1).1 (base x.2)
    rw [pow_succ, PowerSeries.coeff_mul]
    refine ⟨sum_nonneg nn, fun _ hd => ?_⟩
    refine le_trans (le_of_eq ?_) (single_le_sum nn (show (0, n) ∈ antidiagonal n by simp))
    simp [geomPow, hd]

/-- The coefficients of the product of all the series. -/
def a (q : ℕ) [NeZero q] : ArithmeticFunction ℂ :=
  ∏ ψ : DirichletCharacter ℂ q, toArithmeticFunction (fun n => ψ n)

/-- The coefficients at the powers of a prime, as a power series. -/
private def at' {p : ℕ} (hp : p.Prime) : ArithmeticFunction ℂ →* ℂ⟦X⟧ where
  toFun g := PowerSeries.mk fun k => g (p ^ k)
  map_one' := by
    ext n
    simp [ArithmeticFunction.one_apply, PowerSeries.coeff_one, hp.one_lt.ne']
  map_mul' g h := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => g x * h y), Nat.sum_divisors_prime_pow hp,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i hi
    simp only [PowerSeries.coeff_mk]
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

private lemma local' {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a q (p ^ k) = PowerSeries.coeff k (∏ ψ : DirichletCharacter ℂ q, geom (ψ p)) := by
  have : at' hp (a q) = ∏ ψ : DirichletCharacter ℂ q, geom (ψ p) := by
    rw [a, map_prod]
    refine prod_congr rfl fun ψ _ => ?_
    ext n
    simp [at', geom, toArithmeticFunction, hp.ne_zero]
  rw [← this]
  simp [at']

private lemma localBound {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 ≤ a q (p ^ k) ∧
    (p.Coprime q → Fintype.card (ZMod q)ˣ ∣ k → 1 ≤ a q (p ^ k)) := by
  rw [local' hp]
  by_cases hq : p.Coprime q
  · have e := localProduct (ZMod.unitOfCoprime p hq)
    rw [ZMod.coe_unitOfCoprime] at e
    rw [e]
    have ex := expand (orderOf (ZMod.unitOfCoprime p hq))
      (Fintype.card (ZMod q)ˣ / orderOf (ZMod.unitOfCoprime p hq)) k
    exact ⟨ex.1, fun _ hd => ex.2 (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card)
      (orderOf_pos _)) (orderOf_dvd_card.trans hd)⟩
  · have z (ψ : DirichletCharacter ℂ q) : geom (ψ p) = 1 := by
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])]
      ext n
      simp [geom, PowerSeries.coeff_one, zero_pow_eq]
    refine ⟨?_, fun h => absurd h hq⟩
    rw [prod_congr rfl fun ψ _ => z ψ, prod_const_one, PowerSeries.coeff_one]
    split <;> simp

/-- nt.analytic.l-one.proof-by-all-characters, step 1. The coefficients of the product are
nonnegative, and at least one at the m-th powers of the numbers coprime to q. -/
theorem coefficients (q : ℕ) [NeZero q] : (∀ n, 0 ≤ a q n) ∧
    ∀ k : ℕ, 0 < k → k.Coprime q → 1 ≤ a q (k ^ Fintype.card (ZMod q)ˣ) := by
  have mult : (a q).IsMultiplicative :=
    prod_induction _ ArithmeticFunction.IsMultiplicative (fun _ _ h g => h.mul g)
      ArithmeticFunction.isMultiplicative_one
      fun ψ _ => DirichletCharacter.isMultiplicative_toArithmeticFunction ψ
  constructor
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [mult.multiplicative_factorization _ hn]
    exact prod_nonneg fun p hp => (localBound (Nat.prime_of_mem_primeFactors hp) _).1
  intro k hk hc
  rw [mult.multiplicative_factorization _ (pow_ne_zero _ hk.ne')]
  refine one_le_prod₀ fun p hp => ?_
  have pr := Nat.prime_of_mem_primeFactors hp
  refine (localBound pr _).2
    (hc.coprime_dvd_left (pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))) ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

end
end Arche.Lessons.AnalyticPrimes.LocalFactors
