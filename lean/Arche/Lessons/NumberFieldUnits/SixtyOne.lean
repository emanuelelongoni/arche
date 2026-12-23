import Arche.Lessons.NumberFieldUnits.RealQuadratic

/-!
Fermat's challenge: the least solution of `x² - 61y² = 1`, from the fundamental unit of `ℚ(√61)`.
The ring `O 15 = ℤ[ω]` with `ω² = ω + 15` is the ring of integers, `ω = (1+√61)/2`.
-/

open NumberField

namespace Arche.Lessons.NumberFieldUnits.SixtyOne

open RealQuadratic

local notation "s" => Real.sqrt ((61:ℕ):ℝ)

lemma sq : s^2 = 61 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
lemma s_pos : 7 < s := by nlinarith [sq, Real.sqrt_nonneg ((61:ℕ):ℝ)]

lemma prime : Nat.Prime 61 := by norm_num
lemma free : Squarefree 61 := prime.prime.squarefree
lemma notSq : ¬IsSquare 61 := notSquare (by norm_num) free

lemma hq : ((61:ℕ):ℤ) = 4*15+1 := by norm_num

/-- The number `(a + b√61)/2` for `z = (a-b)/2 + bω`. -/
lemma halves (z : O 15) : real hq z = ((2*z.re+z.im : ℤ) + (z.im:ℤ)*s)/2 := by
  rw [real_apply]; push_cast; ring

/-- The norm `(a² - 61b²)/4` of `(a + b√61)/2` is multiplicative, so it is `±1` for a unit. -/
lemma norm_eq (z : O 15) : 4*QuadraticAlgebra.norm z = (2*z.re+z.im)^2 - 61*z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma norm_unit (U : (O 15)ˣ) :
    QuadraticAlgebra.norm (U : O 15) = 1 ∨ QuadraticAlgebra.norm (U : O 15) = -1 := by
  have := congrArg QuadraticAlgebra.norm U.mul_inv
  rw [map_mul, map_one] at this
  exact Int.eq_one_or_neg_one_of_mul_eq_one this

/-- A unit of `ℤ[ω]` is a unit of the ring of integers of `K`. -/
lemma unitBack (U : (O 15)ˣ) :
    ∃ u : (𝓞 (F 61))ˣ, value (algebraMap (F 61) ℝ) u = real hq U := by
  have form (z : O 15) : ∃ w : 𝓞 (F 61), ((w : F 61) : ℝ) = real hq z := by
    have hs : s ∈ F 61 := IntermediateField.mem_adjoin_simple_self ℚ _
    have mem : real hq z ∈ F 61 := by
      rw [halves]
      exact div_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) hs)) (ofNat_mem _ 2)
    have fin : Module.Finite ℤ (O 15) := inferInstance
    have int : IsIntegral ℤ (real hq z) := (Algebra.IsIntegral.isIntegral z).map (real hq)
    have int' : IsIntegral ℤ (⟨real hq z, mem⟩ : F 61) :=
      (isIntegral_algHom_iff ((algebraMap (F 61) ℝ).toIntAlgHom) Subtype.val_injective).mp int
    exact ⟨⟨_, int'⟩, rfl⟩
  obtain ⟨a, ha⟩ := form U
  obtain ⟨b, hb⟩ := form (U⁻¹ : (O 15)ˣ)
  have E : a*b = 1 := RingOfIntegers.ext (Subtype.ext (by
    have : real hq U*real hq (U⁻¹ : (O 15)ˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [← ha, ← hb] at this
    simpa using this))
  exact ⟨⟨a, b, E, by rw [mul_comm, E]⟩, ha⟩

/-- `ε = (39 + 5√61)/2 = 17 + 5ω`, with the inverse `-(39 - 5√61)/2 = -22 + 5ω`. -/
def E : (O 15)ˣ where
  val := ⟨17, 5⟩
  inv := ⟨-22, 5⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

lemma E_value : real hq E = (39+5*s)/2 := by rw [halves]; simp [E]

lemma E_big : 1 < (39+5*s)/2 := by
  have := s_pos
  generalize s = r at *
  linarith

lemma E_norm : QuadraticAlgebra.norm (E : O 15) = -1 := by
  rw [QuadraticAlgebra.norm_def]; simp [E]

/-! ### Step 1. The fundamental unit -/

/-- A unit greater than `1` has `a, b ≥ 1`. -/
lemma bothPositive (U : (O 15)ˣ) (h : 1 < real hq U) :
    0 < 2*(U : O 15).re+(U : O 15).im ∧ 0 < (U : O 15).im := by
  have e := halves (U : O 15)
  have N := norm_eq (U : O 15)
  set a := 2*(U : O 15).re+(U : O 15).im
  set b := (U : O 15).im
  set x := real hq U
  -- the conjugate `x'` satisfies `x x' = ±1`, so `|x'| < 1`
  have P : x*(((a:ℤ):ℝ) - b*s)/2 = 1 ∨ x*(((a:ℤ):ℝ) - b*s)/2 = -1 := by
    have N' : 4*((QuadraticAlgebra.norm (U : O 15) : ℤ):ℝ) = (a:ℝ)^2-61*b^2 := by exact_mod_cast N
    have : x*(((a:ℤ):ℝ) - b*s)/2 = ((QuadraticAlgebra.norm (U : O 15) : ℤ):ℝ) := by
      rw [e]; linear_combination -N'/4 - (b:ℝ)^2/4*sq
    rw [this]
    rcases norm_unit U with h | h <;> rw [h] <;> simp
  have hx : (a:ℝ) + b*s = 2*x := by rw [e]; ring
  have small : |((a:ℝ) - b*s)/2| < 1 := by
    have : |x*((a:ℝ) - b*s)/2| = 1 := by
      rcases P with h | h <;> rw [h] <;> simp
    rw [mul_div_assoc, abs_mul, abs_of_pos (by linarith : 0 < x)] at this
    by_contra! H
    nlinarith
  obtain ⟨l, r⟩ := abs_lt.mp small
  have s0 := s_pos
  constructor
  · have : (0:ℝ) < a := by linarith
    exact_mod_cast this
  · have : 0 < (b:ℝ)*s := by linarith
    exact_mod_cast (pos_iff_pos_of_mul_pos this).mpr (by linarith)

/-- No number `61b² ± 4` with `b = 1, 2, 3, 4` is a square, so `b ≥ 5` and `a ≥ 39`. -/
lemma table {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (e : a^2 = 61*b^2+4 ∨ a^2 = 61*b^2-4) :
    39 ≤ a ∧ 5 ≤ b := by
  have b5 : 5 ≤ b := by
    by_contra! H
    have a40 : a < 32 := by rcases e with e | e <;> nlinarith
    interval_cases b <;> rcases e with e | e <;> interval_cases a <;> omega
  refine ⟨?_, b5⟩
  by_contra! H
  rcases e with e | e <;> nlinarith

/-- `ε` is the least unit greater than `1`. -/
lemma leastUnit (U : (O 15)ˣ) (h : 1 < real hq U) : real hq E ≤ real hq U := by
  obtain ⟨ha, hb⟩ := bothPositive U h
  have N := norm_eq (U : O 15)
  obtain ⟨a39, b5⟩ := table ha hb (by
    rcases norm_unit U with h | h <;> rw [h] at N
    · left; linarith
    · right; linarith)
  rw [E_value, halves]
  have a' : (39:ℝ) ≤ ((2*(U : O 15).re+(U : O 15).im : ℤ):ℝ) := by exact_mod_cast a39
  have b' : (5:ℝ) ≤ (((U : O 15).im : ℤ):ℝ) := by exact_mod_cast b5
  have := s_pos
  have := mul_le_mul_of_nonneg_right b' (Real.sqrt_nonneg ((61:ℕ):ℝ))
  generalize s = r at *
  linarith

/-- Step 1. `(39+5√61)/2` is the fundamental unit. -/
theorem fundamentalUnit : ∃ ε : (𝓞 (F 61))ˣ, value (algebraMap (F 61) ℝ) ε = (39+5*s)/2 ∧
    1 < value (algebraMap (F 61) ℝ) ε ∧ Generates ε := by
  obtain ⟨⟨η, ⟨h1, gen⟩, -⟩, -⟩ := RealQuadratic.certificate (d := 61) (by norm_num) free
  change 1 < value (algebraMap (F 61) ℝ) η at h1
  obtain ⟨ε, hε⟩ := unitBack E
  have e1 : 1 < value (algebraMap (F 61) ℝ) ε := by
    rw [hε, E_value]; exact E_big
  obtain ⟨-, -, -, A⟩ := least (algebraMap (F 61) ℝ) h1 gen e1
  obtain ⟨H, hH⟩ := unitForm (by norm_num) free hq η
  have B := leastUnit H (by rw [hH]; exact h1)
  rw [hH, ← hε] at B
  obtain rfl := value_injective (algebraMap (F 61) ℝ) (le_antisymm A B)
  exact ⟨η, by rw [hε, E_value], h1, gen⟩

/-! ### Step 2. The right power -/

lemma real_zpow (U : (O 15)ˣ) (k : ℤ) : real hq (U^k : (O 15)ˣ) = real hq U^k := by
  have := map_zpow (Units.map (real hq : O 15 →* ℝ)) U k
  exact (congrArg Units.val this).trans (Units.val_zpow_eq_zpow_val _ _)

/-- `ε² = (1523+195√61)/2`, `ε³ = 29718+3805√61`, `ε⁶ = 1766319049+226153980√61`. -/
lemma sixth : ((39+5*s)/2)^2 = (1523+195*s)/2 ∧ ((39+5*s)/2)^3 = 29718+3805*s ∧
    ((39+5*s)/2)^6 = 1766319049+226153980*s := by
  have two : ((39+5*s)/2)^2 = (1523+195*s)/2 := by linear_combination 25/4*sq
  have three : ((39+5*s)/2)^3 = 29718+3805*s := by
    rw [pow_succ, two]; linear_combination 975/4*sq
  refine ⟨two, three, ?_⟩
  rw [show 6 = 3*2 by norm_num, pow_mul, three]
  linear_combination 3805^2*sq

/-- Every solution is a power `ε^{6j}` with `j ≥ 1`. -/
theorem solutionPower {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (e : x^2-61*y^2 = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ (x:ℝ)+y*s = ((39+5*s)/2)^(6*j) := by
  obtain ⟨ε, hε, e1, gen⟩ := fundamentalUnit
  -- the solution as a unit of norm `1`
  let U : (O 15)ˣ := ⟨⟨x-y, 2*y⟩, ⟨x+y, -(2*y)⟩,
    QuadraticAlgebra.ext
      (by change (x-y)*(x+y)+15*(2*y)*(-(2*y)) = 1; linear_combination e)
      (by change (x-y)*(-(2*y))+2*y*(x+y)+1*(2*y)*(-(2*y)) = 0; ring),
    QuadraticAlgebra.ext
      (by change (x+y)*(x-y)+15*(-(2*y))*(2*y) = 1; linear_combination e)
      (by change (x+y)*(2*y)+(-(2*y))*(x-y)+1*(-(2*y))*(2*y) = 0; ring)⟩
  have hU : real hq U = x+y*s := by rw [halves]; simp [U]; ring
  have nU : QuadraticAlgebra.norm (U : O 15) = 1 := by
    rw [QuadraticAlgebra.norm_def]; simp [U]; linear_combination e
  obtain ⟨u, hu⟩ := unitBack U
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have y1 : (1:ℝ) ≤ y := by exact_mod_cast hy
  have big : 1 < value (algebraMap (F 61) ℝ) u := by rw [hu, hU]; nlinarith [s_pos]
  -- it lies in the smaller ring, and `ε` does not
  have epsNot : ¬Small 61 (value (algebraMap (F 61) ℝ) ε) := by
    rintro ⟨a, b, h⟩
    rw [hε] at h
    obtain ⟨-, H⟩ := PellFraction.compare notSq (u := 39/2-a) (v := 5/2-b) (by
      push_cast; linear_combination h)
    have : (5:ℚ) = 2*b := by linarith
    have : (5:ℤ) = 2*b := by exact_mod_cast this
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u = ε^(3*k) ∨ u = -ε^(3*k) := by
    rcases residueFive (by norm_num) free (by norm_num) gen with H | ⟨-, H⟩
    · exact absurd (H ε) epsNot
    · exact (H u).mp ⟨x, y, by rw [hu, hU]⟩
  have p : 0 < value (algebraMap (F 61) ℝ) ε := by linarith
  have hk : u = ε^(3*k) := hk.resolve_right fun h => by
    rw [h, value_neg, value_zpow] at big
    linarith [zpow_pos p (3*k)]
  have val : real hq U = real hq E^(3*k) := by rw [← hu, hk, value_zpow, hε, E_value]
  -- the norm is `(-1)^{3k}`, so `k` is even
  have ev : Even k := by
    have : U = E^(3*k) := Units.ext (real_injective notSq hq (by rw [real_zpow, val]))
    have M := congrArg (Units.map (QuadraticAlgebra.norm : O 15 →* ℤ)) this
    have m1 : Units.map (QuadraticAlgebra.norm : O 15 →* ℤ) U = 1 := Units.ext nU
    have m2 : Units.map (QuadraticAlgebra.norm : O 15 →* ℤ) E = -1 := Units.ext E_norm
    rw [map_zpow, m1, m2] at M
    by_contra ne
    have o : Odd (3*k) := by
      rw [Int.odd_mul]; exact ⟨by decide, Int.not_even_iff_odd.mp ne⟩
    rw [o.neg_one_zpow] at M
    exact absurd M (by decide)
  obtain ⟨j, rfl⟩ := ev
  have j1 : 1 ≤ j := by
    by_contra! H
    have : value (algebraMap (F 61) ℝ) ε^(3*(j+j)) ≤ value (algebraMap (F 61) ℝ) ε^(0:ℤ) :=
      zpow_le_zpow_right₀ e1.le (by omega)
    rw [zpow_zero, ← value_zpow, ← hk] at this
    linarith
  refine ⟨j.toNat, by omega, ?_⟩
  rw [← hU, val, E_value, ← zpow_natCast]
  congr 1
  push_cast
  omega

/-- The powers `ε^{6j}` with `j ≥ 1` are solutions. -/
lemma powerSolution (j : ℕ) : ∃ x y : ℤ, 1 ≤ x ∧ 0 ≤ y ∧ (1 ≤ j → 1 ≤ y) ∧ x^2-61*y^2 = 1 ∧
    (x:ℝ)+y*s = ((39+5*s)/2)^(6*j) := by
  induction j with
  | zero => exact ⟨1, 0, by simp⟩
  | succ j ih =>
    obtain ⟨x, y, hx, hy, -, e, h⟩ := ih
    refine ⟨1766319049*x+61*226153980*y, 226153980*x+1766319049*y, by linarith, by linarith,
      fun _ => by linarith, by linear_combination e, ?_⟩
    rw [show 6*(j+1) = 6*j+6 by ring, pow_add, ← h, sixth.2.2]
    push_cast
    linear_combination -226153980*(y:ℝ)*sq

/-- x.nt.units.sixty-one.solution. The fundamental unit of `ℚ(√61)` is `ε = (39+5√61)/2` with the norm
`-1`; the solutions of `x² - 61y² = 1` with `x, y ≥ 1` are given by `x + y√61 = ε^{6j}`, `j ≥ 1`; and
the least one is `x = 1766319049`, `y = 226153980`. -/
theorem certificate :
    ((∃ ε : (𝓞 (F 61))ˣ, value (algebraMap (F 61) ℝ) ε = (39+5*√((61:ℕ):ℝ))/2 ∧
        1 < value (algebraMap (F 61) ℝ) ε ∧ Generates ε) ∧
      (39+5*√((61:ℕ):ℝ))/2*((39-5*√((61:ℕ):ℝ))/2) = -1) ∧
    (∀ x y : ℤ, 1 ≤ x → 1 ≤ y →
      (x^2-61*y^2 = 1 ↔ ∃ j : ℕ, 1 ≤ j ∧ (x:ℝ)+y*√((61:ℕ):ℝ) = ((39+5*√((61:ℕ):ℝ))/2)^(6*j))) ∧
    ((1766319049:ℤ)^2-61*226153980^2 = 1 ∧
      ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → x^2-61*y^2 = 1 → 1766319049 ≤ x ∧ 226153980 ≤ y) := by
  refine ⟨⟨fundamentalUnit, by linear_combination -25/4*sq⟩, fun x y hx hy =>
    ⟨solutionPower hx hy, ?_⟩, by norm_num, fun x y hx hy e => ?_⟩
  · rintro ⟨j, -, h⟩
    obtain ⟨x', y', -, -, -, e, h'⟩ := powerSolution j
    obtain ⟨a, b⟩ := PellFraction.compare notSq (u := x-x') (v := y-y') (by
      push_cast; linear_combination h - h')
    have a' : x = x' := by exact_mod_cast sub_eq_zero.mp a
    have b' : y = y' := by exact_mod_cast sub_eq_zero.mp b
    rw [a', b', e]
  · obtain ⟨j, j1, h⟩ := solutionPower hx hy e
    have L : 1766319049+226153980*s ≤ (x:ℝ)+y*s := by
      rw [h, ← sixth.2.2]
      exact pow_le_pow_right₀ (E_big.le) (by omega)
    have hy' : 226153980 ≤ y := by
      by_contra! H
      have hx' : x < 1766319049 := by nlinarith
      have : (x:ℝ) < 1766319049 := by exact_mod_cast hx'
      have : (y:ℝ) < 226153980 := by exact_mod_cast H
      nlinarith [s_pos]
    exact ⟨by nlinarith, hy'⟩

end Arche.Lessons.NumberFieldUnits.SixtyOne
