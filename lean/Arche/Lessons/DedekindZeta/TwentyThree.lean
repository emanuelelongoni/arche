import Arche.Lessons.DedekindZeta.FiniteSums
import Arche.Lessons.DedekindZeta.SharedFields
import Arche.Lessons.DedekindZeta.Count
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.Real.Pi.Bounds

/-! The field `ℚ(√-23)`: `nt.dedekind-zeta.eg-twenty-three`. -/

namespace Arche.Lessons.DedekindZeta.TwentyThree
open NumberField Module Ideal Finset Units Filter
open Arche.Lessons.AnalyticPrimes
open Arche.Lessons.DedekindZeta.SharedQuadratic Arche.Lessons.DedekindZeta.SharedFields
open scoped Topology nonZeroDivisors LSeries.notation
noncomputable section

/-- The number of the ideals with the norm `n` is `∑ χ(k)` over the divisors `k` of `n`, because
`ζ_K(s) = ζ(s) L(s, χ)`. -/
theorem ideals {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2) {n : ℕ} (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℤ) = ∑ k ∈ n.divisors, chi K k := by
  obtain ⟨χ, hχ, -⟩ := (Quadratic.quadratic K h2).2.2.2.1
  have zeta := ((Quadratic.quadratic K h2).2.2.2.2 χ hχ).2.2.2.2.1
  let f : ℕ → ℂ := fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have two : 1 < (2 : ℂ).re := by norm_num
  have sf : LSeriesSummable f 2 := by
    by_contra h
    exact ((Euler.euler K).2.1 2 two).2 (tsum_eq_zero_of_not_summable h)
  have sg (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have sχ (s : ℂ) (hs : 1 < s.re) : LSeriesSummable ↗χ s := (Characters.product χ hs).1
  have key := LSeries.eq_of_LSeries_eventually_eq (f := f) (g := ↗χ ⍟ 1)
    (sf.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (((sχ 2 two).convolution (sg 2 two)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (by
      filter_upwards [eventually_gt_atTop 1] with x hx
      have hx' : 1 < (x : ℂ).re := by simpa using hx
      rw [LSeries_convolution' (sχ _ hx') (sg _ hx'), LSeries_one_eq_riemannZeta hx', mul_comm]
      exact zeta x hx') hn.ne'
  rw [LSeries.convolution_def] at key
  have e : ∑ p ∈ n.divisorsAntidiagonal, χ (p.1 : ZMod _) * (1 : ℕ → ℂ) p.2 =
      ((∑ k ∈ n.divisors, chi K k : ℤ) : ℂ) := by
    simp only [Pi.one_apply, mul_one]
    rw [Nat.sum_divisorsAntidiagonal (fun k _ => χ (k : ZMod _))]
    push_cast
    exact sum_congr rfl fun k hk => hχ k (Nat.pos_of_mem_divisors hk)
  have : ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℤ) : ℂ) =
      ((∑ k ∈ n.divisors, chi K k : ℤ) : ℂ) := by rw [← e, Int.cast_natCast]; exact key
  exact Int.cast_injective this

/-- The squares modulo `23` in the list of the atom. -/
def squares : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- Every class that is not `0` is a square or `5` times a square. -/
lemma table : ∀ n ∈ (Icc 1 22 : Finset ℕ), ∃ s ∈ (Icc 1 22 : Finset ℕ),
    ((n : ZMod 23) = ((if n ∈ squares then 1 else 5 : ℕ) : ZMod 23) * (s : ZMod 23) * s) := by
  decide

section
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2) {x : K} (hx : x ^ 2 = -23)
include h2 hx

lemma discr_eq : discr K = -23 := by
  refine discr_unique h2 (z := x) ?_ ?_ (by rw [hx]; norm_num)
  · rw [Int.isFundamentalDiscr_iff_squarefree]
    refine .inl ⟨by norm_num, ?_⟩
    rw [← Int.squarefree_natAbs]
    exact (by norm_num : Nat.Prime 23).squarefree
  · rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]

/-- The character has real values and is not principal: `1` at the squares and `-1` at the
other classes. -/
lemma values {n : ℕ} (h0 : 0 < n) (h1 : n < 23) : chi K n = if n ∈ squares then 1 else -1 := by
  have hD := discr_eq h2 hx
  obtain ⟨χ, hχ, -⟩ := (Quadratic.quadratic K h2).2.2.2.1
  have ne1 := ((Quadratic.quadratic K h2).2.2.2.2 χ hχ).2.1
  have m23 : (discr K).natAbs = 23 := by rw [hD]; rfl
  have unit := fun {k : ℕ} (h0 : 0 < k) (h1 : k < 23) => unit_values h2 (n := k) h0 (by
    rw [m23]; exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (Nat.not_dvd_of_pos_of_lt h0 h1)).symm)
  have hu : ∀ k : ℕ, 0 < k → χ (k : ZMod _) = chi K k := hχ
  clear hχ
  generalize (discr K).natAbs = m at χ ne1 hu m23
  subst m23
  -- a class `a s²` has the value `χ(a)`
  have sq (a n s : ℕ) (ha : 0 < a) (hn : 0 < n) (hs : 0 < s) (hs' : s < 23)
      (e : (n : ZMod 23) = a * s * s) : chi K n = chi K a := by
    have : ((chi K n : ℤ) : ℂ) = ((chi K a * chi K s * chi K s : ℤ) : ℂ) := by
      push_cast
      rw [← hu n hn, ← hu a ha, ← hu s hs, e, map_mul, map_mul]
    have := Int.cast_injective this
    rcases unit hs hs' with h | h <;> rw [this, h] <;> ring
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have val : ∀ n : ℕ, 0 < n → n < 23 → chi K n = if n ∈ squares then 1 else chi K 5 := by
    intro n h0 h1
    obtain ⟨s, hs, e⟩ := table n (by simp; omega)
    simp only [mem_Icc] at hs
    split_ifs at e ⊢ with h
    · rw [sq 1 n s (by norm_num) h0 (by omega) (by omega) e, chi_one]
    · exact sq 5 n s (by norm_num) h0 (by omega) (by omega) e
  have five : chi K 5 = -1 := by
    refine (unit (by norm_num) (by norm_num)).resolve_left fun h => ne1 ?_
    refine MulChar.ext fun u => ?_
    rw [MulChar.one_apply_coe]
    have hv : ((u : ZMod 23).val : ZMod 23) = u := ZMod.natCast_zmod_val _
    have v0 : 0 < (u : ZMod 23).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact u.ne_zero
    rw [← hv, hu _ v0, val _ v0 (ZMod.val_lt _), h, ite_self, Int.cast_one]
  rw [val n h0 h1, five]

lemma sum_a : ∑ a ∈ (Icc 1 22 : Finset ℕ), (a : ℤ) * chi K a = -69 := by
  rw [sum_congr rfl fun a ha => by
    rw [values h2 hx (n := a) (by simp at ha; omega) (by simp at ha; omega)]]
  decide

lemma sum_b : ∑ a ∈ Icc 1 22 with 2 * a < 23, chi K a = 3 := by
  rw [sum_congr rfl fun a ha => by
    rw [values h2 hx (n := a) (by simp at ha; omega) (by simp at ha; omega)]]
  decide
end

/-- nt.dedekind-zeta.eg-twenty-three. For every quadratic field `K` that contains a square root
of `-23`: the discriminant, the roots of unity, the character, the class number by both finite
sums, the value `L(1, χ)` as the mean number of ideals, and the numbers of ideals. -/
theorem twenty_three (K : Type*) [Field K] [NumberField K] (h2 : finrank ℚ K = 2) (x : K)
    (hx : x ^ 2 = -23) :
    discr K = -23 ∧ torsionOrder K = 2 ∧
    -- the character
    (∀ n ∈ (Icc 1 22 : Finset ℕ), (IsSquare (n : ZMod 23) ↔ n ∈ squares) ∧
      chi K n = if n ∈ squares then 1 else -1) ∧
    -- the class number by part (b) and by part (a) of the theorem on finite sums
    (∑ a ∈ Icc 1 22 with 2 * a < 23, chi K a = 3 ∧ (classNumber K : ℚ) = 2 / (2 * 1) * |3|) ∧
    (∑ a ∈ (Icc 1 22 : Finset ℕ), (a : ℤ) * chi K a = -69 ∧ (classNumber K : ℚ) = 2 / (2 * 23) * |-69|) ∧
    classNumber K = 3 ∧
    -- the value at `1`
    (∀ χ : DirichletCharacter ℂ (discr K).natAbs, (∀ n : ℕ, 0 < n → χ n = chi K n) →
      χ.LFunction 1 = ((3 * Real.pi / √23 : ℝ) : ℂ)) ∧
    |3 * Real.pi / √23 - 1.965| < 0.0005 ∧
    Tendsto (fun x : ℝ => (Nat.card {I : (Ideal (𝓞 K))⁰ //
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x) atTop (𝓝 (3 * Real.pi / √23)) ∧
    -- the ideals
    (∀ n : ℕ, 0 < n → (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℤ) =
      ∑ k ∈ n.divisors, chi K k) ∧
    (List.range' 1 10).map (fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) =
      [1, 2, 2, 3, 0, 4, 0, 4, 3, 0] ∧
    ∑ n ∈ Icc 1 10, Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = 19 := by
  have hD := discr_eq h2 hx
  have m23 : (discr K).natAbs = 23 := by rw [hD]; rfl
  obtain ⟨a, b, c⟩ := FiniteSums.finite_sums K h2 (by rw [hD]; norm_num)
  have w := (c (by rw [m23]; norm_num)).1
  have sa := sum_a h2 hx
  have sb := sum_b h2 hx
  have c2 : chi K 2 = 1 := by rw [values h2 hx (by norm_num) (by norm_num)]; rfl
  have a' : (classNumber K : ℚ) = 2 / (2 * 23) * |-69| := by
    rw [m23, w, show ∑ a ∈ (Icc 1 (23 - 1) : Finset ℕ), (a : ℚ) * chi K a = ((-69 : ℤ) : ℚ) by
      rw [← sa]; push_cast; rfl] at a
    rw [a]; norm_num
  have b' : (classNumber K : ℚ) = 2 / (2 * 1) * |3| := by
    rw [m23, w, c2, show ∑ a ∈ Icc 1 (23 - 1) with 2 * a < 23, (chi K a : ℚ) = ((3 : ℤ) : ℚ) by
      rw [← sb]; push_cast; rfl] at b
    rw [b]; norm_num
  have h : classNumber K = 3 := by
    have : (classNumber K : ℚ) = 3 := by rw [b']; norm_num
    exact_mod_cast this
  have s23 : |((-23 : ℤ) : ℝ)| = 23 := by norm_num
  have num (n k : ℕ) (hn : 0 < n)
      (e : ∑ d ∈ n.divisors, (if d ∈ squares then 1 else -1 : ℤ) = k) (h23 : n < 23) :
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = k := by
    have := ideals h2 hn
    rw [sum_congr rfl fun d hd => values h2 hx (Nat.pos_of_mem_divisors hd)
      ((Nat.divisor_le hd).trans_lt h23), e] at this
    exact_mod_cast this
  have n2 := num 2 2 (by norm_num) (by decide) (by norm_num)
  have n3 := num 3 2 (by norm_num) (by decide) (by norm_num)
  have n4 := num 4 3 (by norm_num) (by decide) (by norm_num)
  have n5 := num 5 0 (by norm_num) (by decide) (by norm_num)
  have n6 := num 6 4 (by norm_num) (by decide) (by norm_num)
  have n7 := num 7 0 (by norm_num) (by decide) (by norm_num)
  have n8 := num 8 4 (by norm_num) (by decide) (by norm_num)
  have n9 := num 9 3 (by norm_num) (by decide) (by norm_num)
  have n10 := num 10 0 (by norm_num) (by decide) (by norm_num)
  refine ⟨hD, w, fun n hn => ⟨?_, ?_⟩, ⟨sb, b'⟩, ⟨sa, a'⟩, h, fun χ hχ => ?_, ?_, ?_,
    fun n hn => ideals h2 hn, ?_, ?_⟩
  · revert n; decide
  · simp only [mem_Icc] at hn
    exact values h2 hx (by omega) (by omega)
  · rw [((Quadratic.quadratic K h2).2.2.2.2 χ hχ).2.2.2.2.2.2 (by rw [hD]; norm_num), hD, h, w, s23]
    congr 1; push_cast; ring
  · have p1 := Real.pi_gt_d6
    have p2 := Real.pi_lt_d6
    have r1 : (4.7958 : ℝ) < √23 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have r2 : √23 < (4.7959 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have r0 : 0 < √(23 : ℝ) := by linarith
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ r0]; norm_num; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ r0]; norm_num; linarith
  · have lim := (Count.count K).2
    obtain ⟨r1, r2⟩ := Quadratic.places_neg h2 (by rw [hD]; norm_num)
    rw [r1, r2, Quadratic.regulator_neg h2 (by rw [hD]; norm_num), hD, h, w, s23] at lim
    convert lim using 2
    push_cast; ring
  · simp [List.range', n2, n3, n4, n5, n6, n7, n8, n9, n10]
  · simp [sum_Icc_succ_top, n2, n3, n4, n5, n6, n7, n8, n9, n10]

end
end Arche.Lessons.DedekindZeta.TwentyThree
