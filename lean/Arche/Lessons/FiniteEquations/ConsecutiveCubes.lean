import Arche.Lessons.FiniteEquations.Cubic

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.FiniteEquations.ConsecutiveCubes

variable (p : ℕ) [Fact p.Prime]

/-- The numbers `c` with `1 ≤ c ≤ p - 2` such that `c` and `c + 1` are both cubes modulo `p`. -/
def pairs : Finset ℕ :=
  {c ∈ Icc 1 (p - 2) | (∃ x : ZMod p, x ^ 3 = (c : ZMod p)) ∧ ∃ y : ZMod p, y ^ 3 = ((c + 1 : ℕ) : ZMod p)}

/-- The solutions of `u + v = 1` with nonzero cubes `u` and `v`. -/
def cubePairs : Finset (ZMod p × ZMod p) :=
  {t | t.1 + t.2 = 1 ∧ (t.1 ≠ 0 ∧ ∃ x, x ^ 3 = t.1) ∧ t.2 ≠ 0 ∧ ∃ y, y ^ 3 = t.2}

variable {p}

/-- Step 1. The pair `c`, `c + 1` corresponds to the solution `u = -c`, `v = c + 1`. -/
lemma correspond (h2 : 2 ≤ p) : (pairs p).card = (cubePairs p).card := by
  have zero {c : ℕ} (h : c < p) (h0 : c ≠ 0) : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => h0 (Nat.eq_zero_of_dvd_of_lt d h)
  have neg {t : ZMod p} : (∃ x, x ^ 3 = t) → ∃ x, x ^ 3 = -t := by
    rintro ⟨x, rfl⟩; exact ⟨-x, by ring⟩
  refine card_bij' (fun c _ => (-(c : ZMod p), (c : ZMod p) + 1)) (fun t _ => (-t.1).val) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc, hx, hy⟩ := mem_filter.mp hc
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hc
    push_cast at hy
    have y0 := zero (c := c + 1) (by omega) (by omega)
    push_cast at y0
    exact mem_filter.mpr ⟨mem_univ _, by ring, ⟨neg_ne_zero.mpr (zero (by omega) (by omega)), neg hx⟩, y0, hy⟩
  · intro t ht
    obtain ⟨-, e, ⟨u0, hu⟩, v0, hv⟩ := mem_filter.mp ht
    have val : ((-t.1).val : ZMod p) = -t.1 := ZMod.natCast_zmod_val _
    have ev : ((-t.1).val : ZMod p) + 1 = t.2 := by rw [val]; linear_combination -e
    have lt := ZMod.val_lt (-t.1)
    have pos : (-t.1).val ≠ 0 := (ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr u0)
    have last : (-t.1).val + 1 ≠ p := fun h => v0 (by
      rw [← ev, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self])
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [val]; exact neg hu
    · push_cast; rw [ev]; exact hv
  · intro c hc
    have := mem_Icc.mp (mem_filter.mp hc).1
    simp only [neg_neg]
    exact ZMod.val_cast_of_lt (by omega)
  · intro t ht
    have e := (mem_filter.mp ht).2.1
    refine Prod.ext ?_ ?_
    · simp
    · simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]; linear_combination -e

/-- A nonzero cube has three cube roots. -/
lemma three (h : p % 3 = 1) {t : ZMod p} (ht : t ≠ 0) (hx : ∃ x, x ^ 3 = t) :
    #{x : ZMod p | x ^ 3 = t} = 3 := by
  obtain ⟨x, rfl⟩ := hx
  have x0 : x ≠ 0 := by rintro rfl; simp at ht
  have d : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  have c := Diagonal.roots d (x ^ 3)
  rw [sum_congr rfl fun χ hχ => Diagonal.val_npow (Diagonal.mem_chars.mp hχ) x0, sum_const,
    Diagonal.card_chars d, nsmul_one] at c
  have c := Nat.cast_injective c
  convert c

/-- Step 1. Each pair of nonzero cubes comes from `3 · 3` solutions of `x³ + y³ = 1` with `xy ≠ 0`. -/
lemma nine (h : p % 3 = 1) :
    #{z : ZMod p × ZMod p | z.1 ^ 3 + z.2 ^ 3 = 1 ∧ z.1 * z.2 ≠ 0} = 9 * (cubePairs p).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z => (z.1 ^ 3, z.2 ^ 3)) (t := cubePairs p), mul_comm,
    ← smul_eq_mul, ← sum_const]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨-, e, ⟨u0, hu⟩, v0, hv⟩ := mem_filter.mp ht
    refine Eq.trans ?_ (congrArg₂ (· * ·) (three h u0 hu) (three h v0 hv))
    rw [← card_product]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
    refine ⟨fun h => h.2, fun h => ⟨⟨by rw [h.1, h.2, e], ?_⟩, h⟩⟩
    refine mul_ne_zero (fun z0 => u0 ?_) fun z0 => v0 ?_
    · rw [← h.1, z0]; simp
    · rw [← h.2, z0]; simp
  · intro z hz
    obtain ⟨-, e, z0⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, e, ⟨pow_ne_zero 3 (left_ne_zero_of_mul z0), z.1, rfl⟩,
      pow_ne_zero 3 (right_ne_zero_of_mul z0), z.2, rfl⟩

/-- Step 1. The solutions with `xy = 0` are `(0, y)` with `y³ = 1` and `(x, 0)` with `x³ = 1`. -/
lemma six (h : p % 3 = 1) :
    #{z : ZMod p × ZMod p | z.1 ^ 3 + z.2 ^ 3 = 1 ∧ z.1 * z.2 = 0} = 6 := by
  have r := three h (t := (1 : ZMod p)) one_ne_zero ⟨1, one_pow 3⟩
  have e : (univ.filter fun z : ZMod p × ZMod p => z.1 ^ 3 + z.2 ^ 3 = 1 ∧ z.1 * z.2 = 0) =
      ({0} ×ˢ univ.filter fun y => y ^ 3 = 1) ∪ (univ.filter fun x => x ^ 3 = 1) ×ˢ {0} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, mem_singleton]
    constructor
    · rintro ⟨h, h0⟩
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact Or.inl ⟨rfl, by simpa using h⟩
      · exact Or.inr ⟨by simpa using h, rfl⟩
    · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩) <;> simp [h]
  rw [e, card_union_of_disjoint, card_product, card_product, r, card_singleton]
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h h'
  simp only [mem_product, mem_singleton, mem_filter_univ] at h h'
  rw [h.1] at h'
  simp at h'

/-- Step 1. The number is `(p - 8 + A)/9`. -/
lemma number (h : p % 3 = 1) {A B : ℤ} (e : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2) (hA : A ≡ 1 [ZMOD 3]) :
    9 * ((pairs p).card : ℤ) = p - 8 + A := by
  have hN := ((Cubic.cubic p (by rintro rfl; omega)).2 h).2.1 A B e hA
  have split : Cubic.N p = 9 * (pairs p).card + 6 := by
    rw [correspond (Fact.out : p.Prime).two_le, ← nine h, ← six h, Cubic.N, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← card_filter_add_card_filter_not (fun z : ZMod p × ZMod p => z.1 * z.2 ≠ 0),
      filter_filter, filter_filter]
    simp only [not_not]
  rw [split] at hN
  push_cast at hN
  linarith

/-- Step 2. As `A² < 4p`, the number `p - 8 + A` is larger than `(√p - 4)(√p + 2)`. -/
lemma larger {A B : ℤ} (e : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2) :
    (√(p : ℝ) - 4) * (√p + 2) < p - 8 + A := by
  have s : (√(p : ℝ)) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have B0 : B ≠ 0 := by
    rintro rfl
    have e' : A * A = p * (2 * 2) := by linarith
    have pz := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    obtain ⟨m, rfl⟩ : (p : ℤ) ∣ A := (pz.dvd_or_dvd ⟨2 * 2, e'⟩).elim id id
    have e2 : (p : ℤ) * (m * m) = 2 * 2 := by
      have p0 : (p : ℤ) ≠ 0 := pz.ne_zero
      apply mul_left_cancel₀ p0; linarith
    have d2 : (p : ℤ) ∣ 2 := (pz.dvd_or_dvd ⟨m * m, e2.symm⟩).elim id id
    have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp (by exact_mod_cast d2)
    subst p2
    have hm : m * m = 2 := by push_cast at e2; linarith
    have : m ≤ 1 := by nlinarith
    have : -1 ≤ m := by nlinarith
    interval_cases m <;> omega
  have hB : 0 < B ^ 2 := by positivity
  have small : (A : ℝ) ^ 2 < (2 * √p) ^ 2 := by
    rw [mul_pow, s]
    have : A ^ 2 < 4 * (p : ℤ) := by linarith
    norm_num
    exact_mod_cast this
  have := neg_lt_of_abs_lt (abs_lt_of_sq_lt_sq small (by positivity))
  nlinarith

/-- x.nt.finite-equations.consecutive-cubes.solution. Exactly `(p - 8 + A)/9` of the numbers `c` with
`1 ≤ c ≤ p - 2` have the property that `c` and `c + 1` are cubes modulo `p`, and there are none
exactly for `p = 7` and `p = 13`. -/
theorem consecutiveCubes (p : ℕ) [Fact p.Prime] (h : p ≡ 1 [MOD 3]) (A B : ℤ)
    (e : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2) (hA : A ≡ 1 [ZMOD 3]) :
    ((pairs p).card : ℚ) = (p - 8 + A) / 9 ∧ (pairs p = ∅ ↔ p = 7 ∨ p = 13) := by
  have num := number h e hA
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (by norm_num), mul_comm]; exact_mod_cast num
  rw [← card_eq_zero]
  constructor
  · intro h0
    rw [h0] at num
    have l := larger e
    have z : (p : ℝ) - 8 + A = 0 := by exact_mod_cast num.symm
    rw [z] at l
    have r : √(p : ℝ) < 4 := by
      by_contra hr
      push Not at hr
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by linarith : (0 : ℝ) ≤ √(p : ℝ) + 2)]
    have p16 : p < 16 := by
      have : (p : ℝ) < 4 ^ 2 := (Real.sqrt_lt' (by norm_num)).mp r
      norm_num at this
      exact_mod_cast this
    have pp : p.Prime := Fact.out
    unfold Nat.ModEq at h
    interval_cases p <;> first | omega | (revert pp; norm_num)
  · have value (C D : ℤ) (e' : 4 * (p : ℤ) = C ^ 2 + 27 * D ^ 2) (hC : C ≡ 1 [ZMOD 3])
        (s : (p : ℤ) - 8 + C = 0) : (pairs p).card = 0 := by
      have := number h e' hC
      omega
    rintro (rfl | rfl)
    · exact value 1 1 (by norm_num) (by decide) (by norm_num)
    · exact value (-5) 1 (by norm_num) (by decide) (by norm_num)

end Arche.Lessons.FiniteEquations.ConsecutiveCubes
