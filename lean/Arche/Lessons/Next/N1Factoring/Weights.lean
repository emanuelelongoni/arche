import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# Gauss's lemma on a slope
-/

namespace Arche.Lessons.Next.N1Factoring.Weights

open Polynomial

/-- A valuation `v : K → ℤ ∪ {∞}`, by exactly the three conditions of the atom. -/
structure Val (K : Type*) [Field K] where
  /-- the value -/
  v : K → WithTop ℤ
  eq_top : ∀ a, v a = ⊤ ↔ a = 0
  mul : ∀ a b, v (a * b) = v a + v b
  add : ∀ a b, min (v a) (v b) ≤ v (a + b)

namespace Val

variable {K : Type*} [Field K] (V : Val K)

/-- The value of a nonzero element as a whole number (and `0` for the element `0`). -/
def ord (a : K) : ℤ := (V.v a).untopD 0

theorem coe_ord {a : K} (ha : a ≠ 0) : ((V.ord a : ℤ) : WithTop ℤ) = V.v a := by
  have h : V.v a ≠ ⊤ := fun h => ha ((V.eq_top a).1 h)
  lift V.v a to ℤ using h with n hn
  simp [ord, ← hn]

theorem ord_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : V.ord (a * b) = V.ord a + V.ord b := by
  have h := V.mul a b
  rw [← V.coe_ord ha, ← V.coe_ord hb, ← V.coe_ord (mul_ne_zero ha hb)] at h
  exact_mod_cast h

/-- First fact: `v(1) = 0`, since `v(1) = 2 v(1)`. -/
theorem ord_one : V.ord 1 = 0 := by
  have h := V.ord_mul (one_ne_zero (α := K)) one_ne_zero
  rw [mul_one] at h
  omega

/-- First fact: `v(-1) = 0`, since `2 v(-1) = v(1)`. -/
theorem ord_neg_one : V.ord (-1) = 0 := by
  have h0 : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h := V.ord_mul h0 h0
  rw [neg_one_mul, neg_neg, V.ord_one] at h
  omega

theorem v_neg (a : K) : V.v (-a) = V.v a := by
  have h : V.v (-1) = 0 := by
    rw [← V.coe_ord (neg_ne_zero.2 one_ne_zero), V.ord_neg_one]; rfl
  rw [← neg_one_mul, V.mul, h, zero_add]

/-- Second fact: if `v(a) < v(b)`, then `v(a + b) = v(a)`. -/
theorem v_add_of_lt {a b : K} (h : V.v a < V.v b) : V.v (a + b) = V.v a := by
  have h1 : V.v a ≤ V.v (a + b) := by simpa [min_eq_left h.le] using V.add a b
  by_contra hne
  have h2 : V.v a < V.v (a + b) := lt_of_le_of_ne h1 (Ne.symm hne)
  have h3 := V.add (a + b) (-b)
  rw [V.v_neg, add_neg_cancel_right] at h3
  exact absurd h3 (not_le.2 (lt_min h2 h))

/-- A valuation from whole numbers given on the nonzero elements. -/
noncomputable def ofInt (o : K → ℤ) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    (ha : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (o a) (o b) ≤ o (a + b)) : Val K := by
  classical
  exact
  { v := fun a => if a = 0 then ⊤ else (o a : WithTop ℤ)
    eq_top := fun a => by by_cases h : a = 0 <;> simp [h]
    mul := fun a b => by
      by_cases h : a = 0
      · simp [h]
      by_cases h' : b = 0
      · simp [h']
      simp only [h, h', mul_ne_zero h h', ite_false, hm a b h h', WithTop.coe_add]
    add := fun a b => by
      by_cases h : a = 0
      · simp [h]
      by_cases h' : b = 0
      · simp [h']
      by_cases h'' : a + b = 0
      · simp [h'']
      simp only [h, h', h'', ite_false]
      exact_mod_cast ha a b h h' h'' }

theorem ofInt_ord (o : K → ℤ) (hm ha) {a : K} (h : a ≠ 0) : (ofInt o hm ha).ord a = o a := by
  simp [ord, ofInt, h]

/-- The weight `w_s(f) = min {v(aᵢ) + s i : aᵢ ≠ 0}` of a polynomial `f ≠ 0`. -/
noncomputable def weight (s : ℝ) (f : K[X]) (hf : f ≠ 0) : ℝ :=
  f.support.inf' (support_nonempty.2 hf) fun i => (V.ord (f.coeff i) : ℝ) + s * i

theorem weight_le (s : ℝ) {f : K[X]} (hf : f ≠ 0) {i : ℕ} (hi : f.coeff i ≠ 0) :
    V.weight s f hf ≤ V.ord (f.coeff i) + s * i :=
  Finset.inf'_le _ (mem_support_iff.2 hi)

theorem le_weight (s : ℝ) {f : K[X]} (hf : f ≠ 0) {r : ℝ}
    (h : ∀ i, f.coeff i ≠ 0 → r ≤ V.ord (f.coeff i) + s * i) : r ≤ V.weight s f hf :=
  Finset.le_inf' _ _ fun i hi => h i (mem_support_iff.1 hi)

/-- There is a least index at which the minimum is reached. -/
theorem first (s : ℝ) {f : K[X]} (hf : f ≠ 0) : ∃ i, f.coeff i ≠ 0 ∧
    (V.ord (f.coeff i) : ℝ) + s * i = V.weight s f hf ∧
    ∀ j < i, f.coeff j ≠ 0 → V.weight s f hf < V.ord (f.coeff j) + s * j := by
  classical
  have hex : ∃ i, f.coeff i ≠ 0 ∧ (V.ord (f.coeff i) : ℝ) + s * i = V.weight s f hf := by
    obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hf)
      fun i => (V.ord (f.coeff i) : ℝ) + s * i
    exact ⟨i, mem_support_iff.1 hi, h.symm⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj h0 => ?_⟩
  exact lt_of_le_of_ne (V.weight_le s hf h0) fun h => Nat.find_min hex hj ⟨h0, h.symm⟩

/-- The valuation of a sum is at least the least valuation of its terms. -/
theorem sum_le {ι : Type*} (S : Finset ι) (x : ι → K) (r : ℝ)
    (h : ∀ i ∈ S, x i ≠ 0 → r ≤ V.ord (x i)) (h0 : ∑ i ∈ S, x i ≠ 0) :
    r ≤ V.ord (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at h0 ⊢
    have hS := fun h' => ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) h'
    have hx := h a (Finset.mem_insert_self a S)
    by_cases h1 : x a = 0
    · rw [h1, zero_add] at h0 ⊢; exact hS h0
    by_cases h2 : ∑ i ∈ S, x i = 0
    · rw [h2, add_zero]; exact hx h1
    have h3 := V.add (x a) (∑ i ∈ S, x i)
    rw [← V.coe_ord h1, ← V.coe_ord h2, ← V.coe_ord h0] at h3
    have h4 : min (V.ord (x a)) (V.ord (∑ i ∈ S, x i)) ≤ V.ord (x a + ∑ i ∈ S, x i) := by
      exact_mod_cast h3
    rcases min_le_iff.1 h4 with h5 | h5
    · exact (hx h1).trans (by exact_mod_cast h5)
    · exact (hS h2).trans (by exact_mod_cast h5)

/-- The same with a strict inequality. -/
theorem lt_sum {ι : Type*} (S : Finset ι) (x : ι → K) (r : ℝ)
    (h : ∀ i ∈ S, x i ≠ 0 → r < V.ord (x i)) (h0 : ∑ i ∈ S, x i ≠ 0) :
    r < V.ord (∑ i ∈ S, x i) := by
  have h1 : ((⌊r⌋ + 1 : ℤ) : ℝ) ≤ V.ord (∑ i ∈ S, x i) :=
    V.sum_le S x _ (fun i hi hx => by exact_mod_cast Int.floor_lt.2 (h i hi hx)) h0
  exact lt_of_lt_of_le (by push_cast; exact Int.lt_floor_add_one r) h1

/-- One term `bᵢ cⱼ` of a coefficient of the product. -/
theorem term (s : ℝ) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (i j : ℕ) :
    (V.ord (b * c) : ℝ) + s * (i + j : ℕ) = (V.ord b + s * i) + (V.ord c + s * j) := by
  rw [V.ord_mul hb hc]; push_cast; ring

/-- Step 1. Every coefficient of `gh` satisfies `v(d_k) + s k ≥ β + γ`. -/
theorem step1 (s : ℝ) {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0) (k : ℕ)
    (hk : (g * h).coeff k ≠ 0) :
    V.weight s g hg + V.weight s h hh ≤ V.ord ((g * h).coeff k) + s * k := by
  rw [coeff_mul] at hk ⊢
  have := V.sum_le (Finset.antidiagonal k) (fun x => g.coeff x.1 * h.coeff x.2)
    (V.weight s g hg + V.weight s h hh - s * k) (fun x hx h0 => ?_) hk
  · linarith
  have hb := left_ne_zero_of_mul h0
  have hc := right_ne_zero_of_mul h0
  have h1 := V.term s hb hc x.1 x.2
  rw [Finset.mem_antidiagonal.1 hx] at h1
  have := V.weight_le s hg hb
  have := V.weight_le s hh hc
  linarith

/-- Step 2. For `k = i₀ + j₀` the coefficient is not `0` and there is equality. -/
theorem step2 (s : ℝ) {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0) : ∃ k, (g * h).coeff k ≠ 0 ∧
    (V.ord ((g * h).coeff k) : ℝ) + s * k = V.weight s g hg + V.weight s h hh := by
  classical
  obtain ⟨i, hi, hi1, hi2⟩ := V.first s hg
  obtain ⟨j, hj, hj1, hj2⟩ := V.first s hh
  have hmem : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.2 rfl
  have hij := V.term s hi hj i j
  have hd : (g * h).coeff (i + j) = g.coeff i * h.coeff j +
      ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j), g.coeff x.1 * h.coeff x.2 := by
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  set R := ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j), g.coeff x.1 * h.coeff x.2 with hR
  have hprod : g.coeff i * h.coeff j ≠ 0 := mul_ne_zero hi hj
  -- every other term is heavier, and so is their sum
  have hrest : V.v (g.coeff i * h.coeff j) < V.v R := by
    by_cases h0 : R = 0
    · rw [(V.eq_top R).2 h0, ← V.coe_ord hprod]; exact WithTop.coe_lt_top _
    have := V.lt_sum _ _ (V.ord (g.coeff i * h.coeff j) : ℝ) (fun x hx h1 => ?_) h0
    · rw [← V.coe_ord h0, ← V.coe_ord hprod]; exact_mod_cast this
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    have hx := Finset.mem_antidiagonal.1 hx
    have hb := left_ne_zero_of_mul h1
    have hc := right_ne_zero_of_mul h1
    have h2 := V.term s hb hc x.1 x.2
    rw [hx] at h2
    have h3 := V.weight_le s hg hb
    have h4 := V.weight_le s hh hc
    have h5 : x.1 < i ∨ x.2 < j := by
      by_contra hcon
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rcases h5 with h5 | h5
    · have := hi2 _ h5 hb; linarith
    · have := hj2 _ h5 hc; linarith
  have hv := V.v_add_of_lt hrest
  rw [← hd] at hv
  have hne : (g * h).coeff (i + j) ≠ 0 := fun h0 => by
    rw [(V.eq_top _).2 h0] at hv; exact hprod ((V.eq_top _).1 hv.symm)
  refine ⟨i + j, hne, ?_⟩
  have : V.ord ((g * h).coeff (i + j)) = V.ord (g.coeff i * h.coeff j) := by
    rw [ord, ord, hv]
  rw [this, hij, hi1, hj1]

theorem weight_mul (s : ℝ) {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    V.weight s (g * h) (mul_ne_zero hg hh) = V.weight s g hg + V.weight s h hh := by
  apply le_antisymm
  · obtain ⟨k, hk, h1⟩ := V.step2 s hg hh
    exact h1 ▸ V.weight_le s _ hk
  · exact V.le_weight s _ fun k hk => V.step1 s hg hh k hk

end Val

/-- The exponent of the prime `p` in a rational number, as a valuation. -/
noncomputable def padic (p : ℕ) [Fact p.Prime] : Val ℚ :=
  Val.ofInt (padicValRat p) (fun _ _ ha hb => padicValRat.mul ha hb)
    fun _ _ _ _ h => padicValRat.min_le_padicValRat_add h

theorem padic_ord (p : ℕ) [Fact p.Prime] {a : ℚ} (ha : a ≠ 0) :
    (padic p).ord a = padicValRat p a := Val.ofInt_ord _ _ _ ha

/-- The exponent is negative, zero or positive as `p` divides the denominator, neither, or the
numerator. -/
theorem padic_sign (p : ℕ) [hp : Fact p.Prime] {a : ℚ} (ha : a ≠ 0) :
    (0 ≤ (padic p).ord a ↔ ¬ p ∣ a.den) ∧ (0 < (padic p).ord a ↔ (p : ℤ) ∣ a.num) := by
  rw [padic_ord p ha, padicValRat_def]
  have hn : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  have h1 : (p : ℤ) ∣ a.num ↔ 0 < padicValInt p a.num := by
    have := padicValInt_dvd_iff (p := p) 1 a.num
    rw [pow_one] at this
    rw [this, or_iff_right hn, Nat.succ_le_iff]
  have h2 : p ∣ a.den ↔ 0 < multiplicity p a.den := by
    have := padicValInt_dvd_iff (p := p) 1 (a.den : ℤ)
    rw [pow_one, padicValInt.of_nat] at this
    rw [← Int.natCast_dvd_natCast, this, or_iff_right (by exact_mod_cast a.den_nz),
      Nat.succ_le_iff]
  have h3 : ¬ ((p : ℤ) ∣ a.num ∧ p ∣ a.den) := fun ⟨h, h'⟩ =>
    hp.out.one_lt.ne' (Nat.dvd_one.1 (a.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.1 h) h'))
  rw [h1, h2] at h3
  rw [h1, h2]
  constructor <;> omega

/-- ring.factoring.weights.proof: `w_s(gh) = w_s(g) + w_s(h)` for every valuation of a field, every
real `s` and all nonzero `g`, `h`. The second part is the example: for the exponent of `p`,
`w_0(f) = 0` says that `p` divides no denominator of `f` and not all numerators. -/
theorem weights :
    (∀ (K : Type*) [Field K] (V : Val K) (s : ℝ) (g h : K[X]) (hg : g ≠ 0) (hh : h ≠ 0),
      V.weight s (g * h) (mul_ne_zero hg hh) = V.weight s g hg + V.weight s h hh) ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (hf : f ≠ 0), (padic p).weight 0 f hf = 0 ↔
      (∀ i, ¬ p ∣ (f.coeff i).den) ∧ ∃ i, ¬ (p : ℤ) ∣ (f.coeff i).num := by
  refine ⟨fun K _ V s g h hg hh => V.weight_mul s hg hh, fun p hp f hf => ⟨fun h => ?_, ?_⟩⟩
  · constructor
    · intro i
      by_cases h0 : f.coeff i = 0
      · simpa [h0] using hp.out.one_lt.ne'
      have := (padic p).weight_le 0 hf h0
      rw [h, zero_mul, add_zero] at this
      exact (padic_sign p h0).1.1 (by exact_mod_cast this)
    · obtain ⟨i, h0, h1, -⟩ := (padic p).first 0 hf
      rw [h, zero_mul, add_zero] at h1
      have h1 : (padic p).ord (f.coeff i) = 0 := by exact_mod_cast h1
      exact ⟨i, fun h2 => by have := (padic_sign p h0).2.2 h2; omega⟩
  · rintro ⟨h1, i, h2⟩
    have h0 : f.coeff i ≠ 0 := fun h => h2 (by simp [h])
    apply le_antisymm
    · have := (padic p).weight_le 0 hf h0
      have h3 : (padic p).ord (f.coeff i) ≤ 0 := not_lt.1 fun h => h2 ((padic_sign p h0).2.1 h)
      have h3 : ((padic p).ord (f.coeff i) : ℝ) ≤ 0 := by exact_mod_cast h3
      linarith
    · refine (padic p).le_weight 0 hf fun j hj => ?_
      have : (0 : ℝ) ≤ (padic p).ord (f.coeff j) := by exact_mod_cast (padic_sign p hj).1.2 (h1 j)
      linarith

end Arche.Lessons.Next.N1Factoring.Weights
