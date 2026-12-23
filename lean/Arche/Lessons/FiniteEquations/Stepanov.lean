import Arche.Lessons.FiniteEquations.StepanovFamily
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open Finset Polynomial
open scoped Classical
namespace Arche.Lessons.FiniteEquations.Stepanov
open StepanovFamily

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p

/-- The number of the pairs `(x, y)` modulo `p` with `y² = f(x)`. -/
def N (f : F[X]) : ℕ := Nat.card {z : F × F // z.2 ^ 2 = f.eval z.1}

/-- The `x` with `h(x) = η` or `f(x) = 0`, where `h = f^c`. -/
def places (f : F[X]) (c : ℕ) (η : F) : Finset F :=
  univ.filter fun x => (f ^ c).eval x = η ∨ f.eval x = 0

/-- Step 4. `G` vanishes to the order `ℓ` at all `x` with `h(x) = η` or `f(x) = 0`. -/
lemma order {f G : F[X]} {ℓ c J : ℕ} {η : F} {r s : ℕ → F[X]} (hℓ : 0 < ℓ) (hp : ℓ < p) (G0 : G ≠ 0)
    (hG : G = f ^ ℓ * ∑ j ∈ range J, (r j + s j * f ^ c) * X ^ (j * p))
    (z : ∀ i < ℓ, ∑ j ∈ range J, (iter f ℓ 0 i (r j) + C η * iter f ℓ c i (s j)) * X ^ j = 0)
    {x : F} (hx : x ∈ places f c η) : ℓ ≤ G.rootMultiplicity x := by
  rcases (mem_filter.mp hx).2 with h | h
  · refine Nat.le_of_pred_lt (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors'
      G0 (fun i hi => ?_) fun m hm m0 => mem_nonZeroDivisors_of_ne_zero ?_)
    · have hi : i < ℓ := by have := Nat.pred_eq_sub_one (n := ℓ); omega
      have e := congrArg (eval x) (z i hi)
      rw [IsRoot, hG, derivatives f ℓ c J r s hi.le, eval_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [eval_zero] at e
      rw [← e, eval_finsetSum, eval_finsetSum]
      refine sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_mul, eval_add, eval_add, eval_mul, eval_mul, eval_C, h, eval_pow, eval_pow,
        eval_X, mul_comm j p, pow_mul, ZMod.pow_card, mul_comm η]
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      intro d
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) d
      have := Nat.pred_eq_sub_one (n := ℓ)
      omega
  · rw [le_rootMultiplicity_iff G0, hG]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr h) ℓ) _

/-- A nonzero polynomial that vanishes to the order `ℓ` at `M` places has at least the degree `ℓM`. -/
lemma manyZeros {G : F[X]} {ℓ : ℕ} {S : Finset F} (h : ∀ x ∈ S, ℓ ≤ G.rootMultiplicity x) :
    S.card * ℓ ≤ G.natDegree := by
  calc S.card * ℓ = ∑ _x ∈ S, ℓ := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, G.roots.count x := sum_le_sum fun x hx => by rw [count_roots]; exact h x hx
    _ ≤ ∑ x, G.roots.count x := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = Multiset.card G.roots := Multiset.sum_count_eq_card fun _ _ => mem_univ _
    _ ≤ G.natDegree := card_roots' G

/-- Steps 2, 4 and 5: the bound for `M_η` from the degree of `G ≠ 0`. -/
lemma places_le {f : F[X]} (odd : Odd f.natDegree) (h0 : f.eval 0 ≠ 0) {c k ℓ J : ℕ}
    (hc : 2 * c + 1 = p) (hk : 2 * k + f.natDegree < p) (hℓ : 0 < ℓ) (hp : ℓ < p) (η : F)
    (hJ : 2 * (ℓ * k) + f.natDegree * ℓ ^ 2 + 2 * (J * ℓ) < 4 * (J * k)) :
    (places f c η).card * ℓ ≤ f.natDegree * ℓ + k + f.natDegree * c + (J - 1) * p := by
  obtain ⟨r, s, hr, hs, ⟨j, hj, ne⟩, z⟩ := choice f ℓ c k J η hJ
  have f0 : f ≠ 0 := by rintro rfl; simp at h0
  have sum0 : ∑ j ∈ range J, (r j + s j * f ^ c) * X ^ (j * p) ≠ 0 := fun e =>
    ne (independent odd h0 hc hk J r s hr hs e j hj)
  refine (manyZeros fun x hx => order hℓ hp (mul_ne_zero (pow_ne_zero ℓ f0) sum0) rfl z hx).trans ?_
  have d₁ : (f ^ ℓ).natDegree = f.natDegree * ℓ := by rw [natDegree_pow, mul_comm]
  have d₂ : (∑ j ∈ range J, (r j + s j * f ^ c) * X ^ (j * p)).natDegree ≤
      k + f.natDegree * c + (J - 1) * p := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ((hr j).trans (Nat.le_add_right _ _)) ?_)
      refine natDegree_mul_le.trans (add_le_add (hs j) ?_)
      rw [natDegree_pow, mul_comm]
    · rw [natDegree_X_pow]
      exact Nat.mul_le_mul_right p (by have := mem_range.mp hj; omega)
  refine natDegree_mul_le.trans ?_
  rw [d₁]
  omega

/-- Step 5, the estimate. Here `j = J - 1` and `S = √p`. -/
lemma estimate {P S d ℓ c k j M : ℝ} (hd : 3 ≤ d) (hS : 10 * d ≤ S) (sq : S ^ 2 = P)
    (l₁ : S ≤ ℓ) (l₂ : ℓ ≤ S + 1) (hc : 2 * c + 1 = P) (hk : k = c - d)
    (hj : j * (2 * (2 * k - ℓ)) ≤ 2 * (ℓ * k) + d * ℓ ^ 2)
    (hM : M * ℓ ≤ d * ℓ + k + d * c + j * P) : M ≤ P / 2 + 5 / 2 * d * S := by
  have S0 : 0 < S := by linarith
  have ℓ0 : 0 < ℓ := by linarith
  have P0 : 0 < P := by rw [← sq]; positivity
  -- `2k - ℓ ≥ p/2`
  have half : P / 2 ≤ 2 * k - ℓ := by
    have : 10 * d * S ≤ P := by rw [← sq, pow_two]; exact mul_le_mul_of_nonneg_right hS S0.le
    have : 3 * S ≤ d * S := mul_le_mul_of_nonneg_right hd S0.le
    linarith
  have A0 : 0 < 2 * k - ℓ := by linarith
  -- `(J - 1)p ≤ ℓ(p/2 + (d + 1)ℓ)`
  have t₁ : j * P ≤ ℓ * (P / 2 + (d + 1) * ℓ) := by
    have e : j * (2 * (2 * k - ℓ)) * P ≤ (ℓ * (P / 2 + (d + 1) * ℓ)) * (2 * (2 * k - ℓ)) := by
      have h₁ := mul_le_mul_of_nonneg_right hj P0.le
      have h₂ : (d + 1) * ℓ ^ 2 * P ≤ (d + 1) * ℓ ^ 2 * (2 * (2 * k - ℓ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h₃ : (2 * (ℓ * k) + d * ℓ ^ 2) * P = ℓ * P * (2 * k - ℓ) + (d + 1) * ℓ ^ 2 * P := by ring
      have h₄ : (ℓ * (P / 2 + (d + 1) * ℓ)) * (2 * (2 * k - ℓ)) =
          ℓ * P * (2 * k - ℓ) + (d + 1) * ℓ ^ 2 * (2 * (2 * k - ℓ)) := by ring
      rw [h₄]; rw [h₃] at h₁
      linarith
    have : (j * P) * (2 * (2 * k - ℓ)) ≤ (ℓ * (P / 2 + (d + 1) * ℓ)) * (2 * (2 * k - ℓ)) := by
      linarith [e, (by ring : j * (2 * (2 * k - ℓ)) * P = (j * P) * (2 * (2 * k - ℓ)))]
    exact le_of_mul_le_mul_right this (by linarith)
  -- `k + dc ≤ ℓ(d + 1)√p/2`
  have t₂ : k + d * c ≤ ℓ * ((d + 1) * S / 2) := by
    have h₁ : (d + 1) / 2 * P ≤ (d + 1) / 2 * (ℓ * S) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [← sq, pow_two]; exact mul_le_mul_of_nonneg_right l₁ S0.le
    have h₂ : k + d * c ≤ (d + 1) / 2 * P := by
      have : c = (P - 1) / 2 := by linarith
      rw [hk, this]
      have : (P - 1) / 2 - d + d * ((P - 1) / 2) = (d + 1) / 2 * P - (d + 1) / 2 - d := by ring
      rw [this]; linarith
    linarith [(by ring : (d + 1) / 2 * (ℓ * S) = ℓ * ((d + 1) * S / 2))]
  have t₃ : M ≤ d + (d + 1) * S / 2 + P / 2 + (d + 1) * ℓ := by
    refine le_of_mul_le_mul_right (hM.trans ?_) ℓ0
    linarith [(by ring : (d + (d + 1) * S / 2 + P / 2 + (d + 1) * ℓ) * ℓ =
      d * ℓ + ℓ * ((d + 1) * S / 2) + ℓ * (P / 2 + (d + 1) * ℓ))]
  have t₄ : (d + 1) * ℓ ≤ (d + 1) * (S + 1) := mul_le_mul_of_nonneg_left l₂ (by linarith)
  -- `(3/2)(d + 1) ≤ 2d` and `2d + 1 ≤ (1/2)d√p`
  have t₅ : 3 / 2 * (d + 1) * S ≤ 2 * d * S := mul_le_mul_of_nonneg_right (by linarith) S0.le
  have t₆ : d * 30 ≤ d * S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Step 5, for `p ≥ 100d²` and `f(0) ≠ 0`: `M_η ≤ p/2 + (5/2)d√p`. -/
lemma places_bound {f : F[X]} (odd : Odd f.natDegree) (hd : 3 ≤ f.natDegree) (h0 : f.eval 0 ≠ 0)
    {c : ℕ} (hc : 2 * c + 1 = p) (large : 100 * f.natDegree ^ 2 ≤ p) (η : F) :
    ((places f c η).card : ℝ) ≤ p / 2 + 5 / 2 * f.natDegree * √p := by
  set d := f.natDegree with hd'
  have sq : (√(p : ℝ)) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have hS : 10 * (d : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (by
    have : ((100 * d ^ 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast large
    push_cast at this; linarith)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- `ℓ` is the least integer `≥ √p`
  let ℓ := ⌈√(p : ℝ)⌉₊
  have l₁ : √(p : ℝ) ≤ ℓ := Nat.le_ceil _
  have l₂ : (ℓ : ℝ) ≤ √p + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hℓ : 0 < ℓ := by
    have : (0 : ℝ) < ℓ := by linarith
    exact_mod_cast this
  have pc : 2 * (c : ℝ) + 1 = p := by exact_mod_cast hc
  have big : 30 * √(p : ℝ) ≤ p := by
    have : (30 - √(p : ℝ)) * √p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith [(by ring : (30 - √(p : ℝ)) * √p = 30 * √p - (√(p : ℝ)) ^ 2)]
  have hp : ℓ < p := by
    have : (ℓ : ℝ) < p := by linarith
    exact_mod_cast this
  have dc : d ≤ c := by
    have : (d : ℝ) ≤ c := by linarith
    exact_mod_cast this
  let k := c - d
  have hk : (k : ℝ) = c - d := Nat.cast_sub dc
  have a0 : ℓ < 2 * k := by
    have : (ℓ : ℝ) < 2 * k := by rw [hk]; linarith
    exact_mod_cast this
  -- `J` is the least integer with the inequality of step 4
  have ex : ∃ J : ℕ, 2 * (ℓ * k) + d * ℓ ^ 2 + 2 * (J * ℓ) < 4 * (J * k) := by
    refine ⟨2 * (ℓ * k) + d * ℓ ^ 2 + 1, ?_⟩
    generalize 2 * (ℓ * k) + d * ℓ ^ 2 = B
    nlinarith
  let J := Nat.find ex
  have hJ : 2 * (ℓ * k) + d * ℓ ^ 2 + 2 * (J * ℓ) < 4 * (J * k) := Nat.find_spec ex
  have J0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h] at hJ; omega
    · exact h
  have least : 4 * ((J - 1) * k) ≤ 2 * (ℓ * k) + d * ℓ ^ 2 + 2 * ((J - 1) * ℓ) :=
    not_lt.mp (Nat.find_min ex (m := J - 1) (by change J - 1 < J; omega))
  have bound := places_le odd h0 hc (by omega : 2 * k + f.natDegree < p) hℓ hp η hJ
  refine estimate (ℓ := ℓ) (c := c) (k := k) (j := (J - 1 : ℕ)) hd3 hS sq l₁ l₂ pc hk ?_ ?_
  · have : ((4 * ((J - 1) * k) : ℕ) : ℝ) ≤ ((2 * (ℓ * k) + d * ℓ ^ 2 + 2 * ((J - 1) * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast least
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    linarith
  · exact_mod_cast bound

section count
variable {c : ℕ} (hc : 2 * c + 1 = p) (hp : p ≠ 2)
include hc

/-- For `f(x) ≠ 0` the value `h(x)` is `1` if `f(x)` is a square and `-1` if not. -/
lemma euler {a : F} (ha : a ≠ 0) : (IsSquare a ↔ a ^ c = 1) ∧ (a ^ c = 1 ∨ a ^ c = -1) := by
  have : p / 2 = c := by omega
  exact ⟨this ▸ ZMod.euler_criterion p ha, this ▸ ZMod.pow_div_two_eq_neg_one_or_one p ha⟩

omit hc in
lemma one_ne (hp : p ≠ 2) : (1 : F) ≠ -1 := by
  have : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  exact (ZMod.neg_one_ne_one).symm

include hp

lemma roots (a : F) : #{y : F | y ^ 2 = a} =
    (if a ^ c = 1 then 2 else 0) + if a = 0 then 1 else 0 := by
  have c0 : c ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  by_cases ha : a = 0
  · subst ha
    have : (univ.filter fun y : F => y ^ 2 = 0) = {0} := by ext; simp
    rw [this, zero_pow c0]; simp
  · rw [ite_eq_right ha, add_zero]
    by_cases h : a ^ c = 1
    · obtain ⟨b, rfl⟩ := (euler hc ha).1.mpr h
      have b0 : b ≠ 0 := left_ne_zero_of_mul ha
      have two : (univ.filter fun y : F => y ^ 2 = b * b) = {b, -b} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← pow_two,
          sq_eq_sq_iff_eq_or_eq_neg]
      rw [ite_eq_left h, two, card_pair]
      intro e
      refine one_ne hp (mul_right_cancel₀ b0 ?_)
      rw [one_mul, neg_one_mul]; exact e
    · rw [ite_eq_right h, filter_false_of_mem]
      · rfl
      · intro y _ e
        exact h ((euler hc ha).1.mp ⟨y, by rw [← e, pow_two]⟩)

/-- Step 1: `M₁ + M₋₁ = p + z` and `N = 2M₁ - z`, where `z` is the number of the zeros of `f`. -/
lemma counts (f : F[X]) : (places f c 1).card + (places f c (-1)).card = p + #{x : F | f.eval x = 0} ∧
    N f + #{x : F | f.eval x = 0} = 2 * (places f c 1).card := by
  have c0 : c ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have ne := one_ne hp
  constructor
  · have : p = ∑ _x : F, 1 := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one]
    refine Eq.trans ?_ (congrArg (· + #{x : F | f.eval x = 0}) this.symm)
    rw [places, places, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [eval_pow]
    by_cases ha : f.eval x = 0
    · simp [ha]
    · rcases (euler hc ha).2 with h | h
      · simp [ha, h, ne]
      · simp [ha, h, ne.symm]
  · have e : N f = ∑ x : F, #{y : F | y ^ 2 = f.eval x} := by
      rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [e, places, card_filter, card_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [roots hc hp, eval_pow]
    by_cases ha : f.eval x = 0
    · simp [ha, c0]
    · simp only [ha, or_false, ite_false, add_zero]
      split_ifs <;> rfl

end count

/-- The number `N` does not change if `f` is translated. -/
lemma translate (f : F[X]) (a : F) : N (f.comp (X + C a)) = N f :=
  Nat.card_congr (((Equiv.addRight a).prodCongr (Equiv.refl F)).subtypeEquiv fun z => by simp)

/-- Step 5 for `p ≥ 100d²` and `f(0) ≠ 0`, with both expressions for `N` of step 1. -/
lemma core {f : F[X]} (hp : p ≠ 2) (odd : Odd f.natDegree) (hd : 3 ≤ f.natDegree) (h0 : f.eval 0 ≠ 0)
    (large : 100 * f.natDegree ^ 2 ≤ p) : |(N f : ℝ) - p| ≤ 5 * f.natDegree * √p := by
  obtain ⟨c, hc⟩ := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  obtain ⟨e₁, e₂⟩ := counts hc.symm hp f
  have b₁ := places_bound odd hd h0 hc.symm large 1
  have b₂ := places_bound odd hd h0 hc.symm large (-1)
  have e₁ : ((places f c 1).card : ℝ) + (places f c (-1)).card = p + #{x : F | f.eval x = 0} := by
    exact_mod_cast e₁
  have e₂ : (N f : ℝ) + #{x : F | f.eval x = 0} = 2 * (places f c 1).card := by exact_mod_cast e₂
  have z : (0 : ℝ) ≤ #{x : F | f.eval x = 0} := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- For `p < 100d²` the bound holds since `|N - p| ≤ p`. -/
lemma small (f : F[X]) (hp : p ≠ 2) (h : p < 100 * f.natDegree ^ 2) :
    |(N f : ℝ) - p| ≤ 10 * f.natDegree * √p := by
  obtain ⟨c, hc⟩ := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  have e := (counts hc.symm hp f).2
  have m : (places f c 1).card ≤ p := by
    simpa [ZMod.card] using card_le_univ (places f c 1)
  have two : (N f : ℝ) ≤ 2 * p := by exact_mod_cast (by omega : N f ≤ 2 * p)
  have n0 : (0 : ℝ) ≤ N f := Nat.cast_nonneg _
  have r : √(p : ℝ) ≤ 10 * f.natDegree := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (p : ℝ) ≤ ((100 * f.natDegree ^ 2 : ℕ) : ℝ) := by exact_mod_cast h.le
    push_cast at this; linarith
  have s : √(p : ℝ) * √p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have := mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg (p : ℝ))
  rw [abs_le]
  constructor <;> linarith

/-- nt.finite-equations.stepanov.proof. For an odd prime `p` and a polynomial `f` over `ℤ/p` of odd
degree `d ≥ 3` the number of the pairs `(x, y)` with `y² = f(x)` differs from `p` by at most
`10d√p`. -/
theorem stepanov (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (f : (ZMod p)[X]) (odd : Odd f.natDegree)
    (hd : 3 ≤ f.natDegree) :
    |(Nat.card {z : ZMod p × ZMod p // z.2 ^ 2 = f.eval z.1} : ℝ) - p| ≤ 10 * f.natDegree * √p := by
  change |(N f : ℝ) - p| ≤ _
  by_cases large : 100 * f.natDegree ^ 2 ≤ p
  · -- `f` has a place with `f(a) ≠ 0`, because it has at most `d < p` zeros
    obtain ⟨a, ha⟩ : ∃ a, f.eval a ≠ 0 := by
      by_contra all
      push Not at all
      have f0 : f ≠ 0 := by rintro rfl; simp at hd
      have := card_le_degree_of_subset_roots (p := f) (Z := univ) fun x _ =>
        (mem_roots f0).mpr (all x)
      rw [card_univ, ZMod.card] at this
      nlinarith
    have deg : (f.comp (X + C a)).natDegree = f.natDegree := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have := core (f := f.comp (X + C a)) hp (deg.symm ▸ odd) (deg.symm ▸ hd) (by simpa using ha)
      (deg.symm ▸ large)
    rw [translate, deg] at this
    have pos : 0 ≤ (f.natDegree : ℝ) * √p := by positivity
    linarith
  · exact small f hp (not_le.mp large)

end Arche.Lessons.FiniteEquations.Stepanov
