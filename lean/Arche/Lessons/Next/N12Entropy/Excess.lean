import Arche.Lessons.FiniteChance.SourceCoding
import Arche.Lessons.CodesAndInformation.Divergence

/-!
# What a code costs beyond the entropy

Prefix codes (`code`), finite distributions (`Law`), averages (`E`) and `info x = log₂ (1 / x)` are
those of `Arche.Lessons.FiniteChance`; the relative entropy `D` in natural logarithms is that of
`Arche.Lessons.CodesAndInformation.Divergence`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.Excess
open FiniteChance.Space FiniteChance.Entropy FiniteChance.SourceCoding Finset
open CodesAndInformation.Divergence (D divergence)
variable {I : Type} [Fintype I]

/-- The average length of words of the lengths `l`. -/
def average (p : Law I) (l : I → ℕ) : ℝ := ∑ i, p.w i * l i

/-- The entropy, in bits, of a variable that takes the value `i` with the chance `p i`. -/
def entropy (p : Law I) : ℝ := ∑ i, p.w i * Real.logb 2 (1 / p.w i)

/-- The relative entropy in bits. -/
def D₂ (p q : I → ℝ) : ℝ := ∑ i, p i * Real.logb 2 (p i / q i)

/-- It is the relative entropy `D`, divided by `ln 2`. -/
lemma D₂_eq (p q : I → ℝ) : D₂ p q = D univ p q / Real.log 2 := by
  simp only [D₂, D, sum_div, Real.logb, mul_div_assoc]

lemma info_eq (x : ℝ) : info x = Real.logb 2 (1 / x) := by
  rw [info, Real.logb, one_div, Real.log_inv]

/-- The entropy of a variable `X` in the sense of `FiniteChance.Entropy` is that of its law. -/
lemma entropy_law {Ω : Type} [Fintype Ω] (p : Law Ω) (X : Ω → I) :
    entropy (law p X) = H p X := by
  have h := group p X fun x => info (mass p X x)
  rw [H, ← h]
  exact sum_congr rfl fun i _ => by rw [← info_eq, mul_comm]; rfl

/-- `l = log₂ (1 / 2⁻ˡ)`: a length is the logarithm of a room. -/
lemma logb_cost (l : ℕ) : Real.logb 2 (1 / cost l) = l := by rw [← info_eq, bits]

lemma cost_pos (l : ℕ) : 0 < cost l := by unfold cost; positivity

/-- The logarithm of a room against that of a weight. -/
lemma split {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.logb 2 (1 / q) = Real.logb 2 (1 / p) + Real.logb 2 (p / q) := by
  rw [← Real.logb_mul (by positivity) (by positivity)]
  congr 1
  field_simp

lemma sum_split (p : Law I) (hp : ∀ i, 0 < p.w i) (q : I → ℝ) (hq : ∀ i, 0 < q i) :
    ∑ i, p.w i * Real.logb 2 (1 / q i) = entropy p + D₂ p.w q := by
  rw [entropy, D₂, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [split (hp i) (hq i), mul_add]

/-- Step 1. -/
lemma excess_of_code (p : Law I) (hp : ∀ i, 0 < p.w i) (l : I → ℕ) (w : I → Word)
    (c : code univ l w) :
    average p l - entropy p = D₂ p.w (fun i => cost (l i)) ∧
    0 ≤ D₂ p.w (fun i => cost (l i)) ∧
    (average p l - entropy p = 0 ↔ ∀ i, p.w i = cost (l i)) := by
  have room : ∑ i, cost (l i) ≤ 1 := (kraft l).mp ⟨w, c⟩
  have e : average p l - entropy p = D₂ p.w (fun i => cost (l i)) := by
    rw [sub_eq_iff_eq_add', ← sum_split p hp _ fun i => cost_pos (l i), average]
    exact sum_congr rfl fun i _ => by rw [logb_cost]
  have d := divergence univ p.w (fun i => cost (l i)) (fun i _ => p.pos i)
    (fun i _ => (cost_pos (l i)).le) (fun i _ _ => cost_pos (l i)) p.total room
  refine ⟨e, ?_, ?_⟩
  · rw [D₂_eq]
    exact div_nonneg d.1 two.le
  · rw [e, D₂_eq, div_eq_zero_iff, or_iff_left two.ne', d.2]
    simp

/-- `l i` is the least integer with `l i ≥ log₂ (1 / r i)`. -/
def Rounded (r : I → ℝ) (l : I → ℤ) : Prop :=
  ∀ i, IsLeast {m : ℤ | Real.logb 2 (1 / r i) ≤ m} (l i)

omit [Fintype I] in
lemma rounded_ceil (r : I → ℝ) : Rounded r fun i => ⌈Real.logb 2 (1 / r i)⌉ :=
  fun i => ⟨show _ ≤ ((⌈Real.logb 2 (1 / r i)⌉ : ℤ) : ℝ) from Int.le_ceil _,
    fun _ h => Int.ceil_le.mpr h⟩

/-- Step 2. -/
lemma code_for_others (p r : Law I) (hp : ∀ i, 0 < p.w i) (hr : ∀ i, 0 < r.w i) (l : I → ℤ)
    (hl : Rounded r.w l) :
    ∃ (k : I → ℕ) (w : I → Word), (∀ i, (k i : ℤ) = l i) ∧ code univ k w ∧
      entropy p + D₂ p.w r.w ≤ average p k ∧ average p k < entropy p + D₂ p.w r.w + 1 := by
  have le_one (i : I) : r.w i ≤ 1 :=
    (single_le_sum (f := r.w) (fun j _ => r.pos j) (mem_univ i)).trans_eq r.total
  have nonneg (i : I) : 0 ≤ l i := by
    have : 0 ≤ Real.logb 2 (1 / r.w i) :=
      Real.logb_nonneg one_lt_two ((one_le_div (hr i)).mpr (le_one i))
    exact_mod_cast this.trans (hl i).1
  have low (i : I) : Real.logb 2 (1 / r.w i) ≤ ((l i).toNat : ℝ) := by
    have h : ((l i).toNat : ℤ) = l i := Int.toNat_of_nonneg (nonneg i)
    have : (((l i).toNat : ℤ) : ℝ) = (l i : ℝ) := by rw [h]
    rw [← Int.cast_natCast, this]
    exact (hl i).1
  have high (i : I) : ((l i).toNat : ℝ) < Real.logb 2 (1 / r.w i) + 1 := by
    have h : ((l i).toNat : ℤ) = l i := Int.toNat_of_nonneg (nonneg i)
    have : (((l i).toNat : ℤ) : ℝ) = (l i : ℝ) := by rw [h]
    rw [← Int.cast_natCast, this]
    by_contra! c
    have : l i ≤ l i - 1 := (hl i).2 (by
      change _ ≤ ((l i - 1 : ℤ) : ℝ)
      push_cast
      linarith)
    omega
  have room (i : I) : cost (l i).toNat ≤ r.w i := by
    have h := low i
    rw [← logb_cost, Real.logb_le_logb one_lt_two (one_div_pos.mpr (hr i))
      (one_div_pos.mpr (cost_pos _))] at h
    exact (one_div_le_one_div (hr i) (cost_pos _)).mp h
  obtain ⟨w, c⟩ := (kraft fun i => (l i).toNat).mpr
    ((sum_le_sum fun i _ => room i).trans_eq r.total)
  refine ⟨_, w, fun i => Int.toNat_of_nonneg (nonneg i), c, ?_, ?_⟩
  · rw [← sum_split p hp _ hr]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low i) (p.pos i)
  · have ne : (univ : Finset I).Nonempty := by
      by_contra! h
      have t := p.total
      simp [h] at t
    have e : entropy p + D₂ p.w r.w + 1 = ∑ i, p.w i * (Real.logb 2 (1 / r.w i) + 1) := by
      simp only [mul_add, mul_one, sum_add_distrib, sum_split p hp _ hr, p.total]
    rw [e]
    refine sum_lt_sum_of_nonempty ne fun i _ => ?_
    exact mul_lt_mul_of_pos_left (high i) (hp i)

/-- Certifies `prob.codes.excess.proof`. First, `D₂` is `D / ln 2`. (a) The average length of a prefix code exceeds the entropy by
`D₂(p ‖ q)` with `q i = 2 ^ (-l i)`, and this is zero only for `p = q`. (b) There is a prefix code
with the lengths `log₂ (1 / r i)`, rounded up, and all prefix codes with these lengths have an
average length between `H + D₂(p ‖ r)` and `H + D₂(p ‖ r) + 1`. -/
theorem excess (p : Law I) (hp : ∀ i, 0 < p.w i) :
    (∀ q : I → ℝ, D₂ p.w q = D univ p.w q / Real.log 2) ∧
    (∀ (l : I → ℕ) (w : I → Word), code univ l w →
      ∑ i, cost (l i) ≤ 1 ∧
      average p l - entropy p = D₂ p.w (fun i => cost (l i)) ∧
      0 ≤ D₂ p.w (fun i => cost (l i)) ∧
      (average p l - entropy p = 0 ↔ ∀ i, p.w i = cost (l i))) ∧
    (∀ r : Law I, (∀ i, 0 < r.w i) → ∀ l : I → ℤ, Rounded r.w l →
      ∃ k : I → ℕ, (∀ i, (k i : ℤ) = l i) ∧ (∃ w : I → Word, code univ k w) ∧
        entropy p + D₂ p.w r.w ≤ average p k ∧
        average p k < entropy p + D₂ p.w r.w + 1) := by
  refine ⟨D₂_eq p.w, fun l w c => ⟨(kraft l).mp ⟨w, c⟩, excess_of_code p hp l w c⟩,
    fun r hr l hl => ?_⟩
  obtain ⟨k, w, e, c, h⟩ := code_for_others p r hp hr l hl
  exact ⟨k, e, ⟨w, c⟩, h⟩

end Arche.Lessons.Next.N12Entropy.Excess
