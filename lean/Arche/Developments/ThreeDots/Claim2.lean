import Arche.Lessons.First.W1Numbers.Reals

set_option autoImplicit false

namespace Arche.Developments.ThreeDots.Claim2

open Arche.Lessons.First.W1Numbers.Reals

/-!
Certificate for the claim `m2` of `dev.set.numbers.reals.three-dots`, stated in the section
"Can one calculate with lists?". `IsCauchy`, `IsNull`, `Less` and the class `cls x _` are those of
the certificate of `set.numbers.reals-work`, where the boundedness and the lemma "away from zero" are
proved as on the page.
-/

/-- The list of the page for the inverse: `1 / x n` from the place `N` on, and `0` before. -/
def inverseFrom (x : ℕ → ℚ) (N n : ℕ) : ℚ := if N ≤ n then 1 / x n else 0

/-- The margin note: `|1/x_m - 1/x_n| = |x_n - x_m| / |x_m x_n| ≤ |x_n - x_m| / δ²`. -/
theorem inverse_estimate {a b δ : ℚ} (hδ : 0 < δ) (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    |1 / a - 1 / b| = |b - a| / |a * b| ∧ |b - a| / |a * b| ≤ |b - a| / δ ^ 2 := by
  have a0 : a ≠ 0 := abs_pos.1 (hδ.trans_le ha)
  have b0 : b ≠ 0 := abs_pos.1 (hδ.trans_le hb)
  constructor
  · rw [← abs_div]; congr 1; field_simp
  · have h : δ ^ 2 ≤ |a * b| := by
      rw [abs_mul, sq]; exact mul_le_mul ha hb hδ.le (abs_nonneg _)
    gcongr

theorem inverse_settles {x : ℕ → ℚ} (hx : IsCauchy x) {δ : ℚ} (hδ : 0 < δ) {N : ℕ}
    (h : ∀ n ≥ N, δ ≤ |x n|) : IsCauchy (inverseFrom x N) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hx (ε * δ ^ 2) (by positivity)
  refine ⟨max N M, fun m hm n hn => ?_⟩
  have hm1 := le_of_max_le_left hm
  have hn1 := le_of_max_le_left hn
  have e := inverse_estimate hδ (h m hm1) (h n hn1)
  rw [inverseFrom, inverseFrom, ite_eq_left hm1, ite_eq_left hn1, e.1]
  refine e.2.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  exact hM n (le_of_max_le_right hn) m (le_of_max_le_right hm)

theorem inverse_mul {x : ℕ → ℚ} {δ : ℚ} (hδ : 0 < δ) {N : ℕ}
    (h : ∀ n ≥ N, δ ≤ |x n|) (n : ℕ) (hn : n ≥ N) : x n * inverseFrom x N n = 1 := by
  rw [inverseFrom, ite_eq_left hn]
  exact mul_one_div_cancel (abs_pos.1 (hδ.trans_le (h n hn)))

/-- The claim `m2`. -/
theorem certificate :
    -- a sequence that settles is bounded
    (∀ x, IsCauchy x → ∃ B : ℚ, 0 < B ∧ ∀ n, |x n| ≤ B) ∧
    -- a null sequence times a bounded one is a null sequence
    (∀ d y : ℕ → ℚ, IsNull d → (∃ B : ℚ, ∀ n, |y n| ≤ B) → IsNull fun n => d n * y n) ∧
    -- the products settle, and equivalent factors give equivalent products
    (∀ x y, IsCauchy x → IsCauchy y → IsCauchy fun n => x n * y n) ∧
    (∀ x x' y : ℕ → ℚ, IsCauchy y → (IsNull fun n => x n - x' n) → IsNull fun n => x n * y n - x' n * y n) ∧
    -- away from zero
    (∀ x, IsCauchy x → ¬ IsNull x →
      ∃ δ : ℚ, 0 < δ ∧ ∃ N, (∀ n ≥ N, δ ≤ x n) ∨ ∀ n ≥ N, x n ≤ -δ) ∧
    -- the inverse: for every such `δ` and `N` the sequence of the page settles, the product is `1`
    -- from `N` on, and the product of the classes is `1`
    (∀ x (hx : IsCauchy x) (δ : ℚ) (N : ℕ), 0 < δ →
      ((∀ n ≥ N, δ ≤ x n) ∨ ∀ n ≥ N, x n ≤ -δ) →
      (∀ n, inverseFrom x N n = if N ≤ n then 1 / x n else 0) ∧
      (∀ n ≥ N, x n * inverseFrom x N n = 1) ∧
      ∃ hz : IsCauchy (inverseFrom x N), cls x hx * cls _ hz = 1) ∧
    IsField R ∧
    -- comparing: exactly one of the three cases
    (∀ x y, IsCauchy x → IsCauchy y →
      (Less x y ∨ (IsNull fun n => x n - y n) ∨ Less y x) ∧
      ¬ (Less x y ∧ IsNull fun n => x n - y n) ∧ ¬ (Less x y ∧ Less y x) ∧
      ¬ ((IsNull fun n => x n - y n) ∧ Less y x)) ∧
    (∀ x y : ℕ → ℚ, Less x y ↔ ∃ δ : ℚ, 0 < δ ∧ ∃ N, ∀ n ≥ N, x n + δ ≤ y n) ∧
    -- the relation does not depend on the representatives, so it is a relation between classes
    (∀ x x' y y' : ℕ → ℚ, (IsNull fun n => x n - x' n) → (IsNull fun n => y n - y' n) →
      (Less x y ↔ Less x' y')) ∧
    (∀ x y hx hy, cls x hx < cls y hy ↔ Less x y) ∧
    -- products of positive numbers are positive
    ∀ a b : R, 0 < a → 0 < b → 0 < a * b := by
  refine ⟨fun x hx => bounded hx, ?_, fun _ _ hx hy => cauchy_mul hx hy, ?_,
    fun x hx h => away hx h, ?_, Field.toIsField R, ?_, fun _ _ => Iff.rfl,
    fun _ _ _ _ h k => less_iff h k, fun _ _ hx hy => cls_lt hx hy, fun _ _ => mul_pos'⟩
  · rintro d y hd ⟨B, hB⟩ ε hε
    have hC : 0 < |B| + 1 := by positivity
    obtain ⟨N, hN⟩ := hd (ε / (|B| + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : |y n| ≤ |B| + 1 := (hB n).trans (by linarith [le_abs_self B])
    calc |d n * y n| = |d n| * |y n| := abs_mul _ _
      _ ≤ |d n| * (|B| + 1) := by gcongr
      _ < ε / (|B| + 1) * (|B| + 1) := by gcongr; exact hN n hn
      _ = ε := by field_simp
  · intro x x' y hy h
    simpa only [sub_mul] using null_mul h hy
  · intro x hx δ N hδ h
    have h' : ∀ n ≥ N, δ ≤ |x n| := fun n hn => by
      rcases h with h | h
      · exact (h n hn).trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith [h n hn]))
    refine ⟨fun _ => rfl, inverse_mul hδ h', inverse_settles hx hδ h', ?_⟩
    rw [cls_mul, one_def, cls_eq_iff]
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    simp only [inverse_mul hδ h' n hn, sub_self, abs_zero]
    exact hε
  · intro x y hx hy
    have e := cls_eq_iff hx hy
    rw [← cls_lt hx hy, ← cls_lt hy hx, ← e]
    exact ⟨trichotomy _ _, fun h => h.1.ne h.2, fun h => lt_asymm h.1 h.2, fun h => h.2.ne' h.1⟩

end Arche.Developments.ThreeDots.Claim2
