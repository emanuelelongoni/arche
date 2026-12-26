import Arche.Lessons.GroupProofs.FreePresentations1.Shared
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The dicyclic presentation: relators, collection of words, and what distinct normal forms give

The symbols are `a = 0` and `b = 1`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic

open FreePresentations2.Shared Shared

/-- The relators `a²ⁿ`, `aⁿ b⁻²`, `b a b⁻¹ a`. -/
def dic (n : ℕ) : Set (Word (Fin 2)) :=
  {pow 0 (2 * n : ℕ), pow 0 n ++ pow 1 (-2), [(1, true), (0, true), (1, false), (0, true)]}

variable {G : Type*} [Group G]

lemma val_twist (φ : Fin 2 → G) : val φ [(1, true), (0, true), (1, false), (0, true)] = 1 ↔
    φ 1 * φ 0 * (φ 1)⁻¹ = (φ 0)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv]; simp [val, mul_assoc]

lemma val_square (n : ℕ) (φ : Fin 2 → G) :
    val φ (pow 0 n ++ pow 1 (-2)) = 1 ↔ φ 1 ^ 2 = φ 0 ^ n := by
  rw [val_append, val_pow, val_pow, zpow_natCast, zpow_neg, mul_inv_eq_one, eq_comm]
  norm_cast

/-- What the relators say: `a²ⁿ = e`, `b² = aⁿ` and `b a b⁻¹ = a⁻¹`. -/
lemma relators_dic {n : ℕ} (φ : Fin 2 → G) : (∀ r ∈ dic n, val φ r = 1) ↔
    φ 0 ^ (2 * n) = 1 ∧ φ 1 ^ 2 = φ 0 ^ n ∧ φ 1 * φ 0 * (φ 1)⁻¹ = (φ 0)⁻¹ := by
  simp only [dic, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    val_square, val_twist, val_pow, zpow_natCast]

/-- The upper bound: the relations collect every word into `aⁱ bʲ` with `0 ≤ i < 2n`, `j ≤ 1`. -/
lemma collect {n : ℕ} (hn : 1 ≤ n) (φ : Fin 2 → G) (ha : φ 0 ^ (2 * n) = 1)
    (hb : φ 1 ^ 2 = φ 0 ^ n) (hab : φ 1 * φ 0 * (φ 1)⁻¹ = (φ 0)⁻¹) (w : Word (Fin 2)) :
    ∃ i < 2 * n, ∃ j < 2, val φ w = φ 0 ^ i * φ 1 ^ j := by
  -- `b aⁱ = a⁻ⁱ b`
  have jump (i : ℤ) : φ 1 * φ 0 ^ i = φ 0 ^ (-i) * φ 1 := by
    rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, hab, inv_zpow, zpow_neg]
  -- `b⁻¹ = aⁿ b`
  have inv : (φ 1)⁻¹ = φ 0 ^ (n : ℤ) * φ 1 := by
    rw [zpow_natCast, inv_eq_iff_mul_eq_one, ← mul_assoc]
    have : φ 1 * φ 0 ^ n * φ 1 = φ 1 ^ 2 * φ 1 ^ 2 := by
      rw [← hb]; simp only [pow_two, mul_assoc]
    rw [this, hb, ← pow_add, ← two_mul, ha]
  have key : ∃ i : ℤ, ∃ j < 2, val φ w = φ 0 ^ i * φ 1 ^ j := by
    induction w with
    | nil => exact ⟨0, 0, by omega, by simp⟩
    | cons y w ih =>
      obtain ⟨i, j, hj, h⟩ := ih
      have left (e : ℤ) {v : G} (hv : ∃ i : ℤ, ∃ j < 2, v = φ 0 ^ i * φ 1 ^ j) :
          ∃ i : ℤ, ∃ j < 2, φ 0 ^ e * v = φ 0 ^ i * φ 1 ^ j := by
        obtain ⟨i, j, hj, rfl⟩ := hv
        exact ⟨e + i, j, hj, by rw [zpow_add, mul_assoc]⟩
      have b : ∃ i : ℤ, ∃ j < 2, φ 1 * val φ w = φ 0 ^ i * φ 1 ^ j := by
        rw [h, ← mul_assoc, jump]
        interval_cases j
        · exact ⟨-i, 1, by omega, by simp⟩
        · refine ⟨-i + n, 0, by omega, ?_⟩
          rw [mul_assoc, pow_one, ← pow_two, hb, zpow_add, zpow_natCast, pow_zero, mul_one]
      obtain ⟨x, s⟩ := y
      rw [val_cons]
      revert x
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> cases s
      · simpa using left (-1) ⟨i, j, hj, h⟩
      · simpa using left 1 ⟨i, j, hj, h⟩
      · simpa [inv, mul_assoc] using left n b
      · exact b
  obtain ⟨i, j, hj, h⟩ := key
  obtain ⟨i', hi', e⟩ := reduce_exponent (by omega) ha i
  exact ⟨i', hi', j, hj, by rw [h, e]⟩

/-- Statement 1 of the theorem, for `G = ⟨a, b | a²ⁿ, aⁿ b⁻², b a b⁻¹ a⟩`. -/
structure OrderAndForms (n : ℕ) : Prop where
  /-- `|G| = 4n`. -/
  card : Nat.card (Pres (dic n)) = 4 * n
  /-- Every element is `aⁱ bʲ` for exactly one pair with `0 ≤ i < 2n` and `j ∈ {0, 1}`. -/
  forms : ∀ g : Pres (dic n), ∃! p : ℕ × ℕ,
    (p.1 < 2 * n ∧ p.2 < 2) ∧ g = gen (dic n) 0 ^ p.1 * gen (dic n) 1 ^ p.2
  /-- `a` has order `2n`. -/
  order_a : orderOf (gen (dic n) 0) = 2 * n
  /-- `b` has order `4`. -/
  order_b : orderOf (gen (dic n) 1) = 4

variable {n : ℕ}

lemma relations (n : ℕ) : gen (dic n) 0 ^ (2 * n) = 1 ∧ gen (dic n) 1 ^ 2 = gen (dic n) 0 ^ n ∧
    gen (dic n) 1 * gen (dic n) 0 * (gen (dic n) 1)⁻¹ = (gen (dic n) 0)⁻¹ :=
  (relators_dic _).1 fun _ => bar_relator

/-- The `4n` normal forms, as a map to `G`. -/
def form (n : ℕ) (p : Fin (2 * n) × Fin 2) : Pres (dic n) :=
  gen (dic n) 0 ^ (p.1 : ℕ) * gen (dic n) 1 ^ (p.2 : ℕ)

lemma form_surjective (hn : 1 ≤ n) : Function.Surjective (form n) := by
  intro g
  obtain ⟨w, rfl⟩ := bar_surjective _ g
  obtain ⟨ha, hb, hab⟩ := relations n
  obtain ⟨i, hi, j, hj, h⟩ := collect hn _ ha hb hab w
  exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), h.symm⟩

/-- Statement 1 once the `4n` normal forms are known to be different. -/
theorem of_injective (hn : 1 ≤ n) (inj : Function.Injective (form n)) : OrderAndForms n := by
  obtain ⟨ha, hb, -⟩ := relations n
  have uniq {i i' j j' : ℕ} (hi : i < 2 * n) (hi' : i' < 2 * n) (hj : j < 2) (hj' : j' < 2)
      (e : gen (dic n) 0 ^ i * gen (dic n) 1 ^ j = gen (dic n) 0 ^ i' * gen (dic n) 1 ^ j') :
      i = i' ∧ j = j' := by
    simpa using @inj (⟨i, hi⟩, ⟨j, hj⟩) (⟨i', hi'⟩, ⟨j', hj'⟩) e
  refine ⟨?_, fun g => ?_, ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj, form_surjective hn⟩)]
    simp; ring
  · obtain ⟨⟨i, j⟩, rfl⟩ := form_surjective hn g
    exact ⟨(i, j), ⟨⟨i.2, j.2⟩, rfl⟩, fun p hp =>
      Prod.ext_iff.2 (uniq hp.1.1 i.2 hp.1.2 j.2 hp.2.symm)⟩
  · refine (orderOf_eq_iff (by omega)).2 ⟨ha, fun m hm pos e => ?_⟩
    have := (uniq (j := 0) (j' := 0) hm (by omega : 0 < 2 * n) (by omega) (by omega)
      (by simpa using e)).1
    omega
  · -- `b² = aⁿ ≠ e` and `b⁴ = e`
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun e => ?_) ?_
    · rw [pow_one, hb] at e
      have := (uniq (j := 0) (j' := 0) (by omega : n < 2 * n) (by omega : 0 < 2 * n) (by omega)
        (by omega) (by simpa using e)).1
      omega
    · rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, hb, ← pow_mul, mul_comm n 2, ha]

end Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic
