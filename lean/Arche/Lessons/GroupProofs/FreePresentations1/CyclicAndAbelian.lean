import Arche.Lessons.GroupProofs.FreePresentations1.Shared
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement

/-!
# Presentations of the cyclic groups and of products of two cyclic groups
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.CyclicAndAbelian

open FreePresentations2.Shared Shared
open FreeGroup (invRev)

/-! ### The relators -/

/-- The relator `aⁿ`, for one symbol `a = 0`. -/
def cyclic (n : ℕ) : Set (Word (Fin 1)) := {pow 0 n}

/-- The relator `a b a⁻¹ b⁻¹`, for two symbols `a = 0` and `b = 1`. -/
def commutator : Word (Fin 2) := [(0, true), (1, true), (0, false), (1, false)]

/-- The relators `aᵐ`, `bⁿ`, `a b a⁻¹ b⁻¹`. -/
def product (m n : ℕ) : Set (Word (Fin 2)) := {pow 0 m, pow 1 n, commutator}

/-- The relator `a b a⁻¹ b⁻¹` alone. -/
def free : Set (Word (Fin 2)) := {commutator}

variable {G : Type*} [Group G]

lemma val_commutator (φ : Fin 2 → G) : val φ commutator = 1 ↔ φ 0 * φ 1 = φ 1 * φ 0 := by
  have : val φ commutator = φ 0 * φ 1 * (φ 1 * φ 0)⁻¹ := by simp [commutator, val, mul_assoc]
  rw [this, mul_inv_eq_one]

/-- What the relators `aᵐ`, `bⁿ`, `a b a⁻¹ b⁻¹` say. -/
lemma relators_product {m n : ℕ} (φ : Fin 2 → G) : (∀ r ∈ product m n, val φ r = 1) ↔
    φ 0 ^ m = 1 ∧ φ 1 ^ n = 1 ∧ φ 0 * φ 1 = φ 1 * φ 0 := by
  simp only [product, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    val_pow, val_commutator, zpow_natCast]

lemma relators_free (φ : Fin 2 → G) : (∀ r ∈ free, val φ r = 1) ↔ φ 0 * φ 1 = φ 1 * φ 0 := by
  simp [free, val_commutator]

/-! ### Normal forms -/

/-- In one symbol, free cancellation turns every word into a power of `a`. -/
lemma one_symbol (φ : Fin 1 → G) (w : Word (Fin 1)) : ∃ k : ℤ, val φ w = φ 0 ^ k := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons y w ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨x, b⟩ := y
    obtain rfl := Subsingleton.elim x 0
    cases b
    · exact ⟨-1 + k, by rw [val_cons, hk, zpow_add, zpow_neg_one]; rfl⟩
    · exact ⟨1 + k, by rw [val_cons, hk, zpow_add, zpow_one]; rfl⟩

/-- When `a b = b a`, letters `a ^ ±1` can be carried to the left of the letters `b ^ ±1`. -/
lemma two_symbols (φ : Fin 2 → G) (comm : φ 0 * φ 1 = φ 1 * φ 0) (w : Word (Fin 2)) :
    ∃ p q : ℤ, val φ w = φ 0 ^ p * φ 1 ^ q := by
  have comm : Commute (φ 0) (φ 1) := comm
  induction w with
  | nil => exact ⟨0, 0, by simp⟩
  | cons y w ih =>
    obtain ⟨p, q, h⟩ := ih
    have ha (e : ℤ) : φ 0 ^ e * val φ w = φ 0 ^ (e + p) * φ 1 ^ q := by
      rw [h, zpow_add, mul_assoc]
    have hb (e : ℤ) : φ 1 ^ e * val φ w = φ 0 ^ p * φ 1 ^ (e + q) := by
      rw [h, zpow_add, ← mul_assoc, ← mul_assoc, (comm.zpow_zpow p e).eq]
    obtain ⟨x, b⟩ := y
    rw [val_cons]
    revert x
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> cases b
    · exact ⟨-1 + p, q, by simpa using ha (-1)⟩
    · exact ⟨1 + p, q, by simpa using ha 1⟩
    · exact ⟨p, -1 + q, by simpa using hb (-1)⟩
    · exact ⟨p, 1 + q, by simpa using hb 1⟩

/-! ### The four presentations -/

lemma generate_two (φ : Fin 2 → G) (h : ∀ g, ∃ p q : ℤ, g = φ 0 ^ p * φ 1 ^ q) :
    Subgroup.closure (Set.range φ) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  obtain ⟨p, q, rfl⟩ := h g
  exact mul_mem (zpow_mem (mem_generated φ 0) p)
    (zpow_mem (mem_generated φ 1) q)

/-- Statement 1. -/
theorem cyclic_presentation {C : Type*} [Group C] {n : ℕ} (hn : 1 ≤ n) (x : C)
    (gen_x : ∀ g : C, g ∈ Subgroup.zpowers x) (ord : orderOf x = n) :
    ∃ e : Pres (cyclic n) ≃* C, e (gen _ 0) = x := by
  have ha : gen (cyclic n) 0 ^ n = 1 := by
    have := bar_relator (R := cyclic n) rfl
    rwa [bar, val_pow, zpow_natCast] at this
  obtain ⟨e, he, -⟩ := recognise (R := cyclic n) (fun _ => x)
    (by rintro _ rfl; rw [val_pow, zpow_natCast, ← ord, pow_orderOf_eq_one])
    ((Subgroup.eq_top_iff' _).2 fun g => by
      obtain ⟨k, rfl⟩ := gen_x g
      exact zpow_mem (mem_generated (fun _ : Fin 1 => x) 0) k)
    {w | ∃ i < n, w = pow 0 (i : ℤ)}
    (fun g => by
      obtain ⟨w, rfl⟩ := bar_surjective _ g
      obtain ⟨k, hk⟩ := one_symbol (gen (cyclic n)) w
      obtain ⟨i, hi, e⟩ := reduce_exponent hn ha k
      exact ⟨_, ⟨i, hi, rfl⟩, by rw [bar, bar, hk, e, val_pow, zpow_natCast]⟩)
    (by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
      simp only [val_pow, zpow_natCast] at h
      rw [pow_injOn_Iio_orderOf (by simpa [ord] using hi) (by simpa [ord] using hj) h])
  exact ⟨e, he 0⟩

/-- Statement 2. -/
theorem integers_presentation : ∃ e : Pres (∅ : Set (Word (Fin 1))) ≃* Multiplicative ℤ,
    e (gen _ 0) = Multiplicative.ofAdd 1 := by
  have value (k : ℤ) : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    rw [← ofAdd_zsmul]; simp
  obtain ⟨e, he, -⟩ := recognise (R := (∅ : Set (Word (Fin 1))))
    (fun _ => Multiplicative.ofAdd (1 : ℤ)) (by simp)
    ((Subgroup.eq_top_iff' _).2 fun g => by
      have h := zpow_mem (mem_generated (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) 0) g.toAdd
      rwa [value, ofAdd_toAdd] at h)
    (Set.range (pow 0))
    (fun g => by
      obtain ⟨w, rfl⟩ := bar_surjective _ g
      obtain ⟨k, hk⟩ := one_symbol (gen (∅ : Set (Word (Fin 1)))) w
      exact ⟨_, ⟨k, rfl⟩, by rw [bar, bar, hk, val_pow]⟩)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      simp only [val_pow, value] at h
      rw [Multiplicative.ofAdd.injective h])
  exact ⟨e, he 0⟩

/-- Statement 3. -/
theorem product_presentation {D C : Type*} [Group D] [Group C] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (y : D) (x : C) (gen_y : ∀ g : D, g ∈ Subgroup.zpowers y) (ord_y : orderOf y = m)
    (gen_x : ∀ g : C, g ∈ Subgroup.zpowers x) (ord_x : orderOf x = n) :
    ∃ e : Pres (product m n) ≃* D × C, e (gen _ 0) = (y, 1) ∧ e (gen _ 1) = (1, x) := by
  obtain ⟨ha, hb, comm⟩ := (relators_product (gen (product m n))).1 fun _ => bar_relator
  let φ : Fin 2 → D × C := ![(y, 1), (1, x)]
  have value (i j : ℕ) : φ 0 ^ i * φ 1 ^ j = (y ^ i, x ^ j) := by simp [φ]
  obtain ⟨e, he, -⟩ := recognise (R := product m n) φ
    ((relators_product φ).2 ⟨by simp [φ, ← ord_y, pow_orderOf_eq_one], by simp [φ, ← ord_x, pow_orderOf_eq_one],
      by simp [φ]⟩)
    (generate_two φ fun ⟨g, h⟩ => by
      obtain ⟨p, rfl⟩ := gen_y g
      obtain ⟨q, rfl⟩ := gen_x h
      exact ⟨p, q, by simp [φ]⟩)
    {w | ∃ i < m, ∃ j < n, w = pow 0 (i : ℤ) ++ pow 1 (j : ℤ)}
    (fun g => by
      obtain ⟨w, rfl⟩ := bar_surjective _ g
      obtain ⟨p, q, h⟩ := two_symbols _ comm w
      obtain ⟨i, hi, e⟩ := reduce_exponent hm ha p
      obtain ⟨j, hj, e'⟩ := reduce_exponent hn hb q
      exact ⟨_, ⟨i, hi, j, hj, rfl⟩, by
        rw [bar, bar, h, e, e', val_append, val_pow, val_pow, zpow_natCast, zpow_natCast]⟩)
    (by
      rintro _ ⟨i, hi, j, hj, rfl⟩ _ ⟨i', hi', j', hj', rfl⟩ h
      simp only [val_append, val_pow, zpow_natCast, value, Prod.mk.injEq] at h
      rw [pow_injOn_Iio_orderOf (by simpa [ord_y] using hi) (by simpa [ord_y] using hi') h.1,
        pow_injOn_Iio_orderOf (by simpa [ord_x] using hj) (by simpa [ord_x] using hj') h.2])
  exact ⟨e, he 0, he 1⟩

/-- Statement 4. -/
theorem free_abelian_presentation :
    ∃ e : Pres free ≃* Multiplicative ℤ × Multiplicative ℤ,
      e (gen _ 0) = (Multiplicative.ofAdd 1, 1) ∧ e (gen _ 1) = (1, Multiplicative.ofAdd 1) := by
  let φ : Fin 2 → Multiplicative ℤ × Multiplicative ℤ :=
    ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  have value (p q : ℤ) : φ 0 ^ p * φ 1 ^ q = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) := by
    have (k : ℤ) : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
      rw [← ofAdd_zsmul]; simp
    simp [φ, this]
  obtain ⟨e, he, -⟩ := recognise (R := free) φ ((relators_free φ).2 (by simp [φ]))
    (generate_two φ fun ⟨g, h⟩ => ⟨g.toAdd, h.toAdd, (value _ _).symm⟩)
    {w | ∃ p q : ℤ, w = pow 0 p ++ pow 1 q}
    (fun g => by
      obtain ⟨w, rfl⟩ := bar_surjective _ g
      obtain ⟨p, q, h⟩ := two_symbols _ ((relators_free (gen free)).1 fun _ => bar_relator) w
      exact ⟨_, ⟨p, q, rfl⟩, by rw [bar, bar, h, val_append, val_pow, val_pow]⟩)
    (by
      rintro _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩ h
      simp only [val_append, val_pow, value, Prod.mk.injEq] at h
      rw [Multiplicative.ofAdd.injective h.1, Multiplicative.ofAdd.injective h.2])
  exact ⟨e, he 0, he 1⟩

/-- grp.free.cyclic-and-abelian-presentations.proof-normal-forms-and-the-named-group.
For `m, n ≥ 1`, `C = ⟨x⟩` with `x` of order `n` and `D = ⟨y⟩` with `y` of order `m`:
(1) `⟨a | aⁿ⟩ ≅ C` by `a ↦ x`; (2) `⟨a | ⟩ ≅ ℤ` by `a ↦ 1`; (3) `⟨a, b | aᵐ, bⁿ, a b a⁻¹ b⁻¹⟩ ≅ D × C`
by `a ↦ (y, e)`, `b ↦ (e, x)`; (4) `⟨a, b | a b a⁻¹ b⁻¹⟩ ≅ ℤ × ℤ` by `a ↦ (1, 0)`, `b ↦ (0, 1)`. The
additive group `ℤ` is written `Multiplicative ℤ`. -/
theorem cyclic_and_abelian {C D : Type*} [Group C] [Group D] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x : C) (gen_x : ∀ g : C, g ∈ Subgroup.zpowers x) (ord_x : orderOf x = n)
    (y : D) (gen_y : ∀ g : D, g ∈ Subgroup.zpowers y) (ord_y : orderOf y = m) :
    (∃ e : Pres (cyclic n) ≃* C, e (gen _ 0) = x) ∧
    (∃ e : Pres (∅ : Set (Word (Fin 1))) ≃* Multiplicative ℤ,
      e (gen _ 0) = Multiplicative.ofAdd 1) ∧
    (∃ e : Pres (product m n) ≃* D × C, e (gen _ 0) = (y, 1) ∧ e (gen _ 1) = (1, x)) ∧
    ∃ e : Pres free ≃* Multiplicative ℤ × Multiplicative ℤ,
      e (gen _ 0) = (Multiplicative.ofAdd 1, 1) ∧ e (gen _ 1) = (1, Multiplicative.ofAdd 1) :=
  ⟨cyclic_presentation hn x gen_x ord_x, integers_presentation,
    product_presentation hm hn y x gen_y ord_y gen_x ord_x, free_abelian_presentation⟩

end Arche.Lessons.GroupProofs.FreePresentations1.CyclicAndAbelian
