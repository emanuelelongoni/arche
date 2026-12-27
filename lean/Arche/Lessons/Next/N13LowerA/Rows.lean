import Arche.Lessons.Next.N13LowerA.Balance

/-! Is some row completely on? The function on `k` rows of `k` bits. -/

namespace Arche.Lessons.Next.N13LowerA.Rows

open Finset Arche.Lessons.LowerBounds Arche.Lessons.LowerBounds.Query

/-- The place `j` in the row `i`. -/
def place {k : ℕ} (i j : Fin k) : Fin (k * k) := finProdFinEquiv (i, j)

/-- The value is `1` if some row consists of ones only. -/
def rows (k : ℕ) (x : Cube (k * k)) : Bool := decide (∃ i : Fin k, ∀ j : Fin k, x (place i j) = true)

theorem rows_true {k : ℕ} {x : Cube (k * k)} :
    rows k x = true ↔ ∃ i : Fin k, ∀ j : Fin k, x (place i j) = true := by simp [rows]

theorem rows_false {k : ℕ} {x : Cube (k * k)} :
    rows k x = false ↔ ∀ i : Fin k, ∃ j : Fin k, x (place i j) = false := by simp [rows]

/-- A full row, or a zero in each row, is a certificate with `k` places. -/
theorem C_le_k (k : ℕ) : C (rows k) ≤ k := by
  refine C_le fun x => ?_
  cases hx : rows k x
  · choose z hz using rows_false.1 hx
    refine ⟨univ.image fun i => place i (z i), fun y hy => ?_, card_image_le.trans (by simp)⟩
    rw [hx, rows_false]
    exact fun i => ⟨z i, (hy _ (mem_image_of_mem _ (mem_univ i))).trans (hz i)⟩
  · obtain ⟨i, hi⟩ := rows_true.1 hx
    refine ⟨univ.image fun j => place i j, fun y hy => ?_, card_image_le.trans (by simp)⟩
    rw [hx, rows_true]
    exact ⟨i, fun j => (hy _ (mem_image_of_mem _ (mem_univ j))).trans (hi j)⟩

/-- An input is a list of `k` rows. -/
def split (k : ℕ) : Cube (k * k) ≃ (Fin k → Fin k → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem split_apply {k : ℕ} (x : Cube (k * k)) (i j : Fin k) : split k x i j = x (place i j) := rfl

/-- None of the `k` rows is full for `(2 ^ k - 1) ^ k` inputs. -/
theorem card_zero (k : ℕ) :
    (univ.filter fun x => rows k x = false).card = (2 ^ k - 1) ^ k := by
  have h : (univ.filter fun x => rows k x = false).map (split k).toEmbedding =
      Fintype.piFinset fun _ : Fin k => univ.erase (fun _ : Fin k => true) := by
    ext r
    obtain ⟨x, rfl⟩ := (split k).surjective r
    simp [rows_false, Fintype.mem_piFinset, funext_iff, split_apply]
  rw [← card_map, h, Fintype.card_piFinset]
  simp

/-- The other inputs have the value `1`. -/
theorem card_one (k : ℕ) :
    (univ.filter fun x => rows k x = true).card = 2 ^ (k * k) - (2 ^ k - 1) ^ k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Cube (k * k))))
    fun x => rows k x = true
  simp only [Bool.not_eq_true] at h
  rw [card_zero, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- The number of the inputs with the value `1` is odd. -/
theorem odd_one {k : ℕ} (hk : 1 ≤ k) : Odd (univ.filter fun x => rows k x = true).card := by
  have h0 : k ≠ 0 := by omega
  have h1 : Odd ((2 ^ k - 1) ^ k) :=
    Odd.pow (Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, h0⟩) _root_.odd_one)
  have h2 : Even (2 ^ (k * k)) := Nat.even_pow.2 ⟨even_two, mul_ne_zero h0 h0⟩
  have h3 : (2 ^ k - 1) ^ k ≤ 2 ^ (k * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  rw [card_one]
  exact Nat.Even.sub_odd h3 h2 h1

/-- `logic.lower-bounds.eg-rows`. For the function on `k` rows of `k` bits that asks whether some
row is full, `C(f) = k` and `D(f) = k ^ 2 = C(f) ^ 2`, for every `k ≥ 1`. The value is `0` for
`(2 ^ k - 1) ^ k` inputs. For ten rows of ten the value `1` occurs for `2 ^ 100 - 1023 ^ 10` inputs,
`C(f) = 10` and `D(f) = 100`. -/
theorem rows_example :
    (∀ k : ℕ, 1 ≤ k → (univ.filter fun x => rows k x = false).card = (2 ^ k - 1) ^ k ∧
      C (rows k) = k ∧ D (rows k) = k ^ 2 ∧ D (rows k) = C (rows k) ^ 2) ∧
    (univ.filter fun x => rows 10 x = true).card = 2 ^ 100 - 1023 ^ 10 ∧
    C (rows 10) = 10 ∧ D (rows 10) = 100 := by
  have h : ∀ k : ℕ, 1 ≤ k → C (rows k) = k ∧ D (rows k) = k ^ 2 := fun k hk => by
    have hkk : 1 ≤ k * k := Nat.mul_pos hk hk
    have hD : D (rows k) = k ^ 2 := by
      rw [sq]; exact (Balance.balance.1 _ hkk (rows k)).2 (odd_one hk)
    have hC := (Decision.certificate _ hkk (rows k)).2.2
    rw [hD] at hC
    exact ⟨le_antisymm (C_le_k k) ((Nat.pow_le_pow_iff_left two_ne_zero).1 hC), hD⟩
  refine ⟨fun k hk => ⟨card_zero k, (h k hk).1, (h k hk).2, ?_⟩, card_one 10,
    (h 10 (by norm_num)).1, (h 10 (by norm_num)).2⟩
  rw [(h k hk).1, (h k hk).2]

end Arche.Lessons.Next.N13LowerA.Rows
