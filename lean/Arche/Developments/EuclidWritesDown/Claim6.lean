import Arche.Lessons.ContinuedFractions.EverySequence
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.digits.euclid.what-euclid-writes-down`.

For digits `s 0, s 1, …` the number `p_n` of the box is `P s (n + 1)`.
-/

open Arche.Lessons.ContinuedFractions.EverySequence (P)
open Finset

/-- A piece: a square on the cell `k` with the colour `c`, or a domino on the cells `k`, `k + 1`. -/
inductive Piece
  | square (k c : ℕ)
  | domino (k : ℕ)
  deriving DecidableEq

/-- The cells that a piece covers. -/
def Piece.cells : Piece → Finset ℕ
  | square k _ => {k}
  | domino k => {k, k + 1}

/-- The set `T` of pieces covers the strip of the cells `0, …, m - 1`: no piece reaches out of the
strip, a square on the cell `k` has one of the `a k` colours `0, …, a k - 1`, and every cell of the
strip lies under exactly one piece. -/
structure Covers (a : ℕ → ℕ) (m : ℕ) (T : Finset Piece) : Prop where
  inside : ∀ t ∈ T, ∀ k ∈ t.cells, k < m
  colour : ∀ k c, Piece.square k c ∈ T → c < a k
  once : ∀ k < m, ∃! t, t ∈ T ∧ k ∈ t.cells

variable {a : ℕ → ℕ} {m : ℕ} {T : Finset Piece}

/-- Every piece covers a cell. -/
lemma cells_nonempty (t : Piece) : ∃ k, k ∈ t.cells := by
  cases t with
  | square k c => exact ⟨k, by simp [Piece.cells]⟩
  | domino k => exact ⟨k, by simp [Piece.cells]⟩

lemma covers_zero : Covers a 0 T ↔ T = ∅ := by
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨k, hk⟩ := cells_nonempty t
    exact absurd (h.inside t ht k hk) (by omega)
  · rintro rfl
    exact ⟨by simp, by simp, by simp⟩

/-- A piece whose cells are `m, …, m' - 1` can be laid at the right end of a covered strip. -/
lemma Covers.insert {m' : ℕ} (h : Covers a m T) {t : Piece} (hm : m ≤ m')
    (ht : ∀ k, k ∈ t.cells ↔ m ≤ k ∧ k < m') (hc : ∀ k c, t = .square k c → c < a k) :
    Covers a m' (insert t T) := by
  refine ⟨fun x hx k hk => ?_, fun k c hx => ?_, fun k hk => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ((ht k).mp hk).2
    · exact (h.inside x hx k hk).trans_le hm
  · rcases Finset.mem_insert.mp hx with e | hx
    · exact hc k c e.symm
    · exact h.colour k c hx
  · rcases Nat.lt_or_ge k m with hkm | hkm
    · obtain ⟨x, ⟨hx, hxk⟩, u⟩ := h.once k hkm
      refine ⟨x, ⟨Finset.mem_insert_of_mem hx, hxk⟩, ?_⟩
      rintro y ⟨hy, hyk⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · have := ((ht k).mp hyk).1
        omega
      · exact u y ⟨hy, hyk⟩
    · refine ⟨t, ⟨Finset.mem_insert_self t T, (ht k).mpr ⟨hkm, hk⟩⟩, ?_⟩
      rintro y ⟨hy, hyk⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · have := h.inside y hy k hyk
        omega

/-- If the piece on the last cell is taken away, the rest covers the shorter strip. -/
lemma Covers.erase {m' : ℕ} (h : Covers a m' T) {t : Piece} (htT : t ∈ T) (hm : m < m')
    (ht : ∀ k, k ∈ t.cells ↔ m ≤ k ∧ k < m') : Covers a m (T.erase t) := by
  have apart : ∀ x ∈ T, x ≠ t → ∀ k ∈ x.cells, k < m := by
    intro x hx hne k hk
    by_contra hc
    have hk' := h.inside x hx k hk
    obtain ⟨y, -, u⟩ := h.once k hk'
    exact hne ((u x ⟨hx, hk⟩).trans (u t ⟨htT, (ht k).mpr ⟨by omega, hk'⟩⟩).symm)
  refine ⟨fun x hx k hk => ?_, fun k c hx => h.colour k c (Finset.mem_of_mem_erase hx),
    fun k hk => ?_⟩
  · exact apart x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) k hk
  · obtain ⟨x, ⟨hx, hxk⟩, u⟩ := h.once k (hk.trans hm)
    refine ⟨x, ⟨Finset.mem_erase.mpr ⟨?_, hx⟩, hxk⟩, fun y hy =>
      u y ⟨Finset.mem_of_mem_erase hy.1, hy.2⟩⟩
    rintro rfl
    have := ((ht k).mp hxk).1
    omega

/-- All coverings, by what lies at the right end. -/
def coverings (a : ℕ → ℕ) : ℕ → Finset (Finset Piece)
  | 0 => {∅}
  | 1 => (range (a 0)).image fun c => {.square 0 c}
  | m + 2 => (range (a (m + 1)) ×ˢ coverings a (m + 1)).image
        (fun x => insert (.square (m + 1) x.1) x.2) ∪
      (coverings a m).image (insert (.domino m))

lemma square_cells (m c k : ℕ) : k ∈ (Piece.square m c).cells ↔ m ≤ k ∧ k < m + 1 := by
  simp only [Piece.cells, mem_singleton]
  omega

lemma domino_cells (m k : ℕ) : k ∈ (Piece.domino m).cells ↔ m ≤ k ∧ k < m + 2 := by
  simp only [Piece.cells, mem_insert, mem_singleton]
  omega

/-- What lies on the last cell: a square or a domino. -/
lemma last_piece (h : Covers a (m + 1) T) :
    (∃ c < a m, Piece.square m c ∈ T) ∨ ∃ l, m = l + 1 ∧ Piece.domino l ∈ T := by
  obtain ⟨t, ⟨ht, hk⟩, -⟩ := h.once m (by omega)
  cases t with
  | square k c =>
    obtain rfl : m = k := by simpa [Piece.cells] using hk
    exact Or.inl ⟨c, h.colour m c ht, ht⟩
  | domino k =>
    have := h.inside _ ht (k + 1) (by simp [Piece.cells])
    have : m = k ∨ m = k + 1 := by simpa [Piece.cells] using hk
    exact Or.inr ⟨k, by omega, ht⟩

lemma square_insert (h : Covers a m T) {c : ℕ} (hc : c < a m) :
    Covers a (m + 1) (insert (.square m c) T) :=
  h.insert (by omega) (square_cells m c) fun k d e => by
    obtain ⟨rfl, rfl⟩ := Piece.square.inj e
    exact hc

lemma mem_coverings (a : ℕ → ℕ) : ∀ (m : ℕ) (T : Finset Piece), T ∈ coverings a m ↔ Covers a m T
  | 0, T => by rw [coverings, mem_singleton, covers_zero]
  | 1, T => by
    rw [coverings, mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact square_insert (covers_zero.mpr rfl) (mem_range.mp hc)
    · intro h
      rcases last_piece h with ⟨c, hc, ht⟩ | ⟨l, hl, -⟩
      · refine ⟨c, mem_range.mpr hc, ?_⟩
        have := covers_zero.mp (h.erase ht (by omega) (square_cells 0 c))
        rw [← insert_erase ht, this]
        rfl
      · omega
  | m + 2, T => by
    simp only [coverings, mem_union, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · rintro (⟨c, S, ⟨hc, hS⟩, rfl⟩ | ⟨S, hS, rfl⟩)
      · exact square_insert ((mem_coverings a (m + 1) S).mp hS) hc
      · exact ((mem_coverings a m S).mp hS).insert (by omega) (domino_cells m)
          fun k c e => by cases e
    · intro h
      rcases last_piece h with ⟨c, hc, ht⟩ | ⟨l, hl, ht⟩
      · exact Or.inl ⟨c, _, ⟨hc, (mem_coverings a (m + 1) _).mpr
          (h.erase ht (by omega) (square_cells (m + 1) c))⟩, insert_erase ht⟩
      · obtain rfl : m = l := by omega
        exact Or.inr ⟨_, (mem_coverings a m _).mpr (h.erase ht (by omega) (domino_cells m)),
          insert_erase ht⟩

/-- A piece on a cell outside of the strip does not belong to a covering. -/
lemma not_mem (h : Covers a m T) {t : Piece} {k : ℕ} (hk : k ∈ t.cells) (hm : m ≤ k) : t ∉ T :=
  fun ht => by
    have := h.inside t ht k hk
    omega

/-- The number of coverings follows the rule of the numerators. -/
lemma card_coverings (a : ℕ → ℕ) : ∀ m, ((coverings a m).card : ℤ) = P (fun k => (a k : ℤ)) m
  | 0 => by simp [coverings, P]
  | 1 => by
    rw [coverings, card_image_of_injective _ fun c d h => by simpa using h]
    simp [P]
  | m + 2 => by
    have sq : ∀ c, m + 1 ∈ (Piece.square (m + 1) c).cells := fun c => by simp [Piece.cells]
    have dm : m + 1 ∈ (Piece.domino m).cells := by simp [Piece.cells]
    have dm' : m ∈ (Piece.domino m).cells := by simp [Piece.cells]
    rw [coverings, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, card_product,
      card_range]
    · push_cast
      rw [card_coverings a (m + 1), card_coverings a m, P]
    · intro S hS S' hS' e
      have h := (mem_coverings a m S).mp hS
      have h' := (mem_coverings a m S').mp hS'
      have := congrArg (Finset.erase · (Piece.domino m)) e
      simpa [erase_insert (not_mem h dm' le_rfl), erase_insert (not_mem h' dm' le_rfl)] using this
    · rintro ⟨c, S⟩ hS ⟨d, S'⟩ hS' e
      have h := (mem_coverings a (m + 1) S).mp (mem_product.mp hS).2
      have h' := (mem_coverings a (m + 1) S').mp (mem_product.mp hS').2
      change insert (Piece.square (m + 1) c) S = insert (Piece.square (m + 1) d) S' at e
      have mem : Piece.square (m + 1) c ∈ insert (Piece.square (m + 1) d) S' :=
        e ▸ mem_insert_self _ _
      obtain rfl : c = d := by
        rcases mem_insert.mp mem with e | hc
        · exact (Piece.square.inj e).2
        · exact absurd hc (not_mem h' (sq c) le_rfl)
      have := congrArg (Finset.erase · (Piece.square (m + 1) c)) e
      simp only [erase_insert (not_mem h (sq c) le_rfl),
        erase_insert (not_mem h' (sq c) le_rfl)] at this
      rw [this]
    · rw [disjoint_left]
      intro U hU hU'
      obtain ⟨⟨c, S⟩, -, rfl⟩ := mem_image.mp hU
      obtain ⟨S', hS', e⟩ := mem_image.mp hU'
      have h' := (mem_coverings a m S').mp hS'
      have mem : Piece.square (m + 1) c ∈ insert (Piece.domino m) S' := e ▸ mem_insert_self _ _
      rcases mem_insert.mp mem with e | hc
      · cases e
      · exact not_mem h' (sq c) (by omega) hc

/-- The claim `m6`: the coverings of the strip of the cells `0, …, n` are finitely many, and their
number is `p_n`. Nothing is asked of the digits after `a n`. -/
theorem certificate (n : ℕ) (a : ℕ → ℕ) (_ha : ∀ k ≤ n, 1 ≤ a k) :
    {T : Finset Piece | Covers a (n + 1) T}.Finite ∧
    ({T : Finset Piece | Covers a (n + 1) T}.ncard : ℤ) = P (fun k => (a k : ℤ)) (n + 1) := by
  have e : {T : Finset Piece | Covers a (n + 1) T} =
      (coverings a (n + 1) : Set (Finset Piece)) := by
    ext T
    exact (mem_coverings a (n + 1) T).symm
  rw [e]
  exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, card_coverings]⟩

end Arche.Developments.EuclidWritesDown.Claim6
