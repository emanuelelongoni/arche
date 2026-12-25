import Arche.Developments.OneNumber.Claim1

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in "One argument is
enough" and "Copy and exchange". `cantor` is the pairing `c` by diagonals, with the projections `π₁` and `π₂`,
and the diagonal `d` consists of the numbers from `triangle d = d(d + 1)/2` up to, but without,
`triangle (d + 1)`.
-/

open Arche.Lessons.Category.PairingSchemes (cantor triangle cantorScheme IsScheme projectionsForced)
open Arche.Developments.OneNumber.Claim1 (cantor_eq triangle_succ)

/-- The claim `m5`. -/
theorem certificate :
    ∃ π₁ π₂ : ℕ → ℕ, IsScheme cantor π₁ π₂ ∧
      -- exactly one map `s` belongs to addition; it takes 17 to 5, and a number to its diagonal
      (∃! s : ℕ → ℕ, ∀ m n, s (cantor m n) = m + n) ∧
      (∀ s : ℕ → ℕ, (∀ m n, s (cantor m n) = m + n) →
        s 17 = 5 ∧ ∀ N d, s N = d ↔ triangle d ≤ N ∧ N < triangle (d + 1)) ∧
      -- exactly one map copies, the one with both components the identity
      (∃! δ : ℕ → ℕ, π₁ ∘ δ = id ∧ π₂ ∘ δ = id) ∧
      (∀ δ : ℕ → ℕ, π₁ ∘ δ = id ∧ π₂ ∘ δ = id →
        (∀ n, δ n = cantor n n) ∧ δ 0 = 0 ∧ δ 1 = 4 ∧ δ 2 = 12 ∧ δ 3 = 24) ∧
      -- exactly one map exchanges
      (∃! w : ℕ → ℕ, π₁ ∘ w = π₂ ∧ π₂ ∘ w = π₁) ∧
      (∀ w : ℕ → ℕ, π₁ ∘ w = π₂ ∧ π₂ ∘ w = π₁ →
        (∀ m n, w (cantor m n) = cantor n m) ∧ w 17 = 18) := by
  obtain ⟨π₁, π₂, h, _⟩ := cantorScheme.2.2.2.1
  have sum (s : ℕ → ℕ) (hs : ∀ m n, s (cantor m n) = m + n) (N : ℕ) : s N = π₁ N + π₂ N := by
    rw [← hs, h.code]
  have copy (δ : ℕ → ℕ) (hδ : π₁ ∘ δ = id ∧ π₂ ∘ δ = id) (n : ℕ) : δ n = cantor n n := by
    have a : π₁ (δ n) = n := congrFun hδ.1 n
    have b : π₂ (δ n) = n := congrFun hδ.2 n
    rw [← h.code (δ n), a, b]
  have exch (w : ℕ → ℕ) (hw : π₁ ∘ w = π₂ ∧ π₂ ∘ w = π₁) (N : ℕ) :
      w N = cantor (π₂ N) (π₁ N) := by
    have a : π₁ (w N) = π₂ N := congrFun hw.1 N
    have b : π₂ (w N) = π₁ N := congrFun hw.2 N
    rw [← h.code (w N), a, b]
  have mono : StrictMono triangle := strictMono_nat_of_lt_succ fun d => by
    have := triangle_succ d
    omega
  refine ⟨π₁, π₂, h, ⟨fun N => π₁ N + π₂ N, fun m n => ?_, fun s hs => funext (sum s hs)⟩,
    fun s hs => ⟨hs 2 3, fun N d => ?_⟩,
    ⟨fun n => cantor n n, ⟨funext fun n => h.left n n, funext fun n => h.right n n⟩,
      fun δ hδ => funext (copy δ hδ)⟩,
    fun δ hδ => ⟨copy δ hδ, copy δ hδ 0, copy δ hδ 1, copy δ hδ 2, copy δ hδ 3⟩,
    ⟨fun N => cantor (π₂ N) (π₁ N), ⟨funext fun N => h.left _ _, funext fun N => h.right _ _⟩,
      fun w hw => funext (exch w hw)⟩, fun w hw => ?_⟩
  · change π₁ (cantor m n) + π₂ (cantor m n) = m + n
    rw [h.left, h.right]
  · have low : triangle (s N) ≤ N ∧ N < triangle (s N + 1) := by
      have e := cantor_eq (π₁ N) (π₂ N)
      rw [h.code, ← sum s hs] at e
      have := triangle_succ (s N)
      have := sum s hs N
      omega
    constructor
    · rintro rfl
      exact low
    · rintro ⟨a, b⟩
      have := mono.lt_iff_lt.1 (low.1.trans_lt b)
      have := mono.lt_iff_lt.1 (a.trans_lt low.2)
      omega
  · have all (m n : ℕ) : w (cantor m n) = cantor n m := by rw [exch w hw, h.left, h.right]
    exact ⟨all, all 2 3⟩

end Arche.Developments.OneNumber.Claim5
