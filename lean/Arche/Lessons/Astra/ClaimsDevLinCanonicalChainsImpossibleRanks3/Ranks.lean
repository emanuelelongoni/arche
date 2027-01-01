import Arche.Lessons.Next.LinCanonical.Square
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks3.Ranks

open Module LinearMap Arche.Lessons.Next.LinCanonical.Square

-- Only entries through m are used. Check nonnegativity separately so truncated
-- natural subtraction cannot conceal an increase in the proposed ranks.
def Valid (r : ℕ → ℕ) (m : ℕ) :=
  (∀ k < m, r (k+1) ≤ r k) ∧
  (∀ k, k+1 < m → r (k+1) - r (k+2) ≤ r k - r (k+1))

example : ¬ Valid (fun k => if k = 0 then 1 else if k = 1 then 2 else 0) 2 :=
  fun h => by have := h.1 0 (by decide); norm_num at this

theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n m : ℕ) (hn : 1 ≤ n) (hd : finrank K V = n)
    (r : ℕ → ℕ) (h0 : r 0 = n) (hz : r m = 0) :
    (∃ N : End K V, IsNilpotent N ∧ ∀ k ≤ m, finrank K (range (N^k)) = r k) ↔
    Valid r m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  constructor
  · rintro ⟨N,_,h⟩
    change ∀ k ≤ m, rk N k = r k at h
    constructor
    · intro k hk
      rw [← h _ hk,← h _ hk.le]
      exact rk_succ_le N k
    · intro k hk
      rw [← h _ hk.le,← h _ hk,← h _ (by omega)]
      exact fall_succ_le N (j := k+1) (by omega)
  · rintro ⟨dec,loss⟩
    let d (k : ℕ) := if k ≤ m then r (k-1) - r k else 0
    have step (k : ℕ) (hk : k < m) : d (k+1) + r (k+1) = r k := by
      simpa [d,show k+1 ≤ m from hk] using Nat.sub_add_cancel (dec k hk)
    have mono (k : ℕ) (hk : 1 ≤ k) : d (k+1) ≤ d k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
      by_cases hj : j+1+1 ≤ m
      · simpa [d,hj,show j+1 ≤ m by omega] using loss j hj
      · simp [d,hj]
    have total (k : ℕ) (hk : k ≤ m) :
        (∑ j ∈ Finset.range k, d (j+1)) + r k = n := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        rw [Finset.sum_range_succ,add_assoc,step k hk,ih (by omega)]
    obtain ⟨N,h⟩ := exists_falls (K := K) (V := V) d mono m
      (by intro k hk; simp [d,hk.not_ge]) (by simpa [hz,hd] using total m le_rfl)
    have ranks (k : ℕ) (hk : k ≤ m) : rk N k = r k := by
      induction k with
      | zero => rw [rk_zero,hd,h0]
      | succ k ih =>
        have e := fall_add N k
        rw [h _ (by omega),ih (by omega),← step k hk] at e
        exact Nat.add_left_cancel e
    have z := (ranks m le_rfl).trans hz
    exact ⟨N,⟨m,range_eq_bot.mp (Submodule.finrank_eq_zero.mp z)⟩,ranks⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks3.Ranks
