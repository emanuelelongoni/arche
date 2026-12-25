import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.dimension.meeting.forced-to-share`, stated in the section
"Dimension without a single vector".
-/

/-- `C 0, C 1, ..., C k` is a chain of length `k` of subsets of `S`: each is strictly contained in
the next. -/
def IsChainIn {α : Type*} (S : Set α) (k : ℕ) (C : Fin (k + 1) → Set α) : Prop :=
  (∀ i, C i ⊆ S) ∧ ∀ i : Fin k, C i.castSucc ⊂ C i.succ

/-- The claim `m5`. -/
theorem certificate {α : Type*} (S : Set α) (hS : S.Finite) (n : ℕ) (hn : S.ncard = n) :
    (∀ (k : ℕ) (C : Fin (k + 1) → Set α), IsChainIn S k C → k ≤ n) ∧
    ∃ C : Fin (n + 1) → Set α, IsChainIn S n C := by
  constructor
  · rintro k C ⟨hC, hlt⟩
    have key : ∀ i : Fin (k + 1), (i : ℕ) ≤ (C i).ncard := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := Set.ncard_lt_ncard (hlt i) (hS.subset (hC _))
        simp only [Fin.val_castSucc, Fin.val_succ] at *
        omega
    have h1 := key (Fin.last k)
    have h2 := Set.ncard_le_ncard (hC (Fin.last k)) hS
    simp only [Fin.val_last] at h1
    omega
  · have := hS.to_subtype
    let e : Fin n ≃ S := (Finite.equivFinOfCardEq (by rw [← hn]; rfl)).symm
    refine ⟨fun i => {x | ∃ j : Fin n, (j : ℕ) < i ∧ (e j : α) = x}, ?_, fun i => ?_⟩
    · rintro i _ ⟨j, -, rfl⟩
      exact (e j).2
    · refine Set.ssubset_iff_exists.2 ⟨?_, (e i : α), ⟨i, by simp, rfl⟩, ?_⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, by simp at hj ⊢; omega, rfl⟩
      · rintro ⟨j, hj, h⟩
        have : j = i := e.injective (Subtype.ext h)
        simp [this] at hj

end Arche.Developments.ForcedToShare.Claim5
