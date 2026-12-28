import Mathlib

/-! From a row to a round trip, in "All in one row". -/

namespace Arche.Lessons.Astra.ClaimsHard1.Trip

variable {G : Type*} [Fintype G]

/-- A tour written cyclically starting at the host is specified by the order
of the other towns. Removing the host gives this very list. -/
def visits (xs : List G) : Prop := xs.Nodup ∧ ∀ g, g ∈ xs

variable (knows : G → G → Prop) [DecidableRel knows]

def road (x y : G) : ℕ :=
  if knows x y then 1 else 1000 * (Fintype.card G + 1) + 1

/-- Host to first guest, then guest to guest, then last guest to host.
For the empty party we count a single unit step from host to host. -/
def cost : List G → ℕ
  | [] => 1
  | [_] => 2
  | x :: y :: ys => road knows x y + cost (y :: ys)

lemma size (xs : List G) (hv : visits xs) : xs.length = Fintype.card G := by
  classical
  have h : xs.toFinset = Finset.univ := by ext x; simp [hv.2 x]
  rw [← List.toFinset_card_of_nodup hv.1, h, Finset.card_univ]

lemma roads (xs : List G) :
    xs.length + 1 ≤ cost knows xs ∧
    (xs.IsChain knows → cost knows xs = xs.length + 1) ∧
    (cost knows xs ≤ 1000 * (Fintype.card G + 1) → xs.IsChain knows) := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cost]
    | cons y ys =>
      rw [cost, List.isChain_cons_cons]
      obtain ⟨lo, good, cheap⟩ := ih
      rw [List.length_cons]
      unfold road
      split_ifs with h
      · refine ⟨by omega, fun hc => ?_, fun hc => ⟨h, cheap (by omega)⟩⟩
        rw [good hc.2, Nat.add_comm 1]
      · exact ⟨by omega, fun hc => False.elim (h hc.1), fun hc => by omega⟩

/-- The short tour built from a row attains the universal lower bound.
Every tour within the given budget yields a row by deleting its host. -/
theorem round_trip :
    ((∃ xs, visits xs ∧ xs.IsChain knows) →
      IsLeast {d : ℕ | ∃ xs, visits xs ∧ cost knows xs = d} (Fintype.card G + 1)) ∧
    (∀ xs, visits xs → cost knows xs ≤ 1000 * (Fintype.card G + 1) → xs.IsChain knows) := by
  refine ⟨?_, fun xs _ => (roads knows xs).2.2⟩
  rintro ⟨xs, hv, hc⟩
  refine ⟨⟨xs, hv, by rw [(roads knows xs).2.1 hc, size xs hv]⟩, ?_⟩
  rintro d ⟨ys, hy, rfl⟩
  rw [← size ys hy]
  exact (roads knows ys).1

end Arche.Lessons.Astra.ClaimsHard1.Trip
