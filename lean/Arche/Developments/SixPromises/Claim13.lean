import Arche.Developments.SixPromises.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Push

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim13

/-!
Certificate for the claim `m13` of `dev.ana.line.equivalent-forms.six-promises`, the problem "Who sees
the sea?".
-/

/-- From the hill number `n` one can see the sea: no later hill is higher. -/
def View {α : Type*} [LinearOrder α] (x : ℕ → α) (n : ℕ) : Prop := ∀ m > n, x m ≤ x n

/-- Each sequence in a linear order has a subsequence that always falls or one that always rises,
where equal neighbours are allowed. If infinitely many hills have the view, take these. If not, begin behind the last of them, or anywhere if there is none, and go on to a higher hill each time. -/
theorem hills {α : Type*} [LinearOrder α] (x : ℕ → α) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (Antitone (fun k => x (i k)) ∨ Monotone (fun k => x (i k))) := by
  by_cases inf : ∀ N, ∃ n > N, View x n
  · choose g hg view using inf
    let i : ℕ → ℕ := Nat.rec (g 0) fun _ n => g n
    have up : StrictMono i := strictMono_nat_of_lt_succ fun k => hg (i k)
    have see : ∀ k, View x (i k)
      | 0 => view 0
      | k + 1 => view (i k)
    exact ⟨i, up, Or.inl (antitone_nat_of_succ_le fun k => see k _ (up k.lt_succ_self))⟩
  · unfold View at inf
    push Not at inf
    obtain ⟨N, hN⟩ := inf
    choose g hg higher using hN
    let i : ℕ → {n : ℕ // N < n} := Nat.rec ⟨N + 1, N.lt_succ_self⟩
      fun _ n => ⟨g n.1 n.2, n.2.trans (hg n.1 n.2)⟩
    exact ⟨fun k => (i k).1, strictMono_nat_of_lt_succ fun k => hg _ (i k).2,
      Or.inr (monotone_nat_of_le_succ fun k => (higher _ (i k).2).le)⟩

/-- The claim `m13`. -/
theorem certificate :
    (∀ (α : Type*) [LinearOrder α] (x : ℕ → α), ∃ i : ℕ → ℕ, StrictMono i ∧
      ((∀ k, x (i (k + 1)) ≤ x (i k)) ∨ ∀ k, x (i k) ≤ x (i (k + 1)))) ∧
    -- by this, *Rise* implies *Select* in every ordered field
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K], Rise K → Select K) := by
  constructor
  · intro α _ x
    obtain ⟨i, hi, h | h⟩ := hills x
    · exact ⟨i, hi, Or.inl fun k => h k.le_succ⟩
    · exact ⟨i, hi, Or.inr fun k => h k.le_succ⟩
  · intro K _ _ _ rise a b x hx
    obtain ⟨i, hi, h | h⟩ := hills x
    · -- a falling sequence: put a minus sign before all terms
      obtain ⟨s, hs⟩ := rise (fun k => -x (i k)) (fun _ _ l => neg_le_neg (h l))
        ⟨-a, by rintro _ ⟨k, rfl⟩; exact neg_le_neg (hx _).1⟩
      refine ⟨i, hi, -s, fun e he => ?_⟩
      obtain ⟨N, hN⟩ := hs e he
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rwa [← abs_neg, show -(-x (i n) - s) = x (i n) - -s by ring] at this
    · obtain ⟨s, hs⟩ := rise (fun k => x (i k)) h ⟨b, by rintro _ ⟨k, rfl⟩; exact (hx _).2⟩
      exact ⟨i, hi, s, hs⟩

end Arche.Developments.SixPromises.Claim13
