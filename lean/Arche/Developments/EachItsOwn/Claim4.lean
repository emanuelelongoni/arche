import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

namespace Arche.Developments.EachItsOwn.Claim4

/-!
Certificate for the claim `m4` of `dev.logic.objects.dependent.each-its-own`, stated in the section
"An answer for each", and for part 4 of the exercise "Six programs and a machine". A sequence `s_1, s_2, ...` is a function on `ℕ`, and `s_(i+1)` is `s i`. The
member `1` is `true` and the member `0` is `false`.
-/

/-- The machine answers each sequence after it has read finitely many members: for every `s` there is
an `N` such that each `t` that agrees with `s` in the first `N` members gets the same answer. -/
def LocallyDetermined {α β : Type*} (h : (ℕ → α) → β) : Prop :=
  ∀ s, ∃ N, ∀ t, (∀ i < N, t i = s i) → h t = h s

/-- The sequence whose only `1` stands at the place `N + 1`. -/
def single (N : ℕ) : ℕ → Bool := fun i => decide (i = N)

/-- The machine of the page is wrong at the sequence of noughts, or at a sequence with one `1`. -/
theorem wrong {h : (ℕ → Bool) → Bool} (hh : LocallyDetermined h) :
    h (fun _ => false) = true ∨ ∃ N, h (single N) = false := by
  obtain ⟨N, hN⟩ := hh fun _ => false
  cases h0 : h fun _ => false
  · exact .inr ⟨N, (hN _ fun i hi => decide_eq_false (Nat.ne_of_lt hi)).trans h0⟩
  · exact .inl rfl

theorem no_machine {h : (ℕ → Bool) → Bool} (hh : LocallyDetermined h) :
    ¬ ∀ s, h s = true ↔ ∃ n, s n = true := fun hs => by
  rcases wrong hh with h0 | ⟨N, hN⟩
  · obtain ⟨n, hn⟩ := (hs _).1 h0
    exact Bool.false_ne_true hn
  · exact Bool.false_ne_true (hN.symm.trans ((hs _).2 ⟨N, decide_eq_true rfl⟩))

/-- The sequence with noughts at the first `N` places, and ones from then on -/
def onesFrom (N : ℕ) : ℕ → Bool := fun i => decide (N ≤ i)

/-- A machine that answers `true` for "infinitely many ones" and `false` for "only finitely many" is
wrong at the sequence of noughts, or at a sequence of noughts and then ones only. -/
theorem wrong_infinitely {h : (ℕ → Bool) → Bool} (hh : LocallyDetermined h) :
    h (fun _ => false) = true ∨ ∃ N, h (onesFrom N) = false := by
  obtain ⟨N, hN⟩ := hh fun _ => false
  cases h0 : h fun _ => false
  · exact .inr ⟨N, (hN _ fun i hi => decide_eq_false (Nat.not_le_of_lt hi)).trans h0⟩
  · exact .inl rfl

theorem onesFrom_infinite (N k : ℕ) : ∃ n, k ≤ n ∧ onesFrom N n = true :=
  ⟨max N k, Nat.le_max_right N k, decide_eq_true (Nat.le_max_left N k)⟩

/-- The claim `m4`. -/
theorem certificate :
    -- classically each sequence consists of noughts only, or has a `1`
    (∀ s : ℕ → Bool, (∀ n, s n = false) ∨ ∃ n, s n = true) ∧
    -- a machine that reads finitely many members is wrong for the sequence of noughts, or for a
    -- sequence with exactly one `1`
    (∀ h : (ℕ → Bool) → Bool, LocallyDetermined h →
      h (fun _ => false) = true ∨
        ∃ s : ℕ → Bool, h s = false ∧ ∃! n, s n = true) ∧
    -- so there is no such machine that is right about "there is a `1`" for every sequence
    (¬ ∃ h : (ℕ → Bool) → Bool, LocallyDetermined h ∧ ∀ s, h s = true ↔ ∃ n, s n = true) ∧
    -- nor one that hands back a proof that all members are `0`, or a place where a `1` stands
    (¬ ∃ h : (s : ℕ → Bool) → (PLift (∀ n, s n = false)) ⊕ {n // s n = true},
      LocallyDetermined fun s => (h s).isRight) ∧
    -- for a `1` among the first `k` members, for instance among the first thousand, there is one
    (∀ k : ℕ, ∃ h : (ℕ → Bool) → Bool, LocallyDetermined h ∧ ∀ s, h s = true ↔ ∃ n < k, s n = true) ∧
    (∃ h : (ℕ → Bool) → Bool, LocallyDetermined h ∧ ∀ s, h s = true ↔ ∃ n < 1000, s n = true) ∧
    -- "infinitely many ones", that is, after each place there is still a `1`: a machine that reads
    -- finitely many members is wrong for the sequence of noughts, or it answers "only finitely many"
    -- for a sequence that consists of ones from some place on
    (∀ h : (ℕ → Bool) → Bool, LocallyDetermined h →
      h (fun _ => false) = true ∨
        ∃ N, h (onesFrom N) = false ∧ ∀ k, ∃ n, k ≤ n ∧ onesFrom N n = true) ∧
    -- so no such machine is right for every sequence
    (¬ ∃ h : (ℕ → Bool) → Bool,
      LocallyDetermined h ∧ ∀ s, h s = true ↔ ∀ k, ∃ n, k ≤ n ∧ s n = true) := by
  have bounded : ∀ k : ℕ, ∃ h : (ℕ → Bool) → Bool,
      LocallyDetermined h ∧ ∀ s, h s = true ↔ ∃ n < k, s n = true := fun k => by
    refine ⟨fun s => decide (∃ n < k, s n = true), fun s => ⟨k, fun t ht => ?_⟩,
      fun s => decide_eq_true_iff⟩
    exact decide_eq_decide.2 (exists_congr fun n => and_congr_right fun hn => by rw [ht n hn])
  refine ⟨fun s => ?_, fun h hh => ?_, fun ⟨h, hh, hs⟩ => no_machine hh hs, ?_, bounded, bounded 1000,
    fun h hh => (wrong_infinitely hh).imp id fun ⟨N, hN⟩ => ⟨N, hN, onesFrom_infinite N⟩, ?_⟩
  · by_cases hs : ∃ n, s n = true
    · exact .inr hs
    · exact .inl fun n => Bool.eq_false_iff.2 fun hn => hs ⟨n, hn⟩
  · exact (wrong hh).imp id fun ⟨N, hN⟩ => ⟨_, hN, N, decide_eq_true rfl, fun _ => of_decide_eq_true⟩
  · rintro ⟨h, hh⟩
    refine no_machine hh fun s => ?_
    cases h s with
    | inl p => exact ⟨fun e => absurd e Bool.false_ne_true,
        fun ⟨n, hn⟩ => absurd ((p.down n).symm.trans hn) Bool.false_ne_true⟩
    | inr n => exact ⟨fun _ => ⟨n.1, n.2⟩, fun _ => rfl⟩
  · rintro ⟨h, hh, hs⟩
    rcases wrong_infinitely hh with h0 | ⟨N, hN⟩
    · obtain ⟨n, -, hn⟩ := (hs _).1 h0 0
      exact Bool.false_ne_true hn
    · exact Bool.false_ne_true (hN.symm.trans ((hs _).2 (onesFrom_infinite N)))

end Arche.Developments.EachItsOwn.Claim4
