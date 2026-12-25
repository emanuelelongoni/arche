import Arche.Lessons.First.W1Numbers.Laws

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim1

open Arche.Lessons.First.W1Numbers.Recursion Arche.Lessons.First.W1Numbers.Laws

/-!
Certificate for the claim `m1` of `dev.set.numbers.laws.same-step`, stated in the sections "Standing
and walking" and "The same beginning, the same step".

The numbers are an arbitrary type `N` with the three postulates, and `+` is any operation on it with
the two defining equations. No arithmetic of Lean is used.
-/

universe u v

/-- Same beginning, same step: same map. Only the third postulate is used. -/
theorem same {N : Type u} {Y : Type v} {zero : N} {s : N → N} (ind : SubsetInduction zero s)
    (g : N × Y → Y) {f h : N → Y} (h0 : f zero = h zero) (hf : ∀ n, f (s n) = g (n, f n))
    (hh : ∀ n, h (s n) = g (n, h n)) (n : N) : f n = h n :=
  congrFun (recursion_unique ind (c := h zero) ⟨rfl, hh⟩ ⟨h0, hf⟩) n

section
variable {N : Type u} [Zero N] [Add N] {s : N → N} (ind : SubsetInduction (0 : N) s)
  (add_zero : ∀ m : N, m + 0 = m) (add_succ : ∀ m n : N, m + s n = s (m + n))
include ind add_zero add_succ

/-- Both sides begin with `k + m` and go one step on each time. -/
theorem add_assoc' (k m n : N) : (k + m) + n = k + (m + n) :=
  same ind (fun p => s p.2) (f := fun n => (k + m) + n) (h := fun n => k + (m + n))
    (by simp only [add_zero]) (fun n => add_succ _ n) (fun n => by simp only [add_succ]) n

/-- Both sides begin with `0` and go one step on each time. -/
theorem zero_add' (n : N) : 0 + n = n :=
  same ind (fun p => s p.2) (f := fun n => 0 + n) (h := fun n => n)
    (add_zero 0) (fun n => add_succ 0 n) (fun _ => rfl) n

/-- Both sides begin with `s n` and go one step on each time; here `m` runs. -/
theorem succ_add' (n m : N) : s n + m = s (n + m) :=
  same ind (fun p => s p.2) (f := fun m => s n + m) (h := fun m => s (n + m))
    (by simp only [add_zero]) (fun m => add_succ _ m) (fun m => by simp only [add_succ]) m

/-- Both sides begin with `m` and go one step on each time. -/
theorem add_comm' (m n : N) : m + n = n + m :=
  same ind (fun p => s p.2) (f := fun n => m + n) (h := fun n => n + m)
    ((add_zero m).trans (zero_add' ind add_zero add_succ m).symm) (fun n => add_succ m n)
    (fun n => succ_add' ind add_zero add_succ n m) n

end

/-- The claim `m1`. -/
theorem certificate {N : Type u} [Zero N] (s : N → N) (hN : Postulates (0 : N) s) :
    -- the principle
    (∀ (Y : Type v) (g : N × Y → Y) (f h : N → Y), f 0 = h 0 → (∀ n, f (s n) = g (n, f n)) →
      (∀ n, h (s n) = g (n, h n)) → f = h) ∧
    -- there is exactly one operation with the two equations of the sum
    (∃! add : N → N → N, (∀ m, add m 0 = m) ∧ ∀ m n, add m (s n) = s (add m n)) ∧
    -- and for every operation `+` with these equations:
    ∀ [Add N], (∀ m : N, m + 0 = m) → (∀ m n : N, m + s n = s (m + n)) →
      (∀ n : N, 0 + n = n) ∧ (∀ n m : N, s n + m = s (n + m)) ∧
      (∀ k m n : N, (k + m) + n = k + (m + n)) ∧ (∀ m n : N, m + n = n + m) ∧
      -- `2 + 2 = 4`, where `1 = s 0`, `2 = s 1`, `3 = s 2`, `4 = s 3`
      ∀ one two three four : N, one = s 0 → two = s one → three = s two → four = s three →
        two + two = four := by
  have ind := hN.subset_induction
  refine ⟨fun Y g f h h0 hf hh => funext (same ind g h0 hf hh), operation hN id fun _ => s, ?_⟩
  intro _ add_zero add_succ
  refine ⟨zero_add' ind add_zero add_succ, succ_add' ind add_zero add_succ,
    add_assoc' ind add_zero add_succ, add_comm' ind add_zero add_succ, ?_⟩
  rintro one two three four h1 h2 h3 h4
  calc two + two = two + s one := congrArg (two + ·) h2
    _ = s (two + one) := add_succ _ _
    _ = s (two + s 0) := by rw [← h1]
    _ = s (s (two + 0)) := by rw [add_succ]
    _ = s (s two) := by rw [add_zero]
    _ = four := by rw [← h3, ← h4]

end Arche.Developments.SameStep.Claim1
