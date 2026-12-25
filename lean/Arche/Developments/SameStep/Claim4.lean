import Arche.Developments.SameStep.Claim1

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim4

open Arche.Lessons.First.W1Numbers.Recursion Arche.Lessons.First.W1Numbers.Laws

/-!
Certificate for the claim `m4` of `dev.set.numbers.laws.same-step`, stated in the section "Why,
then?". For a map `g` of a set to itself, `g^[n]` is `g` done `n` times, with `g^[0]` the identity.
-/

universe u

/-- In a monoid: both sides begin with `g ^ m`, since `g ^ 0 = 1` is neutral, and each step
multiplies by `g`, since brackets may be moved. -/
theorem pow_sum {M : Type u} [Monoid M] (g : M) (m n : ℕ) : g ^ (m + n) = g ^ m * g ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, mul_assoc, ← pow_succ]

/-- With brackets alone, without a neutral element, this holds for exponents from `1` on: here `p n`
is the power with the exponent `n + 1`. -/
theorem semigroup_sum {S : Type u} [Semigroup S] (g : S) (p : ℕ → S) (h0 : p 0 = g)
    (hs : ∀ n, p (n + 1) = p n * g) (m n : ℕ) : p (m + n + 1) = p m * p n := by
  induction n with
  | zero => rw [Nat.add_zero, hs, h0]
  | succ n ih => rw [← Nat.add_assoc, hs, ih, mul_assoc, ← hs]

/-- The same for the repetitions of a map. -/
theorem iterate_sum {X : Type u} (g : X → X) (m n : ℕ) : g^[m + n] = g^[m] ∘ g^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, Function.iterate_succ, ih, Function.iterate_succ]; rfl

/-- To add `n` is to do the step `n` times. Both sides begin with `x` and go one step on each time. -/
theorem steps {N : Type u} [Zero N] [Add N] {s : N → N} (ind : SubsetInduction (0 : N) s)
    (add_zero : ∀ m : N, m + 0 = m) (add_succ : ∀ m n : N, m + s n = s (m + n))
    {rep : N → N → N} (h0 : rep 0 = id) (hs : ∀ n, rep (s n) = s ∘ rep n) (n x : N) :
    rep n x = x + n :=
  Claim1.same ind (fun p => s p.2) (f := fun n => rep n x) (h := fun n => x + n)
    (by simp only [h0, id, add_zero]) (fun n => congrFun (hs n) x) (fun n => add_succ x n) n

/-- The claim `m4`. -/
theorem certificate :
    -- in every monoid
    (∀ (M : Type u) [Monoid M] (g : M) (m n : ℕ),
      g ^ (m + n) = g ^ m * g ^ n ∧ g ^ m * g ^ n = g ^ n * g ^ m) ∧
    -- with brackets only, for exponents from `1` on: `p n` is the power with exponent `n + 1`
    (∀ (S : Type u) [Semigroup S] (g : S) (p : ℕ → S), p 0 = g → (∀ n, p (n + 1) = p n * g) →
      ∀ m n, p (m + n + 1) = p m * p n ∧ p m * p n = p n * p m) ∧
    -- for the maps of a set to itself
    (∀ (X : Type u) (g : X → X) (m n : ℕ),
      g^[m + n] = g^[m] ∘ g^[n] ∧ g^[m] ∘ g^[n] = g^[n] ∘ g^[m]) ∧
    -- two maps that cannot be exchanged
    (∃ (X : Type u) (a b : X → X), a ∘ b ≠ b ∘ a) ∧
    -- numbers are repetitions of the step
    (∀ m n : ℕ, m + n = (Nat.succ^[m] ∘ Nat.succ^[n]) 0) ∧
    (∀ n : ℕ, (fun x => x + n) = Nat.succ^[n]) ∧
    -- the same on every system with the postulates, where `rep n` is the `n`-fold repetition of `s`
    ∀ (N : Type u) [Zero N] [Add N] (s : N → N), Postulates (0 : N) s →
      (∀ m : N, m + 0 = m) → (∀ m n : N, m + s n = s (m + n)) →
      (∃! rep : N → N → N, rep 0 = id ∧ ∀ n, rep (s n) = s ∘ rep n) ∧
      ∀ rep : N → N → N, rep 0 = id → (∀ n, rep (s n) = s ∘ rep n) →
        (∀ m n : N, m + n = (rep m ∘ rep n) 0) ∧ ∀ n : N, (fun x => x + n) = rep n := by
  have nat (n x : ℕ) : Nat.succ^[n] x = x + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨fun M _ g m n => ⟨pow_sum g m n, ?_⟩, fun S _ g p h0 hs m n => ?_, fun X g m n => ?_,
    ⟨ULift Bool, fun _ => ⟨true⟩, fun _ => ⟨false⟩, fun h => ?_⟩, fun m n => ?_,
    fun n => funext fun x => (nat n x).symm, ?_⟩
  · rw [← pow_sum, Nat.add_comm, pow_sum]
  · have h := semigroup_sum g p h0 hs
    exact ⟨h m n, by rw [← h, Nat.add_comm m n, h]⟩
  · exact ⟨iterate_sum g m n, by rw [← iterate_sum, Nat.add_comm, iterate_sum]⟩
  · exact Bool.noConfusion (congrArg ULift.down (congrFun h ⟨true⟩))
  · rw [Function.comp_apply, nat, nat, Nat.zero_add, Nat.add_comm]
  · intro N _ _ s hN add_zero add_succ
    have ind := hN.subset_induction
    refine ⟨iteration hN (id : N → N) fun f => s ∘ f, fun rep h0 hs => ?_⟩
    have st := steps ind add_zero add_succ h0 hs
    refine ⟨fun m n => ?_, fun n => funext fun x => (st n x).symm⟩
    rw [Function.comp_apply, st, st, Claim1.zero_add' ind add_zero add_succ,
      Claim1.add_comm' ind add_zero add_succ]

end Arche.Developments.SameStep.Claim4
