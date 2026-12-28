import Arche.Developments.SameStep.Claim1

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim4

open Arche.Lessons.First.W1Numbers.Recursion Arche.Lessons.First.W1Numbers.Laws

/-!
Certificate for the claim `m4` of `dev.set.numbers.laws.same-step`, stated in the section "Why,
then?". For a map `g` of a set to itself, `g^[n]` is `g` done `n` times, with `g^[0]` the identity
and `g^[n + 1] = g^[n] ∘ g`.

The order of the argument is that of the page. First one `g` passes any number of others, then several
pass, one at a time; both by induction, and nothing about sums is used. Then `m + n` is reached from `0`
by `m` steps and then `n` more, and so `m + n = n + m`. The commutativity of the sum is a result here
and is used in no proof.
-/

universe u

/-- In a monoid: both sides begin with `g ^ m`, since `g ^ 0 = 1` is neutral, and each step
multiplies by `g`, since brackets may be moved. -/
theorem pow_sum {M : Type u} [Monoid M] (g : M) (m n : ℕ) : g ^ (m + n) = g ^ m * g ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, mul_assoc, ← pow_succ]

/-- One `g` can pass any number of others: both sides begin with `g`, and each step adds one more `g`
at the end. -/
theorem pow_pass_one {M : Type u} [Monoid M] (g : M) (n : ℕ) : g * g ^ n = g ^ n * g := by
  induction n with
  | zero => rw [pow_zero, mul_one, one_mul]
  | succ n ih => rw [pow_succ, ← mul_assoc, ih]

/-- So several can pass too, one at a time. -/
theorem pow_exchange {M : Type u} [Monoid M] (g : M) (m n : ℕ) : g ^ m * g ^ n = g ^ n * g ^ m := by
  induction m with
  | zero => rw [pow_zero, mul_one, one_mul]
  | succ m ih => rw [pow_succ, mul_assoc, pow_pass_one, ← mul_assoc, ih, mul_assoc]

section
variable {S : Type u} [Semigroup S] (g : S) (p : ℕ → S) (h0 : p 0 = g)
  (hs : ∀ n, p (n + 1) = p n * g)
include h0 hs

/-- With brackets alone, without a neutral element, the law holds for exponents from `1` on: here
`p n` is the power with the exponent `n + 1`. -/
theorem semigroup_sum (m n : ℕ) : p (m + n + 1) = p m * p n := by
  induction n with
  | zero => rw [Nat.add_zero, hs, h0]
  | succ n ih => rw [← Nat.add_assoc, hs, ih, mul_assoc, ← hs]

/-- One `g` can pass any number of others. -/
theorem semigroup_pass_one (n : ℕ) : g * p n = p n * g := by
  induction n with
  | zero => rw [h0]
  | succ n ih => rw [hs, ← mul_assoc, ih]

/-- So several can pass too, one at a time. -/
theorem semigroup_exchange (m n : ℕ) : p m * p n = p n * p m := by
  induction m with
  | zero => rw [h0, semigroup_pass_one g p h0 hs]
  | succ m ih => rw [hs, mul_assoc, semigroup_pass_one g p h0 hs, ← mul_assoc, ih, mul_assoc]

end

/-- `g^(m + n) = g^m ∘ g^n` for the repetitions of a map. -/
theorem iterate_sum {X : Type u} (g : X → X) (m n : ℕ) : g^[m + n] = g^[m] ∘ g^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, Function.iterate_succ, ih, Function.iterate_succ]; rfl

/-- One `g` can pass any number of others: both sides begin with `g`, and each step adds one more `g`
at the end. -/
theorem pass_one {X : Type u} (g : X → X) (n : ℕ) : g ∘ g^[n] = g^[n] ∘ g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, ← Function.comp_assoc, ih]

/-- So several can pass too, one at a time. -/
theorem exchange {X : Type u} (g : X → X) (m n : ℕ) : g^[m] ∘ g^[n] = g^[n] ∘ g^[m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ, Function.comp_assoc, pass_one, ← Function.comp_assoc, ih,
      Function.comp_assoc]

/-- `n` steps from `x` lead to `x + n`. -/
theorem walk (n x : ℕ) : Nat.succ^[n] x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, ← pass_one, Function.comp_apply, ih]; rfl

/-- `n` steps from `0` lead to `n`. -/
theorem walk_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, ← pass_one, Function.comp_apply, ih]

/-- To get to `m + n`, go `m` steps from `0` and then `n` steps more. -/
theorem sum_is_walk (m n : ℕ) : m + n = (Nat.succ^[n] ∘ Nat.succ^[m]) 0 := by
  rw [Function.comp_apply, walk_zero, walk]

/-- The law for sums, since `m` steps and `n` steps can be exchanged. -/
theorem sum_comm (m n : ℕ) : m + n = n + m :=
  calc m + n = (Nat.succ^[n] ∘ Nat.succ^[m]) 0 := sum_is_walk m n
    _ = (Nat.succ^[m] ∘ Nat.succ^[n]) 0 := congrFun (exchange Nat.succ n m) 0
    _ = n + m := (sum_is_walk n m).symm

/-! ### The same on every system with the postulates -/

section
variable {N : Type u} [Zero N] {s : N → N} (ind : SubsetInduction (0 : N) s)
  {rep : N → N → N} (h0 : rep 0 = id) (hs : ∀ n, rep (s n) = s ∘ rep n)
include ind h0 hs

/-- One step can pass any number of others. -/
theorem rep_pass_one (n : N) : s ∘ rep n = rep n ∘ s :=
  ind.prop (P := fun n => s ∘ rep n = rep n ∘ s) (by rw [h0]; rfl)
    (fun n ih => by rw [hs, Function.comp_assoc, ← ih]) n

/-- So several can pass too, one at a time. -/
theorem rep_exchange (m n : N) : rep m ∘ rep n = rep n ∘ rep m :=
  ind.prop (P := fun m => rep m ∘ rep n = rep n ∘ rep m) (by rw [h0]; rfl)
    (fun m ih => by
      rw [hs, Function.comp_assoc, ih, ← Function.comp_assoc, rep_pass_one ind h0 hs,
        Function.comp_assoc]) m

/-- `n` steps from `0` lead to `n`. -/
theorem rep_zero (n : N) : rep n 0 = n :=
  ind.prop (P := fun n => rep n 0 = n) (by rw [h0]; rfl)
    (fun n ih => by rw [hs, Function.comp_apply, ih]) n

variable [Add N] (add_zero : ∀ m : N, m + 0 = m) (add_succ : ∀ m n : N, m + s n = s (m + n))
include add_zero add_succ

/-- To add `n` is to do the step `n` times. Both sides begin with `x` and go one step on each time. -/
theorem steps (n x : N) : rep n x = x + n :=
  Claim1.same ind (fun p => s p.2) (f := fun n => rep n x) (h := fun n => x + n)
    (by simp only [h0, id, add_zero]) (fun n => congrFun (hs n) x) (fun n => add_succ x n) n

/-- To get to `m + n`, go `m` steps from `0` and then `n` steps more. -/
theorem rep_sum (m n : N) : m + n = (rep n ∘ rep m) 0 := by
  rw [Function.comp_apply, rep_zero ind h0 hs, steps ind h0 hs add_zero add_succ]

/-- The law for sums, since `m` steps and `n` steps can be exchanged. -/
theorem rep_sum_comm (m n : N) : m + n = n + m :=
  calc m + n = (rep n ∘ rep m) 0 := rep_sum ind h0 hs add_zero add_succ m n
    _ = (rep m ∘ rep n) 0 := congrFun (rep_exchange ind h0 hs n m) 0
    _ = n + m := (rep_sum ind h0 hs add_zero add_succ n m).symm

end

/-- The claim `m4`. -/
theorem certificate :
    -- in every monoid; the second and the third part by induction, without the first
    (∀ (M : Type u) [Monoid M] (g : M),
      (∀ m n : ℕ, g ^ (m + n) = g ^ m * g ^ n) ∧ (∀ n : ℕ, g * g ^ n = g ^ n * g) ∧
      ∀ m n : ℕ, g ^ m * g ^ n = g ^ n * g ^ m) ∧
    -- with brackets only, for exponents from `1` on: `p n` is the power with exponent `n + 1`
    (∀ (S : Type u) [Semigroup S] (g : S) (p : ℕ → S), p 0 = g → (∀ n, p (n + 1) = p n * g) →
      (∀ m n, p (m + n + 1) = p m * p n) ∧ (∀ n, g * p n = p n * g) ∧
      ∀ m n, p m * p n = p n * p m) ∧
    -- for the maps of a set to itself
    (∀ (X : Type u) (g : X → X),
      (∀ m n : ℕ, g^[m + n] = g^[m] ∘ g^[n]) ∧ (∀ n : ℕ, g ∘ g^[n] = g^[n] ∘ g) ∧
      ∀ m n : ℕ, g^[m] ∘ g^[n] = g^[n] ∘ g^[m]) ∧
    -- two maps that cannot be exchanged
    (∃ (X : Type u) (a b : X → X), a ∘ b ≠ b ∘ a) ∧
    -- numbers are repetitions of the step: first `m` steps from `0`, then `n` more
    (∀ m n : ℕ, m + n = (Nat.succ^[n] ∘ Nat.succ^[m]) 0) ∧
    (∀ n : ℕ, (fun x => x + n) = Nat.succ^[n]) ∧
    -- so the order in a sum does not matter, nor which of the two walks comes first
    (∀ m n : ℕ, m + n = n + m) ∧
    (∀ m n : ℕ, m + n = (Nat.succ^[m] ∘ Nat.succ^[n]) 0) ∧
    -- the same on every system with the postulates, where `rep n` is the `n`-fold repetition of `s`
    ∀ (N : Type u) [Zero N] [Add N] (s : N → N), Postulates (0 : N) s →
      (∀ m : N, m + 0 = m) → (∀ m n : N, m + s n = s (m + n)) →
      (∃! rep : N → N → N, rep 0 = id ∧ ∀ n, rep (s n) = s ∘ rep n) ∧
      ∀ rep : N → N → N, rep 0 = id → (∀ n, rep (s n) = s ∘ rep n) →
        (∀ n : N, s ∘ rep n = rep n ∘ s) ∧ (∀ m n : N, rep m ∘ rep n = rep n ∘ rep m) ∧
        (∀ m n : N, m + n = (rep n ∘ rep m) 0) ∧ (∀ n : N, (fun x => x + n) = rep n) ∧
        (∀ m n : N, m + n = n + m) ∧ ∀ m n : N, m + n = (rep m ∘ rep n) 0 := by
  refine ⟨fun M _ g => ⟨pow_sum g, pow_pass_one g, pow_exchange g⟩,
    fun S _ g p h0 hs => ⟨semigroup_sum g p h0 hs, semigroup_pass_one g p h0 hs,
      semigroup_exchange g p h0 hs⟩,
    fun X g => ⟨iterate_sum g, pass_one g, exchange g⟩,
    ⟨ULift Bool, fun _ => ⟨true⟩, fun _ => ⟨false⟩, fun h => ?_⟩, sum_is_walk,
    fun n => funext fun x => (walk n x).symm, sum_comm,
    fun m n => (sum_is_walk m n).trans (congrFun (exchange Nat.succ n m) 0), ?_⟩
  · exact Bool.noConfusion (congrArg ULift.down (congrFun h ⟨true⟩))
  · intro N _ _ s hN add_zero add_succ
    have ind := hN.subset_induction
    exact ⟨iteration hN (id : N → N) fun f => s ∘ f, fun rep h0 hs =>
      ⟨rep_pass_one ind h0 hs, rep_exchange ind h0 hs, rep_sum ind h0 hs add_zero add_succ,
        fun n => funext fun x => (steps ind h0 hs add_zero add_succ n x).symm,
        rep_sum_comm ind h0 hs add_zero add_succ,
        fun m n => (rep_sum ind h0 hs add_zero add_succ m n).trans
          (congrFun (rep_exchange ind h0 hs n m) 0)⟩⟩

end Arche.Developments.SameStep.Claim4
