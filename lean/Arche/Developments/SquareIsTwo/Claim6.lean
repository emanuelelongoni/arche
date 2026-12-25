import Arche.Lessons.First.W1Sentences.Syntax
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.SquareIsTwo.Claim6

open Arche.Lessons.First.W1Sentences.Syntax Function

/-!
Certificate for the claim `m6` of `dev.logic.sentences.truth.square-is-two`, stated in the problem
"Sentences that can count".

The variables `x`, `y`, `z` are the variables number `0`, `1`, `2`.
-/

/-- The only symbol: `f`, with one place. -/
inductive MapFn : ℕ → Type
  | f : MapFn 1

/-- The language with one function symbol `f` with one place. -/
def mapLang : Language.{0, 0} := ⟨MapFn, fun _ => Empty⟩

/-- The term `f(t)`. -/
def ap (t : Term mapLang) : Term mapLang := .app (k := 1) MapFn.f ![t]

/-- The structure on `M` in which `f` means the map `g`. -/
def mapWorld {M : Type} (g : M → M) : Str mapLang M where
  fn := fun s v => match s with
    | .f => g (v 0)
  rel := fun r => nomatch r

/-- `∀ x, (f(f(x)) = x ∧ ¬ f(x) = x)`. -/
def pairs : Formula mapLang :=
  .all 0 (.and (.eq (ap (ap (.var 0))) (.var 0)) (Formula.eq (ap (.var 0)) (.var 0)).not)

/-- `∀ x, (f(f(f(x))) = x ∧ ¬ f(x) = x)`. -/
def circles : Formula mapLang :=
  .all 0 (.and (.eq (ap (ap (ap (.var 0)))) (.var 0)) (Formula.eq (ap (.var 0)) (.var 0)).not)

/-- `∀ x ∀ y, (f(x) = f(y) → x = y)  ∧  ∃ z ∀ x, ¬ f(x) = z`. -/
def endless : Formula mapLang :=
  .and (.all 0 (.all 1 (.imp (.eq (ap (.var 0)) (ap (.var 1))) (.eq (.var 0) (.var 1)))))
    (.ex 2 (.all 0 (Formula.eq (ap (.var 0)) (.var 2)).not))

/-- Every structure for this language is given by a map. -/
theorem eq_mapWorld {M : Type} (S : Str mapLang M) : ∃ g : M → M, S = mapWorld g := by
  refine ⟨fun m => S.fn (k := 1) MapFn.f fun _ => m, ?_⟩
  obtain ⟨fn, rel⟩ := S
  simp only [mapWorld, Str.mk.injEq]
  constructor
  · funext k s v
    cases s
    exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0])
  · funext k r
    exact nomatch r

/-- For a prime `p`: a finite set has a map without fixed points whose `p`-th power is the identity
exactly if `p` divides the number of its elements. -/
theorem exists_iff_dvd (p : ℕ) [Fact p.Prime] (M : Type) [Finite M] :
    (∃ f : M → M, ∀ x, f^[p] x = x ∧ f x ≠ x) ↔ p ∣ Nat.card M := by
  classical
  have := Fintype.ofFinite M
  constructor
  · rintro ⟨f, h⟩
    have h1 : f^[p ^ 1] = id := funext fun x => by rw [pow_one]; exact (h x).1
    have h2 := Equiv.Perm.card_fixedPoints_modEq h1
    have h3 : IsEmpty (fixedPoints f) := ⟨fun x => (h x.1).2 x.2⟩
    rw [Fintype.card_eq_zero_iff.2 h3] at h2
    rw [Nat.card_eq_fintype_card]
    exact (Nat.modEq_zero_iff_dvd).1 h2
  · rintro ⟨m, hm⟩
    -- divide the set into `m` circles of `p` elements
    have hc : Nat.card M = Nat.card (Fin m × ZMod p) := by
      rw [hm, Nat.card_prod, Nat.card_fin, Nat.card_zmod, mul_comm]
    obtain ⟨E⟩ := (Finite.card_eq (α := M) (β := Fin m × ZMod p)).1 hc
    let s : Fin m × ZMod p → Fin m × ZMod p := fun q => (q.1, q.2 + 1)
    have hs : ∀ (n : ℕ) (q : Fin m × ZMod p), s^[n] q = (q.1, q.2 + n) := by
      intro n
      induction n with
      | zero => intro q; simp
      | succ n ih => intro q; rw [iterate_succ_apply', ih]; simp [s, add_assoc]
    have hconj : Semiconj E.symm s (E.symm ∘ s ∘ E) := fun q => by simp
    refine ⟨E.symm ∘ s ∘ E, fun x => ⟨?_, fun h => ?_⟩⟩
    · have h1 := (hconj.iterate_right p) (E x)
      rw [hs, E.symm_apply_apply] at h1
      rw [← h1]
      simp
    · have h1 : s (E x) = E x := by simpa [Equiv.symm_apply_eq] using h
      have h2 : (E x).2 + 1 = (E x).2 := congrArg Prod.snd h1
      exact one_ne_zero (add_eq_left.1 h2)

/-- The claim `m6`. -/
theorem certificate :
    -- finite non-empty sets and maps on them
    (∀ (M : Type) [Finite M] [Nonempty M],
      ((∃ f : M → M, ∀ x, f (f x) = x ∧ f x ≠ x) ↔ Even (Nat.card M)) ∧
      ((∃ f : M → M, ∀ x, f (f (f x)) = x ∧ f x ≠ x) ↔ 3 ∣ Nat.card M) ∧
      ¬ ∃ f : M → M, Injective f ∧ ∃ z, ∀ x, f x ≠ z) ∧
    -- the map `n ↦ n + 1` on the natural numbers is injective and misses an element
    (Injective (fun n : ℕ => n + 1) ∧ ∃ z : ℕ, ∀ n : ℕ, n + 1 ≠ z) ∧
    -- the same with formulas: they are sentences
    (pairs.free = ∅ ∧ circles.free = ∅ ∧ endless.free = ∅) ∧
    -- for `n ≥ 1` the first has a model with `n` elements exactly if `n` is even, the second exactly
    -- if `n` is divisible by `3`
    (∀ n : ℕ, 1 ≤ n →
      ((∃ (M : Type) (S : Str mapLang M), Nat.card M = n ∧ ∀ a, pairs.Holds S a) ↔ Even n) ∧
      ((∃ (M : Type) (S : Str mapLang M), Nat.card M = n ∧ ∀ a, circles.Holds S a) ↔ 3 ∣ n)) ∧
    -- the third is true in `ℕ` with `n + 1`, and false in every structure on a finite set
    (∀ a, endless.Holds (mapWorld fun n : ℕ => n + 1) a) ∧
    (∀ (M : Type) [Finite M] [Nonempty M] (S : Str mapLang M) (a : ℕ → M), ¬ endless.Holds S a) ∧
    -- in the solution: if `f(f(f(x))) = x` and `f(x) ≠ x` for all `x`, then `x`, `f(x)`, `f(f(x))`
    -- are three different elements
    ∀ (M : Type) (f : M → M), (∀ x, f (f (f x)) = x ∧ f x ≠ x) →
      ∀ x, f x ≠ x ∧ f (f x) ≠ f x ∧ f (f x) ≠ x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : ∀ (M : Type) [Finite M],
      (∃ f : M → M, ∀ x, f (f x) = x ∧ f x ≠ x) ↔ Even (Nat.card M) := fun M _ =>
    (exists_iff_dvd 2 M).trans even_iff_two_dvd.symm
  have h3 : ∀ (M : Type) [Finite M],
      (∃ f : M → M, ∀ x, f (f (f x)) = x ∧ f x ≠ x) ↔ 3 ∣ Nat.card M := fun M _ =>
    exists_iff_dvd 3 M
  have hfin : ∀ (M : Type) [Finite M], ¬ ∃ f : M → M, Injective f ∧ ∃ z, ∀ x, f x ≠ z := by
    rintro M _ ⟨f, hf, z, hz⟩
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf z
    exact hz x hx
  have hN : Injective (fun n : ℕ => n + 1) ∧ ∃ z : ℕ, ∀ n : ℕ, n + 1 ≠ z :=
    ⟨fun _ _ h => Nat.succ_injective h, 0, Nat.succ_ne_zero⟩
  refine ⟨fun M _ _ => ⟨h2 M, h3 M, hfin M⟩, hN, ?_, fun n hn => ⟨?_, ?_⟩, fun _ => hN, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
      simp [pairs, circles, endless, ap, Formula.free, Formula.not, Term.vars]
  · constructor
    · rintro ⟨M, S, rfl, h⟩
      have := (Nat.card_pos_iff.1 hn).2
      obtain ⟨⟨m⟩, -⟩ := Nat.card_pos_iff.1 hn
      obtain ⟨g, rfl⟩ := eq_mapWorld S
      exact (h2 M).1 ⟨g, h fun _ => m⟩
    · intro h
      obtain ⟨g, hg⟩ := (h2 (Fin n)).2 (by rwa [Nat.card_fin])
      exact ⟨Fin n, mapWorld g, Nat.card_fin n, fun _ => hg⟩
  · constructor
    · rintro ⟨M, S, rfl, h⟩
      have := (Nat.card_pos_iff.1 hn).2
      obtain ⟨⟨m⟩, -⟩ := Nat.card_pos_iff.1 hn
      obtain ⟨g, rfl⟩ := eq_mapWorld S
      exact (h3 M).1 ⟨g, h fun _ => m⟩
    · intro h
      obtain ⟨g, hg⟩ := (h3 (Fin n)).2 (by rwa [Nat.card_fin])
      exact ⟨Fin n, mapWorld g, Nat.card_fin n, fun _ => hg⟩
  · intro M _ _ S a h
    obtain ⟨g, rfl⟩ := eq_mapWorld S
    exact hfin M ⟨g, h⟩
  · intro M f h x
    refine ⟨(h x).2, (h (f x)).2, fun e => (h x).2 ?_⟩
    have h1 := (h x).1
    rwa [e] at h1

end Arche.Developments.SquareIsTwo.Claim6
