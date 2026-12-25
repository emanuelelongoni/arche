import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Arche.Lessons.First.W2Laws.Circuits
import Arche.Lessons.First.W2Closure.PolInv
import Arche.Developments.ReasonForEveryNo.Claim1

set_option autoImplicit false

namespace Arche.Developments.ReasonForEveryNo.Claim2
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean
open Arche.Lessons.First.W2Laws.Circuits
open Arche.Lessons.First.W2Closure.PolInv
open Arche.Developments.ReasonForEveryNo.Claim1

/-!
Certificate for the claim `m2` of `dev.alg.closure.pol-inv.a-reason-for-every-no`, stated in the section
"A reason that is always there".

A set with any given operations is an algebra `A`; the number of operations and their numbers of places
are arbitrary. `termOps A n` is the set of the operations with `n ≥ 1` places that can be composed from
the given ones and the projections: by the first part of the certificate it is the least set of
operations that contains the given ones and all projections and is closed under composing.
-/

universe s u

/-- The rows `(h(u₁), …, h(uₖ))` of all operations `h` with `n` places that can be built. -/
def rows {σ : Signature.{s}} (A : Alg.{s,u} σ) {n k : ℕ} (u : Fin k → Fin n → A) : Set (Fin k → A) :=
  {r | ∃ h ∈ termOps A n, r = fun j => h (u j)}

/-- Each given operation `c` preserves this relation: applied to the rows of `h₁, …, hₘ` it gives the
row of `c(h₁, …, hₘ)`. -/
theorem given_preserve {σ : Signature.{s}} (A : Alg.{s,u} σ) {n k : ℕ} (hn : 1 ≤ n)
    (u : Fin k → Fin n → A) (c : σ.Sym) : Preserves (A.op c) (rows A u) := by
  intro r hr
  choose h hh e using hr
  choose _ t ht using hh
  refine ⟨termOp A (.app c t), ⟨hn, _, rfl⟩, ?_⟩
  simp only [e, ht]
  rfl

/-- If `u₁, …, uₖ` are all lists of `n` elements, then an operation that preserves the relation can be
built: applied to the rows of the projections it gives its own row. -/
theorem built_of_preserves {σ : Signature.{s}} (A : Alg.{s,u} σ) {n k : ℕ} (hn : 1 ≤ n)
    {u : Fin k → Fin n → A} (hu : Function.Surjective u) {f : Op A n} (hf : Preserves f (rows A u)) :
    f ∈ termOps A n := by
  obtain ⟨h, hh, e⟩ := hf (fun i j => u j i) fun i => ⟨fun a => a i, ⟨hn, .var i, rfl⟩, rfl⟩
  have : f = h := funext fun x => by
    obtain ⟨j, rfl⟩ := hu x
    exact congrFun e j
  exact this ▸ hh

/-- The four ways to put in values. -/
def fourLists : Fin 4 → Fin 2 → Fin 2 := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]

/-- The rows of all operations with two places that are composed from minimum and maximum. -/
def fourRows : Set (Fin 4 → Fin 2) := rows lat (n := 2) fourLists

/-- The claim `m2`, with the proof of the page. -/
theorem certificate {σ : Signature.{s}} (A : Alg.{s,u} σ) :
    -- what `termOps` is
    (IsClone (termOps A) ∧ ContainsBasic A (termOps A) ∧
      ∀ C, IsClone C → ContainsBasic A C → ∀ n, termOps A n ⊆ C n) ∧
    (Finite A → Nonempty A → ∀ n, 1 ≤ n →
      -- an operation that cannot be built violates a relation with `|A|ⁿ` places
      (∀ f : Op A n, f ∉ termOps A n → ∃ ρ : Set (Fin (Nat.card A ^ n) → A),
        (∀ c, Preserves (A.op c) ρ) ∧ ¬ Preserves f ρ) ∧
      -- namely the set of the rows of all operations that can be built, for the lists of `n` elements
      -- in any order; there are `|A|ⁿ` such lists, and at least one place
      Nonempty (Fin (Nat.card A ^ n) ≃ (Fin n → A)) ∧ 1 ≤ Nat.card A ^ n ∧
      (∀ u : Fin (Nat.card A ^ n) ≃ (Fin n → A), (∀ c, Preserves (A.op c) (rows A u)) ∧
        ∀ f : Op A n, Preserves f (rows A u) ↔ f ∈ termOps A n) ∧
      -- so what preserves every relation that the given operations preserve can be built, and
      -- conversely
      ∀ f : Op A n, f ∈ termOps A n ↔
        ∀ (k : ℕ) (ρ : Set (Fin k → A)), (∀ c, Preserves (A.op c) ρ) → Preserves f ρ) ∧
    -- minimum and maximum on `{0,1}`: the operations with two places are `x`, `y`, `min`, `max`
    (minMax 2 =
        {fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1), fun a => max (a 0) (a 1)} ∧
      (minMax 2).ncard = 4 ∧
      -- their rows for `00`, `01`, `10`, `11`
      fourRows =
        {![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 0, 1], ![0, 1, 1, 1]}) := by
  refine ⟨⟨isClone_termOps A, containsBasic_termOps A, fun C => termOps_subset⟩,
    fun _ _ n hn => ?_, termOps_lat, (congrArg Set.ncard termOps_lat).trans four_card, ?_⟩
  · have e : Nonempty (Fin (Nat.card A ^ n) ≃ (Fin n → A)) :=
      ⟨(Finite.equivFinOfCardEq (by simp [Nat.card_fun])).symm⟩
    obtain ⟨u⟩ := e
    refine ⟨fun f hf => ⟨rows A u, given_preserve A hn u, fun h =>
        hf (built_of_preserves A hn u.surjective h)⟩, ⟨u⟩, Nat.pow_pos Nat.card_pos,
      fun u => ⟨given_preserve A hn u, fun f => ⟨built_of_preserves A hn u.surjective,
        composed_preserve (given_preserve A hn u) f⟩⟩,
      fun f => ⟨fun hf k ρ h => composed_preserve h f hf, fun h =>
        built_of_preserves A hn u.surjective (h _ _ (given_preserve A hn u))⟩⟩
  · have r : ∀ φ : Fin 2 → Fin 2 → Fin 2, (fun j => (fun a : Fin 2 → Fin 2 => φ (a 0) (a 1))
        (fourLists j)) =
        ![φ 0 0, φ 0 1, φ 1 0, φ 1 1] := fun φ => by
      funext j
      fin_cases j <;> rfl
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      replace hh : h ∈ four := termOps_lat ▸ hh
      rcases hh with rfl | rfl | rfl | rfl
      exacts [Or.inl (r fun x _ => x), Or.inr (Or.inl (r fun _ y => y)),
        Or.inr (Or.inr (Or.inl (r min))), Or.inr (Or.inr (Or.inr (r max)))]
    · have m : ∀ h ∈ four, h ∈ termOps lat 2 := fun h hh => termOps_lat ▸ hh
      rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, m _ (Or.inl rfl), (r fun x _ => x).symm⟩,
        ⟨_, m _ (Or.inr (Or.inl rfl)), (r fun _ y => y).symm⟩,
        ⟨_, m _ (Or.inr (Or.inr (Or.inl rfl))), (r min).symm⟩,
        ⟨_, m _ (Or.inr (Or.inr (Or.inr rfl))), (r max).symm⟩]

end Arche.Developments.ReasonForEveryNo.Claim2
