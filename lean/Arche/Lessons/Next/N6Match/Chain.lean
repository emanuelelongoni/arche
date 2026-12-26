import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Finite sets in an endless chain

`chain` certifies `cat.match.chain.proof`.

The chain is a sequence of types `X n` with maps `r n : X (n + 1) → X n`. The proof goes along the good
elements, as in the prose, and does not use Mathlib's theorem on inverse systems of finite sets.
-/

namespace Arche.Lessons.Next.N6Match.Chain

universe u

variable {X : ℕ → Type u} (r : ∀ n, X (n + 1) → X n)

/-- The composite map `X m → ⋯ → X n`, for `n ≤ m`. -/
def way {n m : ℕ} (h : n ≤ m) : X m → X n :=
  Nat.leRec (motive := fun m _ => X m → X n) id (fun k _ f => f ∘ r k) h

theorem way_self {n : ℕ} (y : X n) : way r le_rfl y = y := by
  unfold way
  rw [Nat.leRec_self]
  rfl

theorem way_succ {n m : ℕ} (h : n ≤ m) (y : X (m + 1)) :
    way r (h.trans m.le_succ) y = way r h (r m y) := by
  unfold way
  rw [Nat.leRec_succ _ _ h]
  rfl

/-- The way from `X k` to `X n` passes through `X m`. -/
theorem way_way {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (y : X k) :
    way r h (way r h' y) = way r (h.trans h') y := by
  induction k, h' using Nat.le_induction with
  | base => rw [way_self]
  | succ k hk ih => rw [way_succ r hk, ih, way_succ r (h.trans hk)]

/-- The last arrow of the way. -/
theorem way_one {n : ℕ} (y : X (n + 1)) : way r n.le_succ y = r n y := by
  rw [way_succ r le_rfl, way_self]

/-- `x ∈ X n` is good if for every `m ≥ n` some element of `X m` is sent to `x`. -/
def Good {n : ℕ} (x : X n) : Prop := ∀ m, ∀ h : n ≤ m, ∃ y : X m, way r h y = x

/-- If nothing in `X m` goes to `x`, then nothing in `X k` does, for `k ≥ m`. -/
theorem fails_farther {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) {x : X n}
    (hx : ∀ y : X m, way r h y ≠ x) (y : X k) : way r (h.trans h') y ≠ x := by
  rw [← way_way r h h']
  exact hx _

/-- The largest of finitely many numbers: if no element of a finite set `S ⊆ X n` is good, then there
is one `m` such that no element of `X m` goes to any element of `S`. -/
theorem common_failure {n : ℕ} {S : Set (X n)} (hS : S.Finite) (bad : ∀ x ∈ S, ¬ Good r x) :
    ∃ m, ∃ h : n ≤ m, ∀ x ∈ S, ∀ y : X m, way r h y ≠ x := by
  have each : ∀ x : X n, ∃ m, x ∈ S → ∃ h : n ≤ m, ∀ y : X m, way r h y ≠ x := by
    intro x
    by_cases hx : x ∈ S
    · have := bad x hx
      unfold Good at this
      push Not at this
      obtain ⟨m, h, hm⟩ := this
      exact ⟨m, fun _ => ⟨h, hm⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose M hM using each
  obtain ⟨B, hB⟩ := (hS.image M).bddAbove
  refine ⟨max n B, le_max_left _ _, fun x hx y => ?_⟩
  obtain ⟨h, hm⟩ := hM x hx
  exact fails_farther r h ((hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)) hm y

/-- Step 1: `X 0` has a good element. -/
theorem step1 [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] : ∃ x : X 0, Good r x := by
  by_contra none
  push Not at none
  obtain ⟨m, h, hm⟩ := common_failure r (Set.toFinite Set.univ) fun x _ => none x
  obtain ⟨y⟩ := ‹∀ n, Nonempty (X n)› m
  exact hm _ (Set.mem_univ _) y rfl

/-- Step 2: a good element is the image of a good element. -/
theorem step2 [∀ n, Finite (X n)] {n : ℕ} {x : X n} (hx : Good r x) :
    ∃ y : X (n + 1), Good r y ∧ r n y = x := by
  by_contra none
  push Not at none
  obtain ⟨m, h, hm⟩ := common_failure r (Set.toFinite (r n ⁻¹' {x}))
    fun y hy good => none y good hy
  obtain ⟨z, hz⟩ := hx m (n.le_succ.trans h)
  refine hm (way r h z) ?_ z rfl
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← way_one r, way_way, hz]

/-- Choosing one element after the other: if some elements are marked, and each marked element is the
image of a marked one, then a family of marked elements begins with any marked element of `X 0`. -/
theorem one_after_the_other (P : ∀ n, X n → Prop)
    (next : ∀ n x, P n x → ∃ y : X (n + 1), P (n + 1) y ∧ r n y = x) (x₀ : X 0) (h₀ : P 0 x₀) :
    ∃ x : ∀ n, X n, x 0 = x₀ ∧ ∀ n, r n (x (n + 1)) = x n := by
  choose f hf hr using next
  let s : ∀ n, {x : X n // P n x} := fun n =>
    Nat.rec ⟨x₀, h₀⟩ (fun n x => ⟨f n x.1 x.2, hf n x.1 x.2⟩) n
  exact ⟨fun n => (s n).1, rfl, fun n => hr n (s n).1 (s n).2⟩

/-- `cat.match.chain.proof`: for nonempty sets in an endless chain, (a) if all sets are finite there is a
matching family, and (b) if all maps are surjective, one begins with any given element of `X 0`. -/
theorem chain (X : ℕ → Type u) [∀ n, Nonempty (X n)] (r : ∀ n, X (n + 1) → X n) :
    ((∀ n, Finite (X n)) → ∃ x : ∀ n, X n, ∀ n, r n (x (n + 1)) = x n) ∧
    ((∀ n, Function.Surjective (r n)) →
      ∀ x₀ : X 0, ∃ x : ∀ n, X n, x 0 = x₀ ∧ ∀ n, r n (x (n + 1)) = x n) := by
  constructor
  · -- Step 3.
    intro _
    obtain ⟨x₀, h₀⟩ := step1 r
    obtain ⟨x, _, hx⟩ := one_after_the_other r (fun _ x => Good r x) (fun _ _ h => step2 r h) x₀ h₀
    exact ⟨x, hx⟩
  · -- Step 4.
    intro surj x₀
    exact one_after_the_other r (fun _ _ => True)
      (fun n x _ => (surj n x).imp fun _ h => ⟨trivial, h⟩) x₀ trivial

end Arche.Lessons.Next.N6Match.Chain
