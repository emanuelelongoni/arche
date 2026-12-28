import Arche.Lessons.Next.N13Procedures.Reduction
import Arche.Lessons.Next.N13Procedures.Exceptions

/-! Reductions to and from the set `K`: the wrong direction, the right direction, and the
comparison of `K` with its complement. -/
namespace Arche.Lessons.Next.N13Procedures.WrongWay
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Reducible Together Reduction

/-- A number `e₀` of the partial function that is defined nowhere. It is not in `K`. -/
theorem outside : ∃ e₀, (∀ y, φ e₀ y = Part.none) ∧ e₀ ∉ {e | K e} := by
  obtain ⟨e₀, h⟩ := indexOfPart Partrec.none
  exact ⟨e₀, congrFun h, fun hk : (φ e₀ e₀).Dom => by rw [h] at hk; exact hk⟩

/-- A number `e₁` of a constant function. It is in `K`. -/
theorem inside : ∃ e₁, e₁ ∈ {e | K e} := by
  obtain ⟨e₁, h⟩ := indexOfPart (Computable.const (α := ℕ) 0).partrec
  exact ⟨e₁, show (φ e₁ e₁).Dom by rw [h]; trivial⟩

/-- A constant function reduces the empty set to every set that misses a number. -/
theorem empty_reducible {R : Set ℕ} {q : ℕ} (hq : q ∉ R) : ReducibleBy (fun _ => q) ∅ R :=
  ⟨Computable.const q, fun x => iff_of_false (Set.notMem_empty x) hq⟩

/-- The translation with two values: `x ∈ S` goes to `r ∈ R`, and `x ∉ S` goes to `q ∉ R`. -/
theorem two_values {S R : Set ℕ} (hS : DecSet S) {r q : ℕ} (hr : r ∈ R) (hq : q ∉ R) :
    Reducible S R := by
  classical
  refine ⟨fun x => if x ∈ S then r else q, ComputablePred.ite (Computable.const r)
    (Computable.const q) (show ComputablePred (· ∈ S) from hS), fun x => ?_⟩
  by_cases hx : x ∈ S
  · simp [hx, hr]
  · simp [hx, hq]

/-- logic.procedures.false-wrong-way.witness. The empty set is reducible to `K` by a constant
function, it is decidable, and `K` is not; so the claim is false. Every decidable set is reducible
to `K`. In the other direction the conclusion is true, and an undecidable set `S` that is reducible
to `R` shows that `R` is not decidable. -/
theorem wrong_way :
    (∃ e₀, (∀ y, φ e₀ y = Part.none) ∧ e₀ ∉ {e | K e} ∧
      ReducibleBy (fun _ => e₀) ∅ {e | K e}) ∧
    DecSet ∅ ∧ ¬ DecSet {e | K e} ∧
    (¬ ∀ S R : Set ℕ, Reducible S R → DecSet S → DecSet R) ∧
    (∀ S : Set ℕ, DecSet S → Reducible S {e | K e}) ∧
    (∀ S R : Set ℕ, Reducible S R → DecSet R → DecSet S) ∧
    ∀ S R : Set ℕ, Reducible S R → ¬ DecSet S → ¬ DecSet R := by
  obtain ⟨e₀, none, h₀⟩ := outside
  obtain ⟨e₁, h₁⟩ := inside
  have back (S R : Set ℕ) : Reducible S R → DecSet R → DecSet S := fun ⟨h, H⟩ =>
    (reduction.1 S R h H).1
  exact ⟨⟨e₀, none, h₀, empty_reducible h₀⟩, Exceptions.decSet_empty, diagonal,
    fun claim => diagonal (claim _ _ ⟨_, empty_reducible h₀⟩ Exceptions.decSet_empty),
    fun S hS => two_values hS h₁ h₀, back, fun S R h => mt (back S R h)⟩

/-- logic.procedures.eg-stops-somewhere. There is one total computable `s` such that `φ (s x) y` is
`φ x x` for all `y`. The function `φ (s x)` is defined everywhere if `x ∈ K`, and nowhere if
`x ∉ K`. The three equivalences follow, `s` reduces `K` to the three sets, and none of the three is
decidable. -/
theorem stops_somewhere :
    (∃ s : ℕ → ℕ, Computable s ∧ (∀ x y, φ (s x) y = φ x x) ∧
      (∀ x, K x → ∀ y, (φ (s x) y).Dom) ∧ (∀ x, ¬ K x → ∀ y, ¬ (φ (s x) y).Dom) ∧
      (∀ x, (K x ↔ (φ (s x) 0).Dom) ∧ (K x ↔ ∃ y, (φ (s x) y).Dom) ∧
        (K x ↔ ∀ y, (φ (s x) y).Dom)) ∧
      ReducibleBy s {e | K e} {e | (φ e 0).Dom} ∧
      ReducibleBy s {e | K e} {e | ∃ y, (φ e y).Dom} ∧
      ReducibleBy s {e | K e} {e | ∀ y, (φ e y).Dom}) ∧
    ¬ DecSet {e | (φ e 0).Dom} ∧ ¬ DecSet {e | ∃ y, (φ e y).Dom} ∧
    ¬ DecSet {e | ∀ y, (φ e y).Dom} := by
  obtain ⟨s, hs, H⟩ := Programs.ignoring
  have all : ∀ x, K x → ∀ y, (φ (s x) y).Dom := fun x hx y => by rw [H]; exact hx
  have no : ∀ x, ¬ K x → ∀ y, ¬ (φ (s x) y).Dom := fun x hx y => by rw [H]; exact hx
  have zero : ∀ x, K x ↔ (φ (s x) 0).Dom := fun x =>
    ⟨fun hx => all x hx 0, fun h => by_contra fun hx => no x hx 0 h⟩
  have some : ∀ x, K x ↔ ∃ y, (φ (s x) y).Dom := fun x =>
    ⟨fun hx => ⟨0, all x hx 0⟩, fun ⟨y, h⟩ => by_contra fun hx => no x hx y h⟩
  have total : ∀ x, K x ↔ ∀ y, (φ (s x) y).Dom := fun x =>
    ⟨all x, fun h => by_contra fun hx => no x hx 0 (h 0)⟩
  have byZero : ReducibleBy s {e | K e} {e | (φ e 0).Dom} := ⟨hs, zero⟩
  have bySome : ReducibleBy s {e | K e} {e | ∃ y, (φ e y).Dom} := ⟨hs, some⟩
  have byTotal : ReducibleBy s {e | K e} {e | ∀ y, (φ e y).Dom} := ⟨hs, total⟩
  exact ⟨⟨s, hs, H, all, no, fun x => ⟨zero x, some x, total x⟩, byZero, bySome, byTotal⟩,
    fun d => diagonal (decidable byZero d), fun d => diagonal (decidable bySome d),
    fun d => diagonal (decidable byTotal d)⟩

/-- Step 1 of x.logic.procedures.not-itself.solution. A reduction of `K` to its complement would
be one of the complement to `K`. -/
theorem not_itself :
    ¬ Reducible {e | K e} {e | K e}ᶜ ∧ ¬ Reducible {e | K e}ᶜ {e | K e} := by
  have second : ¬ Reducible {e | K e}ᶜ {e | K e} := fun h => haltListed.2 (of_K h)
  refine ⟨fun ⟨h, H⟩ => second ⟨h, ?_⟩, second⟩
  have := complements H
  rwa [compl_compl] at this

/-- Step 2, the case `R = ∅`: only the empty set is reducible to it. -/
theorem to_empty {S : Set ℕ} : Reducible S ∅ → S = ∅ := fun ⟨_, H⟩ =>
  Set.eq_empty_iff_forall_notMem.mpr fun x hx => (H.2 x).mp hx

/-- Step 2, the case `R = ℕ`: only `ℕ` is reducible to it. -/
theorem to_univ {S : Set ℕ} : Reducible S Set.univ → S = Set.univ := fun ⟨_, H⟩ =>
  Set.eq_univ_of_forall fun x => (H.2 x).mpr trivial

/-- x.logic.procedures.not-itself.solution. (a) Neither `K` nor its complement is reducible to the
other. (b) A decidable set that is neither empty nor `ℕ` is reducible exactly to the sets that are
neither empty nor `ℕ`; the empty set is reducible to all `R ≠ ℕ` and to no other set, and `ℕ` to all
`R ≠ ∅` and to no other set. -/
theorem solution :
    (¬ Reducible {e | K e} {e | K e}ᶜ ∧ ¬ Reducible {e | K e}ᶜ {e | K e}) ∧
    (∀ S : Set ℕ, DecSet S → S ≠ ∅ → S ≠ Set.univ →
      ∀ R : Set ℕ, Reducible S R ↔ R ≠ ∅ ∧ R ≠ Set.univ) ∧
    (∀ R : Set ℕ, Reducible ∅ R ↔ R ≠ Set.univ) ∧
    ∀ R : Set ℕ, Reducible Set.univ R ↔ R ≠ ∅ := by
  refine ⟨not_itself, fun S hS h0 h1 R => ⟨fun h => ⟨?_, ?_⟩, fun ⟨hR, hR'⟩ => ?_⟩,
    fun R => ⟨?_, fun hR => ?_⟩, fun R => ⟨?_, fun hR => ?_⟩⟩
  · rintro rfl; exact h0 (to_empty h)
  · rintro rfl; exact h1 (to_univ h)
  · obtain ⟨r, hr⟩ := Set.ne_empty_iff_nonempty.mp hR
    obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem R).mp hR'
    exact two_values hS hr hq
  · rintro h rfl; exact Set.empty_ne_univ (to_univ h)
  · obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem R).mp hR
    exact ⟨_, empty_reducible hq⟩
  · rintro h rfl; exact Set.empty_ne_univ (to_empty h).symm
  · obtain ⟨r, hr⟩ := Set.ne_empty_iff_nonempty.mp hR
    exact ⟨fun _ => r, Computable.const r, fun x => iff_of_true (Set.mem_univ x) hr⟩

end Arche.Lessons.Next.N13Procedures.WrongWay
