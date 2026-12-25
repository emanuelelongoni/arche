import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace Arche.Developments.ThereAndBack.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.iso.concrete.there-and-back`, the answer to "Which relations
can be undone?". A relation from `A` to `B` is a set of pairs `(a, b)`.
-/

variable {A B C D : Type*}

/-- `S ∘ R`: the pairs `(a, c)` for which some `b` has `(a, b)` in `R` and `(b, c)` in `S`. -/
def after (S : Set (B × C)) (R : Set (A × B)) : Set (A × C) :=
  {p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}

/-- The identity of `A`: the pairs `(a, a)`. -/
def one (A : Type*) : Set (A × A) := {p | p.1 = p.2}

/-- The graph of a map: the pairs `(a, h(a))`. -/
def graph (h : A → B) : Set (A × B) := {p | h p.1 = p.2}

/-- Sets and relations form a category: the two laws of the identities, and brackets do not matter. -/
theorem laws (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)) :
    after R (one A) = R ∧ after (one B) R = R ∧ after T (after S R) = after (after T S) R := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    exact ⟨fun ⟨_, h, k⟩ => by cases h; exact k, fun h => ⟨a, rfl, h⟩⟩
  · ext ⟨a, b⟩
    exact ⟨fun ⟨_, h, k⟩ => by cases k; exact h, fun h => ⟨b, h, rfl⟩⟩
  · ext ⟨a, d⟩
    exact ⟨fun ⟨c, ⟨b, h, k⟩, l⟩ => ⟨b, h, c, k, l⟩, fun ⟨b, h, c, k, l⟩ => ⟨c, ⟨b, h, k⟩, l⟩⟩

/-- If `S ∘ R` and `R ∘ S` are identities, `R` joins each `a` to exactly one `b`, and `(b, a)` is
in `S` for this `b`. -/
theorem is_map {R : Set (A × B)} {S : Set (B × A)} (h1 : after S R = one A) (h2 : after R S = one B)
    (a : A) : ∃ b, (a, b) ∈ R ∧ (b, a) ∈ S ∧ ∀ b', (a, b') ∈ R → b' = b := by
  obtain ⟨b, hb, hs⟩ : (a, a) ∈ after S R := h1 ▸ (rfl : (a, a).1 = (a, a).2)
  refine ⟨b, hb, hs, fun b' hb' => ?_⟩
  have : (b, b') ∈ after R S := ⟨a, hs, hb'⟩
  rw [h2] at this
  exact (this : b = b').symm

/-- The claim `m5`. -/
theorem certificate :
    -- sets and relations form a category
    (∀ (A B C D : Type*) (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)),
      after R (one A) = R ∧ after (one B) R = R ∧ after T (after S R) = after (after T S) R) ∧
    -- relations that undo each other come from a bijection
    (∀ (A B : Type*) (R : Set (A × B)) (S : Set (B × A)), after S R = one A → after R S = one B →
      ∃ h : A → B, Function.Bijective h ∧ (∀ a b, (a, b) ∈ R ↔ h a = b) ∧
        ∀ a b, (b, a) ∈ S ↔ h a = b) ∧
    -- the graph of a bijection can be undone
    (∀ (A B : Type*) (h : A → B), Function.Bijective h →
      ∃ S : Set (B × A), after S (graph h) = one A ∧ after (graph h) S = one B) := by
  refine ⟨fun _ _ _ _ => laws, fun A B R S h1 h2 => ?_, fun A B h hh => ?_⟩
  · choose h hR hS only using is_map h1 h2
    choose k kS kR konly using is_map h2 h1
    have r : ∀ a b, (a, b) ∈ R ↔ h a = b := fun a b =>
      ⟨fun x => (only a b x).symm, fun x => x ▸ hR a⟩
    have s : ∀ a b, (b, a) ∈ S ↔ h a = b := fun a b =>
      ⟨fun x => by rw [konly b a x]; exact (r _ _).1 (kR b), fun x => x ▸ hS a⟩
    refine ⟨h, Function.bijective_iff_has_inverse.2 ⟨k, fun a => ?_, fun b => ?_⟩, r, s⟩
    · exact (konly (h a) a (hS a)).symm
    · exact (r _ _).1 (kR b)
  · refine ⟨{p | h p.2 = p.1}, ?_, ?_⟩
    · ext ⟨a, a'⟩
      exact ⟨fun ⟨b, x, y⟩ => hh.1 (x.trans y.symm), fun x => ⟨h a, rfl, congrArg h x.symm⟩⟩
    · ext ⟨b, b'⟩
      refine ⟨fun ⟨a, x, y⟩ => x.symm.trans y, fun x => ?_⟩
      obtain ⟨a, ha⟩ := hh.2 b
      exact ⟨a, ha, ha.trans x⟩

end Arche.Developments.ThereAndBack.Claim5
