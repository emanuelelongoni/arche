import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Choices from small sets

What the certificates about small sets share: the principle "every family of sets with `n` elements
has a choice function", the choices of one element from every subset with `k` elements, how a
bijection carries them, and fair rules.

The logic of Lean contains the axiom of choice, so a proof in Lean cannot show that a statement needs
no choice. A principle of choice is therefore written down as a proposition about all families of one
universe, and it stands as a hypothesis where the prose assumes it.
-/

namespace Arche.Lessons.Next.N8Choice.SmallSets

universe u v w

/-- Every family of sets with `n` elements has a choice function. (Used for `n ≥ 1` only.) -/
def Choose (n : ℕ) : Prop :=
  ∀ (I : Type u) (X : I → Type u), (∀ i, Nat.card (X i) = n) → Nonempty (∀ i, X i)

/-- One element is chosen from every subset of `S` with `k` elements. For `k = 2` this is a vote. -/
abbrev Choices (k : ℕ) (S : Type u) : Type u :=
  ∀ P : {P : Finset S // P.card = k}, {x : S // x ∈ P.1}

variable {k n : ℕ} {S : Type u} {T : Type v} {R : Type w}

/-- The image of a subset with `k` elements under a bijection. -/
def image (g : S ≃ T) (P : {P : Finset S // P.card = k}) : {P : Finset T // P.card = k} :=
  ⟨P.1.map g.toEmbedding, by rw [Finset.card_map, P.2]⟩

/-- The bijection `g` carries the choices `c` to the choices `d`: if `x` is chosen from `P`, then
`g x` is chosen from `g(P)`. -/
def Carries (g : S ≃ T) (c : Choices k S) (d : Choices k T) : Prop :=
  ∀ P, (d (image g P)).1 = g (c P).1

lemma mem_image {g : S ≃ T} {P : {P : Finset S // P.card = k}} {x : S} :
    g x ∈ (image g P).1 ↔ x ∈ P.1 := by
  simp [image]

lemma image_trans (g : S ≃ T) (h : T ≃ R) (P : {P : Finset S // P.card = k}) :
    image (g.trans h) P = image h (image g P) := by
  apply Subtype.ext
  simp [image, Finset.map_map]

lemma image_symm (g : S ≃ T) (Q : {P : Finset T // P.card = k}) :
    image g (image g.symm Q) = Q := by
  apply Subtype.ext
  ext x
  simp [image]

lemma Carries.trans {g : S ≃ T} {h : T ≃ R} {c : Choices k S} {d : Choices k T} {e : Choices k R}
    (hg : Carries g c d) (hh : Carries h d e) : Carries (g.trans h) c e := by
  intro P
  rw [image_trans, hh, hg]
  rfl

lemma Carries.symm {g : S ≃ T} {c : Choices k S} {d : Choices k T} (hg : Carries g c d) :
    Carries g.symm d c := by
  intro Q
  apply g.injective
  rw [← hg, image_symm, Equiv.apply_symm_apply]

lemma Carries.refl (c : Choices k S) : Carries (Equiv.refl S) c c := by
  intro P
  have : image (Equiv.refl S) P = P := Subtype.ext (by ext; simp [image])
  rw [this]
  rfl

/-- Every bijection carries given choices to some choices on the other set. -/
lemma exists_carried (g : S ≃ T) (c : Choices k S) : ∃ d : Choices k T, Carries g c d := by
  let d : Choices k T := fun Q => ⟨g (c (image g.symm Q)).1, by
    have h := (mem_image (g := g)).mpr (c (image g.symm Q)).2
    rwa [image_symm] at h⟩
  refine ⟨d, fun P => ?_⟩
  have : image g.symm (image g P) = P := by
    simpa using image_symm g.symm P
  change g (c (image g.symm (image g P))).1 = _
  rw [this]

/-- If one can choose from all sets with `k` elements, then for a family of sets one can choose at
once from all subsets with `k` elements of all members. The indices are the pairs `(i, P)`. -/
lemma choices_of_family (h : Choose.{u} k) {I : Type u} (X : I → Type u) :
    Nonempty (∀ i, Choices k (X i)) := by
  obtain ⟨c⟩ := h (Σ i, {P : Finset (X i) // P.card = k}) (fun p => {x : X p.1 // x ∈ p.2.1})
    (fun p => by rw [Nat.card_eq_fintype_card, Fintype.card_coe, p.2.2])
  exact ⟨fun i P => c ⟨i, P⟩⟩

/-- A fair rule for `n` elements that starts from choices from all subsets with `k` elements. It names
an element of the set, and if a bijection carries the choices to others, it carries the winner to the
winner. -/
def HasFairRule (k n : ℕ) : Prop :=
  ∃ win : ∀ S : Type u, Nat.card S = n → Choices k S → S,
    ∀ (S T : Type u) (hS : Nat.card S = n) (hT : Nat.card T = n) (g : S ≃ T)
      (c : Choices k S) (d : Choices k T), Carries g c d → win T hT d = g (win S hS c)

/-- A description that fits exactly one element and is respected by bijections is a fair rule. -/
lemma fairRule_of_description (W : ∀ S : Type u, Choices k S → S → Prop)
    (one : ∀ S : Type u, Nat.card S = n → ∀ c, ∃! x, W S c x)
    (inv : ∀ (S T : Type u) (g : S ≃ T) (c : Choices k S) (d : Choices k T), Carries g c d →
      ∀ x, W S c x → W T d (g x)) : HasFairRule.{u} k n :=
  ⟨fun S hS c => (one S hS c).choose, fun S T hS hT g c d h =>
    ((one T hT d).choose_spec.2 _ (inv S T g c d h _ (one S hS c).choose_spec.1)).symm⟩

/-- The obstacle. If choices on a set with `n` elements are carried to themselves by some bijections
without a common fixed element, there is no fair rule: each of them would leave the winner in place. -/
lemma no_fairRule {S : Type} (hS : Nat.card S = n) (c : Choices k S) (B : Set (S ≃ S))
    (hB : ∀ g ∈ B, Carries g c c) (none : ∀ x, ∃ g ∈ B, g x ≠ x) : ¬ HasFairRule.{u} k n := by
  rintro ⟨win, fair⟩
  -- a copy of `S` in the universe of the rule
  let e : S ≃ ULift.{u} S := Equiv.ulift.symm
  obtain ⟨d, hd⟩ := exists_carried e c
  have hT : Nat.card (ULift.{u} S) = n := by rw [← hS, Nat.card_congr e]
  obtain ⟨g, hg, move⟩ := none (e.symm (win _ hT d))
  have h := fair _ _ hT hT ((e.symm.trans g).trans e) d d ((hd.symm.trans (hB g hg)).trans hd)
  apply move
  apply e.injective
  rw [e.apply_symm_apply]
  exact h.symm

end Arche.Lessons.Next.N8Choice.SmallSets
