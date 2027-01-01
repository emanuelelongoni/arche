import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingColourings1.Pairs

/-- Count a representative of every orbit and a second element of each
two-element orbit. Both kinds of orbit are unordered sets. -/
theorem count {X : Type*} [Finite X] (f : X → X) (hf : Function.Involutive f) :
    Nat.card X - Nat.card (Set.range (fun x : X => ({x, f x} : Set X))) =
      Nat.card (Set.range (fun x : {x : X // f x ≠ x} => ({x.val, f x.val} : Set X))) ∧
    (Nat.card X = Nat.card (Set.range (fun x : X => ({x, f x} : Set X))) ↔
      ∀ x, f x = x) := by
  classical
  let pair (x : X) := ({x, f x} : Set X)
  let A := Set.range pair
  let B := Set.range fun x : {x : X // f x ≠ x} => pair x.val
  change Nat.card X - Nat.card A = Nat.card B ∧ (Nat.card X = Nat.card A ↔ ∀ x, f x = x)
  let incl : B → A := fun b => ⟨b.val, by
    obtain ⟨x, e⟩ := b.property
    exact ⟨x.val, e⟩⟩
  let pick (a : A) := Classical.choose a.property
  have spec (a : A) : pair (pick a) = a.val := Classical.choose_spec a.property
  have flip (x : X) : pair (f x) = pair x := by
    ext y
    simp [pair, hf x, or_comm]
  have second (b : B) : pair (f (pick (incl b))) = b.val := (flip _).trans (spec (incl b))
  have distinct (b : B) : f (pick (incl b)) ≠ pick (incl b) := by
    intro h
    obtain ⟨x, hx⟩ := b.property
    have e : pair x.val = pair (pick (incl b)) := hx.trans (spec (incl b)).symm
    have mem : x.val ∈ pair (pick (incl b)) := e ▸ Set.mem_insert _ _
    have eq : x.val = pick (incl b) := by simpa [pair, h] using mem
    exact x.property (by rw [eq, h])
  let g : A ⊕ B → X := Sum.elim pick (fun b => f (pick (incl b)))
  have diff (a : A) (b : B) : pick a ≠ f (pick (incl b)) := by
    intro h
    have e : a = incl b := Subtype.ext ((spec a).symm.trans
      ((congrArg pair h).trans (second b)))
    subst a
    exact distinct b h.symm
  have bij : Function.Bijective g := by
    constructor
    · rintro (a | b) (c | d) h
      · exact congrArg Sum.inl (Subtype.ext ((spec a).symm.trans
          ((congrArg pair h).trans (spec c))))
      · exact (diff a d h).elim
      · exact (diff c b h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext ((second b).symm.trans
          ((congrArg pair h).trans (second d))))
    · intro x
      let a : A := ⟨pair x, x, rfl⟩
      have mem : x ∈ pair (pick a) := by rw [spec]; exact Set.mem_insert _ _
      rcases (show x = pick a ∨ x = f (pick a) from mem) with h | h
      · exact ⟨Sum.inl a, h.symm⟩
      by_cases he : f (pick a) = pick a
      · exact ⟨Sum.inl a, (h.trans he).symm⟩
      let b : B := ⟨a.val, ⟨pick a, he⟩, spec a⟩
      exact ⟨Sum.inr b, h.symm⟩
  have card := Nat.card_congr (Equiv.ofBijective g bij)
  rw [Nat.card_sum] at card
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq x
    by_contra ne
    have : Nonempty B := ⟨⟨pair x, ⟨x, ne⟩, rfl⟩⟩
    have pos : 0 < Nat.card B := Nat.card_pos
    omega
  · intro fixed
    have : IsEmpty B := ⟨fun b => distinct b (fixed _)⟩
    simpa using card.symm

end Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingColourings1.Pairs
