import Arche.Lessons.First.W4Topology.GluedCircle
import Arche.Lessons.First.W4Topology.Quotients

set_option autoImplicit false

namespace Arche.Developments.TwoClimbers.Claim4

/-!
Certificate for the claim `m4` of `dev.top.limits.pushout.factor.two-climbers`, stated in the section
"Gluing along a map".

`X ⊕ Y` is the disjoint union, `Sum.inl` and `Sum.inr` put `X` and `Y` into it, and
`Quotient.mk s` sends each point to its class. A quotient carries the topology in which a set is open
if and only if the set of the points behind it is open.
-/

open Set Function Topology
open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.GluedCircle (glued quotient_of_compact)

section
variable {X Y Z W : Type*}

/-- The smallest equivalence relation on the disjoint union of `X` and `Y` for which `f z` and `g z`
are equivalent for every `z`. -/
def seam (f : Z → X) (g : Z → Y) : Setoid (X ⊕ Y) :=
  Relation.EqvGen.setoid fun p q => ∃ z, p = Sum.inl (f z) ∧ q = Sum.inr (g z)

/-- `X` and `Y` glued along `Z`. -/
abbrev Glued (f : Z → X) (g : Z → Y) : Type _ := Quotient (seam f g)

/-- The map from `X` to the glued space. -/
def left (f : Z → X) (g : Z → Y) (x : X) : Glued f g := Quotient.mk _ (Sum.inl x)

/-- The map from `Y` to the glued space. -/
def right (f : Z → X) (g : Z → Y) (y : Y) : Glued f g := Quotient.mk _ (Sum.inr y)

theorem seam_rel (f : Z → X) (g : Z → Y) (z : Z) : seam f g (Sum.inl (f z)) (Sum.inr (g z)) :=
  .rel _ _ ⟨z, rfl, rfl⟩

/-- An equivalence relation for which `f z` and `g z` are always equivalent contains the gluing. -/
theorem seam_least {f : Z → X} {g : Z → Y} (s : Setoid (X ⊕ Y))
    (h : ∀ z, s (Sum.inl (f z)) (Sum.inr (g z))) (p q : X ⊕ Y) (hpq : seam f g p q) : s p q := by
  induction hpq with
  | rel _ _ h' =>
    obtain ⟨z, rfl, rfl⟩ := h'
    exact h z
  | refl _ => exact s.refl _
  | symm _ _ _ ih => exact s.symm ih
  | trans _ _ _ _ _ ih ih' => exact s.trans ih ih'

/-- Along a chain of glued points the common value of two matching maps does not change. -/
theorem seam_value {f : Z → X} {g : Z → Y} {a : X → W} {b : Y → W} (h : ∀ z, a (f z) = b (g z))
    {p q : X ⊕ Y} (hpq : seam f g p q) : Sum.elim a b p = Sum.elim a b q :=
  seam_least (Setoid.ker (Sum.elim a b)) h p q hpq

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

/-- Two maps that agree on the seam are one map. -/
theorem factor (f : Z → X) (g : Z → Y) {a : X → W} {b : Y → W} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ z, a (f z) = b (g z)) :
    ∃ v : Glued f g → W, (∀ x, v (left f g x) = a x) ∧ (∀ y, v (right f g y) = b y) ∧
      Continuous v ∧ ∀ v' : Glued f g → W, (∀ x, v' (left f g x) = a x) →
        (∀ y, v' (right f g y) = b y) → v' = v := by
  refine ⟨Quotient.lift (Sum.elim a b) fun p q => seam_value h, fun _ => rfl, fun _ => rfl,
    (ha.sumElim hb).quotient_lift _, fun v' h1 h2 => funext ?_⟩
  rintro ⟨x | y⟩
  exacts [h1 x, h2 y]

/-- How to recognise a space glued from two compact spaces. -/
theorem recognise [CompactSpace X] [CompactSpace Y] [T2Space W] {f : Z → X} {g : Z → Y} {a : X → W}
    {b : Y → W} (ha : Continuous a) (hb : Continuous b) (h : ∀ z, a (f z) = b (g z))
    (hs : ∀ w, (∃ x, a x = w) ∨ ∃ y, b y = w)
    (hk : ∀ p q, Sum.elim a b p = Sum.elim a b q → seam f g p q) :
    ∃ k : Glued f g ≃ₜ W, (∀ x, k (left f g x) = a x) ∧ ∀ y, k (right f g y) = b y := by
  have hsurj : Surjective (Sum.elim a b) := fun w => (hs w).elim
    (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩) fun ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
  obtain ⟨k, hk'⟩ := glued (quotient_of_compact (ha.sumElim hb) hsurj) (seam f g)
    fun p q => ⟨seam_value h, hk p q⟩
  exact ⟨k, fun x => hk' (Sum.inl x), fun y => hk' (Sum.inr y)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] in
/-- If both maps are injective, one has to look only at a point of `X` and a point of `Y`. -/
theorem ker_of_injective {f : Z → X} {g : Z → Y} {a : X → W} {b : Y → W} (ha : Injective a)
    (hb : Injective b) (h : ∀ x y, a x = b y → ∃ z, f z = x ∧ g z = y) (p q : X ⊕ Y)
    (hpq : Sum.elim a b p = Sum.elim a b q) : seam f g p q := by
  rcases p with x | y <;> rcases q with x' | y'
  · rw [ha hpq]
  · obtain ⟨z, rfl, rfl⟩ := h x y' hpq
    exact seam_rel f g z
  · obtain ⟨z, rfl, rfl⟩ := h x' y hpq.symm
    exact (seam f g).symm (seam_rel f g z)
  · rw [hb hpq]

end

/-- `m4`. -/
theorem certificate (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Z → X) (g : Z → Y) (_ : Continuous f) (_ : Continuous g) :
    -- the gluing is an equivalence relation with `f z ∼ g z`, and the smallest one
    ((∀ z, seam f g (Sum.inl (f z)) (Sum.inr (g z))) ∧
      ∀ s : Setoid (X ⊕ Y), (∀ z, s (Sum.inl (f z)) (Sum.inr (g z))) →
        ∀ p q, seam f g p q → s p q) ∧
    -- the topology of the glued space
    (∀ V : Set (Glued f g), IsOpen V ↔ IsOpen (left f g ⁻¹' V) ∧ IsOpen (right f g ⁻¹' V)) ∧
    -- two maps that agree on the seam are one map, and it is continuous
    ∀ (W : Type*) [TopologicalSpace W] (a : X → W) (b : Y → W), Continuous a → Continuous b →
      (∀ z, a (f z) = b (g z)) →
        (∃! v : Glued f g → W, (∀ x, v (left f g x) = a x) ∧ ∀ y, v (right f g y) = b y) ∧
        ∀ v : Glued f g → W, (∀ x, v (left f g x) = a x) → (∀ y, v (right f g y) = b y) →
          Continuous v := by
  refine ⟨⟨seam_rel f g, seam_least⟩, fun V => ?_, fun W _ a b ha hb h => ?_⟩
  · change IsOpen (Quotient.mk (seam f g) ⁻¹' V) ↔ _
    exact isOpen_sum_iff
  · obtain ⟨v, h1, h2, h3, h4⟩ := factor f g ha hb h
    exact ⟨⟨v, ⟨h1, h2⟩, fun v' h' => h4 v' h'.1 h'.2⟩, fun v' h1' h2' => h4 v' h1' h2' ▸ h3⟩

end Arche.Developments.TwoClimbers.Claim4
