import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic

/-!
Best approximations from above and from below, in a complete lattice and in a family of subsets.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Sides.Both

universe u

/-- For every `x` there is a least element of `S` that is at least `x`. -/
def FromAbove {L : Type u} [LE L] (S : Set L) : Prop := ∀ x, ∃ c, IsLeast {s | s ∈ S ∧ x ≤ s} c

/-- For every `x` there is a greatest element of `S` that is at most `x`. -/
def FromBelow {L : Type u} [LE L] (S : Set L) : Prop := ∀ x, ∃ c, IsGreatest {s | s ∈ S ∧ s ≤ x} c

/-! ### Part (a) -/

/-- Step 1. -/
theorem fromAbove_iff {L : Type u} [CompleteLattice L] (S : Set L) :
    FromAbove S ↔ ∀ T ⊆ S, sInf T ∈ S := by
  constructor
  · intro h T hT
    obtain ⟨c, ⟨hc, le⟩, least⟩ := h (sInf T)
    have below : ∀ t ∈ T, c ≤ t := fun t ht => least ⟨hT ht, sInf_le ht⟩
    have : sInf T = c := le_antisymm le (le_sInf below)
    rwa [this]
  · intro h x
    exact ⟨sInf {s | s ∈ S ∧ x ≤ s}, ⟨h _ fun _ hs => hs.1, le_sInf fun _ hs => hs.2⟩,
      fun _ hs => sInf_le hs⟩

/-- Step 2. The same for the lattice with the order turned round. -/
theorem fromBelow_iff {L : Type u} [CompleteLattice L] (S : Set L) :
    FromBelow S ↔ ∀ T ⊆ S, sSup T ∈ S :=
  fromAbove_iff (L := Lᵒᵈ) S

/-! ### Part (b) -/

variable {X : Type u}

/-- The sets that cannot be left along the arrows of `r`. -/
def Stay (r : X → X → Prop) : Set (Set X) := {A | ∀ x y, x ∈ A → r x y → y ∈ A}

/-- Steps 3 and 4. The smallest members around the points give the arrows. -/
theorem arrows {S : Set (Set X)} (above : FromAbove S) (below : FromBelow S) :
    ∃ r : X → X → Prop, (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ S = Stay r := by
  choose N hN using fun x : X => above {x}
  have mem : ∀ x, N x ∈ S := fun x => (hN x).1.1
  have self : ∀ x, x ∈ N x := fun x => (hN x).1.2 rfl
  have least : ∀ x, ∀ A ∈ S, x ∈ A → N x ⊆ A := fun x A hA hx =>
    (hN x).2 ⟨hA, Set.singleton_subset_iff.mpr hx⟩
  refine ⟨fun x y => y ∈ N x, self, fun x y z hy hz => least y (N x) (mem x) hy hz, ?_⟩
  ext A
  constructor
  · exact fun hA x y hx hy => least x A hA hx hy
  · intro hA
    have inside : ∀ x ∈ A, N x ⊆ A := fun x hx y hy => hA x y hx hy
    have union : A = sSup (N '' A) := by
      refine Set.Subset.antisymm (fun x hx => ⟨N x, ⟨x, hx, rfl⟩, self x⟩) ?_
      rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact inside x hx hy
    rw [union]
    refine (fromBelow_iff S).mp below _ ?_
    rintro _ ⟨x, _, rfl⟩
    exact mem x

/-- Step 5. Intersections and unions of sets that cannot be left cannot be left. -/
theorem stay_both (r : X → X → Prop) : FromAbove (Stay r) ∧ FromBelow (Stay r) := by
  constructor
  · refine (fromAbove_iff _).mpr fun T hT x y hx hy A hA => ?_
    exact hT hA x y (hx A hA) hy
  · refine (fromBelow_iff _).mpr fun T hT x y hx hy => ?_
    obtain ⟨A, hA, hxA⟩ := hx
    exact ⟨A, hA, hT hA x y hxA hy⟩

section
variable {r : X → X → Prop} (refl : ∀ x, r x x) (trans : ∀ x y z, r x y → r y z → r x z)
include refl trans

/-- Step 6. The smallest member around `A`. -/
theorem least_around (A : Set X) : IsLeast {M | M ∈ Stay r ∧ A ≤ M} {y | ∃ a ∈ A, r a y} :=
  ⟨⟨fun x y ⟨a, ha, hx⟩ hy => ⟨a, ha, trans a x y hx hy⟩, fun a ha => ⟨a, ha, refl a⟩⟩,
    fun _ hM y ⟨a, ha, hy⟩ => hM.1 a y (hM.2 ha) hy⟩

/-- Step 6. The greatest member inside `A`. -/
theorem greatest_inside (A : Set X) :
    IsGreatest {M | M ∈ Stay r ∧ M ≤ A} {x | ∀ y, r x y → y ∈ A} :=
  ⟨⟨fun x x' hx h y hy => hx y (trans x x' y h hy), fun x hx => hx x (refl x)⟩,
    fun _ hM x hx y hy => hM.2 (hM.1 x y hx hy)⟩

/-- Step 6. `r x y` holds exactly if `y` lies in every member that contains `x`. -/
theorem arrow_iff (x y : X) : r x y ↔ ∀ M ∈ Stay r, x ∈ M → y ∈ M := by
  constructor
  · exact fun h M hM hx => hM x y hx h
  · intro h
    obtain ⟨⟨hM, hx⟩, -⟩ := least_around refl trans {x}
    obtain ⟨a, ha, hy⟩ := h _ hM (hx rfl)
    exact Set.mem_singleton_iff.mp ha ▸ hy

end

/-- `cat.sides.both.proof`. (a) In a complete lattice, `S` has best approximations from above
exactly if it contains the infimum of each of its subsets, and from below exactly if it contains the
suprema. (b) A family `S` of subsets of `X` has both exactly if it consists of the sets that cannot
be left along a reflexive and transitive relation. The relation is unique, and the approximations
are the two sets of the statement. -/
theorem both :
    (∀ (L : Type u) [CompleteLattice L] (S : Set L),
      ((∀ x, ∃ c, IsLeast {s | s ∈ S ∧ x ≤ s} c) ↔ ∀ T ⊆ S, sInf T ∈ S) ∧
      ((∀ x, ∃ c, IsGreatest {s | s ∈ S ∧ s ≤ x} c) ↔ ∀ T ⊆ S, sSup T ∈ S)) ∧
    ∀ (X : Type u) (S : Set (Set X)),
      (((∀ A, ∃ M, IsLeast {M | M ∈ S ∧ A ⊆ M} M) ∧ ∀ A, ∃ M, IsGreatest {M | M ∈ S ∧ M ⊆ A} M) ↔
        ∃ r : X → X → Prop, (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
          S = {A | ∀ x y, x ∈ A → r x y → y ∈ A}) ∧
      ∀ r : X → X → Prop, (∀ x, r x x) → (∀ x y z, r x y → r y z → r x z) →
        S = {A | ∀ x y, x ∈ A → r x y → y ∈ A} →
        (∀ r' : X → X → Prop, (∀ x, r' x x) → (∀ x y z, r' x y → r' y z → r' x z) →
          S = {A | ∀ x y, x ∈ A → r' x y → y ∈ A} → r' = r) ∧
        ∀ A, IsLeast {M | M ∈ S ∧ A ⊆ M} {y | ∃ a ∈ A, r a y} ∧
          IsGreatest {M | M ∈ S ∧ M ⊆ A} {x | ∀ y, r x y → y ∈ A} := by
  refine ⟨fun L _ S => ⟨fromAbove_iff S, fromBelow_iff S⟩, fun X S => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact fun h => arrows h.1 h.2
  · rintro ⟨r, -, -, rfl⟩
    exact stay_both r
  · rintro r refl trans rfl
    refine ⟨fun r' refl' trans' same => ?_, fun A =>
      ⟨least_around refl trans A, greatest_inside refl trans A⟩⟩
    funext x y
    have same' : Stay r = Stay r' := same
    exact propext ((arrow_iff refl' trans' x y).trans
      (by rw [← same']; exact (arrow_iff refl trans x y).symm))

end Arche.Lessons.Next.N6Sides.Both
