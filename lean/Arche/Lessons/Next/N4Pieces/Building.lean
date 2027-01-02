import Arche.Lessons.Next.N4Pieces.Intervals

/-!
Three ways to build spaces in one piece: a union with a common point, a set between a connected set
and its closure, and a product. Each time one colour spreads over everything.
-/

namespace Arche.Lessons.Next.N4Pieces.Building
open Set
open Arche.Lessons.Next.N4Pieces.Intervals

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A colouring of a set is constant on each connected subset. -/
theorem constant {A B : Set X} (hA : OnePiece A) (hAB : A ⊆ B) {k : B → Bool} (hk : Continuous k)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : k ⟨x, hAB hx⟩ = k ⟨y, hAB hy⟩ :=
  (colours.mp hA).2 (fun a => k (inclusion hAB a)) (hk.comp (continuous_inclusion hAB))
    ⟨x, hx⟩ ⟨y, hy⟩

/-- Step 1, part (a). The value at the common point is the value everywhere. -/
theorem union {ι : Type*} [Nonempty ι] {A : ι → Set X} (hA : ∀ i, OnePiece (A i)) {p : X}
    (hp : ∀ i, p ∈ A i) : OnePiece (⋃ i, A i) := by
  have hpU : p ∈ ⋃ i, A i := mem_iUnion.mpr ⟨Classical.arbitrary ι, hp _⟩
  refine colours.mpr ⟨⟨⟨p, hpU⟩⟩, fun k hk => ?_⟩
  have key : ∀ x : ⋃ i, A i, k x = k ⟨p, hpU⟩ := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact constant (hA i) (subset_iUnion A i) hk hi (hp i)
  exact fun x y => (key x).trans (key y).symm

/-- Step 2, part (b). A point of the closure has a neighbourhood in its own colour, and this meets
`A`. -/
theorem between {A B : Set X} (hA : OnePiece A) (hAB : A ⊆ B) (hB : B ⊆ closure A) :
    OnePiece B := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hA.1
  refine colours.mpr ⟨⟨⟨a₀, hAB ha₀⟩⟩, fun k hk => ?_⟩
  have key : ∀ b : B, k b = k ⟨a₀, hAB ha₀⟩ := by
    rintro ⟨b, hb⟩
    obtain ⟨V, hV, hbV, hc⟩ := stretch hk ⟨b, hb⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨a, haU, ha⟩ := mem_closure_iff.mp (hB hb) U hU hbV
    exact (hc ⟨a, hAB ha⟩ haU).symm.trans (constant hA hAB hk ha ha₀)
  exact fun x y => (key x).trans (key y).symm

/-- Step 3, part (c). One changes first one coordinate and then the other. -/
theorem product (hX : OnePiece X) (hY : OnePiece Y) : OnePiece (X × Y) := by
  obtain ⟨x₀⟩ := hX.1
  obtain ⟨y₀⟩ := hY.1
  have row : ∀ y : Y, OnePiece ((fun t : X => (t, y)) '' univ) := fun y =>
    image ((onePiece_iff _).mpr (onePiece_univ.mp hX)) (Continuous.prodMk_left y).continuousOn
  have column : ∀ x : X, OnePiece ((fun t : Y => (x, t)) '' univ) := fun x =>
    image ((onePiece_iff _).mpr (onePiece_univ.mp hY)) (Continuous.prodMk_right x).continuousOn
  refine colours.mpr ⟨⟨(x₀, y₀)⟩, ?_⟩
  rintro k hk ⟨x, y⟩ ⟨x', y'⟩
  have h1 : k (x, y) = k (x', y) :=
    (colours.mp (row y)).2 (fun z => k z) (hk.comp continuous_subtypeVal)
      ⟨_, x, mem_univ _, rfl⟩ ⟨_, x', mem_univ _, rfl⟩
  have h2 : k (x', y) = k (x', y') :=
    (colours.mp (column x')).2 (fun z => k z) (hk.comp continuous_subtypeVal)
      ⟨_, y, mem_univ _, rfl⟩ ⟨_, y', mem_univ _, rfl⟩
  exact h1.trans h2

/-- `top.connected.building.proof`: (a) unions with a common point, (b) sets between a connected set
and its closure, also in the form with neighbourhoods, (c) products. -/
theorem building :
    (∀ (X : Type*) [TopologicalSpace X] (ι : Type*) [Nonempty ι] (A : ι → Set X) (p : X),
      (∀ i, OnePiece (A i)) → (∀ i, p ∈ A i) → OnePiece (⋃ i, A i)) ∧
    (∀ (X : Type*) [TopologicalSpace X] (A B : Set X), OnePiece A → A ⊆ B →
      (B ⊆ closure A → OnePiece B) ∧
      ((∀ b ∈ B, ∀ U : Set X, IsOpen U → b ∈ U → (U ∩ A).Nonempty) → OnePiece B)) ∧
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y],
      OnePiece X → OnePiece Y → OnePiece (X × Y) :=
  ⟨fun _ _ _ _ _ _ hA hp => union hA hp,
    fun _ _ _ _ hA hAB => ⟨between hA hAB, fun h => between hA hAB fun b hb =>
      mem_closure_iff.mpr (h b hb)⟩,
    fun _ _ _ _ => product⟩

end Arche.Lessons.Next.N4Pieces.Building
