import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false

namespace Arche.Developments.WallOfLamps.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.order.complete-lattice.wall-of-lamps`, stated in the
problem "Two one-way roads". `Aᶜ` is the complement of `A`, and `f '' A` the image of `A` under `f`.
-/

variable {X Y : Type*}

/-- The map `h(A) = X ∖ g(Y ∖ f(A))` on the subsets of `X`. -/
def h (f : X → Y) (g : Y → X) (A : Set X) : Set X := (g '' (f '' A)ᶜ)ᶜ

/-- `h` respects inclusion. -/
theorem h_mono (f : X → Y) (g : Y → X) {A B : Set X} (hAB : A ⊆ B) : h f g A ⊆ h f g B :=
  Set.compl_subset_compl.2 (Set.image_mono (Set.compl_subset_compl.2 (Set.image_mono hAB)))

/-- So there is a set with `h(A) = A`: the intersection of all `B` with `h(B) ⊆ B`. -/
theorem h_fixed (f : X → Y) (g : Y → X) : h f g (⋂₀ {B | h f g B ⊆ B}) = ⋂₀ {B | h f g B ⊆ B} := by
  have h1 : h f g (⋂₀ {B | h f g B ⊆ B}) ⊆ ⋂₀ {B | h f g B ⊆ B} :=
    Set.subset_sInter fun B hB => (h_mono f g (Set.sInter_subset_of_mem hB)).trans hB
  exact h1.antisymm (Set.sInter_subset_of_mem (h_mono f g h1))

/-- The claim `m5`. -/
theorem certificate (X Y : Type*) (f : X → Y) (g : Y → X) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    -- `h` respects inclusion
    (∀ A B : Set X, A ⊆ B → h f g A ⊆ h f g B) ∧
    -- there is `A` with `h(A) = A`
    (∃ A : Set X, h f g A = A) ∧
    -- for every such `A`:
    (∀ A : Set X, h f g A = A →
      -- `X ∖ A = g(Y ∖ f(A))`
      Aᶜ = g '' (f '' A)ᶜ ∧
      -- there is exactly one map `F` that is `f` on `A` and the inverse of `g` on `X ∖ A`: for `x`
      -- outside `A`, `F x` is the element that `g` sends to `x`
      (∃! F : X → Y, (∀ x ∈ A, F x = f x) ∧ ∀ x ∉ A, g (F x) = x) ∧
      -- and this map is a bijection from `X` to `Y`
      ∀ F : X → Y, (∀ x ∈ A, F x = f x) → (∀ x ∉ A, g (F x) = x) → Function.Bijective F) ∧
    -- hence there is a bijection between `X` and `Y`
    ∃ F : X → Y, Function.Bijective F := by
  classical
  have main : ∀ A : Set X, h f g A = A →
      Aᶜ = g '' (f '' A)ᶜ ∧
      (∃! F : X → Y, (∀ x ∈ A, F x = f x) ∧ ∀ x ∉ A, g (F x) = x) ∧
      ∀ F : X → Y, (∀ x ∈ A, F x = f x) → (∀ x ∉ A, g (F x) = x) → Function.Bijective F := by
    intro A hA
    have e : Aᶜ = g '' (f '' A)ᶜ := by
      conv_lhs => rw [← hA]
      exact compl_compl _
    refine ⟨e, ?_, fun F h1 h2 => ?_⟩
    · have hex : ∀ x, ∃ y, (x ∈ A → y = f x) ∧ (x ∉ A → g y = x) := by
        intro x
        by_cases hx : x ∈ A
        · exact ⟨f x, fun _ => rfl, fun h => absurd hx h⟩
        · have hx' : x ∈ Aᶜ := hx
          rw [e] at hx'
          obtain ⟨y, _, hy⟩ := hx'
          exact ⟨y, fun h => absurd h hx, fun _ => hy⟩
      choose F hF using hex
      refine ⟨F, ⟨fun x => (hF x).1, fun x => (hF x).2⟩, ?_⟩
      rintro G ⟨h1, h2⟩
      funext x
      by_cases hx : x ∈ A
      · rw [h1 x hx, (hF x).1 hx]
      · exact hg ((h2 x hx).trans ((hF x).2 hx).symm)
    · -- outside `A` the values of `F` are not in `f(A)`
      have out : ∀ x ∉ A, F x ∉ f '' A := by
        intro x hx
        have hx' : x ∈ Aᶜ := hx
        rw [e] at hx'
        obtain ⟨y, hy, hyx⟩ := hx'
        rwa [hg ((h2 x hx).trans hyx.symm)]
      constructor
      · intro x x' hxx
        by_cases hx : x ∈ A <;> by_cases hx' : x' ∈ A
        · exact hf (by rw [← h1 x hx, ← h1 x' hx', hxx])
        · exact absurd ⟨x, hx, by rw [← h1 x hx, hxx]⟩ (out x' hx')
        · exact absurd ⟨x', hx', by rw [← h1 x' hx', hxx]⟩ (out x hx)
        · rw [← h2 x hx, ← h2 x' hx', hxx]
      · intro y
        by_cases hy : y ∈ f '' A
        · obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨x, h1 x hx⟩
        · have hx : g y ∈ Aᶜ := by rw [e]; exact ⟨y, hy, rfl⟩
          exact ⟨g y, hg (h2 _ hx)⟩
  have hfix : ∃ A : Set X, h f g A = A := ⟨_, h_fixed f g⟩
  refine ⟨fun A B => h_mono f g, hfix, main, ?_⟩
  obtain ⟨A, hA⟩ := hfix
  obtain ⟨-, ⟨F, ⟨h1, h2⟩, -⟩, h3⟩ := main A hA
  exact ⟨F, h3 F h1 h2⟩

end Arche.Developments.WallOfLamps.Claim5
