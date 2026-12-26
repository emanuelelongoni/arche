import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Disjoint
import Mathlib.Tactic

/-! Two injective maps cut two sets into two matching parts (`set.match.two-parts`).
Mathlib's Schröder–Bernstein theorem is not used. -/

namespace Arche.Lessons.Next.N8Sizes.TwoParts

open Function Set

variable {X Y : Type*}

/-- The sets `A₀ = X \ g(Y)` and `Aₙ₊₁ = g(f(Aₙ))` of Step 1. -/
def A (f : X → Y) (g : Y → X) : ℕ → Set X
  | 0 => univ \ range g
  | n + 1 => g '' (f '' A f g n)

/-- `X₁`, the union of all `Aₙ`: the elements that are forced to use `f`. -/
def X₁ (f : X → Y) (g : Y → X) : Set X := ⋃ n, A f g n

/-- `Y₁ = f(X₁)`. -/
def Y₁ (f : X → Y) (g : Y → X) : Set Y := f '' X₁ f g

/-- Step 1. Every element of `X₁` is in `A₀` or in `g(Y₁)`, and `g(Y₁) ⊆ X₁`. -/
theorem step1 (f : X → Y) (g : Y → X) :
    (∀ x ∈ X₁ f g, x ∈ A f g 0 ∨ x ∈ g '' Y₁ f g) ∧ g '' Y₁ f g ⊆ X₁ f g := by
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr (image_mono (image_mono (subset_iUnion (A f g) n)) hn)
  · have h : g '' Y₁ f g = ⋃ n, A f g (n + 1) := by
      simp only [Y₁, X₁, image_iUnion, A]
    rw [h]
    exact iUnion_subset fun n => subset_iUnion (A f g) (n + 1)

/-- Step 2. With `X₂ = X \ X₁` and `Y₂ = Y \ Y₁` one has `g(Y₂) = X₂`. -/
theorem step2 (f : X → Y) {g : Y → X} (hg : Injective g) :
    g '' (Y₁ f g)ᶜ = (X₁ f g)ᶜ := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩ hx
    rcases (step1 f g).1 _ hx with h | ⟨y', hy', h⟩
    · exact h.2 ⟨y, rfl⟩
    · exact hy (hg h ▸ hy')
  · intro x hx
    have h0 : x ∉ A f g 0 := fun h => hx (mem_iUnion.2 ⟨0, h⟩)
    obtain ⟨y, rfl⟩ : x ∈ range g := by
      by_contra h
      exact h0 ⟨mem_univ _, h⟩
    exact ⟨y, fun hy => hx ((step1 f g).2 ⟨y, hy, rfl⟩), rfl⟩

/-- Step 3. A map that is `f` on `X₁` and `g` backwards on `X₂` is a bijection, whenever the parts
match as in the theorem. -/
theorem step3 {f : X → Y} {g : Y → X} (hf : Injective f) {P₁ P₂ : Set X} {Q₁ Q₂ : Set Y}
    (hP : P₁ ∪ P₂ = univ) (hQd : Disjoint Q₁ Q₂) (hQ : Q₁ ∪ Q₂ = univ)
    (h1 : f '' P₁ = Q₁) (h2 : g '' Q₂ = P₂) (hg : Injective g) {h : X → Y}
    (hh1 : ∀ x ∈ P₁, h x = f x) (hh2 : ∀ x ∈ P₂, g (h x) = x) : Bijective h := by
  have b1 : BijOn h P₁ Q₁ := by
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · rw [hh1 x hx, ← h1]; exact ⟨x, hx, rfl⟩
    · rw [hh1 x hx, hh1 y hy] at e; exact hf e
    · obtain ⟨x, hx, rfl⟩ := h1 ▸ hy
      exact ⟨x, hx, hh1 x hx⟩
  have b2 : BijOn h P₂ Q₂ := by
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, e⟩ := h2 ▸ hx
      have : h x = y := hg ((hh2 x hx).trans e.symm)
      exact this ▸ hy
    · rw [← hh2 x hx, ← hh2 y hy, e]
    · have hx : g y ∈ P₂ := h2 ▸ ⟨y, hy, rfl⟩
      exact ⟨g y, hx, hg (hh2 _ hx)⟩
  constructor
  · intro x y e
    rcases (hP ▸ mem_univ x : x ∈ P₁ ∪ P₂) with hx | hx <;>
      rcases (hP ▸ mem_univ y : y ∈ P₁ ∪ P₂) with hy | hy
    · exact b1.injOn hx hy e
    · exact (disjoint_left.1 hQd (b1.mapsTo hx) (e ▸ b2.mapsTo hy)).elim
    · exact (disjoint_left.1 hQd (b1.mapsTo hy) (e ▸ b2.mapsTo hx)).elim
    · exact b2.injOn hx hy e
  · intro y
    rcases (hQ ▸ mem_univ y : y ∈ Q₁ ∪ Q₂) with hy | hy
    · obtain ⟨x, -, h⟩ := b1.surjOn hy; exact ⟨x, h⟩
    · obtain ⟨x, -, h⟩ := b2.surjOn hy; exact ⟨x, h⟩

/-- `set.match.two-parts.proof`. Injective maps `f : X → Y` and `g : Y → X` cut `X` and `Y` into two
parts each, with `f(X₁) = Y₁` and `g(Y₂) = X₂`. The map that is `f` on `X₁` and `g⁻¹` on `X₂`
exists, and it is a bijection. -/
theorem two_parts {f : X → Y} {g : Y → X} (hf : Injective f) (hg : Injective g) :
    ∃ (X₁ X₂ : Set X) (Y₁ Y₂ : Set Y),
      Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = univ ∧ Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ = univ ∧
      f '' X₁ = Y₁ ∧ g '' Y₂ = X₂ ∧
      (∃ h : X → Y, (∀ x ∈ X₁, h x = f x) ∧ ∀ x ∈ X₂, g (h x) = x) ∧
      ∀ h : X → Y, (∀ x ∈ X₁, h x = f x) → (∀ x ∈ X₂, g (h x) = x) → Bijective h := by
  classical
  refine ⟨X₁ f g, (X₁ f g)ᶜ, Y₁ f g, (Y₁ f g)ᶜ, disjoint_compl_right, union_compl_self _,
    disjoint_compl_right, union_compl_self _, rfl, step2 f hg, ?_, fun h h1 h2 =>
    step3 hf (union_compl_self _) disjoint_compl_right (union_compl_self _) rfl (step2 f hg) hg
      h1 h2⟩
  have hex : ∀ x, x ∉ X₁ f g → ∃ y, g y = x := fun x hx => by
    obtain ⟨y, -, e⟩ := (step2 f hg).symm ▸ (show x ∈ (X₁ f g)ᶜ from hx)
    exact ⟨y, e⟩
  refine ⟨fun x => if hx : x ∈ X₁ f g then f x else (hex x hx).choose, fun x hx => dite_eq_left hx,
    fun x hx => ?_⟩
  have hx' : x ∉ X₁ f g := hx
  simp only [dite_eq_right hx']
  exact (hex x hx').choose_spec

/-- The remark: for `f(n) = g(n) = n + 1` on `ℕ` one gets `Aₙ = {2n}`, and `X₁` consists of the even
numbers. -/
theorem remark_succ :
    (∀ n, A Nat.succ Nat.succ n = {2 * n}) ∧ X₁ Nat.succ Nat.succ = {n | Even n} := by
  have h : ∀ n, A Nat.succ Nat.succ n = {2 * n} := by
    intro n
    induction n with
    | zero =>
      ext x
      cases x <;> simp [A]
    | succ n ih => simp only [A, ih, image_singleton, singleton_eq_singleton_iff]; omega
  refine ⟨h, ?_⟩
  ext x
  simp only [X₁, h, mem_iUnion, mem_singleton_iff, mem_ofPred_eq, even_iff_exists_two_mul]

end Arche.Lessons.Next.N8Sizes.TwoParts
