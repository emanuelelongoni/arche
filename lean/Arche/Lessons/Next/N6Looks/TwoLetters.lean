import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-!
# A group is known from the free group on two letters

`cat.looks.two-letters.proof`. `F` is the free group on `Fin 2`; the letter `a` is `0` and `b` is `1`.
The homomorphism with the values `x, y` at the letters is `pair x y`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.TwoLetters

universe u v

/-- The free group on two letters. -/
abbrev F : Type := FreeGroup (Fin 2)

abbrev a : F := FreeGroup.of 0
abbrev b : F := FreeGroup.of 1

/-- The homomorphism with `a ↦ x` and `b ↦ y`. -/
def pair {G : Type u} [Group G] (x y : G) : F →* G := FreeGroup.lift ![x, y]

section
variable {G : Type u} [Group G]

@[simp] theorem pair_a (x y : G) : pair x y a = x := FreeGroup.lift_apply_of
@[simp] theorem pair_b (x y : G) : pair x y b = y := FreeGroup.lift_apply_of

/-- Homomorphisms with the same values at the two letters are equal. -/
theorem hom_ext {g g' : F →* G} (ha : g a = g' a) (hb : g b = g' b) : g = g' := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

/-- Every homomorphism is a pair. -/
theorem pair_eta (g : F →* G) : pair (g a) (g b) = g := hom_ext (pair_a _ _) (pair_b _ _)

/-- Composition with the `φ` that sends `a` to `w` and `b` to `w'` replaces a pair by two words. -/
theorem comp_pair (g : F →* G) (w w' : F) : g.comp (pair w w') = pair (g w) (g w') :=
  hom_ext (by simp) (by simp)

end

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- `τ` respects composition with all homomorphisms `F → F`. -/
def Natural (τ : (F →* G) → (F →* H)) : Prop :=
  ∀ (g : F →* G) (φ : F →* F), τ (g.comp φ) = (τ g).comp φ

/-- Step 1: `τ` sends the pair `(x, y)` to `(j x, j y)`. -/
theorem entries {τ : (F →* G) → (F →* H)} (hτ : Natural τ) :
    ∃ j : G → H, ∀ x y, τ (pair x y) = pair (j x) (j y) := by
  -- `a ↦ a, b ↦ a`
  have first : ∀ x y, τ (pair x x) = pair (τ (pair x y) a) (τ (pair x y) a) := fun x y => by
    have h := hτ (pair x y) (pair a a)
    rwa [comp_pair, comp_pair, pair_a] at h
  -- `a ↦ b, b ↦ b`
  have second : ∀ x y, τ (pair y y) = pair (τ (pair x y) b) (τ (pair x y) b) := fun x y => by
    have h := hτ (pair x y) (pair b b)
    rwa [comp_pair, comp_pair, pair_b] at h
  refine ⟨fun x => τ (pair x x) a, fun x y => ?_⟩
  have p : τ (pair x x) a = τ (pair x y) a := by rw [first x y, pair_a]
  have q : τ (pair y y) a = τ (pair x y) b := by rw [second x y, pair_a]
  change _ = pair (τ (pair x x) a) (τ (pair y y) a)
  rw [p, q, pair_eta]

/-- Step 2: the substitution `a ↦ ab, b ↦ ab` shows that `j` respects products. -/
theorem respects_products {τ : (F →* G) → (F →* H)} (hτ : Natural τ) {j : G → H}
    (hj : ∀ x y, τ (pair x y) = pair (j x) (j y)) (x y : G) : j (x * y) = j x * j y := by
  have h := hτ (pair x y) (pair (a * b) (a * b))
  rw [comp_pair, hj x y, comp_pair, map_mul, map_mul, pair_a, pair_b, pair_a, pair_b, hj] at h
  simpa using DFunLike.congr_fun h a

/-- Step 4: in pairs `τ` is `(x, y) ↦ (j x, j y)`, and this is bijective exactly if `j` is. -/
theorem bijective_iff {τ : (F →* G) → (F →* H)} {j : G → H}
    (hj : ∀ x y, τ (pair x y) = pair (j x) (j y)) :
    Function.Bijective τ ↔ Function.Bijective j := by
  constructor
  · rintro ⟨inj, surj⟩
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · have e : pair x x = pair x' x' := inj (by rw [hj, hj, h])
      simpa using DFunLike.congr_fun e a
    · obtain ⟨g, hg⟩ := surj (pair z z)
      rw [← pair_eta g, hj] at hg
      exact ⟨g a, by simpa using DFunLike.congr_fun hg a⟩
  · rintro ⟨inj, surj⟩
    refine ⟨fun g g' h => ?_, fun k => ?_⟩
    · rw [← pair_eta g, ← pair_eta g', hj, hj] at h
      exact hom_ext (inj (by simpa using DFunLike.congr_fun h a))
        (inj (by simpa using DFunLike.congr_fun h b))
    · obtain ⟨x, hx⟩ := surj (k a)
      obtain ⟨y, hy⟩ := surj (k b)
      exact ⟨pair x y, by rw [hj, hx, hy, pair_eta]⟩

/-- `cat.looks.two-letters.proof`. If `τ : Hom(F, G) → Hom(F, H)` respects composition with all
homomorphisms `F → F`, then there is exactly one homomorphism `j : G → H` with `τ g = j ∘ g` for all
`g`, and `τ` is bijective if and only if this `j` is an isomorphism. -/
theorem known_from_two_letters (τ : (F →* G) → (F →* H))
    (hτ : ∀ (g : F →* G) (φ : F →* F), τ (g.comp φ) = (τ g).comp φ) :
    (∃! j : G →* H, ∀ g, τ g = j.comp g) ∧
    ∀ j : G →* H, (∀ g, τ g = j.comp g) →
      (Function.Bijective τ ↔ ∃ e : G ≃* H, e.toMonoidHom = j) := by
  obtain ⟨j₀, hj₀⟩ := entries hτ
  let j : G →* H := MonoidHom.mk' j₀ (respects_products hτ hj₀)
  -- Step 3
  have eq : ∀ g, τ g = j.comp g := fun g => by
    rw [← pair_eta g, hj₀]
    exact hom_ext (by simp [j]) (by simp [j])
  refine ⟨⟨j, eq, fun j' hj' => MonoidHom.ext fun x => ?_⟩, fun k hk => ?_⟩
  · have h := (hj' (pair x x)).symm.trans (hj₀ x x)
    simpa [j] using DFunLike.congr_fun h a
  · have hk' : ∀ x y, τ (pair x y) = pair (k x) (k y) := fun x y => by
      rw [hk]; exact hom_ext (by simp) (by simp)
    rw [bijective_iff hk']
    constructor
    · exact fun h => ⟨MulEquiv.ofBijective k h, rfl⟩
    · rintro ⟨e, rfl⟩
      exact e.bijective

end Arche.Lessons.Next.N6Looks.TwoLetters
