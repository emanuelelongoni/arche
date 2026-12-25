import Arche.Lessons.First.L2Volume.Shears

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim4

open Function Module Arche.Lessons.First.L2Volume.Shears

/-!
Certificate for the claim `m4` of `dev.lin.det.unique.twenty-seven-terms`, stated in the section
"Slides are enough".

`update v i x` is the list `v` with `x` in the place `i`. Nothing is assumed about sums of
arguments. The elimination itself is proved in `Arche.Lessons.First.L2Volume.Shears`.
-/

/-- The claim `m4`. The first two conditions on `E` and `D` say that a factor of one argument can
be taken out, and that a multiple of another argument can be added. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Basis (Fin n) K V) :
    -- a map with the two properties that is 0 at the basis is 0 everywhere
    (∀ E : (Fin n → V) → K,
      (∀ (v : Fin n → V) (i : Fin n) (c : K), E (update v i (c • v i)) = c * E v) →
      (∀ (v : Fin n → V) (i j : Fin n) (c : K), i ≠ j → E (update v i (v i + c • v j)) = E v) →
      E b = 0 → ∀ v, E v = 0) ∧
    -- the difference has the two properties, and it is 0 at the basis
    (∀ D E : (Fin n → V) → K,
      (∀ (v : Fin n → V) (i : Fin n) (c : K), D (update v i (c • v i)) = c * D v) →
      (∀ (v : Fin n → V) (i j : Fin n) (c : K), i ≠ j → D (update v i (v i + c • v j)) = D v) →
      (∀ v, E v = D v - D b * (Matrix.of fun i j => b.repr (v j) i).det) →
      (∀ (v : Fin n → V) (i : Fin n) (c : K), E (update v i (c • v i)) = c * E v) ∧
      (∀ (v : Fin n → V) (i j : Fin n) (c : K), i ≠ j → E (update v i (v i + c • v j)) = E v) ∧
      E b = 0) := by
  refine ⟨fun E h₁ h₂ h₀ v => ?_, fun D E h₁ h₂ hE => ?_⟩
  · rw [(shears b E h₁ h₂).2 v, h₀, mul_zero]
  · have hE' (v : Fin n → V) : E v = D v - D b * b.det v := hE v
    have hd := good_det b
    refine ⟨fun v i c => ?_, fun v i j c hij => ?_, ?_⟩
    · have := hd.stretch v i c
      beta_reduce at this
      rw [hE', hE', h₁, this]; ring
    · have := hd.slide v i j c hij
      beta_reduce at this
      rw [hE', hE', h₂ v i j c hij, this]
    · rw [hE', b.det_self, mul_one, sub_self]

end Arche.Developments.TwentySevenTerms.Claim4
