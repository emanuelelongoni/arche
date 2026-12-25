import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim9

/-!
Certificate for the claim `m9` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"Is every ring a ring of maps?". The Gaussian integer `a + bi` is `⟨a, b⟩`.
-/

/-- The mirror `a + bi ↦ a - bi`. -/
def mirror (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

/-- The claim `m9`. -/
theorem certificate :
    (∀ a b : ℤ, mirror ⟨a, b⟩ = ⟨a, -b⟩) ∧
    -- it is additive
    (∀ u v : GaussianInt, mirror (u + v) = mirror u + mirror v) ∧
    mirror 1 = 1 ∧
    -- and it is not multiplication by any element
    ¬ ∃ r : GaussianInt, ∀ z, mirror z = r * z := by
  refine ⟨fun _ _ => rfl, fun u v => ?_, by decide, ?_⟩
  · ext
    · exact Zsqrtd.re_add u v
    · change -(u + v).im = -u.im + -v.im
      rw [Zsqrtd.im_add, neg_add]
  · rintro ⟨r, hr⟩
    have h1 : r = 1 := by
      have := hr 1
      rw [mul_one] at this
      exact this.symm.trans (by decide)
    have h2 := hr ⟨0, 1⟩
    rw [h1, one_mul] at h2
    exact absurd h2 (by decide)

end Arche.Developments.WhatARingDoes.Claim9
