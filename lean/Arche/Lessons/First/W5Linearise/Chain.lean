import Arche.Lessons.First.W5Linearise.Basic

set_option autoImplicit false

/-!
The chain rule for linear approximations, from the definition in ε and δ.
-/

namespace Arche.Lessons.First.W5Linearise.Chain

open Basic

variable {𝕜 V W Z : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {U : Set V} {f : V → W} {g : W → Z} {a : V} {A : V →L[𝕜] W} {B : W →L[𝕜] Z}

/-- Step 2, the identity: the error of `B A` is `B r(h) + s(k)`. -/
theorem error_eq (h : V) :
    g (f (a + h)) - g (f a) - (B.comp A) h =
      B (f (a + h) - f a - A h) +
        (g (f a + (f (a + h) - f a)) - g (f a) - B (f (a + h) - f a)) := by
  rw [ContinuousLinearMap.comp_apply, map_sub B (f (a + h) - f a), add_sub_cancel]
  abel

/-- Certifies `ana.linearise.chain.proof`. That `U` and `U'` are open is not used: it only makes the
derivatives unique. -/
theorem chain {U' : Set W} (hU : ∀ x ∈ U, f x ∈ U') (hf : IsDerivOn 𝕜 U f a A)
    (hg : IsDerivOn 𝕜 U' g (f a) B) : IsDerivOn 𝕜 U (g ∘ f) a (B.comp A) := by
  intro η hη
  -- The prose ends with the bound `ε (‖A‖ + 1 + ‖B‖) ‖h‖`.
  have hM : 0 < ‖A‖ + 1 + ‖B‖ := by positivity
  obtain ⟨ε, hε, e⟩ : ∃ ε > 0, ε * (‖A‖ + 1 + ‖B‖) = η :=
    ⟨η / (‖A‖ + 1 + ‖B‖), by positivity, by field_simp⟩
  -- Step 1. For `‖h‖ < δ₁` we have `‖r(h)‖ ≤ ‖h‖`, so `‖k‖ ≤ (‖A‖ + 1) ‖h‖` for `k = A h + r(h)`.
  obtain ⟨δ₁, hδ₁, step⟩ := step_bound hf
  -- Step 2. The two errors.
  obtain ⟨δ₂, hδ₂, small_r⟩ := hf ε hε
  obtain ⟨κ, hκ, small_s⟩ := hg ε hε
  refine ⟨min (min δ₁ δ₂) (κ / (‖A‖ + 1)), by positivity, fun h hh hu => ?_⟩
  obtain ⟨hh, h3⟩ := lt_min_iff.mp hh
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hh
  have hk := step h h1 hu
  have hkκ : ‖f (a + h) - f a‖ < κ := hk.trans_lt (by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h3)
  have hs : ‖g (f a + (f (a + h) - f a)) - g (f a) - B (f (a + h) - f a)‖
      ≤ ε * ((‖A‖ + 1) * ‖h‖) :=
    (small_s _ hkκ (by rw [add_sub_cancel]; exact hU _ hu)).trans (by gcongr)
  have hr : ‖B (f (a + h) - f a - A h)‖ ≤ ‖B‖ * (ε * ‖h‖) :=
    (B.le_opNorm _).trans (by gcongr; exact small_r h h2 hu)
  calc ‖(g ∘ f) (a + h) - (g ∘ f) a - (B.comp A) h‖
      ≤ ‖B‖ * (ε * ‖h‖) + ε * ((‖A‖ + 1) * ‖h‖) := by
        rw [Function.comp_apply, Function.comp_apply, error_eq]
        exact (norm_add_le _ _).trans (add_le_add hr hs)
    _ = η * ‖h‖ := by rw [← e]; ring

end Arche.Lessons.First.W5Linearise.Chain
