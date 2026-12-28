import Arche.Lessons.First.W5Linearise.Chain

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.linearise.derivative.step-that-vanished`, the exercise
"The rule in one line, and its reason".
-/

namespace Arche.Developments.StepThatVanished.Claim4

open Arche.Lessons.First.W5Linearise.Basic

/-- The claim `m4`. Here `r(h) = f(a + h) - f(a) - A h` and `s(k) = g(b + k) - g(b) - B k` are the
two errors, `b = f(a)`, and `k = A h + r(h)`. The map `f` is given on an open set `U` around `a`, and `g`
on an open set `U'` around `f(a)`. It is not assumed that `f` takes all of `U` into `U'`. -/
theorem certificate {𝕜 V W Z : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {U : Set V} {U' : Set W} (hU : IsOpen U) (hU' : IsOpen U') {f : V → W} {g : W → Z} {a : V}
    (ha : a ∈ U) (hb : f a ∈ U') {A : V →L[𝕜] W} {B : W →L[𝕜] Z}
    (hf : IsDerivOn 𝕜 U f a A) (hg : IsDerivOn 𝕜 U' g (f a) B)
    (r : V → W) (hr : ∀ h, r h = f (a + h) - f a - A h)
    (s : W → Z) (hs : ∀ k, s k = g (f a + k) - g (f a) - B k) :
    -- `g ∘ f` is defined at `a + h` for all short steps `h`
    (∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U ∧ f (a + h) ∈ U') ∧
    -- 1. the one put into the other
    (∀ h, f (a + h) = f a + (A h + r h) ∧
      g (f (a + h)) = g (f a) + B (A h) + B (r h) + s (A h + r h)) ∧
    -- 2. the bound for `k`, and both errors are small in comparison with `h`
    (∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U → ‖A h + r h‖ ≤ (‖A‖ + 1) * ‖h‖) ∧
    (∀ h, ‖B (r h)‖ ≤ ‖B‖ * ‖r h‖) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U → ‖B (r h)‖ ≤ ε * ‖h‖) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U → ‖s (A h + r h)‖ ≤ ε * ‖h‖) ∧
    -- 3. the chain rule
    IsDerivOn 𝕜 U (g ∘ f) a (B.comp A) := by
  have hk : ∀ h, f (a + h) = f a + (A h + r h) := fun h => by rw [hr]; abel
  have hsum : ∀ h, g (f (a + h)) = g (f a) + B (A h) + B (r h) + s (A h + r h) := fun h => by
    rw [hs, ← hk h, map_add]; abel
  obtain ⟨δ₁, hδ₁, h1⟩ := hf 1 one_pos
  have bound : ∀ h, ‖h‖ < δ₁ → a + h ∈ U → ‖A h + r h‖ ≤ (‖A‖ + 1) * ‖h‖ := fun h hh hu =>
    calc ‖A h + r h‖ ≤ ‖A h‖ + ‖r h‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖h‖ + 1 * ‖h‖ := add_le_add (A.le_opNorm h) (by rw [hr]; exact h1 h hh hu)
      _ = (‖A‖ + 1) * ‖h‖ := by ring
  obtain ⟨ρ, hρ, inside⟩ := exists_step hU' hb
  have near : ∀ h, ‖h‖ < min δ₁ (ρ / (‖A‖ + 1)) → a + h ∈ U → f (a + h) ∈ U' := fun h hh hu => by
    rw [hk h]
    refine inside _ ((bound h (hh.trans_le (min_le_left _ _)) hu).trans_lt ?_)
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp (hh.trans_le (min_le_right _ _))
  have defined : ∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U ∧ f (a + h) ∈ U' := by
    obtain ⟨σ, hσ, hs⟩ := exists_step hU ha
    refine ⟨min σ (min δ₁ (ρ / (‖A‖ + 1))), by positivity, fun h hh => ?_⟩
    have hu := hs h (hh.trans_le (min_le_left _ _))
    exact ⟨hu, near h (hh.trans_le (min_le_right _ _)) hu⟩
  have err1 : ∀ ε > 0, ∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U → ‖B (r h)‖ ≤ ε * ‖h‖ := by
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hf (ε / (‖B‖ + 1)) (by positivity)
    refine ⟨δ, hδ, fun h hh hu => ?_⟩
    calc ‖B (r h)‖ ≤ ‖B‖ * ‖r h‖ := B.le_opNorm _
      _ ≤ (‖B‖ + 1) * (ε / (‖B‖ + 1) * ‖h‖) := by
          gcongr
          · linarith
          · rw [hr]; exact H h hh hu
      _ = ε * ‖h‖ := by field_simp
  have err2 : ∀ ε > 0, ∃ δ > 0, ∀ h, ‖h‖ < δ → a + h ∈ U → ‖s (A h + r h)‖ ≤ ε * ‖h‖ := by
    intro ε hε
    obtain ⟨κ, hκ, H⟩ := hg (ε / (‖A‖ + 1)) (by positivity)
    refine ⟨min (min δ₁ (ρ / (‖A‖ + 1))) (κ / (‖A‖ + 1)), by positivity, fun h hh hu => ?_⟩
    have hn := hh.trans_le (min_le_left _ _)
    have b := bound h (hn.trans_le (min_le_left _ _)) hu
    have small : ‖A h + r h‖ < κ := b.trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp (hh.trans_le (min_le_right _ _)))
    calc ‖s (A h + r h)‖ ≤ ε / (‖A‖ + 1) * ‖A h + r h‖ := by
          rw [hs]; exact H _ small (by rw [← hk h]; exact near h hn hu)
      _ ≤ ε / (‖A‖ + 1) * ((‖A‖ + 1) * ‖h‖) := by gcongr
      _ = ε * ‖h‖ := by field_simp
  refine ⟨defined, fun h => ⟨hk h, hsum h⟩, ⟨δ₁, hδ₁, bound⟩, fun h => B.le_opNorm _, err1, err2, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, e1⟩ := err1 (ε / 2) (by positivity)
  obtain ⟨δ', hδ', e2⟩ := err2 (ε / 2) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun h hh hu => ?_⟩
  have e : (g ∘ f) (a + h) - (g ∘ f) a - (B.comp A) h = B (r h) + s (A h + r h) := by
    rw [Function.comp_apply, Function.comp_apply, hsum, ContinuousLinearMap.comp_apply]
    abel
  rw [e]
  calc _ ≤ ‖B (r h)‖ + ‖s (A h + r h)‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖h‖ + ε / 2 * ‖h‖ :=
        add_le_add (e1 h (hh.trans_le (min_le_left _ _)) hu)
          (e2 h (hh.trans_le (min_le_right _ _)) hu)
    _ = ε * ‖h‖ := by ring

end Arche.Developments.StepThatVanished.Claim4
