import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.contract.picard.one-future`, stated in
the sentence after "The space of films".
-/

open Set Filter Topology Function

/-- The claim `m5`. -/
theorem certificate {n : ℕ} (F : States n → States n) (L : ℝ)
    (hF : ∀ p q, ‖F p - F q‖ ≤ L * ‖p - q‖) (p : States n) :
    -- exactly one true film for all time, the past included
    (∃! x : ℝ → States n, (∀ t, HasDerivAt x (F (x t)) t) ∧ x 0 = p) ∧
    -- and every true film from `p` for the time from `0` to `T` is a part of it
    ∀ x : ℝ → States n, (∀ t, HasDerivAt x (F (x t)) t) → x 0 = p →
      ∀ T : ℝ, 0 < T → ∀ y : ℝ → States n,
        (∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) → y 0 = p →
          ∀ t ∈ Icc 0 T, y t = x t := by
  have hF' : Tame L F := hF
  refine ⟨?_, fun x hx x0 T _ y hy y0 => trueOn_unique hF' hy (TrueFilm.trueOn hx T)
    (y0.trans x0.symm)⟩
  obtain ⟨x, hx, x0⟩ := trueFilm_exists hF' p
  exact ⟨x, ⟨hx, x0⟩, fun y hy => trueFilm_unique hF' hy.1 hx (hy.2.trans x0.symm)⟩

end Arche.Developments.OneFuture.Claim5
