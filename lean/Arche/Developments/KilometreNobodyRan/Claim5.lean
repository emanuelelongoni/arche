import Arche.Developments.KilometreNobodyRan.Claim2

set_option autoImplicit false

namespace Arche.Developments.KilometreNobodyRan.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.cont.universal-chord.kilometre-nobody-ran`, stated in "Look
at the clock". Here `s t` is the place at the time `t`; nothing says that it is monotone.
-/

open Set

/-- The claim `m5`: the claim `m2` for the place after `x` blocks of five minutes. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) (s : ℝ → ℝ) (hs : ContinuousOn s (Icc 0 (5 * n)))
    (h0 : s 0 = 0) (h1 : s (5 * n) = n) :
    ∃ t ∈ Icc (0 : ℝ) (5 * (n - 1)), s (t + 5) - s t = 1 := by
  obtain ⟨⟨x, hx, e⟩, -⟩ := Claim2.certificate n hn 1 (fun x => s (5 * x))
    (hs.comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (by simp [h0, h1])
  refine ⟨5 * x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  rw [← e]
  ring_nf

end Arche.Developments.KilometreNobodyRan.Claim5
