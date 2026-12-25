import Arche.Lessons.First.G1Between.Sides

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.geo.between.hull.the-dog-is-home`, the example of the section
"A river has two sides". The plane is `K × K` over any ordered field `K`, for example the real one.
The segment is that of `Arche.Lessons.First.G1Between.Sides`.
-/

namespace Arche.Developments.TheDogIsHome.Claim2

open Arche.Lessons.First.G1Between

variable {K : Type*} [Field K]

/-- The function of the river: `f(x, y) = x + 2 y - 6`. -/
def f (p : K × K) : K := p.1 + 2 * p.2 - 6

/-- Averages are kept, because `f` is an affine map. -/
theorem f_average (P Q : K × K) (t : K) :
    f ((1 - t) • P + t • Q) = (1 - t) * f P + t * f Q := by
  simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem f_run (t : K) : f ((1 - t) • ((0, 1) : K × K) + t • (6, 6)) = -4 + 16 * t := by
  rw [f_average]
  simp only [f]
  ring

/-- The claim `m2`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- the values at `P = (0, 1)` and `Q = (6, 6)`
    f ((0, 1) : K × K) = -4 ∧ f ((6, 6) : K × K) = 12 ∧
    -- `f` keeps averages, and on the way from `P` to `Q` it has the values `-4 + 16 t`
    (∀ (P Q : K × K) (t : K), f ((1 - t) • P + t • Q) = (1 - t) * f P + t * f Q) ∧
    (∀ t : K, f ((1 - t) • ((0, 1) : K × K) + t • (6, 6)) = -4 + 16 * t) ∧
    -- this is 0 exactly for `t = 1/4`, and this `t` gives the point `(3/2, 9/4)`
    (∀ t : K, f ((1 - t) • ((0, 1) : K × K) + t • (6, 6)) = 0 ↔ t = 1 / 4) ∧
    (1 - 1 / 4 : K) • ((0, 1) : K × K) + (1 / 4 : K) • (6, 6) = (3 / 2, 9 / 4) ∧
    -- it is the only common point of the segment `[P, Q]` and the line `f = 0`
    Sides.segment K ((0, 1) : K × K) (6, 6) ∩ {R | f R = 0} = {(3 / 2, 9 / 4)} := by
  have hzero : ∀ t : K, f ((1 - t) • ((0, 1) : K × K) + t • (6, 6)) = 0 ↔ t = 1 / 4 := by
    intro t
    rw [f_run]
    constructor <;> intro h <;> linarith
  have hpt : (1 - 1 / 4 : K) • ((0, 1) : K × K) + (1 / 4 : K) • (6, 6) = (3 / 2, 9 / 4) := by
    ext <;> simp <;> norm_num
  have hline : ∀ t : K, (AffineMap.lineMap ((0, 1) : K × K) (6, 6) t : K × K) =
      (1 - t) • ((0, 1) : K × K) + t • (6, 6) := AffineMap.lineMap_apply_module _ _
  refine ⟨by norm_num [f], by norm_num [f], f_average, f_run, hzero, hpt, Set.ext fun R => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t, -, -, rfl⟩, h0⟩
    rw [hline] at h0 ⊢
    rw [(hzero t).1 h0]
    exact hpt
  · rintro rfl
    refine ⟨⟨1 / 4, by norm_num, by norm_num, ?_⟩, ?_⟩
    · rw [hline, hpt]
    · rw [← hpt]
      exact (hzero _).2 rfl

end Arche.Developments.TheDogIsHome.Claim2
