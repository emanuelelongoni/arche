import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.TreatisesNew.Rays

variable {K : Type*} [Field K]

def wedge (u v : K × K) := u.1 * v.2 - u.2 * v.1

def ratio (A B C D : K × K) :=
  wedge A C * wedge B D / (wedge B C * wedge A D)

-- Apply the matrix with rows (a,b), (c,d), then choose a representative.
def image (a b c d t : K) (u : K × K) :=
  (t * (a * u.1 + b * u.2), t * (c * u.1 + d * u.2))

theorem invariant (a b c d r s t u : K) (A B C D : K × K)
    (h : a * d - b * c ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hBC : wedge B C ≠ 0) (hAD : wedge A D ≠ 0) :
    ratio (image a b c d r A) (image a b c d s B)
      (image a b c d t C) (image a b c d u D) = ratio A B C D := by
  have scale (x y : K) (P Q : K × K) :
      wedge (image a b c d x P) (image a b c d y Q) =
        x * y * (a * d - b * c) * wedge P Q := by
    unfold wedge image
    dsimp
    ring
  unfold ratio
  rw [scale, scale, scale, scale]
  field_simp

theorem affine (a b c d : K) :
    ratio (1, a) (1, b) (1, c) (1, d) =
      (c - a) * (d - b) / ((c - b) * (d - a)) := by
  simp [ratio, wedge]

end Arche.Lessons.Astra.TreatisesNew.Rays
