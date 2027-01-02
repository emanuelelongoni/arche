import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Napoleon

abbrev Point := ℝ × ℝ

def area (x y z : Point) : ℝ :=
  ((y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1))/2

def sq (x y : Point) := (y.1-x.1)^2 + (y.2-x.2)^2

/-- Apex on the left for positive r, right for negative r. -/
def apex (r : ℝ) (x y : Point) : Point :=
  ((x.1+y.1-r*(y.2-x.2))/2, (x.2+y.2+r*(y.1-x.1))/2)

def center (r : ℝ) (x y : Point) : Point := (3 : ℝ)⁻¹ • (x + y + apex r x y)

lemma side (r : ℝ) (hr : r^2 = 3) (x y : Point) :
    sq x (apex r x y) = sq x y ∧ sq y (apex r x y) = sq x y ∧
    area x y (apex r x y) = r * sq x y / 4 := by
  simp only [sq, apex, area]
  exact ⟨by linear_combination ((y.1-x.1)^2+(y.2-x.2)^2)/4 * hr,
    by linear_combination ((y.1-x.1)^2+(y.2-x.2)^2)/4 * hr, by ring⟩

lemma turns (r : ℝ) (hr : r^2 = 3) (x y z : Point) :
    center r z x = apex (-r) (center r x y) (center r y z) := by
  ext <;> simp only [center, apex, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  · linear_combination (2*y.1-x.1-z.1)/12 * hr
  · linear_combination (2*y.2-x.2-z.2)/12 * hr

def signed (r : ℝ) (x y z : Point) :=
  area (center r x y) (center r y z) (center r z x)

lemma identity (r : ℝ) (hr : r^2 = 3) (x y z : Point) :
    signed (-r) x y z + signed r x y z = area x y z := by
  simp only [signed, area, center, apex, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linear_combination ((y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1))/12 * hr

lemma oriented (r : ℝ) (hr : r^2 = 3) (x y z : Point) :
    signed r x y z = -r * sq (center r x y) (center r y z) / 4 := by
  rw [signed, turns r hr x y z]
  exact (side (-r) (by simpa) _ _).2.2

theorem certificate (x y z : Point) (h : 0 < area x y z) :
    |signed (-Real.sqrt 3) x y z| - |signed (Real.sqrt 3) x y z| = |area x y z| := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hi : signed (Real.sqrt 3) x y z ≤ 0 := by
    rw [oriented _ hr]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by simp) (by unfold sq; positivity)) (by norm_num)
  have he := identity _ hr x y z
  rw [abs_of_pos (show 0 < signed (-Real.sqrt 3) x y z by linarith),
    abs_of_nonpos hi, abs_of_pos h, sub_neg_eq_add, he]

end Arche.Lessons.Astra.ClaimsFourierSeries1.Napoleon
