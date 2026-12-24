import Mathlib

namespace Arche.Lessons.Inequalities.Nesbitt

noncomputable def total (a b c : ℝ) := a/(b+c) + b/(c+a) + c/(a+b)
def Claim (a b c : ℝ) := 3/2 ≤ total a b c ∧ (total a b c = 3/2 ↔ a=b ∧ b=c)

private lemma equal {a b c : ℝ} (ha : 0 < a) (h : a=b ∧ b=c) : total a b c = 3/2 := by
  obtain ⟨rfl,rfl⟩ := h
  have half : a/(a+a) = 1/2 := by field_simp; ring
  unfold total
  rw [half]; norm_num

-- The cited three-coordinate Cauchy–Schwarz bound and the two needed minors.
private lemma cs (u v w r s t : ℝ) :
    (u*r+v*s+w*t)^2 ≤ (u^2+v^2+w^2)*(r^2+s^2+t^2) ∧
    ((u*r+v*s+w*t)^2 = (u^2+v^2+w^2)*(r^2+s^2+t^2) → u*s=v*r ∧ v*t=w*s) := by
  have gap : (u^2+v^2+w^2)*(r^2+s^2+t^2) - (u*r+v*s+w*t)^2 =
      (u*s-v*r)^2 + (u*t-w*r)^2 + (v*t-w*s)^2 := by ring
  have h := sq_nonneg (u*s-v*r)
  have k := sq_nonneg (v*t-w*s)
  have l := sq_nonneg (u*t-w*r)
  refine ⟨by linarith, fun e => ?_⟩
  constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith

private lemma minor {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (e : √x * (1/√y) = √y * (1/√x)) : x=y := by
  have px := Real.sqrt_pos.mpr hx
  have py := Real.sqrt_pos.mpr hy
  field_simp at e
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private lemma reciprocal {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 ≤ (x+y+z)*(1/x+1/y+1/z) ∧
    (9 = (x+y+z)*(1/x+1/y+1/z) → x=y ∧ y=z) := by
  have unit (a : ℝ) (p : 0 < a) : √a * (1/√a) = 1 := by
    have := Real.sqrt_pos.mpr p
    field_simp
  have h := cs (√x) (√y) (√z) (1/√x) (1/√y) (1/√z)
  rw [unit x hx, unit y hy, unit z hz, show ((1:ℝ)+1+1)^2=9 by norm_num,
    div_pow, div_pow, div_pow, one_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
    Real.sq_sqrt hz.le] at h
  exact ⟨h.1, fun e => ⟨minor hx hy (h.2 e).1, minor hy hz (h.2 e).2⟩⟩

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

/-- ana.ineq.nesbitt.proof-by-cauchy-schwarz -/
theorem byCS : Claim a b c := by
  let x := b+c
  let y := c+a
  let z := a+b
  have hx : 0 < x := add_pos hb hc
  have hy : 0 < y := add_pos hc ha
  have hz : 0 < z := add_pos ha hb
  have rewriteSum : total a b c + 3 = (x+y+z)*(1/x+1/y+1/z)/2 := by
    change a/x + b/y + c/z + 3 = _
    have num : x+y+z = 2*(a+b+c) := by unfold x y z; ring
    rw [num]
    have term (d u : ℝ) (hu : 0 < u) (e : d+u=a+b+c) :
        d/u + 1 = (a+b+c)*(1/u) := by rw [← e]; field_simp
    linarith only [term a x hx (by unfold x; ring), term b y hy (by unfold y; ring),
      term c z hz (by unfold z; ring)]
  obtain ⟨bound, eq⟩ := reciprocal hx hy hz
  refine ⟨by linarith, ?_, equal ha⟩
  intro h
  obtain ⟨e,f⟩ := eq (by linarith)
  unfold x y z at *
  constructor <;> linarith

omit ha hb hc in
private lemma pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ y/x+x/y ∧ (y/x+x/y=2 → x=y) := by
  let t := y/x
  have p : 0 < t := div_pos hy hx
  have q : 0 < 1/t := by positivity
  have prod : t*(1/t) = 1 := by field_simp
  have amgm : ((t+1/t)/2)^2 - 1 = ((t-1/t)/2)^2 := by linear_combination prod
  have bound : 2 ≤ t+1/t := by nlinarith [sq_nonneg ((t-1/t)/2)]
  have inv : x/y = 1/t := by unfold t; field_simp
  rw [inv]
  refine ⟨bound, fun e => ?_⟩
  change t+1/t=2 at e
  rw [e] at amgm
  have h : (t-1/t)/2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact ((div_eq_one_iff_eq hx.ne').mp (show t=1 by linarith)).symm

/-- ana.ineq.nesbitt.proof-new-variables -/
theorem newVariables : Claim a b c := by
  let x := b+c
  let y := c+a
  let z := a+b
  have hx : 0 < x := add_pos hb hc
  have hy : 0 < y := add_pos hc ha
  have hz : 0 < z := add_pos ha hb
  have term (d u v w : ℝ) (hu : 0 < u) (e : 2*d=v+w-u) :
      d/u = (v/u+w/u-1)/2 := by field_simp; linarith
  have rewriteSum : total a b c = (y/x+x/y+(z/x+x/z)+(z/y+y/z))/2-3/2 := by
    change a/x + b/y + c/z = _
    rw [term a x y z hx (by unfold x y z; ring), term b y x z hy (by unfold x y z; ring),
      term c z x y hz (by unfold x y z; ring)]
    ring
  obtain ⟨p,ep⟩ := pair hx hy
  obtain ⟨q,_⟩ := pair hx hz
  obtain ⟨r,er⟩ := pair hy hz
  refine ⟨by linarith, ?_, equal ha⟩
  intro h
  have e := ep (by linarith)
  have f := er (by linarith)
  unfold x y z at *
  constructor <;> linarith

end Arche.Lessons.Inequalities.Nesbitt
