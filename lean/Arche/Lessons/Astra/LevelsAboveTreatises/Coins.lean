import Mathlib
namespace Arche.Lessons.Astra.LevelsAboveTreatises.Coins
open Real
noncomputable section

def index (z : ℂ) := (π - z.arg) / (π/3)
lemma nonneg (z : ℂ) : 0 ≤ index z :=
  div_nonneg (sub_nonneg.mpr (Complex.arg_le_pi z)) (by positivity)

def sector (z : ℂ) : Fin 6 :=
  ⟨⌊index z⌋₊, by
    rw [Nat.floor_lt (nonneg z)]
    unfold index
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith [Complex.neg_pi_lt_arg z]⟩

lemma close {x y : ℂ} (e : sector x = sector y) : y.arg - x.arg < π/3 := by
  have h : ⌊index x⌋₊ = ⌊index y⌋₊ := congrArg Fin.val e
  have a := Nat.lt_floor_add_one (index x)
  rw [h] at a
  have b : index x - index y < 1 := by linarith [Nat.floor_le (nonneg y)]
  unfold index at b
  rw [←sub_div,div_lt_iff₀ (by positivity)] at b
  linarith

/-- Each unit coin touching the central one has its centre at distance
two. Within one half-open sixty degree sector, two such centres have
distance strictly smaller than two. -/
theorem bound {ι : Type*} [Fintype ι] (z : ι → ℂ) (c : ℂ)
    (touch : ∀ i, dist (z i) c = 2)
    (apart : ∀ i j, i ≠ j → 2 ≤ dist (z i) (z j)) : Fintype.card ι ≤ 6 := by
  suffices Function.Injective (fun i => sector (z i - c)) by
    simpa using Fintype.card_le_of_injective _ this
  intro i j h
  by_contra ne
  have diff : |(z i-c).arg - (z j-c).arg| < π/3 :=
    abs_lt.mpr ⟨by linarith [close (x := z i-c) (y := z j-c) h],close h.symm⟩
  have cs := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) diff
  rw [cos_abs,cos_pi_div_three] at cs
  have eq := Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub (z i-c) (z j-c)
  rw [sub_sub_sub_cancel_right,←dist_eq_norm,←dist_eq_norm,←dist_eq_norm,touch,touch] at eq
  nlinarith [apart i j ne]

def point (x y : ℝ) : ℂ := ⟨x, y * √3⟩
lemma sq (x y a b : ℝ) :
    dist (point x y) (point a b) ^ 2 = (x-a)^2 + 3 * (y-b)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [point,Complex.sub_re,Complex.sub_im]
  rw [←sub_mul,←pow_two (a := (y-b)*√3),mul_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem six : ∃ z : Fin 6 → ℂ, (∀ i, dist (z i) 0 = 2) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (z i) (z j) := by
  let z : Fin 6 → ℂ := ![point 2 0,point 1 1,point (-1) 1,
    point (-2) 0,point (-1) (-1),point 1 (-1)]
  refine ⟨z,?_,?_⟩
  · intro i
    suffices h : dist (z i) (point 0 0)^2 = 4 by
      rw [show point 0 0 = 0 by apply Complex.ext <;> simp [point]] at h
      nlinarith [dist_nonneg (x := z i) (y := 0)]
    fin_cases i <;> norm_num [z,sq]
  · intro i j h
    suffices a : 4 ≤ dist (z i) (z j)^2 by
      nlinarith [dist_nonneg (x := z i) (y := z j)]
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [z,sq]

end
end Arche.Lessons.Astra.LevelsAboveTreatises.Coins
