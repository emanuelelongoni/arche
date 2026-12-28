import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation3.Tent

open Set Filter Topology MeasureTheory
noncomputable section

def edge (x : ℝ) := min x (1-x)
def tent (x y : ℝ) := 2 * min (edge x) (edge y)
def vol (f : ℝ → ℝ → ℝ) := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y

lemma slice (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ y in (0:ℝ)..1, tent x y) = 2*x-2*x^2 := by
  let a := edge x
  have ha : 0 ≤ a := le_min hx.1 (sub_nonneg.mpr hx.2)
  have h : a ≤ 1-a := by unfold a edge; cases min_choice x (1-x) <;> grind
  have hb : 1-a ≤ 1 := by linarith
  have ic (b c : ℝ) : IntervalIntegrable (tent x) volume b c :=
    Continuous.intervalIntegrable (by unfold tent edge; fun_prop) _ _
  have l : (∫ y in (0:ℝ)..a, tent x y) = a^2 := by
    calc
      _ = ∫ y in (0:ℝ)..a, 2*y := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ha]
        intro y hy
        change 2 * min a (min y (1-y)) = _
        rw [min_eq_left (show y ≤ 1-y by linarith [hy.2]), min_eq_right hy.2]
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have m : (∫ y in a..1-a, tent x y) = (1-2*a)*(2*a) := by
    calc
      _ = ∫ _y in a..1-a, 2*a := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h]
        intro y hy
        change 2 * min a (min y (1-y)) = _
        rw [min_eq_left (le_min hy.1 (by linarith [hy.2]))]
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have r : (∫ y in 1-a..1, tent x y) = a^2 := by
    calc
      _ = ∫ y in 1-a..1, 2*(1-y) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        intro y hy
        change 2 * min a (min y (1-y)) = _
        rw [min_eq_right (show 1-y ≤ y by linarith [hy.1]), min_eq_right (by linarith [hy.1])]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const, integral_id, smul_eq_mul]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 a) (ic a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (ic a (1-a)) (ic (1-a) 1), l,m,r]
  unfold a edge
  rcases min_choice x (1-x) with h'|h' <;> rw [h'] <;> ring

lemma volume_tent : vol tent = 1/3 := by
  calc
    _ = ∫ x in (0:ℝ)..1, 2*x-2*x^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact slice
    _ = _ := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      norm_num

def D (x y : ℝ) := deriv (fun t => tent t y) x
def gradSq (x y : ℝ) := D x y ^ 2 + deriv (tent x) y ^ 2

lemma slope {x y : ℝ} (h : edge x < edge y) : D x y ^ 2 = 4 ∧ D y x = 0 := by
  have hc : Continuous edge := by unfold edge; fun_prop
  constructor
  · have eq : (fun t => tent t y) =ᶠ[𝓝 x] fun t => 2 * edge t := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with t ht
      exact congrArg (fun z : ℝ => 2*z) (min_eq_left (le_of_lt ht))
    unfold D
    rw [eq.deriv_eq]
    have ne : x ≠ 1-x := by
      unfold edge at h
      grind
    rcases lt_or_gt_of_ne ne with hl|hr
    · have he : (fun t => 2 * edge t) =ᶠ[𝓝 x] fun t => 2*t := by
        filter_upwards [gt_mem_nhds (show x < 1/2 by linarith)] with t ht
        rw [edge, min_eq_left (by linarith)]
      rw [he.deriv_eq, ((hasDerivAt_id' x).const_mul 2).deriv]
      norm_num
    · have he : (fun t => 2 * edge t) =ᶠ[𝓝 x] fun t => 2*(1-t) := by
        filter_upwards [lt_mem_nhds (show 1/2 < x by linarith)] with t ht
        rw [edge, min_eq_right (by linarith)]
      rw [he.deriv_eq, (((hasDerivAt_id' x).const_sub 1).const_mul 2).deriv]
      norm_num
  · have eq : (fun t => tent t x) =ᶠ[𝓝 y] fun _ => 2 * edge x := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with t ht
      exact congrArg (fun z : ℝ => 2*z) (min_eq_right (le_of_lt ht))
    unfold D
    rw [eq.deriv_eq, deriv_const]

lemma gradient (x y : ℝ) (hne : y ≠ x) (hdiag : y ≠ 1-x) : gradSq x y = 4 := by
  have eq : tent x = fun t => tent t x := funext fun t => by simp [tent, min_comm]
  unfold gradSq
  rw [eq]
  change D x y ^ 2 + D y x ^ 2 = 4
  have hn : edge x ≠ edge y := by unfold edge; grind
  rcases lt_or_gt_of_ne hn with h | h
  · rw [(slope h).1,(slope h).2]; norm_num
  · rw [(slope h).1,(slope h).2]; norm_num

lemma energy : vol gradSq = 4 := by
  have line (x : ℝ) : (∫ y in (0:ℝ)..1, gradSq x y) = 4 := by
    calc
      _ = ∫ _y in (0:ℝ)..1, (4:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne x, volume.ae_ne (1-x)] with y hy h _ using gradient x y hy h
      _ = _ := by simp
  simp [vol, line]

def approx (u : ℝ) (x y : ℝ) := u * tent x y
def Galerkin (u : ℝ) := ∀ v : ℝ, vol (fun x y => (u*v)*gradSq x y) = vol (approx v)

lemma scale (u : ℝ) (f : ℝ → ℝ → ℝ) : vol (fun x y => u*f x y) = u * vol f := by
  unfold vol
  simp_rw [intervalIntegral.integral_const_mul]

def Claims : Prop :=
  tent (1/2) (1/2) = 1 ∧
  (∀ t ∈ Icc (0:ℝ) 1, tent 0 t = 0 ∧ tent 1 t = 0 ∧ tent t 0 = 0 ∧ tent t 1 = 0) ∧
  (∀ x y, y ≠ x → y ≠ 1-x → gradSq x y = 4) ∧ vol gradSq = 4 ∧ vol tent = 1/3 ∧
  (∀ u, Galerkin u ↔ u = 1/12) ∧
  approx (1/12) (1/2) (1/2) = 1/12 ∧ vol (approx (1/12)) = 1/36

theorem certificate : Claims := by
  have peak : tent (1/2) (1/2) = 1 := by norm_num [tent,edge]
  refine ⟨peak, ?_, gradient, energy, volume_tent, ?_, ?_, ?_⟩
  · intro t ht
    have hp : 0 ≤ edge t := le_min ht.1 (sub_nonneg.mpr ht.2)
    simp [tent, show edge 0 = 0 by norm_num [edge], show edge 1 = 0 by norm_num [edge],
      min_eq_left hp, min_eq_right hp]
  · intro u
    unfold Galerkin approx
    simp_rw [scale, energy, volume_tent]
    exact ⟨fun h => by linarith [h 1], by rintro rfl v; ring⟩
  · rw [approx, peak, mul_one]
  · unfold approx
    rw [scale,volume_tent]; norm_num

end
end Arche.Lessons.Astra.AnaPiecesComputation3.Tent
