import Mathlib


namespace Arche.Lessons.Astra.ProbLine2.Best

open Set MeasureTheory
open intervalIntegral
noncomputable section

/-- Product of three uniform densities on [-1,1]. -/
def E (f : ℝ → ℝ → ℝ → ℝ) :=
  (∫ x in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ∫ z in (-1:ℝ)..1, f x y z) / 8

def mid (x y z : ℝ) := (min (min x y) z + max (max x y) z) / 2
def avg (x y z : ℝ) := (x+y+z)/3
def loss (x y z b : ℝ) := (x-b)^2 + (y-b)^2 + (z-b)^2

lemma poly (a b A B C D F : ℝ) :
    (∫ t in a..b, A*t^4 + B*t^3 + C*t^2 + D*t + F) =
      A*(b^5-a^5)/5 + B*(b^4-a^4)/4 + C*(b^3-a^3)/3 + D*(b^2-a^2)/2 + F*(b-a) := by
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _)
    only [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_pow,smul_eq_mul]
  rw [intervalIntegral.integral_const_mul D (fun x => x), integral_id]
  norm_num
  ring

lemma pieces (g : ℝ → ℝ) (hg : Continuous g) {x y : ℝ}
    (hx : -1 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (∫ z in (-1:ℝ)..1, g (mid x y z)) =
    (∫ z in (-1:ℝ)..x, g ((z+y)/2)) + (y-x)*g ((x+y)/2) + (∫ z in y..1, g ((x+z)/2)) := by
  let f := fun z => g (mid x y z)
  have hc : Continuous f := hg.comp (by unfold mid; fun_prop : Continuous (fun z => mid x y z))
  have hi := hc.intervalIntegrable (μ := volume)
  rw [← integral_add_adjacent_intervals (hi (-1) y) (hi y 1),
    ← integral_add_adjacent_intervals (hi (-1) x) (hi x y)]
  have he : (∫ _ in x..y, g ((x+y)/2)) = (y-x)*g ((x+y)/2) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [← he]
  congr 1
  · congr 1
    · apply integral_congr
      intro z hz
      rw [uIcc_of_le hx] at hz
      simp [f,mid,min_eq_left h,max_eq_right h,min_eq_right hz.2,max_eq_left (hz.2.trans h)]
    · apply integral_congr
      intro z hz
      rw [uIcc_of_le h] at hz
      simp [f,mid,min_eq_left h,max_eq_right h,min_eq_left hz.1,max_eq_left hz.2]
  · apply integral_congr
    intro z hz
    rw [uIcc_of_le hy] at hz
    simp [f,mid,min_eq_left h,max_eq_right h,min_eq_left (h.trans hz.1),max_eq_right hz.1]

def first (m x y : ℝ) := 2*m - x^2/4 + x/2 + y^2/4 + y/2
def second (x y : ℝ) :=
  -x^3/6 - x^2*y/4 + x^2/4 + x*y^2/4 + x/4 + y^3/6 + y^2/4 - y/4 + 1/6

lemma inner (m : ℝ) {x y : ℝ} (hx : -1 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (∫ z in (-1:ℝ)..1, (m + mid x y z)) = first m x y ∧
    (∫ z in (-1:ℝ)..1, (mid x y z)^2) = second x y := by
  rw [pieces (fun a => m+a) (by fun_prop) hx h hy, pieces (fun a => a^2) (by fun_prop) hx h hy]
  have i1 (a b u : ℝ) : (∫ t in a..b, (m + (t+u)/2)) =
      (b^2-a^2)/4 + (m+u/2)*(b-a) := by
    convert poly a b 0 0 0 (1/2) (m+u/2) using 1
    · apply integral_congr; intro t _; dsimp; ring
    ring
  have i2 (a b u : ℝ) : (∫ t in a..b, ((t+u)/2)^2) =
      (b^3-a^3)/12 + u*(b^2-a^2)/4 + u^2*(b-a)/4 := by
    convert poly a b 0 0 (1/4) (u/2) (u^2/4) using 1
    · apply integral_congr; intro t _; dsimp; ring
    ring
  simp_rw [show ∀ z, x+z = z+x from fun z => add_comm _ _,i1,i2]
  unfold first second
  constructor <;> ring


lemma sorted (g : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry F))
    (hf : ∀ {x y : ℝ}, -1 ≤ x → x ≤ y → y ≤ 1 →
      (∫ z in (-1:ℝ)..1, g (mid x y z)) = F x y)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ y in (-1:ℝ)..1, ∫ z in (-1:ℝ)..1, g (mid x y z)) =
      (∫ y in (-1:ℝ)..x, F y x) + (∫ y in x..1, F x y) := by
  let f := fun y => F (min x y) (max x y)
  have h : Continuous f := hc.comp
    (show Continuous (fun y => (min x y,max x y)) by fun_prop)
  have hi := h.intervalIntegrable (μ := volume)
  trans ∫ y in (-1:ℝ)..1, f y
  · apply integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
    have e : mid x y = mid (min x y) (max x y) := by
      ext z
      simp [mid]
    dsimp only
    rw [e]
    exact hf (le_min hx.1 hy.1) min_le_max (max_le hx.2 hy.2)
  rw [← integral_add_adjacent_intervals (hi (-1) x) (hi x 1)]
  congr 1
  · apply integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp [f,min_eq_right hy.2,max_eq_left hy.2]
  · apply integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp [f,min_eq_left hy.1,max_eq_right hy.1]

lemma outer (m : ℝ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ y in (-1:ℝ)..1, ∫ z in (-1:ℝ)..1, (m + mid x y z)) = 4*m + x^3/3 + x ∧
    (∫ y in (-1:ℝ)..1, ∫ z in (-1:ℝ)..1, (mid x y z)^2) = x^4/3 + 1/3 := by
  rw [sorted (fun a => m+a) (first m) (by unfold Function.uncurry first; fun_prop)
      (fun a b c => (inner m a b c).1) hx,
    sorted (fun a => a^2) second (by unfold Function.uncurry second; fun_prop)
      (fun a b c => (inner m a b c).2) hx]
  have p (a b : ℝ) : (∫ y in a..b, first m y x) =
      -(b^3-a^3)/12 + (b^2-a^2)/4 + (2*m + x^2/4 + x/2)*(b-a) := by
    convert poly a b 0 0 (-1/4) (1/2) (2*m+x^2/4+x/2) using 1
    · apply integral_congr; intro t _; simp only [first]; ring
    ring
  have q (a b : ℝ) : (∫ y in a..b, first m x y) =
      (b^3-a^3)/12 + (b^2-a^2)/4 + (2*m - x^2/4 + x/2)*(b-a) := by
    convert poly a b 0 0 (1/4) (1/2) (2*m-x^2/4+x/2) using 1
    · apply integral_congr; intro t _; simp only [first]; ring
    ring
  have r (a b : ℝ) : (∫ y in a..b, second y x) =
      -(b^4-a^4)/24 + (1-x)*(b^3-a^3)/12 + (x^2+1)*(b^2-a^2)/8 +
      (x^3/6+x^2/4-x/4+1/6)*(b-a) := by
    convert poly a b 0 (-1/6) ((1-x)/4) ((x^2+1)/4) (x^3/6+x^2/4-x/4+1/6) using 1
    · apply integral_congr; intro t _; simp only [second]; ring
    ring
  have s (a b : ℝ) : (∫ y in a..b, second x y) =
      (b^4-a^4)/24 + (1+x)*(b^3-a^3)/12 - (x^2+1)*(b^2-a^2)/8 +
      (-x^3/6+x^2/4+x/4+1/6)*(b-a) := by
    convert poly a b 0 (1/6) ((1+x)/4) (-(x^2+1)/4) (-x^3/6+x^2/4+x/4+1/6) using 1
    · apply integral_congr; intro t _; simp only [second]; ring
    ring
  rw [p,q,r,s]
  constructor <;> ring


lemma quad (f : ℝ → ℝ) (A B C : ℝ) (hf : ∀ t, f t = A*t^2 + B*t + C) :
    (∫ t in (-1:ℝ)..1, f t) = 2*A/3 + 2*C := by
  convert poly (-1) 1 0 0 A B C using 1
  · apply integral_congr; intro t _; simp [hf]
  ring

lemma average (m : ℝ) :
    E (fun x y z => avg (m+x) (m+y) (m+z)) = m ∧
    E (fun x y z => (avg (m+x) (m+y) (m+z)-m)^2) = 1/9 := by
  have a (x y : ℝ) := quad (fun z => avg (m+x) (m+y) (m+z)) 0 (1/3) (m+(x+y)/3)
    (fun z => by unfold avg; ring)
  have b (x : ℝ) := quad (fun y => 2*0/3+2*(m+(x+y)/3)) 0 (2/3) (2*m+2*x/3)
    (fun y => by ring)
  have c := quad (fun x => 2*0/3+2*(2*m+2*x/3)) 0 (4/3) (4*m) (fun x => by ring)
  have e (x y : ℝ) := quad (fun z => (avg (m+x) (m+y) (m+z)-m)^2)
    (1/9) (2*(x+y)/9) ((x+y)^2/9) (fun z => by unfold avg; ring)
  have f (x : ℝ) := quad (fun y => 2*(1/9)/3+2*((x+y)^2/9)) (2/9) (4*x/9)
    (2/27+2*x^2/9) (fun y => by ring)
  have g := quad (fun x => 2*(2/9)/3+2*(2/27+2*x^2/9)) (4/9) 0 (8/27)
    (fun x => by ring)
  unfold E
  simp_rw [a,b,c,e,f,g]
  constructor <;> ring

lemma shift (m x y z : ℝ) : mid (m+x) (m+y) (m+z) = m + mid x y z := by
  unfold mid
  rw [min_add_add_left,min_add_add_left,max_add_add_left,max_add_add_left]
  ring

lemma midrange (m : ℝ) :
    E (fun x y z => mid (m+x) (m+y) (m+z)) = m ∧
    E (fun x y z => (mid (m+x) (m+y) (m+z)-m)^2) = 1/10 := by
  unfold E
  simp_rw [shift,add_sub_cancel_left]
  constructor
  · rw [div_eq_iff (by norm_num : (8:ℝ) ≠ 0)]
    trans ∫ x in (-1:ℝ)..1, (4*m+x^3/3+x)
    · apply integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
      exact (outer m hx).1
    convert poly (-1) 1 0 (1/3) 0 1 (4*m) using 1
    · apply integral_congr; intro x _; dsimp; ring
    ring
  · rw [div_eq_iff (by norm_num : (8:ℝ) ≠ 0)]
    trans ∫ x in (-1:ℝ)..1, (x^4/3+1/3)
    · apply integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
      exact (outer m hx).2
    convert poly (-1) 1 (1/3) 0 0 0 (1/3) using 1
    · apply integral_congr; intro x _; dsimp; ring
    ring

theorem certificate :
    (∫ _ in (-1:ℝ)..1, (1:ℝ)/2) = 1 ∧
    (∫ x in (-1:ℝ)..1, x/2) = 0 ∧
    (∫ x in (-1:ℝ)..1, x^2/2) = 1/3 ∧
    (∀ x y z b, loss x y z b = loss x y z (avg x y z) + 3*(b-avg x y z)^2) ∧
    (∀ m : ℝ, (E (fun x y z => avg (m+x) (m+y) (m+z)) = m ∧
      E (fun x y z => (avg (m+x) (m+y) (m+z)-m)^2) = 1/9) ∧
      (E (fun x y z => mid (m+x) (m+y) (m+z)) = m ∧
      E (fun x y z => (mid (m+x) (m+y) (m+z)-m)^2) = 1/10)) ∧
    (1:ℝ)/10 < 1/9 ∧
    ¬∃ a b c : ℝ, ∀ x y z, mid x y z = a*x + b*y + c*z := by
  refine ⟨?_,?_,?_,?_, fun m => ⟨average m,midrange m⟩,by norm_num,?_⟩
  · norm_num [intervalIntegral.integral_const]
  · rw [intervalIntegral.integral_div,integral_id]; norm_num
  · rw [intervalIntegral.integral_div,integral_pow]; norm_num
  · intros; unfold loss avg; ring
  · rintro ⟨a,b,c,h⟩
    have e := h 1 0 0
    have f := h 0 1 0
    have g := h 1 1 0
    norm_num [mid] at e f g
    linarith

end

end Arche.Lessons.Astra.ProbLine2.Best
