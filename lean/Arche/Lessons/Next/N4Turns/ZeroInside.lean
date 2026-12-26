import Mathlib
import Arche.Lessons.Loops.AlgebraWinding
import Arche.Lessons.Next.N4Turns.Coincidences

/-!
A map of the disc that turns on the rim has a zero inside, and equations with a leading power.
`Degree.Disc` is the closed unit disc and `Degree.boundary` the inclusion of the circle.
-/

open scoped unitInterval Real Topology
noncomputable section
namespace Arche.Lessons.Next.N4Turns.ZeroInside
open Arche.Lessons.Loops Lifting Degree AlgebraWinding

/-- The map `f / |f|`. -/
def unit (f : C(Circle,ℂ)) (h : ∀ z, f z ≠ 0) : C(Circle,Circle) :=
  ⟨fun z => normal (f z) (h z),cn f.continuous h⟩

/-- The number of turns of `f` around `0`: the degree of `f / |f|`. -/
def W (f : C(Circle,ℂ)) (h : ∀ z, f z ≠ 0) : ℤ := degree (unit f h)

lemma normal_congr {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : z = w) : normal z hz = normal w hw := by
  subst h; rfl

lemma W_congr {f g : C(Circle,ℂ)} (hf : ∀ z, f z ≠ 0) (hg : ∀ z, g z ≠ 0) (h : ∀ z, f z = g z) :
    W f hf = W g hg := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

/-- Step 1: with a short leash the owner and the dog do not meet the tree. -/
lemma off {u v : ℂ} (h : ‖v‖ < ‖u‖) (t : I) : u + (t.val : ℂ) * v ≠ 0 := by
  intro H
  have small : ‖(t.val : ℂ) * v‖ ≤ ‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  have := norm_sub_le_norm_add u ((t.val : ℂ) * v)
  rw [H,norm_zero] at this
  linarith

lemma off_left {f g : C(Circle,ℂ)} (h : ∀ z, ‖g z‖ < ‖f z‖) (z : Circle) : f z ≠ 0 := by
  simpa using off (h z) 0
lemma off_sum {f g : C(Circle,ℂ)} (h : ∀ z, ‖g z‖ < ‖f z‖) (z : Circle) : (f + g) z ≠ 0 := by
  simpa using off (h z) 1

/-- Step 1. -/
lemma partA (f g : C(Circle,ℂ)) (h : ∀ z, ‖g z‖ < ‖f z‖) :
    W (f + g) (off_sum h) = W f (off_left h) := by
  have H : (unit f (off_left h)).Homotopic (unit (f + g) (off_sum h)) := by
    refine ⟨⟨⟨fun p => normal (f p.2 + (p.1.val : ℂ) * g p.2) (off (h p.2) p.1),
      cn (by fun_prop) _⟩,?_,?_⟩⟩
    · intro z; exact normal_congr (off (h z) 0) (off_left h z) (by simp)
    · intro z; exact normal_congr (off (h z) 1) (off_sum h z) (by simp)
  exact ((degreeHomotopy _ _).1.mp H).symm

/-- The restriction of a map of the disc to the rim. -/
def rim (F : C(Disc,ℂ)) : C(Circle,ℂ) :=
  ⟨fun z => F (boundary z),by unfold boundary; fun_prop⟩

/-- Step 2. -/
lemma partB (F : C(Disc,ℂ)) (h : ∀ z, rim F z ≠ 0) (turns : W (rim F) h ≠ 0) :
    ∃ z : Disc, ‖z.val‖ < 1 ∧ F z = 0 := by
  -- there is a zero in the closed disc
  have zero : ∃ z, F z = 0 := by
    by_contra! H
    have ext : Extends (unit (rim F) h) :=
      ⟨⟨fun z => normal (F z) (H z),cn F.continuous H⟩,fun _ => rfl⟩
    exact turns ((degreeHomotopy (unit (rim F) h) (unit (rim F) h)).2.1.mp ext)
  -- it does not lie on the rim
  obtain ⟨z,hz⟩ := zero
  refine ⟨z,lt_of_le_of_ne z.property fun n => ?_,hz⟩
  exact h ⟨z.val,mem_sphere_zero_iff_norm.mpr n⟩ hz

/-- A constant factor does not change the degree: `a z ^ n` turns `n` times. -/
lemma power_turns (a : ℂ) (ha : a ≠ 0) (n : ℕ) (f : C(Circle,ℂ)) (hf : ∀ z, f z = a * (z:ℂ) ^ n)
    (h : ∀ z, f z ≠ 0) : W f h = n := by
  have H := compute (unit f h) (a := fun s : I => ell (normal a ha) + (n:ℤ) * s.val) (by fun_prop)
    (fun s => by
      rw [eadd,sectionE,Coincidences.e_int_mul,zpow_natCast]
      apply Subtype.ext
      change a / (‖a‖ : ℂ) * ((lap s : Circle) : ℂ) ^ n = f (lap s) / (‖f (lap s)‖ : ℂ)
      rw [hf,norm_mul,norm_pow,Circle.norm_coe,one_pow,mul_one]
      ring)
  have : ((n:ℤ) : ℝ) = degree (unit f h) := by simpa using H
  exact_mod_cast this.symm

/-- Step 3. -/
lemma partC (n : ℕ) (hn : 1 ≤ n) (c : ℂ) (hc : c ≠ 0) (g : ℂ → ℂ) (cg : Continuous g)
    (lim : Filter.Tendsto (fun z => g z / ((‖z‖ ^ n : ℝ) : ℂ))
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0)) :
    ∃ z, c * z ^ n + g z = 0 := by
  -- a large circle
  obtain ⟨R,R0,small⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖z‖ = R → ‖g z‖ < ‖c‖ * R ^ n := by
    have ev := (Metric.tendsto_nhds.mp lim) ‖c‖ (norm_pos_iff.mpr hc)
    rw [Filter.eventually_comap] at ev
    obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp ev
    refine ⟨max A 1,by positivity,fun z hz => ?_⟩
    have pos : 0 < max A 1 := by positivity
    have := hA _ (le_max_left A 1) z hz
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,hz,
      abs_of_pos (by positivity),div_lt_iff₀ (by positivity)] at this
    exact this
  -- shrink it to the unit disc
  let F : C(Disc,ℂ) := ⟨fun z => c * ((R:ℂ) * z.val) ^ n + g ((R:ℂ) * z.val),by fun_prop⟩
  let f₁ : C(Circle,ℂ) := ⟨fun z => c * ((R:ℂ) * z) ^ n,by fun_prop⟩
  let g₁ : C(Circle,ℂ) := ⟨fun z => g ((R:ℂ) * z),by fun_prop⟩
  have len (z : Circle) : ‖(R:ℂ) * z‖ = R := by simp [abs_of_pos R0]
  have less (z : Circle) : ‖g₁ z‖ < ‖f₁ z‖ := by
    change ‖g ((R:ℂ) * z)‖ < ‖c * ((R:ℂ) * z) ^ n‖
    rw [norm_mul,norm_pow,len]
    exact small _ (len z)
  have h : ∀ z, rim F z ≠ 0 := off_sum less
  have turns : W (rim F) h = n :=
    (partA f₁ g₁ less).trans (power_turns (c * (R:ℂ) ^ n)
      (mul_ne_zero hc (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr R0.ne'))) n f₁
      (fun z => by change c * ((R:ℂ) * z) ^ n = _; ring) _)
  obtain ⟨z,-,hz⟩ := partB F h (by rw [turns]; exact_mod_cast (by omega : n ≠ 0))
  exact ⟨(R:ℂ) * z.val,hz⟩

/-- `top.turns.zero-inside.proof`. -/
theorem zeroInside :
    (∀ (f g : C(Circle,ℂ)), (∀ z, ‖g z‖ < ‖f z‖) →
      ∃ (hfg : ∀ z, (f + g) z ≠ 0) (hf : ∀ z, f z ≠ 0), W (f + g) hfg = W f hf) ∧
    (∀ (F : C(Disc,ℂ)) (h : ∀ z, rim F z ≠ 0), W (rim F) h ≠ 0 →
      ∃ z : Disc, ‖z.val‖ < 1 ∧ F z = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ c : ℂ, c ≠ 0 → ∀ g : ℂ → ℂ, Continuous g →
      Filter.Tendsto (fun z => g z / ((‖z‖ ^ n : ℝ) : ℂ))
        (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) →
      ∃ z, c * z ^ n + g z = 0) :=
  ⟨fun f g h => ⟨off_sum h,off_left h,partA f g h⟩,partB,partC⟩

end Arche.Lessons.Next.N4Turns.ZeroInside
