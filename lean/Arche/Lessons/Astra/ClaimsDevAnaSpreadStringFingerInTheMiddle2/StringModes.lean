import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle2.StringModes
open Real
noncomputable section

def tent (x : ℝ) := if |x| ≤ 1 then 1 - |x| else 0

/-- The d'Alembert solution for the tent released from rest, with c = 2. -/
def motion (x t : ℝ) := (tent (x+2*t) + tent (x-2*t))/2

theorem values : motion 0 (1/4) = 1/2 ∧ motion 0 1 = 0 ∧ motion 6 3 = 1/2 ∧
    motion (1/2) (1/2) = 1/4 := by
  norm_num [motion, tent, abs_of_neg, abs_of_pos]

/-- Fourier coefficient of a unit pluck at a, and the finger rule at b. -/
def coeff (a : ℝ) (n : ℕ) := 2 / (a*(1-a)*π^2) * (sin (n*π*a) / (n:ℝ)^2)

def Heard (a b : ℝ) (n : ℕ) := 0 < n ∧ coeff a n ≠ 0 ∧ sin (n*π*b) = 0

lemma still (n r s : ℕ) (hs : 0 < s) :
    sin (n * π * (r / (s:ℝ))) = 0 ↔ s ∣ n*r := by
  rw [sin_eq_zero_iff]
  have ds : (0:ℝ) < s := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have e : (n:ℝ) * r = (s:ℝ) * k := by
      field_simp at hk
      linarith
    have ei : (n:ℤ) * r = (s:ℤ) * k := by exact_mod_cast e
    have d : (s:ℤ) ∣ (n:ℤ) * r := ⟨k,ei⟩
    exact_mod_cast d
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have e : (n:ℝ) * r = (s:ℝ) * k := by exact_mod_cast hk
    push_cast
    field_simp
    linarith

lemma started {a : ℝ} (ha : 0 < a) (hb : a < 1) {n : ℕ} (hn : 0 < n) :
    coeff a n ≠ 0 ↔ sin (n*π*a) ≠ 0 := by
  have d : a*(1-a)*π^2 ≠ 0 := by have := sub_pos.mpr hb; positivity
  have e : (n:ℝ)^2 ≠ 0 := by positivity
  simp [coeff, mul_eq_zero, div_eq_zero_iff, d, e]

theorem which_survive :
    (∀ n, Heard (1/4) (1/2) n ↔ n % 4 = 2) ∧
    ¬Heard (1/4) (1/2) 1 ∧ Heard (1/4) (1/2) 2 ∧ ¬Heard (1/4) (1/2) 3 ∧
    ¬Heard (1/4) (1/2) 4 ∧ Heard (1/4) (1/2) 6 := by
  have h (n : ℕ) : Heard (1/4) (1/2) n ↔ n % 4 = 2 := by
    by_cases hn : 0 < n
    · have a := still n 1 4 (by decide)
      have b := still n 1 2 (by decide)
      norm_num at a b
      unfold Heard
      rw [started (by norm_num) (by norm_num) hn, ne_eq, a, b]
      omega
    · exact iff_of_false (fun h => hn h.1) (by omega)
  exact ⟨h, by simp only [h]; decide⟩

theorem other_place (n : ℕ) :
    (sin (n*π*(1/5)) = 0 ↔ 5 ∣ n) ∧ (sin (n*π*(2/5)) = 0 ↔ 5 ∣ n) ∧
    ¬ Heard (2/5) (1/5) n := by
  have a := still n 1 5 (by decide)
  have b := still n 2 5 (by decide)
  norm_num at a b
  refine ⟨a, b.trans (by omega), ?_⟩
  rintro ⟨hn, h, hz⟩
  apply (started (by norm_num) (by norm_num) hn).mp h
  exact b.mpr (dvd_mul_of_dvd_left (a.mp hz) _)

def Second (f : ℝ → ℝ) (x d : ℝ) :=
  ∃ g : ℝ → ℝ, (∀ y, HasDerivAt f (g y) y) ∧ HasDerivAt g d x

lemma Second.unique {f : ℝ → ℝ} {x d e : ℝ} (h : Second f x d) (k : Second f x e) :
    d = e := by
  obtain ⟨g,hg,dg⟩ := h
  obtain ⟨j,hj,dj⟩ := k
  obtain rfl : g = j := funext fun y => (hg y).unique (hj y)
  exact dg.unique dj

lemma Second.line {f : ℝ → ℝ} {x a b d : ℝ} (h : Second f (a + b*x) d) :
    Second (fun y => f (a + b*y)) x (d * b^2) := by
  obtain ⟨g,hg,dg⟩ := h
  have arg (y : ℝ) : HasDerivAt (fun z => a + b*z) b y := by
    simpa using (((hasDerivAt_id' y).const_mul b).const_add a)
  refine ⟨fun y => g (a+b*y)*b, fun y => (hg _).comp y (arg y), ?_⟩
  rw [sq, ← mul_assoc]
  exact (dg.comp x (arg x)).mul_const b

lemma Second.scale {f : ℝ → ℝ} {x d : ℝ} (h : Second f x d) (a : ℝ) :
    Second (fun y => a*f y) x (a*d) := by
  obtain ⟨g,hg,dg⟩ := h
  exact ⟨fun y => a*g y, fun y => (hg y).const_mul a, dg.const_mul a⟩

lemma Second.add {f g : ℝ → ℝ} {x d e : ℝ} (h : Second f x d) (k : Second g x e) :
    Second (fun y => f y + g y) x (d+e) := by
  obtain ⟨u,hu,du⟩ := h
  obtain ⟨v,hv,dv⟩ := k
  exact ⟨fun y => u y + v y, fun y => (hu y).add (hv y), du.add dv⟩

def Wave (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, ∃ d, Second (fun y => u y t) x d ∧ Second (u x) t (9*d)

lemma running {f D : ℝ → ℝ} (hf : ∀ y, Second f y (D y))
    {b : ℝ} (hb : b^2 = 9) : Wave (fun x t => f (x+b*t)) := by
  intro x t
  refine ⟨D (x+b*t), ?_, ?_⟩
  · have h := Second.line (a := b*t) (b := 1) (x := x) (hf _)
    simpa [add_comm] using h
  · rw [mul_comm, ← hb]
    exact Second.line (hf _)

lemma halves {f D : ℝ → ℝ} (hf : ∀ y, Second f y (D y)) :
    Wave (fun x t => (f (x+3*t)+f (x-3*t))/2) := by
  intro x t
  obtain ⟨d, hd, hd'⟩ := running hf (b := 3) (by norm_num) x t
  obtain ⟨e, he, he'⟩ := running hf (b := -3) (by norm_num) x t
  refine ⟨(1/2)*(d+e), ?_, ?_⟩
  · simpa only [sub_eq_add_neg, neg_mul, div_eq_mul_inv, one_mul, mul_comm (2:ℝ)⁻¹]
      using (hd.add he).scale (1/2)
  · rw [show 9*((1/2)*(d+e)) = (1/2)*(9*d+9*e) by ring]
    simpa only [sub_eq_add_neg, neg_mul, div_eq_mul_inv, one_mul, mul_comm (2:ℝ)⁻¹]
      using (hd'.add he').scale (1/2)

lemma sine (x : ℝ) : Second sin x (-sin x) :=
  ⟨cos, hasDerivAt_sin, hasDerivAt_cos x⟩

lemma triple (x : ℝ) : Second (fun y => sin (3*y)) x (-9*sin (3*x)) := by
  have h := Second.line (a := 0) (b := 3) (x := x) (sine _)
  rw [zero_add, show -sin (3*x) * (3:ℝ)^2 = -9*sin (3*x) by ring] at h
  simpa using h

lemma wrong (x t : ℝ) :
    Second (fun y => sin (3*y)*sin (3*t)) x (-9*sin (3*x)*sin (3*t)) ∧
    Second (fun y => sin (3*x)*sin (3*y)) t (-9*sin (3*x)*sin (3*t)) := by
  constructor
  · simpa only [mul_comm (sin (3*t))] using (triple x).scale (sin (3*t))
  · rw [show -9*sin (3*x)*sin (3*t) = sin (3*x)*(-9*sin (3*t)) by ring]
    exact (triple t).scale _

theorem which_motions :
    Wave (fun x t => exp (x-3*t)) ∧ ¬Wave (fun x t => sin (3*x)*sin (3*t)) ∧
    Wave (fun x t => sin x * cos (3*t)) ∧ Wave (fun x t => x^2+9*t^2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h (x : ℝ) : Second exp x (exp x) := ⟨exp, hasDerivAt_exp, hasDerivAt_exp x⟩
    simpa [sub_eq_add_neg] using running h (b := -3) (by norm_num)
  · intro h
    obtain ⟨d,hx,ht⟩ := h (π/6) (π/6)
    have a := hx.unique (wrong _ _).1
    have b := ht.unique (wrong _ _).2
    rw [show 3*(π/6) = π/2 by ring, sin_pi_div_two] at a b
    linarith
  · have e : (fun x t : ℝ => sin x * cos (3*t)) =
        (fun x t : ℝ => (sin (x+3*t)+sin (x-3*t))/2) := by
      funext x t
      rw [sin_add, sin_sub]
      ring
    rw [e]
    exact halves (D := fun x => -sin x) sine
  · have e : (fun x t : ℝ => x^2+9*t^2) =
        (fun x t : ℝ => ((x+3*t)^2+(x-3*t)^2)/2) := by funext x t; ring
    rw [e]
    apply halves (D := fun _ => 2) (f := fun x => x^2)
    intro x
    refine ⟨fun y => 2*y, ?_, ?_⟩
    · intro y
      simpa using! (hasDerivAt_id' y).pow 2
    · simpa using (hasDerivAt_id' x).const_mul 2

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle2.StringModes
