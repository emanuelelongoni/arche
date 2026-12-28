import Arche.Lessons.Pde.Wave

noncomputable section

open scoped ContDiff ComplexConjugate
open Filter Topology
open Arche.Lessons.Pde.Wave (formula Sol existsSolution)

namespace Arche.Lessons.Astra.AnaGridComputation4.String

def Rule {K : Type} [CommRing K] (r : K) (v : ℕ → ℤ → K) : Prop :=
  ∀ n j, v (n+2) j = 2*v (n+1) j - v n j +
    r^2*(v (n+1) (j+1) - 2*v (n+1) j + v (n+1) (j-1))

def samples (c h k : ℝ) (F G : ℝ → ℝ) (n : ℕ) (j : ℤ) :=
  F (j*h - c*(n*k)) + G (j*h + c*(n*k))

lemma exact_step (c h k : ℝ) (hh : 0 < h) (hr : c*k/h = 1) (F G : ℝ → ℝ) :
    Rule (c*k/h) (samples c h k F G) := by
  rw [hr]
  have e : h = c*k := ((div_eq_one_iff_eq hh.ne').mp hr).symm
  subst h
  intro n j
  unfold samples
  push_cast
  ring_nf

/-- A first row may use the mesh, position and any function of the three
neighbours (left, centre, right). It need not be linear. -/
abbrev Init := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

def run (init : Init) (r h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | 1, x => init h x (f (x-h)) (f x) (f (x+h))
  | n+2, x => 2 * run init r h f (n+1) x - run init r h f n x +
      r^2 * (run init r h f (n+1) (x+h) - 2 * run init r h f (n+1) x +
        run init r h f (n+1) (x-h))

lemma grid (init : Init) (r h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Rule r (fun n j => run init r h f n (x+j*h)) := by
  intro n j
  dsimp only
  rw [run]
  push_cast
  rw [show x+(j+1:ℝ)*h = x+j*h+h by ring, show x+(j-1:ℝ)*h = x+j*h-h by ring]

lemma reach (init : Init) (r h : ℝ) (hh : 0 ≤ h) (f g : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (e : ∀ y, |y-x| ≤ n*h → f y = g y) : run init r h f n x = run init r h g n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rw [run,run,e x (by simp)]
  | one =>
    rw [run, run, e (x-h), e x, e (x+h)] <;> push_cast <;> apply abs_le.mpr <;>
      constructor <;> linarith
  | more n ih jh =>
    have near (a : ℝ) (ha : |a-x| ≤ h) : run init r h f (n+1) a = run init r h g (n+1) a := by
      apply jh
      intro y hy
      apply e
      have := abs_sub_le y a x
      push_cast at *
      linarith
    have old : run init r h f n x = run init r h g n x := by
      apply ih
      intro y hy
      apply e
      push_cast
      linarith
    rw [run, run, old, near x (by simpa), near (x+h), near (x-h)] <;>
      apply abs_le.mpr <;> constructor <;> linarith

def mesh (c r t : ℝ) (n : ℕ) : ℝ := c*t/r/n

def calcAt (init : Init) (c r x t : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  run init r (mesh c r t n) f n x

lemma mesh_spec {c r t : ℝ} (hc : 0 < c) (hr : 1 < r) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) :
    0 < mesh c r t n ∧ n * mesh c r t n = c*t/r ∧ n*(t/n) = t ∧
      c*(t/n)/mesh c r t n = r := by
  have hr' : 0 < r := by linarith
  unfold mesh
  exact ⟨by positivity,by field_simp,by field_simp,by field_simp⟩

lemma zero_run (init : Init) (hz : ∀ h x, init h x 0 0 0 = 0)
    (r h : ℝ) (n : ℕ) (x : ℝ) : run init r h 0 n x = 0 := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rfl
  | one => exact hz h x
  | more n ih jh => rw [run]; simp [ih,jh]

def Failure (init : Init) (c r x t : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∃ X T A B, Sol c f 0 (formula c f 0) X T A B) ∧
    ¬ Tendsto (calcAt init c r x t f) atTop (𝓝 (formula c f 0 x t))

def TooFar (init : Init) (c r x t : ℝ) : Prop :=
  c*t/r < c*t ∧
  (∀ n : ℕ, 0 < n → 0 < mesh c r t n ∧ n * mesh c r t n = c*t/r ∧ n*(t/n) = t ∧
      c*(t/n)/mesh c r t n = r) ∧
  (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
    f (x-c*t) = 1 ∧ (∀ y, |y-x| ≤ c*t/r → f y = 0) ∧
    (∃ X T A B, Sol c f 0 (formula c f 0) X T A B) ∧
    1/2 ≤ formula c f 0 x t ∧
    (∀ n, 0 < n → calcAt init c r x t f n = calcAt init c r x t 0 n) ∧
    ((∀ h z, init h z 0 0 0 = 0) → ∀ n, 0 < n → calcAt init c r x t f n = 0)) ∧
  Failure init c r x t

lemma failure (init : Init) (c r x t : ℝ) (hc : 0 < c) (hr : 1 < r) (ht : 0 < t) :
    TooFar init c r x t := by
  have gap : c*t/r < c*t := div_lt_self (by positivity) hr
  let b : ContDiffBump (x-c*t) :=
    ⟨(c*t-c*t/r)/2, c*t-c*t/r, by linarith, by linarith⟩
  have center : b (x-c*t) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have miss (y : ℝ) (hy : |y-x| ≤ c*t/r) : b y = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    change c*t-c*t/r ≤ _
    linarith [(abs_le.mp hy).1, le_abs_self (y-(x-c*t))]
  have large : 1/2 ≤ formula c b 0 x t := by
    simp [formula, center]
    linarith [b.nonneg' (x+c*t)]
  have same (n : ℕ) (hn : 0 < n) :
      calcAt init c r x t b n = calcAt init c r x t 0 n := by
    obtain ⟨hh,he,_⟩ := mesh_spec hc hr ht hn
    apply reach _ _ _ hh.le
    rw [he]
    exact miss
  have sol := existsSolution (f := b) (g := 0) hc b.contDiff contDiff_const
  refine ⟨gap, fun _ => mesh_spec hc hr ht,
    ⟨b,b.contDiff,b.hasCompactSupport,b.nonneg',center,miss,sol,large,same,
      fun hz n hn => (same n hn).trans (zero_run init hz _ _ _ _)⟩, ?_⟩
  by_cases h : Tendsto (calcAt init c r x t 0) atTop (𝓝 (formula c 0 0 x t))
  · refine ⟨b,b.contDiff,b.hasCompactSupport,sol,fun hb => ?_⟩
    have he := tendsto_nhds_unique (hb.congr' (eventually_atTop.2 ⟨1,same⟩)) h
    simp [formula] at he
    simp [formula] at large
    linarith
  · exact ⟨0, contDiff_const, HasCompactSupport.zero,
      existsSolution hc contDiff_const contDiff_const, h⟩

def phase (θ : ℝ) (j : ℤ) := Complex.exp ((j:ℂ)*θ*Complex.I)

def mode (θ : ℝ) (z : ℂ) (n : ℕ) (j : ℤ) := z^n * phase θ j

def beta (r θ : ℝ) := 1 - r^2*(1-Real.cos θ)

def quad (b : ℝ) (z : ℂ) := z^2-2*b*z+1

lemma adjacent (θ : ℝ) (j : ℤ) :
    phase θ (j+1) + phase θ (j-1) = phase θ j * (2 * Real.cos θ) := by
  unfold phase
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show ((j:ℂ)+1)*θ*Complex.I = j*θ*Complex.I + θ*Complex.I by ring,
      show ((j:ℂ)-1)*θ*Complex.I = j*θ*Complex.I + -(θ:ℂ)*Complex.I by ring,
      Complex.exp_add, Complex.exp_add]
  ring

lemma characteristic (r θ : ℝ) (z : ℂ) :
    Rule (r:ℂ) (mode θ z) ↔ quad (beta r θ) z = 0 := by
  have residual (n : ℕ) (j : ℤ) :
      mode θ z (n+2) j - (2*mode θ z (n+1) j - mode θ z n j +
        (r:ℂ)^2*(mode θ z (n+1) (j+1) - 2*mode θ z (n+1) j + mode θ z (n+1) (j-1))) =
          z^n * phase θ j * quad (beta r θ) z := by
    unfold mode quad beta
    push_cast
    rw [pow_add,pow_add, ← Complex.ofReal_cos]
    linear_combination -(r:ℂ)^2 * z^n * z * adjacent θ j
  constructor
  · intro h
    have e := residual 0 0
    rw [h] at e
    simpa [phase] using e.symm
  · intro h n j
    apply sub_eq_zero.mp
    rw [residual, h, mul_zero]

def TwoRoots (b : ℝ) : Prop :=
  ∃ w : ℂ, w * conj w = 1 ∧ ‖w‖ = 1 ∧ ‖conj w‖ = 1 ∧
    (∀ z : ℂ, quad b z = 0 ↔ z = w ∨ z = conj w) ∧
    (|b| = 1 → w = b ∧ conj w = b) ∧
    (|b| < 1 → w ≠ conj w)

lemma roots (b : ℝ) (lo : -1 ≤ b) (hi : b ≤ 1) : TwoRoots b := by
  let a := Real.arccos b
  let w := Complex.exp (a*Complex.I)
  have hc : conj w = Complex.exp (-(a:ℂ)*Complex.I) := by
    simp [w, ← Complex.exp_conj]
  have prod : w * conj w = 1 := by
    rw [hc]
    unfold w
    rw [← Complex.exp_add]
    simp
  have sum : w + conj w = 2 * b := by
    rw [hc]
    have h : Complex.cos a = b := by
      rw [← Complex.ofReal_cos, Real.cos_arccos lo hi]
    rw [Complex.cos] at h
    unfold w
    linear_combination 2 * h
  have norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨w,prod,norm,by simpa using norm,?_,?_,?_⟩
  · intro z
    have e : quad b z = (z-w)*(z-conj w) := by
      unfold quad
      linear_combination z*sum - prod
    rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  · intro hb
    have sq : (b:ℂ)^2 = 1 := by
      exact_mod_cast (show b^2 = 1 by rw [← sq_abs,hb,one_pow])
    have e : w = (b:ℂ) := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination w*sum - prod + sq
    rw [e,Complex.conj_ofReal]
    exact ⟨rfl,rfl⟩
  · intro hb eq
    have e : w = (b:ℂ) := by linear_combination sum/2 + eq/2
    rw [e,Complex.norm_real,Real.norm_eq_abs] at norm
    exact hb.ne norm

lemma stability (r θ : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    (-1 ≤ beta r θ ∧ beta r θ ≤ 1) ∧ TwoRoots (beta r θ) ∧
    ∀ z, Rule (r:ℂ) (mode θ z) → ‖z‖ = 1 := by
  have h : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have lo : -1 ≤ beta r θ := by
    have le : r^2*(1-Real.cos θ) ≤ 1*2 :=
      mul_le_mul (by nlinarith) (by linarith [Real.neg_one_le_cos θ]) h zero_le_one
    unfold beta
    linarith
  have hi : beta r θ ≤ 1 := sub_le_self _ (mul_nonneg (sq_nonneg _) h)
  have pair := roots _ lo hi
  refine ⟨⟨lo,hi⟩,pair,fun z hz => ?_⟩
  obtain ⟨w,_,h₁,h₂,H,_⟩ := pair
  rcases (H z).mp ((characteristic r θ z).mp hz) with rfl | rfl
  · exact h₁
  · exact h₂

theorem certificate :
    (∀ c h k : ℝ, 0 < c → 0 < h → c*k/h = 1 → ∀ F G, Rule (c*k/h) (samples c h k F G)) ∧
    (∀ init r h f x, Rule r (fun n j => run init r h f n (x+j*h))) ∧
    (∀ init r (h : ℝ), 0 ≤ h → ∀ f g n x, (∀ y, |y-x| ≤ (n:ℕ)*h → f y = g y) →
      run init r h f n x = run init r h g n x) ∧
    (∀ init c r x t, 0 < c → 1 < r → 0 < t → TooFar init c r x t) ∧
    (∀ (r θ : ℝ) z, Rule (r:ℂ) (mode θ z) ↔ quad (beta r θ) z = 0) ∧
    (∀ r θ : ℝ, 0 < r → r ≤ 1 →
      (-1 ≤ beta r θ ∧ beta r θ ≤ 1) ∧ TwoRoots (beta r θ) ∧
      ∀ z, Rule (r:ℂ) (mode θ z) → ‖z‖ = 1) :=
  ⟨fun c h k _ => exact_step c h k, grid, reach, failure, characteristic, stability⟩

end Arche.Lessons.Astra.AnaGridComputation4.String
