import Mathlib

namespace Arche.Lessons.Astra.GeoEight2.Packing
open MeasureTheory Set Filter Topology
open scoped Real Matrix
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 8)
abbrev M := Matrix (Fin 8) (Fin 8) ℝ

def separated (P : Set X) : Prop := P.Pairwise fun x y => 2 ≤ dist x y
def ratio (P : Set X) (R : ℝ) : ℝ := ((P ∩ Metric.closedBall 0 R).ncard : ℝ) / R^8
def density (P : Set X) := limsup (ratio P) atTop
def V := volume.real (Metric.ball (0 : X) 1)

def ft (f : X → ℝ) (u : X) : ℂ :=
  ∫ x : X, Complex.exp (-(2 * π * Complex.I) * ↑(inner ℝ u x)) * f x

def positiveTransform (f : X → ℝ) : Prop :=
  ∀ x, (ft f x).im = 0 ∧ 0 ≤ (ft f x).re

/-- The properties used from the magic-function theorem. -/
def Magic : Prop :=
  ∃ g : X → ℝ, Continuous g ∧
    (∃ C : ℝ, ∀ x, |g x| ≤ C * Real.exp (-(√2 * π) * ‖x‖) ∧
      ‖ft g x‖ ≤ C * Real.exp (-(√2 * π) * ‖x‖)) ∧
    (∀ x, √2 ≤ ‖x‖ → g x ≤ 0) ∧ positiveTransform g ∧
    g 0 = 8640/π ∧ (ft g 0).re = 8640/π

/-- Cohn and Elkies in dimension eight. -/
def LinearBound : Prop :=
  ∀ f : X → ℝ, Continuous f →
    (∃ C : ℝ, ∀ x, |f x| ≤ C / (1 + ‖x‖)^9 ∧ ‖ft f x‖ ≤ C / (1 + ‖x‖)^9) →
    ∀ r : ℝ, 0 < r → (∀ x, r ≤ ‖x‖ → f x ≤ 0) → positiveTransform f →
    0 < (ft f 0).re → ∀ P : Set X, separated P →
      density P ≤ V * (r/2)^8 * f 0 / (ft f 0).re

def E8 : Set X := {x |
  ((∀ i, ∃ a : ℤ, x i = a) ∨ ∀ i, ∃ a : ℤ, x i = 1/2 + (a : ℝ)) ∧
  ∃ k : ℤ, ∑ i, x i = 2 * (k : ℝ)}

def scaled := (fun x : X => √2 • x) '' E8

def lattice (A : M) : Set X :=
  {x | ∃ m : Fin 8 → ℤ, ∀ i, x i = (A *ᵥ fun j => (m j : ℝ)) i}

def E8Facts : Prop :=
  (∃ A : M, |A.det| = 1 ∧ E8 = lattice A) ∧
  ∀ x ∈ E8, ∃ k : ℤ, ‖x‖^2 = 2 * (k : ℝ)

def LatticeDensity : Prop :=
  ∀ A : M, A.det ≠ 0 → separated (lattice A) →
    Tendsto (ratio (lattice A)) atTop (𝓝 (V / |A.det|))

private lemma unitVolume : V = π^4/24 := by
  rw [V, Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp)]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ π^4 / 24)]

private lemma decay {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(√2 * π) * t) * (1+t)^9 ≤ 4^9 := by
  let a := √2 * π * t / 9
  have hc : 3 ≤ √2 * π := by
    have h : 1 ≤ √2 := by norm_num
    nlinarith [Real.pi_gt_three]
  have h : 1+t ≤ 4 * Real.exp a := by
    have he := Real.add_one_le_exp a
    unfold a at *
    nlinarith
  have he : Real.exp a ^ 9 = Real.exp (√2 * π * t) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    unfold a
    push_cast
    ring
  calc
    _ ≤ Real.exp (-(√2 * π) * t) * (4 * Real.exp a)^9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = _ := by
      rw [mul_pow, he, mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel,
        Real.exp_zero, mul_one]

private lemma upper (hm : Magic) (hb : LinearBound) :
    ∀ P, separated P → density P ≤ π^4/384 := by
  obtain ⟨g, hg, ⟨C, hC⟩, hs, hp, h0, h0'⟩ := hm
  have hc : 0 ≤ C := by simpa [h0] using (abs_nonneg _).trans (hC 0).1
  have bound (x : X) : C * Real.exp (-(√2 * π) * ‖x‖) ≤ C * 4^9 / (1 + ‖x‖)^9 := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay (norm_nonneg x)) hc
  intro P hP
  refine (hb g hg ⟨C * 4^9, fun x => ⟨(hC x).1.trans (bound x), (hC x).2.trans (bound x)⟩⟩
    (√2) (by positivity) hs hp (by rw [h0']; positivity) P hP).trans_eq ?_
  rw [unitVolume, h0, h0', div_pow, show (√2)^8 = 16 by
    rw [show 8 = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
  have := Real.pi_pos
  field_simp
  ring

private lemma sub_mem {A : M} {x y : X} (hx : x ∈ lattice A) (hy : y ∈ lattice A) :
    x-y ∈ lattice A := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m-n, fun i => ?_⟩
  simp only [PiLp.sub_apply, hm, hn, Pi.sub_apply, Int.cast_sub]
  rw [← Pi.sub_def, Matrix.mulVec_sub]
  rfl

private lemma scale (A : M) : (fun x : X => √2 • x) '' lattice A = lattice (√2 • A) := by
  ext x
  constructor
  · rintro ⟨y, ⟨m, hm⟩, rfl⟩
    exact ⟨m, fun i => by simp [Matrix.smul_mulVec, hm]⟩
  · rintro ⟨m, hm⟩
    refine ⟨WithLp.toLp 2 (A *ᵥ fun j => (m j : ℝ)), ⟨m, fun _ => rfl⟩, ?_⟩
    ext i
    simp [hm, Matrix.smul_mulVec]

theorem certificate (hm : Magic) (hb : LinearBound) (he : E8Facts) (hd : LatticeDensity) :
    (∀ P, separated P → density P ≤ π^4/384) ∧ separated scaled ∧
    Tendsto (ratio scaled) atTop (𝓝 (π^4/384)) ∧ density scaled = π^4/384 := by
  obtain ⟨⟨A, hA, eA⟩, even⟩ := he
  have hs : separated scaled := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have ne : x-y ≠ 0 := sub_ne_zero.mpr (fun e => hxy (by rw [e]))
    obtain ⟨k, hk⟩ := even (x-y) (by rw [eA] at hx hy ⊢; exact sub_mem hx hy)
    have hpos : 0 < (k : ℝ) := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr ne)]
    have hk' : 1 ≤ k := by exact_mod_cast hpos
    have hk'' : (1:ℝ) ≤ k := by exact_mod_cast hk'
    have hnorm : √2 ≤ ‖x-y‖ := (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm.le.trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have det : |(√2 • A).det| = 16 := by
    rw [Matrix.det_smul, abs_mul, hA, mul_one, abs_pow, abs_of_nonneg (by positivity),
      Fintype.card_fin, show 8 = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have e : scaled = lattice (√2 • A) := by rw [scaled, eA, scale]
  have ht := hd (√2 • A) (abs_pos.mp (by rw [det]; norm_num)) (e ▸ hs)
  rw [← e, det, unitVolume, show π^4/24/16 = π^4/384 by ring] at ht
  exact ⟨upper hm hb, hs, ht, ht.limsup_eq⟩

end
end Arche.Lessons.Astra.GeoEight2.Packing
