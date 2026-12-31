import Mathlib

namespace Arche.Lessons.Astra.GeoEight4.Zeros
open MeasureTheory Set
open scoped Real Matrix
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 8)
abbrev M := Matrix (Fin 8) (Fin 8) ℝ

def ft (f : X → ℝ) (u : X) : ℂ :=
  ∫ x : X, Complex.exp (-(2 * π * Complex.I) * ↑(inner ℝ u x)) * f x

def positiveTransform (f : X → ℝ) : Prop :=
  ∀ x, (ft f x).im = 0 ∧ 0 ≤ (ft f x).re

def Magic (g : X → ℝ) : Prop :=
  Continuous g ∧
  (∃ C : ℝ, ∀ x, |g x| ≤ C * Real.exp (-(√2 * π) * ‖x‖) ∧
    ‖ft g x‖ ≤ C * Real.exp (-(√2 * π) * ‖x‖)) ∧
  (∀ x, √2 ≤ ‖x‖ → g x ≤ 0) ∧ positiveTransform g ∧
  g 0 = 8640/π ∧ (ft g 0).re = 8640/π

def lattice (A : M) : Set X :=
  {x | ∃ m : Fin 8 → ℤ, ∀ i, x i = (A *ᵥ fun j => (m j : ℝ)) i}

def dual (L : Set X) : Set X := {y | ∀ x ∈ L, ∃ k : ℤ, inner ℝ x y = k}

def E8 : Set X := {x |
  ((∀ i, ∃ a : ℤ, x i = a) ∨ ∀ i, ∃ a : ℤ, x i = 1/2 + (a : ℝ)) ∧
  ∃ k : ℤ, ∑ i, x i = 2 * (k : ℝ)}

def E8Facts : Prop :=
  (∃ A : M, |A.det| = 1 ∧ E8 = lattice A) ∧
  (∀ x ∈ E8, ∃ k : ℤ, ‖x‖^2 = 2 * (k : ℝ)) ∧
  ∀ m : ℕ, 1 ≤ m → {x ∈ E8 | ‖x‖^2 = 2 * (m : ℝ)}.ncard =
    240 * ∑ d ∈ m.divisors, d^3

/-- The equality implication of the lattice bound in dimension eight. -/
def EqualityCase : Prop :=
  ∀ f : X → ℝ, Continuous f →
    (∃ C : ℝ, ∀ x, |f x| ≤ C / (1 + ‖x‖)^9 ∧ ‖ft f x‖ ≤ C / (1 + ‖x‖)^9) →
    ∀ r : ℝ, 0 < r → (∀ x, r ≤ ‖x‖ → f x ≤ 0) → positiveTransform f →
    0 < (ft f 0).re → ∀ A : M, A.det ≠ 0 →
    (∀ x ∈ lattice A, x ≠ 0 → r ≤ ‖x‖) →
    |A.det| = (ft f 0).re / f 0 →
    (∀ x ∈ lattice A, x ≠ 0 → f x = 0) ∧ (∀ y ∈ dual (lattice A), y ≠ 0 → ft f y = 0)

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

private lemma shell (m : ℕ) (hm : 1 ≤ m) (he : E8Facts) :
    ∃ y ∈ E8, ‖y‖^2 = 2 * (m : ℝ) := by
  have h : 0 < ∑ d ∈ m.divisors, d^3 := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, by norm_num⟩
  have hc : 0 < {x ∈ E8 | ‖x‖^2 = 2 * (m : ℝ)}.ncard := by
    rw [he.2.2 m hm]
    positivity
  exact Set.nonempty_of_ncard_ne_zero hc.ne'

theorem certificate (g : X → ℝ) (hg : Magic g)
    (radial : ∀ x y : X, ‖x‖ = ‖y‖ → g x = g y ∧ ft g x = ft g y)
    (eqCase : EqualityCase) (he : E8Facts) (hd : dual E8 = E8) :
    (∀ x ∈ E8, x ≠ 0 → g x = 0 ∧ ft g x = 0) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ x : X, ‖x‖^2 = 2 * (m : ℝ) → g x = 0 ∧ ft g x = 0 := by
  obtain ⟨cont, ⟨C, hC⟩, hs, hp, h0, h0'⟩ := hg
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0).1
  have bound (x : X) : C * Real.exp (-(√2 * π) * ‖x‖) ≤ C * 4^9 / (1 + ‖x‖)^9 := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay (norm_nonneg x)) hc
  obtain ⟨A, hA, eA⟩ := he.1
  have minlen (x : X) (hx : x ∈ lattice A) (hn : x ≠ 0) : √2 ≤ ‖x‖ := by
    obtain ⟨k, hk⟩ := he.2.1 x (eA.symm ▸ hx)
    have hpos : 0 < (k : ℝ) := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]
    have hk' : 1 ≤ k := by exact_mod_cast hpos
    have hk'' : (1:ℝ) ≤ k := by exact_mod_cast hk'
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩
  have zeros := eqCase g cont
    ⟨C * 4^9, fun x => ⟨(hC x).1.trans (bound x), (hC x).2.trans (bound x)⟩⟩
    (√2) (by positivity) hs hp (by rw [h0']; positivity) A
    (abs_pos.mp (by rw [hA]; norm_num)) minlen
    (by rw [hA, h0, h0', div_self (by positivity)])
  rw [← eA, hd] at zeros
  refine ⟨fun x hx hn => ⟨zeros.1 x hx hn, zeros.2 x hx hn⟩, ?_⟩
  intro m hm x hx
  obtain ⟨y, hy, hy'⟩ := shell m hm he
  have hn : y ≠ 0 := by
    have h : 0 < (m : ℝ) := by exact_mod_cast hm
    rintro rfl
    simp at hy'
    linarith
  have hxy : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp (hx.trans hy'.symm)
  obtain ⟨e, e'⟩ := radial x y hxy
  exact ⟨e.trans (zeros.1 y hy hn), e'.trans (zeros.2 y hy hn)⟩

end
end Arche.Lessons.Astra.GeoEight4.Zeros
