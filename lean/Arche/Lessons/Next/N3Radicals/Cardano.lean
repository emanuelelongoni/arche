import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# The formula for the cubic from an expression in its roots

Certifies `fld.radical.cardano.proof`. The larger field is `L`; the numbers `ω`, `p`, `q` of `K` are
written in `L` with `algebraMap K L`.
-/

namespace Arche.Lessons.Next.N3Radicals.Cardano

open Polynomial

section Steps

variable {L : Type*} [Field L] {w p q x₁ x₂ x₃ : L}

/-- The three elementary symmetric values of the roots. -/
theorem vieta (h : (X ^ 3 + C p * X + C q : L[X]) = (X - C x₁) * (X - C x₂) * (X - C x₃)) :
    x₁ + x₂ + x₃ = 0 ∧ x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = p ∧ x₁ * x₂ * x₃ = -q := by
  have r : (X - C x₁) * (X - C x₂) * (X - C x₃) = X ^ 3 - C (x₁ + x₂ + x₃) * X ^ 2
      + C (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * X - C (x₁ * x₂ * x₃) := by
    simp only [map_add, map_mul]; ring
  rw [r] at h
  have c0 := congrArg (fun P : L[X] => P.coeff 0) h
  have c1 := congrArg (fun P : L[X] => P.coeff 1) h
  have c2 := congrArg (fun P : L[X] => P.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c0 c1 c2
  norm_num at c0 c1 c2
  exact ⟨by linear_combination c2, c1.symm, by rw [c0, neg_neg]⟩

/-- Step 1. The three formulas, multiplied by 3, and the product `uv`. -/
theorem step1 (hw : w ^ 2 + w + 1 = 0) (s : x₁ + x₂ + x₃ = 0)
    (t : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = p) {u v : L} (hu : u = x₁ + w * x₂ + w ^ 2 * x₃)
    (hv : v = x₁ + w ^ 2 * x₂ + w * x₃) :
    u + v = 3 * x₁ ∧ w ^ 2 * u + w * v = 3 * x₂ ∧ w * u + w ^ 2 * v = 3 * x₃ ∧
      u * v = -3 * p := by
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have w4 : w ^ 4 = w := by linear_combination w * w3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : u + v = 2 * x₁ - x₂ - x₃ := by rw [hu, hv]; linear_combination (x₂ + x₃) * hw
    rw [this]; linear_combination -s
  · have : w ^ 2 * u + w * v = -x₁ + 2 * x₂ - x₃ := by
      rw [hu, hv]; linear_combination x₁ * hw + 2 * x₂ * w3 + x₃ * w4 + x₃ * hw
    rw [this]; linear_combination -s
  · have : w * u + w ^ 2 * v = -x₁ - x₂ + 2 * x₃ := by
      rw [hu, hv]; linear_combination x₁ * hw + 2 * x₃ * w3 + x₂ * w4 + x₂ * hw
    rw [this]; linear_combination -s
  · have : u * v = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
      rw [hu, hv]
      linear_combination (x₁ * x₂ + x₁ * x₃) * hw + (x₂ ^ 2 + x₃ ^ 2) * w3
        + x₂ * x₃ * w4 + x₂ * x₃ * hw
    rw [this]; linear_combination (x₁ + x₂ + x₃) * s - 3 * t

/-- Step 2. The sum of the cubes, from the three factors of `u³ + v³`. -/
theorem step2 (hw : w ^ 2 + w + 1 = 0) (n : x₁ * x₂ * x₃ = -q) {u v : L}
    (h1 : u + v = 3 * x₁) (h2 : w ^ 2 * u + w * v = 3 * x₂) (h3 : w * u + w ^ 2 * v = 3 * x₃) :
    u ^ 3 + v ^ 3 = -27 * q := by
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have f : u ^ 3 + v ^ 3 = (u + v) * (u + w * v) * (u + w ^ 2 * v) := by
    linear_combination (-(u ^ 2 * v) - u * v ^ 2 * w) * hw - (v ^ 3 + u * v ^ 2 * 0) * w3
  have f1 : u + w * v = 3 * w ^ 2 * x₃ := by
    linear_combination w ^ 2 * h3 - (u + w * v) * w3
  have f2 : u + w ^ 2 * v = 3 * w * x₂ := by linear_combination w * h2 - u * w3
  rw [f, h1, f1, f2]
  linear_combination 27 * x₁ * x₂ * x₃ * w3 + 27 * n

/-- A cube root of `b³` is `b`, `ωb` or `ω²b`. -/
theorem cube_roots (hw : w ^ 2 + w + 1 = 0) {a b : L} (h : a ^ 3 = b ^ 3) :
    ∃ k : Fin 3, a = w ^ (k : ℕ) * b := by
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have : (a - b) * ((a - w * b) * (a - w ^ 2 * b)) = 0 := by
    linear_combination h + (-(a ^ 2 * b) + a * b ^ 2 * w) * hw + (a * b ^ 2 - b ^ 3) * w3
      - (a * b ^ 2) * w3
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨0, by simpa [sub_eq_zero] using h⟩
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨1, by simpa [sub_eq_zero] using h⟩
  · exact ⟨2, by simpa [sub_eq_zero] using h⟩

/-- Step 3, the last part: `u'³ = u³` and `v'³ = v³`. Then `u' = ωᵏu` and `v' = ω⁻ᵏv`, where `ω⁻ᵏ` is
written `(ω²)ᵏ`. -/
theorem same_factor (hw : w ^ 2 + w + 1 = 0) {u v u' v' : L} (hu : u' ^ 3 = u ^ 3)
    (hv : v' ^ 3 = v ^ 3) (hp : u' * v' = u * v) :
    ∃ k : Fin 3, u' = w ^ (k : ℕ) * u ∧ v' = (w ^ 2) ^ (k : ℕ) * v := by
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have w0 : w ≠ 0 := fun e => by rw [e] at w3; norm_num at w3
  by_cases h0 : u = 0
  · have hu' : u' = 0 := by rw [h0] at hu; simpa using hu
    obtain ⟨k, hk⟩ := cube_roots (w := w ^ 2) (by linear_combination hw + w * w3) hv
    exact ⟨k, by rw [hu', h0, mul_zero], hk⟩
  · obtain ⟨k, hk⟩ := cube_roots hw hu
    refine ⟨k, hk, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (k : ℕ) w0) h0)
    have e : w ^ (k : ℕ) * (w ^ 2) ^ (k : ℕ) = 1 := by
      rw [← mul_pow, ← pow_succ', w3, one_pow]
    rw [← hk, hp, hk]
    linear_combination -(u * v) * e

/-- The three expressions of the formula. -/
def three (w u v : L) : Fin 3 → L :=
  ![1 / 3 * (u + v), 1 / 3 * (w ^ 2 * u + w * v), 1 / 3 * (w * u + w ^ 2 * v)]

/-- For `k = 1` the three expressions are `x₃, x₁, x₂`; for `k = 2` do this twice. -/
theorem turn (hw : w ^ 2 + w + 1 = 0) (u v : L) (k : Fin 3) :
    ∃ e : Equiv.Perm (Fin 3), three w (w ^ (k : ℕ) * u) ((w ^ 2) ^ (k : ℕ) * v) = three w u v ∘ e := by
  have w3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have one (u v : L) : three w (w * u) (w ^ 2 * v) = three w u v ∘ (finRotate 3).symm := by
    funext i
    fin_cases i
    · change 1 / 3 * (w * u + w ^ 2 * v) = 1 / 3 * (w * u + w ^ 2 * v); rfl
    · change 1 / 3 * (w ^ 2 * (w * u) + w * (w ^ 2 * v)) = 1 / 3 * (u + v)
      linear_combination 1 / 3 * (u + v) * w3
    · change 1 / 3 * (w * (w * u) + w ^ 2 * (w ^ 2 * v)) = 1 / 3 * (w ^ 2 * u + w * v)
      linear_combination 1 / 3 * w * v * w3
  fin_cases k
  · exact ⟨1, by simp⟩
  · exact ⟨_, by simpa using one u v⟩
  · refine ⟨(finRotate 3).symm * (finRotate 3).symm, ?_⟩
    have := one (w * u) (w ^ 2 * v)
    rw [one u v] at this
    have e1 : w ^ 2 * u = w * (w * u) := by ring
    have e2 : (w ^ 2) ^ 2 * v = w ^ 2 * (w ^ 2 * v) := by ring
    change three w (w ^ 2 * u) ((w ^ 2) ^ 2 * v) = _
    rw [e1, e2, this]; rfl

/-- If `u` and `v` are exchanged, the first formula stays the same and the other two are exchanged. -/
theorem exchange (u v : L) : three w v u = three w u v ∘ Equiv.swap 1 2 := by
  funext i
  fin_cases i
  · change 1 / 3 * (v + u) = 1 / 3 * (u + v); ring
  · change 1 / 3 * (w ^ 2 * v + w * u) = 1 / 3 * (w * u + w ^ 2 * v); ring
  · change 1 / 3 * (w * v + w ^ 2 * u) = 1 / 3 * (w ^ 2 * u + w * v); ring

/-- Step 3. -/
theorem step3 (hw : w ^ 2 + w + 1 = 0) {u v u' v' : L} (hp : u' * v' = u * v)
    (hs : u' ^ 3 + v' ^ 3 = u ^ 3 + v ^ 3) :
    ∃ e : Equiv.Perm (Fin 3), three w u' v' = three w u v ∘ e := by
  have prod : (u' ^ 3 - u ^ 3) * (u' ^ 3 - v ^ 3) = 0 := by
    linear_combination u' ^ 3 * hs
      - (u' ^ 2 * v' ^ 2 + u' * v' * (u * v) + u ^ 2 * v ^ 2) * hp
  rcases mul_eq_zero.mp prod with h | h
  · have h1 := sub_eq_zero.mp h
    obtain ⟨k, rfl, rfl⟩ := same_factor hw h1 (by linear_combination hs - h1) hp
    exact turn hw u v k
  · have h1 := sub_eq_zero.mp h
    obtain ⟨k, rfl, rfl⟩ := same_factor (u := v) (v := u) (v' := v') hw h1 (by linear_combination hs - h1)
      (by rw [hp, mul_comm])
    obtain ⟨e, he⟩ := turn hw v u k
    exact ⟨Equiv.swap 1 2 * e, by rw [he, exchange]; rfl⟩

end Steps

/-- `fld.radical.cardano.proof`. "The three roots in some order" is a permutation of the three places.
The last two parts are the formula of Cardano, with `U = u/3` and `V = v/3`. -/
theorem main {K L : Type*} [Field K] [Field L] [Algebra K L] (char : (3 : K) ≠ 0) (ω p q : K)
    (hω : ω ^ 2 + ω + 1 = 0) (x₁ x₂ x₃ : L)
    (h : (X ^ 3 + C p * X + C q : K[X]).map (algebraMap K L) =
      (X - C x₁) * (X - C x₂) * (X - C x₃))
    (w P Q u v : L) (hw : w = algebraMap K L ω) (hP : P = algebraMap K L p)
    (hQ : Q = algebraMap K L q)
    (hu : u = x₁ + w * x₂ + w ^ 2 * x₃) (hv : v = x₁ + w ^ 2 * x₂ + w * x₃) :
    -- (a)
    (u * v = -3 * P ∧ u ^ 3 + v ^ 3 = -27 * Q ∧
      (X ^ 2 + C (27 * Q) * X - C (27 * P ^ 3) : L[X]) = (X - C (u ^ 3)) * (X - C (v ^ 3)) ∧
      x₁ = 1 / 3 * (u + v) ∧ x₂ = 1 / 3 * (w ^ 2 * u + w * v) ∧
      x₃ = 1 / 3 * (w * u + w ^ 2 * v)) ∧
    -- (b)
    (∀ u' v' : L, u' * v' = -3 * P → u' ^ 3 + v' ^ 3 = -27 * Q →
      ∃ e : Equiv.Perm (Fin 3),
        ![1 / 3 * (u' + v'), 1 / 3 * (w ^ 2 * u' + w * v'), 1 / 3 * (w * u' + w ^ 2 * v')] =
          ![x₁, x₂, x₃] ∘ e) ∧
    -- the formula of Cardano, for `u / 3` and `v / 3`
    (x₁ = u / 3 + v / 3 ∧ u / 3 * (v / 3) = -P / 3 ∧
      (X ^ 2 + C Q * X - C (P ^ 3 / 27) : L[X]) = (X - C ((u / 3) ^ 3)) * (X - C ((v / 3) ^ 3))) ∧
    -- and for any two numbers `U` and `V` with these properties
    (∀ U V : L, U * V = -P / 3 →
      (X ^ 2 + C Q * X - C (P ^ 3 / 27) : L[X]) = (X - C (U ^ 3)) * (X - C (V ^ 3)) →
      ∃ e : Equiv.Perm (Fin 3),
        ![U + V, w ^ 2 * U + w * V, w * U + w ^ 2 * V] = ![x₁, x₂, x₃] ∘ e) := by
  have three0 : (3 : L) ≠ 0 := by
    simpa only [map_ofNat] using ((_root_.map_ne_zero (algebraMap K L)).mpr char)
  have hw2 : w ^ 2 + w + 1 = 0 := by
    rw [hw]; simpa using congrArg (algebraMap K L) hω
  have hx : (X ^ 3 + C P * X + C Q : L[X]) = (X - C x₁) * (X - C x₂) * (X - C x₃) := by
    rw [← h, hP, hQ]; simp
  obtain ⟨s, t, n⟩ := vieta hx
  obtain ⟨h1, h2, h3, h4⟩ := step1 hw2 s t hu hv
  have h5 := step2 hw2 n h1 h2 h3
  have quad (a b c d : L) (e1 : a + b = -c) (e2 : a * b = -d) :
      (X ^ 2 + C c * X - C d : L[X]) = (X - C a) * (X - C b) := by
    rw [show c = -(a + b) by rw [e1, neg_neg], show d = -(a * b) by rw [e2, neg_neg]]
    simp only [map_neg, map_add, map_mul]; ring
  have r1 : x₁ = 1 / 3 * (u + v) := by rw [h1]; field_simp
  have r2 : x₂ = 1 / 3 * (w ^ 2 * u + w * v) := by rw [h2]; field_simp
  have r3 : x₃ = 1 / 3 * (w * u + w ^ 2 * v) := by rw [h3]; field_simp
  have b (u' v' : L) (hp : u' * v' = -3 * P) (hs : u' ^ 3 + v' ^ 3 = -27 * Q) :
      ∃ e : Equiv.Perm (Fin 3), three w u' v' = ![x₁, x₂, x₃] ∘ e := by
    obtain ⟨e, he⟩ := step3 hw2 (hp.trans h4.symm) (hs.trans h5.symm)
    refine ⟨e, ?_⟩
    rw [he, r1, r2, r3]; rfl
  have t27 : (27 : L) ≠ 0 := by
    rw [show (27 : L) = 3 ^ 3 by norm_num]; exact pow_ne_zero _ three0
  refine ⟨⟨h4, h5, quad _ _ _ _ (by rw [h5]; ring) ?_, r1, r2, r3⟩, b, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← mul_pow, h4]; ring
  · rw [r1]; ring
  · rw [div_mul_div_comm, h4]
    field_simp
  · refine quad _ _ _ _ ?_ ?_
    · rw [show (u / 3) ^ 3 + (v / 3) ^ 3 = (u ^ 3 + v ^ 3) / 3 ^ 3 by rw [div_pow, div_pow, add_div], h5]
      field_simp; ring
    · rw [show (u / 3) ^ 3 * (v / 3) ^ 3 = (u * v) ^ 3 / (3 ^ 3 * 3 ^ 3) by
        rw [div_pow, div_pow, div_mul_div_comm, mul_pow], h4]
      field_simp; ring
  · intro U V hp hq
    have sum : U ^ 3 + V ^ 3 = -Q := by
      have := congrArg (fun R : L[X] => R.coeff 1) hq
      rw [show (X - C (U ^ 3)) * (X - C (V ^ 3)) =
        X ^ 2 - C (U ^ 3 + V ^ 3) * X + C (U ^ 3 * V ^ 3) by
          simp only [map_add, map_mul]; ring] at this
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      linear_combination this
    obtain ⟨e, he⟩ := b (3 * U) (3 * V)
      (by rw [show 3 * U * (3 * V) = 9 * (U * V) by ring, hp]; field_simp; ring)
      (by linear_combination 27 * sum)
    refine ⟨e, ?_⟩
    rw [← he]
    funext i
    fin_cases i
    · change U + V = 1 / 3 * (3 * U + 3 * V); field_simp
    · change w ^ 2 * U + w * V = 1 / 3 * (w ^ 2 * (3 * U) + w * (3 * V)); field_simp
    · change w * U + w ^ 2 * V = 1 / 3 * (w * (3 * U) + w ^ 2 * (3 * V)); field_simp

end Arche.Lessons.Next.N3Radicals.Cardano
