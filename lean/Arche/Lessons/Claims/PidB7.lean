import Mathlib

/-!
Smaller claims of the reading `dev.mod.grid.integers.smallest-parallelogram` and its drills:
integer matrices with square `-5I`, their areas `det (v, Mv)`, and ideals of `ℤ[t]`.
-/

namespace Arche.Lessons.Claims.PidB7

open Matrix Polynomial

/-- `det (v, Mv)`: the determinant of the matrix with the columns `v` and `Mv`. -/
def area (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : ℤ :=
  (!![v 0, (M *ᵥ v) 0; v 1, (M *ᵥ v) 1]).det

/-- Similarity over `ℤ`: `P M P⁻¹ = N` with `P` invertible over `ℤ`. -/
def SimZ (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ P : (Matrix (Fin 2) (Fin 2) ℤ)ˣ,
    (P : Matrix (Fin 2) (Fin 2) ℤ) * M * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = N

def A : Matrix (Fin 2) (Fin 2) ℤ := !![0, -5; 1, 0]
def B : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -3; 2, 1]

lemma area_eq (a b c d : ℤ) (v : Fin 2 → ℤ) :
    area !![a, b; c, d] v = v 0 * (c * v 0 + d * v 1) - (a * v 0 + b * v 1) * v 1 := by
  simp [area, det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma area_A (v : Fin 2 → ℤ) : area A v = v 0 ^ 2 + 5 * v 1 ^ 2 := by
  rw [A, area_eq]; ring

lemma area_B (v : Fin 2 → ℤ) : area B v = 2 * v 0 ^ 2 + 2 * v 0 * v 1 + 3 * v 1 ^ 2 := by
  rw [B, area_eq]; ring

lemma area_cols (M P : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) (N : Matrix (Fin 2) (Fin 2) ℤ)
    (h : N * P = P * M) : area N (P *ᵥ v) = P.det * area M v := by
  have h1 : N *ᵥ (P *ᵥ v) = P *ᵥ (M *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
  have h2 : !![(P *ᵥ v) 0, (P *ᵥ (M *ᵥ v)) 0; (P *ᵥ v) 1, (P *ᵥ (M *ᵥ v)) 1]
      = P * !![v 0, (M *ᵥ v) 0; v 1, (M *ᵥ v) 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold area
  rw [h1, h2, det_mul]

/-- m2. If `det P = ±1`, then `det (Pv, P M P⁻¹ P v) = det P * det (v, Mv)`. -/
theorem m2 (M P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1 ∨ P.det = -1) (v : Fin 2 → ℤ) :
    area (P * M * P⁻¹) (P *ᵥ v) = P.det * area M v := by
  apply area_cols
  have hu : IsUnit P.det := Int.isUnit_iff.2 hP
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hu, Matrix.mul_one]

lemma sq_emod5 (x : ℤ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

lemma sim_area {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : SimZ M N) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ v, ∃ w, area N w = ε * area M v := by
  obtain ⟨P, hP⟩ := h
  refine ⟨(P : Matrix (Fin 2) (Fin 2) ℤ).det, ?_, fun v => ⟨(P : Matrix _ _ ℤ) *ᵥ v, ?_⟩⟩
  · exact Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)
  · apply area_cols
    rw [← hP, Matrix.mul_assoc _ (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ), Units.inv_mul, Matrix.mul_one]

lemma area_one_zero (a b c d : ℤ) : area !![a, b; c, d] ![1, 0] = c := by
  rw [area_eq]; simp

lemma residue_A {a b c d : ℤ} (h : SimZ !![a, b; c, d] A) (h5 : ¬ (5 : ℤ) ∣ c) :
    c % 5 = 1 ∨ c % 5 = 4 := by
  obtain ⟨ε, hε, hv⟩ := sim_area h
  obtain ⟨w, hw⟩ := hv ![1, 0]
  rw [area_one_zero, area_A] at hw
  have h1 := sq_emod5 (w 0)
  rcases hε with rfl | rfl <;> omega

lemma residue_B {a b c d : ℤ} (h : SimZ !![a, b; c, d] B) (h5 : ¬ (5 : ℤ) ∣ c) :
    c % 5 = 2 ∨ c % 5 = 3 := by
  obtain ⟨ε, hε, hv⟩ := sim_area h
  obtain ⟨w, hw⟩ := hv ![1, 0]
  rw [area_one_zero, area_B] at hw
  have h2 : 2 * (ε * c) = (2 * w 0 + w 1) ^ 2 + 5 * w 1 ^ 2 := by rw [← hw]; ring
  have h1 := sq_emod5 (2 * w 0 + w 1)
  rcases hε with rfl | rfl <;> omega

lemma SimZ.of {M N P Q : Matrix (Fin 2) (Fin 2) ℤ} (h1 : P * Q = 1) (h2 : Q * P = 1)
    (h : P * M * Q = N) : SimZ M N :=
  ⟨⟨P, Q, h1, h2⟩, h⟩

lemma SimZ.trans {M N K : Matrix (Fin 2) (Fin 2) ℤ} (h1 : SimZ M N) (h2 : SimZ N K) :
    SimZ M K := by
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  refine ⟨Q * P, ?_⟩
  rw [← hQ, ← hP, _root_.mul_inv_rev]
  simp only [Units.val_mul, Matrix.mul_assoc]

lemma sim_shift (a b c k : ℤ) :
    SimZ !![a, b; c, -a] !![a + k * c, b - 2 * a * k - c * k ^ 2; c, -(a + k * c)] := by
  apply SimZ.of (P := !![1, k; 0, 1]) (Q := !![1, -k; 0, 1])
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma sim_swap (a b c : ℤ) : SimZ !![a, b; c, -a] !![-a, c; b, - -a] := by
  apply SimZ.of (P := !![0, 1; 1, 0]) (Q := !![0, 1; 1, 0])
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sim_neg (a b c : ℤ) : SimZ !![a, b; c, -a] !![a, -b; -c, -a] := by
  apply SimZ.of (P := !![1, 0; 0, -1]) (Q := !![1, 0; 0, -1])
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sim_refl (M : Matrix (Fin 2) (Fin 2) ℤ) : SimZ M M :=
  ⟨1, by simp⟩

lemma small_pos (a b c : ℤ) (h : a ^ 2 + b * c = -5) (hc : c = 1 ∨ c = 2)
    (ha1 : -c ≤ 2 * a) (ha2 : 2 * a < c) :
    SimZ !![a, b; c, -a] A ∨ SimZ !![a, b; c, -a] B := by
  rcases hc with rfl | rfl
  · have ha : a = 0 := by omega
    subst ha
    have hb : b = -5 := by omega
    subst hb
    left
    have : (!![0, -5; 1, -0] : Matrix (Fin 2) (Fin 2) ℤ) = A := by simp [A]
    rw [this]; exact sim_refl _
  · have ha : a = -1 ∨ a = 0 := by omega
    rcases ha with rfl | rfl
    · have hb : b = -3 := by omega
      subst hb
      right
      have : (!![-1, -3; 2, - -1] : Matrix (Fin 2) (Fin 2) ℤ) = B := by simp [B]
      rw [this]; exact sim_refl _
    · exfalso; omega

lemma classify_aux (n : ℕ) : ∀ a b c : ℤ, c.natAbs = n → a ^ 2 + b * c = -5 →
    SimZ !![a, b; c, -a] A ∨ SimZ !![a, b; c, -a] B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn h
    have hc0 : c ≠ 0 := by
      intro hc
      subst hc
      nlinarith [sq_nonneg a]
    -- bring `a` near to `0`
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -|c| ≤ 2 * (a + k * c) ∧ 2 * (a + k * c) < |c| := by
      have hm : 0 < 2 * |c| := by
        have := abs_pos.2 hc0; omega
      have e := Int.emod_add_mul_ediv (2 * a + |c|) (2 * |c|)
      have l := Int.emod_nonneg (2 * a + |c|) (ne_of_gt hm)
      have u := Int.emod_lt_of_pos (2 * a + |c|) hm
      set q := (2 * a + |c|) / (2 * |c|) with hq
      rcases abs_choice c with hc | hc
      · refine ⟨-q, ?_, ?_⟩ <;> rw [hc] at e l u ⊢ <;> nlinarith
      · refine ⟨q, ?_, ?_⟩ <;> rw [hc] at e l u ⊢ <;> nlinarith
    have hs := sim_shift a b c k
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, a' = a + k * c := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℤ, b' = b - 2 * a * k - c * k ^ 2 := ⟨_, rfl⟩
    rw [← ha', ← hb'] at hs
    rw [← ha'] at hk1 hk2
    have h' : a' ^ 2 + b' * c = -5 := by
      rw [ha', hb']; linear_combination h
    suffices SimZ !![a', b'; c, -a'] A ∨ SimZ !![a', b'; c, -a'] B by
      rcases this with t | t
      · exact Or.inl (hs.trans t)
      · exact Or.inr (hs.trans t)
    by_cases h3 : 3 ≤ |c|
    · have hlt : b'.natAbs < n := by
        have e1 : |b'| * |c| = a' ^ 2 + 5 := by
          rw [← abs_mul]
          have : b' * c = -(a' ^ 2 + 5) := by linarith
          rw [this, abs_neg, abs_of_nonneg]
          positivity
        have e2 : 4 * a' ^ 2 ≤ |c| ^ 2 := by
          nlinarith [abs_nonneg c]
        have e3 : |b'| < |c| := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_le_mul_of_nonneg_right hcon (abs_nonneg c)]
        rw [← hn]
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at e3
        exact_mod_cast e3
      have h'' : (-a') ^ 2 + c * b' = -5 := by linear_combination h'
      have hsw := sim_swap a' b' c
      rcases ih _ hlt (-a') c b' rfl h'' with t | t
      · exact Or.inl (hsw.trans t)
      · exact Or.inr (hsw.trans t)
    · have hpos := abs_pos.2 hc0
      rcases abs_choice c with hc | hc
      · exact small_pos a' b' c h' (by omega) (by omega) (by omega)
      · have hcc : (-c = 1 ∨ -c = 2) := by omega
        by_cases he : 2 * a' = c
        · -- here `c = -2` and `a' = -1`
          have h1 : c = -2 := by
            rcases hcc with t | t
            · omega
            · omega
          have h2 : a' = -1 := by omega
          subst h1 h2
          have hb : b' = 3 := by omega
          subst hb
          right
          have hsn := sim_neg (-1) 3 (-2)
          have : (!![-1, -3; - -2, - -1] : Matrix (Fin 2) (Fin 2) ℤ) = B := by simp [B]
          rwa [this] at hsn
        · have hsn := sim_neg a' b' c
          have h'' : a' ^ 2 + (-b') * (-c) = -5 := by linear_combination h'
          rcases small_pos a' (-b') (-c) h'' hcc (by omega) (by omega) with t | t
          · exact Or.inl (hsn.trans t)
          · exact Or.inr (hsn.trans t)

lemma classify (a b c : ℤ) (h : a ^ 2 + b * c = -5) :
    SimZ !![a, b; c, -a] A ∨ SimZ !![a, b; c, -a] B :=
  classify_aux _ a b c rfl h

lemma sim_A_of_residue (a b c : ℤ) (h : a ^ 2 + b * c = -5) (hc : c % 5 = 1 ∨ c % 5 = 4) :
    SimZ !![a, b; c, -a] A := by
  rcases classify a b c h with t | t
  · exact t
  · have := residue_B t (by omega); omega

lemma sim_B_of_residue (a b c : ℤ) (h : a ^ 2 + b * c = -5) (hc : c % 5 = 2 ∨ c % 5 = 3) :
    SimZ !![a, b; c, -a] B := by
  rcases classify a b c h with t | t
  · have := residue_A t (by omega); omega
  · exact t

lemma square_entry {a b c : ℤ}
    (h : !![a, b; c, -a] * !![a, b; c, -a] = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    a ^ 2 + b * c = -5 := by
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  rw [pow_two]; exact this

/-- m6. The rule modulo 5, and `5` does not divide both `b` and `c`. -/
theorem m6 (a b c : ℤ)
    (h : !![a, b; c, -a] * !![a, b; c, -a] = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    (¬ (5 : ℤ) ∣ c → ((c % 5 = 1 ∨ c % 5 = 4) → SimZ !![a, b; c, -a] A) ∧
        ((c % 5 = 2 ∨ c % 5 = 3) → SimZ !![a, b; c, -a] B)) ∧
      ¬ ((5 : ℤ) ∣ b ∧ (5 : ℤ) ∣ c) := by
  have h' := square_entry h
  refine ⟨fun _ => ⟨sim_A_of_residue a b c h', sim_B_of_residue a b c h'⟩, ?_⟩
  rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 5)
  have ha2 : (5 : ℤ) ∣ a ^ 2 := by
    refine ⟨-1 - 5 * s * t, ?_⟩
    rw [hs, ht] at h'
    linear_combination h'
  obtain ⟨r, hr⟩ := hp.dvd_of_dvd_pow ha2
  rw [hs, ht, hr] at h'
  have h2 : 5 * (r ^ 2 + s * t) = -1 := by
    have : (5 : ℤ) * (5 * (r ^ 2 + s * t)) = 5 * -1 := by linear_combination h'
    exact mul_left_cancel₀ (by norm_num) this
  omega

/-- m1. The two areas are `x² + 5y²` and `2x² + 2xy + 3y²`; the second is never `1`. -/
theorem m1 (x y : ℤ) :
    area A ![x, y] = x ^ 2 + 5 * y ^ 2 ∧
      area B ![x, y] = 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 ∧
      2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 ≠ 1 := by
  refine ⟨by simp [area_A], by simp [area_B], fun h => ?_⟩
  have h2 : (2 * x + y) ^ 2 + 5 * y ^ 2 = 2 := by linear_combination 2 * h
  have hy : y = 0 := by
    have h1 : y ^ 2 < 1 := by nlinarith [sq_nonneg (2 * x + y)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by nlinarith [sq_nonneg y])
  subst hy
  have h3 : x ^ 2 < 1 := by nlinarith
  have h4 : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by nlinarith [sq_nonneg x])
  subst h4
  simp at h2

lemma no_gen (p r : ℤ) (hp : Prime p) :
    ¬ ∃ g : ℤ[X], Ideal.span {C p, X - C r} = Ideal.span {g} := by
  rintro ⟨g, hg⟩
  have h1 : g ∣ C p := by
    rw [← Ideal.mem_span_singleton, ← hg]
    exact Ideal.subset_span (by simp)
  have h2 : g ∣ X - C r := by
    rw [← Ideal.mem_span_singleton, ← hg]
    exact Ideal.subset_span (by simp)
  have hC : (C p : ℤ[X]) ≠ 0 := by simpa using hp.ne_zero
  have hd : g.natDegree = 0 := by
    have := natDegree_le_of_dvd h1 hC
    rw [natDegree_C] at this
    omega
  obtain ⟨n, rfl⟩ := natDegree_eq_zero.1 hd
  have hn : IsUnit n := by
    have := (C_dvd_iff_dvd_coeff _ _).1 h2 1
    rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero] at this
    exact isUnit_of_dvd_one this
  have htop : Ideal.span {C n} = (⊤ : Ideal ℤ[X]) :=
    Ideal.span_singleton_eq_top.2 (isUnit_C.2 hn)
  rw [htop] at hg
  have h3 : (1 : ℤ[X]) ∈ Ideal.span {C p, X - C r} := by
    rw [hg]; trivial
  obtain ⟨f, k, hfk⟩ := Ideal.mem_span_pair.1 h3
  have h4 := congrArg (eval r) hfk
  simp at h4
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨f.eval r, by rw [mul_comm]; exact h4.symm⟩)

lemma prime2 : Prime (2 : ℤ) := Int.prime_two
lemma prime3 : Prime (3 : ℤ) := Int.prime_three

lemma no_gen_2_t1 : ¬ ∃ g : ℤ[X], Ideal.span {2, X + 1} = Ideal.span {g} := by
  have := no_gen 2 (-1) prime2
  simpa [map_ofNat] using this

lemma no_gen_2_t : ¬ ∃ g : ℤ[X], Ideal.span {2, X} = Ideal.span {g} := by
  have := no_gen 2 0 prime2
  simpa [map_ofNat] using this

lemma no_gen_3_t1 : ¬ ∃ g : ℤ[X], Ideal.span {3, X + 1} = Ideal.span {g} := by
  have := no_gen 3 (-1) prime3
  simpa [map_ofNat] using this

/-- m3. The ideal `(2, t + 1)` of `ℤ[t]` has no single generator. -/
theorem m3 : ¬ ∃ g : ℤ[X], Ideal.span {2, X + 1} = Ideal.span {g} := no_gen_2_t1

/-- m4. `A` and `B` are each similar over `ℤ` to their transposes. -/
theorem m4 : SimZ A Aᵀ ∧ SimZ B Bᵀ := by
  constructor
  · apply SimZ.of (P := !![0, 1; 1, 0]) (Q := !![0, 1; 1, 0])
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · apply SimZ.of (P := !![0, 1; 1, 1]) (Q := !![-1, 1; 1, 0])
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]

/-- m5. The form `2x² + xy + 3y²` takes `2` only at `±(1, 0)` and `3` only at `±(0, 1)`. -/
theorem m5 (x y : ℤ) :
    (2 * x ^ 2 + x * y + 3 * y ^ 2 = 2 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0)) ∧
      (2 * x ^ 2 + x * y + 3 * y ^ 2 = 3 ↔ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)) := by
  have key : 2 * x ^ 2 + x * y + 3 * y ^ 2 ≤ 3 → -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
    intro h
    have hy : y ^ 2 ≤ 1 := by
      have : 23 * y ^ 2 ≤ 24 := by nlinarith [sq_nonneg (4 * x + y)]
      omega
    have hx : x ^ 2 ≤ 1 := by
      have : 23 * x ^ 2 ≤ 36 := by nlinarith [sq_nonneg (6 * y + x)]
      omega
    have h1 := abs_le_abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 1) (le_refl (1 : ℤ))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  constructor
  · constructor
    · intro h
      obtain ⟨a, b, c, d⟩ := key (by omega)
      interval_cases x <;> interval_cases y <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · constructor
    · intro h
      obtain ⟨a, b, c, d⟩ := key (by omega)
      interval_cases x <;> interval_cases y <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- m7. There are no integers with `2x² + 2xy + 3y² = 6`. -/
theorem m7 : ¬ ∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 6 := by
  rintro ⟨x, y, h⟩
  have h2 : (2 * x + y) ^ 2 + 5 * y ^ 2 = 12 := by linear_combination 2 * h
  have hy : y ^ 2 ≤ 2 := by
    have : 5 * y ^ 2 ≤ 12 := by nlinarith [sq_nonneg (2 * x + y)]
    omega
  have hy1 : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
  have hz : (2 * x + y) ^ 2 ≤ 12 := by nlinarith [sq_nonneg y]
  have hz1 : -3 ≤ 2 * x + y ∧ 2 * x + y ≤ 3 := by constructor <;> nlinarith
  obtain ⟨a, b⟩ := hy1
  obtain ⟨c, d⟩ := hz1
  have hx1 : -2 ≤ x := by omega
  have hx2 : x ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> omega

/-- m8. The ideals `(2, t)` and `(3, t + 1)` of `ℤ[t]` have no single generator. -/
theorem m8 : (¬ ∃ g : ℤ[X], Ideal.span {2, X} = Ideal.span {g}) ∧
    (¬ ∃ g : ℤ[X], Ideal.span {3, X + 1} = Ideal.span {g}) :=
  ⟨no_gen_2_t, no_gen_3_t1⟩

/-- three-areas. `M² = -5I` and the areas at `(1,0)`, `(1,1)`, `(0,1)` are `3, 2, 3`;
the images are `(2,3)`, `(-1,1)`, `(-3,-2)`. -/
theorem three_areas :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![2, -3; 3, -2];
    M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (M *ᵥ ![1, 0] = ![2, 3] ∧ M *ᵥ ![1, 1] = ![-1, 1] ∧ M *ᵥ ![0, 1] = ![-3, -2]) ∧
      (area M ![1, 0] = 3 ∧ area M ![1, 1] = 2 ∧ area M ![0, 1] = 3) := by
  decide

lemma not_sim_A_of {a b c d : ℤ} (h5 : ¬ (5 : ℤ) ∣ c) (h1 : c % 5 ≠ 1) (h4 : c % 5 ≠ 4) :
    ¬ SimZ !![a, b; c, d] A := fun h => by
  rcases residue_A h h5 with t | t
  exacts [h1 t, h4 t]

/-- class-of-the-first. All five matrices have square `-5I`; exactly the first, third and fifth
are similar over `ℤ` to `A`; and the statements about the values of the two forms. -/
theorem class_of_the_first :
    let M0 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 5; -1, 0];
    let M1 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -3; 3, -2];
    let M2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -9; 1, -2];
    let M3 : Matrix (Fin 2) (Fin 2) ℤ := !![3, -7; 2, -3];
    let M4 : Matrix (Fin 2) (Fin 2) ℤ := !![5, -5; 6, -5];
    (∀ M ∈ [M0, M1, M2, M3, M4], M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (SimZ M0 A ∧ ¬ SimZ M1 A ∧ SimZ M2 A ∧ ¬ SimZ M3 A ∧ SimZ M4 A) ∧
    (∀ a b c d : ℤ, area !![a, b; c, d] ![1, 0] = c) ∧
    ((∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 1) ∧ (∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 6) ∧
      (¬ ∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 6) ∧
      (¬ ∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 1)) ∧
    ((∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 2) ∧
      (∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 3) ∧
      (¬ ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 2) ∧ (¬ ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 3)) ∧
    (∀ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 6 → (2 * x + y) ^ 2 + 5 * y ^ 2 = 12) := by
  intro M0 M1 M2 M3 M4
  have no23 : ∀ n : ℤ, (n = 2 ∨ n = 3) → ¬ ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = n := by
    rintro n hn ⟨x, y, h⟩
    have := sq_emod5 x
    omega
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, area_one_zero,
    ⟨⟨1, 0, by norm_num⟩, ⟨1, 1, by norm_num⟩, m7, ?_⟩,
    ⟨⟨1, 0, by norm_num⟩, ⟨0, 1, by norm_num⟩, no23 2 (Or.inl rfl), no23 3 (Or.inr rfl)⟩,
    fun x y h => by linear_combination 2 * h⟩
  · decide
  · exact sim_A_of_residue 0 5 (-1) (by norm_num) (by decide)
  · exact not_sim_A_of (by decide) (by decide) (by decide)
  · exact sim_A_of_residue 2 (-9) 1 (by norm_num) (by decide)
  · exact not_sim_A_of (by decide) (by decide) (by decide)
  · exact sim_A_of_residue 5 (-5) 6 (by norm_num) (by decide)
  · rintro ⟨x, y, h⟩
    exact (m1 x y).2.2 h

lemma trace_form (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    ∃ a b c : ℤ, M = !![a, b; c, -a] ∧ a ^ 2 + b * c = -5 := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have htr : M 1 1 = -M 0 0 := by
    by_contra hne
    have hs : M 0 0 + M 1 1 ≠ 0 := by omega
    have h01 : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_right hs
    rw [h01, zero_mul, add_zero] at e00
    nlinarith [mul_self_nonneg (M 0 0)]
  refine ⟨M 0 0, M 0 1, M 1 0, ?_, by rw [pow_two]; exact e00⟩
  rw [← htr]
  exact Matrix.eta_fin_two M

/-- one-area-given. Such an `M` with an area `-7` is similar over `ℤ` to `B` and not to `A`; such
an `M` exists; `x² + 5y²` is never `±7`, and the second form is `7` at `(1,1)`. -/
theorem one_area_given :
    (∀ (M : Matrix (Fin 2) (Fin 2) ℤ), M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) →
      ∀ v : Fin 2 → ℤ, area M v = -7 → SimZ M B ∧ ¬ SimZ M A) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ, M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      ∃ v : Fin 2 → ℤ, area M v = -7) ∧
    (∀ x y : ℤ, x ^ 2 + 5 * y ^ 2 ≠ 7 ∧ x ^ 2 + 5 * y ^ 2 ≠ -7) ∧
    area B ![1, 1] = 7 ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℤ), M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ N : Matrix (Fin 2) (Fin 2) ℤ, (N = A ∨ N = B) ∧
        Set.range (area M) = Set.range (fun w => ε * area N w)) ∧
    (∀ v : Fin 2 → ℤ, area A v = v 0 ^ 2 + 5 * v 1 ^ 2) ∧
    (∀ v : Fin 2 → ℤ, area B v = 2 * v 0 ^ 2 + 2 * v 0 * v 1 + 3 * v 1 ^ 2) := by
  have values : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ, SimZ M N →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Set.range (area M) = Set.range (fun w => ε * area N w) := by
    rintro M N ⟨P, hP⟩
    have hd : (P : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (P : Matrix (Fin 2) (Fin 2) ℤ).det = -1 :=
      Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)
    have hc : ∀ v, area N ((P : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)
        = (P : Matrix (Fin 2) (Fin 2) ℤ).det * area M v := fun v => by
      apply area_cols
      rw [← hP, Matrix.mul_assoc _ (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ), Units.inv_mul,
        Matrix.mul_one]
    have hsq : (P : Matrix (Fin 2) (Fin 2) ℤ).det * (P : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rcases hd with h | h <;> rw [h] <;> norm_num
    refine ⟨_, hd, ?_⟩
    ext n
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨(P : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v, ?_⟩
      show _ * area N _ = _
      rw [hc, ← mul_assoc, hsq, one_mul]
    · rintro ⟨w, rfl⟩
      refine ⟨(↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w, ?_⟩
      have := hc ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w)
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
      show _ = _ * area N w
      rw [this, ← mul_assoc, hsq, one_mul]
  have all : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ),
      M * M = (-5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ N : Matrix (Fin 2) (Fin 2) ℤ, (N = A ∨ N = B) ∧
        Set.range (area M) = Set.range (fun w => ε * area N w) := by
    intro M hM
    obtain ⟨a, b, c, rfl, h⟩ := trace_form M hM
    rcases classify a b c h with t | t
    · obtain ⟨ε, hε, e⟩ := values _ _ t
      exact ⟨ε, hε, A, Or.inl rfl, e⟩
    · obtain ⟨ε, hε, e⟩ := values _ _ t
      exact ⟨ε, hε, B, Or.inr rfl, e⟩
  have no7 : ∀ x y : ℤ, x ^ 2 + 5 * y ^ 2 ≠ 7 ∧ x ^ 2 + 5 * y ^ 2 ≠ -7 := by
    intro x y
    have := sq_emod5 x
    have h1 := sq_nonneg x
    have h2 := sq_nonneg y
    constructor <;> omega
  refine ⟨?_, ⟨!![-1, 3; -2, 1], by decide, ![1, -1], by decide⟩, no7, by decide, all, area_A, area_B⟩
  intro M hM v hv
  have hA : ¬ SimZ M A := by
    intro h
    obtain ⟨ε, hε, hw⟩ := sim_area h
    obtain ⟨w, hw⟩ := hw v
    rw [hv, area_A] at hw
    have := no7 (w 0) (w 1)
    rcases hε with rfl | rfl <;> omega
  refine ⟨?_, hA⟩
  obtain ⟨a, b, c, rfl, h⟩ := trace_form M hM
  exact (classify a b c h).resolve_left hA

lemma A_B_over_Q :
    let P : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, -1 / 2; 0, 1];
    let Q : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 0, 1];
    P * Q = 1 ∧ Q * P = 1 ∧ P * A.map (Int.cast) * Q = B.map (Int.cast) := by
  intro P Q
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [P, Q, A, B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma not_sim_A_B : ¬ SimZ A B := by
  intro h
  have hB : SimZ B A := by
    obtain ⟨P, hP⟩ := h
    refine ⟨P⁻¹, ?_⟩
    rw [← hP, inv_inv]
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have := residue_A (a := -1) (b := -3) (c := 2) (d := 1) hB (by decide)
  omega

/-- clear-the-denominators. Lines 1 to 3 are valid for integer matrices of every size and every common
denominator `N` (the last part); line 4 is
not: `A` and `B` are similar over `ℚ`, with whole `Q = 2P` of determinant not `±1`, but they are
not similar over `ℤ`. -/
theorem clear_the_denominators :
    (∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℤ) (P : (Matrix (Fin n) (Fin n) ℚ)ˣ),
      (P : Matrix (Fin n) (Fin n) ℚ) * X.map (Int.cast) * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℚ)
        = Y.map (Int.cast) →
      ∃ (N : ℕ) (Q : Matrix (Fin n) (Fin n) ℤ), 1 ≤ N ∧
        Q.map (Int.cast) = (N : ℚ) • (P : Matrix (Fin n) (Fin n) ℚ) ∧
        IsUnit (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) ∧
        (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) * X.map (Int.cast)
          * (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ)⁻¹ = Y.map (Int.cast)) ∧
    ((∃ (P : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (Q : Matrix (Fin 2) (Fin 2) ℤ),
        (P : Matrix (Fin 2) (Fin 2) ℚ) * A.map (Int.cast) * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℚ)
          = B.map (Int.cast) ∧
        Q.map (Int.cast) = (2 : ℚ) • (P : Matrix (Fin 2) (Fin 2) ℚ) ∧
        Q.det ≠ 1 ∧ Q.det ≠ -1) ∧ ¬ SimZ A B) ∧
    (∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℤ) (P : (Matrix (Fin n) (Fin n) ℚ)ˣ),
      (P : Matrix (Fin n) (Fin n) ℚ) * X.map (Int.cast) * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℚ)
        = Y.map (Int.cast) →
      ∀ N : ℕ, 1 ≤ N → (∀ i j, ((P : Matrix (Fin n) (Fin n) ℚ) i j).den ∣ N) →
      ∃ Q : Matrix (Fin n) (Fin n) ℤ,
        Q.map (Int.cast) = (N : ℚ) • (P : Matrix (Fin n) (Fin n) ℚ) ∧
        IsUnit (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) ∧
        (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) * X.map (Int.cast)
          * (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ)⁻¹ = Y.map (Int.cast)) := by
  have key : ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℤ) (P : (Matrix (Fin n) (Fin n) ℚ)ˣ),
      (P : Matrix (Fin n) (Fin n) ℚ) * X.map (Int.cast) * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℚ)
        = Y.map (Int.cast) →
      ∀ N : ℕ, 1 ≤ N → (∀ i j, ((P : Matrix (Fin n) (Fin n) ℚ) i j).den ∣ N) →
      ∃ Q : Matrix (Fin n) (Fin n) ℤ,
        Q.map (Int.cast) = (N : ℚ) • (P : Matrix (Fin n) (Fin n) ℚ) ∧
        IsUnit (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) ∧
        (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ) * X.map (Int.cast)
          * (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ)⁻¹ = Y.map (Int.cast) := by
    intro n X Y P h N hN hdvd
    let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      ((P : Matrix (Fin n) (Fin n) ℚ) i j).num * (N / ((P : Matrix (Fin n) (Fin n) ℚ) i j).den : ℕ)
    have hQ : Q.map (Int.cast) = (N : ℚ) • (P : Matrix (Fin n) (Fin n) ℚ) := by
      ext i j
      have hd : (((P : Matrix (Fin n) (Fin n) ℚ) i j).den : ℚ) ≠ 0 := by
        exact_mod_cast Rat.den_nz _
      simp only [Q, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd i j) hd]
      conv_rhs => rw [← Rat.num_div_den ((P : Matrix (Fin n) (Fin n) ℚ) i j)]
      ring
    have hN0 : (N : ℚ) ≠ 0 := by
      have : N ≠ 0 := by omega
      exact_mod_cast this
    have hR : (Q.map (Int.cast) : Matrix (Fin n) (Fin n) ℚ)
        * ((N : ℚ)⁻¹ • (↑P⁻¹ : Matrix (Fin n) (Fin n) ℚ)) = 1 := by
      rw [hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hN0, one_smul,
        Units.mul_inv]
    refine ⟨Q, hQ, IsUnit.of_mul_eq_one _ hR, ?_⟩
    rw [Matrix.inv_eq_right_inv hR, hQ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ hN0, one_smul]
    exact h
  refine and_assoc.mp ⟨?_, key⟩
  constructor
  · intro n X Y P h
    let N : ℕ := ∏ i, ∏ j, ((P : Matrix (Fin n) (Fin n) ℚ) i j).den
    have hN : 1 ≤ N := by
      apply Finset.one_le_prod
      intro i _
      apply Finset.one_le_prod
      intro j _
      exact Nat.one_le_iff_ne_zero.2 (Rat.den_nz _)
    have hdvd : ∀ i j, ((P : Matrix (Fin n) (Fin n) ℚ) i j).den ∣ N := fun i j =>
      dvd_trans (Finset.dvd_prod_of_mem (fun j => ((P : Matrix (Fin n) (Fin n) ℚ) i j).den)
        (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i => ∏ j, ((P : Matrix (Fin n) (Fin n) ℚ) i j).den)
          (Finset.mem_univ i))
    obtain ⟨Q, hQ⟩ := key n X Y P h N hN hdvd
    exact ⟨N, Q, hN, hQ⟩
  · refine ⟨?_, not_sim_A_B⟩
    obtain ⟨h1, h2, h3⟩ := A_B_over_Q
    refine ⟨⟨_, _, h1, h2⟩, !![1, -1; 0, 2], h3, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    · decide
    · decide

/-- one-generator. `(t, t²)`, `(2t, 3t)` and `(3, 5)` have a single generator; `(2, t)` and
`(3, t + 1)` do not. -/
theorem one_generator :
    (¬ ∃ g : ℤ[X], Ideal.span {2, X} = Ideal.span {g}) ∧
    Ideal.span {X, X ^ 2} = Ideal.span {(X : ℤ[X])} ∧
    Ideal.span {2 * X, 3 * X} = Ideal.span {(X : ℤ[X])} ∧
    (¬ ∃ g : ℤ[X], Ideal.span {3, X + 1} = Ideal.span {g}) ∧
    Ideal.span {3, 5} = Ideal.span {(1 : ℤ[X])} ∧
    ((X : ℤ[X]).Monic ∧ (X + 1 : ℤ[X]).Monic) ∧
    (∀ g : ℤ[X], Ideal.span {2, X} = Ideal.span {g} → g ∣ 2 ∧ g ∣ X ∧ (g = 1 ∨ g = -1)) ∧
    (∀ g : ℤ[X], Ideal.span {3, X + 1} = Ideal.span {g} → g ∣ 3 ∧ g ∣ X + 1 ∧ (g = 1 ∨ g = -1)) ∧
    (∀ f ∈ Ideal.span {(2 : ℤ[X]), X}, (2 : ℤ) ∣ f.coeff 0) ∧
    (∀ f ∈ Ideal.span {(3 : ℤ[X]), X + 1}, (3 : ℤ) ∣ f.eval (-1)) := by
  have gen : ∀ (p : ℤ) (q g : ℤ[X]), p ≠ 0 → q.Monic → Ideal.span {C p, q} = Ideal.span {g} →
      g ∣ C p ∧ g ∣ q ∧ (g = 1 ∨ g = -1) := by
    intro p q g hp hq hg
    have h1 : g ∣ C p := by
      rw [← Ideal.mem_span_singleton, ← hg]
      exact Ideal.subset_span (by simp)
    have h2 : g ∣ q := by
      rw [← Ideal.mem_span_singleton, ← hg]
      exact Ideal.subset_span (by simp)
    have hd : g.natDegree = 0 := by
      have := natDegree_le_of_dvd h1 (by simpa using hp)
      rw [natDegree_C] at this
      omega
    obtain ⟨n, rfl⟩ := natDegree_eq_zero.1 hd
    have hn : IsUnit n := by
      have := (C_dvd_iff_dvd_coeff _ _).1 h2 q.natDegree
      rw [hq.coeff_natDegree] at this
      exact isUnit_of_dvd_one this
    refine ⟨h1, h2, ?_⟩
    rcases Int.isUnit_iff.1 hn with rfl | rfl <;> simp
  have mX1 : (X + 1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  refine ⟨no_gen_2_t, ?_, ?_, no_gen_3_t1, ?_, ⟨monic_X, mX1⟩,
    fun g hg => by simpa [map_ofNat] using gen 2 X g two_ne_zero monic_X (by simpa [map_ofNat] using hg),
    fun g hg => by
      simpa [map_ofNat] using gen 3 (X + 1) g three_ne_zero mX1 (by simpa [map_ofNat] using hg),
    fun f hf => ?_, fun f hf => ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton_self _
      · exact Ideal.mem_span_singleton.2 (dvd_pow_self _ two_ne_zero)
    · exact Ideal.span_mono (by simp)
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.2 (dvd_mul_left _ _)
      · exact Ideal.mem_span_singleton.2 (dvd_mul_left _ _)
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨-1, 1, by ring⟩
  · apply le_antisymm
    · rw [Ideal.span_singleton_one]; exact le_top
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨2, -1, by ring⟩
  · obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hf
    refine ⟨u.coeff 0, ?_⟩
    rw [coeff_add, mul_coeff_zero, mul_coeff_zero, coeff_X_zero, mul_zero, add_zero,
      coeff_ofNat_zero]
    exact mul_comm _ _
  · obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hf
    refine ⟨u.eval (-1), ?_⟩
    simp [mul_comm]

end Arche.Lessons.Claims.PidB7
