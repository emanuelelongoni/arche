import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-! Certificates for what the assignment `whole-distances` in `library/inquiries/plane-motions.yaml`
asserts. -/

namespace Arche.Drills.Claims.WholeDistances

/-- The plane with its usual distance. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The distance of any two points of `S` is a whole number. -/
def Whole (S : Set Plane) : Prop := ∀ A ∈ S, ∀ B ∈ S, ∃ k : ℕ, dist A B = k

/-- The distance of any two points of `S` is a fraction (or a whole number). -/
def Fractions (S : Set Plane) : Prop := ∀ A ∈ S, ∀ B ∈ S, ∃ q : ℚ, dist A B = q

/-- No three different points of `S` are on a line. -/
def NoThree (S : Set Plane) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → A ≠ C → B ≠ C → ¬ Collinear ℝ {A, B, C}

theorem dist_sq (A B : Plane) : dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem dist_of_sq {A B : Plane} {k : ℝ} (hk : 0 ≤ k)
    (h : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = k ^ 2) : dist A B = k := by
  rw [← dist_sq] at h
  exact (pow_left_inj₀ dist_nonneg hk two_ne_zero).1 h

theorem ext2 {A B : Plane} (h0 : A 0 = B 0) (h1 : A 1 = B 1) : A = B := by
  ext i
  fin_cases i
  exacts [h0, h1]

/-- It is zero exactly if `A`, `B`, `C` are on a line. -/
def det (A B C : Plane) : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

theorem det_zero {S : Set Plane} (h : Collinear ℝ S) {A B C : Plane} (hA : A ∈ S) (hB : B ∈ S)
    (hC : C ∈ S) : det A B C = 0 := by
  obtain ⟨p, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) S).1 h
  obtain ⟨a, rfl⟩ := h A hA
  obtain ⟨b, rfl⟩ := h B hB
  obtain ⟨c, rfl⟩ := h C hC
  simp only [det, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A set that is not on a line has three points that are not on a line. -/
theorem exists_det {S : Set Plane} (h : ¬ Collinear ℝ S) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, det A B C ≠ 0 := by
  by_contra! hc
  apply h
  rcases S.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · exact collinear_empty ℝ _
  by_cases hB : ∃ B ∈ S, B ≠ A
  · obtain ⟨B, hB, hne⟩ := hB
    refine (collinear_iff_of_mem hA).2 ⟨B - A, fun C hC => ?_⟩
    have h0 : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := hc A hA B hB C hC
    by_cases h1 : B 0 - A 0 = 0
    · have h2 : B 1 - A 1 ≠ 0 := fun h2 => hne (ext2 (sub_eq_zero.1 h1) (sub_eq_zero.1 h2))
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h0
      have h3 := (mul_eq_zero.1 h0).resolve_left h2
      refine ⟨(C 1 - A 1) / (B 1 - A 1), ext2 ?_ ?_⟩
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, h1]
        linear_combination h3
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        field_simp
        ring
    · refine ⟨(C 0 - A 0) / (B 0 - A 0), ext2 ?_ ?_⟩
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        field_simp
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        field_simp
        linear_combination h0
  · push Not at hB
    exact (collinear_singleton ℝ A).subset fun B h => hB B h

theorem not_collinear {S : Set Plane} (h : NoThree S) (h3 : ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S,
    A ≠ B ∧ A ≠ C ∧ B ≠ C) : ¬ Collinear ℝ S := by
  obtain ⟨A, hA, B, hB, C, hC, h1, h2, h3⟩ := h3
  intro hc
  refine h A hA B hB C hC h1 h2 h3 (hc.subset ?_)
  rintro x (rfl | rfl | rfl) <;> assumption

/-! ### Small sets -/

/-- The point with the whole coordinates `u`, `v`. -/
noncomputable def pt (u v : ℤ) : Plane := !₂[(u : ℝ), (v : ℝ)]

theorem small {n : ℕ} (u v : Fin n → ℤ) (D : Fin n → Fin n → ℕ)
    (hD : ∀ i j, (u i - u j) ^ 2 + (v i - v j) ^ 2 = (D i j : ℤ) ^ 2)
    (h0 : ∀ i j, D i j = 0 → i = j) :
    (Set.range fun i => pt (u i) (v i)).ncard = n ∧ Whole (Set.range fun i => pt (u i) (v i)) := by
  have hd : ∀ i j, dist (pt (u i) (v i)) (pt (u j) (v j)) = D i j := fun i j =>
    dist_of_sq (Nat.cast_nonneg _) (by
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact_mod_cast hD i j)
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective fun i => pt (u i) (v i) := by
      intro i j hij
      have h := hd i j
      rw [show pt (u i) (v i) = pt (u j) (v j) from hij, dist_self] at h
      exact h0 i j (by exact_mod_cast h.symm)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨_, hd i j⟩

theorem four : ∃ S : Set Plane, S.ncard = 4 ∧ NoThree S ∧ Whole S := by
  obtain ⟨h1, h2⟩ := small ![0, 3, 0, 3] ![0, 0, 4, 4]
    ![![0, 3, 4, 5], ![3, 0, 5, 4], ![4, 5, 0, 3], ![5, 4, 3, 0]] (by decide) (by decide)
  refine ⟨_, h1, ?_, h2⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hik hjk hc
  have h := det_zero hc (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
  have key : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ((![0, 3, 0, 3] j : ℤ) - ![0, 3, 0, 3] i) * (![0, 0, 4, 4] k - ![0, 0, 4, 4] i) -
      (![0, 0, 4, 4] j - ![0, 0, 4, 4] i) * (![0, 3, 0, 3] k - ![0, 3, 0, 3] i) ≠ 0 := by decide
  refine key i j k (fun h => hij (h ▸ rfl)) (fun h => hik (h ▸ rfl)) (fun h => hjk (h ▸ rfl)) ?_
  simp only [det, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact_mod_cast h

theorem five : ∃ S : Set Plane, S.ncard = 5 ∧ ¬ Collinear ℝ S ∧ Whole S := by
  obtain ⟨h1, h2⟩ := small ![0, 3, -3, 0, 0] ![0, 0, 0, 4, -4]
    ![![0, 3, 3, 4, 4], ![3, 0, 6, 5, 5], ![3, 6, 0, 5, 5], ![4, 5, 5, 0, 8], ![4, 5, 5, 8, 0]]
    (by decide) (by decide)
  refine ⟨_, h1, fun hc => ?_, h2⟩
  have h := det_zero hc ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩
  simp [det, pt] at h

/-! ### Points of the unit circle -/

/-- The point of the unit circle whose angle is four times the angle with the tangent `n`. -/
noncomputable def c (n : ℕ) : Plane :=
  !₂[((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ^ 2 - (2 * n / (1 + (n : ℝ) ^ 2)) ^ 2,
    2 * ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) * (2 * n / (1 + (n : ℝ) ^ 2))]

theorem c_dist (m n : ℕ) : dist (c m) (c n) =
    |2 * ((1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) * (2 * n / (1 + (n : ℝ) ^ 2)) -
      (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2) * (2 * m / (1 + (m : ℝ) ^ 2)))| := by
  have one : ∀ x : ℝ, ((1 - x ^ 2) / (1 + x ^ 2)) ^ 2 + (2 * x / (1 + x ^ 2)) ^ 2 = 1 := by
    intro x
    have : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h1 := one m
  have h2 := one n
  refine dist_of_sq (abs_nonneg _) ?_
  rw [sq_abs]
  simp only [c, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize (1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) = a at *
  generalize 2 * (m : ℝ) / (1 + (m : ℝ) ^ 2) = b at *
  generalize (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2) = a' at *
  generalize 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2) = b' at *
  linear_combination (a ^ 2 + b ^ 2 - (a' ^ 2 + b' ^ 2)) * (h1 - h2)

theorem c_injective : Function.Injective c := by
  intro m n h
  have h1 := c_dist m n
  rw [h, dist_self] at h1
  have h2 := abs_eq_zero.1 h1.symm
  have hm : 1 + (m : ℝ) ^ 2 ≠ 0 := by positivity
  have hn : 1 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp at h2
  have h3 : ((n : ℝ) - m) * (1 + m * n) = 0 := by linarith
  have h4 : 1 + (m : ℝ) * n ≠ 0 := by positivity
  exact_mod_cast (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4)).symm

theorem c_circle (n : ℕ) : dist (c n) 0 = 1 := by
  refine dist_of_sq zero_le_one ?_
  have : 1 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [c, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
  field_simp
  ring

theorem c_fractions : Fractions (Set.range c) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  refine ⟨|2 * ((1 - (m : ℚ) ^ 2) / (1 + (m : ℚ) ^ 2) * (2 * n / (1 + (n : ℚ) ^ 2)) -
      (1 - (n : ℚ) ^ 2) / (1 + (n : ℚ) ^ 2) * (2 * m / (1 + (m : ℚ) ^ 2)))|, ?_⟩
  rw [c_dist]
  push_cast
  rfl

theorem noThree_of_circle {S : Set Plane} {r : ℝ} (h : ∀ A ∈ S, dist A 0 = r) : NoThree S := by
  intro A hA B hB C hC h1 h2 h3
  have hs : EuclideanGeometry.Cospherical S := ⟨0, r, h⟩
  exact affineIndependent_iff_not_collinear_set.1 (hs.affineIndependent_of_mem_of_ne hA hB hC h1 h2 h3)

/-- A finite picture in which all distances are fractions can be enlarged so that all distances are
whole. -/
theorem enlarge {S : Set Plane} (hS : S.Finite) (h : Fractions S) :
    ∃ N : ℕ, 0 < N ∧ Whole ((fun A => (N : ℝ) • A) '' S) := by
  classical
  choose! q hq using h
  let T := hS.toFinset
  refine ⟨∏ x ∈ T ×ˢ T, (q x.1 x.2).den, Finset.prod_pos fun x _ => Rat.den_pos _, ?_⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  have hmem : (A, B) ∈ T ×ˢ T := by simp [T, hA, hB]
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x : Plane × Plane => (q x.1 x.2).den) hmem
  have h0 : 0 ≤ q A B := by
    have : (0 : ℝ) ≤ q A B := by rw [← hq A hA B hB]; exact dist_nonneg
    exact_mod_cast this
  have h1 : (q A B : ℝ) * (q A B).den = (q A B).num := by exact_mod_cast Rat.mul_den_eq_num (q A B)
  have h2 : ((q A B).num.toNat : ℝ) = (q A B).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
  refine ⟨(q A B).num.toNat * m, ?_⟩
  simp only
  rw [dist_smul₀, hq A hA B hB, Real.norm_natCast, hm]
  push_cast
  rw [h2, ← h1]
  ring

theorem many (n : ℕ) : ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NoThree S ∧ Whole S := by
  have hF : (c '' (Finset.range n : Set ℕ)).Finite := (Finset.finite_toSet _).image _
  obtain ⟨N, hN, hW⟩ := enlarge hF fun A hA B hB =>
    c_fractions A (Set.image_subset_range _ _ hA) B (Set.image_subset_range _ _ hB)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨_, hF.image _, ?_, noThree_of_circle (r := N) ?_, hW⟩
  · rw [Set.ncard_image_of_injective _ (smul_right_injective _ hN'),
      Set.ncard_image_of_injective _ c_injective, Set.ncard_coe_finset, Finset.card_range]
  · rintro _ ⟨_, ⟨k, -, rfl⟩, rfl⟩
    have h : dist ((N : ℝ) • c k) ((N : ℝ) • (0 : Plane)) = N := by
      rw [dist_smul₀, c_circle, Real.norm_natCast, mul_one]
    simpa using h

/-! ### Infinite sets -/

theorem finite_roots {a b c : ℝ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    {t : ℝ | a + b * t + c * t ^ 2 = 0}.Finite := by
  have h0 : (Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
    intro h0
    have e0 := congrArg (Polynomial.eval 0) h0
    have e1 := congrArg (Polynomial.eval 1) h0
    have e2 := congrArg (Polynomial.eval (-1)) h0
    simp at e0 e1 e2
    exact h ⟨e0, by linarith, by linarith⟩
  refine (Polynomial.finite_setOfPred_isRoot h0).subset fun t ht => ?_
  simpa [Polynomial.IsRoot] using ht

/-- If `A`, `B`, `C` are not on a line, then only finitely many points have two given differences of
distances. With `r = |PA|` the coordinates of `P` have the form `u + r v`, and `r` satisfies a
quadratic equation that is not `0 = 0`. -/
theorem few {A B C : Plane} (hd : det A B C ≠ 0) (k l : ℝ) :
    {P : Plane | dist P A - dist P B = k ∧ dist P A - dist P C = l}.Finite := by
  obtain ⟨b0, hb0⟩ : ∃ x, x = B 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ x, x = B 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, x = C 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ x, x = C 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨d, hd'⟩ : ∃ x, x = b0 * c1 - b1 * c0 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd', hb0, hb1, hc0, hc1]; exact hd
  obtain ⟨u, hu⟩ : ∃ x, x = b0 ^ 2 + b1 ^ 2 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x, x = c0 ^ 2 + c1 ^ 2 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨U0, hU0⟩ : ∃ x, x = u * c1 - w * b1 := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ x, x = w * b0 - u * c0 := ⟨_, rfl⟩
  obtain ⟨V0, hV0⟩ : ∃ x, x = k * c1 - l * b1 := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ x, x = l * b0 - k * c0 := ⟨_, rfl⟩
  have hne : ¬ (U0 ^ 2 + U1 ^ 2 = 0 ∧ 4 * (U0 * V0 + U1 * V1) = 0 ∧
      4 * (V0 ^ 2 + V1 ^ 2 - d ^ 2) = 0) := by
    rintro ⟨h1, -, h3⟩
    have hU0' : U0 = 0 := by nlinarith [sq_nonneg U0, sq_nonneg U1]
    have hU1' : U1 = 0 := by nlinarith [sq_nonneg U0, sq_nonneg U1]
    have u0 : u = 0 := (mul_eq_zero.1 (show u * d = 0 by
      rw [hd']; linear_combination b0 * hU0' + b1 * hU1' - b0 * hU0 - b1 * hU1)).resolve_right hd0
    have w0 : w = 0 := (mul_eq_zero.1 (show w * d = 0 by
      rw [hd']; linear_combination c0 * hU0' + c1 * hU1' - c0 * hU0 - c1 * hU1)).resolve_right hd0
    have e1 : V0 * b0 + V1 * b1 = k * d := by rw [hV0, hV1, hd']; ring
    have e2 : V0 * c0 + V1 * c1 = l * d := by rw [hV0, hV1, hd']; ring
    have f1 : (V0 * b1 - V1 * b0) ^ 2 = 0 := by
      have : (V0 * b1 - V1 * b0) ^ 2 =
        (V0 ^ 2 + V1 ^ 2) * (b0 ^ 2 + b1 ^ 2) - (V0 * b0 + V1 * b1) ^ 2 := by ring
      rw [this, e1]
      linear_combination (b0 ^ 2 + b1 ^ 2) * h3 / 4 + d ^ 2 * (u0 - hu)
    have f2 : (V0 * c1 - V1 * c0) ^ 2 = 0 := by
      have : (V0 * c1 - V1 * c0) ^ 2 =
        (V0 ^ 2 + V1 ^ 2) * (c0 ^ 2 + c1 ^ 2) - (V0 * c0 + V1 * c1) ^ 2 := by ring
      rw [this, e2]
      linear_combination (c0 ^ 2 + c1 ^ 2) * h3 / 4 + d ^ 2 * (w0 - hw)
    have g1 := (pow_eq_zero_iff two_ne_zero).1 f1
    have g2 := (pow_eq_zero_iff two_ne_zero).1 f2
    have v0 : V0 = 0 := (mul_eq_zero.1 (show V0 * d = 0 by
      rw [hd']; linear_combination b0 * g2 - c0 * g1)).resolve_right hd0
    have v1 : V1 = 0 := (mul_eq_zero.1 (show V1 * d = 0 by
      rw [hd']; linear_combination b1 * g2 - c1 * g1)).resolve_right hd0
    rw [v0, v1] at h3
    have : d ^ 2 = 0 := by linarith
    exact hd0 ((pow_eq_zero_iff two_ne_zero).1 this)
  refine ((finite_roots hne).image fun r => (!₂[A 0 + (U0 + 2 * r * V0) / (2 * d),
    A 1 + (U1 + 2 * r * V1) / (2 * d)] : Plane)).subset ?_
  rintro P ⟨h1, h2⟩
  have q0 := dist_sq P A
  have q1 := dist_sq P B
  have q2 := dist_sq P C
  rw [show dist P B = dist P A - k by linarith] at q1
  rw [show dist P C = dist P A - l by linarith] at q2
  generalize dist P A = r at *
  have s1 : 2 * ((P 0 - A 0) * b0 + (P 1 - A 1) * b1) = u + 2 * r * k := by
    rw [hu, hb0, hb1]; linear_combination q1 - q0
  have s2 : 2 * ((P 0 - A 0) * c0 + (P 1 - A 1) * c1) = w + 2 * r * l := by
    rw [hw, hc0, hc1]; linear_combination q2 - q0
  have t0 : (P 0 - A 0) * (2 * d) = U0 + 2 * r * V0 := by
    rw [hU0, hV0, hd']; linear_combination c1 * s1 - b1 * s2
  have t1 : (P 1 - A 1) * (2 * d) = U1 + 2 * r * V1 := by
    rw [hU1, hV1, hd']; linear_combination b0 * s2 - c0 * s1
  refine ⟨r, ?_, ext2 ?_ ?_⟩
  · change _ = _
    linear_combination -(U0 + 2 * r * V0 + (P 0 - A 0) * (2 * d)) * t0 -
      (U1 + 2 * r * V1 + (P 1 - A 1) * (2 * d)) * t1 - 4 * d ^ 2 * q0
  · simp only [Matrix.cons_val_zero]
    rw [← t0]; field_simp; ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← t1]; field_simp; ring

/-- The difference of two whole distances is a whole number between `-|AB|` and `|AB|`. -/
theorem values {A B P : Plane} (h1 : ∃ k : ℕ, dist P A = k) (h2 : ∃ k : ℕ, dist P B = k) :
    ∃ k : ℤ, dist P A - dist P B = k ∧ |(k : ℝ)| ≤ dist A B := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  refine ⟨m - n, by rw [hm, hn]; push_cast; ring, ?_⟩
  have h : ((m - n : ℤ) : ℝ) = dist P A - dist P B := by rw [hm, hn]; push_cast; ring
  rw [h, dist_comm P A, dist_comm P B]
  exact abs_dist_sub_le A B P

theorem anning {S : Set Plane} (hW : Whole S) (hS : ¬ Collinear ℝ S) : S.Finite := by
  obtain ⟨A, hA, B, hB, C, hC, hd⟩ := exists_det hS
  have hI : ∀ x : ℝ, {k : ℤ | |(k : ℝ)| ≤ x}.Finite := by
    intro x
    refine (Set.finite_Icc (-⌈x⌉) ⌈x⌉).subset fun k hk => ?_
    have h := abs_le.1 (show |(k : ℝ)| ≤ x from hk)
    have h1 := Int.le_ceil x
    constructor
    · have : ((-⌈x⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ⌈x⌉ := by linarith
      exact_mod_cast this
  refine ((hI (dist A B)).biUnion fun k _ => (hI (dist A C)).biUnion fun l _ =>
    few hd (k : ℝ) (l : ℝ)).subset fun P hP => ?_
  obtain ⟨k, hk, hk'⟩ := values (hW P hP A hA) (hW P hP B hB)
  obtain ⟨l, hl, hl'⟩ := values (hW P hP A hA) (hW P hP C hC)
  simp only [Set.mem_iUnion]
  exact ⟨k, hk', l, hl', hk, hl⟩

theorem row : ∃ S : Set Plane, S.Infinite ∧ Collinear ℝ S ∧ Whole S := by
  have hd : ∀ m n : ℕ, dist (pt m 0) (pt n 0) = |(m : ℝ) - n| := fun m n =>
    dist_of_sq (abs_nonneg _) (by simp [pt])
  refine ⟨Set.range fun n : ℕ => pt n 0, Set.infinite_range_of_injective fun m n h => ?_, ?_, ?_⟩
  · have h1 := hd m n
    rw [show pt m 0 = pt n 0 from h, dist_self] at h1
    exact_mod_cast sub_eq_zero.1 (abs_eq_zero.1 h1.symm)
  · refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).2 ⟨0, pt 1 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n, ext2 (by simp [pt]) (by simp [pt])⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨((m : ℤ) - n).natAbs, ?_⟩
    simp only
    rw [hd, Nat.cast_natAbs]
    push_cast
    rfl

/-- Assignment `whole-distances`.
(1) There are four points, no three on a line, and five points that are not all on one line, with whole
distances.
(2) For every `n` there are `n` points, no three on a line, with whole distances. So there are a
hundred, and they are not all on one line.
(3) On a line there is an infinite set with whole distances. Each set with whole distances that is not
contained in a line is finite.
(4) With fractions as distances there is an infinite set in which no three points are on a line; it is
not contained in a line.
The note: a finite set whose distances are fractions can be enlarged so that they become whole. If
`|PA|` and `|PB|` are whole, their difference is a whole number between `-|AB|` and `|AB|`, so it has
finitely many values. And for `A`, `B`, `C` not on a line, only finitely many points `P` have given
values of `|PA| - |PB|` and `|PA| - |PC|`, whole or not. So with fractions only the finite number of
values is lost. -/
theorem whole_distances :
    ((∃ S : Set Plane, S.ncard = 4 ∧ NoThree S ∧ Whole S) ∧
      ∃ S : Set Plane, S.ncard = 5 ∧ ¬ Collinear ℝ S ∧ Whole S) ∧
    ((∀ n : ℕ, ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NoThree S ∧ Whole S) ∧
      ∃ S : Set Plane, S.ncard = 100 ∧ NoThree S ∧ ¬ Collinear ℝ S ∧ Whole S) ∧
    ((∃ S : Set Plane, S.Infinite ∧ Collinear ℝ S ∧ Whole S) ∧
      ∀ S : Set Plane, Whole S → ¬ Collinear ℝ S → S.Finite) ∧
    (∃ S : Set Plane, S.Infinite ∧ NoThree S ∧ ¬ Collinear ℝ S ∧ Fractions S) ∧
    (∀ S : Set Plane, S.Finite → Fractions S →
      ∃ N : ℕ, 0 < N ∧ Whole ((fun A => (N : ℝ) • A) '' S)) ∧
    (∀ A B P : Plane, (∃ k : ℕ, dist P A = k) → (∃ k : ℕ, dist P B = k) →
      ∃ k : ℤ, dist P A - dist P B = k ∧ |(k : ℝ)| ≤ dist A B) ∧
    ∀ A B C : Plane, ¬ Collinear ℝ {A, B, C} → ∀ k l : ℝ,
      {P : Plane | dist P A - dist P B = k ∧ dist P A - dist P C = l}.Finite := by
  refine ⟨⟨four, five⟩, ⟨many, ?_⟩, ⟨row, fun S => anning⟩, ?_, fun S => enlarge,
    fun A B P => values, fun A B C h k l => few (fun h0 => h ?_) k l⟩
  · obtain ⟨S, hf, hn, h3, hW⟩ := many 100
    refine ⟨S, hn, h3, not_collinear h3 ?_, hW⟩
    obtain ⟨A, B, C, hA, hB, hC, h⟩ := (Set.two_lt_ncard_iff hf).1 (by rw [hn]; norm_num)
    exact ⟨A, hA, B, hB, C, hC, h⟩
  · have h3 : NoThree (Set.range c) := noThree_of_circle (r := 1) (by
      rintro _ ⟨n, rfl⟩
      exact c_circle n)
    refine ⟨Set.range c, Set.infinite_range_of_injective c_injective, h3, not_collinear h3 ?_,
      c_fractions⟩
    exact ⟨c 0, ⟨0, rfl⟩, c 1, ⟨1, rfl⟩, c 2, ⟨2, rfl⟩, c_injective.ne (by decide),
      c_injective.ne (by decide), c_injective.ne (by decide)⟩
  · by_contra hn
    obtain ⟨X, hX, Y, hY, Z, hZ, h⟩ := exists_det hn
    apply h
    unfold det at h0 ⊢
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      rcases hZ with rfl | rfl | rfl <;>
      first | ring1 | linear_combination (exp := 1) h0 | linear_combination (exp := 1) -h0

end Arche.Drills.Claims.WholeDistances
