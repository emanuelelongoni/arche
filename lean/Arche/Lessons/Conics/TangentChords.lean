import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic
import Arche.Lessons.Conics.TangentMap

/-!
# Two tangent chords and the lengths between their ends

The plane is `ℝ × ℝ`. From `TangentMap.lean` come only definitions (`Touches`, `OnLeft`, `e`, `e'`,
`dot`, `cross`) and the lemmas `mem_line` and `exists_angle`. Instead of moving the centre of `D` to
`(d, 0)`, we write it as `O + d e(φ)`.
-/

namespace Arche.Lessons.Conics.TangentChords
open Real
open TangentMap

/-- The circle with the centre `O` and the radius `R`. -/
def circle (O : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) := {X | (X.1 - O.1) ^ 2 + (X.2 - O.2) ^ 2 = R ^ 2}

/-- The interior of this circle. -/
def interior (O : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) := {X | (X.1 - O.1) ^ 2 + (X.2 - O.2) ^ 2 < R ^ 2}

/-- The circle with its interior. -/
def disc (O : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) := {X | (X.1 - O.1) ^ 2 + (X.2 - O.2) ^ 2 ≤ R ^ 2}

/-- The Euclidean distance `|X - Y|`. -/
noncomputable def len (X Y : ℝ × ℝ) : ℝ := √((X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2)

/-- `t(P) = √(|P - M|² - r²)`; by `tangent_length` it is the length of the tangents from `P`. -/
noncomputable def t (M : ℝ × ℝ) (r : ℝ) (P : ℝ × ℝ) : ℝ :=
  √((P.1 - M.1) ^ 2 + (P.2 - M.2) ^ 2 - r ^ 2)

/-- The point `O + R e(θ)`. -/
noncomputable def pt (O : ℝ × ℝ) (R θ : ℝ) : ℝ × ℝ := (O.1 + R * cos θ, O.2 + R * sin θ)

lemma pt_mem (O : ℝ × ℝ) (R θ : ℝ) : pt O R θ ∈ circle O R := by
  simp only [circle, pt, Set.mem_ofPred_eq]
  linear_combination R ^ 2 * sin_sq_add_cos_sq θ

/-- Every point is `O + d e(φ)` with `d ≥ 0`. -/
lemma exists_polar (O M : ℝ × ℝ) : ∃ d φ : ℝ, 0 ≤ d ∧ M = pt O d φ := by
  refine ⟨‖Complex.mk (M.1 - O.1) (M.2 - O.2)‖, (Complex.mk (M.1 - O.1) (M.2 - O.2)).arg,
    norm_nonneg _, ?_⟩
  rw [pt, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  ext <;> simp

/-- If `D` is in the interior of `S`, then `d + r < R`. -/
lemma radii {O : ℝ × ℝ} {R r d φ : ℝ} (hR : 0 < R)
    (hD : disc (pt O d φ) r ⊆ interior O R) : d + r < R := by
  have h : pt O (d + r) φ ∈ interior O R := hD (by
    simp only [disc, pt, Set.mem_ofPred_eq]
    exact le_of_eq (by linear_combination r ^ 2 * sin_sq_add_cos_sq φ))
  simp only [interior, pt, Set.mem_ofPred_eq] at h
  refine lt_of_pow_lt_pow_left₀ 2 hR.le (lt_of_eq_of_lt ?_ h)
  linear_combination (-(d + r) ^ 2) * sin_sq_add_cos_sq φ

/-- Tangent lengths are positive outside `D`. -/
lemma t_pos {O M : ℝ × ℝ} {R r : ℝ} (hD : disc M r ⊆ interior O R) {P : ℝ × ℝ}
    (hP : P ∈ circle O R) : 0 < t M r P := by
  refine sqrt_pos.2 (sub_pos.2 ?_)
  by_contra! h
  have h1 : (P.1 - O.1) ^ 2 + (P.2 - O.2) ^ 2 < R ^ 2 := hD h
  exact h1.ne hP

/-- If the line through `P` and `Q` touches `D` in `C`, then `t(P) = |P - C|`. -/
theorem tangent_length {M : ℝ × ℝ} {r : ℝ} {P Q C : ℝ × ℝ} (ne : P ≠ Q)
    (hC : (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ disc M r = {C}) : t M r P = len P C := by
  have h0 : C ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ disc M r := hC.symm ▸ Set.mem_singleton C
  obtain ⟨s, hs⟩ := mem_line.1 h0.1
  have hCD : (C.1 - M.1) ^ 2 + (C.2 - M.2) ^ 2 ≤ r ^ 2 := h0.2
  set x := Q.1 - P.1 with hx
  set y := Q.2 - P.2 with hy
  have hk : 0 < x ^ 2 + y ^ 2 := by
    by_contra! h
    refine ne (Prod.ext ?_ ?_) <;> nlinarith [sq_nonneg x, sq_nonneg y]
  set b := (C.1 - M.1) * x + (C.2 - M.2) * y with hb
  have only (u : ℝ) (hu : (C.1 - M.1) ^ 2 + (C.2 - M.2) ^ 2 + 2 * u * b + u ^ 2 * (x ^ 2 + y ^ 2)
      ≤ r ^ 2) : u = 0 := by
    have h1 : (C.1 + u * x, C.2 + u * y) ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ disc M r := by
      refine ⟨mem_line.2 ⟨s + u, by rw [hs]; ext <;> simp only <;> ring⟩, ?_⟩
      simp only [disc, Set.mem_ofPred_eq]
      refine le_of_eq_of_le ?_ hu
      rw [hb]; ring
    rw [hC, Set.mem_singleton_iff] at h1
    by_contra h
    have a1 := congrArg Prod.fst h1
    have a2 := congrArg Prod.snd h1
    simp only [add_eq_left, mul_eq_zero, h, false_or] at a1 a2
    rw [a1, a2] at hk; simp at hk
  -- the radius to `C` is orthogonal to the line
  have orth : b = 0 := by
    have h := only (-(b / (x ^ 2 + y ^ 2))) (by
      have : 2 * -(b / (x ^ 2 + y ^ 2)) * b + (-(b / (x ^ 2 + y ^ 2))) ^ 2 * (x ^ 2 + y ^ 2)
        = -(b ^ 2 / (x ^ 2 + y ^ 2)) := by field_simp; ring
      have : 0 ≤ b ^ 2 / (x ^ 2 + y ^ 2) := by positivity
      linarith)
    rw [neg_eq_zero, div_eq_zero_iff, or_iff_left hk.ne'] at h
    exact h
  -- and `C` is on the circle
  have hCr : (C.1 - M.1) ^ 2 + (C.2 - M.2) ^ 2 = r ^ 2 := by
    refine le_antisymm hCD (not_lt.1 fun h => ?_)
    have hp : 0 < (r ^ 2 - ((C.1 - M.1) ^ 2 + (C.2 - M.2) ^ 2)) / (x ^ 2 + y ^ 2) :=
      div_pos (sub_pos.2 h) hk
    refine (sqrt_pos.2 hp).ne' (only _ ?_)
    rw [sq_sqrt hp.le, orth, div_mul_cancel₀ _ hk.ne']
    linarith
  rw [t, len]
  congr 1
  rw [← hCr]
  have e1 : P.1 = C.1 - s * x := by rw [hs]; ring
  have e2 : P.2 = C.2 - s * y := by rw [hs]; ring
  rw [e1, e2]
  linear_combination (-2 * s) * orth

/-- The point of contact `M + r e(ψ)` is in the interior of `S`: its coordinates in the frame `e(ψ)`,
`e'(ψ)` are `r + d cos u` and `-d sin u` with `u = ψ - φ`. -/
lemma half_chord {R r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (h : d + r < R) (u : ℝ) :
    (r + d * cos u) ^ 2 + (d * sin u) ^ 2 < R ^ 2 := by
  have h1 : (r + d * cos u) ^ 2 + (d * sin u) ^ 2 = r ^ 2 + d ^ 2 + 2 * r * d * cos u := by
    linear_combination d ^ 2 * sin_sq_add_cos_sq u
  have h2 : r * d * cos u ≤ r * d * 1 := mul_le_mul_of_nonneg_left (cos_le_one u) (by positivity)
  nlinarith

/-- The numbers `ψ`, `δ` describe the chord from `A` to `B`. -/
structure Angles (O : ℝ × ℝ) (R r d φ : ℝ) (A B : ℝ × ℝ) (ψ δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < π
  left : A = pt O R (ψ - δ)
  right : B = pt O R (ψ + δ)
  touch : R * cos δ = r + d * cos (ψ - φ)
  tleft : t (pt O d φ) r A = R * sin δ - d * sin (ψ - φ)
  tright : t (pt O d φ) r B = R * sin δ + d * sin (ψ - φ)

/-- Step 1. One tangent chord in angles. -/
theorem step_one {O : ℝ × ℝ} {R r d φ : ℝ} (hR : 0 < R) (hr : 0 < r) (hd : 0 ≤ d) (h : d + r < R)
    {A B : ℝ × ℝ} (hA : A ∈ circle O R) (hB : B ∈ circle O R) (ne : A ≠ B)
    (ht : Touches (disc (pt O d φ) r) A B) (hl : OnLeft (disc (pt O d φ) r) A B) :
    ∃ ψ δ, Angles O R r d φ A B ψ δ := by
  -- `e'(ψ)` is the direction from `A` to `B`
  obtain ⟨L, η, L0, hL⟩ := exists_polar A B
  have Lpos : 0 < L := by
    refine lt_of_le_of_ne L0 fun h0 => ne ?_
    rw [hL, ← h0]; simp [pt]
  obtain ⟨ψ, rfl⟩ : ∃ ψ, η = ψ + π / 2 := ⟨η - π / 2, by ring⟩
  have hψ := sin_sq_add_cos_sq ψ
  rw [pt, cos_add_pi_div_two, sin_add_pi_div_two] at hL
  have hcross (X : ℝ × ℝ) : cross (B - A) (X - A) = L * (dot A (e ψ) - dot X (e ψ)) := by
    rw [hL]; simp only [cross, dot, e, Prod.fst_sub, Prod.snd_sub]; ring
  -- the point of contact has the largest scalar product with `e(ψ)`, so the line is
  -- `⟨X, e(ψ)⟩ = ⟨M + r e(ψ), e(ψ)⟩`
  have hline : dot A (e ψ) = dot (pt O d φ) (e ψ) + r := by
    apply le_antisymm
    · obtain ⟨C, hC⟩ := ht
      have h0 : C ∈ (line[ℝ, A, B] : Set (ℝ × ℝ)) ∩ disc (pt O d φ) r :=
        hC.symm ▸ Set.mem_singleton C
      obtain ⟨s, hs⟩ := mem_line.1 h0.1
      have h1 : dot C (e ψ) = dot A (e ψ) := by
        rw [hs, hL]; simp only [dot, e]; ring
      have h2 : (C.1 - (pt O d φ).1) ^ 2 + (C.2 - (pt O d φ).2) ^ 2 ≤ r ^ 2 := h0.2
      rw [← h1]
      have h3 : (dot C (e ψ) - dot (pt O d φ) (e ψ)) ^ 2 ≤ r ^ 2 := by
        refine le_trans ?_ h2
        have : (C.1 - (pt O d φ).1) ^ 2 + (C.2 - (pt O d φ).2) ^ 2
          = (dot C (e ψ) - dot (pt O d φ) (e ψ)) ^ 2
          + ((C.1 - (pt O d φ).1) * sin ψ - (C.2 - (pt O d φ).2) * cos ψ) ^ 2 := by
            simp only [dot, e]
            linear_combination (-((C.1 - (pt O d φ).1) ^ 2 + (C.2 - (pt O d φ).2) ^ 2)) * hψ
        rw [this]
        exact le_add_of_nonneg_right (sq_nonneg _)
      linarith [le_of_abs_le (abs_le_of_sq_le_sq h3 hr.le)]
    · have h1 := hl (pt (pt O d φ) r ψ) (pt_mem _ _ _).le
      rw [hcross] at h1
      have h2 := nonneg_of_mul_nonneg_right h1 Lpos
      have h3 : dot (pt (pt O d φ) r ψ) (e ψ) = dot (pt O d φ) (e ψ) + r := by
        simp only [dot, e, pt]; linear_combination r * hψ
      linarith
  have hc := cos_sub ψ φ
  have hs := sin_sub ψ φ
  have hhalf := half_chord hr hd h (ψ - φ)
  -- exactly one `δ` in `(0, π)` has `R cos δ = r + d cos(ψ - φ)`
  have habs : |(r + d * cos (ψ - φ)) / R| < 1 := by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]
    exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (d * sin (ψ - φ))]) hR.le
  obtain ⟨h1, h2⟩ := abs_lt.1 habs
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = arccos ((r + d * cos (ψ - φ)) / R) := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ arccos_pos.2 h2
  have δ1 : δ < π := by
    refine lt_of_le_of_ne (hδ ▸ arccos_le_pi _) fun h' => ?_
    rw [hδ, arccos_eq_pi] at h'
    linarith
  have hcos : R * cos δ = r + d * cos (ψ - φ) := by
    rw [hδ, cos_arccos h1.le h2.le]; field_simp
  have sδ := sin_pos_of_pos_of_lt_pi δ0 δ1
  have hsc := sin_sq_add_cos_sq δ
  -- the coordinates of `A` and `B` in the frame `e(ψ)`, `e'(ψ)`
  set a := -(A.1 - O.1) * sin ψ + (A.2 - O.2) * cos ψ with ha
  have hAe : (A.1 - O.1) * cos ψ + (A.2 - O.2) * sin ψ = R * cos δ := by
    rw [hcos, hc]
    simp only [dot, e, pt] at hline
    linear_combination hline
  have hA1 : A.1 = O.1 + R * cos δ * cos ψ - a * sin ψ := by
    rw [ha]; linear_combination (-(A.1 - O.1)) * hψ + cos ψ * hAe
  have hA2 : A.2 = O.2 + R * cos δ * sin ψ + a * cos ψ := by
    rw [ha]; linear_combination (-(A.2 - O.2)) * hψ + sin ψ * hAe
  have hB1 : B.1 = O.1 + R * cos δ * cos ψ - (a + L) * sin ψ := by rw [hL]; simp only; rw [hA1]; ring
  have hB2 : B.2 = O.2 + R * cos δ * sin ψ + (a + L) * cos ψ := by rw [hL]; simp only; rw [hA2]; ring
  have qa : a ^ 2 = (R * sin δ) ^ 2 := by
    have hA' : (A.1 - O.1) ^ 2 + (A.2 - O.2) ^ 2 = R ^ 2 := hA
    rw [hA1, hA2] at hA'
    linear_combination hA' - ((R * cos δ) ^ 2 + a ^ 2) * hψ - R ^ 2 * hsc
  have qb : (a + L) ^ 2 = (R * sin δ) ^ 2 := by
    have hB' : (B.1 - O.1) ^ 2 + (B.2 - O.2) ^ 2 = R ^ 2 := hB
    rw [hB1, hB2] at hB'
    linear_combination hB' - ((R * cos δ) ^ 2 + (a + L) ^ 2) * hψ - R ^ 2 * hsc
  -- the first point is `A`, the second one is `B`
  have ea : a = -(R * sin δ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 qa with h' | h'
    · exfalso; nlinarith [mul_pos hR sδ]
    · exact h'
  have eb : a + L = R * sin δ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 qb with h' | h'
    · exact h'
    · exfalso; linarith
  -- the point of contact lies between `A` and `B`
  have hbetween : |d * sin (ψ - φ)| < R * sin δ := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    rw [← hcos] at hhalf
    nlinarith [hhalf, hsc]
  obtain ⟨b1, b2⟩ := abs_lt.1 hbetween
  have eA : A = pt O R (ψ - δ) := by
    rw [pt, cos_sub, sin_sub]
    ext
    · rw [hA1, ea]; ring
    · rw [hA2, ea]; ring
  have eB : B = pt O R (ψ + δ) := by
    rw [pt, cos_add, sin_add]
    ext
    · rw [hB1, eb]; ring
    · rw [hB2, eb]; ring
  -- `X - M = r e(ψ) + (x - ⟨C, e'(ψ)⟩) e'(ψ)` on the line
  have hdc : d * cos φ = d * cos (ψ - φ) * cos ψ + d * sin (ψ - φ) * sin ψ := by
    rw [hc, hs]; linear_combination (-(d * cos φ)) * hψ
  have hds : d * sin φ = d * cos (ψ - φ) * sin ψ - d * sin (ψ - φ) * cos ψ := by
    rw [hc, hs]; linear_combination (-(d * sin φ)) * hψ
  refine ⟨ψ, δ, δ0, δ1, eA, eB, hcos, ?_, ?_⟩
  · rw [t, sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
    simp only [pt]
    rw [hA1, hA2, ea, hdc, hds, hcos]
    linear_combination (-(r ^ 2 + (R * sin δ - d * sin (ψ - φ)) ^ 2)) * hψ
  · rw [t, sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
    simp only [pt]
    rw [hB1, hB2, eb, hdc, hds, hcos]
    linear_combination (-(r ^ 2 + (R * sin δ + d * sin (ψ - φ)) ^ 2)) * hψ

/-- The distance of `R e(θ)` and `R e(θ')` is `2R |sin((θ - θ')/2)|`. -/
lemma len_pt (O : ℝ × ℝ) {R : ℝ} (hR : 0 < R) (θ θ' : ℝ) :
    len (pt O R θ) (pt O R θ') = 2 * R * |sin ((θ - θ') / 2)| := by
  have h : ((pt O R θ).1 - (pt O R θ').1) ^ 2 + ((pt O R θ).2 - (pt O R θ').2) ^ 2
      = (2 * R * sin ((θ - θ') / 2)) ^ 2 := by
    have h1 := cos_sub_cos θ θ'
    have h2 := sin_sub_sin θ θ'
    have h3 := sin_sq_add_cos_sq ((θ + θ') / 2)
    simp only [pt]
    rw [show O.1 + R * cos θ - (O.1 + R * cos θ') = R * (cos θ - cos θ') by ring,
      show O.2 + R * sin θ - (O.2 + R * sin θ') = R * (sin θ - sin θ') by ring, h1, h2]
    linear_combination (4 * R ^ 2 * sin ((θ - θ') / 2) ^ 2) * h3
  rw [len, h, sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * R)]

/-- Step 2, with half sums and half differences: the equation before the division. -/
lemma step_two {O : ℝ × ℝ} {R r d φ : ℝ} (hR : 0 < R) {A B A' B' : ℝ × ℝ} {ψ δ ψ' δ' : ℝ}
    (h : Angles O R r d φ A B ψ δ) (h' : Angles O R r d φ A' B' ψ' δ')
    (p1 : 0 < t (pt O d φ) r A + t (pt O d φ) r A')
    (p2 : 0 < t (pt O d φ) r B + t (pt O d φ) r B') :
    len A A' * (t (pt O d φ) r B + t (pt O d φ) r B')
      = len B B' * (t (pt O d φ) r A + t (pt O d φ) r A') := by
  obtain ⟨x, hx⟩ : ∃ x, x = (ψ - ψ') / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (δ - δ') / 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = R * sin ((δ + δ') / 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = d * sin ((ψ - φ + (ψ' - φ)) / 2) := ⟨_, rfl⟩
  have lA : len A A' = 2 * R * |sin (x - y)| := by
    rw [h.left, h'.left, len_pt O hR]; congr 3; rw [hx, hy]; ring
  have lB : len B B' = 2 * R * |sin (x + y)| := by
    rw [h.right, h'.right, len_pt O hR]; congr 3; rw [hx, hy]; ring
  have s1 : sin δ + sin δ' = 2 * sin ((δ + δ') / 2) * cos y := by rw [sin_add_sin, hy]
  have s2 : sin (ψ - φ) + sin (ψ' - φ) = 2 * sin ((ψ - φ + (ψ' - φ)) / 2) * cos x := by
    rw [sin_add_sin, hx]; congr 3; ring
  have tA : t (pt O d φ) r A + t (pt O d φ) r A' = 2 * (p * cos y - q * cos x) := by
    rw [h.tleft, h'.tleft, hp, hq]; linear_combination R * s1 - d * s2
  have tB : t (pt O d φ) r B + t (pt O d φ) r B' = 2 * (p * cos y + q * cos x) := by
    rw [h.tright, h'.tright, hp, hq]; linear_combination R * s1 + d * s2
  -- the difference of the two conditions for touching
  have hdiff : p * sin y = q * sin x := by
    have c1 : cos δ - cos δ' = -2 * sin ((δ + δ') / 2) * sin y := by rw [cos_sub_cos, hy]
    have c2 : cos (ψ - φ) - cos (ψ' - φ) = -2 * sin ((ψ - φ + (ψ' - φ)) / 2) * sin x := by
      rw [cos_sub_cos, hx]; congr 3; ring
    rw [hp, hq]
    linear_combination (-1 / 2) * (h.touch - h'.touch - R * c1 + d * c2)
  have key : sin (x - y) * (p * cos y + q * cos x) - sin (x + y) * (p * cos y - q * cos x) = 0 := by
    have : sin (x - y) * (p * cos y + q * cos x) - sin (x + y) * (p * cos y - q * cos x)
        = 2 * cos x * cos y * (q * sin x - p * sin y) := by rw [sin_sub, sin_add]; ring
    rw [this, hdiff]; ring
  -- take absolute values
  rw [tA] at p1 ⊢
  rw [tB] at p2 ⊢
  have habs := congrArg abs (sub_eq_zero.1 key)
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p * cos y + q * cos x),
    abs_of_pos (by linarith : 0 < p * cos y - q * cos x)] at habs
  rw [lA, lB]
  linear_combination 4 * R * habs

/-- geo.conics.tangent-chords.proof: the tangent lengths are positive on `S`, they are the distances
to the point of contact, and the two quotients are equal. -/
theorem tangent_chords {O M : ℝ × ℝ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hD : disc M r ⊆ interior O R) :
    (∀ P ∈ circle O R, 0 < t M r P ∧ ∀ Q C, P ≠ Q →
      (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ disc M r = {C} → t M r P = len P C) ∧
    ∀ A ∈ circle O R, ∀ B ∈ circle O R, ∀ A' ∈ circle O R, ∀ B' ∈ circle O R,
      A ≠ B → Touches (disc M r) A B → OnLeft (disc M r) A B →
      A' ≠ B' → Touches (disc M r) A' B' → OnLeft (disc M r) A' B' →
      len A A' / (t M r A + t M r A') = len B B' / (t M r B + t M r B') := by
  refine ⟨fun P hP => ⟨t_pos hD hP, fun Q C ne hC => tangent_length ne hC⟩, ?_⟩
  intro A hA B hB A' hA' B' hB' ne ht hl ne' ht' hl'
  have pA := add_pos (t_pos hD hA) (t_pos hD hA')
  have pB := add_pos (t_pos hD hB) (t_pos hD hB')
  obtain ⟨d, φ, hd, rfl⟩ := exists_polar O M
  have h := radii hR hD
  obtain ⟨ψ, δ, a⟩ := step_one hR hr hd h hA hB ne ht hl
  obtain ⟨ψ', δ', a'⟩ := step_one hR hr hd h hA' hB' ne' ht' hl'
  rw [div_eq_div_iff pA.ne' pB.ne']
  exact step_two hR a a' pA pB

end Arche.Lessons.Conics.TangentChords
