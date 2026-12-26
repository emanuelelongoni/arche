import Arche.Lessons.Next.N10Shapes.Parts
import Arche.Lessons.Next.N10Shapes.SphereCap
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# The shapes of triangles form a sphere

Certificate for `geo.shapes.sphere.proof`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Sphere
open Complex ComplexConjugate Parts

/-- `|Q|² + |P|²`. -/
def N (a b c : ℂ) : ℝ := ‖Q a b c‖ ^ 2 + ‖P a b c‖ ^ 2
/-- The horizontal coordinate of the shape. -/
def ζ (a b c : ℂ) : ℂ := 2 * Q a b c * conj (P a b c) / (N a b c : ℂ)
/-- The height of the shape. -/
def h (a b c : ℂ) : ℝ := (‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2) / N a b c

variable {a b c : ℂ}

/-- The three points are not all equal. -/
def Differ (a b c : ℂ) : Prop := ¬(a = b ∧ b = c)

lemma N_pos (H : Differ a b c) : 0 < N a b c := by
  unfold N
  by_cases hQ : Q a b c = 0
  · have : P a b c ≠ 0 := fun hP => H (all_eq a b c hP hQ)
    positivity
  · positivity

/-! ### Step 1 -/

lemma on_sphere (H : Differ a b c) : ‖ζ a b c‖ ^ 2 + h a b c ^ 2 = 1 := by
  have n := N_pos H
  have e : ‖ζ a b c‖ = 2 * ‖Q a b c‖ * ‖P a b c‖ / N a b c := by
    rw [ζ, norm_div, norm_mul, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs,
      abs_of_pos n, show ‖(2:ℂ)‖ = 2 by simp]
  rw [e, h, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), N]; ring

/-! ### Step 2 -/

/-- The point does not change under a common factor. -/
lemma scale {x y z : ℂ} {l : ℂ} (hl : l ≠ 0) (hQ : Q x y z = l * Q a b c)
    (hP : P x y z = l * P a b c) : ζ x y z = ζ a b c ∧ h x y z = h a b c := by
  have l2 : ‖l‖ ^ 2 ≠ 0 := by positivity
  have n : N x y z = ‖l‖ ^ 2 * N a b c := by unfold N; rw [hQ, hP, norm_mul, norm_mul]; ring
  constructor
  · have l3 : ((‖l‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast l2
    have m : ((‖l‖ ^ 2 : ℝ) : ℂ) = l * conj l := by rw [mul_conj, normSq_eq_norm_sq]
    rw [ζ, ζ, n, ofReal_mul, hQ, hP, map_mul, show 2 * (l * Q a b c) * (conj l * conj (P a b c)) =
      ((‖l‖ ^ 2 : ℝ) : ℂ) * (2 * Q a b c * conj (P a b c)) by rw [m]; ring,
      mul_div_mul_left _ _ l3]
  · rw [h, h, n, hQ, hP, norm_mul, norm_mul, show (‖l‖ * ‖Q a b c‖) ^ 2 - (‖l‖ * ‖P a b c‖) ^ 2 =
      ‖l‖ ^ 2 * (‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2) by ring, mul_div_mul_left _ _ l2]

lemma one_add_h (H : Differ a b c) : 1 + h a b c = 2 * ‖Q a b c‖ ^ 2 / N a b c := by
  have := (N_pos H).ne'
  rw [h, eq_div_iff this, add_mul, div_mul_cancel₀ _ this, N]; ring

lemma h_eq_neg_one (H : Differ a b c) : h a b c = -1 ↔ Q a b c = 0 := by
  have n := N_pos H
  have := one_add_h H
  constructor
  · intro e
    rw [e, add_neg_cancel, eq_comm, div_eq_zero_iff] at this
    simpa [n.ne'] using this
  · intro e
    rw [e] at this; simp at this; linarith

lemma h_eq_one (H : Differ a b c) : h a b c = 1 ↔ P a b c = 0 := by
  have n := N_pos H
  rw [h, div_eq_one_iff_eq n.ne', N]
  constructor
  · intro e; have : ‖P a b c‖ ^ 2 = 0 := by linarith
    simpa using this
  · intro e; simp [e]

/-- The ratio of the two parts is known from the point. -/
lemma ratio (H : Differ a b c) (hQ : Q a b c ≠ 0) :
    conj (P a b c) / conj (Q a b c) = ζ a b c / (1 + h a b c : ℝ) := by
  have n : (N a b c : ℂ) ≠ 0 := by exact_mod_cast (N_pos H).ne'
  have q : conj (Q a b c) ≠ 0 := by simpa using hQ
  have m : ((‖Q a b c‖ ^ 2 : ℝ) : ℂ) = Q a b c * conj (Q a b c) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [one_add_h H, ofReal_div, ofReal_mul, m, ζ]
  push_cast
  field_simp

/-- The point determines `(Q, P)` up to a common factor. -/
lemma common {x y z : ℂ} (H : Differ a b c) (H' : Differ x y z) (e1 : ζ x y z = ζ a b c)
    (e2 : h x y z = h a b c) : ∃ l ≠ 0, Q x y z = l * Q a b c ∧ P x y z = l * P a b c := by
  by_cases k : h a b c = -1
  · have q := (h_eq_neg_one H).1 k
    have q' := (h_eq_neg_one H').1 (e2.trans k)
    have p : P a b c ≠ 0 := fun p => H (all_eq a b c p q)
    have p' : P x y z ≠ 0 := fun p => H' (all_eq x y z p q')
    exact ⟨P x y z / P a b c, div_ne_zero p' p, by simp [q, q'], (div_mul_cancel₀ _ p).symm⟩
  · have q : Q a b c ≠ 0 := fun q => k ((h_eq_neg_one H).2 q)
    have q' : Q x y z ≠ 0 := fun q => k (e2 ▸ (h_eq_neg_one H').2 q)
    refine ⟨Q x y z / Q a b c, div_ne_zero q' q, (div_mul_cancel₀ _ q).symm, ?_⟩
    have r := (ratio H' q').trans ((by rw [e1, e2] : _ = _).trans (ratio H q).symm)
    rw [← map_div₀, ← map_div₀] at r
    have r' := (starRingEnd ℂ).injective r
    rw [div_eq_div_iff q' q] at r'
    field_simp
    linear_combination r'

/-- Two triples have the same point exactly if a similarity `z ↦ λz + μ` carries one to the
other. -/
lemma same_shape {x y z : ℂ} (H : Differ a b c) (H' : Differ x y z) :
    (ζ x y z = ζ a b c ∧ h x y z = h a b c) ↔
      ∃ l m : ℂ, l ≠ 0 ∧ x = l * a + m ∧ y = l * b + m ∧ z = l * c + m := by
  constructor
  · rintro ⟨e1, e2⟩
    obtain ⟨l, hl, hQ, hP⟩ := common H H' e1 e2
    refine ⟨l, g x y z - l * g a b c, hl, ?_, ?_, ?_⟩
    · linear_combination eq_a x y z + hQ + hP - l * eq_a a b c
    · linear_combination eq_b x y z + ω * hQ + ω ^ 2 * hP - l * eq_b a b c
    · linear_combination eq_c x y z + ω ^ 2 * hQ + ω * hP - l * eq_c a b c
  · rintro ⟨l, m, hl, rfl, rfl, rfl⟩
    refine scale hl ?_ ?_
    · unfold Q; linear_combination m / 3 * sum_ω
    · unfold P; linear_combination m / 3 * sum_ω

/-- The triple with the parts `q` and `p`. -/
lemma build (q p : ℂ) : ∃ a b c, Q a b c = q ∧ P a b c = p := by
  obtain ⟨-, hP, hQ⟩ := back 0 p q
  exact ⟨_, _, _, hQ, hP⟩

/-- Every point of the sphere occurs. -/
lemma onto (w : ℂ) (t : ℝ) (e : ‖w‖ ^ 2 + t ^ 2 = 1) :
    ∃ a b c, Differ a b c ∧ ζ a b c = w ∧ h a b c = t := by
  have differ {a b c : ℂ} (k : Q a b c ≠ 0 ∨ P a b c ≠ 0) : Differ a b c := by
    rintro ⟨rfl, rfl⟩
    rcases k with k | k
    · exact k (by unfold Q; linear_combination a / 3 * sum_ω)
    · exact k (by unfold P; linear_combination a / 3 * sum_ω)
  by_cases k : t = -1
  · obtain ⟨a, b, c, hQ, hP⟩ := build 0 1
    refine ⟨a, b, c, differ (Or.inr (by simp [hP])), ?_, by simp [h, N, hQ, hP, k]⟩
    have : w = 0 := by rw [k] at e; simpa using e
    simp [ζ, hQ, this]
  · have t1 : -1 ≤ t := by nlinarith [sq_nonneg ‖w‖]
    have t2 : 0 < 1 + t := by
      rcases t1.lt_or_eq with h | h
      · linarith
      · exact absurd h.symm k
    obtain ⟨a, b, c, hQ, hP⟩ := build 1 (conj w / (1 + t : ℝ))
    have p2 : ‖P a b c‖ ^ 2 = (1 - t) / (1 + t) := by
      rw [hP, norm_div, RCLike.norm_conj, norm_real, Real.norm_eq_abs, abs_of_pos t2, div_pow,
        show ‖w‖ ^ 2 = (1 - t) * (1 + t) by linear_combination e]
      field_simp
    have n : N a b c = 2 / (1 + t) := by
      rw [N, hQ, p2]; field_simp; norm_num
    refine ⟨a, b, c, differ (Or.inl (by simp [hQ])), ?_, ?_⟩
    · have : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast t2.ne'
      rw [ζ, n, hQ, hP, map_div₀, conj_conj, conj_ofReal, ofReal_div]
      field_simp
      push_cast; ring
    · rw [h, n, hQ, p2]; field_simp; norm_num; ring

/-! ### Step 3 -/

lemma sum_eq : ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 = 9 * N a b c := sum_sq a b c

/-- Part (b), the formula. -/
lemma height (H : Differ a b c) :
    h a b c = 4 * √3 * F a b c / (‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2) := by
  have n := N_pos H
  rw [sum_eq, F_eq, h]
  field_simp
  linear_combination -(‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2) * 3 * sq3

/-- `2 Re(u Q P̄) = N Re(u ζ)`. -/
lemma re_ζ (H : Differ a b c) (u : ℂ) :
    2 * (u * (Q a b c * conj (P a b c))).re = N a b c * (u * ζ a b c).re := by
  have n : (N a b c : ℂ) ≠ 0 := by exact_mod_cast (N_pos H).ne'
  rw [← re_ofReal_mul, ← re_ofReal_mul]
  congr 1
  rw [ζ]; field_simp; push_cast; ring

lemma side_a (H : Differ a b c) : ‖b - c‖ ^ 2 = 3 * N a b c * (1 - (ζ a b c).re) := by
  have := re_ζ H 1
  rw [one_mul, one_mul] at this
  rw [sq_bc a b c, this, N]; ring
lemma side_b (H : Differ a b c) :
    ‖c - a‖ ^ 2 = 3 * N a b c * (1 - (ω ^ 2 * ζ a b c).re) := by
  rw [sq_ca a b c, re_ζ H, N]; ring
lemma side_c (H : Differ a b c) :
    ‖a - b‖ ^ 2 = 3 * N a b c * (1 - (ω * ζ a b c).re) := by
  rw [sq_ab a b c, re_ζ H, N]; ring

/-! ### Step 4 -/

lemma mirror : ζ (conj a) (conj b) (conj c) = ζ a b c ∧
    h (conj a) (conj b) (conj c) = -h a b c := by
  have w2 : conj ω ^ 2 = ω := by rw [conj_ω]; linear_combination ω * cube_ω
  have hQ : Q (conj a) (conj b) (conj c) = conj (P a b c) := by
    simp only [Q, P, map_div₀, map_add, map_mul, map_pow, map_ofNat]; rw [w2, conj_ω]
  have hP : P (conj a) (conj b) (conj c) = conj (Q a b c) := by
    simp only [Q, P, map_div₀, map_add, map_mul, map_pow, map_ofNat]; rw [w2, conj_ω]
  have hN : N (conj a) (conj b) (conj c) = N a b c := by
    rw [N, hQ, hP, RCLike.norm_conj, RCLike.norm_conj, N, add_comm]
  constructor
  · rw [ζ, hN, hQ, hP, conj_conj, ζ]; ring
  · rw [h, hN, hQ, hP, RCLike.norm_conj, RCLike.norm_conj, h]; ring

lemma next : ζ b c a = ω ^ 2 * ζ a b c ∧ h b c a = h a b c := by
  have hN : N b c a = N a b c := by
    rw [N, Q_next, P_next, norm_mul, norm_mul, norm_pow, norm_ω, N]; ring
  constructor
  · rw [ζ, hN, Q_next, P_next, map_mul, map_pow, conj_ω, ζ]
    linear_combination 2 * ω ^ 2 * Q a b c * conj (P a b c) / (N a b c : ℂ) * cube_ω
  · rw [h, hN, Q_next, P_next, norm_mul, norm_mul, norm_pow, norm_ω, h]; ring

lemma swap : ζ a c b = conj (ζ a b c) ∧ h a c b = -h a b c := by
  have hQ : Q a c b = P a b c := by unfold Q P; ring
  have hP : P a c b = Q a b c := by unfold Q P; ring
  have hN : N a c b = N a b c := by rw [N, hQ, hP, N, add_comm]
  constructor
  · rw [ζ, hN, hQ, hP, ζ, map_div₀, map_mul, map_mul, conj_conj, conj_ofReal, map_ofNat]; ring
  · rw [h, hN, hQ, hP, h]; ring

/-! ### Step 5 -/

/-- `x ≥ y + z` is `Re ζ ≤ -1/2`. -/
lemma cap_iff (H : Differ a b c) :
    ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 ≤ ‖b - c‖ ^ 2 ↔ (ζ a b c).re ≤ -1/2 := by
  have n := N_pos H
  have s := sum_eq (a := a) (b := b) (c := c)
  have x := side_a H
  constructor
  · intro k
    have : 0 ≤ N a b c * (-1/2 - (ζ a b c).re) := by linarith
    linarith [nonneg_of_mul_nonneg_right this n]
  · intro k
    have : 0 ≤ N a b c * (-1/2 - (ζ a b c).re) := mul_nonneg n.le (by linarith)
    linarith

lemma differ_next (H : Differ a b c) : Differ b c a := by
  rintro ⟨rfl, rfl⟩; exact H ⟨rfl, rfl⟩

lemma cap_iff_b (H : Differ a b c) :
    ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 ≤ ‖c - a‖ ^ 2 ↔ (ω ^ 2 * ζ a b c).re ≤ -1/2 := by
  rw [cap_iff (differ_next H), next.1]

lemma cap_iff_c (H : Differ a b c) :
    ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 ≤ ‖a - b‖ ^ 2 ↔ (ω * ζ a b c).re ≤ -1/2 := by
  rw [cap_iff (differ_next (differ_next H)), next.1, next.1, ← mul_assoc,
    show ω ^ 2 * ω ^ 2 = ω by linear_combination ω * cube_ω]

/-- The angle at `a` is right or obtuse exactly for `x ≥ y + z`. -/
lemma angle_iff : Real.pi / 2 ≤ EuclideanGeometry.angle b a c ↔
    ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 ≤ ‖b - c‖ ^ 2 := by
  have e := norm_sub_sq_real (b - a) (c - a)
  rw [sub_sub_sub_cancel_right, norm_sub_rev b a] at e
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.pi_div_two_le_arccos, vsub_eq_sub,
    vsub_eq_sub]
  constructor
  · intro k
    have : inner ℝ (b - a) (c - a) ≤ 0 := by
      by_contra! p
      have n1 : 0 < ‖b - a‖ := norm_pos_iff.2 fun z => by simp [z] at p
      have n2 : 0 < ‖c - a‖ := norm_pos_iff.2 fun z => by simp [z] at p
      have : 0 < inner ℝ (b - a) (c - a) / (‖b - a‖ * ‖c - a‖) := by positivity
      linarith
    linarith
  · intro k
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The shape of the triples with `a = b ≠ c` is one point, on the equator. -/
lemma two_equal (H : Differ a a c) : ζ a a c = ω ^ 2 ∧ h a a c = 0 := by
  have hQ : Q a a c = ω * ((c - a) / 3) := by unfold Q; linear_combination a / 3 * sum_ω
  have hP : P a a c = ω ^ 2 * ((c - a) / 3) := by unfold P; linear_combination a / 3 * sum_ω
  have n := N_pos H
  have e : N a a c = 2 * ‖(c - a) / 3‖ ^ 2 := by
    rw [N, hQ, hP, norm_mul, norm_mul, norm_pow, norm_ω]; ring
  have nc : (N a a c : ℂ) ≠ 0 := by exact_mod_cast n.ne'
  constructor
  · have m : ((‖(c - a) / 3‖ ^ 2 : ℝ) : ℂ) = (c - a) / 3 * conj ((c - a) / 3) := by
      rw [mul_conj, normSq_eq_norm_sq]
    rw [ζ, div_eq_iff nc, e, ofReal_mul, m, hQ, hP, map_mul, map_pow, conj_ω]
    push_cast
    linear_combination 2 * ω ^ 2 * ((c - a) / 3 * conj ((c - a) / 3)) * cube_ω
  · rw [h, hQ, hP, norm_mul, norm_mul, norm_pow, norm_ω]; simp

/-- A common point of the caps for `a` and `b` belongs to a triple with `a = b`. -/
lemma common_ab : (‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 ≤ ‖b - c‖ ^ 2 ∧
    ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 ≤ ‖c - a‖ ^ 2) ↔ a = b := by
  constructor
  · rintro ⟨h1, h2⟩
    have : ‖a - b‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    simpa [sub_eq_zero] using this
  · rintro rfl; simp [norm_sub_rev]

/-- The caps for `a` and `b` have exactly the point `(ω², 0)` in common. -/
lemma touch_ab {w : ℂ} {t : ℝ} (e : ‖w‖ ^ 2 + t ^ 2 = 1) :
    (w.re ≤ -1/2 ∧ (ω ^ 2 * w).re ≤ -1/2) ↔ w = ω ^ 2 ∧ t = 0 := by
  obtain ⟨a, b, c, H, rfl, rfl⟩ := onto w t e
  rw [← cap_iff H, ← cap_iff_b H, common_ab]
  constructor
  · rintro rfl; exact two_equal H
  · rintro ⟨e1, e2⟩
    have H' : Differ (0:ℂ) 0 1 := by simp [Differ]
    obtain ⟨k1, k2⟩ := two_equal H'
    obtain ⟨l, m, -, h1, h2, -⟩ := (same_shape H' H).1 ⟨e1.trans k1.symm, e2.trans k2.symm⟩
    rw [h1, h2]

lemma turn_sq (w : ℂ) : ‖ω ^ 2 * w‖ = ‖w‖ := by rw [norm_mul, norm_pow, norm_ω]; simp

/-- The caps for `b` and `c` have exactly the point `(1, 0)` in common. -/
lemma touch_bc {w : ℂ} {t : ℝ} (e : ‖w‖ ^ 2 + t ^ 2 = 1) :
    ((ω ^ 2 * w).re ≤ -1/2 ∧ (ω * w).re ≤ -1/2) ↔ w = 1 ∧ t = 0 := by
  have k := touch_ab (w := ω ^ 2 * w) (t := t) (by rw [turn_sq, e])
  rw [← mul_assoc, show ω ^ 2 * ω ^ 2 = ω by linear_combination ω * cube_ω] at k
  rw [k, mul_eq_left₀ (pow_ne_zero 2 ω_ne)]

/-- The caps for `c` and `a` have exactly the point `(ω, 0)` in common. -/
lemma touch_ca {w : ℂ} {t : ℝ} (e : ‖w‖ ^ 2 + t ^ 2 = 1) :
    ((ω * w).re ≤ -1/2 ∧ w.re ≤ -1/2) ↔ w = ω ∧ t = 0 := by
  have k := touch_bc (w := ω ^ 2 * w) (t := t) (by rw [turn_sq, e])
  rw [← mul_assoc, ← mul_assoc, show ω ^ 2 * ω ^ 2 = ω by linear_combination ω * cube_ω,
    show ω * ω ^ 2 = 1 by linear_combination cube_ω, one_mul] at k
  rw [k]
  refine and_congr_left fun _ => ⟨fun m => ?_, fun m => ?_⟩
  · linear_combination ω * m - w * cube_ω
  · rw [m]; linear_combination cube_ω

/-- `geo.shapes.sphere.proof`. The coordinates on the unit sphere of `ℝ³` are
`(Re ζ, Im ζ, h)`; the last part of (e) uses them. -/
theorem sphere :
    -- (a)
    (∀ a b c, Differ a b c → ‖ζ a b c‖ ^ 2 + h a b c ^ 2 = 1) ∧
    (∀ a b c x y z, Differ a b c → Differ x y z →
      ((ζ x y z = ζ a b c ∧ h x y z = h a b c) ↔
        ∃ l m : ℂ, l ≠ 0 ∧ x = l * a + m ∧ y = l * b + m ∧ z = l * c + m)) ∧
    (∀ (w : ℂ) (t : ℝ), ‖w‖ ^ 2 + t ^ 2 = 1 →
      ∃ a b c, Differ a b c ∧ ζ a b c = w ∧ h a b c = t) ∧
    -- (b)
    (∀ a b c, Differ a b c →
      h a b c = 4 * √3 * F a b c / (‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2) ∧
      (h a b c = 0 ↔ Collinear ℝ {a, b, c}) ∧
      (h a b c = 1 ↔ Equilateral a b c ∧ 0 < F a b c) ∧
      (h a b c = -1 ↔ Equilateral a b c ∧ F a b c < 0)) ∧
    -- (c)
    (∀ a b c, Differ a b c →
      let s := ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2
      ‖b - c‖ ^ 2 / s = (1 - (ζ a b c).re) / 3 ∧
      ‖c - a‖ ^ 2 / s = (1 - (ω ^ 2 * ζ a b c).re) / 3 ∧
      ‖a - b‖ ^ 2 / s = (1 - (ω * ζ a b c).re) / 3) ∧
    -- (d)
    (∀ a b c, (ζ (conj a) (conj b) (conj c) = ζ a b c ∧
        h (conj a) (conj b) (conj c) = -h a b c) ∧
      (ζ b c a = exp ((4 * Real.pi / 3 : ℝ) * I) * ζ a b c ∧ h b c a = h a b c) ∧
      (ζ a c b = conj (ζ a b c) ∧ h a c b = -h a b c)) ∧
    -- (e)
    (∀ a b c, Differ a b c →
      (‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 ≤ ‖b - c‖ ^ 2 ↔ (ζ a b c).re ≤ -1/2) ∧
      (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 ≤ ‖c - a‖ ^ 2 ↔ (ω ^ 2 * ζ a b c).re ≤ -1/2) ∧
      (‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 ≤ ‖a - b‖ ^ 2 ↔ (ω * ζ a b c).re ≤ -1/2) ∧
      (‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 ≤ ‖b - c‖ ^ 2 ↔
        Real.pi / 2 ≤ EuclideanGeometry.angle b a c)) ∧
    (∀ (w : ℂ) (t : ℝ), ‖w‖ ^ 2 + t ^ 2 = 1 →
      ((w.re ≤ -1/2 ∧ (ω ^ 2 * w).re ≤ -1/2) ↔ w = ω ^ 2 ∧ t = 0) ∧
      (((ω ^ 2 * w).re ≤ -1/2 ∧ (ω * w).re ≤ -1/2) ↔ w = 1 ∧ t = 0) ∧
      (((ω * w).re ≤ -1/2 ∧ w.re ≤ -1/2) ↔ w = ω ∧ t = 0)) ∧
    SphereCap.area {s | (s : SphereCap.E3) 0 ≤ -1/2} = ENNReal.ofReal Real.pi ∧
    SphereCap.area Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  refine ⟨fun a b c => on_sphere, fun a b c x y z => same_shape, onto, ?_, ?_, ?_, ?_,
    fun w t e => ⟨touch_ab e, touch_bc e, touch_ca e⟩, SphereCap.area_cap, SphereCap.total⟩
  · intro a b c H
    have n := N_pos H
    refine ⟨height H, ?_, ?_, ?_⟩
    · rw [height H, sum_eq, ← F_zero, div_eq_zero_iff]
      simp [n.ne']
    · rw [h_eq_one H, P_zero]
      exact or_iff_left H
    · rw [h_eq_neg_one H, Q_zero]
      exact or_iff_left H
  · intro a b c H
    have n := N_pos H
    simp only
    rw [sum_eq, side_a H, side_b H, side_c H]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro a b c
    refine ⟨mirror, ?_, swap⟩
    rw [show exp ((4 * Real.pi / 3 : ℝ) * I) = ω ^ 2 by
      rw [ω, ← exp_natCast_mul]; congr 1; push_cast; ring]
    exact next
  · intro a b c H
    exact ⟨cap_iff H, cap_iff_b H, cap_iff_c H, angle_iff.symm⟩

end Arche.Lessons.Next.N10Shapes.Sphere
