import Arche.Lessons.Conics.Reflection
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A ray through the foci tends to the long axis

Certificate for `geo.table.focal-ray.proof`. The path of the ray is a sequence of points and directions: a
point of the ellipse on the ray from the last point, and the mirror image of the last direction in the
direction of the tangent there.
-/

namespace Arche.Lessons.Next.N10Table.FocalRay

open Real InnerProductGeometry Filter Topology
open scoped EuclideanGeometry
open Arche.Lessons.Conics (Focal.step_one)
open Arche.Lessons.Conics.Focal (Plane ellipse dist_sq)
open Arche.Lessons.Conics.Reflection (tangent self_mem reflection_ellipse q h)

/-! ### Step 1: half angles in a triangle -/

lemma tan_half {x : ℝ} (hx : 0 < sin x) : 0 < 1 + cos x ∧ tan (x / 2) = sin x / (1 + cos x) := by
  have e1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by rw [← sin_two_mul]; congr 1; ring
  have e2 : 1 + cos x = 2 * cos (x / 2) ^ 2 := by
    have := cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this; linarith
  have c0 : cos (x / 2) ≠ 0 := by intro h; rw [e1, h] at hx; simp at hx
  refine ⟨by rw [e2]; positivity, ?_⟩
  rw [e1, e2, tan_eq_sin_div_cos]; field_simp

/-- Step 1. With `s` for half of the perimeter, `tan (θ/2) tan (φ/2) = (s - q)/s`. In the proof `r` is the area
divided by `s`, and `x`, `y`, `z` are the lengths of the tangents to the inscribed circle. -/
theorem step_one {A B C : Plane} (hAB : A ≠ B) (hAC : A ≠ C) (h0 : 0 < ∠ B A C) (hπ : ∠ B A C < π) :
    tan (∠ B A C / 2) * tan (∠ A B C / 2) =
      ((dist A B + dist A C + dist B C) / 2 - dist A B) / ((dist A B + dist A C + dist B C) / 2) := by
  have hBC : B ≠ C := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne hAB.symm] at h0
    exact lt_irrefl _ h0
  have cA := EuclideanGeometry.law_cos B A C
  have cB := EuclideanGeometry.law_cos A B C
  have sn := EuclideanGeometry.law_sin B A C
  rw [EuclideanGeometry.angle_comm C B A, dist_comm C B] at sn
  have sA : 0 < sin (∠ B A C) := sin_pos_of_pos_of_lt_pi h0 hπ
  rw [dist_comm B A, dist_comm C A] at cA
  rw [dist_comm C B] at cB
  have q0 : 0 < dist A B := dist_pos.2 hAB
  have u0 : 0 < dist A C := dist_pos.2 hAC
  have w0 : 0 < dist B C := dist_pos.2 hBC
  -- the area from the two ends of the side
  have area : dist A B * dist A C * sin (∠ B A C) = dist A B * dist B C * sin (∠ A B C) := by
    linear_combination dist A B * sn
  clear sn
  generalize dist A B = Q at *
  generalize dist A C = u at *
  generalize dist B C = w at *
  generalize ∠ B A C = θ at *
  generalize ∠ A B C = φ at *
  have sB : 0 < sin φ := by
    have : 0 < Q * w * sin φ := by rw [← area]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨pA, tA⟩ := tan_half sA
  obtain ⟨pB, tB⟩ := tan_half sB
  -- half of the perimeter, the three tangent lengths, the area and the radius
  obtain ⟨s, hs⟩ : ∃ s, s = (Q + u + w) / 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s - w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s - u := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = s - Q := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = Q * u * sin θ / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Δ / s := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have fA : Q * u * (1 + cos θ) = 2 * s * x := by rw [hx, hs]; linear_combination (1 / 2) * cA
  have fB : Q * w * (1 + cos φ) = 2 * s * y := by rw [hy, hs]; linear_combination (1 / 2) * cB
  have x0 : 0 < x := by
    have : 0 < 2 * s * x := by rw [← fA]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have y0 : 0 < y := by
    have : 0 < 2 * s * y := by rw [← fB]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have hrs : r * s = Δ := by rw [hr]; field_simp
  have t1 : tan (θ / 2) = r / x := by
    rw [tA, div_eq_div_iff pA.ne' x0.ne']
    apply mul_left_cancel₀ (by positivity : 2 * s * (Q * u) ≠ 0)
    linear_combination -2 * r * s * fA - 4 * s * x * hrs - 4 * s * x * hΔ
  have t2 : tan (φ / 2) = r / y := by
    rw [tB, div_eq_div_iff pB.ne' y0.ne']
    apply mul_left_cancel₀ (by positivity : 2 * s * (Q * w) ≠ 0)
    linear_combination -2 * r * s * fB - 4 * s * y * hrs - 4 * s * y * hΔ - 2 * s * y * area
  -- Heron's formula
  have fA' : Q * u * (1 - cos θ) = 2 * y * z := by rw [hy, hz, hs]; linear_combination (-1 / 2) * cA
  have heron : Δ ^ 2 = s * x * y * z := by
    have : Δ ^ 2 = (Q * u * (1 + cos θ)) * (Q * u * (1 - cos θ)) / 4 := by
      rw [hΔ, div_pow, mul_pow, sin_sq]; ring
    rw [this, fA, fA']; ring
  have key : r ^ 2 * s = x * y * z := by
    apply mul_left_cancel₀ s0.ne'
    linear_combination (r * s + Δ) * hrs + heron
  rw [← hs, ← hz, t1, t2, div_mul_div_comm, div_eq_div_iff (by positivity) s0.ne']
  linear_combination key

/-! ### Step 2: one reflection -/

/-- The mirror image of the direction `d` in the direction of the tangent at `P`. -/
noncomputable def mirror (a b : ℝ) (P d : Plane) : Plane := (tangent a b P).direction.reflection d

variable {a b c : ℝ}

/-- `geo.conics.reflection`: a ray from one focus goes to the other. -/
theorem to_focus (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {x : ℝ}
    (hx : x = c ∨ x = -c) {P : Plane} (hP : P ∈ ellipse a b) :
    ∃ r : ℝ, r > 0 ∧ mirror a b P (P - !₂[x, 0]) = r • (!₂[-x, 0] - P) := by
  have ha : 0 < a := hb.trans hab
  have hca : c < a := by nlinarith [mul_pos hb hb]
  have first : ∃ r : ℝ, r > 0 ∧ mirror a b P (P - !₂[c, 0]) = r • (!₂[-c, 0] - P) := by
    have ec : √(a ^ 2 - b ^ 2) = c := by rw [← hc2, sqrt_sq hc.le]
    obtain ⟨-, inst, seg, len, -⟩ := reflection_ellipse hb hab.le hP
    rw [ec] at seg len
    have sum := (Focal.step_one hb hab.le hc.le hc2 hP).2.2
    have R : EuclideanGeometry.reflection (tangent a b P) !₂[c, 0] = P - mirror a b P (P - !₂[c, 0]) := by
      rw [EuclideanGeometry.reflection_apply_of_mem _ _ (self_mem hP), vsub_eq_sub, vadd_eq_add, mirror, ← neg_sub P,
        map_neg]
      abel
    have d1 : dist P (EuclideanGeometry.reflection (tangent a b P) !₂[c, 0]) = dist P !₂[c, 0] :=
      EuclideanGeometry.dist_reflection_eq_of_mem _ (self_mem hP) _
    have far {y : ℝ} (hy : y ^ 2 = c ^ 2) : P ≠ !₂[y, 0] := by
      rintro rfl
      have : y ^ 2 / a ^ 2 = 1 := by have : _ = _ := hP; simpa using this
      rw [hy, div_eq_one_iff_eq (by positivity)] at this
      nlinarith
    have n1 : P - !₂[-c, 0] ≠ 0 := sub_ne_zero.2 (far (by ring))
    have n2 : EuclideanGeometry.reflection (tangent a b P) !₂[c, 0] - P ≠ 0 := by
      intro e
      rw [sub_eq_zero.1 e, dist_self] at d1
      exact far rfl (dist_eq_zero.1 d1.symm)
    obtain ⟨r₁, r₂, h1, h2, e⟩ := (mem_segment_iff_sameRay.1 seg).exists_pos n1 n2
    refine ⟨r₁ / r₂, by positivity, ?_⟩
    rw [R] at e
    have e' : r₂ • mirror a b P (P - !₂[c, 0]) = r₁ • (!₂[-c, 0] - P) := by
      have : r₂ • (P - mirror a b P (P - !₂[c, 0]) - P) = -(r₂ • mirror a b P (P - !₂[c, 0])) := by module
      rw [this] at e
      rw [← neg_neg (r₂ • mirror a b P (P - !₂[c, 0])), ← e]; module
    rw [div_eq_inv_mul, mul_smul, ← e', smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
  rcases hx with rfl | rfl
  · exact first
  · obtain ⟨r, r0, e⟩ := first
    refine ⟨1 / r, by positivity, ?_⟩
    have e' := congrArg (mirror a b P) e
    simp only [mirror, map_smul, Submodule.reflection_reflection] at e'
    rw [neg_neg, one_div, ← neg_sub P !₂[c, 0], e', smul_neg, smul_smul, inv_mul_cancel₀ r0.ne', one_smul,
      mirror, ← neg_sub !₂[-c, 0] P, map_neg]

/-- Step 2. A ray with the direction `d` through the focus `(x, 0)` meets `S` in `P`. After the reflection it
goes through `(-x, 0)`, and the tangent of half the angle has been multiplied by `(a+c)/(a-c)`. -/
theorem step_two (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {x : ℝ}
    (hx : x = c ∨ x = -c) {d P : Plane} {t : ℝ} (ht : 0 < t) (hd : P = !₂[x, 0] + t • d)
    (hP : P ∈ ellipse a b) (h0 : 0 < angle d (!₂[-x, 0] - !₂[x, 0]))
    (hπ : angle d (!₂[-x, 0] - !₂[x, 0]) < π) :
    (∃ s : ℝ, s > 0 ∧ (!₂[-x, 0] : Plane) = P + s • mirror a b P d) ∧
    0 < angle (mirror a b P d) (!₂[x, 0] - !₂[-x, 0]) ∧
    angle (mirror a b P d) (!₂[x, 0] - !₂[-x, 0]) < π ∧
    tan (angle (mirror a b P d) (!₂[x, 0] - !₂[-x, 0]) / 2) =
      (a + c) / (a - c) * tan (angle d (!₂[-x, 0] - !₂[x, 0]) / 2) := by
  have ha : 0 < a := hb.trans hab
  have hca : c < a := by nlinarith [mul_pos hb hb]
  obtain ⟨r, r0, e⟩ := to_focus hb hab hc hc2 hx hP
  obtain ⟨F, hF⟩ : ∃ F : Plane, F = !₂[x, 0] := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : Plane, F' = !₂[-x, 0] := ⟨_, rfl⟩
  rw [← hF, ← hF'] at h0 hπ e ⊢
  rw [← hF] at hd
  have x2 : x ^ 2 = c ^ 2 := by rcases hx with rfl | rfl <;> ring
  -- the three sides
  have dF : dist F F' = 2 * c := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), hF', dist_sq, hF]
    simp; linear_combination 4 * x2
  have sum : dist F P + dist F' P = 2 * a := by
    have := (Focal.step_one hb hab.le hc.le hc2 hP).2.2
    rw [dist_comm F, dist_comm F', hF, hF']
    rcases hx with rfl | rfl
    · exact this
    · rw [neg_neg, add_comm]; exact this
  have hdP : d = t⁻¹ • (P - F) := by
    rw [hd, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hm : mirror a b P d = (t⁻¹ * r) • (F' - P) := by
    rw [mul_smul, ← e, hdP]; simp only [mirror, map_smul]
  have ne1 : F ≠ F' := by intro h; rw [h, dist_self] at dF; linarith
  have aθ : angle d (F' - F) = ∠ F' F P := by
    rw [EuclideanGeometry.angle_comm, hdP, angle_smul_left_of_pos _ _ (by positivity)]; rfl
  rw [aθ] at h0 hπ ⊢
  have ne2 : F ≠ P := by
    intro h
    have hθ : ∠ F' F P = π / 2 := by rw [← h, EuclideanGeometry.angle_self_right]
    -- the focus is not on the ellipse
    have : x ^ 2 / a ^ 2 = 1 := by
      rw [← h, hF] at hP
      have : _ = _ := hP
      simpa using this
    rw [x2, div_eq_one_iff_eq (by positivity)] at this
    nlinarith
  -- the angle at `F'`
  have aφ : angle (mirror a b P d) (F - F') = π - ∠ F F' P := by
    rw [hm, angle_smul_left_of_pos _ _ (by positivity), ← neg_sub P F', angle_neg_left,
      EuclideanGeometry.angle_comm]; rfl
  have T := step_one ne1 ne2 h0 hπ
  have hs : (dist F F' + dist F P + dist F' P) / 2 = a + c := by linarith
  rw [hs, dF, show a + c - 2 * c = a - c by ring] at T
  have pθ : 0 < tan (∠ F' F P / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have pos : 0 < (a - c) / (a + c) := div_pos (by linarith) (by linarith)
  have pφ : 0 < tan (∠ F F' P / 2) := by
    rw [← T] at pos; exact pos_of_mul_pos_right pos pθ.le
  have φ0 : 0 < ∠ F F' P := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h => ?_
    rw [← h] at pφ; simp at pφ
  have φπ : ∠ F F' P < π := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) fun h => ?_
    rw [h, tan_pi_div_two] at pφ; exact lt_irrefl _ pφ
  refine ⟨⟨t / r, by positivity, ?_⟩, by rw [aφ]; linarith, by rw [aφ]; linarith, ?_⟩
  · rw [hm, smul_smul, show t / r * (t⁻¹ * r) = 1 by field_simp]; simp
  · rw [aφ, show (π - ∠ F F' P) / 2 = π / 2 - ∠ F F' P / 2 by ring, tan_pi_div_two_sub]
    have n1 : a - c ≠ 0 := by linarith
    have n2 : a + c ≠ 0 := by linarith
    rw [inv_eq_iff_eq_inv, ← mul_right_inj' pθ.ne', T]
    field_simp

/-! ### The path of the ray -/

/-- The focus through which the ray passes after `k` reflections: `(c, 0)` for even `k`, `(-c, 0)` for odd
`k`. -/
noncomputable def focus (c : ℝ) (k : ℕ) : Plane := !₂[(-1) ^ k * c, 0]

lemma focus_succ (c : ℝ) (k : ℕ) : focus c (k + 1) = !₂[-((-1) ^ k * c), 0] := by
  rw [focus, pow_succ]; congr 2; ring

/-- The path of a ray that starts in `F₁ = (c, 0)`: the points `P 1, P 2, …` in which it is reflected, and its
directions `d 0, d 1, …`. The ray from `P k` with the direction `d k` meets `S` in `P (k+1)`, and there `d k`
is replaced by its mirror image in the tangent. -/
structure Path (a b c : ℝ) (P d : ℕ → Plane) : Prop where
  start : P 0 = !₂[c, 0]
  dir : d 0 ≠ 0
  hit : ∀ k, P (k + 1) ∈ ellipse a b ∧ ∃ t : ℝ, t > 0 ∧ P (k + 1) = P k + t • d k
  turn : ∀ k, d (k + 1) = mirror a b (P (k + 1)) (d k)

/-- The angle `θ_k` between the direction of the ray and the direction to the other focus. -/
noncomputable def θ (c : ℝ) (d : ℕ → Plane) (k : ℕ) : ℝ := angle (d k) (focus c (k + 1) - focus c k)

lemma q_line (a b : ℝ) (X d : Plane) (t : ℝ) :
    q a b (X + t • d) = q a b X + 2 * t * h a b X d + t ^ 2 * q a b d := by
  simp only [q, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma q_pos (ha : 0 < a) (hb : 0 < b) {d : Plane} (hd : d ≠ 0) : 0 < q a b d := by
  have : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra! H
    exact hd (by ext i; fin_cases i <;> simp [H.1, H.2])
  simp only [q]
  rcases this with n | n <;> positivity

lemma q_focus (hb : 0 < b) (hab : b < a) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) (k : ℕ) : q a b (focus c k) < 1 := by
  have ha : 0 < a := hb.trans hab
  have : q a b (focus c k) = c ^ 2 / a ^ 2 := by
    simp only [q, focus]; simp [mul_pow, ← pow_mul, mul_comm k 2]
  rw [this, div_lt_one (by positivity)]; nlinarith [mul_pos hb hb]

/-- What is known of the ray after `k` reflections. -/
structure State (a b c : ℝ) (k : ℕ) (X d : Plane) : Prop where
  ne : d ≠ 0
  on : X = focus c k ∨ X ∈ ellipse a b
  passes : ∃ s : ℝ, s ≥ 0 ∧ focus c k = X + s • d
  pos : 0 < angle d (focus c (k + 1) - focus c k)
  lt : angle d (focus c (k + 1) - focus c k) < π

/-- The ray meets the ellipse. -/
lemma State.hit (hb : 0 < b) (hab : b < a) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {k : ℕ} {X d : Plane}
    (h : State a b c k X d) : ∃ t : ℝ, t > 0 ∧ X + t • d ∈ ellipse a b := by
  obtain ⟨s, s0, hs⟩ := h.passes
  have g := q_pos (hb.trans hab) hb h.ne
  have f := q_focus hb hab hc2 k
  set β := Arche.Lessons.Conics.Reflection.h a b (focus c k) d with hβ
  have disc : β ^ 2 < β ^ 2 + q a b d * (1 - q a b (focus c k)) := by
    have := mul_pos g (sub_pos.2 f); linarith
  have sq := sq_sqrt ((sq_nonneg β).trans disc.le)
  have big : β < √(β ^ 2 + q a b d * (1 - q a b (focus c k))) := lt_sqrt_of_sq_lt disc
  set w := √(β ^ 2 + q a b d * (1 - q a b (focus c k)))
  have t0 : 0 < (w - β) / q a b d := div_pos (by linarith) g
  refine ⟨s + (w - β) / q a b d, by linarith, ?_⟩
  have e : X + (s + (w - β) / q a b d) • d = focus c k + ((w - β) / q a b d) • d := by rw [hs]; module
  change q a b _ = 1
  rw [e, q_line, ← hβ]
  field_simp
  linear_combination sq

/-- The next state, by Step 2. -/
lemma State.next (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {k : ℕ}
    {X d : Plane} (h : State a b c k X d) {t : ℝ} (ht : 0 < t) (hE : X + t • d ∈ ellipse a b) :
    State a b c (k + 1) (X + t • d) (mirror a b (X + t • d) d) ∧
      tan (angle (mirror a b (X + t • d) d) (focus c (k + 2) - focus c (k + 1)) / 2) =
        (a + c) / (a - c) * tan (angle d (focus c (k + 1) - focus c k) / 2) := by
  obtain ⟨s, s0, hs⟩ := h.passes
  have g := q_pos (hb.trans hab) hb h.ne
  have f := q_focus hb hab hc2 k
  -- the ray passes the focus before it meets the ellipse
  have st : s < t := by
    rcases h.on with hX | hX
    · have : s • d = 0 := by rw [← hX] at hs; simpa using hs.symm
      rw [(smul_eq_zero.1 this).resolve_right h.ne]; exact ht
    · have e1 : q a b X = 1 := hX
      have e2 : q a b (X + t • d) = 1 := hE
      rw [q_line, e1] at e2
      rw [hs, q_line, e1] at f
      by_contra! hts
      have b1 : 2 * Arche.Lessons.Conics.Reflection.h a b X d + t * q a b d = 0 := by
        apply mul_left_cancel₀ ht.ne'; linear_combination e2
      have b2 : 0 ≤ s * (2 * Arche.Lessons.Conics.Reflection.h a b X d + s * q a b d) := by
        apply mul_nonneg s0
        have := mul_le_mul_of_nonneg_right hts g.le
        linarith
      linarith
  have hx : (-1) ^ k * c = c ∨ (-1) ^ k * c = -c := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> simp
  have e2 : focus c (k + 2) = focus c k := by simp only [focus, pow_add]; norm_num
  have p1 := h.pos
  have p2 := h.lt
  have eP : X + t • d = focus c k + (t - s) • d := by rw [hs]; module
  have e1 := focus_succ c k
  rw [e2]
  rw [e1] at p1 p2 ⊢
  obtain ⟨⟨r, r0, hr⟩, a1, a2, a3⟩ := step_two hb hab hc hc2 hx (sub_pos.2 st) eP hE p1 p2
  refine ⟨⟨?_, Or.inr hE, ⟨r, r0.le, e1.trans hr⟩, ?_, ?_⟩, a3⟩
  · intro e
    exact h.ne ((LinearIsometryEquiv.map_eq_zero_iff _).1 e)
  · rw [show k + 1 + 1 = k + 2 from rfl, e2, e1]; exact a1
  · rw [show k + 1 + 1 = k + 2 from rfl, e2, e1]; exact a2

lemma Path.states (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {P d : ℕ → Plane}
    (h : Path a b c P d) (h0 : 0 < θ c d 0) (hπ : θ c d 0 < π) (k : ℕ) :
    State a b c k (P k) (d k) ∧ tan (θ c d k / 2) = ((a + c) / (a - c)) ^ k * tan (θ c d 0 / 2) := by
  induction k with
  | zero =>
    have e : P 0 = focus c 0 := by rw [h.start, focus]; simp
    exact ⟨⟨h.dir, Or.inl e, ⟨0, le_rfl, by rw [e]; simp⟩, h0, hπ⟩, by simp⟩
  | succ k ih =>
    obtain ⟨hE, t, ht, e⟩ := h.hit k
    rw [e] at hE
    obtain ⟨a1, a2⟩ := ih.1.next hb hab hc hc2 ht hE
    rw [h.turn k, e]
    refine ⟨a1, ?_⟩
    rw [θ, h.turn k, e, a2, pow_succ, mul_comm (_ ^ k), mul_assoc, ← ih.2]; rfl

open Classical in
/-- The path exists for every direction of the start. -/
theorem exists_path (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {d₀ : Plane}
    (hd : d₀ ≠ 0) (h0 : 0 < angle d₀ (focus c 1 - focus c 0)) (hπ : angle d₀ (focus c 1 - focus c 0) < π) :
    ∃ P d, Path a b c P d ∧ d 0 = d₀ := by
  let τ (X d : Plane) : ℝ := if h : ∃ t : ℝ, t > 0 ∧ X + t • d ∈ ellipse a b then h.choose else 0
  let next (s : Plane × Plane) : Plane × Plane :=
    (s.1 + τ s.1 s.2 • s.2, mirror a b (s.1 + τ s.1 s.2 • s.2) s.2)
  let st (k : ℕ) : Plane × Plane := next^[k] (!₂[c, 0], d₀)
  have succ (k) : st (k + 1) = next (st k) := Function.iterate_succ_apply' _ _ _
  have hτ {k X d} (h : State a b c k X d) : 0 < τ X d ∧ X + τ X d • d ∈ ellipse a b := by
    have := h.hit hb hab hc2
    simp only [τ, dite_eq_left this]; exact this.choose_spec
  have all (k) : State a b c k (st k).1 (st k).2 := by
    induction k with
    | zero =>
      have e : (!₂[c, 0] : Plane) = focus c 0 := by rw [focus]; simp
      exact ⟨hd, Or.inl e, ⟨0, le_rfl, by rw [← e]; simp [st]⟩, h0, hπ⟩
    | succ k ih =>
      rw [succ]
      exact (ih.next hb hab hc hc2 (hτ ih).1 (hτ ih).2).1
  refine ⟨fun k => (st k).1, fun k => (st k).2, ⟨rfl, hd, fun k => ?_, fun k => ?_⟩, rfl⟩
  · simp only [succ]
    exact ⟨(hτ (all k)).2, _, (hτ (all k)).1, rfl⟩
  · simp only [succ]; rfl

/-! ### Step 3: the limit and the numbers -/

lemma lt_arctan {y t : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (h : y - y ^ 3 / 6 + y ^ 5 / 100 < t * (1 - y ^ 2 / 2)) : y < arctan t := by
  have hs := (abs_le.1 (sin_bound (x := y) (by rw [abs_of_pos h0]; exact h1.le))).2
  rw [abs_of_pos h0] at hs
  have hc := one_sub_sq_div_two_le_cos (x := y)
  have pc : 0 < 1 - y ^ 2 / 2 := by nlinarith
  have num : 0 < y - y ^ 3 / 6 + y ^ 5 / 100 := by
    have : 0 < y * (1 - y ^ 2 / 6) := mul_pos h0 (by nlinarith)
    have : 0 < y ^ 5 := by positivity
    nlinarith
  have ht : 0 < t := pos_of_mul_pos_left (num.trans h) pc.le
  have c0 : 0 < cos y := pc.trans_le hc
  have : tan y < t := by
    rw [tan_eq_sin_div_cos, div_lt_iff₀ c0]
    have := mul_le_mul_of_nonneg_left hc ht.le
    linarith
  rw [← arctan_tan (x := y) (by linarith [pi_gt_three]) (by linarith [pi_gt_three])]
  exact arctan_strictMono this

lemma arctan_lt {y t : ℝ} (h0 : 0 < y) (h1 : y < 1) (ht : 0 < t)
    (h : t * (1 - y ^ 2 / 2 + y ^ 4 * (5 / 96)) < y - y ^ 3 / 6 - y ^ 5 / 100) : arctan t < y := by
  have hy : |y| ≤ 1 := by rw [abs_of_pos h0]; exact h1.le
  have hs := (abs_le.1 (sin_bound hy)).1
  have hc := (abs_le.1 (cos_bound hy)).2
  rw [abs_of_pos h0] at hs hc
  have c0 : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have : t < tan y := by
    rw [tan_eq_sin_div_cos, lt_div_iff₀ c0]
    have := mul_le_mul_of_nonneg_left (by linarith : cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 * (5 / 96)) ht.le
    linarith
  rw [← arctan_tan (x := y) (by linarith [pi_gt_three]) (by linarith [pi_gt_three])]
  exact arctan_strictMono this

/-- An angle in degrees between two bounds, from bounds for the tangent of its half. -/
lemma degrees {ψ t lo hi v : ℝ} (hψ : ψ / 2 = arctan t) (h1 : lo < arctan t) (h2 : arctan t < hi)
    (l : (v - 0.05) * 3.1416 ≤ lo * 360) (u : hi * 360 ≤ (v + 0.05) * 3.1415) (hv : 0.05 < v) :
    |ψ * (180 / π) - v| < 0.05 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have p0 := pi_pos
  have e : ψ * (180 / π) - v = (ψ * 180 - v * π) / π := by field_simp
  rw [e, abs_div, abs_of_pos p0, div_lt_iff₀ p0, abs_lt]
  have m1 : (v - 0.05) * π ≤ (v - 0.05) * 3.1416 := by gcongr
  have m2 : (v + 0.05) * 3.1415 ≤ (v + 0.05) * π := by gcongr
  constructor <;> linarith

/-- `geo.table.focal-ray.proof`. The path exists for every start; the ray after `k` reflections passes through a
focus; the formula for `θ_k`; the limit; the numbers for `a = 4`, `b = 3`, `θ₀ = 90°`, where `π - θ_k` is the
angle of the line with the long axis. -/
theorem focal_ray :
    (∀ a b : ℝ, 0 < b → b < a →
      let c := √(a ^ 2 - b ^ 2)
      (∀ d₀ : Plane, d₀ ≠ 0 → 0 < angle d₀ (!₂[-c, 0] - !₂[c, 0]) → angle d₀ (!₂[-c, 0] - !₂[c, 0]) < π →
        ∃ P d, Path a b c P d ∧ d 0 = d₀) ∧
      ∀ P d, Path a b c P d → 0 < θ c d 0 → θ c d 0 < π →
        (∀ k, ∃ s : ℝ, s ≥ 0 ∧ focus c k = P k + s • d k) ∧
        (∀ k, tan (θ c d k / 2) = ((a + c) / (a - c)) ^ k * tan (θ c d 0 / 2)) ∧
        Tendsto (θ c d) atTop (𝓝 π)) ∧
    √(4 ^ 2 - 3 ^ 2) = √7 ∧ (4 + √7) / (4 - √7) = (23 + 8 * √7) / 9 ∧ |(23 + 8 * √7) / 9 - 4.907| < 0.0005 ∧
    ∀ P d, Path 4 3 √7 P d → θ √7 d 0 = π / 2 →
      (∀ k, tan ((π - θ √7 d k) / 2) = (9 / (23 + 8 * √7)) ^ k) ∧
      |(π - θ √7 d 1) * (180 / π) - 23.0| < 0.05 ∧ |(π - θ √7 d 2) * (180 / π) - 4.8| < 0.05 ∧
      |(π - θ √7 d 3) * (180 / π) - 1.0| < 0.05 ∧ |(π - θ √7 d 4) * (180 / π) - 0.2| < 0.05 := by
  have s7 : √7 ^ 2 = 7 := sq_sqrt (by norm_num)
  have l7 : 2.6457 < √7 := lt_sqrt_of_sq_lt (by norm_num)
  have u7 : √7 < 2.6458 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have fac : (4 + √7) / (4 - √7) = (23 + 8 * √7) / 9 := by
    rw [div_eq_div_iff (by linarith) (by norm_num)]; linear_combination 8 * s7
  refine ⟨fun a b hb hab => ?_, by norm_num, fac, by rw [abs_lt]; constructor <;> linarith, fun P d hP h0 => ?_⟩
  · intro c
    have ha : 0 < a := hb.trans hab
    have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := sq_sqrt (by nlinarith)
    have hc : 0 < c := sqrt_pos.2 (by nlinarith)
    have hca : c < a := by nlinarith [mul_pos hb hb]
    have f0 : focus c 0 = !₂[c, 0] := by rw [focus]; simp
    have f1 : focus c 1 = !₂[-c, 0] := by rw [focus]; simp
    refine ⟨fun d₀ hd h0 hπ => exists_path hb hab hc hc2 hd (by rwa [f0, f1]) (by rwa [f0, f1]),
      fun P d hP h0 hπ => ?_⟩
    have S := hP.states hb hab hc hc2 h0 hπ
    refine ⟨fun k => (S k).1.passes, fun k => (S k).2, ?_⟩
    -- the factor is greater than `1`
    have big : 1 < (a + c) / (a - c) := by rw [one_lt_div (by linarith)]; linarith
    have T0 : 0 < tan (θ c d 0 / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have lim : Tendsto (fun k => ((a + c) / (a - c)) ^ k * tan (θ c d 0 / 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt big).atTop_mul_const T0
    have lim2 := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp lim).const_mul 2
    rw [show 2 * (π / 2) = π by ring] at lim2
    refine lim2.congr fun k => ?_
    have p1 : 0 < θ c d k := (S k).1.pos
    have p2 : θ c d k < π := (S k).1.lt
    simp only [Function.comp_apply]
    rw [← (S k).2, arctan_tan (by linarith) (by linarith)]; ring
  · have S := hP.states (by norm_num) (by norm_num) (by positivity) (by rw [s7]; norm_num)
      (by rw [h0]; positivity) (by rw [h0]; linarith [pi_pos])
    have T (k) : tan ((π - θ √7 d k) / 2) = (9 / (23 + 8 * √7)) ^ k := by
      rw [show (π - θ √7 d k) / 2 = π / 2 - θ √7 d k / 2 by ring, tan_pi_div_two_sub, (S k).2, h0, fac,
        show π / 2 / 2 = π / 4 by ring, tan_pi_div_four, mul_one, ← inv_pow, inv_div]
    have A (k) : (π - θ √7 d k) / 2 = arctan ((9 / (23 + 8 * √7)) ^ k) := by
      have p1 : 0 < θ √7 d k := (S k).1.pos
      have p2 : θ √7 d k < π := (S k).1.lt
      rw [← T, arctan_tan (by linarith) (by linarith)]
    have xl : 0.20377 < 9 / (23 + 8 * √7) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have xu : 9 / (23 + 8 * √7) < 0.20378 := by rw [div_lt_iff₀ (by positivity)]; linarith
    set x := 9 / (23 + 8 * √7)
    have x0 : 0 < x := by linarith
    have low (k : ℕ) (hk : k ≠ 0) : (0.20377 : ℝ) ^ k < x ^ k := pow_lt_pow_left₀ xl (by norm_num) hk
    have up (k : ℕ) (hk : k ≠ 0) : x ^ k < (0.20378 : ℝ) ^ k := pow_lt_pow_left₀ xu x0.le hk
    have main (k : ℕ) (hk : k ≠ 0) (lo hi v : ℝ) (a0 : 0 < lo) (a1 : lo < 1) (b0 : 0 < hi) (b1 : hi < 1)
        (h1 : lo - lo ^ 3 / 6 + lo ^ 5 / 100 < 0.20377 ^ k * (1 - lo ^ 2 / 2))
        (h2 : 0.20378 ^ k * (1 - hi ^ 2 / 2 + hi ^ 4 * (5 / 96)) < hi - hi ^ 3 / 6 - hi ^ 5 / 100)
        (l : (v - 0.05) * 3.1416 ≤ lo * 360) (u : hi * 360 ≤ (v + 0.05) * 3.1415) (hv : 0.05 < v) :
        |(π - θ √7 d k) * (180 / π) - v| < 0.05 := by
      refine degrees (A k) (lt_arctan a0 a1 (h1.trans ?_)) (arctan_lt b0 b1 (by positivity) (lt_trans ?_ h2))
        l u hv
      · exact mul_lt_mul_of_pos_right (low k hk) (by nlinarith)
      · exact mul_lt_mul_of_pos_right (up k hk) (by nlinarith [pow_pos b0 4])
    exact ⟨T, main 1 one_ne_zero 0.2004 0.2011 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      main 2 two_ne_zero 0.04146 0.0423 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      main 3 three_ne_zero 0.0083 0.0091 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      main 4 four_ne_zero 0.00131 0.00218 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Arche.Lessons.Next.N10Table.FocalRay
