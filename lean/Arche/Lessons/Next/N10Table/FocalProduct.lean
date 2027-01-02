import Arche.Lessons.Next.N10Table.SharedB

/-!
# The conic that a line touches

Certificate for `geo.table.focal-product.proof`. The foci of the ellipses and hyperbolas come from
`Conics/Focal.lean`.
-/

namespace Arche.Lessons.Next.N10Table.FocalProduct
open Arche.Lessons.Conics
open Arche.Lessons.Conics.Focal (Plane ellipse hyperbola)
open SharedB

/-- The number `k(L)` of the line `ux + vy = w`. -/
def k (c u w : ℝ) : ℝ := (w - c * u) * (w + c * u)

lemma k_eq (c u w : ℝ) : k c u w = w ^ 2 - c ^ 2 * u ^ 2 := by unfold k; ring

/-- Step 1. The point of contact would be `(Au/w, Bv/w)`. -/
theorem step_one {A B u v w : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hw : w ≠ 0) :
    IsTangent A B (Line u v w) ↔ A * u ^ 2 + B * v ^ 2 = w ^ 2 := by
  have eT (P : Plane) : Tan A B P = Line (P 0 / A) (P 1 / B) 1 := by
    ext X; change _ = _ ↔ _ = _
    rw [mul_div_right_comm, mul_div_right_comm]
  constructor
  · rintro ⟨P, hP, e⟩
    have n : 0 < (P 0 / A) ^ 2 + (P 1 / B) ^ 2 := by
      by_contra! H
      have h0 : P 0 / A = 0 := by nlinarith [sq_nonneg (P 0 / A), sq_nonneg (P 1 / B)]
      have h1 : P 1 / B = 0 := by nlinarith [sq_nonneg (P 0 / A), sq_nonneg (P 1 / B)]
      have : P 0 * (P 0 / A) + P 1 * (P 1 / B) = 1 := by rw [← hP]; ring
      rw [h0, h1] at this; simp at this
    rw [eT] at e
    -- the two equations of the line are proportional, with the factor `w`
    have n' : 0 < u ^ 2 + v ^ 2 := by
      by_contra! H
      have h0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have h1 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hm : P ∈ Line (P 0 / A) (P 1 / B) 1 := by
        change _ = _; rw [← hP]; ring
      rw [← e] at hm
      have hm' : u * P 0 + v * P 1 = w := hm
      rw [h0, h1] at hm'; exact hw (by linarith)
    obtain ⟨r, -, h1, h2, h3⟩ := Line_eq n n' e.symm
    have hr : w = r := by linarith
    have x0 : P 0 = A * u / w := by rw [h1, ← hr]; field_simp
    have y0 : P 1 = B * v / w := by rw [h2, ← hr]; field_simp
    rw [x0, y0] at hP
    field_simp at hP
    linear_combination hP
  · intro h
    refine ⟨!₂[A * u / w, B * v / w], ?_, ?_⟩
    · change (A * u / w) ^ 2 / A + (B * v / w) ^ 2 / B = 1
      field_simp; linear_combination h
    · rw [eT]
      ext X
      change _ = _ ↔ A * u / w / A * X 0 + B * v / w / B * X 1 = 1
      have : A * u / w / A * X 0 + B * v / w / B * X 1 = (u * X 0 + v * X 1) / w := by field_simp
      rw [this, div_eq_one_iff_eq hw]

/-- A line through the centre is no tangent of an ellipse. -/
theorem not_through_centre {A B u v : ℝ} :
    ¬ IsTangent A B (Line u v 0) := by
  rintro ⟨P, hP, e⟩
  have : (0 : Plane) ∈ Line u v 0 := by change _ = _; simp
  rw [e] at this
  have h : P 0 * (0 : Plane) 0 / A + P 1 * (0 : Plane) 1 / B = 1 := this
  simp at h

/-- For an ellipse the first step holds without `w ≠ 0`. -/
theorem step_one_ellipse {A B u v w : ℝ} (hA : 0 < A) (hB : 0 < B) (n : 0 < u ^ 2 + v ^ 2) :
    IsTangent A B (Line u v w) ↔ A * u ^ 2 + B * v ^ 2 = w ^ 2 := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨fun h => absurd h not_through_centre, fun h => ?_⟩
    exfalso
    have : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! H; rw [H.1, H.2] at n; simp at n
    have : 0 < A * u ^ 2 + B * v ^ 2 := by rcases this with n | n <;> positivity
    rw [h] at this; simp at this
  · exact step_one hA.ne' hB.ne' hw

/-- The tangents of an ellipse are the lines that have exactly one point in common with the ellipse and
its interior. -/
theorem tangent_iff_touches {A B u v w : ℝ} (hA : 0 < A) (hB : 0 < B) (n : 0 < u ^ 2 + v ^ 2) :
    IsTangent A B (Line u v w) ↔
      ∃ M, Line u v w ∩ {X : Plane | X 0 ^ 2 / A + X 1 ^ 2 / B ≤ 1} = {M} := by
  rw [step_one_ellipse hA hB n]
  have hn : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! H; rw [H.1, H.2] at n; simp at n
  set S := A * u ^ 2 + B * v ^ 2 with hS
  have S0 : 0 < S := by rcases hn with n | n <;> positivity
  set m := v ^ 2 / A + u ^ 2 / B with hm
  have m0 : 0 < m := by rcases hn with n | n <;> positivity
  -- the points of the line, counted from the possible point of contact
  let X (s : ℝ) : Plane := !₂[w * (A * u) / S + s * v, w * (B * v) / S - s * u]
  have X0 (s) : X s 0 = w * (A * u) / S + s * v := rfl
  have X1 (s) : X s 1 = w * (B * v) / S - s * u := rfl
  have on (s) : X s ∈ Line u v w := by
    change u * X s 0 + v * X s 1 = w
    rw [X0, X1]; field_simp; rw [hS]; ring
  have q (s) : X s 0 ^ 2 / A + X s 1 ^ 2 / B = w ^ 2 / S + s ^ 2 * m := by
    rw [X0, X1, hm]
    have : (w * (A * u) / S + s * v) ^ 2 / A + (w * (B * v) / S - s * u) ^ 2 / B
        = w ^ 2 * (A * u ^ 2 + B * v ^ 2) / S ^ 2 + s ^ 2 * (v ^ 2 / A + u ^ 2 / B) := by
      field_simp; ring
    rw [this, ← hS]; field_simp
  have inj {s t} (h : X s = X t) : s = t := by
    have h0 : X s 0 = X t 0 := by rw [h]
    have h1 : X s 1 = X t 1 := by rw [h]
    rw [X0, X0] at h0; rw [X1, X1] at h1
    have : (s - t) * (u ^ 2 + v ^ 2) = 0 := by linear_combination v * h0 - u * h1
    linarith [(mul_eq_zero.1 this).resolve_right n.ne']
  constructor
  · intro h
    refine ⟨X 0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨on 0, ?_⟩, ?_⟩⟩
    · change X 0 0 ^ 2 / A + X 0 1 ^ 2 / B ≤ 1
      rw [q, ← h, div_self S0.ne']; simp
    · rintro Y ⟨hY, hY'⟩
      have hY : u * Y 0 + v * Y 1 = w := hY
      have hY' : Y 0 ^ 2 / A + Y 1 ^ 2 / B ≤ 1 := hY'
      obtain ⟨s, rfl⟩ : ∃ s, Y = X s := by
        have p0 := on 0
        have p0 : u * X 0 0 + v * X 0 1 = w := p0
        refine ⟨(v * (Y 0 - X 0 0) - u * (Y 1 - X 0 1)) / (u ^ 2 + v ^ 2), ext2 ?_ ?_⟩
        · have : X ((v * (Y 0 - X 0 0) - u * (Y 1 - X 0 1)) / (u ^ 2 + v ^ 2)) 0
            = X 0 0 + (v * (Y 0 - X 0 0) - u * (Y 1 - X 0 1)) / (u ^ 2 + v ^ 2) * v := by
              rw [X0, X0]; ring
          rw [this]; field_simp; linear_combination u * (hY - p0)
        · have : X ((v * (Y 0 - X 0 0) - u * (Y 1 - X 0 1)) / (u ^ 2 + v ^ 2)) 1
            = X 0 1 - (v * (Y 0 - X 0 0) - u * (Y 1 - X 0 1)) / (u ^ 2 + v ^ 2) * u := by
              rw [X1, X1]; ring
          rw [this]; field_simp; linear_combination v * (hY - p0)
      rw [q, ← h, div_self S0.ne'] at hY'
      have : s = 0 := by
        by_contra hs
        have : 0 < s ^ 2 * m := by positivity
        linarith
      rw [this]
  · rintro ⟨M, hM⟩
    -- the common points come in pairs `X s`, `X (-s)`
    have key (s) (hs : w ^ 2 / S + s ^ 2 * m ≤ 1) : s = 0 := by
      have a1 : X s ∈ Line u v w ∩ {X : Plane | X 0 ^ 2 / A + X 1 ^ 2 / B ≤ 1} :=
        ⟨on s, by change X s 0 ^ 2 / A + X s 1 ^ 2 / B ≤ 1; rwa [q]⟩
      have a2 : X (-s) ∈ Line u v w ∩ {X : Plane | X 0 ^ 2 / A + X 1 ^ 2 / B ≤ 1} :=
        ⟨on _, by
        change X (-s) 0 ^ 2 / A + X (-s) 1 ^ 2 / B ≤ 1; rw [q, neg_sq]; exact hs⟩
      rw [hM] at a1 a2
      have := inj ((Set.mem_singleton_iff.1 a1).trans (Set.mem_singleton_iff.1 a2).symm)
      linarith
    have le : w ^ 2 / S ≤ 1 := by
      have hM0 : M ∈ Line u v w ∩ {X : Plane | X 0 ^ 2 / A + X 1 ^ 2 / B ≤ 1} := hM ▸ rfl
      have h1 : u * M 0 + v * M 1 = w := hM0.1
      have h2 : M 0 ^ 2 / A + M 1 ^ 2 / B ≤ 1 := hM0.2
      rw [div_le_one S0, ← h1]
      have : S * (M 0 ^ 2 / A + M 1 ^ 2 / B) - (u * M 0 + v * M 1) ^ 2
          = (B * v * M 0 - A * u * M 1) ^ 2 / (A * B) := by rw [hS]; field_simp; ring
      have : 0 ≤ (B * v * M 0 - A * u * M 1) ^ 2 / (A * B) := by positivity
      nlinarith
    have := key √((1 - w ^ 2 / S) / m) (by
      rw [Real.sq_sqrt (div_nonneg (by linarith) m0.le), div_mul_cancel₀ _ m0.ne']; linarith)
    rw [Real.sqrt_eq_zero (div_nonneg (by linarith) m0.le), div_eq_zero_iff, or_iff_left m0.ne'] at this
    have : w ^ 2 / S = 1 := by linarith
    rw [div_eq_one_iff_eq S0.ne'] at this
    exact this.symm

/-- The ellipses with the foci `(c, 0)` and `(-c, 0)` are the curves with `a² = b² + c²`. -/
theorem foci_ellipse {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ellipse a b = {X | dist X !₂[c, 0] + dist X !₂[-c, 0] = 2 * a} ↔ a ^ 2 = b ^ 2 + c ^ 2 := by
  constructor
  · intro h
    have : (!₂[0, b] : Plane) ∈ ellipse a b := by
      change (0 : ℝ) ^ 2 / a ^ 2 + b ^ 2 / b ^ 2 = 1
      field_simp; ring
    rw [h] at this
    have h1 : dist (!₂[0, b] : Plane) !₂[c, 0] + dist (!₂[0, b] : Plane) !₂[-c, 0] = 2 * a := this
    have e : dist (!₂[0, b] : Plane) !₂[-c, 0] = dist (!₂[0, b] : Plane) !₂[c, 0] := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Focal.dist_sq, Focal.dist_sq]
      change (0 - -c) ^ 2 + (b - 0) ^ 2 = (0 - c) ^ 2 + (b - 0) ^ 2
      ring
    have h2 := Focal.dist_sq (!₂[0, b] : Plane) c 0
    have h3 : dist (!₂[0, b] : Plane) !₂[c, 0] = a := by linarith
    rw [h3] at h2
    have h4 : a ^ 2 = (0 - c) ^ 2 + (b - 0) ^ 2 := h2
    linear_combination h4
  · intro h
    have hab : b ≤ a := by nlinarith
    have := Focal.focal.1 a b hb hab
    rwa [show a ^ 2 - b ^ 2 = c ^ 2 by rw [h]; ring, Real.sqrt_sq hc.le] at this

/-- Step 2. For `k > 0` an ellipse with these foci touches the line exactly if `b² = k`. -/
theorem step_two {c u v w a b : ℝ} (n : u ^ 2 + v ^ 2 = 1) (hk : 0 < k c u w)
    (ha : 0 < a) (hb : 0 < b) (hf : a ^ 2 = b ^ 2 + c ^ 2) :
    IsTangent (a ^ 2) (b ^ 2) (Line u v w) ↔ b ^ 2 = k c u w := by
  rw [k_eq] at hk ⊢
  have hw : w ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg (c * u)]
  have e : a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 = b ^ 2 + c ^ 2 * u ^ 2 := by
    rw [hf]; linear_combination b ^ 2 * n
  rw [step_one (by positivity) (by positivity) hw, e]
  constructor <;> intro h <;> linarith

/-- Step 3. For `-c² < k < 0` the line touches the hyperbola, or it is an asymptote. -/
theorem step_three {c u v w : ℝ} (hc : 0 < c) (n : u ^ 2 + v ^ 2 = 1) (h1 : -c ^ 2 < k c u w)
    (h2 : k c u w < 0) :
    IsTangent (c ^ 2 + k c u w) (k c u w) (Line u v w) ∨
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        Line u v w = {X | X 1 = ε * (√(-k c u w) / √(c ^ 2 + k c u w)) * X 0} := by
  by_cases hw : w = 0
  · right
    subst hw
    have hk : -k c u 0 = c ^ 2 * u ^ 2 := by rw [k_eq]; ring
    have hk' : c ^ 2 + k c u 0 = c ^ 2 * v ^ 2 := by rw [k_eq]; linear_combination (-c ^ 2) * n
    have v0 : v ≠ 0 := by rintro rfl; simp at hk'; linarith
    have r : √(-k c u 0) / √(c ^ 2 + k c u 0) = |u| / |v| := by
      rw [hk, hk', Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs u,
        Real.sqrt_sq_eq_abs v, Real.sqrt_sq hc.le]
      have := abs_pos.2 v0
      field_simp
    rw [r, ← abs_div]
    have base : Line u v 0 = {X | X 1 = -(u / v) * X 0} := by
      ext X
      change _ = _ ↔ _ = _
      constructor
      · intro h; field_simp; linear_combination h
      · intro h; rw [h]; field_simp; ring
    rcases abs_choice (u / v) with h | h
    · exact ⟨-1, Or.inr rfl, by rw [h, base]; simp⟩
    · exact ⟨1, Or.inl rfl, by rw [h, base]; simp⟩
  · left
    rw [step_one (by linarith) h2.ne hw]
    have : (c ^ 2 + k c u w) * u ^ 2 + k c u w * v ^ 2 = k c u w + c ^ 2 * u ^ 2 := by
      linear_combination k c u w * n
    rw [this, k_eq]; ring

/-- Step 4. The number `k` is the product of the two signed distances. -/
theorem step_four {c u v w : ℝ} (hc : 0 < c) (n : u ^ 2 + v ^ 2 = 1) :
    |k c u w| = Metric.infDist !₂[c, 0] (Line u v w) * Metric.infDist !₂[-c, 0] (Line u v w) ∧
    (k c u w < 0 ↔ !₂[c, 0] ∉ Line u v w ∧ !₂[-c, 0] ∉ Line u v w ∧
      ∃ X ∈ segment ℝ (!₂[-c, 0] : Plane) !₂[c, 0], X ∈ Line u v w) ∧
    -c ^ 2 ≤ k c u w ∧
    (k c u w = 0 ↔ !₂[c, 0] ∈ Line u v w ∨ !₂[-c, 0] ∈ Line u v w) ∧
    (k c u w = -c ^ 2 ↔ Line u v w = {X | X 0 = 0}) := by
  -- the signed distances
  set d₁ := c * u - w with h₁
  set d₂ := -c * u - w with h₂
  have kd : k c u w = d₁ * d₂ := by rw [k_eq, h₁, h₂]; ring
  have m₁ : !₂[c, 0] ∈ Line u v w ↔ d₁ = 0 := by
    change u * c + v * 0 = w ↔ _
    rw [h₁]; constructor <;> intro h <;> linarith
  have m₂ : !₂[-c, 0] ∈ Line u v w ↔ d₂ = 0 := by
    change u * (-c) + v * 0 = w ↔ _
    rw [h₂]; constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [infDist_Line n, infDist_Line n, kd, abs_mul]
    congr 2
    · change _ = u * c + v * 0 - w; rw [h₁]; ring
    · change _ = u * (-c) + v * 0 - w; rw [h₂]; ring
  · rw [m₁, m₂, kd]
    constructor
    · intro h
      refine ⟨fun h0 => by rw [h0] at h; simp at h, fun h0 => by rw [h0] at h; simp at h, ?_⟩
      have ne : d₁ - d₂ ≠ 0 := by
        intro h0
        have : d₁ = d₂ := by linarith
        rw [this] at h; nlinarith [sq_nonneg d₂]
      -- the point where the affine function vanishes
      refine ⟨(d₁ / (d₁ - d₂)) • !₂[-c, 0] + (-d₂ / (d₁ - d₂)) • !₂[c, 0],
        ⟨_, _, ?_, ?_, by field_simp; ring, rfl⟩, ?_⟩
      · rcases mul_neg_iff.1 h with ⟨p, q⟩ | ⟨p, q⟩
        · exact div_nonneg p.le (by linarith)
        · exact div_nonneg_of_nonpos p.le (by linarith)
      · rcases mul_neg_iff.1 h with ⟨p, q⟩ | ⟨p, q⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · change u * (d₁ / (d₁ - d₂) * (-c) + -d₂ / (d₁ - d₂) * c)
          + v * (d₁ / (d₁ - d₂) * 0 + -d₂ / (d₁ - d₂) * 0) = w
        field_simp
        rw [h₁, h₂]; ring
    · rintro ⟨n₁, n₂, _, ⟨s, t, hs, ht, hst, rfl⟩, hX⟩
      have hX : u * (s * (-c) + t * c) + v * (s * 0 + t * 0) = w := hX
      have e : s * d₂ + t * d₁ = 0 := by rw [h₁, h₂]; linear_combination hX - w * hst
      by_contra! H
      have a1 : s * d₂ ^ 2 + t * (d₁ * d₂) = 0 := by linear_combination d₂ * e
      have a2 : s * (d₁ * d₂) + t * d₁ ^ 2 = 0 := by linear_combination d₁ * e
      have p1 : 0 < d₁ ^ 2 := by positivity
      have p2 : 0 < d₂ ^ 2 := by positivity
      have s0 : s = 0 := by nlinarith [mul_nonneg hs p2.le, mul_nonneg ht H]
      have t0 : t = 0 := by nlinarith [mul_nonneg ht p1.le, mul_nonneg hs H]
      linarith
  · rw [k_eq]
    have : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    nlinarith [sq_nonneg w, mul_le_mul_of_nonneg_left this (sq_nonneg c)]
  · rw [m₁, m₂, kd, mul_eq_zero]
  · constructor
    · intro h
      have e : w ^ 2 + c ^ 2 * v ^ 2 = 0 := by
        rw [k_eq] at h; linear_combination h + c ^ 2 * n
      have w0 : w = 0 := by nlinarith [sq_nonneg w, sq_nonneg (c * v)]
      have v0 : v = 0 := by
        rw [w0] at e
        have : c ^ 2 * v ^ 2 = 0 := by linarith
        simpa [hc.ne'] using this
      have u0 : u ≠ 0 := by rintro rfl; rw [v0] at n; simp at n
      ext X
      change u * X 0 + v * X 1 = w ↔ X 0 = 0
      simp [w0, v0, u0]
    · intro h
      have m0 : (!₂[0, 0] : Plane) ∈ Line u v w := by rw [h]; rfl
      have m1 : (!₂[0, 1] : Plane) ∈ Line u v w := by rw [h]; rfl
      have e0 : u * 0 + v * 0 = w := m0
      have e1 : u * 0 + v * 1 = w := m1
      have w0 : w = 0 := by linarith
      have v0 : v = 0 := by linarith
      rw [k_eq, w0]; rw [v0] at n; linear_combination (-c ^ 2) * n

/-- geo.table.focal-product.proof. The sentences before (a), and (a), (b), (c). That a curve has the foci
`(c, 0)` and `(-c, 0)` is said by its description with distances. -/
theorem focal_product {c u v w : ℝ} (hc : 0 < c) (n : u ^ 2 + v ^ 2 = 1) :
    let L := Line u v w
    let F₁ : Plane := !₂[c, 0]
    let F₂ : Plane := !₂[-c, 0]
    let k := (w - c * u) * (w + c * u)
    (k = w ^ 2 - c ^ 2 * u ^ 2 ∧ |k| = Metric.infDist F₁ L * Metric.infDist F₂ L ∧
      (k < 0 ↔ F₁ ∉ L ∧ F₂ ∉ L ∧ ∃ X ∈ segment ℝ F₂ F₁, X ∈ L) ∧ -c ^ 2 ≤ k) ∧
    -- (a)
    (0 < k → ∀ a b, 0 < a → 0 < b →
      ((ellipse a b = {X | dist X F₁ + dist X F₂ = 2 * a} ∧ IsTangent (a ^ 2) (b ^ 2) L) ↔
        a = √(k + c ^ 2) ∧ b = √k)) ∧
    -- (b)
    (-c ^ 2 < k → k < 0 →
      {X : Plane | X 0 ^ 2 / (c ^ 2 + k) - X 1 ^ 2 / (-k) = 1} =
        {X | |dist X F₁ - dist X F₂| = 2 * √(c ^ 2 + k)} ∧
      (IsTangent (c ^ 2 + k) k L ∨
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ L = {X | X 1 = ε * (√(-k) / √(c ^ 2 + k)) * X 0})) ∧
    -- (c)
    (k = 0 ↔ F₁ ∈ L ∨ F₂ ∈ L) ∧ (k = -c ^ 2 ↔ L = {X | X 0 = 0}) := by
  intro L F₁ F₂ k'
  obtain ⟨p1, p2, p3, p4, p5⟩ := step_four (w := w) hc n
  refine ⟨⟨k_eq c u w, p1, p2, p3⟩, ?_, ?_, p4, p5⟩
  · intro hk a b ha hb
    have hk' : 0 < k c u w := hk
    rw [foci_ellipse ha hb hc]
    constructor
    · rintro ⟨hf, ht⟩
      have hb2 : b ^ 2 = k' := (step_two n hk' ha hb hf).1 ht
      exact ⟨by rw [← hb2, ← hf, Real.sqrt_sq ha.le], by rw [← hb2, Real.sqrt_sq hb.le]⟩
    · rintro ⟨h1, h2⟩
      have b2 : b ^ 2 = k' := by rw [h2, Real.sq_sqrt hk.le]
      have a2 : a ^ 2 = b ^ 2 + c ^ 2 := by rw [h1, b2, Real.sq_sqrt (by positivity)]
      exact ⟨a2, (step_two n hk' ha hb a2).2 b2⟩
  · intro h1 h2
    refine ⟨?_, step_three hc n h1 h2⟩
    have pA : 0 < c ^ 2 + k' := by linarith
    have pB : 0 < -k' := by linarith
    have := Focal.focal.2.1 √(c ^ 2 + k') √(-k') (Real.sqrt_pos.2 pA) (Real.sqrt_pos.2 pB)
    rw [Real.sq_sqrt pA.le, Real.sq_sqrt pB.le, show c ^ 2 + k' + -k' = c ^ 2 by ring,
      Real.sqrt_sq hc.le, hyperbola, Real.sq_sqrt pA.le, Real.sq_sqrt pB.le] at this
    exact this

end Arche.Lessons.Next.N10Table.FocalProduct
