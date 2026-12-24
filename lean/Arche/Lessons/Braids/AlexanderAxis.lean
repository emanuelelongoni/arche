import Arche.Lessons.Braids.Links
import Mathlib.Topology.MetricSpace.Thickening

/-! # The position of an axis, and small triangles over a side

Step 2 of `grp.braids.alexander-theorem.proof`, and the thin triangles that are used for the division of
a side in its step 3. -/

namespace Arche.Lessons.Braids.AlexanderAxis

open Links Topology

/-! ### The position of the sides and the axis

In this section the axis is the line `A + ℝw`, and `x, y` are the coordinates of the projection along
the axis. `crs P Q` is the determinant of the projections of `P` and `Q`. It is positive exactly if the
segment `PQ` runs around the axis in the positive direction, and it is `0` exactly if the segment and
the axis lie in one plane. -/
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A line `A + ℝw` with two coordinates of the projection along it. -/
structure Axis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : E
  w : E
  x : E →L[ℝ] ℝ
  y : E →L[ℝ] ℝ
  ne : w ≠ 0
  xw : x w = 0
  yw : y w = 0

variable (a : Axis E)

def crs (P Q : E) : ℝ := a.x (P - a.A) * a.y (Q - a.A) - a.y (P - a.A) * a.x (Q - a.A)

/-- If `crs P Q ≠ 0`, then `P - A`, `Q - A` and `w` are linearly independent. -/
lemma coef {P Q : E} (hD : crs a P Q ≠ 0) {u v : E} {α β γ α' β' γ' : ℝ} (e : u = v)
    (k : (α • (P - a.A) + β • (Q - a.A) + γ • a.w) - (α' • (P - a.A) + β' • (Q - a.A) + γ' • a.w) =
      u - v) : α = α' ∧ β = β' ∧ γ = γ' := by
  have e0 : (α - α') • (P - a.A) + (β - β') • (Q - a.A) + (γ - γ') • a.w = 0 := by
    rw [← sub_eq_zero.2 e, ← k]; module
  have hx := congrArg a.x e0
  have hy := congrArg a.y e0
  simp only [map_add, map_smul, a.xw, a.yw, smul_eq_mul, mul_zero, add_zero, map_zero] at hx hy
  unfold crs at hD
  have h1 : (α - α') * (a.x (P - a.A) * a.y (Q - a.A) - a.y (P - a.A) * a.x (Q - a.A)) = 0 := by
    linear_combination a.y (Q - a.A) * hx - a.x (Q - a.A) * hy
  have h2 : (β - β') * (a.x (P - a.A) * a.y (Q - a.A) - a.y (P - a.A) * a.x (Q - a.A)) = 0 := by
    linear_combination a.x (P - a.A) * hy - a.y (P - a.A) * hx
  have h1 := (mul_eq_zero.1 h1).resolve_right hD
  have h2 := (mul_eq_zero.1 h2).resolve_right hD
  rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at e0
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 ((smul_eq_zero.1 e0).resolve_right a.ne)⟩

/-- `z` is in the plane through `P`, `Q` and the point `O = A + hw` of the axis. -/
def InPlane (P Q : E) (h : ℝ) (z : E) : Prop :=
  ∃ r b : ℝ, z - a.A = (1 - r - b) • (P - a.A) + r • (Q - a.A) + (b * h) • a.w

/-- `z` is on the line `PQ`. -/
def OnLine (P Q z : E) : Prop := ∃ r : ℝ, z - a.A = (1 - r) • (P - a.A) + r • (Q - a.A)

lemma onLine_of_mem {P Q z : E} (h : z ∈ segment ℝ P Q) : OnLine a P Q z := by
  obtain ⟨s, -, -, rfl⟩ := mem_seg.1 h
  exact ⟨s, by module⟩

/-- A side `WY` that begins on the line `PQ` spans a plane with it, or lies on it. So for all points `O`
of the axis with at most one exception it meets the plane `PQO` only on the line `PQ`. -/
lemma adjacent_bad {P Q W Y : E} (hD : crs a P Q ≠ 0) (hW : OnLine a P Q W) :
    {h : ℝ | ∃ z ∈ segment ℝ W Y, InPlane a P Q h z ∧ ¬ OnLine a P Q z}.Subsingleton := by
  rintro h ⟨z, hz, ⟨r, b, e⟩, nz⟩ h' ⟨z', hz', ⟨r', b', e'⟩, nz'⟩
  obtain ⟨r₀, e₀⟩ := hW
  obtain ⟨s, -, -, rfl⟩ := mem_seg.1 hz
  obtain ⟨s', -, -, rfl⟩ := mem_seg.1 hz'
  have hb : b ≠ 0 := by rintro rfl; exact nz ⟨r, by rw [e]; module⟩
  have hs' : s' ≠ 0 := by
    rintro rfl; exact nz' ⟨r₀, by rw [← e₀]; module⟩
  -- compare the two expressions for `ss'(Y - A)`
  have key : s' • ((1 - s) • W + s • Y - a.A) - (s' * (1 - s)) • (W - a.A) =
      s • ((1 - s') • W + s' • Y - a.A) - (s * (1 - s')) • (W - a.A) := by module
  rw [e, e', e₀] at key
  obtain ⟨h1, h2, h3⟩ := coef a hD
    (α := s' * (1 - r - b) - s' * (1 - s) * (1 - r₀)) (β := s' * r - s' * (1 - s) * r₀)
    (γ := s' * (b * h)) (α' := s * (1 - r' - b') - s * (1 - s') * (1 - r₀))
    (β' := s * r' - s * (1 - s') * r₀) (γ' := s * (b' * h')) key (by module)
  have h4 : s' * b = s * b' := by linear_combination -h1 - h2
  have h5 : s' * b * (h - h') = 0 := by linear_combination h3 - h' * h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero hs' hb))

/-- The point of `PQ` with the parameter `t`. -/
def pt (P Q : E) (t : ℝ) : E := (1 - t) • P + t • Q

/-- The third corner `C = 2O - X'` with the midpoint `X'` of `P'Q'` and `O = A + hw`. -/
noncomputable def top (P Q : E) (t₁ t₂ h : ℝ) : E :=
  (2 : ℝ) • (a.A + h • a.w) - (1 / 2 : ℝ) • (pt P Q t₁ + pt P Q t₂)

/-- A side `RT` that does not contain the point `X` of `PQ` meets the line `XO` for at most one point
`O` of the axis: the plane through `X` and the axis meets `RT` in at most one point. -/
lemma distant_bad {P Q R T : E} (hD : crs a P Q ≠ 0) (hR : crs a R T ≠ 0) (t : ℝ)
    (hX : pt P Q t ∉ segment ℝ R T) :
    {h : ℝ | ∃ z ∈ segment ℝ R T, ∃ μ : ℝ,
      z - a.A = μ • (pt P Q t - a.A) + ((1 - μ) * h) • a.w}.Subsingleton := by
  rintro h ⟨z, hz, μ, e⟩ h' ⟨z', hz', μ', e'⟩
  set X := pt P Q t with hXt
  have X0 : ¬ (a.x (X - a.A) = 0 ∧ a.y (X - a.A) = 0) := by
    rintro ⟨h1, h2⟩
    have ex : X - a.A = (1 - t) • (P - a.A) + t • (Q - a.A) := by rw [hXt, pt]; module
    rw [ex] at h1 h2
    simp only [map_add, map_smul, smul_eq_mul] at h1 h2
    unfold crs at hD
    have h3 : (1 - t) * (a.x (P - a.A) * a.y (Q - a.A) - a.y (P - a.A) * a.x (Q - a.A)) = 0 := by
      linear_combination a.y (Q - a.A) * h1 - a.x (Q - a.A) * h2
    have h4 : t * (a.x (P - a.A) * a.y (Q - a.A) - a.y (P - a.A) * a.x (Q - a.A)) = 0 := by
      linear_combination a.x (P - a.A) * h2 - a.y (P - a.A) * h1
    have h3 := (mul_eq_zero.1 h3).resolve_right hD
    have h4 := (mul_eq_zero.1 h4).resolve_right hD
    linarith
  have zz : z = z' := by
    obtain ⟨s, -, -, es⟩ := mem_seg.1 hz
    obtain ⟨s', -, -, es'⟩ := mem_seg.1 hz'
    by_contra ne
    have hs : s - s' ≠ 0 := fun q => ne (by rw [es, es', sub_eq_zero.1 q])
    have vanish {z : E} {s μ h : ℝ} (es : z = (1 - s) • R + s • T)
        (e : z - a.A = μ • (X - a.A) + ((1 - μ) * h) • a.w) :
        (1 - s) * crs a X R + s * crs a X T = 0 := by
      have e2 : (1 - s) • (R - a.A) + s • (T - a.A) = μ • (X - a.A) + ((1 - μ) * h) • a.w := by
        rw [← e, es]; module
      have h1 := congrArg a.x e2
      have h2 := congrArg a.y e2
      simp only [map_add, map_smul, smul_eq_mul, a.xw, a.yw, mul_zero, add_zero] at h1 h2
      unfold crs
      linear_combination a.x (X - a.A) * h2 - a.y (X - a.A) * h1
    have v1 := vanish es e
    have v2 := vanish es' e'
    have r1 : crs a X R = 0 := by
      refine (mul_eq_zero.1 (?_ : (s - s') * crs a X R = 0)).resolve_left hs
      linear_combination (-s') * v1 + s * v2
    have r2 : crs a X T = 0 := by
      refine (mul_eq_zero.1 (?_ : (s - s') * crs a X T = 0)).resolve_left hs
      linear_combination (1 - s') * v1 - (1 - s) * v2
    apply X0
    unfold crs at r1 r2 hR
    constructor
    · refine (mul_eq_zero.1 (?_ : a.x (X - a.A) *
        (a.x (R - a.A) * a.y (T - a.A) - a.y (R - a.A) * a.x (T - a.A)) = 0)).resolve_right hR
      linear_combination a.x (R - a.A) * r2 - a.x (T - a.A) * r1
    · refine (mul_eq_zero.1 (?_ : a.y (X - a.A) *
        (a.x (R - a.A) * a.y (T - a.A) - a.y (R - a.A) * a.x (T - a.A)) = 0)).resolve_right hR
      linear_combination a.y (R - a.A) * r2 - a.y (T - a.A) * r1
  subst zz
  have μ1 : μ ≠ 1 := by
    rintro rfl
    apply hX
    have : z = X := by
      have := sub_eq_zero.2 e
      rw [← sub_eq_zero, ← this]; module
    rwa [← this]
  have ex : X - a.A = (1 - t) • (P - a.A) + t • (Q - a.A) := by rw [hXt, pt]; module
  rw [ex] at e e'
  obtain ⟨h1, h2, h3⟩ := coef a hD (α := μ * (1 - t)) (β := μ * t) (γ := (1 - μ) * h)
    (α' := μ' * (1 - t)) (β' := μ' * t) (γ' := (1 - μ') * h') (e.symm.trans e') (by module)
  have h4 : μ = μ' := by linear_combination h1 + h2
  subst h4
  exact mul_left_cancel₀ (sub_ne_zero.2 μ1.symm) h3

/-! ### Triangles near a segment -/

omit [NormedSpace ℝ E] in
/-- A closed set that does not meet a triangle does not meet the triangles near it. -/
lemma nearby {Y : Type*} [TopologicalSpace Y] (y₀ : Y) (f : Y × (ℝ × ℝ) → E) (hf : Continuous f)
    {F : Set E} (hF : IsClosed F)
    (h : ∀ β γ : ℝ, 0 ≤ β → 0 ≤ γ → β + γ ≤ 1 → f (y₀, (β, γ)) ∉ F) :
    ∀ᶠ y in 𝓝 y₀, ∀ β γ : ℝ, 0 ≤ β → 0 ≤ γ → β + γ ≤ 1 → f (y, (β, γ)) ∉ F := by
  let K : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {q | q.1 + q.2 ≤ 1}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))
  have := hK.eventually_forall_of_forall_eventually (x₀ := y₀) (P := fun y q => f (y, q) ∉ F) (by
    rintro ⟨β, γ⟩ ⟨⟨⟨b0, b1⟩, ⟨g0, g1⟩⟩, bg⟩
    exact hf.continuousAt.eventually (hF.isOpen_compl.eventually_mem (h β γ b0 g0 bg)))
  filter_upwards [this] with y hy β γ b0 g0 bg
  exact hy (β, γ) ⟨⟨⟨b0, by simp only; linarith⟩, ⟨g0, by simp only; linarith⟩⟩, bg⟩

lemma closed_seg (R T : E) : IsClosed (segment ℝ R T) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- The triangle `P'Q'C` over the piece between the parameters `t₁, t₂` meets the sides in `S` only in
`P'Q'`. -/
def Clean (S : Set (E × E)) (P Q : E) (t₁ t₂ h : ℝ) : Prop :=
  ∀ b ∈ S, ∀ z ∈ segment ℝ b.1 b.2, Tri (pt P Q t₁) (pt P Q t₂) (top a P Q t₁ t₂ h) z →
    z ∈ segment ℝ (pt P Q t₁) (pt P Q t₂)

/-- The triangle is in the plane `PQO`; the coordinate `b` of the plane is `2γ`. -/
lemma tri_plane (P Q : E) (t₁ t₂ h β γ : ℝ) :
    (1 - β - γ) • pt P Q t₁ + β • pt P Q t₂ + γ • top a P Q t₁ t₂ h - a.A =
      (1 - ((1 - β - γ) * t₁ + β * t₂ - γ * (t₁ + t₂) / 2) - 2 * γ) • (P - a.A) +
        ((1 - β - γ) * t₁ + β * t₂ - γ * (t₁ + t₂) / 2) • (Q - a.A) + (2 * γ * h) • a.w := by
  unfold top pt; module

/-- The triangle `P'Q'C` meets the line `PQ` only in `P'Q'`. -/
lemma tri_line {P Q : E} (hD : crs a P Q ≠ 0) {t₁ t₂ h : ℝ} {z : E}
    (hz : Tri (pt P Q t₁) (pt P Q t₂) (top a P Q t₁ t₂ h) z) (hl : OnLine a P Q z) :
    z ∈ segment ℝ (pt P Q t₁) (pt P Q t₂) := by
  obtain ⟨β, γ, b0, g0, bg, e⟩ := hz
  obtain ⟨r, hr⟩ := hl
  rw [e, tri_plane] at hr
  obtain ⟨h1, h2, -⟩ := coef a hD (hr.trans (by module : _ = (1 - r) • (P - a.A) + r • (Q - a.A) + (0 : ℝ) • a.w)) rfl
  have g : γ = 0 := by linarith
  refine mem_seg.2 ⟨β, b0, by linarith, ?_⟩
  rw [e, g]; module

/-- Step 2. Near each point `X` of the side `PQ` and for all points `O'` of the axis near a suitable
point `O`, the triangle `P'Q'C` meets the link only in `P'Q'`. -/
lemma local_clean {S : Set (E × E)} (hS : IsLink S) (hc : ∀ b ∈ S, crs a b.1 b.2 ≠ 0) {P Q : E}
    (hPQ : (P, Q) ∈ S) (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ h₀ : ℝ, ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((t, t), h₀), Clean a S P Q q.1.1 q.1.2 q.2 := by
  have hD : crs a P Q ≠ 0 := hc _ hPQ
  have one (b) (hb : b ∈ S) : ∃ F : Set ℝ, F.Finite ∧ ∀ h₀ ∉ F,
      ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((t, t), h₀), ∀ z ∈ segment ℝ b.1 b.2,
        Tri (pt P Q q.1.1) (pt P Q q.1.2) (top a P Q q.1.1 q.1.2 q.2) z →
          z ∈ segment ℝ (pt P Q q.1.1) (pt P Q q.1.2) := by
    -- a side that begins or ends on the line `PQ`
    have adj {W Y : E} (hW : OnLine a P Q W) (hs : segment ℝ b.1 b.2 = segment ℝ W Y) :
        ∃ F : Set ℝ, F.Finite ∧ ∀ h₀ ∉ F, ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((t, t), h₀),
          ∀ z ∈ segment ℝ b.1 b.2,
          Tri (pt P Q q.1.1) (pt P Q q.1.2) (top a P Q q.1.1 q.1.2 q.2) z →
            z ∈ segment ℝ (pt P Q q.1.1) (pt P Q q.1.2) := by
      have fin := (adjacent_bad a (Y := Y) hD hW).finite
      refine ⟨_, fin, fun h₀ hh => ?_⟩
      have : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((t, t), h₀), q.2 ∉ _ :=
        (continuous_snd.continuousAt (x := ((t, t), h₀))).eventually
          (fin.isClosed.isOpen_compl.eventually_mem hh)
      filter_upwards [this] with q hq z hz ht
      refine tri_line a hD ht ?_
      by_contra nl
      obtain ⟨β, γ, -, -, -, e⟩ := ht
      exact hq ⟨z, hs ▸ hz, ⟨_, 2 * γ, by rw [e]; exact tri_plane a P Q _ _ _ β γ⟩, nl⟩
    by_cases hX : pt P Q t ∈ segment ℝ b.1 b.2
    · by_cases hb' : b = (P, Q)
      · subst hb'
        exact adj (W := P) (Y := Q) ⟨0, by module⟩ rfl
      · have mX : pt P Q t ∈ segment ℝ P Q := mem_seg.2 ⟨t, t0, t1, rfl⟩
        rcases hS.meet _ hPQ b hb (Ne.symm hb') _ mX hX with q | q
        · exact adj (W := b.1) (Y := b.2) (q.2 ▸ onLine_of_mem a mX) rfl
        · exact adj (W := b.2) (Y := b.1) (q.2 ▸ onLine_of_mem a mX) (segment_symm ℝ _ _)
    · have fin := (distant_bad a hD (hc b hb) t hX).finite
      refine ⟨_, fin, fun h₀ hh => ?_⟩
      have := nearby ((t, t), h₀) (fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
          (1 - q.2.1 - q.2.2) • pt P Q q.1.1.1 + q.2.1 • pt P Q q.1.1.2 +
            q.2.2 • top a P Q q.1.1.1 q.1.1.2 q.1.2) (by unfold top pt; fun_prop)
        (closed_seg b.1 b.2) (by
          intro β γ _ _ _ hm
          refine hh ⟨_, hm, 1 - 2 * γ, ?_⟩
          unfold top; module)
      filter_upwards [this] with q hq z hz ⟨β, γ, b0, g0, bg, e⟩
      exact absurd (e ▸ hz) (hq β γ b0 g0 bg)
  choose! F fin hF using one
  obtain ⟨h₀, hh⟩ := (hS.finite.biUnion fin).exists_notMem
  simp only [Set.mem_iUnion, not_exists] at hh
  refine ⟨h₀, ?_⟩
  have := (Filter.eventually_all_finite hS.finite).2 fun b hb => hF b hb h₀ (hh b hb)
  filter_upwards [this] with q hq b hb using hq b hb

/-- A thin triangle over the side `PQ` that meets the link only in `PQ`. -/
lemma thin {S : Set (E × E)} (hS : IsLink S) {P Q : E} (hPQ : (P, Q) ∈ S) (hD : crs a P Q ≠ 0) :
    ∃ C, NonDeg P Q C ∧
      ∀ b ∈ S, ∀ z ∈ segment ℝ b.1 b.2, Tri P Q C z → z ∈ segment ℝ P Q := by
  let C (h ε : ℝ) : E := (1 / 2 : ℝ) • (P + Q) + ε • (a.A + h • a.w - P)
  have pl (h ε β γ : ℝ) : (1 - β - γ) • P + β • Q + γ • C h ε - a.A =
      (1 - (β + γ / 2) - γ * ε) • (P - a.A) + (β + γ / 2) • (Q - a.A) + (γ * ε * h) • a.w := by
    simp only [C]; module
  have line {h ε : ℝ} (e0 : 0 < ε) {z} (hz : Tri P Q (C h ε) z) (hl : OnLine a P Q z) :
      z ∈ segment ℝ P Q := by
    obtain ⟨β, γ, b0, g0, bg, e⟩ := hz
    obtain ⟨r, hr⟩ := hl
    rw [e, pl] at hr
    obtain ⟨h1, h2, -⟩ := coef a hD (hr.trans (by module : _ = (1 - r) • (P - a.A) + r • (Q - a.A) + (0 : ℝ) • a.w)) rfl
    have g : γ = 0 := (mul_eq_zero.1 (by linarith : γ * ε = 0)).resolve_right e0.ne'
    refine mem_seg.2 ⟨β, b0, by linarith, ?_⟩
    rw [e, g]; module
  have one (b) (hb : b ∈ S) : ∃ F : Set ℝ, F.Finite ∧ ∀ h ∉ F, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ z ∈ segment ℝ b.1 b.2, Tri P Q (C h ε) z → z ∈ segment ℝ P Q := by
    have adj {W Y : E} (hW : OnLine a P Q W) (hs : segment ℝ b.1 b.2 = segment ℝ W Y) :
        ∃ F : Set ℝ, F.Finite ∧ ∀ h ∉ F, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∀ z ∈ segment ℝ b.1 b.2, Tri P Q (C h ε) z → z ∈ segment ℝ P Q := by
      refine ⟨_, (adjacent_bad a (Y := Y) hD hW).finite, fun h hh => ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε e0 z hz ht
      refine line e0 ht ?_
      by_contra nl
      obtain ⟨β, γ, -, -, -, e⟩ := ht
      exact hh ⟨z, hs ▸ hz, ⟨_, γ * ε, by rw [e]; exact pl h ε β γ⟩, nl⟩
    by_cases hX : ∃ z ∈ segment ℝ P Q, z ∈ segment ℝ b.1 b.2
    · obtain ⟨z, hz, kz⟩ := hX
      by_cases hb' : b = (P, Q)
      · subst hb'
        exact adj (W := P) (Y := Q) ⟨0, by module⟩ rfl
      · rcases hS.meet _ hPQ b hb (Ne.symm hb') _ hz kz with q | q
        · exact adj (W := b.1) (Y := b.2) (q.2 ▸ onLine_of_mem a hz) rfl
        · exact adj (W := b.2) (Y := b.1) (q.2 ▸ onLine_of_mem a hz) (segment_symm ℝ _ _)
    · push Not at hX
      refine ⟨∅, Set.finite_empty, fun h _ => ?_⟩
      have := nearby (0 : ℝ) (fun q : ℝ × (ℝ × ℝ) =>
          (1 - q.2.1 - q.2.2) • P + q.2.1 • Q + q.2.2 • C h q.1) (by simp only [C]; fun_prop)
        (closed_seg b.1 b.2) (by
          intro β γ b0 g0 bg hm
          refine hX _ (mem_seg.2 ⟨β + γ / 2, by linarith, by linarith, ?_⟩) hm
          simp only [C]; module)
      filter_upwards [nhdsWithin_le_nhds this] with ε hε z hz ⟨β, γ, b0, g0, bg, e⟩
      exact absurd (e ▸ hz) (hε β γ b0 g0 bg)
  choose! F fin hF using one
  obtain ⟨h, hh⟩ := (hS.finite.biUnion fin).exists_notMem
  simp only [Set.mem_iUnion, not_exists] at hh
  have ev := (Filter.eventually_all_finite hS.finite).2 fun b hb => hF b hb h (hh b hb)
  obtain ⟨ε, hε, e0⟩ := (ev.and self_mem_nhdsWithin).exists
  have e0 : 0 < ε := e0
  refine ⟨C h ε, fun r s e => ?_, hε⟩
  obtain ⟨h1, h2, -⟩ := coef a hD (α := -r + s * (-(1 / 2) - ε)) (β := r + s / 2) (γ := s * ε * h)
    (α' := 0) (β' := 0) (γ' := 0) e (by simp only [C]; module)
  have hs : s = 0 := (mul_eq_zero.1 (by linear_combination -h1 - h2 : s * ε = 0)).resolve_right e0.ne'
  exact ⟨by rw [hs] at h2; linarith, hs⟩

end

end Arche.Lessons.Braids.AlexanderAxis
