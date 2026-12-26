import Arche.Lessons.Conics.DandelinEllipse
import Arche.Lessons.Conics.DandelinHyperbola
import Arche.Lessons.Next.N10Table.SharedA
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Which conics does one cone contain?

Certificate for `geo.table.which-cones.proof`. The sections are given by `geo.conics.dandelin-ellipse` and
`geo.conics.dandelin-hyperbola`; "congruent" means: the image of the curve under a map from the coordinate
plane into space that keeps distances.
-/

namespace Arche.Lessons.Next.N10Table.WhichCones

open Real Metric
open Arche.Lessons.Conics.Dandelin (Space cone plane sq_lambda dandelin foot tangentSphere)
open Arche.Lessons.Conics.Focal (Plane ellipse hyperbola)
open Arche.Lessons.Conics
open SharedA
open scoped RealInnerProductSpace

/-- The set `S` in space is congruent to the plane figure `T`. -/
def Congruent (T : Set Plane) (S : Set Space) : Prop := ∃ g : Plane → Space, Isometry g ∧ g '' T = S

/-- The spheres, as pairs of a centre and a radius, that touch the cone in a circle and the plane in one
point. By `geo.conics.dandelin` the sphere with the centre `sn` touches the cone for the radius
`|s| sin α`. -/
def touching (n m : Space) (α δ : ℝ) : Set (Space × ℝ) :=
  {p | (∃ s : ℝ, s ≠ 0 ∧ p = (s • n, |s| * sin α)) ∧ ∃ F, sphere p.1 p.2 ∩ plane m δ = {F}}

variable {n m : Space} {α δ : ℝ}

/-- There are exactly two such spheres. -/
theorem touching_eq (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hα : 0 < sin α) (hδ : 0 < δ)
    (h1 : ⟪m, n⟫ + sin α ≠ 0) (h2 : ⟪m, n⟫ - sin α ≠ 0) :
    touching n m α δ =
      {((δ / (⟪m, n⟫ + sin α)) • n, |δ / (⟪m, n⟫ + sin α)| * sin α),
        ((δ / (⟪m, n⟫ - sin α)) • n, |δ / (⟪m, n⟫ - sin α)| * sin α)} ∧
    ((δ / (⟪m, n⟫ + sin α)) • n, |δ / (⟪m, n⟫ + sin α)| * sin α) ≠
        ((δ / (⟪m, n⟫ - sin α)) • n, |δ / (⟪m, n⟫ - sin α)| * sin α) := by
  have mem (s : ℝ) (h : s * ⟪m, n⟫ - δ = -(s * sin α) ∨ s * ⟪m, n⟫ - δ = s * sin α) :
      ∃ F, sphere (s • n) (|s| * sin α) ∩ plane m δ = {F} := by
    refine ⟨foot n m δ s, Dandelin.step_one hm hα ?_⟩
    rcases h with h | h <;> rw [h]
    · rw [abs_neg, abs_mul, abs_of_pos hα]
    · rw [abs_mul, abs_of_pos hα]
  constructor
  · ext p
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hF⟩
      have t := touch_plane hm hF
      rw [real_inner_smul_left, real_inner_comm] at t
      have t : |s * ⟪m, n⟫ - δ| = |s * sin α| := by rw [abs_mul, abs_of_pos hα]; exact t
      rw [abs_eq_abs] at t
      rcases t with t | t
      · right
        rw [show s = δ / (⟪m, n⟫ - sin α) by rw [eq_div_iff h2]; linarith]; rfl
      · left
        rw [show s = δ / (⟪m, n⟫ + sin α) by rw [eq_div_iff h1]; linarith]
    · rintro (rfl | rfl)
      · refine ⟨⟨_, div_ne_zero hδ.ne' h1, rfl⟩, mem _ (Or.inl ?_)⟩
        field_simp; ring
      · refine ⟨⟨_, div_ne_zero hδ.ne' h2, rfl⟩, mem _ (Or.inr ?_)⟩
        field_simp; ring
  · intro e
    have e1 := congrArg (fun x : Space => ⟪x, n⟫) (Prod.mk.inj e).1
    simp only [real_inner_smul_left, inner_self_one hn, mul_one] at e1
    rw [div_eq_div_iff h1 h2] at e1
    have := mul_left_cancel₀ hδ.ne' e1
    linarith

/-- What is proved of a section with the numbers `a`, `b`, `c`. -/
def Data (n m : Space) (α δ a b c : ℝ) (T : Set Plane) : Prop :=
  (∃ g : Plane → Space, Isometry g ∧ Set.range g = plane m δ ∧ g '' T = plane m δ ∩ cone n α) ∧
  c / a = √(1 - ⟪m, n⟫ ^ 2) / cos α ∧
  ∃ c₁ c₂ : Space, ∃ r₁ r₂ : ℝ, (c₁, r₁) ≠ (c₂, r₂) ∧
    touching n m α δ = {(c₁, r₁), (c₂, r₂)} ∧ b ^ 2 = r₁ * r₂

/-- Step 1, the ellipse. -/
theorem step_one_ellipse (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h0 : 0 < α) (h1 : α < π / 2) (hδ : 0 < δ)
    (hκ : sin α < ⟪m, n⟫) :
    ∃ a b c : ℝ, 0 < b ∧ b ≤ a ∧ 0 ≤ c ∧ c ^ 2 = a ^ 2 - b ^ 2 ∧
      a = δ * (sin α * cos α / (⟪m, n⟫ ^ 2 - sin α ^ 2)) ∧ Data n m α δ a b c (ellipse a b) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have k1 : 0 < ⟪m, n⟫ + sin α := by linarith
  have k2 : 0 < ⟪m, n⟫ - sin α := by linarith
  have kk : ⟪m, n⟫ ^ 2 - sin α ^ 2 = (⟪m, n⟫ + sin α) * (⟪m, n⟫ - sin α) := by ring
  have k3 : 0 < ⟪m, n⟫ ^ 2 - sin α ^ 2 := by rw [kk]; positivity
  obtain ⟨te, tn⟩ := touching_eq hn hm hα hδ k1.ne' k2.ne'
  obtain ⟨F₁, F₂, ⟨t1, -⟩, ⟨t2, -⟩, sec, d1, -⟩ := DandelinEllipse.dandelin_ellipse n m α δ _ _ hn hm
    h0 h1 hδ hκ rfl rfl
  have hF1 : F₁ ∈ plane m δ := (t1.symm.subset rfl).2
  have hF2 : F₂ ∈ plane m δ := (t2.symm.subset rfl).2
  set s₁ := δ / (⟪m, n⟫ + sin α) with hs1
  set s₂ := δ / (⟪m, n⟫ - sin α) with hs2
  have l2 := sq_lambda hn hm
  have l0 : 0 ≤ √(1 - ⟪m, n⟫ ^ 2) := sqrt_nonneg _
  have p1 : 0 < s₁ := by positivity
  have p2 : 0 < s₂ := by positivity
  -- the difference and the product
  have diff : s₂ - s₁ = 2 * δ * sin α / (⟪m, n⟫ ^ 2 - sin α ^ 2) := by
    rw [hs1, hs2, kk]; field_simp; ring
  have prod : s₁ * s₂ = δ ^ 2 / (⟪m, n⟫ ^ 2 - sin α ^ 2) := by
    rw [hs1, hs2, kk]; field_simp
  have dpos : 0 < s₂ - s₁ := by rw [diff]; positivity
  have hb2 : ((s₂ - s₁) * cos α / 2) ^ 2 - ((s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) / 2) ^ 2 =
      (s₁ * sin α) * (s₂ * sin α) :=
    calc _ = 1 / 4 * (s₂ - s₁) ^ 2 * (⟪m, n⟫ ^ 2 - sin α ^ 2) := by
          rw [div_pow, div_pow, mul_pow, mul_pow, l2, cos_sq']; ring
      _ = δ ^ 2 * sin α ^ 2 / (⟪m, n⟫ ^ 2 - sin α ^ 2) := by rw [diff]; field_simp; ring
      _ = (s₁ * s₂) * sin α ^ 2 := by rw [prod]; ring
      _ = _ := by ring
  have hbs : √((s₁ * sin α) * (s₂ * sin α)) ^ 2 = (s₁ * sin α) * (s₂ * sin α) :=
    sq_sqrt (by positivity)
  have hb : 0 < √((s₁ * sin α) * (s₂ * sin α)) := sqrt_pos.2 (by positivity)
  have ha : 0 < (s₂ - s₁) * cos α / 2 := by positivity
  have hcc : ((s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) / 2) ^ 2 =
      ((s₂ - s₁) * cos α / 2) ^ 2 - √((s₁ * sin α) * (s₂ * sin α)) ^ 2 := by rw [hbs, ← hb2]; ring
  have hba : √((s₁ * sin α) * (s₂ * sin α)) ≤ (s₂ - s₁) * cos α / 2 := by
    rw [← sq_le_sq₀ hb.le ha.le]
    nlinarith [sq_nonneg ((s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) / 2)]
  refine ⟨(s₂ - s₁) * cos α / 2, √((s₁ * sin α) * (s₂ * sin α)),
    (s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) / 2, hb, hba, by positivity, hcc, ?_, ?_, ?_, _, _, _, _, tn, te, ?_⟩
  · rw [diff]; ring
  · obtain ⟨g, gi, gr, e1, e2⟩ := exists_coordinates (c := (s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) / 2) hm hF1 hF2
      (by rw [d1]; ring)
    refine ⟨g, gi, gr, image_eq gi gr e1 e2
      (fun x y => x + y = 2 * ((s₂ - s₁) * cos α / 2)) (fun X hX => ?_) fun P => ?_⟩
    · rw [sec X hX, show 2 * ((s₂ - s₁) * cos α / 2) = (s₂ - s₁) * cos α by ring]
    · exact ⟨fun h => (Focal.step_one hb hba (by positivity) hcc h).2.2,
        fun h => Focal.step_two hb hba hcc h⟩
  · field_simp
  · rw [hbs, abs_of_pos p1, abs_of_pos p2]

/-- Step 1, the hyperbola. -/
theorem step_one_hyperbola (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h0 : 0 < α) (h1 : α < π / 2) (hδ : 0 < δ)
    (hκ0 : 0 ≤ ⟪m, n⟫) (hκ : ⟪m, n⟫ < sin α) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ c ^ 2 = a ^ 2 + b ^ 2 ∧
      a = δ * (sin α * cos α / (sin α ^ 2 - ⟪m, n⟫ ^ 2)) ∧ Data n m α δ a b c (hyperbola a b) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have k1 : 0 < sin α + ⟪m, n⟫ := by linarith
  have k2 : 0 < sin α - ⟪m, n⟫ := by linarith
  have kk : sin α ^ 2 - ⟪m, n⟫ ^ 2 = (sin α + ⟪m, n⟫) * (sin α - ⟪m, n⟫) := by ring
  have k3 : 0 < sin α ^ 2 - ⟪m, n⟫ ^ 2 := by rw [kk]; positivity
  obtain ⟨te, tn⟩ := touching_eq hn hm hα hδ (by linarith : ⟪m, n⟫ + sin α ≠ 0)
    (by linarith : ⟪m, n⟫ - sin α ≠ 0)
  rw [add_comm ⟪m, n⟫, ← neg_sub (sin α), div_neg] at te tn
  obtain ⟨p1, p2, F₁, F₂, ⟨t1, -⟩, ⟨t2, -⟩, -, sec, d1, -⟩ := DandelinHyperbola.dandelin_hyperbola
    n m α δ _ _ hn hm h0 h1 hδ hκ0 hκ rfl rfl
  have hF1 : F₁ ∈ plane m δ := (t1.symm.subset rfl).2
  have hF2 : F₂ ∈ plane m δ := (t2.symm.subset rfl).2
  set s₁ := δ / (sin α + ⟪m, n⟫) with hs1
  set s₂ := -(δ / (sin α - ⟪m, n⟫)) with hs2
  have l2 := sq_lambda hn hm
  have l0 : 0 ≤ √(1 - ⟪m, n⟫ ^ 2) := sqrt_nonneg _
  have diff : s₁ - s₂ = 2 * δ * sin α / (sin α ^ 2 - ⟪m, n⟫ ^ 2) := by
    rw [hs1, hs2, kk]; field_simp; ring
  have prod : s₁ * |s₂| = δ ^ 2 / (sin α ^ 2 - ⟪m, n⟫ ^ 2) := by
    rw [abs_of_neg p2, hs1, hs2, kk]; field_simp
  have dpos : 0 < s₁ - s₂ := by linarith
  have a2 : 0 < |s₂| := abs_pos.2 p2.ne
  have hb2 : ((s₁ - s₂) * √(1 - ⟪m, n⟫ ^ 2) / 2) ^ 2 - ((s₁ - s₂) * cos α / 2) ^ 2 =
      (s₁ * sin α) * (|s₂| * sin α) :=
    calc _ = 1 / 4 * (s₁ - s₂) ^ 2 * (sin α ^ 2 - ⟪m, n⟫ ^ 2) := by
          rw [div_pow, div_pow, mul_pow, mul_pow, l2, cos_sq']; ring
      _ = δ ^ 2 * sin α ^ 2 / (sin α ^ 2 - ⟪m, n⟫ ^ 2) := by rw [diff]; field_simp; ring
      _ = (s₁ * |s₂|) * sin α ^ 2 := by rw [prod]; ring
      _ = _ := by ring
  have hbs : √((s₁ * sin α) * (|s₂| * sin α)) ^ 2 = (s₁ * sin α) * (|s₂| * sin α) :=
    sq_sqrt (by positivity)
  have hb : 0 < √((s₁ * sin α) * (|s₂| * sin α)) := sqrt_pos.2 (by positivity)
  have ha : 0 < (s₁ - s₂) * cos α / 2 := by positivity
  have hcc : ((s₁ - s₂) * √(1 - ⟪m, n⟫ ^ 2) / 2) ^ 2 =
      ((s₁ - s₂) * cos α / 2) ^ 2 + √((s₁ * sin α) * (|s₂| * sin α)) ^ 2 := by rw [hbs, ← hb2]; ring
  refine ⟨(s₁ - s₂) * cos α / 2, √((s₁ * sin α) * (|s₂| * sin α)),
    (s₁ - s₂) * √(1 - ⟪m, n⟫ ^ 2) / 2, ha, hb, by positivity, hcc, ?_, ?_, ?_, _, _, _, _, tn, te, ?_⟩
  · rw [diff]; ring
  · obtain ⟨g, gi, gr, e1, e2⟩ := exists_coordinates (c := (s₁ - s₂) * √(1 - ⟪m, n⟫ ^ 2) / 2) hm hF1 hF2
      (by rw [d1]; ring)
    refine ⟨g, gi, gr, image_eq gi gr e1 e2
      (fun x y => |x - y| = 2 * ((s₁ - s₂) * cos α / 2)) (fun X hX => ?_) fun P => ?_⟩
    · rw [sec X hX, show 2 * ((s₁ - s₂) * cos α / 2) = (s₁ - s₂) * cos α by ring]
    · exact ⟨fun h => (Focal.step_three ha hb (by positivity) hcc h).2.2,
        fun h => Focal.step_four ha hb hcc h⟩
  · field_simp
  · rw [hbs, abs_of_pos p1]

/-- Step 2: a unit vector `m` with `⟨m, n⟩ = κ`. -/
theorem exists_normal (hn : ‖n‖ = 1) {κ : ℝ} (hκ : κ ^ 2 ≤ 1) : ∃ m : Space, ‖m‖ = 1 ∧ ⟪m, n⟫ = κ := by
  obtain ⟨w, hw, hwn, -⟩ := exists_unit_orth n n
  have hs : √(1 - κ ^ 2) ^ 2 = 1 - κ ^ 2 := sq_sqrt (by linarith)
  have hnw : ⟪n, w⟫ = 0 := (real_inner_comm _ _).trans hwn
  refine ⟨κ • n + √(1 - κ ^ 2) • w, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_one hn, inner_self_one hw, hwn, hnw]
    linear_combination hs
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_one hn, hwn]; ring

/-- Step 2, the ellipses. -/
theorem step_two_ellipse (hn : ‖n‖ = 1) (h0 : 0 < α) (h1 : α < π / 2) {a b : ℝ} (hb : 0 < b)
    (hab : b ≤ a) : ∃ (m : Space) (δ : ℝ), ‖m‖ = 1 ∧ 0 < δ ∧ 0 ≤ ⟪m, n⟫ ∧
      Congruent (ellipse a b) (plane m δ ∩ cone n α) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ha : 0 < a := hb.trans_le hab
  -- `ε² < 1`, and `κ² = 1 - ε² cos² α`
  set e2 := (a ^ 2 - b ^ 2) / a ^ 2 with he2
  have e0 : 0 ≤ e2 := div_nonneg (by nlinarith) (by positivity)
  have e1 : e2 < 1 := by rw [he2, div_lt_one (by positivity)]; nlinarith [mul_pos hb hb]
  have c2 := cos_sq' α
  have cp : 0 < cos α ^ 2 := by positivity
  have low : sin α ^ 2 < 1 - e2 * cos α ^ 2 := by nlinarith
  have up : 1 - e2 * cos α ^ 2 ≤ 1 := by nlinarith
  have hs : √(1 - e2 * cos α ^ 2) ^ 2 = 1 - e2 * cos α ^ 2 := sq_sqrt (by nlinarith [sq_nonneg (sin α)])
  obtain ⟨m, hm, hmn⟩ := exists_normal hn (κ := √(1 - e2 * cos α ^ 2)) (by rw [hs]; exact up)
  have hκ : sin α < ⟪m, n⟫ := by rw [hmn]; exact lt_sqrt_of_sq_lt low
  have k3 : 0 < ⟪m, n⟫ ^ 2 - sin α ^ 2 := by rw [hmn, hs]; linarith
  -- the factor `δ`
  have q : 0 < sin α * cos α / (⟪m, n⟫ ^ 2 - sin α ^ 2) := by positivity
  obtain ⟨a', b', c', hb', hab', hc', hcc, ea, ⟨g, gi, -, ge⟩, ratio, -⟩ :=
    step_one_ellipse hn hm h0 h1 (div_pos ha q) hκ
  rw [div_mul_cancel₀ _ q.ne'] at ea
  subst ea
  have hcb : c' = a' * (√(1 - ⟪m, n⟫ ^ 2) / cos α) := by rw [← ratio]; field_simp
  have : b' = b := by
    rw [← sq_eq_sq₀ hb'.le hb.le]
    have : c' ^ 2 = a' ^ 2 * e2 := by
      rw [hcb, mul_pow, div_pow, sq_lambda hn hm, hmn, hs]; field_simp; ring
    have h3 : a' ^ 2 * e2 = a' ^ 2 - b ^ 2 := by rw [he2]; field_simp
    linarith
  subst this
  exact ⟨m, _, hm, div_pos ha q, hα.le.trans hκ.le, g, gi, ge⟩

/-- Step 2, the hyperbolas that occur. -/
theorem step_two_hyperbola (hn : ‖n‖ = 1) (h0 : 0 < α) (h1 : α < π / 2) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc0 : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 + b ^ 2) (hr : c / a ≤ 1 / cos α) :
    ∃ (m : Space) (δ : ℝ), ‖m‖ = 1 ∧ 0 < δ ∧ 0 ≤ ⟪m, n⟫ ∧
      Congruent (hyperbola a b) (plane m δ ∩ cone n α) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  set e2 := (c / a) ^ 2 with he2
  have e1 : 1 < e2 := by rw [he2, div_pow, one_lt_div (by positivity)]; nlinarith [mul_pos hb hb]
  have c2 := cos_sq' α
  have cp : 0 < cos α ^ 2 := by positivity
  have low : 0 ≤ 1 - e2 * cos α ^ 2 := by
    have : c / a * cos α ≤ 1 := by rwa [le_div_iff₀ hc] at hr
    have h' : 0 ≤ c / a * cos α := by positivity
    have : (c / a * cos α) ^ 2 ≤ 1 := pow_le_one₀ h' this
    rw [mul_pow] at this
    linarith
  have up : 1 - e2 * cos α ^ 2 < sin α ^ 2 := by nlinarith
  have hs : √(1 - e2 * cos α ^ 2) ^ 2 = 1 - e2 * cos α ^ 2 := sq_sqrt low
  obtain ⟨m, hm, hmn⟩ := exists_normal hn (κ := √(1 - e2 * cos α ^ 2))
    (by rw [hs]; nlinarith)
  have hκ0 : 0 ≤ ⟪m, n⟫ := by rw [hmn]; exact sqrt_nonneg _
  have hκ : ⟪m, n⟫ < sin α := by rw [hmn, sqrt_lt' hα]; exact up
  have k3 : 0 < sin α ^ 2 - ⟪m, n⟫ ^ 2 := by rw [hmn, hs]; linarith
  have q : 0 < sin α * cos α / (sin α ^ 2 - ⟪m, n⟫ ^ 2) := by positivity
  obtain ⟨a', b', c', ha', hb', hc', hcc, ea, ⟨g, gi, -, ge⟩, ratio, -⟩ :=
    step_one_hyperbola hn hm h0 h1 (div_pos ha q) hκ0 hκ
  rw [div_mul_cancel₀ _ q.ne'] at ea
  subst ea
  have hcb : c' = a' * (√(1 - ⟪m, n⟫ ^ 2) / cos α) := by rw [← ratio]; field_simp
  have : b' = b := by
    rw [← sq_eq_sq₀ hb'.le hb.le]
    have : c' ^ 2 = a' ^ 2 * e2 := by
      rw [hcb, mul_pow, div_pow, sq_lambda hn hm, hmn, hs]; field_simp; ring
    have h3 : a' ^ 2 * e2 = a' ^ 2 + b ^ 2 := by rw [he2, ← hc2]; field_simp
    linarith
  subst this
  exact ⟨m, _, hm, div_pos ha q, hκ0, g, gi, ge⟩

/-- Step 2, the necessary equation: if a section is congruent to the hyperbola with the numbers `a`, `b`,
`c`, then `κ² = 1 - ε² cos² α` with `ε = c/a`. The equation of the cone is compared with the equation of the
hyperbola at six of its points, so nothing is presupposed about the kind of the section. -/
theorem necessary (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α) (hδ : 0 < δ) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc2 : c ^ 2 = a ^ 2 + b ^ 2)
    (h : Congruent (hyperbola a b) (plane m δ ∩ cone n α)) :
    ⟪m, n⟫ ^ 2 = 1 - (c / a) ^ 2 * cos α ^ 2 := by
  obtain ⟨g, gi, ge⟩ := h
  let A := gi.affineIsometryOfStrictConvexSpace
  let p : Space := g 0
  let u : Space := A.linearIsometry (EuclideanSpace.single 0 1)
  let v : Space := A.linearIsometry (EuclideanSpace.single 1 1)
  have gA (P : Plane) : g P = p + P 0 • u + P 1 • v := by
    have e : P = P 0 • EuclideanSpace.single 0 1 + P 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    have : g P = A.linearIsometry P + g 0 := by
      have := A.map_vadd 0 P
      simpa [A] using this
    rw [this]
    nth_rewrite 1 [e]
    rw [map_add, map_smul, map_smul]
    simp only [p, u, v]; abel
  have uu : ⟪u, u⟫ = 1 := by simp [u]
  have vv : ⟪v, v⟫ = 1 := by simp [v]
  have uv : ⟪u, v⟫ = 0 := by rw [LinearIsometry.inner_map_map]; simp [PiLp.inner_apply]
  have on (x y : ℝ) (hxy : x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1) :
      ⟪p, m⟫ + x * ⟪u, m⟫ + y * ⟪v, m⟫ = δ ∧
      (⟪p, n⟫ + x * ⟪u, n⟫ + y * ⟪v, n⟫) ^ 2 =
        cos α ^ 2 * (⟪p, p⟫ + 2 * x * ⟪p, u⟫ + 2 * y * ⟪p, v⟫ + x ^ 2 + y ^ 2) := by
    have hP : (!₂[x, y] : Plane) ∈ hyperbola a b := by
      change _ = _; simpa using hxy
    obtain ⟨hE, hC⟩ := ge ▸ Set.mem_image_of_mem g hP
    have hE' : ⟪g !₂[x, y], m⟫ = δ := hE
    have hC' : ⟪g !₂[x, y], n⟫ ^ 2 = cos α ^ 2 * ‖g !₂[x, y]‖ ^ 2 := hC
    have eg : g !₂[x, y] = p + x • u + y • v := by rw [gA]; simp
    rw [eg] at hE' hC'
    rw [← real_inner_self_eq_norm_sq] at hC'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hE' hC'
    rw [uu, vv, uv, real_inner_comm u v, uv, real_inner_comm p u, real_inner_comm p v] at hC'
    exact ⟨hE', by linear_combination hC'⟩
  -- the six points
  have r2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have r0 : (√2 : ℝ) ≠ 0 := by positivity
  have h1 := on a 0 (by field_simp; ring)
  have h2 := on (-a) 0 (by field_simp; ring)
  have q (s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) : (s * (√2 * a)) ^ 2 / a ^ 2 - (t * b) ^ 2 / b ^ 2 = 1 := by
    rw [mul_pow, mul_pow, mul_pow, hs, ht, r2]; field_simp; norm_num
  have h3 := on _ _ (q 1 1 (by norm_num) (by norm_num))
  have h4 := on _ _ (q 1 (-1) (by norm_num) (by norm_num))
  have h5 := on _ _ (q (-1) 1 (by norm_num) (by norm_num))
  have h6 := on _ _ (q (-1) (-1) (by norm_num) (by norm_num))
  -- the plane of the hyperbola is orthogonal to `m`
  have um : ⟪u, m⟫ = 0 := by
    have : a * ⟪u, m⟫ = 0 := by linarith [h1.1, h2.1]
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  have vm : ⟪v, m⟫ = 0 := by
    have : b * ⟪v, m⟫ = 0 := by linarith [h3.1, h4.1]
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have pm : ⟪p, m⟫ = δ := by have := h1.1; rw [um, vm] at this; linarith
  have fr : Frame m u v := ⟨inner_self_one hm, uu, vv, (real_inner_comm _ _).trans um,
    (real_inner_comm _ _).trans vm, uv⟩
  -- the components of `n` and `p`
  have en := fr.expand n
  have ep := fr.expand p
  have nn : ⟪m, n⟫ ^ 2 + ⟪u, n⟫ ^ 2 + ⟪v, n⟫ ^ 2 = 1 := by
    have := congrArg (fun x => ⟪x, n⟫) en
    simp only [inner_add_left, real_inner_smul_left, inner_self_one hn, real_inner_comm m n,
      real_inner_comm u n, real_inner_comm v n] at this
    linarith
  have pp : ⟪p, p⟫ = δ ^ 2 + ⟪p, u⟫ ^ 2 + ⟪p, v⟫ ^ 2 := by
    have := congrArg (fun x => ⟪x, p⟫) ep
    simp only [inner_add_left, real_inner_smul_left, pm, real_inner_comm p m,
      real_inner_comm p u, real_inner_comm p v] at this
    linarith
  have pn : ⟪p, n⟫ = δ * ⟪m, n⟫ + ⟪p, u⟫ * ⟪u, n⟫ + ⟪p, v⟫ * ⟪v, n⟫ := by
    have := congrArg (fun x => ⟪x, n⟫) ep
    simp only [inner_add_left, real_inner_smul_left, pm] at this
    exact this
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  obtain ⟨-, h3⟩ := h3
  obtain ⟨-, h4⟩ := h4
  obtain ⟨-, h5⟩ := h5
  obtain ⟨-, h6⟩ := h6
  generalize ⟪p, p⟫ = P at *
  generalize ⟪p, n⟫ = h at *
  generalize ⟪p, u⟫ = x₀ at *
  generalize ⟪p, v⟫ = y₀ at *
  generalize ⟪m, n⟫ = κ at *
  generalize ⟪u, n⟫ = s at *
  generalize ⟪v, n⟫ = t at *
  generalize cos α = k at *
  -- the coefficients
  have cA : (s ^ 2 - k ^ 2) * a ^ 2 = -(h ^ 2 - k ^ 2 * P) := by linear_combination (h1 + h2) / 2
  have cC : (t ^ 2 - k ^ 2) * b ^ 2 = h ^ 2 - k ^ 2 * P := by
    linear_combination (h3 + h4 + h5 + h6) / 4 - 2 * cA - (s ^ 2 - k ^ 2) * a ^ 2 * r2
  have cD : h * s = k ^ 2 * x₀ := by
    apply mul_left_cancel₀ (mul_ne_zero four_ne_zero ha.ne')
    linear_combination h1 - h2
  have cE : h * t = k ^ 2 * y₀ := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hb.ne')
    linear_combination h3 - h4 + h5 - h6
  have cB : s * t = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero r0 ha.ne') hb.ne'))
    linear_combination h3 - h4 - h5 + h6
  have k0 : 0 < k ^ 2 := by positivity
  rcases mul_eq_zero.1 cB with s0 | t0
  · -- the axis of the hyperbola cannot be orthogonal to `n`
    exfalso
    subst s0
    have x0 : x₀ = 0 := by
      have : k ^ 2 * x₀ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left k0.ne'
    subst x0
    have t1 : 0 < t ^ 2 - k ^ 2 := by
      have : 0 < (t ^ 2 - k ^ 2) * b ^ 2 := by rw [cC]; nlinarith [mul_pos k0 (pow_pos ha 2)]
      exact pos_of_mul_pos_left this (by positivity)
    have e : k ^ 2 * (h ^ 2 - k ^ 2 * P) = -(h ^ 2 * (t ^ 2 - k ^ 2)) - k ^ 4 * δ ^ 2 := by
      rw [pp]; linear_combination (h * t + k ^ 2 * y₀) * cE
    have : 0 < k ^ 2 * (h ^ 2 - k ^ 2 * P) := by rw [← cC]; positivity
    nlinarith [mul_nonneg (sq_nonneg h) t1.le, mul_pos (pow_pos k0 2) (pow_pos hδ 2)]
  · subst t0
    have e : (s * a) ^ 2 = k ^ 2 * c ^ 2 := by rw [hc2]; linear_combination cA + cC
    rw [div_pow]
    field_simp
    linear_combination a ^ 2 * nn - e

/-- The lines through the apex that lie in the cone and in the plane `⟨X, m⟩ = 0`. -/
def lines (n m : Space) (α : ℝ) : Set (Submodule ℝ Space) :=
  {L | Module.finrank ℝ L = 1 ∧ (L : Set Space) ⊆ cone n α ∧ (L : Set Space) ⊆ plane m 0}

/-- Step 3. The lines of the cone correspond to the unit vectors `w = xu + yv`, and the condition for `x` is
an equation. -/
theorem step_three_lines (hn : ‖n‖ = 1) (hα : 0 < sin α) (hc : 0 < cos α) :
    ∃ f : ℝ × ℝ → Submodule ℝ Space,
      Set.BijOn f {w | w.1 ^ 2 + w.2 ^ 2 = 1 ∧
        ⟪m, n⟫ * cos α + sin α * (w.1 * ‖m - ⟪m, n⟫ • n‖) = 0} (lines n m α) := by
  obtain ⟨u, v, fr, hd⟩ := exists_frame (d := m - ⟪m, n⟫ • n) hn (by
    rw [inner_sub_left, real_inner_smul_left, inner_self_one hn]; ring)
  have un := (real_inner_comm n u).trans fr.mu
  have vn := (real_inner_comm n v).trans fr.mv
  have vu := (real_inner_comm u v).trans fr.uv
  have hmm : m = ⟪m, n⟫ • n + ‖m - ⟪m, n⟫ • n‖ • u := by rw [← hd]; abel
  generalize ‖m - ⟪m, n⟫ • n‖ = l at hmm ⊢
  have hum : ⟪u, m⟫ = l := by
    rw [hmm, inner_add_right, real_inner_smul_right, real_inner_smul_right, un, fr.uu]; ring
  have hvm : ⟪v, m⟫ = 0 := by
    rw [hmm, inner_add_right, real_inner_smul_right, real_inner_smul_right, vn, vu]; ring
  have hnm : ⟪n, m⟫ = ⟪m, n⟫ := real_inner_comm _ _
  let X (w : ℝ × ℝ) : Space := cos α • n + sin α • (w.1 • u + w.2 • v)
  have Xn (w) : ⟪X w, n⟫ = cos α := by
    simp only [X, inner_add_left, real_inner_smul_left, inner_self_one hn, un, vn]; ring
  have Xu (w) : ⟪X w, u⟫ = sin α * w.1 := by
    simp only [X, inner_add_left, real_inner_smul_left, fr.uu, fr.mu, vu]; ring
  have Xv (w) : ⟪X w, v⟫ = sin α * w.2 := by
    simp only [X, inner_add_left, real_inner_smul_left, fr.vv, fr.mv, fr.uv]; ring
  have Xm (w) : ⟪X w, m⟫ = ⟪m, n⟫ * cos α + sin α * (w.1 * l) := by
    simp only [X, inner_add_left, real_inner_smul_left, hnm, hum, hvm]; ring
  have X0 (w) : X w ≠ 0 := fun h => by
    have := Xn w
    rw [h, inner_zero_left] at this
    exact hc.ne this
  have XX (w) : ‖X w‖ ^ 2 = cos α ^ 2 + sin α ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [show X w = cos α • n + sin α • (w.1 • u + w.2 • v) from rfl]
    simp only [inner_add_right, real_inner_smul_right, Xn, Xu, Xv]; ring
  refine ⟨fun w => ℝ ∙ X w, ?_, ?_, ?_⟩
  · rintro w ⟨w1, w2⟩
    refine ⟨finrank_span_singleton (X0 w), ?_, ?_⟩ <;> intro Y hY <;>
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hY
    · change ⟪r • X w, n⟫ ^ 2 = cos α ^ 2 * ‖r • X w‖ ^ 2
      rw [real_inner_smul_left, Xn, norm_smul, mul_pow, mul_pow, XX, w1, norm_eq_abs, sq_abs]
      linear_combination -(r ^ 2 * cos α ^ 2) * (sin_sq_add_cos_sq α)
    · change ⟪r • X w, m⟫ = 0
      rw [real_inner_smul_left, Xm, w2, mul_zero]
  · intro w _ w' _ e
    have e' : (ℝ ∙ X w) = ℝ ∙ X w' := e
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (e' ▸ Submodule.mem_span_singleton_self (X w))
    have r1 : r = 1 := by
      have := congrArg (fun x => ⟪x, n⟫) hr
      simp only [real_inner_smul_left, Xn] at this
      exact mul_right_cancel₀ hc.ne' (by rw [this, one_mul])
    rw [r1, one_smul] at hr
    have a1 := Xu w
    have a2 := Xv w
    rw [← hr, Xu] at a1
    rw [← hr, Xv] at a2
    exact Prod.ext (mul_left_cancel₀ hα.ne' a1).symm (mul_left_cancel₀ hα.ne' a2).symm
  · rintro L ⟨L1, LC, LE⟩
    obtain ⟨⟨Y, hY⟩, Y0, hYL⟩ := finrank_eq_one_iff'.1 L1
    have Y0' : Y ≠ 0 := fun h => Y0 (Subtype.ext h)
    have cY : ⟪Y, n⟫ ^ 2 = cos α ^ 2 * ‖Y‖ ^ 2 := LC hY
    have mY : ⟪Y, m⟫ = 0 := LE hY
    have h0 : ⟪Y, n⟫ ≠ 0 := by
      intro h
      rw [h] at cY
      have : 0 < cos α ^ 2 * ‖Y‖ ^ 2 := by have := norm_pos_iff.2 Y0'; positivity
      linarith
    let w : ℝ × ℝ := (cos α / ⟪Y, n⟫ * ⟪Y, u⟫ / sin α, cos α / ⟪Y, n⟫ * ⟪Y, v⟫ / sin α)
    have hX : X w = (cos α / ⟪Y, n⟫) • Y := by
      nth_rewrite 2 [fr.expand Y]
      simp only [X, w, smul_add, smul_smul]
      rw [div_mul_cancel₀ _ h0, mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hα.ne', add_assoc]
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · have := XX w
      rw [hX, norm_smul, mul_pow, norm_eq_abs, sq_abs, div_pow, cY] at this
      have ny : ‖Y‖ ≠ 0 := norm_ne_zero_iff.2 Y0'
      rw [show cos α ^ 2 / (cos α ^ 2 * ‖Y‖ ^ 2) * ‖Y‖ ^ 2 = 1 by field_simp] at this
      apply mul_left_cancel₀ (pow_ne_zero 2 hα.ne')
      linear_combination -this - sin_sq_add_cos_sq α
    · rw [← Xm, hX, real_inner_smul_left, mY, mul_zero]
    · change (ℝ ∙ X w) = L
      rw [hX, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (div_ne_zero hc.ne' h0))]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]; exact hY
      · intro Z hZ
        obtain ⟨r, hr⟩ := hYL ⟨Z, hZ⟩
        exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩

/-- Step 3. The number of lines. -/
theorem step_three (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hα : 0 < sin α) (hc : 0 < cos α) (hκ0 : 0 ≤ ⟪m, n⟫) :
    (sin α < ⟪m, n⟫ → (lines n m α).encard = 0) ∧ (⟪m, n⟫ = sin α → (lines n m α).encard = 1) ∧
      (⟪m, n⟫ < sin α → (lines n m α).encard = 2) := by
  obtain ⟨f, hf⟩ := step_three_lines (m := m) hn hα hc
  rw [← hf.image_eq, hf.injOn.encard_image]
  have l2 : ‖m - ⟪m, n⟫ • n‖ ^ 2 = 1 - ⟪m, n⟫ ^ 2 := by
    rw [Dandelin.norm_sub_axis_sq hn, hm]; ring
  have l0 := norm_nonneg (m - ⟪m, n⟫ • n)
  have sc := sin_sq_add_cos_sq α
  generalize ‖m - ⟪m, n⟫ • n‖ = l at l2 l0 ⊢
  generalize ⟪m, n⟫ = κ at *
  -- the comparison of `κ² cos² α` with `(1 - κ²) sin² α`
  have comp : (κ * cos α) ^ 2 - (sin α * l) ^ 2 = κ ^ 2 - sin α ^ 2 := by
    rw [mul_pow, mul_pow, l2]; linear_combination κ ^ 2 * sc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ ⟨w1, w2⟩
    simp only at w1 w2
    have e : (κ * cos α) ^ 2 = (sin α * l) ^ 2 * x ^ 2 := by
      linear_combination (κ * cos α - sin α * (x * l)) * w2
    have : (sin α * l) ^ 2 * x ^ 2 ≤ (sin α * l) ^ 2 * 1 := by gcongr; nlinarith [sq_nonneg y]
    nlinarith
  · have ll : l = cos α := by
      rw [← sq_eq_sq₀ l0 hc.le]; rw [l2, h]; linarith
    rw [Set.encard_eq_one]
    refine ⟨(-1, 0), ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, h, ll]
    constructor
    · rintro ⟨w1, w2⟩
      have : x = -1 := by
        apply mul_left_cancel₀ (mul_ne_zero hα.ne' hc.ne'); linarith
      subst this
      exact ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · have hl : 0 < sin α * l := by
      have : 0 < l ^ 2 := by rw [l2]; nlinarith [sin_sq_le_one α]
      exact mul_pos hα (lt_of_le_of_ne l0 (by rintro rfl; norm_num at this))
    set x₀ := -(κ * cos α) / (sin α * l) with hx0
    have hx : x₀ ^ 2 < 1 := by
      rw [hx0, div_pow, div_lt_one (by positivity), neg_sq]; nlinarith
    have hs : √(1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := sq_sqrt (by linarith)
    have hs0 : 0 < √(1 - x₀ ^ 2) := sqrt_pos.2 (by linarith)
    rw [Set.encard_eq_two]
    refine ⟨(x₀, √(1 - x₀ ^ 2)), (x₀, -√(1 - x₀ ^ 2)), fun e => ?_, ?_⟩
    · have := (Prod.mk.inj e).2; linarith
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, Prod.mk.injEq]
    have eqx : κ * cos α + sin α * (x * l) = 0 ↔ x = x₀ := by
      rw [hx0, eq_div_iff hl.ne']; constructor <;> intro h <;> linarith
    rw [eqx]
    constructor
    · rintro ⟨w1, rfl⟩
      have : y ^ 2 = √(1 - x₀ ^ 2) ^ 2 := by rw [hs]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [hs]; ring, rfl⟩
      · exact ⟨by rw [neg_sq, hs]; ring, rfl⟩

/-- `geo.table.which-cones.proof`: the parts (a), (b) and (c). -/
theorem which_cones (n : Space) (α : ℝ) (hn : ‖n‖ = 1) (h0 : 0 < α) (h1 : α < π / 2) :
    (∀ (m : Space) (δ : ℝ), ‖m‖ = 1 → 0 < δ → 0 ≤ ⟪m, n⟫ →
      (sin α < ⟪m, n⟫ → ∃ a b c : ℝ, 0 < b ∧ b ≤ a ∧ 0 ≤ c ∧ c ^ 2 = a ^ 2 - b ^ 2 ∧
        Data n m α δ a b c (ellipse a b)) ∧
      (⟪m, n⟫ < sin α → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ c ^ 2 = a ^ 2 + b ^ 2 ∧
        Data n m α δ a b c (hyperbola a b))) ∧
    ((∀ a b : ℝ, 0 < b → b ≤ a → ∃ (m : Space) (δ : ℝ), ‖m‖ = 1 ∧ 0 < δ ∧ 0 ≤ ⟪m, n⟫ ∧
        Congruent (ellipse a b) (plane m δ ∩ cone n α)) ∧
      ∀ a b c : ℝ, 0 < a → 0 < b → 0 ≤ c → c ^ 2 = a ^ 2 + b ^ 2 →
        ((∃ (m : Space) (δ : ℝ), ‖m‖ = 1 ∧ 0 < δ ∧ 0 ≤ ⟪m, n⟫ ∧
          Congruent (hyperbola a b) (plane m δ ∩ cone n α)) ↔ c / a ≤ 1 / cos α)) ∧
    ∀ m : Space, ‖m‖ = 1 → 0 ≤ ⟪m, n⟫ →
      (sin α < ⟪m, n⟫ → (lines n m α).encard = 0) ∧ (⟪m, n⟫ = sin α → (lines n m α).encard = 1) ∧
        (⟪m, n⟫ < sin α → (lines n m α).encard = 2) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  refine ⟨fun m δ hm hδ hκ0 => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun a b hb hab =>
    step_two_ellipse hn h0 h1 hb hab, fun a b c ha hb hc0 hc2 => ⟨?_, fun h =>
      step_two_hyperbola hn h0 h1 ha hb hc0 hc2 h⟩⟩, fun m hm hκ0 => step_three hn hm hα hc hκ0⟩
  · obtain ⟨a, b, c, h1, h2, h3, h4, -, h5⟩ := step_one_ellipse hn hm h0 h1 hδ h
    exact ⟨a, b, c, h1, h2, h3, h4, h5⟩
  · obtain ⟨a, b, c, h1, h2, h3, h4, -, h5⟩ := step_one_hyperbola hn hm h0 h1 hδ hκ0 h
    exact ⟨a, b, c, h1, h2, h3, h4, h5⟩
  · rintro ⟨m, δ, hm, hδ, -, hC⟩
    have := necessary hn hm hc hδ ha hb hc2 hC
    rw [le_div_iff₀ hc, ← sq_le_sq₀ (by positivity) zero_le_one, mul_pow]
    nlinarith [sq_nonneg ⟪m, n⟫]

end Arche.Lessons.Next.N10Table.WhichCones
