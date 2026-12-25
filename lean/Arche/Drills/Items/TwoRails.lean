import Arche.Drills.Items.NinePlayers
import Arche.Lessons.First.G1Affine.PlanesInFour
import Arche.Lessons.First.G1Infinity.TwoEnds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.geo.infinity.height.two-rails.yaml`.

The eye is the zero of `ℝ³`. In the drills on drawing a point is `(x, y, z)`: `x` to the right, `y`
ahead, `z` upwards. Projective spaces and their flats are those of `G1Infinity.Dimension`, and an
affine space with its points at infinity is that of `G1Infinity.Height`.
-/

namespace Arche.Drills.Items.TwoRails

open Module LinearAlgebra.Projectivization Filter Topology
open Arche.Lessons.First.G1Infinity.Dimension Arche.Lessons.First.G1Infinity.Height
open Arche.Lessons.First.G1Affine.Meet (flat IsFlat Parallel mem_flat self_mem_flat common_point_iff
  vsub_mem flat_eq_of_mem finrank_sum joinDir join_isLeast finite_joinDir finrank_join_of_meet
  finrank_join_of_not_meet)
open Arche.Lessons.First.G1Affine.PlanesInFour (sp finrank_sp finrank_sp_inf sp_sup)
open Arche.Lessons.First.G1Infinity.TwoEnds (hatFlat_line)
open Arche.Lessons.GeoCoordinates.Plane (AffinePlane)
open Arche.Drills.Items.NinePlayers (Timetable IsPlane eqLines)

/-! ### On the glass -/

/-- `draw-a-point`. All lengths are in centimetres, the eye is at `(0, 0, 160)` and the ground is
`z = 0`. The line from the eye to the stone `(200, 400, 0)` has exactly one point on the glass
`y = 100`. It lies a quarter of the way ahead, `40` below the height of the eye and `50` to the
right. -/
theorem draw_a_point :
    let eye : ℝ × ℝ × ℝ := (0, 0, 160)
    let stone : ℝ × ℝ × ℝ := (200, 400, 0)
    (∀ t : ℝ, (eye + t • (stone - eye)).2.1 = 100 ↔ t = 1 / 4) ∧
    ∀ m : ℝ × ℝ × ℝ, (∃ t : ℝ, m = eye + t • (stone - eye)) ∧ m.2.1 = 100 →
      160 - m.2.2 = 40 ∧ m.1 = 50 ∧ (160 / 4 = (40 : ℝ) ∧ 200 / 4 = (50 : ℝ)) := by
  intro eye stone
  have h : ∀ t : ℝ, (eye + t • (stone - eye)).2.1 = 100 ↔ t = 1 / 4 := by
    intro t
    simp only [eye, stone, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, smul_eq_mul]
    constructor <;> intro h <;> linarith
  refine ⟨h, ?_⟩
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  rw [(h t).1 ht]
  norm_num [eye, stone]

/-- The eye is `(0, 0, 0)` and the upright glass is the plane `y = 1`. A point `(x, y, z)` with
`y > 0` is seen on the glass at `(x / y, 1, z / y)`; this is the place `(x / y, z / y)`, with the
horizon as the line where the second number is `0`. -/
noncomputable def picture (P : ℝ × ℝ × ℝ) : ℝ × ℝ := (P.1 / P.2.1, P.2.2 / P.2.1)

/-- The place on the glass is on the line through the eye and the point, and on no other place of
the glass is there such a point. -/
theorem picture_iff (P : ℝ × ℝ × ℝ) (hP : 0 < P.2.1) (u w : ℝ) :
    (∃ t : ℝ, (u, 1, w) = t • P) ↔ (u, w) = picture P := by
  obtain ⟨x, y, z⟩ := P
  have hy : y ≠ 0 := ne_of_gt hP
  simp only [picture, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul]
  constructor
  · rintro ⟨t, rfl, h, rfl⟩
    have ht : t = 1 / y := by field_simp; linarith
    subst ht
    constructor <;> field_simp
  · rintro ⟨rfl, rfl⟩
    refine ⟨1 / y, ?_, ?_, ?_⟩ <;> field_simp

/-- The drawing of the line `{P + td}` runs into the place `H` of the glass: far away along the
line, for growing `t`, the picture of `P + td` comes as near to `H` as one likes. -/
def RunsInto (P d : ℝ × ℝ × ℝ) (H : ℝ × ℝ) : Prop :=
  Tendsto (fun t : ℝ => picture (P + t • d)) atTop (𝓝 H)

/-- A line that runs away from the eye with the direction `(b, 1, c)` runs into `(b, c)`, wherever it
lies. -/
theorem runsInto (P : ℝ × ℝ × ℝ) (b c : ℝ) : RunsInto P (b, 1, c) (b, c) := by
  have key : ∀ x a : ℝ, Tendsto (fun t : ℝ => (x + t * a) / (P.2.1 + t)) atTop (𝓝 a) := by
    intro x a
    have h1 : Tendsto (fun t : ℝ => a + (x - a * P.2.1) / (P.2.1 + t)) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (-P.2.1)] with t ht
    have : P.2.1 + t ≠ 0 := by linarith
    field_simp
    ring
  have h := (key P.1 b).prodMk_nhds (key P.2.2 c)
  refine h.congr fun t => ?_
  simp [picture]

/-- The straight line of the glass on which the points `(p, q, z) + t(b, 1, 0)` are drawn. -/
def drawn (p q z b : ℝ) : Set (ℝ × ℝ) := {m | z * (m.1 - b) = (p - b * q) * m.2}

/-- `which-meet-there`. The glass is `y = 1`, the ground `z = -g` with `g > 0`, and the rails have the
direction `(a, 1, 0)`. They run into the point `H = (a, 0)` of the horizon.

First part: a line that runs away with any direction `(b, 1, c)`, from any point, runs into `H`
exactly if `(b, 1, c)` is the direction of the rails. So the fence and the wire run into `H`, and
where they lie does not matter.
Second part: a line with the direction of the rails that does not go through the eye is really drawn
as a line: its points in front of the eye have different places on the glass, all on the line `drawn`,
and `H` is on this line. If the line goes through the eye, all its points have the same place `H`.
Third part: a lane on the ground with a direction `(b, 1, 0)`, `b > a`, runs into the other point
`(b, 0)` of the horizon, and `H` is not on the line of its drawing, not even if this is lengthened.
Fourth part: the upright post at `(p, q)`, `q > 0`, is drawn upright, and even a post without an end
runs into no point of the glass. But the line of its drawing goes through `H` if (and only if) the
post stands exactly in the direction of the rails as seen from the eye, `p = aq`. -/
theorem which_meet_there (g a : ℝ) (hg : 0 < g) :
    (∀ (P : ℝ × ℝ × ℝ) (b c : ℝ), RunsInto P (b, 1, c) (a, 0) ↔ (b, 1, c) = (a, (1 : ℝ), (0 : ℝ))) ∧
    (∀ p q z : ℝ,
      ((¬ ∃ t : ℝ, (p, q, z) + t • (a, (1 : ℝ), (0 : ℝ)) = 0) →
        (∀ s t : ℝ, 0 < q + s → 0 < q + t →
          picture ((p, q, z) + s • (a, 1, 0)) = picture ((p, q, z) + t • (a, 1, 0)) → s = t) ∧
        (z, p - a * q) ≠ (0, 0)) ∧
      (∀ t : ℝ, 0 < q + t → picture ((p, q, z) + t • (a, 1, 0)) ∈ drawn p q z a) ∧
      (a, 0) ∈ drawn p q z a ∧
      ((∃ t : ℝ, (p, q, z) + t • (a, (1 : ℝ), (0 : ℝ)) = 0) →
        ∀ t : ℝ, 0 < q + t → picture ((p, q, z) + t • (a, 1, 0)) = (a, 0))) ∧
    (∀ p q b : ℝ, a < b → RunsInto (p, q, -g) (b, 1, 0) (b, 0) ∧ (b, (0 : ℝ)) ≠ (a, 0) ∧
      ¬ RunsInto (p, q, -g) (b, 1, 0) (a, 0) ∧
      (∀ t : ℝ, 0 < q + t → picture ((p, q, -g) + t • (b, 1, 0)) ∈ drawn p q (-g) b) ∧
      (a, 0) ∉ drawn p q (-g) b) ∧
    (∀ p q : ℝ, 0 < q → (∀ s, picture (p, q, s) = (p / q, s / q)) ∧
      (∀ H, ¬ RunsInto (p, q, -g) (0, 0, 1) H) ∧
      ((∃ s, picture (p, q, s) = (a, 0)) ↔ p = a * q)) := by
  have on : ∀ p q z b t : ℝ, 0 < q + t →
      picture ((p, q, z) + t • (b, 1, 0)) ∈ drawn p q z b := by
    intro p q z b t ht
    simp only [picture, drawn, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    field_simp
    ring
  have first : ∀ (P : ℝ × ℝ × ℝ) (b c : ℝ),
      RunsInto P (b, 1, c) (a, 0) ↔ (b, 1, c) = (a, (1 : ℝ), (0 : ℝ)) := by
    intro P b c
    constructor
    · intro h
      have := tendsto_nhds_unique (runsInto P b c) h
      simp only [Prod.mk.injEq] at this
      simp [this]
    · intro h
      rw [h]
      exact runsInto P a 0
  refine ⟨first, fun p q z => ⟨fun hn => ⟨?_, ?_⟩, fun t => on p q z a t, by simp [drawn], ?_⟩,
    fun p q b hb => ⟨runsInto _ b 0, ?_, ?_, fun t => on p q (-g) b t, ?_⟩,
    fun p q hq => ⟨fun s => rfl, ?_, ?_⟩⟩
  · intro s t hs ht h
    simp only [picture, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero,
      Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [div_eq_div_iff hs.ne' ht.ne'] at h1 h2
    by_contra hst
    have hst : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm hst)
    have hz : z = 0 := (mul_eq_zero.1 (show z * (t - s) = 0 by linarith)).resolve_right hst
    have hp : p - a * q = 0 :=
      (mul_eq_zero.1 (show (p - a * q) * (t - s) = 0 by linarith)).resolve_right hst
    exact hn ⟨-q, by simp [hz]; linarith⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hn ⟨-q, by simp [h.1]; linarith⟩
  · rintro ⟨r, hr⟩ t ht
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero,
      Prod.mk_eq_zero] at hr
    obtain ⟨h1, h2, rfl⟩ := hr
    have : p + t * a = a * (q + t) := by linear_combination h1 - a * h2
    simp [picture, this, ht.ne']
  · simp [hb.ne']
  · rw [first]
    simp [hb.ne']
  · simp only [drawn, Set.mem_ofPred_eq, mul_zero]
    exact mul_ne_zero (by linarith) (by linarith)
  · intro H h
    have h2 : Tendsto (fun t : ℝ => (-g + t) / q) atTop (𝓝 H.2) := by
      refine ((continuous_snd.tendsto H).comp h).congr fun t => ?_
      simp [picture]
    exact not_tendsto_nhds_of_tendsto_atTop
      ((tendsto_atTop_add_const_left _ _ tendsto_id).atTop_div_const hq) _ h2
  · constructor
    · rintro ⟨s, h⟩
      have := congrArg Prod.fst h
      simp only [picture] at this
      rwa [div_eq_iff hq.ne'] at this
    · rintro rfl
      exact ⟨0, by simp [picture, hq.ne']⟩

/-! ### Points with a height -/

/-- The point `[h : x : y]` of the projective plane over a field. -/
def pt {K : Type*} [Field K] (h x y : K) (hn : (h, x, y) ≠ 0) : ℙ K (K × K × K) :=
  Projectivization.mk K (h, x, y) hn

theorem pt_eq_iff {K : Type*} [Field K] {h x y h' x' y' : K} (hn : (h, x, y) ≠ 0)
    (hn' : (h', x', y') ≠ 0) :
    pt h x y hn = pt h' x' y' hn' ↔ ∃ c : K, h = c * h' ∧ x = c * x' ∧ y = c * y' := by
  rw [pt, pt, Projectivization.mk_eq_mk_iff']
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, eq_comm]

/-- `same-point`. Two vectors that are not zero give the same point exactly if one is a multiple of
the other. The first and the third point are the point `[2 : 4 : -6]`, with the factors `1/2` and
`-3/2`; the other two are not. For `(2, -4, 6)` the first two coordinates would need the factors `1` and
`-1`, and for `(3, 5, -5)`, which is `(2, 4, -6) + (1, 1, 1)`, the factors `3/2` and `5/4`. -/
theorem same_point :
    (∀ (v w : ℝ × ℝ × ℝ) (hv : v ≠ 0) (hw : w ≠ 0),
      Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw ↔ ∃ c : ℝ, v = c • w) ∧
    pt (1 : ℝ) 2 (-3) (by simp) = pt 2 4 (-6) (by simp) ∧
    pt (2 : ℝ) (-4) 6 (by simp) ≠ pt 2 4 (-6) (by simp) ∧
    pt (-3 : ℝ) (-6) 9 (by simp) = pt 2 4 (-6) (by simp) ∧
    pt (3 : ℝ) 5 (-5) (by simp) ≠ pt 2 4 (-6) (by simp) ∧
    ((1, 2, -3) : ℝ × ℝ × ℝ) = (1 / 2 : ℝ) • (2, 4, -6) ∧
    ((-3, -6, 9) : ℝ × ℝ × ℝ) = (-(3 / 2) : ℝ) • (2, 4, -6) ∧
    ((3, 5, -5) : ℝ × ℝ × ℝ) = (2, 4, -6) + (1, 1, 1) ∧
    (∀ c : ℝ, (2 = c * 2 ↔ c = 1) ∧ (-4 = c * 4 ↔ c = -1) ∧ (3 = c * 2 ↔ c = 3 / 2) ∧
      (5 = c * 4 ↔ c = 5 / 4)) := by
  refine ⟨fun v w hv hw => ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, fun c => ?_⟩
  · rw [Projectivization.mk_eq_mk_iff']
    simp only [eq_comm]
  · exact (pt_eq_iff _ _).2 ⟨1 / 2, by norm_num⟩
  · rw [Ne, pt_eq_iff]
    rintro ⟨c, h1, h2, -⟩
    linarith
  · exact (pt_eq_iff _ _).2 ⟨-(3 / 2), by norm_num⟩
  · rw [Ne, pt_eq_iff]
    rintro ⟨c, h1, h2, -⟩
    linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- The line `ax + by = ch` of the projective plane: the points `[h : x : y]` whose vectors satisfy
the equation. -/
noncomputable def eqLine {K : Type*} [Field K] (a b c : K) : Set (ℙ K (K × K × K)) :=
  projFlat (LinearMap.ker (a • (LinearMap.fst K K K ∘ₗ LinearMap.snd K K (K × K)) +
    b • (LinearMap.snd K K K ∘ₗ LinearMap.snd K K (K × K)) - c • LinearMap.fst K K (K × K)))

theorem pt_mem {K : Type*} [Field K] {a b c h x y : K} (hn : (h, x, y) ≠ 0) :
    pt h x y hn ∈ eqLine a b c ↔ a * x + b * y = c * h := by
  rw [pt, eqLine, mk_mem, LinearMap.mem_ker]
  simp [sub_eq_zero]

/-- `point-at-infinity`. The point `(x, y)` of the plane is on the line `5x - 2y = 4` exactly if
`[1 : x : y]` is on the line `5x - 2y = 4h`. The points at infinity `[0 : x : y]` on this line are
those with `5x - 2y = 0`, and all of them are the one point `[0 : 2 : 5]`. It has the form
`[0 : 2 : a]` only for `a = 5`. The line `5x - 2y = 4h` meets the line `x = 2h` in exactly one point,
and this is `[1 : b : c]` exactly for `b = 2`, `c = 3`. -/
theorem point_at_infinity :
    (∀ x y : ℝ, pt 1 x y (by simp) ∈ eqLine 5 (-2) 4 ↔ 5 * x - 2 * y = 4) ∧
    (∀ (x y : ℝ) (hn : ((0 : ℝ), x, y) ≠ 0), (pt 0 x y hn ∈ eqLine 5 (-2) 4 ↔ 5 * x - 2 * y = 0) ∧
      (pt 0 x y hn ∈ eqLine 5 (-2) 4 ↔ pt 0 x y hn = pt 0 2 5 (by simp))) ∧
    (∀ a : ℝ, pt 0 2 a (by simp) ∈ eqLine 5 (-2) 4 ↔ a = 5) ∧
    (∀ (h x y : ℝ) (hn : (h, x, y) ≠ 0), pt h x y hn ∈ eqLine 1 0 2 ↔ x = 2 * h) ∧
    (∀ p : ℙ ℝ (ℝ × ℝ × ℝ), p ∈ eqLine 5 (-2) 4 ∩ eqLine 1 0 2 ↔ p = pt 1 2 3 (by simp)) ∧
    (∀ b c : ℝ, pt 1 b c (by simp) ∈ eqLine 5 (-2) 4 ∩ eqLine 1 0 2 ↔ b = 2 ∧ c = 3) := by
  have ne3 : ∀ {h x y : ℝ}, (h, x, y) ≠ 0 → ¬ (h = 0 ∧ x = 0 ∧ y = 0) := by
    rintro h x y hn ⟨rfl, rfl, rfl⟩
    exact hn rfl
  refine ⟨fun x y => ?_, fun x y hn => ⟨?_, ?_⟩, fun a => ?_, fun h x y hn => ?_, fun p => ?_,
    fun b c => ?_⟩
  · rw [pt_mem]; constructor <;> intro h <;> linarith
  · rw [pt_mem]; constructor <;> intro h <;> linarith
  · rw [pt_mem, pt_eq_iff]
    constructor
    · exact fun h => ⟨x / 2, by simp, by ring, by linarith⟩
    · rintro ⟨c, -, rfl, rfl⟩
      ring
  · rw [pt_mem]; constructor <;> intro h <;> linarith
  · rw [pt_mem]; constructor <;> intro h <;> linarith
  · induction p using Projectivization.ind with
    | h w hw =>
      obtain ⟨h, x, y⟩ := w
      change pt h x y hw ∈ eqLine 5 (-2) 4 ∩ eqLine 1 0 2 ↔ pt h x y hw = _
      rw [Set.mem_inter_iff, pt_mem, pt_mem, pt_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h, by ring, by linarith, by linarith⟩
      · rintro ⟨c, rfl, rfl, rfl⟩
        constructor <;> ring
  · rw [Set.mem_inter_iff, pt_mem, pt_mem]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num

/-- The seven lines of the drill, in the order of the drill. -/
def seven : Fin 7 → Set (ℝ × ℝ) :=
  ![{p | p.1 + p.2 = 1}, {p | 2 * p.1 + 2 * p.2 = 5}, {p | p.1 - p.2 = 0}, {p | p.2 = p.1 + 3},
    {p | p.2 = 4}, {p | p.2 = -4}, {p | p.1 = 0}]

/-- The points at infinity of a line of the real plane: the points of the completed line that are not
points of the plane. -/
noncomputable def infinityOf (l : Set (ℝ × ℝ)) : Set (ℙ ℝ (ℝ × ℝ × ℝ)) := hatFlat ℝ (0 : ℝ × ℝ) l ∩ hInf ℝ (ℝ × ℝ)

/-- The directions of the seven lines. -/
def dirs : Fin 7 → ℝ × ℝ := ![(1, -1), (1, -1), (1, 1), (1, 1), (1, 0), (1, 0), (0, 1)]

theorem dirs_ne : ∀ i, dirs i ≠ 0 := by
  intro i
  fin_cases i <;> simp [dirs]

theorem seven_eq : ∀ i, ∃ P, seven i = flat P (ℝ ∙ dirs i) := by
  have key : ∀ (P v : ℝ × ℝ) (s : Set (ℝ × ℝ)), (∀ p, p ∈ s ↔ ∃ t : ℝ, t • v = p - P) →
      s = flat P (ℝ ∙ v) := by
    intro P v s h
    ext p
    rw [h, mem_flat, Submodule.mem_span_singleton, vsub_eq_sub]
  intro i
  fin_cases i
  · refine ⟨(0, 1), key _ _ _ fun p => ⟨fun h => ⟨p.1, ?_⟩, ?_⟩⟩
    · have h : p.1 + p.2 = 1 := h
      ext <;> simp [dirs]; linarith
    · rintro ⟨t, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [dirs] at h1 h2
      change p.1 + p.2 = 1
      linarith
  · refine ⟨(0, 5 / 2), key _ _ _ fun p => ⟨fun h => ⟨p.1, ?_⟩, ?_⟩⟩
    · have h : 2 * p.1 + 2 * p.2 = 5 := h
      ext <;> simp [dirs]; linarith
    · rintro ⟨t, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [dirs] at h1 h2
      change 2 * p.1 + 2 * p.2 = 5
      linarith
  · refine ⟨(0, 0), key _ _ _ fun p => ⟨fun h => ⟨p.1, ?_⟩, ?_⟩⟩
    · have h : p.1 - p.2 = 0 := h
      ext <;> simp [dirs]; linarith
    · rintro ⟨t, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [dirs] at h1 h2
      change p.1 - p.2 = 0
      linarith
  · refine ⟨(0, 3), key _ _ _ fun p => ⟨fun h => ⟨p.1, ?_⟩, ?_⟩⟩
    · have h : p.2 = p.1 + 3 := h
      ext <;> simp [dirs]; linarith
    · rintro ⟨t, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [dirs] at h1 h2
      change p.2 = p.1 + 3
      linarith
  · refine ⟨(0, 4), key _ _ _ fun p => ⟨fun h => ⟨p.1, ?_⟩, ?_⟩⟩
    · have h : p.2 = 4 := h
      ext <;> simp [dirs, h]
    · rintro ⟨t, h⟩
      have h2 := congrArg Prod.snd h
      simp [dirs] at h2
      change p.2 = 4
      linarith
  · refine ⟨(0, -4), key _ _ _ fun p => ⟨fun h => ⟨p.1, ?_⟩, ?_⟩⟩
    · have h : p.2 = -4 := h
      ext <;> simp [dirs, h]
    · rintro ⟨t, h⟩
      have h2 := congrArg Prod.snd h
      simp [dirs] at h2
      change p.2 = -4
      linarith
  · refine ⟨(0, 0), key _ _ _ fun p => ⟨fun h => ⟨p.2, ?_⟩, ?_⟩⟩
    · have h : p.1 = 0 := h
      ext <;> simp [dirs, h]
    · rintro ⟨t, h⟩
      have h1 := congrArg Prod.fst h
      simp [dirs] at h1
      exact h1.symm

/-- The number of the class of each line: two of the seven lines are parallel exactly if they have the
same number. -/
def cls : Fin 7 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3]

theorem dirs_eq_iff (i j : Fin 7) :
    atInfinity ℝ (dirs i) (dirs_ne i) = atInfinity ℝ (dirs j) (dirs_ne j) ↔ cls i = cls j := by
  rw [atInfinity, atInfinity, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, h⟩
    have h1 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) h
    have h2 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) h
    revert h1 h2
    fin_cases i <;> fin_cases j <;> simp [dirs, cls] <;> intros <;> linarith
  · intro h
    have : dirs i = dirs j := by
      revert h
      fin_cases i <;> fin_cases j <;> simp [dirs, cls]
    exact ⟨1, by rw [this, one_smul]⟩

/-- `count-the-directions`. Each of the seven lines has exactly one point at infinity, that of its
direction `(1, -1)`, `(1, -1)`, `(1, 1)`, `(1, 1)`, `(1, 0)`, `(1, 0)`, `(0, 1)`. Together these are
`4` points, and `3` of them lie on at least two of the lines: all but that of the last line. For any
two lines of the real plane, the points at infinity are equal exactly if the lines are parallel, and a
direction `v` and its opposite `-v` give the same one. -/
theorem count_the_directions :
    (∀ i, ∃ P, seven i = flat P (ℝ ∙ dirs i)) ∧
    (∀ i, infinityOf (seven i) = {atInfinity ℝ (dirs i) (dirs_ne i)}) ∧
    (⋃ i, infinityOf (seven i)).ncard = 4 ∧
    {p | ∃ i j, i ≠ j ∧ p ∈ infinityOf (seven i) ∧ p ∈ infinityOf (seven j)}.ncard = 3 ∧
    (∀ i j, i ≠ j → (infinityOf (seven i) = infinityOf (seven j) ↔
      ({i, j} : Finset (Fin 7)) = {0, 1} ∨ ({i, j} : Finset (Fin 7)) = {2, 3} ∨
        ({i, j} : Finset (Fin 7)) = {4, 5})) ∧
    (∀ (P Q v w : ℝ × ℝ), v ≠ 0 → w ≠ 0 →
      ((∃ p, infinityOf (flat P (ℝ ∙ v)) = {p}) ∧
      (infinityOf (flat P (ℝ ∙ v)) = infinityOf (flat Q (ℝ ∙ w)) ↔ Parallel (ℝ ∙ v) (ℝ ∙ w)))) ∧
    ∀ (v : ℝ × ℝ) (hv : v ≠ 0), atInfinity ℝ v hv = atInfinity ℝ (-v) (neg_ne_zero.2 hv) := by
  have one : ∀ i, infinityOf (seven i) = {atInfinity ℝ (dirs i) (dirs_ne i)} := fun i => by
    obtain ⟨P, h⟩ := seven_eq i
    rw [infinityOf, h]
    exact line_infinity 0 P (dirs_ne i)
  -- the four points at infinity, by the number of the class
  let r : Fin 4 → Fin 7 := ![0, 2, 4, 6]
  let q : Fin 4 → ℙ ℝ (ℝ × ℝ × ℝ) := fun c => atInfinity ℝ (dirs (r c)) (dirs_ne _)
  have hr : ∀ c, cls (r c) = c := by decide
  have hq : ∀ i, atInfinity ℝ (dirs i) (dirs_ne i) = q (cls i) := fun i =>
    (dirs_eq_iff _ _).2 (hr _).symm
  have inj : Function.Injective q := fun c d h => by
    rw [← hr c, ← hr d]
    exact (dirs_eq_iff _ _).1 h
  refine ⟨seven_eq, one, ?_, ?_, fun i j hij => ?_, fun P Q v w hv hw => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · have : (⋃ i, infinityOf (seven i)) = Set.range q := by
      ext p
      simp only [one, hq, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun ⟨i, h⟩ => ⟨_, h.symm⟩, fun ⟨c, h⟩ => ⟨r c, by rw [hr, h]⟩⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
    simp
  · have : {p | ∃ i j, i ≠ j ∧ p ∈ infinityOf (seven i) ∧ p ∈ infinityOf (seven j)} =
        q '' {0, 1, 2} := by
      ext p
      simp only [one, hq, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨i, j, hij, h1, h2⟩
        refine ⟨cls i, ?_, h1.symm⟩
        have h3 := inj (h1.symm.trans h2)
        have key : ∀ i j, i ≠ j → cls i = cls j → cls i = 0 ∨ cls i = 1 ∨ cls i = 2 := by decide
        exact key i j hij h3
      · rintro ⟨c, hc, rfl⟩
        rcases hc with rfl | rfl | rfl
        · exact ⟨0, 1, by decide, rfl, rfl⟩
        · exact ⟨2, 3, by decide, rfl, rfl⟩
        · exact ⟨4, 5, by decide, rfl, rfl⟩
    rw [this, Set.ncard_image_of_injective _ inj, Set.ncard_eq_toFinset_card']
    decide
  · rw [one, one, Set.singleton_eq_singleton_iff, dirs_eq_iff]
    revert i j
    decide
  · exact ⟨_, line_infinity 0 P hv⟩
  · rw [infinityOf, infinityOf, line_infinity 0 P hv, line_infinity 0 Q hw,
      Set.singleton_eq_singleton_iff]
    exact (lines_parallel_iff 0 P Q hv hw).symm
  · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by ext <;> simp⟩

/-! ### How large must the meeting be? -/

section Projective

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The dimensions `s` that occur for the intersection of two planes of the projective space. -/
def Meetings (K W : Type*) [Field K] [AddCommGroup W] [Module K W] : Set ℤ :=
  {s | ∃ F G : Set (ℙ K W), HasDim F 2 ∧ HasDim G 2 ∧ HasDim (F ∩ G) s}

/-- In a projective space of dimension `n` with `3 ≤ n ≤ 5`, the smallest dimension of the
intersection of two planes is `4 - n`. It is reached exactly if the two planes together span the whole
space. -/
theorem smallest (n : ℕ) (h3 : 3 ≤ n) (h5 : n ≤ 5) (hW : finrank K W = n + 1) :
    IsLeast (Meetings K W) (4 - n) ∧
    ∀ F G J : Set (ℙ K W), HasDim F 2 → HasDim G 2 → IsJoin F G J →
      (HasDim (F ∩ G) (4 - n) ↔ J = Set.univ) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have top : ∀ J : Set (ℙ K W), ∀ j, HasDim J j → j ≤ n ∧ (j = n ↔ J = Set.univ) := by
    rintro _ j ⟨T, rfl, _, hT⟩
    have := T.finrank_le
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · obtain rfl : T = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      ext p
      induction p using Projectivization.ind with
      | h w hw => simp [mk_mem]
    · have : T = ⊤ := by
        refine projFlat_injective (h.trans ?_)
        ext p
        induction p using Projectivization.ind with
        | h w hw => simp [mk_mem]
      rw [this, finrank_top] at hT
      omega
  refine ⟨⟨?_, ?_⟩, fun F G J hF hG hJ => ?_⟩
  · have key : ∀ s t : Finset (Fin (n + 1)), s.card = 3 → t.card = 3 → (s ∪ t).card = n + 1 →
        (4 - n : ℤ) ∈ Meetings K W := by
      intro s t hs ht hst
      have hli := (finBasisOfFinrankEq K W hW).linearIndependent
      have h1 := finrank_sp hli s
      have h2 := finrank_sp hli t
      have h3 := finrank_sp_inf hli s t
      refine ⟨_, _, hasDim_projFlat.2 ⟨inferInstance, by rw [h1, hs]; rfl⟩,
        hasDim_projFlat.2 ⟨inferInstance, by rw [h2, ht]; rfl⟩, ?_⟩
      rw [inter_eq]
      exact hasDim_projFlat.2 ⟨inferInstance, by omega⟩
    obtain rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    · exact key {0, 1, 2} {1, 2, 3} (by decide) (by decide) (by decide)
    · exact key {0, 1, 2} {2, 3, 4} (by decide) (by decide) (by decide)
    · exact key {0, 1, 2} {3, 4, 5} (by decide) (by decide) (by decide)
  · rintro s ⟨F, G, hF, hG, hs⟩
    obtain ⟨J, hJ⟩ : ∃ J, IsJoin F G J := by
      obtain ⟨U, rfl, -⟩ := hF
      obtain ⟨U', rfl, -⟩ := hG
      exact ⟨_, join_eq U U'⟩
    obtain ⟨s', j, hs', hj, h⟩ := dimension_formula hF hG hJ
    have := hs.unique hs'
    have := (top J j hj).1
    omega
  · obtain ⟨s, j, hs, hj, h⟩ := dimension_formula hF hG hJ
    rw [← (top J j hj).2]
    constructor
    · intro h'
      have := h'.unique hs
      omega
    · intro h'
      obtain rfl : s = 4 - n := by omega
      exact hs

end Projective

/-- `smallest-meeting`. For every projective space over every field: the smallest dimension of the
intersection of two planes is `1` in a space of dimension `3`, `0` in dimension `4` and `-1` in
dimension `5`, and each time it occurs. It is `2 + 2 - n`, because `s + j = 2 + 2` and the smallest
flat around both has a dimension `j ≤ n`; and it occurs exactly if this flat is the whole space. (A
projective space of dimension `n` is `ℙ(W)` with `dim W = n + 1`.) -/
theorem smallest_meeting (K : Type*) [Field K] :
    (∀ (W : Type*) [AddCommGroup W] [Module K W], finrank K W = 3 + 1 →
      IsLeast (Meetings K W) 1) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module K W], finrank K W = 4 + 1 →
      IsLeast (Meetings K W) 0) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module K W], finrank K W = 5 + 1 →
      IsLeast (Meetings K W) (-1)) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module K W] (n : ℕ), 3 ≤ n → n ≤ 5 → finrank K W = n + 1 →
      ∀ F G J : Set (ℙ K W), HasDim F 2 → HasDim G 2 → IsJoin F G J →
        ∃ s j : ℤ, HasDim (F ∩ G) s ∧ HasDim J j ∧ s + j = 2 + 2 ∧ j ≤ n ∧ 2 + 2 - n ≤ s ∧
          (s = 2 + 2 - n ↔ J = Set.univ)) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module K W], HasDim (∅ : Set (ℙ K W)) (-1)) := by
  refine ⟨fun W _ _ h => ?_, fun W _ _ h => ?_, fun W _ _ h => ?_,
    fun W _ _ n h3 h5 hW F G J hF hG hJ => ?_, fun W _ _ => ?_⟩
  · simpa using (smallest 3 le_rfl (by norm_num) h).1
  · simpa using (smallest 4 (by norm_num) (by norm_num) h).1
  · simpa using (smallest 5 (by norm_num) le_rfl h).1
  · obtain ⟨s, j, hs, hj, h⟩ := dimension_formula hF hG hJ
    have h1 := smallest (K := K) n h3 h5 hW
    have h2 : (4 - n : ℤ) ≤ s := h1.1.2 ⟨F, G, hF, hG, hs⟩
    refine ⟨s, j, hs, hj, h, by omega, by omega, ?_⟩
    rw [← h1.2 F G J hF hG hJ]
    exact ⟨fun e => by rw [e] at hs; simpa using hs, fun e => by have := hs.unique e; omega⟩
  · refine ⟨⊥, ?_, inferInstance, by simp⟩
    ext p
    induction p using Projectivization.ind with
    | h w hw => simp [mk_mem, hw]

section Lines

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Two different lines of a projective space that meet have exactly one common point. -/
theorem lines_meet {F G : Set (ℙ K W)} (hF : HasDim F 1) (hG : HasDim G 1) (hne : F ≠ G)
    (h : (F ∩ G).Nonempty) : HasDim (F ∩ G) 0 ∧ ∃! p, p ∈ F ∩ G := by
  have hs : HasDim (F ∩ G) 0 := by
    obtain ⟨U, rfl, _, hU⟩ := hF
    obtain ⟨U', rfl, _, hU'⟩ := hG
    have hlt : finrank K ↥(U ⊓ U') < finrank K U := by
      refine Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun hle => hne ?_)
      exact congrArg projFlat (Submodule.eq_of_le_of_finrank_eq hle (by omega))
    rw [inter_eq] at h ⊢
    obtain ⟨_, x, hx, hxU, -⟩ := h
    have : 0 < finrank K ↥(U ⊓ U') :=
      (Module.finrank_pos_iff_exists_ne_zero (R := K)).2
        ⟨⟨x, hxU⟩, fun h => hx (congrArg Subtype.val h)⟩
    exact hasDim_projFlat.2 ⟨inferInstance, by omega⟩
  obtain ⟨p, hp⟩ := hasDim_zero_iff.1 hs
  exact ⟨hs, p, by rw [hp]; rfl, fun q hq => by rw [hp] at hq; exact hq⟩

theorem empty_dim : HasDim (∅ : Set (ℙ K W)) (-1) := by
  refine ⟨⊥, ?_, inferInstance, by simp⟩
  ext p
  induction p using Projectivization.ind with
  | h w hw => simp [mk_mem, hw]

end Lines

/-- `three-pairs-of-lines`, for the lines `P + Kv` and `Q + Kw` of an affine space of dimension `3` over
any field, completed by its points at infinity.
First part (options 0 and 2): there are two different lines without a common point in the usual space
and without a common point at infinity.
Second part, for any two different lines. Option 1: they have a common point exactly if a plane of the
usual space contains both. Option 3: if they are parallel, they have exactly one common point, and it
is at infinity. If they have a common point, it is the only one, and `s = 0`, `j = 2`. If they have
none, then `s = -1`, `j = 3`, and they are not parallel: their points at infinity are different. -/
theorem three_pairs_of_lines (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] (hV : finrank K V = 3) (O : X) :
    (∃ (P Q : X) (v w : V), v ≠ 0 ∧ w ≠ 0 ∧ flat P (K ∙ v) ≠ flat Q (K ∙ w) ∧
      flat P (K ∙ v) ∩ flat Q (K ∙ w) = ∅ ∧
      hatFlat K O (flat P (K ∙ v)) ∩ hatFlat K O (flat Q (K ∙ w)) = ∅) ∧
    ∀ (P Q : X) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), flat P (K ∙ v) ≠ flat Q (K ∙ w) →
      let F := hatFlat K O (flat P (K ∙ v))
      let G := hatFlat K O (flat Q (K ∙ w))
      ((F ∩ G).Nonempty ↔ ∃ (S : X) (D : Submodule K V), finrank K D = 2 ∧
        flat P (K ∙ v) ⊆ flat S D ∧ flat Q (K ∙ w) ⊆ flat S D) ∧
      (Parallel (K ∙ v) (K ∙ w) → ∃! p, p ∈ F ∩ G) ∧
      (Parallel (K ∙ v) (K ∙ w) → F ∩ G = {atInfinity K v hv}) ∧
      ((F ∩ G).Nonempty → (∃! p, p ∈ F ∩ G) ∧ HasDim (F ∩ G) 0 ∧ ∀ J, IsJoin F G J → HasDim J 2) ∧
      (F ∩ G = ∅ → HasDim (F ∩ G) (-1) ∧ (∀ J, IsJoin F G J → HasDim J 3) ∧
        ¬ Parallel (K ∙ v) (K ∙ w) ∧ atInfinity K v hv ≠ atInfinity K w hw) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have dv : ∀ {x : V}, x ≠ 0 → finrank K (K ∙ x) = 1 := fun h => finrank_span_singleton h
  have par : ∀ {v w : V}, v ≠ 0 → w ≠ 0 → Parallel (K ∙ v) (K ∙ w) → K ∙ v = K ∙ w := by
    rintro v w hv hw (h | h)
    · exact Submodule.eq_of_le_of_finrank_eq h ((dv hv).trans (dv hw).symm)
    · exact (Submodule.eq_of_le_of_finrank_eq h ((dv hw).trans (dv hv).symm)).symm
  -- parallel lines have the point at infinity in common
  have inf : ∀ (P Q : X) {v w : V} (hv : v ≠ 0), K ∙ v = K ∙ w →
      atInfinity K v hv ∈ hatFlat K O (flat P (K ∙ v)) ∩ hatFlat K O (flat Q (K ∙ w)) :=
    fun P Q v w hv h => ⟨(atInfinity_mem_hatFlat hv).2 (Submodule.mem_span_singleton_self v),
      (atInfinity_mem_hatFlat hv).2 (h ▸ Submodule.mem_span_singleton_self v)⟩
  have main : ∀ (P Q : X) (v w : V), v ≠ 0 → w ≠ 0 → flat P (K ∙ v) ≠ flat Q (K ∙ w) →
      ((hatFlat K O (flat P (K ∙ v)) ∩ hatFlat K O (flat Q (K ∙ w))).Nonempty ↔
        ∃ (S : X) (D : Submodule K V), finrank K D = 2 ∧
          flat P (K ∙ v) ⊆ flat S D ∧ flat Q (K ∙ w) ⊆ flat S D) := by
    intro P Q v w hv hw hne
    have hsum := finrank_sum (K := K) (K ∙ v) (K ∙ w)
    rw [dv hv, dv hw] at hsum
    constructor
    · rintro ⟨p, hp, hp'⟩
      refine ⟨P, joinDir P Q (K ∙ v) (K ∙ w), ?_, (join_isLeast P Q _ _).1.2⟩
      by_cases hi : p ∈ hInf K V
      · have h1 : p ∈ ({atInfinity K v hv} : Set _) := (line_infinity O P hv).subset ⟨hp, hi⟩
        have h2 : p ∈ ({atInfinity K w hw} : Set _) := (line_infinity O Q hw).subset ⟨hp', hi⟩
        have e := (atInfinity_eq_iff hv hw).1 ((Set.mem_singleton_iff.1 h1).symm.trans h2)
        have hn : ¬ (flat P (K ∙ v) ∩ flat Q (K ∙ w)).Nonempty := by
          rintro ⟨R, h3, h4⟩
          exact hne (by rw [flat_eq_of_mem h3, flat_eq_of_mem h4, e])
        have h := finrank_join_of_not_meet hn
        rw [e, inf_idem, dv hw] at h
        rw [e]
        omega
      · obtain ⟨R, -, rfl⟩ := (hat_bijOn O).surjOn hi
        have h3 := hat_mem_hatFlat.1 hp
        have h4 := hat_mem_hatFlat.1 hp'
        have h := finrank_join_of_meet ⟨R, h3, h4⟩
        rw [dv hv, dv hw] at h
        have h0 : finrank K ↥((K ∙ v) ⊓ (K ∙ w)) < finrank K (K ∙ v) := by
          refine Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun hle => hne ?_)
          rw [flat_eq_of_mem h3, flat_eq_of_mem h4, par hv hw (Or.inl hle)]
        rw [dv hv] at h0
        omega
    · rintro ⟨S, D, hD, h1, h2⟩
      by_cases e : K ∙ v = K ∙ w
      · exact ⟨_, inf P Q hv e⟩
      have hP := h1 (self_mem_flat P _)
      have hQ := h2 (self_mem_flat Q _)
      have hvD : K ∙ v ≤ D := (Submodule.span_singleton_le_iff_mem _ _).2 (by
        simpa using vsub_mem hP (h1 ⟨v, Submodule.mem_span_singleton_self v, rfl⟩))
      have hwD : K ∙ w ≤ D := (Submodule.span_singleton_le_iff_mem _ _).2 (by
        simpa using vsub_mem hQ (h2 ⟨w, Submodule.mem_span_singleton_self w, rfl⟩))
      have h0 : finrank K ↥((K ∙ v) ⊓ (K ∙ w)) < finrank K (K ∙ v) :=
        Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun hle => e (par hv hw (Or.inl hle)))
      rw [dv hv] at h0
      have hs : (K ∙ v) ⊔ (K ∙ w) = D :=
        Submodule.eq_of_le_of_finrank_eq (sup_le hvD hwD) (by omega)
      obtain ⟨R, h3, h4⟩ := (common_point_iff P Q (K ∙ v) (K ∙ w)).2 (hs ▸ vsub_mem hP hQ)
      exact ⟨_, hat_mem_hatFlat.2 h3, hat_mem_hatFlat.2 h4⟩
  refine ⟨?_, fun P Q v w hv hw hne => ?_⟩
  · have he := (finBasisOfFinrankEq K V hV).linearIndependent
    set e := finBasisOfFinrankEq K V hV
    have hempty : flat O (K ∙ e 0) ∩ flat (e 2 +ᵥ O) (K ∙ e 1) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty, common_point_iff, vadd_vsub]
      have h1 : ∀ i, K ∙ e i = sp K e {i} := fun i => by simp [sp]
      rw [h1, h1, sp_sup]
      exact he.notMem_span_image (by decide)
    have hne : flat O (K ∙ e 0) ≠ flat (e 2 +ᵥ O) (K ∙ e 1) := fun h => by
      rw [← h, Set.inter_self] at hempty
      exact Set.notMem_empty _ (hempty ▸ self_mem_flat O (K ∙ e 0))
    refine ⟨O, e 2 +ᵥ O, e 0, e 1, he.ne_zero _, he.ne_zero _, hne, hempty, ?_⟩
    refine Set.eq_empty_of_forall_notMem fun p ⟨hp, hp'⟩ => ?_
    by_cases hi : p ∈ hInf K V
    · have h1 : p ∈ ({atInfinity K (e 0) (he.ne_zero 0)} : Set _) :=
        (line_infinity O O (he.ne_zero 0)).subset ⟨hp, hi⟩
      have h2 : p ∈ ({atInfinity K (e 1) (he.ne_zero 1)} : Set _) :=
        (line_infinity O (e 2 +ᵥ O) (he.ne_zero 1)).subset ⟨hp', hi⟩
      have h3 := (atInfinity_eq_iff (he.ne_zero 0) (he.ne_zero 1)).1
        ((Set.mem_singleton_iff.1 h1).symm.trans h2)
      have h4 : e 0 ∈ sp K e {1} := by
        simpa [sp] using h3 ▸ Submodule.mem_span_singleton_self (e 0)
      exact he.notMem_span_image (by decide) h4
    · obtain ⟨R, -, rfl⟩ := (hat_bijOn O).surjOn hi
      exact Set.notMem_empty R (hempty ▸ ⟨hat_mem_hatFlat.1 hp, hat_mem_hatFlat.1 hp'⟩)
  · intro F G
    have hF : HasDim F 1 := hatFlat_line O P hv
    have hG : HasDim G 1 := hatFlat_line O Q hw
    have hFG : F ≠ G := fun h => hne (hatFlat_injOn O ⟨P, _, rfl⟩ ⟨Q, _, rfl⟩ h)
    have pt : Parallel (K ∙ v) (K ∙ w) → atInfinity K v hv ∈ F ∩ G := fun h =>
      inf P Q hv (par hv hw h)
    have np : F ∩ G = ∅ → ¬ Parallel (K ∙ v) (K ∙ w) := fun h h' =>
      Set.notMem_empty _ (h ▸ pt h')
    refine ⟨main P Q v w hv hw hne, fun h => (lines_meet hF hG hFG ⟨_, pt h⟩).2, fun h => ?_,
      fun h => ?_, fun h => ⟨h ▸ empty_dim, fun J hJ => ?_, np h, fun h' => np h ?_⟩⟩
    · obtain ⟨p, hp, hu⟩ := (lines_meet hF hG hFG ⟨_, pt h⟩).2
      exact Set.eq_singleton_iff_unique_mem.2 ⟨pt h, fun q hq => (hu q hq).trans (hu _ (pt h)).symm⟩
    · obtain ⟨h0, h1⟩ := lines_meet hF hG hFG h
      refine ⟨h1, h0, fun J hJ => ?_⟩
      obtain ⟨s, j, hs, hj, hsj⟩ := dimension_formula hF hG hJ
      have := h0.unique hs
      obtain rfl : j = 2 := by omega
      exact hj
    · obtain ⟨s, j, hs, hj, hsj⟩ := dimension_formula hF hG hJ
      have := (h ▸ empty_dim : HasDim (F ∩ G) (-1)).unique hs
      obtain rfl : j = 3 := by omega
      exact hj
    · exact (lines_parallel_iff O P Q hv hw).2 h'

/-! ### Hosts and tables -/

/-- The people at the new tables. The new people are the old ones and one host for each evening. The
table `some (e, t)` has the people of the old table `t` on the evening `e` and the host of `e`; the
table `none` has the hosts. -/
def newTable {E P T : Type*} (s : Timetable E P T) : Option (E × T) → Set (P ⊕ E)
  | some x => insert (Sum.inr x.1) (Sum.inl '' s.table x)
  | none => Set.range Sum.inr

/-- `add-the-hosts`, for every timetable with `16` people, `5` evenings and `4` tables, where each
table has four people on each evening and any two people meet at a table exactly once. With the hosts
there are `21` people and `21` tables, which are different sets of people, and each table has `5`
people. An old table had `4` and there were `20` of them; the table of the hosts has the `5` hosts.
Such timetables exist. -/
theorem add_the_hosts :
    (∀ (E P T : Type*) (s : Timetable E P T), Nat.card P = 16 → Nat.card E = 5 → Nat.card T = 4 →
      Nat.card (P ⊕ E) = 21 ∧ Nat.card (Option (E × T)) = 21 ∧ (Set.range (newTable s)).ncard = 21 ∧
      (∀ t, (newTable s t).ncard = 5) ∧
      Nat.card (E × T) = 20 ∧ (∀ x, (s.table x).ncard = 4) ∧ 16 + 5 = 21 ∧ 5 * 4 + 1 = 21) ∧
    Nonempty (Timetable (Fin 5) (Fin 4 × Fin 4) (Fin 4)) := by
  refine ⟨fun E P T s hP hE hT => ?_, ⟨Arche.Drills.Items.NinePlayers.sixteen⟩⟩
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have : Finite E := Nat.finite_of_card_ne_zero (by omega)
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have h4 : ∀ x, (s.table x).ncard = 4 := fun x => s.four x.1 x.2
  have h20 : Nat.card (E × T) = 20 := by rw [Nat.card_prod, hE, hT]
  have h21 : Nat.card (Option (E × T)) = 21 := by rw [Finite.card_option, h20]
  have inj : Function.Injective (newTable s) := by
    -- the host names the evening, and any player at the table names the table
    have host : ∀ (x : E × T) (e : E), Sum.inr e ∈ newTable s (some x) ↔ e = x.1 := by
      intro x e
      simp [newTable]
    have old : ∀ (x : E × T) (p : P), Sum.inl p ∈ newTable s (some x) ↔ p ∈ s.table x := by
      intro x p
      simp [newTable]
    have some_p : ∀ x, ∃ p, p ∈ s.table x := fun x =>
      Set.nonempty_of_ncard_ne_zero (by rw [h4]; norm_num)
    have none' : ∀ p : P, Sum.inl p ∉ newTable s none := by
      rintro p ⟨e, he⟩
      cases he
    rintro (_ | x) (_ | y) h
    · rfl
    · obtain ⟨p, hp⟩ := some_p y
      exact absurd (h ▸ (old y p).2 hp) (none' p)
    · obtain ⟨p, hp⟩ := some_p x
      exact absurd (h ▸ (old x p).2 hp) (none' p)
    · have h1 : x.1 = y.1 := (host y x.1).1 (h ▸ (host x x.1).2 rfl)
      obtain ⟨p, hp⟩ := some_p x
      have hq : p ∈ s.table y := (old y p).1 (h ▸ (old x p).2 hp)
      have hp : s.seat x.1 p = x.2 := hp
      have hq : s.seat y.1 p = y.2 := hq
      exact congrArg some (Prod.ext h1 (by rw [← hp, ← hq, h1]))
  refine ⟨by rw [Nat.card_sum, hP, hE], h21, ?_, ?_, h20, h4, rfl, rfl⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, h21]
  · rintro (_ | x)
    · change (Set.range (Sum.inr : E → P ⊕ E)).ncard = 5
      rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, hE]
    · change (insert (Sum.inr x.1) (Sum.inl '' s.table x)).ncard = 5
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ Sum.inl_injective, h4]

/-- A club: `I m g` says that the member `m` is in the group `g`. There are `31` members and `31`
groups with `6` members each, any two members are together in exactly one group, and any two groups
have exactly one member in common. -/
structure IsClub {M G : Type*} (I : M → G → Prop) : Prop where
  members : Nat.card M = 31
  groups : Nat.card G = 31
  six : ∀ g, {m | I m g}.ncard = 6
  together : ∀ m m', m ≠ m' → ∃! g, I m g ∧ I m' g
  common : ∀ g g', g ≠ g' → ∃! m, I m g ∧ I m g'

/-- An example: the group `g` has the members `g, g + 1, g + 3, g + 8, g + 12, g + 18` modulo `31`. -/
def example31 (m g : Fin 31) : Prop := m - g ∈ ({0, 1, 3, 8, 12, 18} : Finset (Fin 31))

theorem example31_six : ∀ g : Fin 31, (Finset.univ.filter fun m : Fin 31 =>
    m - g ∈ ({0, 1, 3, 8, 12, 18} : Finset (Fin 31))).card = 6 := by decide +kernel

/-- `take-a-line-away`, for every such club and every group `g` that leaves with all its members.
`25` members and `30` groups are left, and each of these groups has `5` members left, because it had
exactly one in common with `g`. Each of the `6` members `m` of `g` was in `5` of the groups that are
left; each of these groups contained exactly one member of `g`, so that the `30` groups fall into `6`
classes of `5`; and two groups of one class have nobody in common who is left. Such clubs exist. -/
theorem take_a_line_away :
    (∀ (M G : Type*) (I : M → G → Prop), IsClub I → ∀ g : G,
      Nat.card {m // ¬ I m g} = 25 ∧ Nat.card {h // h ≠ g} = 30 ∧
      (∀ h, h ≠ g → {m | I m h ∧ ¬ I m g}.ncard = 5) ∧
      {m | I m g}.ncard = 6 ∧
      (∀ m, I m g → {h | h ≠ g ∧ I m h}.ncard = 5) ∧
      (∀ h, h ≠ g → ∃! m, I m g ∧ I m h) ∧
      ∀ m, I m g → ∀ h h', h ≠ g → h' ≠ g → h ≠ h' → I m h → I m h' →
        ∀ x, ¬ I x g → ¬ (I x h ∧ I x h')) ∧
    ∃ I : Fin 31 → Fin 31 → Prop, IsClub I := by
  classical
  constructor
  · intro M G I hI g
    have : Finite M := Nat.finite_of_card_ne_zero (by rw [hI.members]; norm_num)
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hI.groups]; norm_num)
    have := Fintype.ofFinite M
    have := Fintype.ofFinite G
    have five : ∀ m h, I m h → {x | I x h ∧ x ≠ m}.ncard = 5 := by
      intro m h hm
      have e : {x | I x h ∧ x ≠ m} = {x | I x h} \ {m} := rfl
      rw [e, Set.ncard_sdiff_singleton_of_mem hm, hI.six]
    -- each member is in six groups: count the other members by the group they share with `m`
    have deg : ∀ m, {h | I m h}.ncard = 6 := by
      intro m
      have h1 : ({x | x ≠ m} : Set M).ncard = 30 := by
        have e : ({x | x ≠ m} : Set M) = Set.univ \ {m} := by ext; simp
        rw [e, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ m), Set.ncard_univ, hI.members]
      have h2 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun x : M => x ≠ m)
        (t := Finset.univ.filter fun h => I m h)
        (f := fun x => if hx : m ≠ x then (hI.together m x hx).choose else g) (by
          intro x hx
          have hx' : m ≠ x := Ne.symm (by simpa using hx)
          have := (hI.together m x hx').choose_spec.1.1
          simpa [hx'] using this)
      have h3 : ∀ h ∈ Finset.univ.filter (fun h => I m h),
          ((Finset.univ.filter fun x : M => x ≠ m).filter fun x =>
            (if hx : m ≠ x then (hI.together m x hx).choose else g) = h).card = 5 := by
        intro h hh
        have hh : I m h := by simpa using hh
        rw [← five m h hh, Set.ncard_eq_toFinset_card']
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx, e⟩
          rw [dite_eq_left (Ne.symm hx)] at e
          exact ⟨e ▸ (hI.together m x (Ne.symm hx)).choose_spec.1.2, hx⟩
        · rintro ⟨hx, hx'⟩
          refine ⟨hx', ?_⟩
          rw [dite_eq_left (Ne.symm hx')]
          exact ((hI.together m x (Ne.symm hx')).choose_spec.2 h ⟨hh, hx⟩).symm
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h2
      have h4 : (Finset.univ.filter fun x : M => x ≠ m).card = 30 := by
        rw [← h1, ← Set.ncard_coe_finset]
        simp
      have h5 : {h | I m h}.ncard = (Finset.univ.filter fun h => I m h).card := by
        rw [← Set.ncard_coe_finset]
        simp
      omega
    refine ⟨?_, ?_, fun h hh => ?_, hI.six g, fun m hm => ?_, fun h hh => hI.common g h hh.symm,
      fun m hm h h' hh hh' hne h1 h2 x hx h3 => ?_⟩
    · have h1 := Set.ncard_add_ncard_compl {m | I m g}
      rw [hI.six, hI.members] at h1
      change ({m | I m g}ᶜ : Set M).ncard = 25
      omega
    · have h1 := Set.ncard_add_ncard_compl ({g} : Set G)
      rw [Set.ncard_singleton, hI.groups] at h1
      change ({g}ᶜ : Set G).ncard = 30
      omega
    · obtain ⟨m, ⟨h1, h2⟩, hu⟩ := hI.common h g hh
      rw [← five m h h1]
      congr 1
      ext x
      exact ⟨fun hx => ⟨hx.1, fun e => hx.2 (e ▸ h2)⟩, fun hx => ⟨hx.1, fun e => hx.2 (hu x ⟨hx.1, e⟩)⟩⟩
    · have e : {h | h ≠ g ∧ I m h} = {h | I m h} \ {g} := by
        ext h
        exact and_comm
      rw [e, Set.ncard_sdiff_singleton_of_mem hm, deg]
    · exact hx ((hI.common h h' hne).unique h3 ⟨h1, h2⟩ ▸ hm)
  · refine ⟨example31, by simp, by simp, ?_, ?_, ?_⟩
    · intro g
      rw [← example31_six g, ← Set.ncard_coe_finset]
      simp [example31]
    · unfold example31 ExistsUnique; decide +kernel
    · unfold example31 ExistsUnique; decide +kernel

section ProjectivePlane

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Two different points of a projective space lie on exactly one line. -/
theorem one_line {p q : ℙ K W} (hpq : p ≠ q) :
    ∃! F : Set (ℙ K W), HasDim F 1 ∧ p ∈ F ∧ q ∈ F := by
  induction p using Projectivization.ind with
  | h v hv =>
  induction q using Projectivization.ind with
  | h w hw =>
    have hi : LinearIndependent K ![v, w] := by
      rw [LinearIndependent.pair_iff' hv]
      exact fun a h => hpq ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨a, h⟩).symm
    have h2 : finrank K (Submodule.span K {v, w}) = 2 := by
      have h1 := finrank_span_eq_card hi
      rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h1
    refine ⟨projFlat (Submodule.span K {v, w}), ⟨hasDim_projFlat.2
      ⟨.of_finrank_pos (by omega), by rw [h2]; rfl⟩, (mk_mem hv).2 (Submodule.subset_span (by simp)),
      (mk_mem hw).2 (Submodule.subset_span (by simp))⟩, ?_⟩
    rintro _ ⟨⟨U, rfl, _, hU⟩, h3, h4⟩
    refine congrArg projFlat (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_).symm
    · rintro x (rfl | rfl)
      exacts [(mk_mem hv).1 h3, (mk_mem hw).1 h4]
    · omega

/-- Two different lines of a projective plane have exactly one common point. -/
theorem one_point (hW : finrank K W = 3) {F G : Set (ℙ K W)} (hF : HasDim F 1) (hG : HasDim G 1)
    (hne : F ≠ G) : ∃! p, p ∈ F ∩ G := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  exact (lines_meet hF hG hne (meet_of_le (n := 2) (by rw [hW]; rfl) hF hG (by norm_num))).2

/-- What is left of the lines of a projective space when the line `F₀` is taken away with all its
points: the sets `F \ F₀` for the lines `F ≠ F₀`. -/
def linesOff (F₀ : Set (ℙ K W)) : Set (Set {p // p ∉ F₀}) :=
  {l | ∃ F, HasDim F 1 ∧ F ≠ F₀ ∧ l = Subtype.val ⁻¹' F}

/-- Take any line `F₀` of a projective plane away. The other points, with the other lines, form an
affine plane. -/
theorem affine_off (hW : finrank K W = 3) {F₀ : Set (ℙ K W)} (h₀ : HasDim F₀ 1) :
    IsPlane (linesOff F₀) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  refine ⟨⟨linesOff F₀, ?_, ?_, ?_⟩, rfl⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    obtain ⟨F, ⟨hF, h1, h2⟩, hu⟩ := one_line (fun h => hpq (Subtype.ext h) : p ≠ q)
    refine ⟨_, ⟨⟨F, hF, fun h => hp (h ▸ h1), rfl⟩, h1, h2⟩, ?_⟩
    rintro _ ⟨⟨F', hF', -, rfl⟩, h3, h4⟩
    rw [hu F' ⟨hF', h3, h4⟩]
  · -- the parallel to `F` through `p` is the line through `p` and the point of `F` on `F₀`
    rintro _ ⟨F, hF, hF0, rfl⟩ ⟨p, hp⟩ hpF
    have hpF : p ∉ F := hpF
    obtain ⟨r, ⟨hr, hr0⟩, hur⟩ := one_point hW hF h₀ hF0
    obtain ⟨M, ⟨hM, h1, h2⟩, huM⟩ := one_line (fun h => hp (h ▸ hr0) : p ≠ r)
    refine ⟨_, ⟨⟨M, hM, fun h => hp (h ▸ h1), rfl⟩, h1, ?_⟩, ?_⟩
    · rintro ⟨x, hx⟩ (hxM : x ∈ M) (hxF : x ∈ F)
      have hMF : M ≠ F := fun h => hpF (h ▸ h1)
      exact hx ((one_point hW hM hF hMF).unique ⟨hxM, hxF⟩ ⟨h2, hr⟩ ▸ hr0)
    · rintro _ ⟨⟨M', hM', -, rfl⟩, h3, h4⟩
      have h3 : p ∈ M' := h3
      obtain ⟨s, ⟨hs, hsF⟩, -⟩ := one_point hW hM' hF (fun h => hpF (h ▸ h3))
      have hs0 : s ∈ F₀ := by
        by_contra hn
        exact h4 ⟨s, hn⟩ hs hsF
      rw [huM M' ⟨hM', h3, hur s ⟨hsF, hs0⟩ ▸ hs⟩]
  · obtain ⟨U, rfl, _, hU⟩ := h₀
    have hU : finrank K U = 2 := by omega
    obtain ⟨a, ha⟩ : ∃ a, a ∉ U := by
      by_contra! h
      have : U = ⊤ := (Submodule.eq_top_iff').2 h
      rw [this, finrank_top] at hU
      omega
    have ne : ∀ u ∈ U, a + u ∉ U := fun u hu h => ha ((U.add_mem_iff_left hu).1 h)
    have ne0 : ∀ u ∈ U, a + u ≠ 0 := fun u hu h => ne u hu (h ▸ U.zero_mem)
    let pnt : U → {p : ℙ K W // p ∉ projFlat U} := fun u =>
      ⟨Projectivization.mk K (a + u) (ne0 u u.2), fun h => ne u u.2 ((mk_mem _).1 h)⟩
    have inj : Function.Injective pnt := by
      intro u u' h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 (congrArg Subtype.val h)
      have h1 : (c - 1) • a = u - c • (u' : W) := by
        rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, ← smul_add, hc, add_comm]
      have h2 : (c - 1) • a ∈ U := h1 ▸ U.sub_mem u.2 (U.smul_mem c u'.2)
      have hc1 : c = 1 := by
        by_contra hn
        exact ha ((U.smul_mem_iff (sub_ne_zero.2 hn)).1 h2)
      rw [hc1, one_smul] at hc
      exact Subtype.ext (add_left_cancel hc).symm
    let b := finBasisOfFinrankEq K U hU
    refine ⟨pnt 0, pnt (b 0), pnt (b 1), inj.ne (b.ne_zero 0).symm, inj.ne (b.ne_zero 1).symm,
      inj.ne (b.injective.ne (by decide)), ?_⟩
    rintro _ ⟨F, ⟨T, rfl, _, hT⟩, -, rfl⟩ ⟨h0, h1, h2⟩
    have h0 : a + ((0 : U) : W) ∈ T := (mk_mem _).1 h0
    have h1 : a + (b 0 : W) ∈ T := (mk_mem _).1 h1
    have h2 : a + (b 1 : W) ∈ T := (mk_mem _).1 h2
    rw [ZeroMemClass.coe_zero, add_zero] at h0
    have hle : U ≤ T := by
      intro u hu
      have h := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at h
      rw [← h]
      exact T.add_mem (T.smul_mem _ ((T.add_mem_iff_right h0).1 h1))
        (T.smul_mem _ ((T.add_mem_iff_right h0).1 h2))
    exact ha (Submodule.eq_of_le_of_finrank_eq hle (by omega) ▸ h0)

/-- Any subspace is carried to any other of the same dimension by a linear bijection. -/
theorem carry [FiniteDimensional K W] {U U' : Submodule K W} (h : finrank K U = finrank K U') :
    ∃ T : W ≃ₗ[K] W, U.map T.toLinearMap = U' := by
  obtain ⟨C, hC⟩ := U.exists_isCompl
  obtain ⟨C', hC'⟩ := U'.exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  let e : U ≃ₗ[K] U' := LinearEquiv.ofFinrankEq _ _ h
  let f : C ≃ₗ[K] C' := LinearEquiv.ofFinrankEq _ _ (by omega)
  let T := (Submodule.prodEquivOfIsCompl U C hC).symm ≪≫ₗ (e.prodCongr f) ≪≫ₗ
    Submodule.prodEquivOfIsCompl U' C' hC'
  refine ⟨T, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have : T u = e ⟨u, hu⟩ := by
      have h3 : (Submodule.prodEquivOfIsCompl U C hC).symm u = (⟨u, hu⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left U C hC ⟨u, hu⟩
      simp [T, h3]
    change T u ∈ U'
    rw [this]
    exact (e ⟨u, hu⟩).2
  · rw [← h]
    exact LinearEquiv.finrank_map_eq T U

theorem map_projFlat (T : W ≃ₗ[K] W) (S : Submodule K W) :
    Projectivization.map T.toLinearMap T.injective '' projFlat S =
      projFlat (S.map T.toLinearMap) := by
  ext p
  constructor
  · rintro ⟨_, ⟨w, hw, hS, rfl⟩, rfl⟩
    rw [Projectivization.map_mk, mk_mem]
    exact ⟨w, hS, rfl⟩
  · rintro ⟨_, hw, ⟨w, hS, rfl⟩, rfl⟩
    have hw0 : w ≠ 0 := fun h => hw (by rw [h, map_zero])
    exact ⟨_, ⟨w, hw0, hS, rfl⟩, Projectivization.map_mk _ _ _ _⟩

end ProjectivePlane

/-- The point `[h : 1 : y]`. -/
def onePt {K : Type*} [Field K] (v : K × K) : ℙ K (K × K × K) := pt v.1 1 v.2 (by simp)

/-- `which-is-infinity`, for every field `K`. The answer is yes.
First part: the points that are not on the line `x = 0` form an affine plane with the remaining lines.
Second part: these points are the points `[h : 1 : y]`, each for exactly one pair `(h, y)`, and in the
coordinates `h` and `y` the remaining lines are exactly the lines `ah + by = c`.
Third part: the lines of the projective plane are the flats `ℙ(U)` with `dim U = 2`. Any of them can
be carried to any other by a bijective linear map, which carries lines to lines. And whichever line
is taken away, the remaining points and lines form an affine plane. -/
theorem which_is_infinity (K : Type*) [Field K] :
    HasDim (eqLine (1 : K) 0 0) 1 ∧
    (∀ (h x y : K) (hn : (h, x, y) ≠ 0), pt h x y hn ∈ eqLine (1 : K) 0 0 ↔ x = 0) ∧
    IsPlane (linesOff (eqLine (1 : K) 0 0)) ∧
    Set.BijOn (onePt : K × K → _) Set.univ (eqLine (1 : K) 0 0)ᶜ ∧
    {l : Set (K × K) | ∃ F, HasDim F 1 ∧ F ≠ eqLine (1 : K) 0 0 ∧ l = onePt ⁻¹' F} = eqLines K ∧
    (∀ U U' : Submodule K (K × K × K), finrank K U = 2 → finrank K U' = 2 →
      ∃ T : (K × K × K) ≃ₗ[K] (K × K × K),
        Projectivization.map T.toLinearMap T.injective '' projFlat U = projFlat U' ∧
        ∀ F : Set (ℙ K (K × K × K)), HasDim F 1 →
          HasDim (Projectivization.map T.toLinearMap T.injective '' F) 1) ∧
    (∀ F₀ : Set (ℙ K (K × K × K)), HasDim F₀ 1 → IsPlane (linesOff F₀)) := by
  have hW : finrank K (K × K × K) = 3 := by simp
  have hW' : (finrank K (K × K × K) : ℤ) = 2 + 1 := by rw [hW]; rfl
  have mem : ∀ (h x y : K) (hn : (h, x, y) ≠ 0), pt h x y hn ∈ eqLine (1 : K) 0 0 ↔ x = 0 := by
    intro h x y hn
    rw [pt_mem]
    simp
  -- every equation that is not trivial gives a line
  have line : ∀ a b c : K, (a, b, c) ≠ 0 → HasDim (eqLine a b c) 1 := by
    intro a b c hn
    refine (isHyperplane_iff hW').1 ⟨_, fun h0 => hn ?_, rfl⟩
    have h1 := LinearMap.congr_fun h0 (0, 1, 0)
    have h2 := LinearMap.congr_fun h0 (0, 0, 1)
    have h3 := LinearMap.congr_fun h0 (1, 0, 0)
    simp at h1 h2 h3
    simp [h1, h2, h3]
  have eqn : ∀ F : Set (ℙ K (K × K × K)), HasDim F 1 → ∃ a b c : K, F = eqLine a b c := by
    intro F hF
    obtain ⟨f, -, rfl⟩ := (isHyperplane_iff (n := 2) hW').2 hF
    refine ⟨f (0, 1, 0), f (0, 0, 1), -f (1, 0, 0), congrArg projFlat (congrArg _ ?_)⟩
    ext <;> simp [Prod.zero_eq_mk]
  have h0 := line 1 0 0 (by simp)
  refine ⟨h0, mem, affine_off hW h0, ⟨fun v _ h => ?_, ?_, ?_⟩, ?_, fun U U' hU hU' => ?_,
    fun F₀ h => affine_off hW h⟩
  · exact one_ne_zero ((mem _ _ _ _).1 h)
  · rintro v - w - h
    obtain ⟨c, h1, h2, h3⟩ := (pt_eq_iff _ _).1 h
    obtain rfl : c = 1 := by simpa using h2.symm
    ext
    · rw [h1, one_mul]
    · rw [h3, one_mul]
  · intro p hp
    induction p using Projectivization.ind with
    | h w hw =>
      obtain ⟨h, x, y⟩ := w
      have hx : x ≠ 0 := fun e => hp ((mem h x y hw).2 e)
      refine ⟨(h / x, y / x), trivial, (pt_eq_iff _ hw).2 ⟨1 / x, ?_, ?_, ?_⟩⟩ <;> field_simp
  · ext l
    constructor
    · rintro ⟨F, hF, hne, rfl⟩
      obtain ⟨a, b, c, rfl⟩ := eqn F hF
      refine ⟨-c, b, -a, ?_, ?_⟩
      · by_contra! h
        obtain rfl : c = 0 := neg_eq_zero.1 h.1
        obtain rfl : b = 0 := h.2
        refine hne ?_
        have ha : a ≠ 0 := by
          rintro rfl
          have e : eqLine (0 : K) 0 0 = projFlat ⊤ := congrArg projFlat (by simp)
          have := (hasDim_projFlat.1 (e ▸ hF)).2
          rw [finrank_top, hW'] at this
          norm_num at this
        ext p
        induction p using Projectivization.ind with
        | h w hw =>
          obtain ⟨h, x, y⟩ := w
          change pt h x y hw ∈ _ ↔ pt h x y hw ∈ _
          rw [mem, pt_mem]
          simp [ha]
      · ext v
        rw [Set.mem_preimage, onePt, pt_mem]
        change _ ↔ -c * v.1 + b * v.2 = -a
        constructor <;> intro h <;> linear_combination h
    · rintro ⟨a, b, c, hab, rfl⟩
      refine ⟨eqLine (-c) b (-a), line _ _ _ ?_, fun h => ?_, ?_⟩
      · intro h
        simp only [Prod.mk_eq_zero, neg_eq_zero] at h
        rcases hab with h' | h'
        exacts [h' h.2.2, h' h.2.1]
      · have h1 := (mem 1 0 0 (by simp)).2 rfl
        have h2 := (mem 0 0 1 (by simp)).2 rfl
        rw [← h, pt_mem] at h1 h2
        simp at h1 h2
        rcases hab with h' | h'
        exacts [h' h1, h' h2]
      · ext v
        rw [Set.mem_preimage, onePt, pt_mem]
        change a * v.1 + b * v.2 = c ↔ _
        constructor <;> intro h <;> linear_combination h
  · obtain ⟨T, hT⟩ := carry (hU.trans hU'.symm)
    refine ⟨T, by rw [map_projFlat, hT], ?_⟩
    rintro _ ⟨S, rfl, _, hS⟩
    rw [map_projFlat]
    exact hasDim_projFlat.2 ⟨inferInstance, by rw [LinearEquiv.finrank_map_eq T S]; exact hS⟩

end Arche.Drills.Items.TwoRails
