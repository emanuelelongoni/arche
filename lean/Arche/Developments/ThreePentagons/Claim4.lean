import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.ThreePentagons.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.motions.solids.three-pentagons`, stated in the section
"The five exist".

The corners of the five solids have coordinates in the ring `ℤ[φ]`, up to one common factor. In this
ring equality and order can be decided with whole numbers. The finite statements are proved there by
computation and carried to the space `ℝ³` by the embedding `φ ↦ (1 + √5) / 2`.
-/

open scoped RealInnerProductSpace

/-! ### The numbers `a + b φ` -/

/-- The number `a + b φ` with whole `a` and `b`. -/
@[ext] structure Gold where
  /-- the whole part -/
  a : ℤ
  /-- the coefficient of `φ` -/
  b : ℤ
deriving DecidableEq

namespace Gold

instance : Add Gold := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Gold := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg Gold := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul Gold := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

/-- The real number `a + b φ`. -/
noncomputable def r (x : Gold) : ℝ := x.a + x.b * Real.goldenRatio

theorem r_add (x y : Gold) : (x + y).r = x.r + y.r := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * _ = _
  unfold r; push_cast; ring

theorem r_sub (x y : Gold) : (x - y).r = x.r - y.r := by
  change ((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * _ = _
  unfold r; push_cast; ring

theorem r_neg (x : Gold) : (-x).r = -x.r := by
  change ((-x.a : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * _ = _
  unfold r; push_cast; ring

theorem r_mul (x y : Gold) : (x * y).r = x.r * y.r := by
  change ((x.a * y.a + x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a + x.b * y.b : ℤ) : ℝ) * _ = _
  unfold r; push_cast
  linear_combination (-(x.b : ℝ) * y.b) * Real.goldenRatio_sq

theorem r_inj {x y : Gold} (h : x.r = y.r) : x = y := by
  unfold r at h
  have hb : x.b = y.b := by
    by_contra hne
    have h0 : ((y.b - x.b : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.2 (Ne.symm hne)
    apply Real.goldenRatio_irrational
    refine ⟨((x.a - y.a : ℤ) : ℚ) / ((y.b - x.b : ℤ) : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff h0]
    push_cast
    linear_combination h
  refine Gold.ext ?_ hb
  rw [hb] at h
  exact_mod_cast add_right_cancel h

theorem r_eq {x y : Gold} : x.r = y.r ↔ x = y := ⟨r_inj, fun h => h ▸ rfl⟩

/-- A test for `a + b φ > 0`. It uses `2 (a + b φ) = (2 a + b) + b √5` and only whole numbers. -/
def Pos (x : Gold) : Prop :=
  (0 < 2 * x.a + x.b ∧ 0 ≤ x.b) ∨ (0 ≤ 2 * x.a + x.b ∧ 0 < x.b) ∨
    (0 < 2 * x.a + x.b ∧ 5 * (x.b * x.b) < (2 * x.a + x.b) * (2 * x.a + x.b)) ∨
    (0 < x.b ∧ (2 * x.a + x.b) * (2 * x.a + x.b) < 5 * (x.b * x.b))

instance (x : Gold) : Decidable x.Pos := by unfold Pos; infer_instance

theorem Pos.r_pos {x : Gold} (h : x.Pos) : 0 < x.r := by
  have e : 2 * x.r = ((2 * x.a + x.b : ℤ) : ℝ) + (x.b : ℝ) * √5 := by
    unfold r Real.goldenRatio; push_cast; ring
  have s0 : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have s1 : √(5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have key : 0 < ((2 * x.a + x.b : ℤ) : ℝ) + (x.b : ℝ) * √5 := by
    unfold Pos at h
    generalize 2 * x.a + x.b = p at h
    generalize x.b = q at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (0 : ℝ) < p := by exact_mod_cast h1
      have h2' : (0 : ℝ) ≤ q := by exact_mod_cast h2
      positivity
    · have h1' : (0 : ℝ) ≤ p := by exact_mod_cast h1
      have h2' : (0 : ℝ) < q := by exact_mod_cast h2
      positivity
    · have h1' : (0 : ℝ) < p := by exact_mod_cast h1
      have h2' : 5 * ((q : ℝ) * q) < p * p := by exact_mod_cast h2
      have h3 : |(q : ℝ) * √5| < |(p : ℝ)| := by
        apply sq_lt_sq.1
        nlinarith
      rw [abs_of_pos h1'] at h3
      linarith [neg_abs_le ((q : ℝ) * √5)]
    · have h1' : (0 : ℝ) < q := by exact_mod_cast h1
      have h2' : (p : ℝ) * p < 5 * (q * q) := by exact_mod_cast h2
      have h3 : |(p : ℝ)| < |(q : ℝ) * √5| := by
        apply sq_lt_sq.1
        nlinarith
      rw [abs_of_pos (mul_pos h1' s0)] at h3
      linarith [neg_abs_le (p : ℝ)]
  linarith

end Gold

/-! ### Points with coordinates in `ℤ[φ]` -/

/-- The space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The point with the coordinates `x`, `y`, `z`. -/
noncomputable def pt (x y z : ℝ) : V := !₂[x, y, z]

/-- A point with three coordinates in `ℤ[φ]`. -/
@[ext] structure Z3 where
  /-- first coordinate -/
  x : Gold
  /-- second coordinate -/
  y : Gold
  /-- third coordinate -/
  z : Gold
deriving DecidableEq

namespace Z3

instance : Add Z3 := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance : Sub Z3 := ⟨fun u v => ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩
instance : Neg Z3 := ⟨fun u => ⟨-u.x, -u.y, -u.z⟩⟩

/-- A multiple of a point. -/
def smul (k : Gold) (u : Z3) : Z3 := ⟨k * u.x, k * u.y, k * u.z⟩

/-- The scalar product. -/
def dot (u v : Z3) : Gold := u.x * v.x + u.y * v.y + u.z * v.z

/-- The square of the distance. -/
def sqd (u v : Z3) : Gold := dot (u - v) (u - v)

/-- The vector product. -/
def cross (u v : Z3) : Z3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- The point of the space with these coordinates. -/
noncomputable def ι (u : Z3) : V := pt u.x.r u.y.r u.z.r

theorem ι_add (u v : Z3) : ι (u + v) = ι u + ι v := by
  ext i; fin_cases i <;> exact Gold.r_add _ _

theorem ι_sub (u v : Z3) : ι (u - v) = ι u - ι v := by
  ext i; fin_cases i <;> exact Gold.r_sub _ _

theorem ι_neg (u : Z3) : ι (-u) = -ι u := by
  ext i; fin_cases i <;> exact Gold.r_neg _

theorem ι_smul (k : Gold) (u : Z3) : ι (smul k u) = k.r • ι u := by
  ext i; fin_cases i <;> exact Gold.r_mul _ _

theorem ι_inj {u v : Z3} (h : ι u = ι v) : u = v := by
  have h0 := congrArg (fun p : V => p 0) h
  have h1 := congrArg (fun p : V => p 1) h
  have h2 := congrArg (fun p : V => p 2) h
  exact Z3.ext (Gold.r_inj h0) (Gold.r_inj h1) (Gold.r_inj h2)

end Z3

open Z3

/-- The scalar product in coordinates. -/
theorem inner_three (p q : V) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem dot_r (u v : Z3) : (dot u v).r = ⟪ι u, ι v⟫ := by
  rw [inner_three]
  simp only [dot, Gold.r_add, Gold.r_mul]
  rfl

theorem sqd_r (u v : Z3) : (sqd u v).r = dist (ι u) (ι v) ^ 2 := by
  rw [sqd, dot_r, real_inner_self_eq_norm_sq, ι_sub, dist_eq_norm]

/-- The point `c u`. The corners of a solid are such points with one common factor `c`. -/
noncomputable def κ (c : ℝ) (u : Z3) : V := c • ι u

/-- The set of the points `c u` for `u` in a list. -/
noncomputable def pts (c : ℝ) (L : List Z3) : Set V := κ c '' {u | u ∈ L}

theorem κ_inj {c : ℝ} (hc : 0 < c) : Function.Injective (κ c) := fun _ _ h =>
  ι_inj (smul_right_injective V hc.ne' h)

theorem κ_one (u : Z3) : κ 1 u = ι u := one_smul _ _

theorem mem_pts {c : ℝ} (hc : 0 < c) {L : List Z3} {u : Z3} : κ c u ∈ pts c L ↔ u ∈ L :=
  (κ_inj hc).mem_set_image

theorem ncard_pts {c : ℝ} (hc : 0 < c) {L : List Z3} (h : L.Nodup) :
    (pts c L).ncard = L.length := by
  rw [pts, Set.ncard_image_of_injective _ (κ_inj hc), ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h]

theorem dist_κ {c : ℝ} (hc : 0 < c) (u v : Z3) : dist (κ c u) (κ c v) = c * dist (ι u) (ι v) := by
  rw [κ, κ, dist_smul₀, Real.norm_of_nonneg hc.le]

/-- Distances are compared with the squares in `ℤ[φ]`. -/
theorem dist_eq_iff {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) {m : Gold} (hm : c ^ 2 * m.r = d ^ 2)
    (u v : Z3) : dist (κ c u) (κ c v) = d ↔ sqd u v = m := by
  rw [dist_κ hc, ← Gold.r_eq, sqd_r, ← sq_eq_sq₀ (by positivity) hd, ← hm, mul_pow]
  exact mul_right_inj' (by positivity)

theorem lt_dist_iff {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) {m : Gold} (hm : c ^ 2 * m.r = d ^ 2)
    {u v : Z3} (h : (sqd u v - m).Pos) : d < dist (κ c u) (κ c v) := by
  have h1 := h.r_pos
  rw [Gold.r_sub, sqd_r] at h1
  rw [dist_κ hc, ← sq_lt_sq₀ hd (by positivity), ← hm, mul_pow]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-! ### Faces -/

/-- `t` is the set of the corners of a face of the convex hull of `X`: a plane `⟪n, x⟫ = h` has all
points of `X` on one side or on it, `t` is the set of the points of `X` on the plane, and three of
them are not on a line. -/
def IsFace (X t : Set V) : Prop :=
  ∃ n : V, ∃ h : ℝ, n ≠ 0 ∧ (∀ x ∈ X, ⟪n, x⟫ ≤ h) ∧ t = {x ∈ X | ⟪n, x⟫ = h} ∧
    ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ¬ Collinear ℝ {a, b, c}

/-- The vector product in the space. -/
noncomputable def cr (u w : V) : V :=
  pt (u 1 * w 2 - u 2 * w 1) (u 2 * w 0 - u 0 * w 2) (u 0 * w 1 - u 1 * w 0)

theorem cross_ι (u w : Z3) : ι (cross u w) = cr (ι u) (ι w) := by
  ext i
  fin_cases i <;>
    exact (Gold.r_sub _ _).trans (congrArg₂ _ (Gold.r_mul _ _) (Gold.r_mul _ _))

theorem cr_smul (c : ℝ) (u w : V) : cr (c • u) (c • w) = c ^ 2 • cr u w := by
  ext i
  fin_cases i <;> simp [cr, pt] <;> ring

/-- A vector orthogonal to `u` and `w` is a multiple of `u × w`, in the form that is needed here. -/
theorem parallel {n u w : V} (hu : ⟪n, u⟫ = 0) (hw : ⟪n, w⟫ = 0) (y : V) :
    ⟪cr u w, cr u w⟫ * ⟪n, y⟫ = ⟪n, cr u w⟫ * ⟪cr u w, y⟫ := by
  rw [inner_three] at hu hw
  simp only [inner_three]
  have e0 : cr u w 0 = u 1 * w 2 - u 2 * w 1 := rfl
  have e1 : cr u w 1 = u 2 * w 0 - u 0 * w 2 := rfl
  have e2 : cr u w 2 = u 0 * w 1 - u 1 * w 0 := rfl
  rw [e0, e1, e2]
  linear_combination
    (((w 1 * (u 0 * w 1 - u 1 * w 0) - w 2 * (u 2 * w 0 - u 0 * w 2)) * y 0 +
      (w 2 * (u 1 * w 2 - u 2 * w 1) - w 0 * (u 0 * w 1 - u 1 * w 0)) * y 1 +
      (w 0 * (u 2 * w 0 - u 0 * w 2) - w 1 * (u 1 * w 2 - u 2 * w 1)) * y 2)) * hu -
    (((u 1 * (u 0 * w 1 - u 1 * w 0) - u 2 * (u 2 * w 0 - u 0 * w 2)) * y 0 +
      (u 2 * (u 1 * w 2 - u 2 * w 1) - u 0 * (u 0 * w 1 - u 1 * w 0)) * y 1 +
      (u 0 * (u 2 * w 0 - u 0 * w 2) - u 1 * (u 1 * w 2 - u 2 * w 1)) * y 2)) * hw

theorem collinear_iff_cr (a b c : V) : Collinear ℝ {a, b, c} ↔ cr (b - a) (c - a) = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).1 h
    obtain ⟨s, hs⟩ := hv b (by simp)
    obtain ⟨t, ht⟩ := hv c (by simp)
    have h1 : b - a = s • v := by rw [hs]; simp
    have h2 : c - a = t • v := by rw [ht]; simp
    rw [h1, h2]
    ext i
    fin_cases i <;> simp [cr, pt] <;> ring
  · intro h
    refine (collinear_iff_of_mem (p₀ := a) (by simp)).2 ?_
    by_cases hu : b - a = 0
    · refine ⟨c - a, ?_⟩
      have : b = a := sub_eq_zero.1 hu
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [this]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b - a, ?_⟩
      have h0 : (b - a) 1 * (c - a) 2 - (b - a) 2 * (c - a) 1 = 0 := congrArg (fun p : V => p 0) h
      have h1 : (b - a) 2 * (c - a) 0 - (b - a) 0 * (c - a) 2 = 0 := congrArg (fun p : V => p 1) h
      have h2 : (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 = 0 := congrArg (fun p : V => p 2) h
      have hn : ⟪b - a, b - a⟫ ≠ 0 := inner_self_ne_zero.2 hu
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨⟪b - a, p - a⟫ / ⟪b - a, b - a⟫, ?_⟩
        have e : p - a = (⟪b - a, p - a⟫ / ⟪b - a, b - a⟫) • (b - a) := by
          rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hn]
          generalize b - a = u at *
          generalize p - a = w at *
          ext i
          simp only [PiLp.smul_apply, smul_eq_mul, inner_three]
          fin_cases i
          · change _ * w 0 = _ * u 0
            linear_combination u 2 * h1 - u 1 * h2
          · change _ * w 1 = _ * u 1
            linear_combination u 0 * h2 - u 2 * h0
          · change _ * w 2 = _ * u 2
            linear_combination u 1 * h0 - u 0 * h1
        rw [← e]
        simp

/-- The corners in the list `L` on the plane with the normal `f.1` and the height `f.2`. -/
def on (L : List Z3) (f : Z3 × Gold) : List Z3 := L.filter fun x => dot f.1 x = f.2

/-- Each plane in the list `F` has all other corners strictly on one side, it contains three corners
that are not on a line, and there are corners outside it. -/
def Support (L : List Z3) (F : List (Z3 × Gold)) : Prop :=
  ∀ f ∈ F, (∀ x ∈ L, dot f.1 x = f.2 ∨ (f.2 - dot f.1 x).Pos) ∧
    (∃ x ∈ L, (f.2 - dot f.1 x).Pos) ∧
    ∃ a ∈ on L f, ∃ b ∈ on L f, ∃ c ∈ on L f, cross (b - a) (c - a) ≠ ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The list `F` of planes is the list of all faces of the solid with the corners `L`: besides
`Support`, a plane through three corners that are not on a line is in the list or has corners on both
sides; and no face is listed twice. -/
def Faces (L : List Z3) (F : List (Z3 × Gold)) : Prop :=
  Support L F ∧
  (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, cross (b - a) (c - a) = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ ∨
    ((∃ x ∈ L, (dot (cross (b - a) (c - a)) (x - a)).Pos) ∧
      ∃ x ∈ L, (dot (cross (b - a) (c - a)) (a - x)).Pos) ∨
    ∃ f ∈ F, dot f.1 a = f.2 ∧ dot f.1 b = f.2 ∧ dot f.1 c = f.2) ∧
  (F.map (on L)).Nodup

instance (L : List Z3) (F : List (Z3 × Gold)) : Decidable (Support L F) := by
  unfold Support; infer_instance

instance (L : List Z3) (F : List (Z3 × Gold)) : Decidable (Faces L F) := by
  unfold Faces; infer_instance

theorem ι_zero : ι ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ = 0 := by
  ext i; fin_cases i <;> simp [ι, pt, Gold.r]

theorem mem_on {L : List Z3} {f : Z3 × Gold} {x : Z3} : x ∈ on L f ↔ x ∈ L ∧ dot f.1 x = f.2 := by
  simp [on]

theorem inner_κ (c : ℝ) (n x : Z3) : ⟪ι n, κ c x⟫ = c * (dot n x).r := by
  rw [κ, real_inner_smul_right, dot_r]

theorem cr_κ (c : ℝ) (a b d : Z3) :
    cr (κ c b - κ c a) (κ c d - κ c a) = c ^ 2 • ι (cross (b - a) (d - a)) := by
  rw [cross_ι, ← cr_smul, ι_sub, ι_sub, smul_sub, smul_sub]; rfl

theorem face_of {c : ℝ} (hc : 0 < c) {L : List Z3} {F : List (Z3 × Gold)} (hF : Support L F)
    {f : Z3 × Gold} (hf : f ∈ F) : IsFace (pts c L) (pts c (on L f)) := by
  obtain ⟨h1, ⟨y, hy, hyp⟩, a, ha, b, hb, d, hd, hne⟩ := hF f hf
  refine ⟨ι f.1, c * f.2.r, ?_, ?_, ?_, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨d, hd, rfl⟩, ?_⟩
  · intro z
    have e1 := inner_κ c f.1 y
    have e2 := inner_κ c f.1 a
    rw [z, inner_zero_left] at e1 e2
    have := hyp.r_pos
    rw [Gold.r_sub, ← (mem_on.1 ha).2] at this
    nlinarith
  · rintro _ ⟨x, hx, rfl⟩
    rw [inner_κ]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rcases h1 x hx with e | e
    · rw [e]
    · have := e.r_pos
      rw [Gold.r_sub] at this
      linarith
  · ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, (mem_on.1 hx).1, rfl⟩, by rw [inner_κ, (mem_on.1 hx).2]⟩
    · rintro ⟨⟨x, hx, rfl⟩, e⟩
      rw [inner_κ, mul_right_inj' hc.ne', Gold.r_eq] at e
      exact ⟨x, mem_on.2 ⟨hx, e⟩, rfl⟩
  · rw [collinear_iff_cr, cr_κ, smul_eq_zero, not_or]
    refine ⟨by positivity, fun z => hne ?_⟩
    rw [← ι_zero] at z
    exact ι_inj z

section
variable {c : ℝ} (hc : 0 < c) {L : List Z3} {F : List (Z3 × Gold)} (hF : Faces L F)
include hc hF

theorem face_iff (t : Set V) : IsFace (pts c L) t ↔ ∃ f ∈ F, t = pts c (on L f) := by
  constructor
  · rintro ⟨n, h, hn, hle, rfl, _, ⟨⟨a, ha, rfl⟩, ha'⟩, _, ⟨⟨b, hb, rfl⟩, hb'⟩, _,
      ⟨⟨d, hd, rfl⟩, hd'⟩, hcol⟩
    rw [collinear_iff_cr] at hcol
    have hu : ⟪n, κ c b - κ c a⟫ = 0 := by rw [inner_sub_right, ha', hb', sub_self]
    have hw : ⟪n, κ c d - κ c a⟫ = 0 := by rw [inner_sub_right, ha', hd', sub_self]
    have par := parallel hu hw
    have mpos : 0 < ⟪cr (κ c b - κ c a) (κ c d - κ c a), cr (κ c b - κ c a) (κ c d - κ c a)⟫ :=
      real_inner_self_pos.2 hcol
    have hs (x : Z3) (hx : x ∈ L) : ⟪n, κ c x - κ c a⟫ ≤ 0 := by
      rw [inner_sub_right, ha']; linarith [hle _ ⟨x, hx, rfl⟩]
    have val (x y : Z3) : ⟪cr (κ c b - κ c a) (κ c d - κ c a), κ c x - κ c y⟫ =
        c ^ 3 * (dot (cross (b - a) (d - a)) (x - y)).r := by
      rw [cr_κ, dot_r, ι_sub, κ, κ, ← smul_sub, real_inner_smul_left, real_inner_smul_right]; ring
    rcases hF.2.1 a ha b hb d hd with h0 | ⟨⟨x, hx, hxp⟩, y, hy, hyp⟩ | ⟨f, hf, fa, fb, fd⟩
    · exact absurd (by rw [cr_κ, h0, ι_zero, smul_zero]) hcol
    · exfalso
      have h1 : 0 < ⟪cr (κ c b - κ c a) (κ c d - κ c a), κ c x - κ c a⟫ := by
        rw [val]; exact mul_pos (by positivity) hxp.r_pos
      have h2 : ⟪cr (κ c b - κ c a) (κ c d - κ c a), κ c y - κ c a⟫ < 0 := by
        rw [← neg_sub (κ c a) (κ c y), inner_neg_right, val]
        exact neg_neg_of_pos (mul_pos (by positivity) hyp.r_pos)
      have p1 := par (κ c x - κ c a)
      have p2 := par (κ c y - κ c a)
      have q1 := mul_nonpos_of_nonneg_of_nonpos mpos.le (hs x hx)
      have q2 := mul_nonpos_of_nonneg_of_nonpos mpos.le (hs y hy)
      rw [p1] at q1
      rw [p2] at q2
      have z : ⟪n, cr (κ c b - κ c a) (κ c d - κ c a)⟫ = 0 := by
        apply le_antisymm
        · by_contra hlt
          exact absurd q1 (not_le.2 (mul_pos (not_le.1 hlt) h1))
        · by_contra hlt
          exact absurd q2 (not_le.2 (mul_pos_of_neg_of_neg (not_le.1 hlt) h2))
      have p3 := par n
      rw [z, zero_mul] at p3
      exact hn (inner_self_eq_zero.1 ((mul_eq_zero.1 p3).resolve_left mpos.ne'))
    · refine ⟨f, hf, ?_⟩
      obtain ⟨-, ⟨y, hy, hyp⟩, -⟩ := hF.1 f hf
      have fu : ⟪ι f.1, κ c b - κ c a⟫ = 0 := by
        rw [inner_sub_right, inner_κ, inner_κ, fa, fb, sub_self]
      have fw : ⟪ι f.1, κ c d - κ c a⟫ = 0 := by
        rw [inner_sub_right, inner_κ, inner_κ, fa, fd, sub_self]
      have far := parallel fu fw
      set m := cr (κ c b - κ c a) (κ c d - κ c a) with hm
      have fy : ⟪ι f.1, κ c y - κ c a⟫ < 0 := by
        have := hyp.r_pos
        rw [Gold.r_sub] at this
        rw [inner_sub_right, inner_κ, inner_κ, fa, ← mul_sub]
        exact mul_neg_of_pos_of_neg hc (by linarith)
      have f0 : ⟪ι f.1, m⟫ ≠ 0 := by
        intro z
        have := far (κ c y - κ c a)
        rw [z, zero_mul] at this
        exact fy.ne ((mul_eq_zero.1 this).resolve_left mpos.ne')
      have n0 : ⟪n, m⟫ ≠ 0 := by
        intro z
        have p3 := par n
        rw [z, zero_mul] at p3
        exact hn (inner_self_eq_zero.1 ((mul_eq_zero.1 p3).resolve_left mpos.ne'))
      have both (x : V) : ⟪n, x⟫ = 0 ↔ ⟪ι f.1, x⟫ = 0 := by
        have p1 := par x
        have p2 := far x
        constructor
        · intro z
          rw [z, mul_zero] at p1
          rw [(mul_eq_zero.1 p1.symm).resolve_left n0, mul_zero] at p2
          exact (mul_eq_zero.1 p2).resolve_left mpos.ne'
        · intro z
          rw [z, mul_zero] at p2
          rw [(mul_eq_zero.1 p2.symm).resolve_left f0, mul_zero] at p1
          exact (mul_eq_zero.1 p1).resolve_left mpos.ne'
      have test (x : Z3) : ⟪n, κ c x⟫ = h ↔ dot f.1 x = f.2 := by
        have := both (κ c x - κ c a)
        rw [inner_sub_right, inner_sub_right, ha', sub_eq_zero, sub_eq_zero, inner_κ, inner_κ, fa,
          mul_right_inj' hc.ne', Gold.r_eq] at this
        exact this
      ext x
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
        exact ⟨x, mem_on.2 ⟨hx, (test x).1 hx'⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, (mem_on.1 hx).1, rfl⟩, (test x).2 (mem_on.1 hx).2⟩
  · rintro ⟨f, hf, rfl⟩
    exact face_of hc hF.1 hf

omit hF in
theorem on_inj {f g : Z3 × Gold} (h : pts c (on L f) = pts c (on L g)) : on L f = on L g := by
  have e : ∀ x, x ∈ on L f ↔ x ∈ on L g := fun x => by rw [← mem_pts hc, h, mem_pts hc]
  apply List.filter_congr
  intro x hx
  have := e x
  simp only [mem_on, hx, true_and] at this
  exact decide_eq_decide.2 this

omit hF in
theorem ncard_sub {F' : List (Z3 × Gold)} (hn : (F'.map (on L)).Nodup) :
    {t | ∃ f ∈ F', t = pts c (on L f)}.ncard = F'.length := by
  have e : {t | ∃ f ∈ F', t = pts c (on L f)} =
      (fun f => pts c (on L f)) '' (F'.toFinset : Set (Z3 × Gold)) := by
    ext t
    simp [eq_comm]
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.Nodup.of_map _ hn)]
  intro f hf g hg hfg
  exact List.inj_on_of_nodup_map hn (by simpa using hf) (by simpa using hg) (on_inj hc hfg)

/-- The number of the faces. -/
theorem ncard_faces : {t | IsFace (pts c L) t}.ncard = F.length := by
  simp only [face_iff hc hF]
  exact ncard_sub hc hF.2.2

/-- The number of the faces at a corner. -/
theorem ncard_faces_at {x : Z3} (hx : x ∈ L) :
    {t | IsFace (pts c L) t ∧ κ c x ∈ t}.ncard = (F.filter fun f => dot f.1 x = f.2).length := by
  rw [← ncard_sub hc (hF.2.2.sublist (List.filter_sublist.map _))]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, face_iff hc hF, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, h⟩
    exact ⟨f, ⟨hf, (mem_on.1 ((mem_pts hc).1 h)).2⟩, rfl⟩
  · rintro ⟨f, ⟨hf, h⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, (mem_pts hc).2 (mem_on.2 ⟨hx, h⟩)⟩

end

/-! ### The lists of corners -/

/-- The corners of the icosahedron. -/
def icoL : List Z3 :=
  [⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
    ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩⟩,
    ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩]

/-- Three times the centres of its triangles. -/
def dodL : List Z3 :=
  [⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩,
    ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨-1, -1⟩⟩,
    ⟨⟨1, 1⟩, ⟨-1, -1⟩, ⟨1, 1⟩⟩,
    ⟨⟨1, 1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩⟩,
    ⟨⟨-1, -1⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩,
    ⟨⟨-1, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩⟩,
    ⟨⟨-1, -1⟩, ⟨-1, -1⟩, ⟨1, 1⟩⟩,
    ⟨⟨-1, -1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩⟩,
    ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 2⟩⟩,
    ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, -2⟩⟩,
    ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 2⟩⟩,
    ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, -2⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨-1, -2⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 2⟩, ⟨0, -1⟩⟩,
    ⟨⟨0, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩⟩,
    ⟨⟨1, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, -2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨1, 2⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, -2⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩]

/-- The corners of the cube. -/
def cubeL : List Z3 :=
  [⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩]

/-- The corners of the tetrahedron. -/
def tetraL : List Z3 :=
  [⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩]

/-- The corners of the octahedron. -/
def octaL : List Z3 :=
  [⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩]

/-- The planes of the faces of the icosahedron. -/
def icoF : List (Z3 × Gold) := dodL.map fun n => (n, ⟨2, 3⟩)

/-- The planes of the faces of the dodecahedron. -/
def dodF : List (Z3 × Gold) := icoL.map fun n => (n, ⟨2, 3⟩)

/-- The planes of the faces of the cube. -/
def cubeF : List (Z3 × Gold) := octaL.map fun n => (n, ⟨1, 0⟩)

/-- The planes of the faces of the tetrahedron. -/
def tetraF : List (Z3 × Gold) := tetraL.map fun n => (-n, ⟨1, 0⟩)

/-- The planes of the faces of the octahedron. -/
def octaF : List (Z3 × Gold) := cubeL.map fun n => (n, ⟨1, 0⟩)

theorem icoFaces : Faces icoL icoF := by decide +kernel
theorem cubeFaces : Faces cubeL cubeF := by decide +kernel
theorem tetraFaces : Faces tetraL tetraF := by decide +kernel
theorem octaFaces : Faces octaL octaF := by decide +kernel
theorem dodSupport : Support dodL dodF := by decide +kernel
theorem dodNodup : (dodF.map (on dodL)).Nodup := by decide +kernel

/-- The planes in `F` are the planes of the triangles with the corners in `L` and the square `m` of
the sides. -/
def Tri (L : List Z3) (F : List (Z3 × Gold)) (m : Gold) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, sqd a b = m → ∀ c ∈ L, sqd b c = m → sqd a c = m →
    ∃ f ∈ F, ∀ x ∈ L, dot f.1 x = f.2 ↔ x = a ∨ x = b ∨ x = c) ∧
  ∀ f ∈ F, ∃ a ∈ on L f, ∃ b ∈ on L f, ∃ c ∈ on L f, sqd a b = m ∧ sqd b c = m ∧ sqd a c = m ∧
    ∀ x ∈ L, dot f.1 x = f.2 ↔ x = a ∨ x = b ∨ x = c

instance (L : List Z3) (F : List (Z3 × Gold)) (m : Gold) : Decidable (Tri L F m) := by
  unfold Tri; infer_instance

theorem icoTri : Tri icoL icoF ⟨4, 0⟩ := by decide +kernel
theorem tetraTri : Tri tetraL tetraF ⟨8, 0⟩ := by decide +kernel
theorem octaTri : Tri octaL octaF ⟨2, 0⟩ := by decide +kernel

/-- The neighbour of `cur` around `p` that is not `prev`. -/
def next (p prev cur : Z3) : Z3 :=
  (icoL.filter fun q => sqd p q = ⟨4, 0⟩ ∧ sqd cur q = ⟨4, 0⟩ ∧ q ≠ prev).headD p

/-- The five neighbours of the corner `p` of the icosahedron, in the order of the ring. -/
def ring5 (p : Z3) : Fin 5 → Z3 :=
  let a := (icoL.filter fun q => sqd p q = ⟨4, 0⟩).headD p
  let b := next p p a
  let c := next p a b
  let d := next p b c
  ![a, b, c, d, next p c d]

/-- Three times the centre of the triangle with the corners `p` and the neighbours `i`, `i + 1`. -/
def sum5 (p : Z3) (i : Fin 5) : Z3 := p + ring5 p i + ring5 p (i + 1)

theorem ringFacts : ∀ p ∈ icoL,
    (∀ i, ring5 p i ∈ icoL ∧ sqd p (ring5 p i) = ⟨4, 0⟩ ∧
      sqd (ring5 p i) (ring5 p (i + 1)) = ⟨4, 0⟩ ∧ sqd (ring5 p i) (ring5 p (i + 2)) = ⟨4, 4⟩) ∧
    (∀ q ∈ icoL, q = p ∨ (∃ i, q = ring5 p i) ∨ (sqd p q - ⟨4, 0⟩).Pos) ∧
    (icoL.filter fun q => (sqd p q - ⟨4, 0⟩).Pos).length = 6 := by decide +kernel

theorem sumFacts : ∀ p ∈ icoL,
    (∀ i, sum5 p i ∈ dodL ∧ dot p (sum5 p i) = ⟨2, 3⟩ ∧
      sqd (sum5 p i) (sum5 p (i + 1)) = ⟨4, 4⟩ ∧ sqd (sum5 p i) (sum5 p (i + 2)) = ⟨8, 12⟩) ∧
    (∀ b ∈ icoL, sqd p b = ⟨4, 0⟩ → ∀ c ∈ icoL, sqd p c = ⟨4, 0⟩ → sqd b c = ⟨4, 0⟩ →
      ∃ i, p + b + c = sum5 p i) ∧
    ∀ d ∈ dodL, (∃ i, d = sum5 p i) ∨ (⟨2, 3⟩ - dot p d).Pos := by decide +kernel

theorem dodSums : ∀ d ∈ dodL, ∃ p ∈ icoL, ∃ i, d = sum5 p i := by decide +kernel

/-- A cyclic exchange of the coordinates followed by changes of sign. -/
def mvZ (a b c : Bool) (k : Fin 3) (p : Z3) : Z3 :=
  let q : Z3 := (![p, ⟨p.y, p.z, p.x⟩, ⟨p.z, p.x, p.y⟩] : Fin 3 → Z3) k
  ⟨if a then q.x else -q.x, if b then q.y else -q.y, if c then q.z else -q.z⟩

theorem mvZ_mem : ∀ p ∈ icoL, ∀ a b c k, mvZ a b c k p ∈ icoL := by decide +kernel
theorem mvZ_onto : ∀ p ∈ icoL, ∀ q ∈ icoL, ∃ a b c k, q = mvZ a b c k p := by decide +kernel

theorem squareFacts : ∀ f ∈ cubeF, ∃ a ∈ on cubeL f, ∃ b ∈ on cubeL f, ∃ c ∈ on cubeL f,
    ∃ d ∈ on cubeL f, (∀ x ∈ cubeL, dot f.1 x = f.2 ↔ x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      sqd a b = ⟨4, 0⟩ ∧ sqd b c = ⟨4, 0⟩ ∧ sqd c d = ⟨4, 0⟩ ∧ sqd d a = ⟨4, 0⟩ ∧
      sqd a c = ⟨8, 0⟩ ∧ sqd b d = ⟨8, 0⟩ ∧ a + b + c + d = smul ⟨4, 0⟩ f.1 := by decide +kernel

theorem tetraFacts : (∀ x ∈ tetraL, x ∈ cubeL ∧ ∀ y ∈ tetraL, x = y ∨ sqd x y = ⟨8, 0⟩ ∧
      ∃ f ∈ cubeF, dot f.1 x = f.2 ∧ dot f.1 y = f.2) ∧
    ∀ f ∈ cubeF, ∃ x ∈ tetraL, ∃ y ∈ tetraL, x ≠ y ∧
      ∀ z ∈ tetraL, dot f.1 z = f.2 ↔ z = x ∨ z = y := by decide +kernel

theorem atCorner : (∀ x ∈ icoL, (icoF.filter fun f => dot f.1 x = f.2).length = 5) ∧
    (∀ x ∈ dodL, (dodF.filter fun f => dot f.1 x = f.2).length = 3) ∧
    (∀ x ∈ cubeL, (cubeF.filter fun f => dot f.1 x = f.2).length = 3) ∧
    (∀ x ∈ tetraL, (tetraF.filter fun f => dot f.1 x = f.2).length = 3) ∧
    ∀ x ∈ octaL, (octaF.filter fun f => dot f.1 x = f.2).length = 4 := by decide +kernel

theorem nodups : icoL.Nodup ∧ dodL.Nodup ∧ cubeL.Nodup ∧ tetraL.Nodup ∧ octaL.Nodup := by
  decide +kernel

/-! ### The solids in the space -/

/-- The twelve points `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)`. -/
def ico : Set V :=
  {p | ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    (p = pt 0 s (t * Real.goldenRatio) ∨ p = pt s (t * Real.goldenRatio) 0 ∨
      p = pt (t * Real.goldenRatio) 0 s)}

/-- The points `(±1, ±1, ±1)`. -/
def cube : Set V := {p | ∀ i, p i = 1 ∨ p i = -1}

/-- The corners of the cube with the product `1`. -/
def tetra : Set V := {p ∈ cube | p 0 * p 1 * p 2 = 1}

/-- The points `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`. -/
def octa : Set V := {p | ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (p = pt s 0 0 ∨ p = pt 0 s 0 ∨ p = pt 0 0 s)}

/-- The triangles with corners in `X` and all three sides of the length `d`. -/
def triangles (X : Set V) (d : ℝ) : Set (Set V) :=
  {t | ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = d ∧ dist b c = d ∧ dist a c = d ∧ t = {a, b, c}}

/-- The centre of a triangle. -/
noncomputable def centre (a b c : V) : V := (1 / 3 : ℝ) • (a + b + c)

/-- The centres of the triangles of the icosahedron: the corners of the dodecahedron. -/
def dod : Set V :=
  {d | ∃ a ∈ ico, ∃ b ∈ ico, ∃ c ∈ ico, dist a b = 2 ∧ dist b c = 2 ∧ dist a c = 2 ∧
    d = centre a b c}

/-- The centres of the triangles around the corner `p` of the icosahedron. -/
def pent (p : V) : Set V :=
  {d | ∃ b ∈ ico, ∃ c ∈ ico, dist p b = 2 ∧ dist b c = 2 ∧ dist p c = 2 ∧ d = centre p b c}

/-- `t` consists of the corners of a square with the sides `2` and the diagonals `√8`, and `m` is its
centre. -/
def IsSquare (t : Set V) (m : V) : Prop :=
  ∃ a b c d : V, t = {a, b, c, d} ∧ dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d a = 2 ∧
    dist a c = √8 ∧ dist b d = √8 ∧ m = (1 / 4 : ℝ) • (a + b + c + d)

/-- The cyclic exchange of the coordinates by `k` places, followed by the multiplication of the
coordinates by `s 0`, `s 1`, `s 2`. -/
noncomputable def mv (s : Fin 3 → ℝ) (k : Fin 3) (p : V) : V :=
  pt (s 0 * p (0 + k)) (s 1 * p (1 + k)) (s 2 * p (2 + k))

theorem pts_cons (c : ℝ) (u : Z3) (L : List Z3) : pts c (u :: L) = insert (κ c u) (pts c L) := by
  ext x; simp [pts, eq_comm]

theorem pts_nil (c : ℝ) : pts c [] = ∅ := by simp [pts]

theorem ico_eq : ico = pts 1 icoL := by
  have e : pts 1 icoL = {pt 0 1 Real.goldenRatio, pt 0 1 (-Real.goldenRatio),
      pt 0 (-1) Real.goldenRatio, pt 0 (-1) (-Real.goldenRatio),
      pt 1 Real.goldenRatio 0, pt 1 (-Real.goldenRatio) 0,
      pt (-1) Real.goldenRatio 0, pt (-1) (-Real.goldenRatio) 0,
      pt Real.goldenRatio 0 1, pt (-Real.goldenRatio) 0 1,
      pt Real.goldenRatio 0 (-1), pt (-Real.goldenRatio) 0 (-1)} := by
    simp [icoL, pts_cons, pts_nil, κ_one, ι, Gold.r]
  rw [e]
  ext p
  constructor
  · rintro ⟨s, t, rfl | rfl, rfl | rfl, rfl | rfl | rfl⟩ <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h | h | h | h | h | h | h | h | h)
    · exact ⟨1, 1, by simp [h]⟩
    · exact ⟨1, -1, by simp [h]⟩
    · exact ⟨-1, 1, by simp [h]⟩
    · exact ⟨-1, -1, by simp [h]⟩
    · exact ⟨1, 1, by simp [h]⟩
    · exact ⟨1, -1, by simp [h]⟩
    · exact ⟨-1, 1, by simp [h]⟩
    · exact ⟨-1, -1, by simp [h]⟩
    · exact ⟨1, 1, by simp [h]⟩
    · exact ⟨1, -1, by simp [h]⟩
    · exact ⟨-1, 1, by simp [h]⟩
    · exact ⟨-1, -1, by simp [h]⟩

theorem eq_pt (p : V) : p = pt (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> rfl

theorem cube_eq : cube = pts 1 cubeL := by
  have e : pts 1 cubeL = {pt 1 1 1, pt 1 1 (-1), pt 1 (-1) 1, pt 1 (-1) (-1),
      pt (-1) 1 1, pt (-1) 1 (-1), pt (-1) (-1) 1, pt (-1) (-1) (-1)} := by
    simp [cubeL, pts_cons, pts_nil, κ_one, ι, Gold.r]
  rw [e]
  ext p
  constructor
  · intro h
    rw [eq_pt p]
    rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
      simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> intro i <;> fin_cases i <;> simp [pt]

theorem tetra_eq : tetra = pts 1 tetraL := by
  have e : pts 1 tetraL = {pt 1 1 1, pt 1 (-1) (-1), pt (-1) 1 (-1), pt (-1) (-1) 1} := by
    simp [tetraL, pts_cons, pts_nil, κ_one, ι, Gold.r]
  rw [e]
  ext p
  constructor
  · rintro ⟨h, hp⟩
    rw [eq_pt p]
    rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
      rw [h0, h1, h2] at hp <;> norm_num at hp <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨fun i => ?_, by simp [pt]⟩ <;> fin_cases i <;>
      simp [pt]

theorem octa_eq : octa = pts 1 octaL := by
  have e : pts 1 octaL = {pt 1 0 0, pt (-1) 0 0, pt 0 1 0, pt 0 (-1) 0, pt 0 0 1, pt 0 0 (-1)} := by
    simp [octaL, pts_cons, pts_nil, κ_one, ι, Gold.r]
  rw [e]
  ext p
  constructor
  · rintro ⟨s, rfl | rfl, rfl | rfl | rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

/-! ### Distances -/

theorem four_r : (⟨4, 0⟩ : Gold).r = 2 ^ 2 := by norm_num [Gold.r]
theorem eight_r : (⟨8, 0⟩ : Gold).r = √8 ^ 2 := by norm_num [Gold.r]
theorem two_r : (⟨2, 0⟩ : Gold).r = √2 ^ 2 := by norm_num [Gold.r]
theorem diag_r : (⟨4, 4⟩ : Gold).r = (2 * Real.goldenRatio) ^ 2 := by
  norm_num [Gold.r]; linear_combination (-4) * Real.goldenRatio_sq
theorem diag'_r : (⟨8, 12⟩ : Gold).r = (2 * Real.goldenRatio ^ 2) ^ 2 := by
  simp only [Gold.r]
  push_cast
  linear_combination (-4) * (Real.goldenRatio ^ 2 + Real.goldenRatio + 2) * Real.goldenRatio_sq

/-- Distances of points with the factor `1`. -/
theorem dist_one {d : ℝ} (hd : 0 ≤ d) {m : Gold} (hm : m.r = d ^ 2) (u v : Z3) :
    dist (κ 1 u) (κ 1 v) = d ↔ sqd u v = m :=
  dist_eq_iff one_pos hd (by rw [hm]; ring) u v

theorem d2 (u v : Z3) : dist (κ 1 u) (κ 1 v) = 2 ↔ sqd u v = ⟨4, 0⟩ :=
  dist_one (by norm_num) four_r u v

theorem d8 (u v : Z3) : dist (κ 1 u) (κ 1 v) = √8 ↔ sqd u v = ⟨8, 0⟩ :=
  dist_one (by positivity) eight_r u v

theorem pts_on {c : ℝ} (hc : 0 < c) {L : List Z3} {f : Z3 × Gold} {P : Z3 → Prop} {S : Set V}
    (h : ∀ x ∈ L, dot f.1 x = f.2 ↔ P x) (hS : ∀ y, y ∈ S ↔ ∃ x ∈ L, P x ∧ y = κ c x) :
    pts c (on L f) = S := by
  ext y
  rw [hS]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := mem_on.1 hx
    exact ⟨x, this.1, (h x this.1).1 this.2, rfl⟩
  · rintro ⟨x, hx, hP, rfl⟩
    exact (mem_pts hc).2 (mem_on.2 ⟨hx, (h x hx).2 hP⟩)

theorem pts_on_three {c : ℝ} (hc : 0 < c) {L : List Z3} {f : Z3 × Gold} {a b d : Z3} (ha : a ∈ L)
    (hb : b ∈ L) (hd : d ∈ L) (h : ∀ x ∈ L, dot f.1 x = f.2 ↔ x = a ∨ x = b ∨ x = d) :
    pts c (on L f) = {κ c a, κ c b, κ c d} := by
  refine pts_on hc h fun y => ?_
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, ha, by simp⟩
    · exact ⟨b, hb, by simp⟩
    · exact ⟨d, hd, by simp⟩
  · rintro ⟨x, -, rfl | rfl | rfl, rfl⟩ <;> simp

/-- The triangles with equal sides are the faces. -/
theorem triangles_eq {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) {L : List Z3} {F : List (Z3 × Gold)}
    {m : Gold} (hF : Faces L F) (hT : Tri L F m) (hm : c ^ 2 * m.r = d ^ 2) :
    triangles (pts c L) d = {t | IsFace (pts c L) t} := by
  ext t
  change _ ↔ IsFace _ _
  rw [face_iff hc hF]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, h1, h2, h3, rfl⟩
    rw [dist_eq_iff hc hd hm] at h1 h2 h3
    obtain ⟨f, hf, h⟩ := hT.1 x hx y hy h1 z hz h2 h3
    exact ⟨f, hf, (pts_on_three hc hx hy hz h).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h⟩ := hT.2 f hf
    have hx := (mem_on.1 hx).1
    have hy := (mem_on.1 hy).1
    have hz := (mem_on.1 hz).1
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, ?_, ?_, ?_,
      pts_on_three hc hx hy hz h⟩ <;> rw [dist_eq_iff hc hd hm] <;> assumption

/-- A plane of a face has all other points strictly on one side. -/
theorem IsFace.side {X t : Set V} (h : IsFace X t) :
    t ⊆ X ∧ ∃ n : V, ∃ k : ℝ, (∀ x ∈ t, ⟪n, x⟫ = k) ∧ ∀ x ∈ X \ t, ⟪n, x⟫ < k := by
  obtain ⟨n, k, -, h1, rfl, -⟩ := h
  exact ⟨fun x hx => hx.1, n, k, fun x hx => hx.2, fun x hx =>
    lt_of_le_of_ne (h1 x hx.1) fun e => hx.2 ⟨hx.1, e⟩⟩

theorem triangle_ncard {X t : Set V} {d : ℝ} (hd : 0 < d) (h : t ∈ triangles X d) :
    t.ncard = 3 := by
  obtain ⟨a, -, b, -, c, -, h1, h2, h3, rfl⟩ := h
  have ne {x y : V} (h : dist x y = d) : x ≠ y := by
    rintro rfl; rw [dist_self] at h; exact hd.ne h
  rw [Set.ncard_eq_three]
  exact ⟨a, b, c, ne h1, ne h3, ne h2, rfl⟩

/-- Five points in a ring with equal sides and equal diagonals are different. -/
theorem ring_inj {f : Fin 5 → V} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : ∀ i, dist (f i) (f (i + 1)) = s) (h2 : ∀ i, dist (f i) (f (i + 2)) = t) :
    Function.Injective f := by
  intro i j h
  have cs : ∀ i j : Fin 5, i = j ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by decide
  rcases cs i j with e | rfl | rfl | rfl | rfl
  · exact e
  · have := h1 i; rw [h, dist_self] at this; exact absurd this hs.ne
  · have := h2 i; rw [h, dist_self] at this; exact absurd this ht.ne
  · have := h1 j; rw [h, dist_self] at this; exact absurd this hs.ne
  · have := h2 j; rw [h, dist_self] at this; exact absurd this ht.ne

/-! ### Around a corner of the icosahedron -/

theorem centre_κ (a b c : Z3) : centre (κ 1 a) (κ 1 b) (κ 1 c) = κ (1 / 3) (a + b + c) := by
  rw [centre, κ_one, κ_one, κ_one, κ, ι_add, ι_add]

theorem third : (0 : ℝ) < 1 / 3 := by norm_num

theorem pent_eq {p : Z3} (hp : p ∈ icoL) :
    pent (κ 1 p) = Set.range fun i => κ (1 / 3) (sum5 p i) := by
  obtain ⟨r1, -, -⟩ := ringFacts p hp
  obtain ⟨-, s2, -⟩ := sumFacts p hp
  ext d
  constructor
  · rintro ⟨b, hb, c, hc, h1, h2, h3, rfl⟩
    rw [ico_eq] at hb hc
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨c, hc, rfl⟩ := hc
    rw [d2] at h1 h2 h3
    obtain ⟨i, hi⟩ := s2 b hb h1 c hc h3 h2
    exact ⟨i, by rw [centre_κ, hi]⟩
  · rintro ⟨i, rfl⟩
    rw [pent, ico_eq]
    exact ⟨_, ⟨_, (r1 i).1, rfl⟩, _, ⟨_, (r1 (i + 1)).1, rfl⟩, (d2 _ _).2 (r1 i).2.1,
      (d2 _ _).2 (r1 i).2.2.1, (d2 _ _).2 (r1 (i + 1)).2.1, (centre_κ _ _ _).symm⟩

theorem dod_eq : dod = pts (1 / 3) dodL := by
  have e : dod = ⋃ p ∈ ico, pent p := by
    ext d
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, h⟩
      exact ⟨a, ha, b, hb, c, hc, h⟩
    · rintro ⟨a, ha, b, hb, c, hc, h⟩
      exact ⟨a, ha, b, hb, c, hc, h⟩
  rw [e]
  ext d
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp, hd⟩
    rw [ico_eq] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    rw [pent_eq hp] at hd
    obtain ⟨i, rfl⟩ := hd
    exact ⟨_, ((sumFacts p hp).1 i).1, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨p, hp, i, rfl⟩ := dodSums d hd
    refine ⟨κ 1 p, ico_eq ▸ ⟨p, hp, rfl⟩, ?_⟩
    rw [pent_eq hp]
    exact ⟨i, rfl⟩

/-- The pentagon around a corner is a face of the dodecahedron. -/
theorem pent_on {p : Z3} (hp : p ∈ icoL) :
    pent (κ 1 p) = pts (1 / 3) (on dodL (p, ⟨2, 3⟩)) := by
  obtain ⟨s1, -, s3⟩ := sumFacts p hp
  rw [pent_eq hp]
  symm
  refine pts_on (P := fun x => ∃ i, x = sum5 p i) third (fun x hx => ?_) fun y => ?_
  · constructor
    · intro h
      refine (s3 x hx).resolve_right fun h' => ?_
      have := h'.r_pos
      rw [Gold.r_sub] at this
      rw [show dot p x = ⟨2, 3⟩ from h, sub_self] at this
      exact lt_irrefl _ this
    · rintro ⟨i, rfl⟩
      exact (s1 i).2.1
  · constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (s1 i).1, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨x, -, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩

theorem pent_image : pent '' ico = {t | ∃ f ∈ dodF, t = pts (1 / 3) (on dodL f)} := by
  ext t
  rw [ico_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(p, ⟨2, 3⟩), List.mem_map.2 ⟨p, hp, rfl⟩, pent_on hp⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    exact ⟨_, ⟨p, hp, rfl⟩, pent_on hp⟩

theorem pent_count : (pent '' ico).ncard = 12 ∧ ∀ d ∈ dod, {P ∈ pent '' ico | d ∈ P}.ncard = 3 := by
  rw [pent_image, dod_eq]
  refine ⟨ncard_sub third dodNodup, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← atCorner.2.1 x hx, ← ncard_sub third (dodNodup.sublist (List.filter_sublist.map _))]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, h⟩
    exact ⟨f, ⟨hf, (mem_on.1 ((mem_pts third).1 h)).2⟩, rfl⟩
  · rintro ⟨f, ⟨hf, h⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, (mem_pts third).2 (mem_on.2 ⟨hx, h⟩)⟩

/-- The ring of the neighbours of `p`: `n 0, ..., n 4` are the points of `ico` at the distance `2`
from `p`, each has the distance `2` from the next and `2 φ` from the next but one. The centres of the
triangles `p, n i, n (i + 1)` are the centres of the triangles around `p`; they have the sides
`2 φ / 3` and the diagonals `2 φ² / 3`, they lie in a plane orthogonal to `p`, and all other centres
are strictly on one side of it. -/
def Around (p : V) (n : Fin 5 → V) : Prop :=
  Function.Injective n ∧ Set.range n = {q ∈ ico | dist p q = 2} ∧
  (∀ i, dist (n i) (n (i + 1)) = 2 ∧ dist (n i) (n (i + 2)) = 2 * Real.goldenRatio) ∧
  Function.Injective (fun i => centre p (n i) (n (i + 1))) ∧
  Set.range (fun i => centre p (n i) (n (i + 1))) = pent p ∧
  (∀ i, dist (centre p (n i) (n (i + 1))) (centre p (n (i + 1)) (n (i + 1 + 1))) =
      2 * Real.goldenRatio / 3 ∧
    dist (centre p (n i) (n (i + 1))) (centre p (n (i + 2)) (n (i + 2 + 1))) =
      2 * Real.goldenRatio ^ 2 / 3) ∧
  ∃ h : ℝ, (∀ d ∈ pent p, ⟪p, d⟫ = h) ∧ ∀ d ∈ dod \ pent p, ⟪p, d⟫ < h

theorem inner_one (c : ℝ) (n x : Z3) : ⟪κ 1 n, κ c x⟫ = c * (dot n x).r := by
  rw [κ_one, inner_κ]

theorem around {p : Z3} (hp : p ∈ icoL) : Around (κ 1 p) fun i => κ 1 (ring5 p i) := by
  have hφ := Real.goldenRatio_pos
  obtain ⟨r1, r2, -⟩ := ringFacts p hp
  obtain ⟨s1, -, s3⟩ := sumFacts p hp
  have hc (i : Fin 5) : centre (κ 1 p) (κ 1 (ring5 p i)) (κ 1 (ring5 p (i + 1))) =
      κ (1 / 3) (sum5 p i) := centre_κ _ _ _
  have a1 (i : Fin 5) : dist (κ 1 (ring5 p i)) (κ 1 (ring5 p (i + 1))) = 2 :=
    (d2 _ _).2 (r1 i).2.2.1
  have a2 (i : Fin 5) : dist (κ 1 (ring5 p i)) (κ 1 (ring5 p (i + 2))) = 2 * Real.goldenRatio :=
    (dist_one (by positivity) diag_r _ _).2 (r1 i).2.2.2
  have b1 (i : Fin 5) : dist (κ (1 / 3) (sum5 p i)) (κ (1 / 3) (sum5 p (i + 1))) =
      2 * Real.goldenRatio / 3 :=
    (dist_eq_iff third (by positivity) (by rw [diag_r]; ring) _ _).2 (s1 i).2.2.1
  have b2 (i : Fin 5) : dist (κ (1 / 3) (sum5 p i)) (κ (1 / 3) (sum5 p (i + 2))) =
      2 * Real.goldenRatio ^ 2 / 3 :=
    (dist_eq_iff third (by positivity) (by rw [diag'_r]; ring) _ _).2 (s1 i).2.2.2
  refine ⟨ring_inj two_pos (by positivity) a1 a2, ?_, fun i => ⟨a1 i, a2 i⟩, ?_, ?_, ?_, ?_⟩
  · rw [ico_eq]
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨_, (r1 i).1, rfl⟩, (d2 _ _).2 (r1 i).2.1⟩
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      rw [d2] at h
      rcases r2 q hq with rfl | ⟨i, rfl⟩ | h'
      · have := congrArg Gold.r h
        rw [sqd_r, dist_self, four_r] at this
        norm_num at this
      · exact ⟨i, rfl⟩
      · have := h'.r_pos
        rw [Gold.r_sub, h, sub_self] at this
        exact absurd this (lt_irrefl _)
  · simp only [hc]
    exact ring_inj (by positivity) (by positivity) b1 b2
  · simp only [hc]
    exact (pent_eq hp).symm
  · intro i
    simp only [hc]
    exact ⟨b1 i, b2 i⟩
  · refine ⟨1 / 3 * (⟨2, 3⟩ : Gold).r, ?_, ?_⟩
    · rw [pent_eq hp]
      rintro _ ⟨i, rfl⟩
      rw [inner_one, (s1 i).2.1]
    · rw [pent_eq hp, dod_eq]
      rintro _ ⟨⟨d, hd, rfl⟩, h⟩
      rw [inner_one]
      rcases s3 d hd with ⟨i, rfl⟩ | h'
      · exact absurd ⟨i, rfl⟩ h
      · have := h'.r_pos
        rw [Gold.r_sub] at this
        linarith

theorem others {p : Z3} (hp : p ∈ icoL) : {q ∈ ico | 2 < dist (κ 1 p) q}.ncard = 6 ∧
    ∀ q ∈ ico, q = κ 1 p ∨ dist (κ 1 p) q = 2 ∨ 2 < dist (κ 1 p) q := by
  obtain ⟨r1, r2, r3⟩ := ringFacts p hp
  have far (q : Z3) (h : (sqd p q - ⟨4, 0⟩).Pos) : 2 < dist (κ 1 p) (κ 1 q) :=
    lt_dist_iff one_pos two_pos.le (by rw [four_r]; ring) h
  have tri : ∀ q ∈ icoL, κ 1 q = κ 1 p ∨ dist (κ 1 p) (κ 1 q) = 2 ∨ (sqd p q - ⟨4, 0⟩).Pos := by
    intro q hq
    rcases r2 q hq with rfl | ⟨i, rfl⟩ | h
    · exact .inl rfl
    · exact .inr (.inl ((d2 _ _).2 (r1 i).2.1))
    · exact .inr (.inr h)
  constructor
  · rw [← r3, ← ncard_pts one_pos (nodups.1.filter _), ico_eq]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      refine ⟨q, List.mem_filter.2 ⟨hq, decide_eq_true ?_⟩, rfl⟩
      rcases tri q hq with e | e | e
      · rw [e, dist_self] at h; norm_num at h
      · rw [e] at h; exact absurd h (lt_irrefl _)
      · exact e
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
      exact ⟨⟨q, h1, rfl⟩, far q (of_decide_eq_true h2)⟩
  · rw [ico_eq]
    rintro _ ⟨q, hq, rfl⟩
    exact (tri q hq).imp_right (Or.imp_right (far q))

/-! ### The symmetry of the twelve points -/

theorem mv_κ (a b c : Bool) (k : Fin 3) (p : Z3) :
    κ 1 (mvZ a b c k p) = mv ![if a then 1 else -1, if b then 1 else -1, if c then 1 else -1] k
      (κ 1 p) := by
  rw [κ_one, κ_one]
  fin_cases k <;> cases a <;> cases b <;> cases c <;>
    simp [mvZ, mv, ι, pt, Gold.r_neg]

theorem sign_vec {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) : ∃ a b c : Bool,
    s = ![if a then 1 else -1, if b then 1 else -1, if c then 1 else -1] := by
  have key (i : Fin 3) : ∃ a : Bool, s i = if a then 1 else -1 := by
    rcases hs i with h | h
    · exact ⟨true, by simp [h]⟩
    · exact ⟨false, by simp [h]⟩
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  obtain ⟨c, hc⟩ := key 2
  refine ⟨a, b, c, ?_⟩
  ext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem mv_dist {s : Fin 3 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (k : Fin 3) (p q : V) :
    dist (mv s k p) (mv s k q) = dist p q := by
  have sq (i : Fin 3) (x y : ℝ) : (s i * x - s i * y) ^ 2 = (x - y) ^ 2 := by
    rcases hs i with h | h <;> rw [h] <;> ring
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  change (s 0 * p (0 + k) - s 0 * q (0 + k)) ^ 2 + (s 1 * p (1 + k) - s 1 * q (1 + k)) ^ 2 +
    (s 2 * p (2 + k) - s 2 * q (2 + k)) ^ 2 = _
  rw [sq, sq, sq]
  fin_cases k
  · rfl
  · change (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 0 - q 0) ^ 2 = _; ring
  · change (p 2 - q 2) ^ 2 + (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = _; ring

theorem mv_ico : (∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) → ∀ k, ∀ p ∈ ico, mv s k p ∈ ico) ∧
    ∀ p ∈ ico, ∀ q ∈ ico, ∃ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∃ k, q = mv s k p := by
  rw [ico_eq]
  constructor
  · rintro s hs k _ ⟨p, hp, rfl⟩
    obtain ⟨a, b, c, rfl⟩ := sign_vec hs
    rw [← mv_κ]
    exact ⟨_, mvZ_mem p hp a b c k, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨a, b, c, k, rfl⟩ := mvZ_onto p hp q hq
    refine ⟨_, fun i => ?_, k, mv_κ a b c k p⟩
    fin_cases i
    · cases a <;> simp
    · cases b <;> simp
    · cases c <;> simp

/-! ### Cube, tetrahedron, octahedron -/

theorem on_cube {f : Z3 × Gold} (hf : f ∈ cubeF) : ∃ i : Fin 3, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    pts 1 (on cubeL f) = {x ∈ cube | x i = s} := by
  have key (i : Fin 3) (s : ℝ) (h : ∀ x : Z3, dot f.1 x = f.2 ↔ (ι x) i = s) :
      pts 1 (on cubeL f) = {x ∈ cube | x i = s} := by
    rw [cube_eq]
    refine pts_on (P := fun x => (ι x) i = s) one_pos (fun x _ => h x) fun y => ?_
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, e⟩
      exact ⟨x, hx, by rwa [κ_one] at e, rfl⟩
    · rintro ⟨x, hx, e, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rwa [κ_one]⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hf
  have r1 : (⟨1, 0⟩ : Gold).r = 1 := by simp [Gold.r]
  simp only [octaL, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, 1, .inl rfl, key _ _ fun x => ?_⟩
    rw [← Gold.r_eq, dot_r, inner_three, r1]; simp [ι, pt, Gold.r]
  · refine ⟨0, -1, .inr rfl, key _ _ fun x => ?_⟩
    rw [← Gold.r_eq, dot_r, inner_three, r1]; simp [ι, pt, Gold.r]
    constructor <;> intro h <;> linarith
  · refine ⟨1, 1, .inl rfl, key _ _ fun x => ?_⟩
    rw [← Gold.r_eq, dot_r, inner_three, r1]; simp [ι, pt, Gold.r]
  · refine ⟨1, -1, .inr rfl, key _ _ fun x => ?_⟩
    rw [← Gold.r_eq, dot_r, inner_three, r1]; simp [ι, pt, Gold.r]
    constructor <;> intro h <;> linarith
  · refine ⟨2, 1, .inl rfl, key _ _ fun x => ?_⟩
    rw [← Gold.r_eq, dot_r, inner_three, r1]; simp [ι, pt, Gold.r]
  · refine ⟨2, -1, .inr rfl, key _ _ fun x => ?_⟩
    rw [← Gold.r_eq, dot_r, inner_three, r1]; simp [ι, pt, Gold.r]
    constructor <;> intro h <;> linarith

theorem square {f : Z3 × Gold} (hf : f ∈ cubeF) : IsSquare (pts 1 (on cubeL f)) (κ 1 f.1) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h, h1, h2, h3, h4, h5, h6, h7⟩ := squareFacts f hf
  refine ⟨κ 1 a, κ 1 b, κ 1 c, κ 1 d, ?_, (d2 _ _).2 h1, (d2 _ _).2 h2, (d2 _ _).2 h3,
    (d2 _ _).2 h4, (d8 _ _).2 h5, (d8 _ _).2 h6, ?_⟩
  · refine pts_on one_pos h fun y => ?_
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨a, (mem_on.1 ha).1, by simp⟩
      · exact ⟨b, (mem_on.1 hb).1, by simp⟩
      · exact ⟨c, (mem_on.1 hc).1, by simp⟩
      · exact ⟨d, (mem_on.1 hd).1, by simp⟩
    · rintro ⟨x, -, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · have := congrArg ι h7
    rw [ι_add, ι_add, ι_add, ι_smul, four_r] at this
    simp only [κ_one]
    rw [this, smul_smul]
    norm_num

/-- The centre of a square is determined by its corners. -/
theorem IsSquare.unique {t : Set V} {m m' : V} (h : IsSquare t m) (h' : IsSquare t m') : m = m' := by
  have key {t : Set V} {m : V} (h : IsSquare t m) : m = (1 / 4 : ℝ) • ∑ᶠ x ∈ t, x := by
    obtain ⟨a, b, c, d, rfl, h1, h2, h3, h4, h5, h6, rfl⟩ := h
    have ne {x y : V} {r : ℝ} (h : dist x y = r) (hr : 0 < r) : x ≠ y := by
      rintro rfl; rw [dist_self] at h; exact hr.ne h
    have p8 : 0 < √(8 : ℝ) := by positivity
    have n1 := ne h1 two_pos
    have n2 := ne h2 two_pos
    have n3 := ne h3 two_pos
    have n4 := (ne h4 two_pos).symm
    have n5 := ne h5 p8
    have n6 := ne h6 p8
    rw [finsum_mem_insert _ (by simp [n1, n5, n4]) (Set.toFinite _),
      finsum_mem_insert _ (by simp [n2, n6]) (Set.toFinite _),
      finsum_mem_insert _ (by simp [n3]) (Set.toFinite _), finsum_mem_singleton]
    congr 1
    abel
  rw [key h, key h']

theorem cube_face_iff (t : Set V) : IsFace cube t ↔ ∃ f ∈ cubeF, t = pts 1 (on cubeL f) := by
  rw [cube_eq]; exact face_iff one_pos cubeFaces t

/-- The faces of the cube. -/
theorem cube_faces : (∀ t, IsFace cube t ↔
      ∃ i : Fin 3, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ t = {x ∈ cube | x i = s}) ∧
    (∀ t, IsFace cube t → ∃ m, IsSquare t m) ∧
    octa = {m | ∃ t, IsFace cube t ∧ IsSquare t m} := by
  have co (n : Z3) (hn : n ∈ octaL) : (n, (⟨1, 0⟩ : Gold)) ∈ cubeF := List.mem_map.2 ⟨n, hn, rfl⟩
  refine ⟨fun t => ?_, fun t ht => ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨f, hf, rfl⟩ := (cube_face_iff t).1 h
      exact on_cube hf
    · rintro ⟨i, s, hs, rfl⟩
      let a : V := pt (if i = 0 then s else 1) (if i = 1 then s else 1) (if i = 2 then s else 1)
      let b : V := pt (if i = 0 then s else -1) (if i = 1 then s else 1) (if i = 2 then s else 1)
      let c : V := pt (if i = 0 then s else 1) (if i = 1 then s else -1) (if i = 2 then s else 1)
      let d : V := pt (if i = 0 then s else 1) (if i = 1 then s else 1) (if i = 2 then s else -1)
      let u : V := pt (if i = 0 then s else 0) (if i = 1 then s else 0) (if i = 2 then s else 0)
      have hu (x : V) : ⟪u, x⟫ = s * x i := by
        rw [inner_three]; fin_cases i <;> simp [u, pt]
      have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have hu1 (x : V) : ⟪u, x⟫ = 1 ↔ x i = s := by
        rw [hu]
        constructor
        · intro h; linear_combination s * h - x i * ss
        · intro h; rw [h, ss]
      refine ⟨u, 1, ?_, ?_, ?_, ?_⟩
      · intro h0
        have := hu u
        rw [h0, inner_zero_left] at this
        have e : u i = s := by fin_cases i <;> simp [u, pt]
        rw [← h0, e, ss] at this
        exact zero_ne_one this
      · intro x hx
        rw [hu]
        rcases hx i with h | h <;> rcases hs with h' | h' <;> rw [h, h'] <;> norm_num
      · ext x
        simp only [Set.mem_ofPred_eq, hu1]
      · have ha : a ∈ {x ∈ cube | x i = s} := by
          refine ⟨fun j => ?_, by fin_cases i <;> simp [a, pt]⟩
          fin_cases i <;> fin_cases j <;> simp [a, pt, hs]
        have hb : b ∈ {x ∈ cube | x i = s} := by
          refine ⟨fun j => ?_, by fin_cases i <;> simp [b, pt]⟩
          fin_cases i <;> fin_cases j <;> simp [b, pt, hs]
        have hc : c ∈ {x ∈ cube | x i = s} := by
          refine ⟨fun j => ?_, by fin_cases i <;> simp [c, pt]⟩
          fin_cases i <;> fin_cases j <;> simp [c, pt, hs]
        have hd : d ∈ {x ∈ cube | x i = s} := by
          refine ⟨fun j => ?_, by fin_cases i <;> simp [d, pt]⟩
          fin_cases i <;> fin_cases j <;> simp [d, pt, hs]
        fin_cases i
        · refine ⟨a, ha, c, hc, d, hd, fun h => ?_⟩
          have := congrArg (fun p : V => p 0) ((collinear_iff_cr _ _ _).1 h)
          norm_num [cr, a, c, d, pt] at this
        · refine ⟨a, ha, b, hb, d, hd, fun h => ?_⟩
          have := congrArg (fun p : V => p 1) ((collinear_iff_cr _ _ _).1 h)
          norm_num [cr, a, b, d, pt] at this
        · refine ⟨a, ha, b, hb, c, hc, fun h => ?_⟩
          have := congrArg (fun p : V => p 2) ((collinear_iff_cr _ _ _).1 h)
          norm_num [cr, a, b, c, pt] at this
  · obtain ⟨f, hf, rfl⟩ := (cube_face_iff t).1 ht
    exact ⟨_, square hf⟩
  · rw [octa_eq]
    ext m
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, (cube_face_iff _).2 ⟨_, co n hn, rfl⟩, square (co n hn)⟩
    · rintro ⟨t, ht, hm⟩
      obtain ⟨f, hf, rfl⟩ := (cube_face_iff t).1 ht
      rw [hm.unique (square hf)]
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hf
      exact ⟨n, hn, rfl⟩

theorem tetra_edges : (∀ x ∈ tetra, ∀ y ∈ tetra, x ≠ y →
      dist x y = √8 ∧ ∃ t, IsFace cube t ∧ x ∈ t ∧ y ∈ t) ∧
    ∀ t, IsFace cube t → ∃ x y, x ≠ y ∧ t ∩ tetra = {x, y} := by
  constructor
  · rw [tetra_eq]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    obtain ⟨hxc, h⟩ := tetraFacts.1 x hx
    rcases h y hy with rfl | ⟨h, f, hf, h1, h2⟩
    · exact absurd rfl hne
    · exact ⟨(d8 _ _).2 h, _, (cube_face_iff _).2 ⟨f, hf, rfl⟩, ⟨x, mem_on.2 ⟨hxc, h1⟩, rfl⟩,
        y, mem_on.2 ⟨(tetraFacts.1 y hy).1, h2⟩, rfl⟩
  · intro t ht
    obtain ⟨f, hf, rfl⟩ := (cube_face_iff t).1 ht
    obtain ⟨x, hx, y, hy, hne, h⟩ := tetraFacts.2 f hf
    refine ⟨κ 1 x, κ 1 y, (κ_inj one_pos).ne hne, ?_⟩
    rw [tetra_eq]
    ext p
    constructor
    · rintro ⟨h1, z, hz, rfl⟩
      rcases (h z hz).1 (mem_on.1 ((mem_pts one_pos).1 h1)).2 with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨x, mem_on.2 ⟨(tetraFacts.1 x hx).1, (h x hx).2 (.inl rfl)⟩, rfl⟩, x, hx, rfl⟩
      · exact ⟨⟨y, mem_on.2 ⟨(tetraFacts.1 y hy).1, (h y hy).2 (.inr rfl)⟩, rfl⟩, y, hy, rfl⟩

/-! ### The golden ratio -/

theorem golden {t : ℝ} (ht : 1 < t) :
    (dist (pt 0 1 t) (pt 0 (-1) t) = dist (pt 0 1 t) (pt 1 t 0) ↔ t ^ 2 = t + 1) ∧
    (t ^ 2 = t + 1 ↔ t = (1 + √5) / 2) := by
  have s5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
  constructor
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_three, inner_three]
    simp only [pt, PiLp.sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have h1 : (t - (1 + √5) / 2) * (t - (1 - √5) / 2) = 0 := by
        linear_combination h - s5 / 4
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · linarith
    · rintro rfl
      linear_combination s5 / 4

theorem five_of_first : {q ∈ ico | dist (pt 0 1 Real.goldenRatio) q = 2} =
    {pt 0 (-1) Real.goldenRatio, pt 1 Real.goldenRatio 0, pt (-1) Real.goldenRatio 0,
      pt Real.goldenRatio 0 1, pt (-Real.goldenRatio) 0 1} := by
  have h0 : pt 0 1 Real.goldenRatio = κ 1 ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩ := by
    simp [κ_one, ι, Gold.r]
  have e : {q ∈ ico | dist (pt 0 1 Real.goldenRatio) q = 2} =
      pts 1 (icoL.filter fun q => sqd ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩ q = ⟨4, 0⟩) := by
    rw [h0, ico_eq]
    ext q
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨q, List.mem_filter.2 ⟨hq, decide_eq_true ((d2 _ _).1 h)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
      exact ⟨⟨q, h1, rfl⟩, (d2 _ _).2 (of_decide_eq_true h2)⟩
  have l : (icoL.filter fun q => sqd ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩ q = ⟨4, 0⟩) =
      [⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
        ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩] := by decide +kernel
  rw [e, l]
  simp [pts_cons, pts_nil, κ_one, ι, Gold.r]

theorem neighbour_count {p : V} {n : Fin 5 → V} (h : Around p n) :
    {q ∈ ico | dist p q = 2}.ncard = 5 := by
  rw [← h.2.1, ← Set.image_univ, Set.ncard_image_of_injective _ h.1, Set.ncard_univ]
  simp

theorem ico_ncard : ico.ncard = 12 := by rw [ico_eq]; exact ncard_pts one_pos nodups.1

theorem ico_triangles : triangles ico 2 = {t | IsFace ico t} := by
  rw [ico_eq]
  exact triangles_eq one_pos two_pos.le icoFaces icoTri (by rw [four_r]; ring)

/-- The claim `m4`. -/
theorem certificate :
    -- the exercise: for `φ > 1` the two distances are equal if and only if `φ² = φ + 1`, and this
    -- holds for `φ = (1 + √5) / 2` only
    (∀ t : ℝ, 1 < t →
      (dist (pt 0 1 t) (pt 0 (-1) t) = dist (pt 0 1 t) (pt 1 t 0) ↔ t ^ 2 = t + 1) ∧
      (t ^ 2 = t + 1 ↔ t = (1 + √5) / 2)) ∧
    Real.goldenRatio = (1 + √5) / 2 ∧ 1 < Real.goldenRatio ∧
    -- there are twelve points, and `(0, 1, φ)` has the five neighbours of the exercise
    ico.ncard = 12 ∧ pt 0 1 Real.goldenRatio ∈ ico ∧
    {q ∈ ico | dist (pt 0 1 Real.goldenRatio) q = 2} =
      {pt 0 (-1) Real.goldenRatio, pt 1 Real.goldenRatio 0, pt (-1) Real.goldenRatio 0,
        pt Real.goldenRatio 0 1, pt (-Real.goldenRatio) 0 1} ∧
    -- each of the twelve points has five neighbours at the distance 2, the six others are farther;
    -- the five form a ring, and the centres of the triangles around the point form a regular
    -- pentagon, with all other centres strictly on one side of its plane
    (∀ p ∈ ico, {q ∈ ico | dist p q = 2}.ncard = 5 ∧ {q ∈ ico | 2 < dist p q}.ncard = 6 ∧
      (∀ q ∈ ico, q = p ∨ dist p q = 2 ∨ 2 < dist p q) ∧ ∃ n : Fin 5 → V, Around p n) ∧
    -- there are 20 triangles with the sides 2, five at each point; the plane of each has the other
    -- nine points strictly on one side; and they are all the faces of the convex hull
    (triangles ico 2).ncard = 20 ∧ (∀ p ∈ ico, {t ∈ triangles ico 2 | p ∈ t}.ncard = 5) ∧
    (∀ t ∈ triangles ico 2, t ⊆ ico ∧ t.ncard = 3 ∧ (ico \ t).ncard = 9 ∧
      ∃ n : V, ∃ k : ℝ, (∀ x ∈ t, ⟪n, x⟫ = k) ∧ ∀ x ∈ ico \ t, ⟪n, x⟫ < k) ∧
    triangles ico 2 = {t | IsFace ico t} ∧
    -- cyclic exchanges of the coordinates with changes of sign keep distances, send the twelve
    -- points to themselves, and carry any of them to any other
    (∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) → ∀ k, (∀ p q, dist (mv s k p) (mv s k q) =
      dist p q) ∧ ∀ p ∈ ico, mv s k p ∈ ico) ∧
    (∀ p ∈ ico, ∀ q ∈ ico, ∃ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∃ k, q = mv s k p) ∧
    -- the dodecahedron: 20 centres, 12 pentagons, which are faces of the convex hull of the centres,
    -- and three of them at each centre
    dod.ncard = 20 ∧ (pent '' ico).ncard = 12 ∧ (∀ p ∈ ico, IsFace dod (pent p)) ∧
    (∀ d ∈ dod, {P ∈ pent '' ico | d ∈ P}.ncard = 3) ∧
    -- the cube: eight corners; the faces are the six squares, three at each corner
    cube.ncard = 8 ∧
    (∀ t, IsFace cube t ↔
      ∃ i : Fin 3, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ t = {x ∈ cube | x i = s}) ∧
    (∀ t, IsFace cube t → ∃ m, IsSquare t m) ∧ {t | IsFace cube t}.ncard = 6 ∧
    (∀ x ∈ cube, {t | IsFace cube t ∧ x ∈ t}.ncard = 3) ∧
    -- the tetrahedron: four corners, all distances `√8`; each edge is a diagonal of a square of the
    -- cube, and each square contains one edge; the faces are the four triangles, three at a corner
    tetra.ncard = 4 ∧
    (∀ x ∈ tetra, ∀ y ∈ tetra, x ≠ y → dist x y = √8 ∧ ∃ t, IsFace cube t ∧ x ∈ t ∧ y ∈ t) ∧
    (∀ t, IsFace cube t → ∃ x y, x ≠ y ∧ t ∩ tetra = {x, y}) ∧
    triangles tetra √8 = {t | IsFace tetra t} ∧ (triangles tetra √8).ncard = 4 ∧
    (∀ x ∈ tetra, {t ∈ triangles tetra √8 | x ∈ t}.ncard = 3) ∧
    -- the octahedron: its six corners are the centres of the faces of the cube; the faces are the
    -- eight triangles with the sides `√2`, four at each corner
    octa.ncard = 6 ∧ octa = {m | ∃ t, IsFace cube t ∧ IsSquare t m} ∧
    triangles octa √2 = {t | IsFace octa t} ∧ (triangles octa √2).ncard = 8 ∧
    (∀ x ∈ octa, {t ∈ triangles octa √2 | x ∈ t}.ncard = 4) := by
  have tT : triangles tetra √8 = {t | IsFace tetra t} := by
    rw [tetra_eq]
    exact triangles_eq one_pos (by positivity) tetraFaces tetraTri (by rw [eight_r]; ring)
  have oT : triangles octa √2 = {t | IsFace octa t} := by
    rw [octa_eq]
    exact triangles_eq one_pos (by positivity) octaFaces octaTri (by rw [two_r]; ring)
  refine ⟨fun t ht => golden ht, rfl, Real.one_lt_goldenRatio, ico_ncard,
    ⟨1, 1, .inl rfl, .inl rfl, .inl (by rw [one_mul])⟩, five_of_first, ?_, ?_, ?_, ?_,
    ico_triangles, fun s hs k => ⟨mv_dist hs k, mv_ico.1 s hs k⟩, mv_ico.2, ?_, pent_count.1, ?_,
    pent_count.2, ?_, cube_faces.1, cube_faces.2.1, ?_, ?_, ?_, tetra_edges.1, tetra_edges.2, tT,
    ?_, ?_, ?_, cube_faces.2.2, oT, ?_, ?_⟩
  · intro p hp
    rw [ico_eq] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    exact ⟨neighbour_count (around hp), (others hp).1, (others hp).2, _, around hp⟩
  · rw [ico_triangles, ico_eq]
    exact ncard_faces one_pos icoFaces
  · rw [ico_triangles, ico_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (ncard_faces_at one_pos icoFaces hx).trans (atCorner.1 x hx)
  · intro t ht
    have h3 := triangle_ncard two_pos ht
    have hf : IsFace ico t := by rw [ico_triangles] at ht; exact ht
    obtain ⟨hs, h⟩ := hf.side
    refine ⟨hs, h3, ?_, h⟩
    have hfin : t.Finite := Set.finite_of_ncard_ne_zero (by rw [h3]; norm_num)
    rw [Set.ncard_sdiff hs hfin, h3, ico_ncard]
  · rw [dod_eq]; exact ncard_pts third nodups.2.1
  · rw [ico_eq, dod_eq]
    rintro _ ⟨p, hp, rfl⟩
    rw [pent_on hp]
    exact face_of third dodSupport (List.mem_map.2 ⟨p, hp, rfl⟩)
  · rw [cube_eq]; exact ncard_pts one_pos nodups.2.2.1
  · rw [cube_eq]; exact ncard_faces one_pos cubeFaces
  · rw [cube_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (ncard_faces_at one_pos cubeFaces hx).trans (atCorner.2.2.1 x hx)
  · rw [tetra_eq]; exact ncard_pts one_pos nodups.2.2.2.1
  · rw [tT, tetra_eq]; exact ncard_faces one_pos tetraFaces
  · rw [tT, tetra_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (ncard_faces_at one_pos tetraFaces hx).trans (atCorner.2.2.2.1 x hx)
  · rw [octa_eq]; exact ncard_pts one_pos nodups.2.2.2.2
  · rw [oT, octa_eq]; exact ncard_faces one_pos octaFaces
  · rw [oT, octa_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (ncard_faces_at one_pos octaFaces hx).trans (atCorner.2.2.2.2 x hx)

end Arche.Developments.ThreePentagons.Claim4
