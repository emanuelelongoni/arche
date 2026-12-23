import Arche.Lessons.CircleInversion.SharedB
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! geo.inversion.mohr-mascheroni.proof. Moves and constructions are those of geo.inversion.compass,
for an arbitrary set of given points. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.MohrMascheroni
open Complex Metric SharedB
open scoped ComplexConjugate

/-! ### The definitions of geo.inversion.compass -/

/-- A circle over `T`: centre in `T`, radius the distance of two different points of `T`. -/
def CircleOver (T C : Set ℂ) := ∃ x ∈ T, ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ C = sphere x (dist p q)

/-- A line over `T` passes through two different points of `T`. -/
def LineOver (T L : Set ℂ) := ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ L = (line[ℝ, a, b] : Set ℂ)

/-- A compass move adds a common point of two different circles over `T`. -/
def CompassMove (T : Set ℂ) (z : ℂ) :=
  ∃ C D, CircleOver T C ∧ CircleOver T D ∧ C ≠ D ∧ z ∈ C ∧ z ∈ D

/-- A move with ruler and compass adds a common point of two different figures over `T`. -/
def RulerCompassMove (T : Set ℂ) (z : ℂ) :=
  ∃ C D, (CircleOver T C ∨ LineOver T C) ∧ (CircleOver T D ∨ LineOver T D) ∧
    C ≠ D ∧ z ∈ C ∧ z ∈ D

/-- The sets that arise from `S` by finitely many moves. -/
inductive Reach (Move : Set ℂ → ℂ → Prop) (S : Set ℂ) : Set ℂ → Prop
  | start : Reach Move S S
  | add {T : Set ℂ} {z : ℂ} : Reach Move S T → Move T z → Reach Move S (insert z T)

/-- A point is constructible if it belongs to `S` or is added by the last of finitely many moves
that begin with `S`. -/
def Constructible (Move : Set ℂ → ℂ → Prop) (S : Set ℂ) (z : ℂ) :=
  z ∈ S ∨ ∃ T, Reach Move S T ∧ Move T z

/-! ### Constructions can be put one after the other -/

lemma constructible_iff {Move : Set ℂ → ℂ → Prop} {S : Set ℂ} {z : ℂ} :
    Constructible Move S z ↔ ∃ T, Reach Move S T ∧ z ∈ T := by
  constructor
  · rintro (h | ⟨T, hT, m⟩)
    · exact ⟨S, .start, h⟩
    · exact ⟨_, .add hT m, Set.mem_insert _ _⟩
  · rintro ⟨T, hT, h⟩
    induction hT with
    | start => exact .inl h
    | @add T w hT m ih =>
      rcases h with rfl | h
      · exact .inr ⟨T, hT, m⟩
      · exact ih h

lemma CircleOver.mono {T U C : Set ℂ} (h : T ⊆ U) : CircleOver T C → CircleOver U C := by
  rintro ⟨x, hx, p, hp, q, hq, r⟩; exact ⟨x, h hx, p, h hp, q, h hq, r⟩
lemma LineOver.mono {T U C : Set ℂ} (h : T ⊆ U) : LineOver T C → LineOver U C := by
  rintro ⟨x, hx, p, hp, r⟩; exact ⟨x, h hx, p, h hp, r⟩
lemma CompassMove.mono {T U : Set ℂ} (h : T ⊆ U) {z : ℂ} : CompassMove T z → CompassMove U z := by
  rintro ⟨C, D, hC, hD, r⟩; exact ⟨C, D, hC.mono h, hD.mono h, r⟩

/-- Two constructions with the compass have a common continuation. -/
lemma merge {S T U : Set ℂ} (hT : Reach CompassMove S T) (hU : Reach CompassMove S U) :
    ∃ V, Reach CompassMove S V ∧ T ⊆ V ∧ U ⊆ V := by
  induction hU with
  | start =>
    refine ⟨T, hT, subset_rfl, ?_⟩
    clear * - hT
    induction hT with
    | start => exact subset_rfl
    | add _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | @add U z hU m ih =>
    obtain ⟨V, hV, h₁, h₂⟩ := ih
    exact ⟨_, .add hV (m.mono h₂), h₁.trans (Set.subset_insert _ _),
      Set.insert_subset_insert h₂⟩

/-- The points found from `S` with the compass. -/
def Found (S : Set ℂ) : Set ℂ := {z | Constructible CompassMove S z}

/-- A set that is closed under compass moves. -/
def Closed (F : Set ℂ) := ∀ z, CompassMove F z → z ∈ F

/-- A compass move on found points finds a point: the six points that are needed belong to one
construction. -/
lemma foundClosed (S : Set ℂ) : Closed (Found S) := by
  have two {U : Set ℂ} (hU : Reach CompassMove S U) {x : ℂ} (hx : x ∈ Found S) :
      ∃ V, Reach CompassMove S V ∧ U ⊆ V ∧ x ∈ V := by
    obtain ⟨T, hT, h⟩ := constructible_iff.mp hx
    obtain ⟨V, hV, h₁, h₂⟩ := merge hU hT
    exact ⟨V, hV, h₁, h₂ h⟩
  have circ {U C : Set ℂ} (hU : Reach CompassMove S U) (hC : CircleOver (Found S) C) :
      ∃ V, Reach CompassMove S V ∧ U ⊆ V ∧ CircleOver V C := by
    obtain ⟨x, hx, p, hp, q, hq, r⟩ := hC
    obtain ⟨V₁, h₁, s₁, m₁⟩ := two hU hx
    obtain ⟨V₂, h₂, s₂, m₂⟩ := two h₁ hp
    obtain ⟨V₃, h₃, s₃, m₃⟩ := two h₂ hq
    exact ⟨V₃, h₃, s₁.trans (s₂.trans s₃), x, s₃ (s₂ m₁), p, s₃ m₂, q, m₃, r⟩
  rintro z ⟨C, D, hC, hD, r⟩
  obtain ⟨V, hV, -, c⟩ := circ .start hC
  obtain ⟨W, hW, s, d⟩ := circ hV hD
  exact .inr ⟨W, hW, C, D, c.mono s, d, r⟩

/-! ### Step 1: four small constructions. `F` is a set closed under compass moves. -/

variable {F : Set ℂ}

/-- Two circles with different centres. -/
lemma move (hF : Closed F) {x y p q p' q' z : ℂ} (hx : x ∈ F) (hy : y ∈ F) (hp : p ∈ F)
    (hq : q ∈ F) (hp' : p' ∈ F) (hq' : q' ∈ F) (xy : x ≠ y) (pq : p ≠ q) (pq' : p' ≠ q')
    (h : ‖z - x‖ = ‖p - q‖) (h' : ‖z - y‖ = ‖p' - q'‖) : z ∈ F := by
  refine hF z ⟨_, _, ⟨x, hx, p, hp, q, hq, pq, rfl⟩, ⟨y, hy, p', hp', q', hq', pq', rfl⟩,
    fun e => xy (sphereInj (dist_pos.mpr pq) (dist_pos.mpr pq') e).1, ?_, ?_⟩
  · rw [mem_sphere_iff_norm, dist_eq_norm, h]
  · rw [mem_sphere_iff_norm, dist_eq_norm, h']

/-- The number `exp (± i π / 3)`, for `s = ± 1`. -/
def hex (s : ℝ) : ℂ := ⟨1 / 2, s * (√3 / 2)⟩

lemma hexSq {s : ℝ} (hs : s ^ 2 = 1) : hex s ^ 2 = hex s - 1 := by
  have q : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [hex, sq]
  · nlinarith
  · ring
lemma hexNorm {s : ℝ} (hs : s ^ 2 = 1) : ‖hex s‖ = 1 := by
  rw [normEq one_pos.le]
  have q : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [hex]; nlinarith
lemma hexNorm' {s : ℝ} (hs : s ^ 2 = 1) : ‖hex s - 1‖ = 1 := by
  rw [← hexSq hs, norm_pow, hexNorm hs, one_pow]
lemma hexIm {s : ℝ} (hs : s ^ 2 = 1) : (hex s).im ≠ 0 := by
  have : s ≠ 0 := by rintro rfl; norm_num at hs
  have : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [hex]; positivity
lemma hexNe {s : ℝ} (hs : s ^ 2 = 1) : hex s ≠ 0 := fun h => hexIm hs (by rw [h]; rfl)

/-- The third corners of the equilateral triangles over `a, b`. -/
lemma corner (hF : Closed F) {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) (n : a ≠ b) {s : ℝ}
    (hs : s ^ 2 = 1) : a + (b - a) * hex s ∈ F := by
  refine move hF ha hb hb ha hb ha n n.symm n.symm ?_ ?_
  · rw [add_sub_cancel_left, norm_mul, hexNorm hs, mul_one]
  · rw [show a + (b - a) * hex s - b = (b - a) * (hex s - 1) by ring, norm_mul, hexNorm' hs,
      mul_one]

/-- The point `2 b - a`, by three triangles around `b`. -/
lemma double (hF : Closed F) {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) (n : a ≠ b) :
    2 * b - a ∈ F := by
  have o : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have e := hexSq o
  have w := hexNe o
  have ab := sub_ne_zero.mpr n
  have c₁ := corner hF hb ha n.symm o
  have c₂ := corner hF hb c₁ (by simp [ab, w]) o
  have c₃ := corner hF hb c₂ (by simp [ab, w]) o
  convert c₃ using 1
  linear_combination (a - b) * (hex 1 + 1) * e * (-1)

lemma powers (hF : Closed F) {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) (n : a ≠ b) (j : ℕ) :
    a + 2 ^ j * (b - a) ∈ F := by
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    have := double hF ha ih (by simp [sub_ne_zero.mpr n.symm])
    convert this using 1; ring

/-- The coordinate in which `a` is 0 and `b` is 1. It is real on the line. -/
def coord (a b z : ℂ) : ℂ := (z - a) / (b - a)

lemma onLine {a b : ℂ} (n : a ≠ b) (z : ℂ) :
    z ∈ (line[ℝ, a, b] : Set ℂ) ↔ (coord a b z).im = 0 := by
  have d := sub_ne_zero.mpr n.symm
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have : coord a b (AffineMap.lineMap a b t) = t := by
      rw [coord, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, real_smul]; field_simp; ring
    rw [this, ofReal_im]
  · intro h
    refine ⟨(coord a b z).re, ?_⟩
    have : coord a b z = (coord a b z).re := Complex.ext rfl (by simpa using h)
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, real_smul]
    rw [← this, coord]; field_simp; ring

/-- The mirror image in the line `a b`. -/
def mirror (a b x : ℂ) : ℂ := a + (b - a) * conj (coord a b x)

lemma fromCoord {a b : ℂ} (n : a ≠ b) (x : ℂ) : x = a + (b - a) * coord a b x := by
  have := sub_ne_zero.mpr n.symm
  rw [coord]; field_simp; ring

/-- The line consists of the points with equal distances from a point and its mirror image. -/
lemma bisector {a b x : ℂ} (n : a ≠ b) (hx : x ∉ (line[ℝ, a, b] : Set ℂ)) (z : ℂ) :
    z ∈ (line[ℝ, a, b] : Set ℂ) ↔ ‖z - x‖ = ‖z - mirror a b x‖ := by
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr n.symm)
  rw [onLine n] at hx ⊢
  have e₁ : z - x = (b - a) * (coord a b z - coord a b x) := by
    conv_lhs => rw [fromCoord n z, fromCoord n x]
    ring
  have e₂ : z - mirror a b x = (b - a) * (coord a b z - conj (coord a b x)) := by
    conv_lhs => rw [fromCoord n z, mirror]
    ring
  rw [e₁, e₂, norm_mul, norm_mul, mul_right_inj' d.ne',
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), normSqXY, normSqXY]
  simp only [sub_re, sub_im, conj_re, conj_im]
  constructor
  · intro h; rw [h]; ring
  · intro h
    apply (mul_eq_zero.mp (show (coord a b x).im * _ = 0 from ?_)).resolve_left hx
    linarith

lemma leftOn {a b : ℂ} (n : a ≠ b) : a ∈ (line[ℝ, a, b] : Set ℂ) := by simp [onLine n, coord]
lemma rightOn {a b : ℂ} (n : a ≠ b) : b ∈ (line[ℝ, a, b] : Set ℂ) := by
  simp [onLine n, coord, div_self (sub_ne_zero.mpr n.symm)]

lemma mirrorNe {a b x : ℂ} (n : a ≠ b) (hx : x ∉ (line[ℝ, a, b] : Set ℂ)) :
    mirror a b x ≠ x := fun h => hx ((bisector n hx x).mpr (by rw [h]))

/-- The mirror image of a point in a line over `F`. -/
lemma mirrorFound (hF : Closed F) {a b x : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hx : x ∈ F)
    (n : a ≠ b) (off : x ∉ (line[ℝ, a, b] : Set ℂ)) : mirror a b x ∈ F := by
  have xa : a ≠ x := fun h => off (h ▸ leftOn n)
  have xb : b ≠ x := fun h => off (h ▸ rightOn n)
  refine move hF ha hb ha hx hb hx n xa xb ?_ ?_
  · rw [norm_sub_rev, ← (bisector n off a).mp (leftOn n)]
  · rw [norm_sub_rev, ← (bisector n off b).mp (rightOn n)]

/-- A point of the circle with centre `x` and radius `|p - q|`. -/
lemma pointOn (hF : Closed F) {x p q : ℂ} (hx : x ∈ F) (hp : p ∈ F) (hq : q ∈ F) (n : p ≠ q) :
    ∃ e ∈ F, ‖e - x‖ = ‖p - q‖ := by
  by_cases h : x = p
  · exact ⟨q, hq, by rw [h, norm_sub_rev]⟩
  by_cases h' : x = q
  · exact ⟨p, hp, by rw [h']⟩
  exact ⟨x + p - q, move hF hx hp hp hq hx hq h n h' (by congr 1; ring) (by congr 1; ring),
    by congr 1; ring⟩

/-! ### Step 2: inversion -/

/-- The inversion in the circle with centre `o` and radius `r`, at points different from `o`. -/
def inv (o : ℂ) (r : ℝ) (z : ℂ) : ℂ := o + r ^ 2 / conj (z - o)

lemma conjNe {z o : ℂ} (h : z ≠ o) : conj (z - o) ≠ 0 :=
  (map_ne_zero _).mpr (sub_ne_zero.mpr h)
lemma realNe {r : ℝ} (hr : 0 < r) : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'

lemma invNe {o z : ℂ} {r : ℝ} (hr : 0 < r) (h : z ≠ o) : inv o r z ≠ o := by
  rw [inv, Ne, add_eq_left]; exact div_ne_zero (pow_ne_zero 2 (realNe hr)) (conjNe h)

lemma invInv {o z : ℂ} {r : ℝ} (hr : 0 < r) (h : z ≠ o) : inv o r (inv o r z) = z := by
  have a := sub_ne_zero.mpr h
  have b := realNe hr
  rw [inv, inv, add_sub_cancel_left, map_div₀, conj_conj, map_pow, conj_ofReal]
  field_simp; ring

/-- The formula for distances. -/
lemma invDist {o z w : ℂ} (r : ℝ) (hz : z ≠ o) (hw : w ≠ o) :
    ‖inv o r z - inv o r w‖ = r ^ 2 * ‖z - w‖ / (‖z - o‖ * ‖w - o‖) := by
  have a := conjNe hz
  have b := conjNe hw
  have e : inv o r z - inv o r w = r ^ 2 * conj (w - z) / (conj (z - o) * conj (w - o)) := by
    rw [inv, inv]; field_simp; simp only [map_sub]; ring
  rw [e, norm_div, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_conj,
    norm_pow, norm_real, Real.norm_eq_abs, sq_abs, norm_sub_rev w z]

lemma invDist' {o z : ℂ} {r : ℝ} : ‖inv o r z - o‖ = r ^ 2 / ‖z - o‖ := by
  rw [inv, add_sub_cancel_left, norm_div, RCLike.norm_conj, norm_pow, norm_real,
    Real.norm_eq_abs, sq_abs]

/-- A common point `u` of the circle of inversion and the circle with centre `x` through `o`
has the distance `r` from the image of `x`. -/
lemma fromCorner {o x u : ℂ} {r : ℝ} (hr : 0 < r) (hx : x ≠ o) (h₁ : ‖u - o‖ = r)
    (h₂ : ‖u - x‖ = ‖x - o‖) : ‖inv o r x - u‖ = r := by
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have e : inv o r x - u = (r ^ 2 - (u - o) * conj (x - o)) / conj (x - o) := by
    have := conjNe hx
    rw [inv]; field_simp; ring
  rw [e, norm_div, RCLike.norm_conj, div_eq_iff d.ne', normEq (by positivity)]
  have a := (normEq hr.le).mp h₁
  have b : ‖u - x‖ ^ 2 = ‖x - o‖ ^ 2 := by rw [h₂]
  have c := normSqXY (x - o)
  rw [normSqXY] at b
  rw [mul_pow, c]
  rw [c] at b
  -- twice the real part of `conj x * u` is `r ^ 2`
  have t : 2 * ((u - o).re * (x - o).re + (u - o).im * (x - o).im) = r ^ 2 := by
    simp only [sub_re, sub_im] at a b ⊢; linear_combination a - b
  simp only [← ofReal_pow, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    at a t ⊢
  linear_combination ((x.re - o.re) ^ 2 + (x.im - o.im) ^ 2) * a - r ^ 2 * t

/-- Step 2: the image of a point under an inversion in a circle over `F`. -/
lemma invFound (hF : Closed F) {o p q x : ℂ} (ho : o ∈ F) (hp : p ∈ F) (hq : q ∈ F) (hx : x ∈ F)
    (pq : p ≠ q) (xo : x ≠ o) : inv o ‖p - q‖ x ∈ F := by
  have r₀ : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr pq)
  -- first the points that are not too close to `o`
  have far {y : ℂ} (hy : y ∈ F) (yo : y ≠ o) (h : ‖p - q‖ / 2 < ‖y - o‖) :
      inv o ‖p - q‖ y ∈ F := by
    have d : 0 < ‖y - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr yo)
    have ht : 0 < height ‖y - o‖ ‖p - q‖ ‖y - o‖ := by
      have f := heightFactor (r := ‖p - q‖) (s := ‖y - o‖) d
      have : 0 < ((‖y - o‖ + ‖p - q‖) ^ 2 - ‖y - o‖ ^ 2) *
          (‖y - o‖ ^ 2 - (‖y - o‖ - ‖p - q‖) ^ 2) := by
        apply mul_pos <;> nlinarith
      rw [← f] at this
      exact (mul_pos_iff_of_pos_right (by positivity)).mp this
    obtain ⟨u, v, uv, ⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ := twoCommon yo r₀.le d.le ht
    rw [mem_sphere_iff_norm] at u₁ u₂ v₁ v₂
    have hu := move hF ho hy hp hq hy ho yo.symm pq yo u₁ u₂
    have hv := move hF ho hy hp hq hy ho yo.symm pq yo v₁ v₂
    exact move hF hu hv hp hq hp hq uv pq pq (fromCorner r₀ yo u₁ u₂) (fromCorner r₀ yo v₁ v₂)
  -- then the others, by doubling before and after
  have d : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr xo)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (‖p - q‖ / 2 / ‖x - o‖) one_lt_two
  have n₂ : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have yo : o + 2 ^ j * (x - o) ≠ o := by simp [sub_ne_zero.mpr xo]
  have hy := far (powers hF ho hx xo.symm j) yo (by
    rw [add_sub_cancel_left, norm_mul, norm_pow, norm_ofNat]
    rwa [div_lt_iff₀ d] at hj)
  have := powers hF ho hy (invNe r₀ yo).symm j
  convert this using 1
  have := conjNe xo
  rw [inv, inv, add_sub_cancel_left, add_sub_cancel_left, map_mul, map_pow, map_ofNat]
  field_simp

/-! ### Step 3: the image of a line -/

/-- The foot of the perpendicular is on the line, and the image of the mirror image of `o` is the
middle of `o` and the image of the foot. -/
lemma foot {a b o : ℂ} {r : ℝ} (n : a ≠ b) (off : o ∉ (line[ℝ, a, b] : Set ℂ)) :
    (o + mirror a b o) / 2 ∈ (line[ℝ, a, b] : Set ℂ) ∧
    inv o r (mirror a b o) = (o + inv o r ((o + mirror a b o) / 2)) / 2 := by
  constructor
  · rw [bisector n off, ← norm_neg]; congr 1; ring
  · have := conjNe (mirrorNe n off)
    rw [inv, inv, show (o + mirror a b o) / 2 - o = (mirror a b o - o) / 2 by ring, map_div₀,
      map_ofNat]
    field_simp; ring

/-- The image of the line is the circle through `o` whose centre is the image of the mirror
image of `o`. -/
lemma lineImage {a b o z : ℂ} {r : ℝ} (hr : 0 < r) (n : a ≠ b)
    (off : o ∉ (line[ℝ, a, b] : Set ℂ)) (zo : z ≠ o) :
    z ∈ (line[ℝ, a, b] : Set ℂ) ↔
      ‖inv o r z - inv o r (mirror a b o)‖ = ‖o - inv o r (mirror a b o)‖ := by
  have m := mirrorNe n off
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr m)
  have e := norm_pos_iff.mpr (sub_ne_zero.mpr zo)
  rw [bisector n off, invDist r zo m, norm_sub_rev o, invDist', div_eq_div_iff (by positivity)
    d.ne']
  constructor
  · intro h; rw [← h]; ring
  · intro h
    have k : r ^ 2 * ‖mirror a b o - o‖ ≠ 0 := by positivity
    apply mul_left_cancel₀ k
    linear_combination -h

/-! ### Step 4: a point off the figures -/

lemma offPoint {a b : ℂ} (n : a ≠ b) {s : ℝ} (hs : s ^ 2 = 1) (j : ℕ) :
    a + 2 ^ j * (a + (b - a) * hex s - a) ∉ (line[ℝ, a, b] : Set ℂ) := by
  have d := sub_ne_zero.mpr n.symm
  have : coord a b (a + 2 ^ j * (a + (b - a) * hex s - a)) = ((2 ^ j : ℝ) : ℂ) * hex s := by
    rw [coord]; push_cast; field_simp; ring
  rw [onLine n, this, im_ofReal_mul]
  exact mul_ne_zero (by positivity) (hexIm hs)

lemma cornerPowers (hF : Closed F) {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) (n : a ≠ b) {s : ℝ}
    (hs : s ^ 2 = 1) (j : ℕ) : a + 2 ^ j * (a + (b - a) * hex s - a) ∈ F :=
  powers hF ha (corner hF ha hb n hs)
    (by simp [sub_ne_zero.mpr n.symm, hexNe hs]) j

/-- Two lines with two common points are equal. -/
lemma sameLine {a b c d : ℂ} (n : a ≠ b) (m : c ≠ d) (ha : a ∈ (line[ℝ, c, d] : Set ℂ))
    (hb : b ∈ (line[ℝ, c, d] : Set ℂ)) : (line[ℝ, a, b] : Set ℂ) = (line[ℝ, c, d] : Set ℂ) := by
  have cd := sub_ne_zero.mpr m.symm
  have ab := sub_ne_zero.mpr n.symm
  ext z
  rw [onLine n]
  rw [onLine m] at ha hb ⊢
  -- the change of coordinates is real
  have e : coord c d z = coord c d a + (coord c d b - coord c d a) * coord a b z := by
    simp only [coord]; field_simp; ring
  have k : (coord c d b - coord c d a).re ≠ 0 := by
    intro h
    have : coord c d b - coord c d a = 0 := Complex.ext h (by simp [ha, hb])
    rw [show coord c d b - coord c d a = (b - a) / (d - c) by simp only [coord]; ring] at this
    exact div_ne_zero ab cd this
  rw [e, add_im, mul_im, ha, sub_im, ha, hb]
  simp only [sub_self, zero_mul, add_zero, zero_add]
  rw [mul_eq_zero, or_iff_right k]

/-- Step 4 for a second line: if the points on both lines through `a` were on it, then it
would contain `a` and `b`. -/
lemma offLines (hF : Closed F) {a b c d : ℂ} (ha : a ∈ F) (hb : b ∈ F) (n : a ≠ b) (m : c ≠ d)
    (diff : (line[ℝ, a, b] : Set ℂ) ≠ (line[ℝ, c, d] : Set ℂ)) :
    ∃ o ∈ F, o ∉ (line[ℝ, a, b] : Set ℂ) ∧ o ∉ (line[ℝ, c, d] : Set ℂ) := by
  have o₁ : (1 : ℝ) ^ 2 = 1 := by norm_num
  have o₂ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  by_contra! k
  have all {s : ℝ} (hs : s ^ 2 = 1) (j : ℕ) := k _ (cornerPowers hF ha hb n hs j) (offPoint n hs j)
  have cd := sub_ne_zero.mpr m.symm
  -- a line with two points of one of the two lines contains it
  have dir {s : ℝ} (hs : s ^ 2 = 1) :
      (coord c d a).im = 0 ∧ ((b - a) / (d - c) * hex s).im = 0 := by
    have h₀ := (onLine m _).mp (all hs 0)
    have h₁ := (onLine m _).mp (all hs 1)
    have e₀ : coord c d (a + 2 ^ 0 * (a + (b - a) * hex s - a)) =
        coord c d a + (b - a) / (d - c) * hex s := by simp only [coord]; field_simp; ring
    have e₁ : coord c d (a + 2 ^ 1 * (a + (b - a) * hex s - a)) =
        coord c d a + (b - a) / (d - c) * hex s + (b - a) / (d - c) * hex s := by
      simp only [coord]; field_simp; ring
    rw [e₀, add_im] at h₀
    rw [e₁, add_im, add_im] at h₁
    constructor <;> linarith
  obtain ⟨a₀, p⟩ := dir o₁
  obtain ⟨-, q⟩ := dir o₂
  apply diff
  refine sameLine n m ((onLine m a).mpr a₀) ((onLine m b).mpr ?_)
  have e : coord c d b = coord c d a + ((b - a) / (d - c) * hex 1 + (b - a) / (d - c) * hex (-1)) := by
    have : hex 1 + hex (-1) = 1 := by apply Complex.ext <;> simp [hex]; norm_num
    rw [← mul_add, this]; simp only [coord]; ring
  rw [e, add_im, add_im, a₀, p, q]; ring

/-- Step 4 for a circle, which has at most two common points with a line. -/
lemma offCircle (hF : Closed F) {a b x : ℂ} {r : ℝ} (ha : a ∈ F) (hb : b ∈ F) (n : a ≠ b) :
    ∃ o ∈ F, o ∉ (line[ℝ, a, b] : Set ℂ) ∧ ‖o - x‖ ≠ r := by
  have o₁ : (1 : ℝ) ^ 2 = 1 := by norm_num
  by_contra! k
  have all (j : ℕ) := k _ (cornerPowers hF ha hb n o₁ j) (offPoint n o₁ j)
  set v := (b - a) * hex 1 with hv
  have v₀ : v ≠ 0 := mul_ne_zero (sub_ne_zero.mpr n.symm) (hexNe o₁)
  have eq (j : ℕ) : (a.re - x.re + 2 ^ j * v.re) ^ 2 + (a.im - x.im + 2 ^ j * v.im) ^ 2 =
      r ^ 2 := by
    rw [← all j, normSqXY, show a + 2 ^ j * (a + v - a) - x = a - x + ((2 ^ j : ℝ) : ℂ) * v by
      push_cast; ring, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
  have h₀ := eq 0
  have h₁ := eq 1
  have h₂ := eq 2
  have : v.re ^ 2 + v.im ^ 2 = 0 := by linear_combination h₀ / 3 - h₁ / 2 + h₂ / 6
  rw [← normSqXY] at this
  exact v₀ (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

/-! ### Step 5: two lines -/

lemma lineLine (hF : Closed F) {a b c d z : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hd : d ∈ F) (n : a ≠ b) (m : c ≠ d)
    (diff : (line[ℝ, a, b] : Set ℂ) ≠ (line[ℝ, c, d] : Set ℂ))
    (h₁ : z ∈ (line[ℝ, a, b] : Set ℂ)) (h₂ : z ∈ (line[ℝ, c, d] : Set ℂ)) : z ∈ F := by
  obtain ⟨o, ho, off₁, off₂⟩ := offLines hF ha hb n m diff
  have oa : o ≠ a := fun h => off₁ (by rw [h]; exact leftOn n)
  have zo : z ≠ o := fun h => off₁ (h ▸ h₁)
  have r₀ : 0 < ‖o - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr oa)
  have m₁ := mirrorNe n off₁
  have m₂ := mirrorNe m off₂
  -- the centres of the images
  have c₁ := invFound hF ho ho ha (mirrorFound hF ha hb ho n off₁) oa m₁
  have c₂ := invFound hF ho ho ha (mirrorFound hF hc hd ho m off₂) oa m₂
  have n₁ := (invNe r₀ m₁).symm
  have n₂ := (invNe r₀ m₂).symm
  have key : inv o ‖o - a‖ z ∈ F := by
    refine hF _ ⟨_, _, ⟨_, c₁, o, ho, _, c₁, n₁, rfl⟩, ⟨_, c₂, o, ho, _, c₂, n₂, rfl⟩, ?_, ?_, ?_⟩
    · -- different lines have different images
      intro e
      apply diff
      ext y
      by_cases yo : y = o
      · rw [yo]; exact iff_of_false off₁ off₂
      · rw [lineImage r₀ n off₁ yo, lineImage r₀ m off₂ yo]
        simpa only [mem_sphere_iff_norm, dist_eq_norm] using Set.ext_iff.mp e (inv o ‖o - a‖ y)
    · rw [mem_sphere_iff_norm, dist_eq_norm]; exact (lineImage r₀ n off₁ zo).mp h₁
    · rw [mem_sphere_iff_norm, dist_eq_norm]; exact (lineImage r₀ m off₂ zo).mp h₂
  rw [← invInv r₀ zo]
  exact invFound hF ho ho ha key oa (invNe r₀ zo)

/-! ### Step 6: a line and a circle -/

/-- The points of a circle have a constant ratio of the distances from `o` and from the image of
`o` under the inversion in the circle. -/
lemma ratio {o x z : ℂ} {s : ℝ} (ox : o ≠ x) (hz : ‖z - x‖ = s) :
    ‖z - inv x s o‖ * ‖o - x‖ = s * ‖z - o‖ := by
  have c := conjNe ox
  have e : (z - inv x s o) * conj (o - x) = (z - x) * conj (o - z) := by
    have q : (s : ℂ) ^ 2 = (z - x) * conj (z - x) := by
      rw [mul_conj, normSq_eq_norm_sq, hz]; push_cast; rfl
    rw [inv, q]; field_simp; simp only [map_sub]; ring
  have := congrArg norm e
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hz, norm_sub_rev o z] at this
  exact this

/-- The centre of the image of a circle is the image of the image of `o`, see
geo.inversion.false-centre.witness. -/
lemma circleImage {o x z : ℂ} {r s : ℝ} (ox : o ≠ x) (no : inv x s o ≠ o)
    (zo : z ≠ o) (hz : ‖z - x‖ = s) :
    ‖inv o r z - inv o r (inv x s o)‖ = r ^ 2 * s / (‖o - x‖ * ‖inv x s o - o‖) := by
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr ox)
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr no)
  have c := norm_pos_iff.mpr (sub_ne_zero.mpr zo)
  rw [invDist r zo no, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination r ^ 2 * ‖inv x s o - o‖ * ratio ox hz

lemma lineCircle (hF : Closed F) {a b x p q z : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hx : x ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (n : a ≠ b) (pq : p ≠ q)
    (h₁ : z ∈ (line[ℝ, a, b] : Set ℂ)) (h₂ : ‖z - x‖ = ‖p - q‖) : z ∈ F := by
  have s₀ : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr pq)
  by_cases on : x ∈ (line[ℝ, a, b] : Set ℂ)
  swap
  · -- the mirror image of the circle
    exact move hF hx (mirrorFound hF ha hb hx n on) hp hq hp hq (mirrorNe n on).symm pq pq h₂
      (by rw [← h₂, (bisector n on z).mp h₁])
  obtain ⟨o, ho, off, offK⟩ := offCircle hF (x := x) (r := ‖p - q‖) ha hb n
  have oa : o ≠ a := fun h => off (by rw [h]; exact leftOn n)
  have ox : o ≠ x := fun h => off (h ▸ on)
  have zo : z ≠ o := fun h => off (h ▸ h₁)
  have r₀ : 0 < ‖o - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr oa)
  have x₀ : 0 < ‖o - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ox)
  -- the image `N` of `o` under the inversion in the circle
  have hN := invFound hF hx hp hq ho pq ox
  have No : inv x ‖p - q‖ o ≠ o := by
    intro h
    have := invDist' (o := x) (z := o) (r := ‖p - q‖)
    rw [h, eq_div_iff x₀.ne', ← sq, sq_eq_sq₀ x₀.le s₀.le] at this
    exact offK this
  have N₀ := norm_pos_iff.mpr (sub_ne_zero.mpr No)
  -- the image of the circle: centre `I N`, through `I e`
  have cK := invFound hF ho ho ha hN oa No
  obtain ⟨e, he, ex⟩ := pointOn hF hx hp hq pq
  have eo : e ≠ o := fun h => offK (h ▸ ex)
  have hIe := invFound hF ho ho ha he oa eo
  have rad := circleImage (r := ‖o - a‖) ox No eo ex
  have IeN : inv o ‖o - a‖ e ≠ inv o ‖o - a‖ (inv x ‖p - q‖ o) := by
    rw [← sub_ne_zero, ← norm_pos_iff, rad]; positivity
  -- the image of the line
  have m₁ := mirrorNe n off
  have c₁ := invFound hF ho ho ha (mirrorFound hF ha hb ho n off) oa m₁
  have n₁ := (invNe r₀ m₁).symm
  have key : inv o ‖o - a‖ z ∈ F := by
    refine hF _ ⟨_, _, ⟨_, c₁, o, ho, _, c₁, n₁, rfl⟩, ⟨_, cK, _, hIe, _, cK, IeN, rfl⟩, ?_, ?_, ?_⟩
    · -- `o` is on the image of the line and not on the image of the circle
      intro E
      have : o ∈ sphere (inv o ‖o - a‖ (mirror a b o)) (dist o (inv o ‖o - a‖ (mirror a b o))) :=
        mem_sphere.mpr rfl
      rw [E, mem_sphere_iff_norm, dist_eq_norm, rad, norm_sub_rev, invDist',
        div_eq_div_iff N₀.ne' (by positivity)] at this
      apply offK
      have k : ‖o - a‖ ^ 2 * ‖inv x ‖p - q‖ o - o‖ ≠ 0 := by positivity
      apply mul_left_cancel₀ k
      linear_combination this
    · rw [mem_sphere_iff_norm, dist_eq_norm]; exact (lineImage r₀ n off zo).mp h₁
    · rw [mem_sphere_iff_norm, dist_eq_norm, rad, circleImage ox No zo h₂]
  rw [← invInv r₀ zo]
  exact invFound hF ho ho ha key oa (invNe r₀ zo)

/-! ### Step 7: the conclusion -/

/-- Each move with ruler and compass can be replaced by compass moves. -/
lemma replace (hF : Closed F) {z : ℂ} (h : RulerCompassMove F z) : z ∈ F := by
  obtain ⟨C, D, hC, hD, n, zC, zD⟩ := h
  rcases hC with hC | ⟨a, ha, b, hb, ab, rfl⟩ <;> rcases hD with hD | ⟨c, hc, d, hd, cd, rfl⟩
  · exact hF z ⟨C, D, hC, hD, n, zC, zD⟩
  · obtain ⟨x, hx, p, hp, q, hq, pq, rfl⟩ := hC
    exact lineCircle hF hc hd hx hp hq cd pq zD
      (by rwa [mem_sphere_iff_norm, dist_eq_norm] at zC)
  · obtain ⟨x, hx, p, hp, q, hq, pq, rfl⟩ := hD
    exact lineCircle hF ha hb hx hp hq ab pq zC
      (by rwa [mem_sphere_iff_norm, dist_eq_norm] at zD)
  · exact lineLine hF ha hb hc hd ab cd n zC zD

/-- geo.inversion.mohr-mascheroni.proof. Let `S` have at least two points. Every point that is
constructible from `S` with ruler and compass is constructible from `S` with the compass alone. -/
theorem certificate (S : Set ℂ) (_two : S.Nontrivial) (z : ℂ)
    (h : Constructible RulerCompassMove S z) : Constructible CompassMove S z := by
  obtain ⟨T, hT, hz⟩ := constructible_iff.mp h
  suffices T ⊆ Found S from this hz
  clear hz h
  induction hT with
  | start => exact fun z hz => .inl hz
  | @add T w _ m ih =>
    refine Set.insert_subset ?_ ih
    obtain ⟨C, D, hC, hD, r⟩ := m
    exact replace (foundClosed S)
      ⟨C, D, hC.imp (.mono ih) (.mono ih), hD.imp (.mono ih) (.mono ih), r⟩

end Arche.Lessons.CircleInversion.MohrMascheroni
