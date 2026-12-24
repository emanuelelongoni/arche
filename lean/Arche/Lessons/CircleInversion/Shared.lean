import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Common definitions for the family `geo.inversion`: the extended plane `OnePoint ℂ`, inversion
(`geo.inversion.map`), and oriented circles as vectors (`geo.inversion.oriented`).
-/

noncomputable section
namespace Arche.Lessons.CircleInversion.Shared

open Complex OnePoint
open scoped ComplexConjugate

/-- The extended plane. -/
abbrev Plane := OnePoint ℂ

/-- The circle with centre `a` and radius `s`, as a set of points of the extended plane. -/
def circle (a : ℂ) (s : ℝ) : Set Plane := {z | ∃ x : ℂ, z = x ∧ ‖x - a‖ = s}

/-- The line `Re (conj w * x) = t` together with `∞`. -/
def line (w : ℂ) (t : ℝ) : Set Plane := {z | z = ∞ ∨ ∃ x : ℂ, z = x ∧ (conj w * x).re = t}

def IsCircle (K : Set Plane) : Prop := ∃ a s, 0 < s ∧ K = circle a s
def IsLine (K : Set Plane) : Prop := ∃ w t, w ≠ 0 ∧ K = line w t

/-- Generalised circles: circles of positive radius, and lines with `∞`. -/
def GenCircle (K : Set Plane) : Prop := IsCircle K ∨ IsLine K

/-- Two sets of points touch: they are different and have exactly one common point. It is used
for generalised circles only. -/
def Touch (K L : Set Plane) : Prop := K ≠ L ∧ ∃! z, z ∈ K ∧ z ∈ L

/-- geo.inversion.map: inversion in the circle with centre `c` and radius `r`. -/
def inv (c : ℂ) (r : ℝ) (z : Plane) : Plane :=
  OnePoint.elim z (c : Plane)
    (fun x => if x = c then ∞ else ((c + (r : ℂ) ^ 2 / conj (x - c) : ℂ) : Plane))

/-- geo.inversion.map: inversion in the line `Re (conj w * x) = t` is the reflection. -/
def refl (w : ℂ) (t : ℝ) (z : Plane) : Plane :=
  OnePoint.elim z (∞ : Plane)
    (fun x => ((x - ((2 * ((conj w * x).re - t) / normSq w : ℝ) : ℂ) * w : ℂ) : Plane))

/-- `I` is the inversion in the generalised circle `C`. -/
def InversionIn (C : Set Plane) (I : Plane → Plane) : Prop :=
  (∃ c r, 0 < r ∧ C = circle c r ∧ I = inv c r) ∨
  (∃ w t, w ≠ 0 ∧ C = line w t ∧ I = refl w t)

@[simp] lemma inv_infty (c : ℂ) (r : ℝ) : inv c r ∞ = c := rfl
@[simp] lemma inv_centre (c : ℂ) (r : ℝ) : inv c r c = ∞ := by simp [inv]
lemma inv_coe {c x : ℂ} (r : ℝ) (h : x ≠ c) :
    inv c r x = ((c + (r : ℂ) ^ 2 / conj (x - c) : ℂ) : Plane) := by simp [inv, h]
@[simp] lemma refl_infty (w : ℂ) (t : ℝ) : refl w t ∞ = ∞ := rfl
lemma refl_coe (w : ℂ) (t : ℝ) (x : ℂ) : refl w t x =
    ((x - ((2 * ((conj w * x).re - t) / normSq w : ℝ) : ℂ) * w : ℂ) : Plane) := rfl

@[simp] lemma mem_circle_coe (a x : ℂ) (s : ℝ) : (x : Plane) ∈ circle a s ↔ ‖x - a‖ = s := by
  simp [circle]
@[simp] lemma infty_notMem_circle (a : ℂ) (s : ℝ) : (∞ : Plane) ∉ circle a s := by
  simp [circle, OnePoint.infty_ne_coe]
@[simp] lemma mem_line_coe (w x : ℂ) (t : ℝ) : (x : Plane) ∈ line w t ↔ (conj w * x).re = t := by
  simp [line, OnePoint.coe_ne_infty]
@[simp] lemma infty_mem_line (w : ℂ) (t : ℝ) : (∞ : Plane) ∈ line w t := by simp [line]

lemma inv_involutive (c : ℂ) {r : ℝ} (hr : 0 < r) : Function.Involutive (inv c r) := by
  intro z
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    by_cases h : x = c
    · simp [h]
    have h1 : conj (x - c) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr h)
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have h2 : c + (r : ℂ) ^ 2 / conj (x - c) ≠ c := by
      rw [Ne, add_eq_left]; exact div_ne_zero (pow_ne_zero 2 hr') h1
    rw [inv_coe r h, inv_coe r h2, OnePoint.coe_eq_coe]
    have h3 : x - c ≠ 0 := sub_ne_zero.mpr h
    rw [add_sub_cancel_left, map_div₀, conj_conj, map_pow, conj_ofReal]
    field_simp
    ring

lemma touch_symm {K L : Set Plane} (h : Touch K L) : Touch L K :=
  ⟨h.1.symm, by simpa only [and_comm] using h.2⟩

lemma touch_image {f : Plane → Plane} (hf : Function.Bijective f) {K L : Set Plane} :
    Touch (f '' K) (f '' L) ↔ Touch K L := by
  unfold Touch
  rw [Ne, Ne, hf.1.image_injective.eq_iff]
  refine and_congr_right fun _ => ?_
  rw [hf.existsUnique_iff]
  simp only [hf.1.mem_set_image]

/-! ### The vector space of oriented circles, geo.inversion.oriented -/

/-- The space `ℝ × ℂ × ℝ` of triples `(k, w, m)`. -/
abbrev E := ℝ × ℂ × ℝ

def form (u v : E) : ℝ := (u.2.1 * conj v.2.1).re - (u.1 * v.2.2 + v.1 * u.2.2) / 2

lemma form_eq (u v : E) : form u v =
    u.2.1.re * v.2.1.re + u.2.1.im * v.2.1.im - (u.1 * v.2.2 + v.1 * u.2.2) / 2 := by
  simp [form]

lemma form_comm (u v : E) : form u v = form v u := by simp only [form_eq]; ring
lemma form_add_left (u v x : E) : form (u + v) x = form u x + form v x := by
  simp [form_eq]; ring
lemma form_add_right (u v x : E) : form x (u + v) = form x u + form x v := by
  simp [form_eq]; ring
lemma form_sub_left (u v x : E) : form (u - v) x = form u x - form v x := by
  simp [form_eq]; ring
lemma form_sub_right (u v x : E) : form x (u - v) = form x u - form x v := by
  simp [form_eq]; ring
lemma form_smul_left (t : ℝ) (u x : E) : form (t • u) x = t * form u x := by
  simp [form_eq]; ring
lemma form_smul_right (t : ℝ) (u x : E) : form x (t • u) = t * form x u := by
  simp [form_eq]; ring
lemma form_neg_left (u x : E) : form (-u) x = -form u x := by simp [form_eq]; ring
lemma form_neg_right (u x : E) : form x (-u) = -form x u := by simp [form_eq]; ring

lemma E_ext {u v : E} (h1 : u.1 = v.1) (h2 : u.2.1.re = v.2.1.re) (h3 : u.2.1.im = v.2.1.im)
    (h4 : u.2.2 = v.2.2) : u = v :=
  Prod.ext h1 (Prod.ext (Complex.ext h2 h3) h4)

/-- The vector of a point. -/
def p (z : Plane) : E := OnePoint.elim z ((0, 0, 1) : E) (fun x => (1, x, normSq x))

@[simp] lemma p_infty : p ∞ = (0, 0, 1) := rfl
@[simp] lemma p_coe (x : ℂ) : p x = (1, x, normSq x) := rfl

lemma p_ne_zero (z : Plane) : p z ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => simp [Prod.ext_iff]
  | coe x => simp [Prod.ext_iff]

lemma form_p_coe (v : E) (x : ℂ) : form v (p x) =
    -(v.1 * (x.re ^ 2 + x.im ^ 2) - 2 * (v.2.1.re * x.re + v.2.1.im * x.im) + v.2.2) / 2 := by
  simp [form_eq, normSq_apply]; ring
lemma form_p_infty (v : E) : form v (p ∞) = -v.1 / 2 := by simp [form_eq]; ring

lemma form_p_p (x y : ℂ) : form (p x) (p y) = -(‖x - y‖ ^ 2) / 2 := by
  rw [form_p_coe, ← normSq_eq_norm_sq]; simp [normSq_apply]; ring

lemma form_p_self (z : Plane) : form (p z) (p z) = 0 := by
  induction z using OnePoint.rec with
  | infty => simp [form_eq]
  | coe x => rw [form_p_p]; simp

lemma form_p_nonpos (z y : Plane) : form (p z) (p y) ≤ 0 := by
  induction z using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => simp [form_eq]
    | coe y => rw [form_comm, form_p_infty]; norm_num
  | coe x => induction y using OnePoint.rec with
    | infty => rw [form_p_infty]; norm_num
    | coe y => rw [form_p_p]; nlinarith [sq_nonneg ‖x - y‖]

lemma form_p_eq_zero {z y : Plane} : form (p z) (p y) = 0 ↔ z = y := by
  refine ⟨fun h => ?_, fun h => h ▸ form_p_self z⟩
  induction z using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => rfl
    | coe y => rw [form_comm, form_p_infty] at h; norm_num at h
  | coe x => induction y using OnePoint.rec with
    | infty => rw [form_p_infty] at h; norm_num at h
    | coe y =>
      rw [form_p_p] at h
      have : ‖x - y‖ ^ 2 = 0 := by linarith
      rw [sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))]

def Oriented (v : E) : Prop := form v v = 1

/-- The circle of a vector. -/
def K (v : E) : Set Plane := {z | form v (p z) = 0}
/-- The interior of a vector. -/
def D (v : E) : Set Plane := {z | 0 < form v (p z)}

@[simp] lemma mem_K (v : E) (z : Plane) : z ∈ K v ↔ form v (p z) = 0 := Iff.rfl
@[simp] lemma mem_D (v : E) (z : Plane) : z ∈ D v ↔ 0 < form v (p z) := Iff.rfl

lemma K_neg (v : E) : K (-v) = K v := by ext z; simp [form_neg_left]
lemma mem_D_neg (v : E) (z : Plane) : z ∈ D (-v) ↔ form v (p z) < 0 := by simp [form_neg_left]

lemma oriented_neg {v : E} (h : Oriented v) : Oriented (-v) := by
  simpa [Oriented, form_neg_left, form_neg_right] using h

lemma oriented_iff (v : E) : Oriented v ↔ v.2.1.re ^ 2 + v.2.1.im ^ 2 - v.1 * v.2.2 = 1 := by
  rw [Oriented, form_eq]; constructor <;> intro h <;> linarith

/-- The oriented circle with centre `a`, radius `s` and the open disc as interior. For a
negative `s` it is the circle of radius `|s|` with the outside as interior. -/
def vec (a : ℂ) (s : ℝ) : E := (1 / s, (1 / s : ℝ) • a, (normSq a - s ^ 2) / s)

lemma vec_oriented (a : ℂ) {s : ℝ} (hs : s ≠ 0) : Oriented (vec a s) := by
  rw [oriented_iff]; simp [vec, normSq_apply]; field_simp; ring

lemma form_vec_p (a x : ℂ) {s : ℝ} (hs : s ≠ 0) :
    form (vec a s) (p x) = (s ^ 2 - ‖x - a‖ ^ 2) / (2 * s) := by
  rw [form_p_coe, ← normSq_eq_norm_sq]; simp [vec, normSq_apply]; field_simp; ring

lemma K_vec (a : ℂ) {s : ℝ} (hs : 0 < s) : K (vec a s) = circle a s := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [-p_infty, form_p_infty, vec, hs.ne']
  | coe x =>
    rw [mem_K, form_vec_p a x hs.ne', mem_circle_coe, div_eq_zero_iff,
      or_iff_left (by positivity), sub_eq_zero, eq_comm,
      pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero]

lemma mem_D_vec_coe (a x : ℂ) {s : ℝ} (hs : 0 < s) : (x : Plane) ∈ D (vec a s) ↔ ‖x - a‖ < s := by
  rw [mem_D, form_vec_p a x hs.ne', div_pos_iff_of_pos_right (by positivity), sub_pos,
    pow_lt_pow_iff_left₀ (norm_nonneg _) hs.le two_ne_zero]

lemma infty_notMem_D_vec (a : ℂ) {s : ℝ} (hs : 0 < s) : (∞ : Plane) ∉ D (vec a s) := by
  rw [mem_D, form_p_infty]; simp only [vec, not_lt]
  have : 0 < 1 / s := by positivity
  linarith

lemma vec_of_pos {v : E} (h : Oriented v) (hk : v.1 ≠ 0) :
    vec ((1 / v.1 : ℝ) • v.2.1) (1 / v.1) = v := by
  rw [oriented_iff] at h
  apply E_ext <;> simp [vec, normSq_apply] <;> field_simp
  linarith

lemma K_line {v : E} (hk : v.1 = 0) : K v = line v.2.1 (v.2.2 / 2) := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [-p_infty, form_p_infty, hk]
  | coe x =>
    rw [mem_K, form_p_coe, mem_line_coe, hk]
    simp only [mul_re, conj_re, conj_im]
    constructor <;> intro h <;> linarith

/-- The three cases of geo.inversion.oriented. -/
lemma K_circle {v : E} (h : Oriented v) (hk : v.1 ≠ 0) :
    K v = circle ((1 / v.1 : ℝ) • v.2.1) (1 / |v.1|) := by
  rcases lt_or_gt_of_ne hk with hn | hp
  · have hk' : (-v).1 ≠ 0 := by simpa using hk
    rw [← K_neg, ← vec_of_pos (oriented_neg h) hk', K_vec _ (by simpa using hn), abs_of_neg hn]
    simp
  · conv_lhs => rw [← vec_of_pos h hk]
    rw [K_vec _ (by positivity), abs_of_pos hp]

lemma K_genCircle {v : E} (h : Oriented v) : GenCircle (K v) := by
  by_cases hk : v.1 = 0
  · refine Or.inr ⟨_, _, ?_, K_line hk⟩
    rintro h0
    rw [oriented_iff, hk, h0] at h
    norm_num at h
  · exact Or.inl ⟨_, _, by positivity, K_circle h hk⟩

/-- Every generalised circle is the circle of an oriented circle. -/
lemma exists_oriented {C : Set Plane} (h : GenCircle C) : ∃ v, Oriented v ∧ K v = C := by
  rcases h with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · exact ⟨vec a s, vec_oriented a hs.ne', K_vec a hs⟩
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hn2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    refine ⟨(0, (1 / ‖w‖ : ℝ) • w, 2 * t / ‖w‖), ?_, ?_⟩
    · rw [oriented_iff]; simp
      field_simp
      linarith
    · rw [K_line rfl]
      ext z
      induction z using OnePoint.rec with
      | infty => simp
      | coe x =>
        rw [mem_line_coe, mem_line_coe]
        rw [real_smul, map_mul, conj_ofReal, mul_assoc, re_ofReal_mul]
        constructor
        · intro h; field_simp at h; linarith
        · intro h; field_simp; linarith

/-- If all finite points of `K v` lie on `K u`, then `u` is a multiple of `v`. -/
lemma multiple_of_subset {v u : E} (hv : Oriented v)
    (h : ∀ x : ℂ, (x : Plane) ∈ K v → (x : Plane) ∈ K u) : ∃ t : ℝ, u = t • v := by
  by_cases hk : v.1 = 0
  · rw [oriented_iff, hk] at hv
    have key : ∀ t : ℝ, u.1 * ((v.2.2 / 2 * v.2.1.re - t * v.2.1.im) ^ 2
        + (v.2.2 / 2 * v.2.1.im + t * v.2.1.re) ^ 2)
        - 2 * (u.2.1.re * (v.2.2 / 2 * v.2.1.re - t * v.2.1.im)
        + u.2.1.im * (v.2.2 / 2 * v.2.1.im + t * v.2.1.re)) + u.2.2 = 0 := by
      intro t
      have := h ⟨v.2.2 / 2 * v.2.1.re - t * v.2.1.im, v.2.2 / 2 * v.2.1.im + t * v.2.1.re⟩ (by
        rw [mem_K, form_p_coe, hk]; dsimp only; linear_combination (v.2.2 / 2) * hv)
      rw [mem_K, form_p_coe] at this
      dsimp only at this
      linarith
    have k0 := key 0
    have k1 := key 1
    have k2 := key (-1)
    have a0 : u.1 = 0 := by linear_combination (k1 + k2 - 2 * k0) / 2 - u.1 * hv
    rw [a0] at k0 k1 k2
    have a1 : u.2.1.im * v.2.1.re = u.2.1.re * v.2.1.im := by linear_combination (k2 - k1) / 4
    refine ⟨u.2.1.re * v.2.1.re + u.2.1.im * v.2.1.im, E_ext ?_ ?_ ?_ ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_smul, re_ofReal_mul,
        im_ofReal_mul]
    · rw [a0, hk]; ring
    · linear_combination -u.2.1.re * hv - v.2.1.im * a1
    · linear_combination -u.2.1.im * hv + v.2.1.re * a1
    · linear_combination k0
  · obtain ⟨a, s, hs, e⟩ : ∃ (a : ℂ) (s : ℝ), s ≠ 0 ∧ v = vec a s :=
      ⟨_, _, by simpa using hk, (vec_of_pos hv hk).symm⟩
    subst e
    have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = s ^ 2 → u.1 * ((a.re + x) ^ 2 + (a.im + y) ^ 2)
        - 2 * (u.2.1.re * (a.re + x) + u.2.1.im * (a.im + y)) + u.2.2 = 0 := by
      intro x y hxy
      have := h ⟨a.re + x, a.im + y⟩ (by
        rw [mem_K, form_vec_p a _ hs, ← normSq_eq_norm_sq, normSq_apply]
        simp only [sub_re, sub_im, add_sub_cancel_left]
        rw [show s ^ 2 - (x * x + y * y) = 0 by linarith, zero_div])
      rw [mem_K, form_p_coe] at this
      dsimp only at this
      linarith
    have k1 := key s 0 (by ring)
    have k2 := key (-s) 0 (by ring)
    have k3 := key 0 s (by ring)
    have k4 := key 0 (-s) (by ring)
    have a1 : u.2.1.re = u.1 * a.re := by
      apply mul_left_cancel₀ hs; linear_combination (k2 - k1) / 4
    have a2 : u.2.1.im = u.1 * a.im := by
      apply mul_left_cancel₀ hs; linear_combination (k4 - k3) / 4
    refine ⟨s * u.1, E_ext ?_ ?_ ?_ ?_⟩ <;>
      simp only [vec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_smul, re_ofReal_mul,
        im_ofReal_mul, normSq_apply]
    · field_simp
    · rw [a1]; field_simp
    · rw [a2]; field_simp
    · field_simp
      rw [a1, a2] at k1
      rw [a1, a2] at k2
      linear_combination (k1 + k2) / 2

/-- Exactly the two vectors `v` and `-v` have the circle `K v`. -/
lemma eq_or_neg_of_subset {v u : E} (hv : Oriented v) (hu : Oriented u)
    (h : ∀ x : ℂ, (x : Plane) ∈ K v → (x : Plane) ∈ K u) : u = v ∨ u = -v := by
  obtain ⟨t, rfl⟩ := multiple_of_subset hv h
  unfold Oriented at hu hv
  rw [form_smul_left, form_smul_right, hv] at hu
  rcases mul_self_eq_one_iff.mp (by linarith : t * t = 1) with rfl | rfl
  · left; simp
  · right; simp

lemma K_eq_iff {v u : E} (hv : Oriented v) (hu : Oriented u) : K v = K u ↔ u = v ∨ u = -v := by
  refine ⟨fun h => eq_or_neg_of_subset hv hu fun x hx => h ▸ hx, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · rw [K_neg]

/-- A circle determines its centre and its radius. -/
lemma circle_inj {a b : ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : circle a s = circle b t) :
    a = b ∧ s = t := by
  rw [← K_vec a hs, ← K_vec b ht, K_eq_iff (vec_oriented a hs.ne') (vec_oriented b ht.ne')] at h
  have pos1 : 0 < 1 / s := by positivity
  have pos2 : 0 < 1 / t := by positivity
  rcases h with h | h
  · have h1 : 1 / t = 1 / s := congrArg Prod.fst h
    have h2 : (1 / t : ℝ) • b = (1 / s : ℝ) • a := congrArg (fun v : E => v.2.1) h
    have h3 : s = t := by simpa using h1.symm
    rw [h1] at h2
    exact ⟨(smul_right_injective ℂ pos1.ne' h2).symm, h3⟩
  · have h1 : 1 / t = -(1 / s) := congrArg Prod.fst h
    linarith

end Arche.Lessons.CircleInversion.Shared
end
