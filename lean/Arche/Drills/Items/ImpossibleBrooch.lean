import Arche.Lessons.PlaneGeometry.FiniteGroup

set_option autoImplicit false

namespace Arche.Drills.Items.ImpossibleBrooch

/-!
Certificates for the drills of `library/drills/dev.geo.motions.centre.impossible-brooch.yaml`.

The model of the Euclidean plane is `ℂ` with its distance: the point `(x, y)` is `⟨x, y⟩`, that is,
`x + y i`. Angles are in radians and count against the clock, so `120°` is `2 * π / 3`. A map of the
plane that keeps distances is an element of the group `ℂ ≃ᵢ ℂ`, and `g * h` does `h` first.
A figure is any set of points.
-/

open Complex
open scoped ComplexConjugate Real

noncomputable section

/-! ### The maps -/

/-- The arrow of length `1` in the direction `θ`. -/
def e (θ : ℝ) : ℂ := exp (θ * I)

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_neg_mul (a : ℝ) : e (-a) * e a = 1 := by rw [← e_add, neg_add_cancel, e_zero]

theorem e_mul_neg (a : ℝ) : e a * e (-a) = 1 := by rw [mul_comm, e_neg_mul]

theorem norm_e (a : ℝ) : ‖e a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem e_ne_zero (a : ℝ) : e a ≠ 0 := Complex.exp_ne_zero _

theorem conj_e (a : ℝ) : conj (e a) = e (-a) := by
  simp only [e, ← Complex.exp_conj]; simp

theorem e_pi : e π = -1 := Complex.exp_pi_mul_I

theorem e_half : e (π / 2) = I := by
  rw [e]; push_cast; exact Complex.exp_pi_div_two_mul_I

theorem e_neg_half : e (-(π / 2)) = -I := by rw [← conj_e, e_half, conj_I]

theorem e_two_pi : e (2 * π) = 1 := by rw [two_mul, e_add, e_pi]; ring

theorem e_nat (n : ℕ) (a : ℝ) : e (n * a) = e a ^ n := by
  rw [e, e, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

theorem e_ne_one {a : ℝ} (h0 : 0 < a) (h1 : a < 2 * π) : e a ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h2 : (a : ℂ) = n * (2 * π) := mul_right_cancel₀ I_ne_zero (by rw [hn]; ring)
  have h3 : a = n * (2 * π) := by exact_mod_cast h2
  have hp := Real.pi_pos
  have a1 : (0 : ℝ) < n := by by_contra hc; nlinarith
  have a2 : (n : ℝ) < 1 := by by_contra hc; nlinarith
  have b1 : 0 < n := by exact_mod_cast a1
  have b2 : n < 1 := by exact_mod_cast a2
  omega

theorem eq_e {a : ℂ} (h : ‖a‖ = 1) : a = e (arg a) := by
  have := Complex.norm_mul_exp_arg_mul_I a
  rw [h] at this
  simpa [e] using this.symm

/-- The turn by the angle `θ` about the point `c`, against the clock. -/
def turn (θ : ℝ) (c : ℂ) : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.mk' (fun z => c + e θ * (z - c)) (fun z => c + e (-θ) * (z - c))
    (fun z => by linear_combination (z - c) * e_mul_neg θ)
    (Isometry.of_dist_eq fun z w => by
      rw [dist_eq_norm, dist_eq_norm, show c + e θ * (z - c) - (c + e θ * (w - c)) = e θ * (z - w) by
        ring, norm_mul, norm_e, one_mul])

theorem turn_apply (θ : ℝ) (c z : ℂ) : turn θ c z = c + e θ * (z - c) := rfl

/-- The shift by the vector `v`. -/
def shift (v : ℂ) : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight v

theorem shift_apply (v z : ℂ) : shift v z = z + v := rfl

/-- The line through the point `c` with the direction `φ`. -/
def line (φ : ℝ) (c : ℂ) : Set ℂ := {z | ∃ t : ℝ, z = c + t * e φ}

/-- The reflection in the line through `c` with the direction `φ`. See `mirror_spec`. -/
def mirror (φ : ℝ) (c : ℂ) : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.mk' (fun z => c + e (2 * φ) * conj (z - c)) (fun z => c + e (2 * φ) * conj (z - c))
    (fun z => by
      simp only [add_sub_cancel_left, map_mul, conj_conj, conj_e]
      linear_combination (z - c) * e_mul_neg (2 * φ))
    (Isometry.of_dist_eq fun z w => by
      rw [dist_eq_norm, dist_eq_norm, show c + e (2 * φ) * conj (z - c) -
        (c + e (2 * φ) * conj (w - c)) = e (2 * φ) * conj (z - w) by simp only [map_sub]; ring,
        norm_mul, norm_e, one_mul, Complex.norm_conj])

theorem mirror_apply (φ : ℝ) (c z : ℂ) : mirror φ c z = c + e (2 * φ) * conj (z - c) := rfl

theorem mirror_mirror (φ : ℝ) (c z : ℂ) : mirror φ c (mirror φ c z) = z := by
  simp only [mirror_apply, add_sub_cancel_left, map_mul, conj_conj, conj_e]
  linear_combination (z - c) * e_mul_neg (2 * φ)

theorem mirror_fix (φ : ℝ) (c z : ℂ) : mirror φ c z = z ↔ z ∈ line φ c := by
  have h2 : e (2 * φ) = e φ * e φ := by rw [two_mul, e_add]
  have h1 := e_mul_neg φ
  rw [mirror_apply, h2]
  constructor
  · intro h
    have hr : conj (e (-φ) * (z - c)) = e (-φ) * (z - c) := by
      rw [map_mul, conj_e, neg_neg]
      linear_combination e (-φ) * h - e φ * conj (z - c) * h1
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 hr
    exact ⟨t, by linear_combination e φ * ht - (z - c) * h1⟩
  · rintro ⟨t, rfl⟩
    simp only [add_sub_cancel_left, map_mul, conj_ofReal, conj_e]
    linear_combination t * e φ * h1

/-- `mirror φ c` is the reflection in the line: it leaves alone exactly the points of the line, the
midpoint of a point and its image lies on the line, and the arrow between them is at a right angle to
the line. -/
theorem mirror_spec (φ : ℝ) (c z : ℂ) :
    (mirror φ c z = z ↔ z ∈ line φ c) ∧ (z + mirror φ c z) / 2 ∈ line φ c ∧
    ((mirror φ c z - z) * conj (e φ)).re = 0 := by
  refine ⟨mirror_fix φ c z, ?_, ?_⟩
  · rw [← mirror_fix]
    simp only [mirror_apply, map_sub, map_add, map_div₀, map_mul, conj_conj, conj_e, map_ofNat]
    linear_combination (z - c) / 2 * e_mul_neg (2 * φ)
  · have h : (mirror φ c z - z) * conj (e φ) =
        conj ((z - c) * conj (e φ)) - (z - c) * conj (e φ) := by
      have h2 : e (2 * φ) = e φ * e φ := by rw [two_mul, e_add]
      rw [mirror_apply, h2, map_mul, conj_conj, conj_e]
      linear_combination e φ * conj (z - c) * e_mul_neg φ
    rw [h, sub_re, conj_re, sub_self]

/-- `f` is a shift. The map that moves nothing is the shift by `0`. -/
def IsShift (f : ℂ → ℂ) : Prop := ∃ v, f = shift v

/-- `f` is a turn about some point. The map that moves nothing is a turn by `0`. -/
def IsTurn (f : ℂ → ℂ) : Prop := ∃ θ c, f = turn θ c

/-- `f` is the reflection in some line. -/
def IsReflection (f : ℂ → ℂ) : Prop := ∃ φ c, f = mirror φ c

/-- `f` is a glide: the reflection in a line, followed by a shift along this line that is not `0`. -/
def IsGlide (f : ℂ → ℂ) : Prop := ∃ (φ : ℝ) (c : ℂ) (t : ℝ), t ≠ 0 ∧
  f = fun z => shift (t * e φ) (mirror φ c z)

/-! ### Tools for the maps -/

/-- A map that turns the plane over is not one that does not. -/
theorem not_both {a b a' b' : ℂ} (ha : a ≠ 0) (h : ∀ z : ℂ, a * z + b = a' * conj z + b') : False := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h I
  simp only [map_zero, map_one, conj_I] at h0 h1 h2
  have h3 : 2 * I * a = 0 := by linear_combination h2 + I * h1 - (1 + I) * h0
  simp [ha] at h3

theorem turn_ne_mirror (θ : ℝ) (c : ℂ) (φ : ℝ) (d : ℂ) (h : (turn θ c : ℂ → ℂ) = mirror φ d) :
    False :=
  not_both (e_ne_zero θ) (b := c - e θ * c) (a' := e (2 * φ)) (b' := d - e (2 * φ) * conj d)
    fun z => by
      have := congrFun h z
      simp only [turn_apply, mirror_apply, map_sub] at this
      linear_combination this

/-- A map `z ↦ e(θ) z + b` with a true turn `e(θ)` is the turn about its only fixed point. -/
theorem eq_turn {θ : ℝ} (h : e θ ≠ 1) (b z : ℂ) : e θ * z + b = turn θ (b / (1 - e θ)) z := by
  have h' : 1 - e θ ≠ 0 := sub_ne_zero.2 h.symm
  rw [turn_apply]
  field_simp
  ring

theorem turn_fix {θ : ℝ} (h : e θ ≠ 1) {c z : ℂ} : turn θ c z = z ↔ z = c := by
  rw [turn_apply]
  constructor
  · intro h1
    have : (e θ - 1) * (z - c) = 0 := by linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h))
  · rintro rfl; ring

/-- Every map that keeps distances is `z ↦ a z + b` or `z ↦ a conj(z) + b` with `|a| = 1`. -/
theorem forms (g : ℂ ≃ᵢ ℂ) :
    (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z, g z = a * z + g 0) ∨ ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z, g z = a * conj z + g 0 := by
  have h (z : ℂ) : g z = Lessons.PlaneGeometry.FiniteGroup.lin g z + g 0 := by
    simpa using Lessons.PlaneGeometry.FiniteGroup.affine g z 0
  rcases Lessons.PlaneGeometry.FiniteGroup.dichotomy (Lessons.PlaneGeometry.FiniteGroup.lin g) with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · exact .inl ⟨a, a.norm_coe, fun z => by rw [h, ha, rotation_apply]⟩
  · exact .inr ⟨a, a.norm_coe, fun z => by rw [h, ha]⟩

/-- A map that keeps distances and leaves `c` alone is a turn about `c` or the reflection in a line
through `c`. -/
theorem of_fixed {g : ℂ ≃ᵢ ℂ} {c : ℂ} (hc : g c = c) :
    (∃ θ, g = turn θ c) ∨ ∃ φ, g = mirror φ c := by
  rcases forms g with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · refine .inl ⟨arg a, IsometryEquiv.ext fun z => ?_⟩
    rw [turn_apply, ← eq_e ha]
    linear_combination h z - h c + hc
  · refine .inr ⟨arg a / 2, IsometryEquiv.ext fun z => ?_⟩
    rw [mirror_apply, mul_div_cancel₀ _ two_ne_zero, ← eq_e ha, map_sub]
    linear_combination h z - h c + hc

theorem turn_mul (a b : ℝ) (c : ℂ) : turn a c * turn b c = turn (a + b) c :=
  IsometryEquiv.ext fun z => by
    rw [IsometryEquiv.mul_apply]; simp only [turn_apply, e_add]; ring

theorem turn_zero (c : ℂ) : turn 0 c = 1 :=
  IsometryEquiv.ext fun z => by rw [turn_apply, e_zero]; simp

theorem turn_inv (a : ℝ) (c : ℂ) : (turn a c)⁻¹ = turn (-a) c :=
  inv_eq_of_mul_eq_one_left (by rw [turn_mul, neg_add_cancel, turn_zero])

theorem turn_pow (a : ℝ) (c : ℂ) (n : ℕ) : turn a c ^ n = turn (n * a) c := by
  induction n with
  | zero => simp [turn_zero]
  | succ n ih => rw [pow_succ, ih, turn_mul]; congr 1; push_cast; ring

theorem mirror_mul (φ ψ : ℝ) (c : ℂ) : mirror ψ c * mirror φ c = turn (2 * (ψ - φ)) c :=
  IsometryEquiv.ext fun z => by
    rw [IsometryEquiv.mul_apply]
    simp only [mirror_apply, turn_apply, add_sub_cancel_left, map_mul, conj_conj, conj_e,
      show 2 * (ψ - φ) = 2 * ψ + -(2 * φ) by ring, e_add]
    ring

/-- Do two turns, and undo both: a shift is left. It is not `0` if the centres are different and both
turns move something. -/
theorem round {α β : ℝ} {c d : ℂ} (hα : e α ≠ 1) (hβ : e β ≠ 1) (hcd : c ≠ d) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ z, turn (-β) d (turn (-α) c (turn β d (turn α c z))) = z + v := by
  refine ⟨e (-β) * e (-α) * ((d - c) * (1 - e α) * (1 - e β)), ?_, fun z => ?_⟩
  · exact mul_ne_zero (mul_ne_zero (e_ne_zero _) (e_ne_zero _)) (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.2 hcd.symm) (sub_ne_zero.2 hα.symm)) (sub_ne_zero.2 hβ.symm))
  · have h1 := e_mul_neg α
    have h2 := e_mul_neg β
    simp only [turn_apply]
    generalize e α = a at *
    generalize e (-α) = a' at *
    generalize e β = b at *
    generalize e (-β) = b' at *
    linear_combination (b * b' * (z - d) + b' * (d - c)) * h1 + (z - d) * h2

theorem not_commute {α β : ℝ} {c d : ℂ} (hα : e α ≠ 1) (hβ : e β ≠ 1) (hcd : c ≠ d) :
    ¬ Commute (turn α c) (turn β d) := by
  intro h
  have := DFunLike.congr_fun h.eq 0
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply] at this
  simp only [turn_apply] at this
  have h0 : (d - c) * (1 - e α) * (1 - e β) = 0 := by linear_combination -this
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hcd.symm) (sub_ne_zero.2 hα.symm))
    (sub_ne_zero.2 hβ.symm) h0

/-! ### Figures and their symmetries -/

theorem image_iff {F : Set ℂ} {g : ℂ ≃ᵢ ℂ} : g '' F = F ↔ ∀ z, g z ∈ F ↔ z ∈ F := by
  constructor
  · intro h z
    conv_lhs => rw [← h]
    exact g.injective.mem_set_image
  · intro h
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (h w).2 hw
    · intro hz
      exact ⟨g.symm z, (h _).1 (by rwa [g.apply_symm_apply]), g.apply_symm_apply z⟩

/-- The symmetries of a figure: the maps of the plane that keep distances and send it onto itself. -/
def Sym (F : Set ℂ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {g | g '' F = F}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    rw [Set.mem_ofPred_eq, image_iff] at *
    intro z
    rw [IsometryEquiv.mul_apply, hg, hh]
  inv_mem' := by
    intro g hg
    rw [Set.mem_ofPred_eq, image_iff] at *
    intro z
    rw [← hg, IsometryEquiv.apply_inv_self]

theorem mem_Sym {F : Set ℂ} {g : ℂ ≃ᵢ ℂ} : g ∈ Sym F ↔ ∀ z, g z ∈ F ↔ z ∈ F := image_iff

/-- The turns in a group of maps, the one by `0` included. -/
def turnsOf (H : Subgroup (ℂ ≃ᵢ ℂ)) : Set (ℂ ≃ᵢ ℂ) := {g | g ∈ H ∧ IsTurn g}

/-- The reflections in a group of maps. -/
def reflectionsOf (H : Subgroup (ℂ ≃ᵢ ℂ)) : Set (ℂ ≃ᵢ ℂ) := {g | g ∈ H ∧ IsReflection g}

theorem shift_pow (v z : ℂ) (n : ℕ) : (shift v ^ n) z = z + n * v := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, IsometryEquiv.mul_apply, ih, shift_apply]; push_cast; ring

/-- A figure with at least one point and a shift that is not `0` is not bounded. -/
theorem unbounded {F : Set ℂ} (hF : F.Nonempty) {v : ℂ} (hv : v ≠ 0) (h : shift v ∈ Sym F) :
    ¬ Bornology.IsBounded F := by
  intro hb
  obtain ⟨x, hx⟩ := hF
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖x‖) / ‖v‖)
  have h1 := hR _ ((mem_Sym.1 ((Sym F).pow_mem h n) x).2 hx)
  rw [shift_pow] at h1
  have h2 := norm_sub_le (x + n * v) x
  rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at h2
  rw [div_lt_iff₀ (norm_pos_iff.2 hv)] at hn
  linarith

/-- A group with a shift that is not `0` is infinite. -/
theorem infinite {H : Subgroup (ℂ ≃ᵢ ℂ)} {v : ℂ} (hv : v ≠ 0) (h : shift v ∈ H) : ¬ Finite H := by
  intro hf
  refine not_injective_infinite_finite (fun n : ℕ => (⟨shift v ^ n, H.pow_mem h n⟩ : H)) ?_
  intro m n hmn
  have := DFunLike.congr_fun (congrArg Subtype.val hmn) 0
  simp only [shift_pow, zero_add] at this
  exact_mod_cast mul_right_cancel₀ hv this

theorem shift_mem {α β : ℝ} {c d : ℂ} (hα : e α ≠ 1) (hβ : e β ≠ 1) (hcd : c ≠ d)
    {H : Subgroup (ℂ ≃ᵢ ℂ)} (h1 : turn α c ∈ H) (h2 : turn β d ∈ H) : ∃ v ≠ 0, shift v ∈ H := by
  obtain ⟨v, hv, h⟩ := round hα hβ hcd
  refine ⟨v, hv, ?_⟩
  have : shift v = (turn β d)⁻¹ * ((turn α c)⁻¹ * (turn β d * turn α c)) := by
    rw [turn_inv, turn_inv]; exact IsometryEquiv.ext fun z => (h z).symm
  rw [this]
  exact H.mul_mem (H.inv_mem h2) (H.mul_mem (H.inv_mem h1) (H.mul_mem h2 h1))

/-- If a figure has a turn about `c` and a reflection, then it has the turn backwards about the mirror
image of `c`. -/
theorem image_turn (θ φ : ℝ) (c d : ℂ) :
    mirror φ d * turn θ c * mirror φ d = turn (-θ) (mirror φ d c) :=
  IsometryEquiv.ext fun z => by
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply]
    simp only [mirror_apply, turn_apply, map_mul, map_sub, map_add, conj_conj, conj_e]
    linear_combination (e (-θ) * (z - d)) * e_mul_neg (2 * φ)

/-- The corners of a regular polygon with `n` corners at the distance `1` from its centre `c`. One
corner lies in the direction `φ`. -/
def polygon (n : ℕ) (c : ℂ) (φ : ℝ) : Set ℂ := {z | (z - c) ^ n = e φ ^ n}

theorem polygon_bounded {n : ℕ} (hn : n ≠ 0) (c : ℂ) (φ : ℝ) :
    (polygon n c φ).Nonempty ∧ Bornology.IsBounded (polygon n c φ) := by
  refine ⟨⟨c + e φ, by simp [polygon]⟩, (Metric.isBounded_closedBall (x := c) (r := 1)).subset ?_⟩
  intro z hz
  have h := congrArg norm (show (z - c) ^ n = e φ ^ n from hz)
  rw [norm_pow, norm_pow, norm_e, one_pow] at h
  rw [Metric.mem_closedBall, dist_eq_norm, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h]

theorem polygon_turn {n : ℕ} (c : ℂ) (φ : ℝ) {θ : ℝ} (h : e θ ^ n = 1) :
    turn θ c ∈ Sym (polygon n c φ) := by
  refine mem_Sym.2 fun z => ?_
  simp only [polygon, Set.mem_ofPred_eq, turn_apply, add_sub_cancel_left, mul_pow, h, one_mul]

theorem polygon_mirror {n : ℕ} (c : ℂ) (φ : ℝ) : mirror φ c ∈ Sym (polygon n c φ) := by
  have key (w : ℂ) (h : w ^ n = e φ ^ n) : (e (2 * φ) * conj w) ^ n = e φ ^ n := by
    rw [mul_pow, ← map_pow, h, map_pow, conj_e, ← mul_pow, two_mul, e_add, mul_assoc, e_mul_neg,
      mul_one]
  refine mem_Sym.2 fun z => ⟨fun h => ?_, fun h => ?_⟩
  · have := key _ h
    have h2 := mirror_mirror φ c z
    rw [mirror_apply φ c (mirror φ c z)] at h2
    rwa [show e (2 * φ) * conj (mirror φ c z - c) = z - c by linear_combination h2] at this
  · have := key _ h
    simpa [polygon, mirror_apply] using this

/-! ### Two turns -/

/-- `quarter-and-half`: the four moves together are the shift by `(2, 2)`, and by no other vector. The
way of `(0, 0)` is `(0, 0)`, `(2, 0)`, `(0, -2)`, `(2, 2)`. -/
theorem quarter_and_half :
    (∀ v : ℂ, (∀ z, turn π 1 (turn (-(π / 2)) 0 (turn π 1 (turn (π / 2) 0 z))) = z + v) ↔
      v.re = 2 ∧ v.im = 2) ∧
    turn (π / 2) 0 0 = 0 ∧ turn π 1 0 = ⟨2, 0⟩ ∧ turn (-(π / 2)) 0 ⟨2, 0⟩ = ⟨0, -2⟩ ∧
    turn π 1 ⟨0, -2⟩ = ⟨2, 2⟩ := by
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_⟩
  · have h (z : ℂ) : turn π 1 (turn (-(π / 2)) 0 (turn π 1 (turn (π / 2) 0 z))) = z + ⟨2, 2⟩ := by
      simp only [turn_apply, e_pi, e_half, e_neg_half]
      apply Complex.ext <;> simp <;> ring
    simp only [h, add_right_inj]
    simp [Complex.ext_iff, eq_comm]
  all_goals
    simp only [turn_apply, e_pi, e_half, e_neg_half]
    apply Complex.ext <;> norm_num

/-- `third-then-half`: a turn by `120°` about `P` and then a turn by `180°` about `Q ≠ P` make a turn by
`300°` about exactly one point `R`, which is neither `P` nor `Q`. They make no shift, no turn by `300°`
about `Q`, and no reflection in any line. Arrows are turned by `300°`, and `P` and `Q` are both moved. -/
theorem third_then_half (P Q : ℂ) (hPQ : P ≠ Q) :
    (∃! R : ℂ, ∀ z, turn π Q (turn (2 * π / 3) P z) = turn (5 * π / 3) R z) ∧
    (∀ R : ℂ, (∀ z, turn π Q (turn (2 * π / 3) P z) = turn (5 * π / 3) R z) → R ≠ P ∧ R ≠ Q) ∧
    ¬ IsShift (fun z => turn π Q (turn (2 * π / 3) P z)) ∧
    ¬ (∀ z, turn π Q (turn (2 * π / 3) P z) = turn (5 * π / 3) Q z) ∧
    ¬ IsReflection (fun z => turn π Q (turn (2 * π / 3) P z)) ∧
    (∀ z w, turn π Q (turn (2 * π / 3) P z) - turn π Q (turn (2 * π / 3) P w) =
      e (5 * π / 3) * (z - w)) ∧
    turn (2 * π / 3) P P = P ∧ turn π Q P ≠ P ∧
    turn (2 * π / 3) P Q ≠ Q ∧ turn π Q (turn (2 * π / 3) P Q) ≠ Q := by
  have hp := Real.pi_pos
  have h1 : e (2 * π / 3) ≠ 1 := e_ne_one (by linarith) (by linarith)
  have h2 : e π ≠ 1 := e_ne_one (by linarith) (by linarith)
  have h3 : e (5 * π / 3) ≠ 1 := e_ne_one (by linarith) (by linarith)
  have h4 : e (5 * π / 3) = e π * e (2 * π / 3) := by rw [← e_add]; congr 1; ring
  have mP : turn (2 * π / 3) P P = P := (turn_fix h1).2 rfl
  have mP' : turn π Q P ≠ P := fun h => hPQ ((turn_fix h2).1 h)
  have mQ : turn (2 * π / 3) P Q ≠ Q := fun h => hPQ ((turn_fix h1).1 h).symm
  have mQ' : turn π Q (turn (2 * π / 3) P Q) ≠ Q := fun h =>
    mQ ((turn π Q).injective (h.trans ((turn_fix h2).2 rfl).symm))
  obtain ⟨b, hb⟩ : ∃ b, ∀ z, turn π Q (turn (2 * π / 3) P z) = e (5 * π / 3) * z + b :=
    ⟨Q + e π * (P - e (2 * π / 3) * P - Q), fun z => by simp only [turn_apply, h4]; ring⟩
  have ne : ∀ R : ℂ, (∀ z, turn π Q (turn (2 * π / 3) P z) = turn (5 * π / 3) R z) →
      R ≠ P ∧ R ≠ Q := by
    refine fun R h => ⟨?_, ?_⟩
    · rintro rfl
      have := h R
      rw [mP, (turn_fix h3).2 rfl] at this
      exact mP' this
    · rintro rfl
      exact mQ' ((h R).trans ((turn_fix h3).2 rfl))
  refine ⟨⟨b / (1 - e (5 * π / 3)), fun z => (hb z).trans (eq_turn h3 b z), fun R hR => ?_⟩, ne, ?_,
    fun h => (ne Q h).2 rfl, ?_, fun z w => by rw [hb, hb]; ring, mP, mP', mQ, mQ'⟩
  · refine (turn_fix h3).1 ?_
    rw [← eq_turn h3, ← hb, hR, (turn_fix h3).2 rfl]
  · rintro ⟨v, hv⟩
    have a0 := (hb 0).symm.trans (congrFun hv 0)
    have a1 := (hb 1).symm.trans (congrFun hv 1)
    rw [shift_apply] at a0 a1
    exact h3 (by linear_combination a1 - a0)
  · rintro ⟨φ, c, h⟩
    refine turn_ne_mirror (5 * π / 3) (b / (1 - e (5 * π / 3))) φ c (Eq.trans ?_ h)
    exact funext fun z => ((hb z).trans (eq_turn h3 b z)).symm

theorem quarter_ne {θ : ℝ} (h : θ = π / 2 ∨ θ = -(π / 2)) : e θ ≠ 1 := by
  rcases h with rfl | rfl
  · rw [e_half]; intro h; simpa using congrArg re h
  · rw [e_neg_half]; intro h; simpa using congrArg re h

/-- Two reflections in parallel lines make a shift, by twice the distance of the lines. -/
theorem parallel (φ : ℝ) (c d : ℂ) : ∃ v : ℂ, (∀ z, mirror φ d (mirror φ c z) = z + v) ∧
    (∀ p ∈ line φ c, ‖v‖ = 2 * Metric.infDist p (line φ d)) ∧ (line φ c ≠ line φ d → v ≠ 0) := by
  have h2 : ∃ v : ℂ, ∀ z, mirror φ d (mirror φ c z) = z + v := by
    refine ⟨d - c - e (2 * φ) * conj (d - c), fun z => ?_⟩
    simp only [mirror_apply, map_sub, map_add, map_mul, conj_conj, conj_e]
    linear_combination (z - c) * e_mul_neg (2 * φ)
  obtain ⟨v, hv⟩ := h2
  refine ⟨v, hv, fun p hp => ?_, ?_⟩
  · have hpv : mirror φ d p = p + v := by rw [← hv, (mirror_fix φ c p).2 hp]
    have hm := (mirror_spec φ d p).2.1
    have up := Metric.infDist_le_dist_of_mem (x := p) hm
    rw [hpv, dist_eq_norm, show p - (p + (p + v)) / 2 = -(v / 2) by ring, norm_neg, norm_div,
      Complex.norm_ofNat] at up
    have lo : ‖v‖ / 2 ≤ Metric.infDist p (line φ d) := by
      refine (Metric.le_infDist ⟨_, hm⟩).2 fun q hq => ?_
      have h3 : dist (p + v) q = dist p q := by
        conv_lhs => rw [← hpv, ← (mirror_fix φ d q).2 hq]
        exact (mirror φ d).dist_eq p q
      have h4 := dist_triangle_right (p + v) p q
      rw [h3, dist_eq_norm, add_sub_cancel_left] at h4
      linarith
    linarith
  · rintro hne rfl
    refine hne (Set.ext fun z => ?_)
    have h (z : ℂ) : mirror φ d z = mirror φ c z := by
      have := hv (mirror φ c z)
      rwa [mirror_mirror, add_zero] at this
    rw [← mirror_fix, ← mirror_fix, h]

/-- `must-be-unbounded`: let a figure with at least one point be sent onto itself by the two maps.
In the cases 1, 2 and 5 it is not bounded, and in the cases 3 and 4 it can be bounded: the corners of a
square and of a regular pentagon do it, for any two such lines, any point and any line through it.
The quarter turns may go in either direction. The last four lines are the reasons in the
explanation. -/
theorem must_be_unbounded :
    -- quarter turns about two different points
    (∀ (F : Set ℂ) (c d : ℂ) (α β : ℝ), F.Nonempty → c ≠ d → (α = π / 2 ∨ α = -(π / 2)) →
      (β = π / 2 ∨ β = -(π / 2)) → turn α c '' F = F → turn β d '' F = F →
      ¬ Bornology.IsBounded F) ∧
    -- reflections in two different parallel lines
    (∀ (F : Set ℂ) (c d : ℂ) (φ : ℝ), F.Nonempty → line φ c ≠ line φ d → mirror φ c '' F = F →
      mirror φ d '' F = F → ¬ Bornology.IsBounded F) ∧
    -- reflections in two lines at a right angle, which meet in `c`: a square
    (∀ (c : ℂ) (φ : ℝ), ∃ F, F = polygon 4 c φ ∧ F.Nonempty ∧ Bornology.IsBounded F ∧
      mirror φ c '' F = F ∧ mirror (φ + π / 2) c '' F = F) ∧
    -- a turn by `72°` and a reflection in a line through its centre: a regular pentagon
    (∀ (c : ℂ) (φ : ℝ), ∃ F, F = polygon 5 c φ ∧ F.Nonempty ∧ Bornology.IsBounded F ∧
      turn (2 * π / 5) c '' F = F ∧ mirror φ c '' F = F) ∧
    -- a turn by `72°` and a reflection in a line that does not contain its centre
    (∀ (F : Set ℂ) (c d : ℂ) (φ : ℝ), F.Nonempty → c ∉ line φ d → turn (2 * π / 5) c '' F = F →
      mirror φ d '' F = F → ¬ Bornology.IsBounded F ∧
        mirror φ d c ≠ c ∧ turn (-(2 * π / 5)) (mirror φ d c) '' F = F) ∧
    -- do both quarter turns, then undo both: a shift that is not `0`
    (∀ (c d : ℂ) (α β : ℝ), c ≠ d → (α = π / 2 ∨ α = -(π / 2)) → (β = π / 2 ∨ β = -(π / 2)) →
      ∃ v : ℂ, v ≠ 0 ∧ ∀ z, turn (-β) d (turn (-α) c (turn β d (turn α c z))) = z + v) ∧
    -- two parallel mirrors make a shift by twice their distance
    (∀ (φ : ℝ) (c d : ℂ), ∃ v : ℂ, (∀ z, mirror φ d (mirror φ c z) = z + v) ∧
      ∀ p ∈ line φ c, ‖v‖ = 2 * Metric.infDist p (line φ d)) := by
  have hp := Real.pi_pos
  have h5 : e (2 * π / 5) ≠ 1 := e_ne_one (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun c d α β h a b => round (quarter_ne a) (quarter_ne b) h,
    fun φ c d => ?_⟩
  · intro F c d α β hF hcd hα hβ h1 h2
    obtain ⟨v, hv, h⟩ := shift_mem (H := Sym F) (quarter_ne hα) (quarter_ne hβ) hcd h1 h2
    exact unbounded hF hv h
  · intro F c d φ hF hne h1 h2
    obtain ⟨v, hv, -, h0⟩ := parallel φ c d
    refine unbounded hF (h0 hne) ?_
    rw [show shift v = mirror φ d * mirror φ c from IsometryEquiv.ext fun z => (hv z).symm]
    exact (Sym F).mul_mem h2 h1
  · intro c φ
    obtain ⟨a, b⟩ := polygon_bounded (n := 4) (by norm_num) c φ
    refine ⟨_, rfl, a, b, polygon_mirror c φ, ?_⟩
    have : polygon 4 c φ = polygon 4 c (φ + π / 2) := by
      ext z
      simp only [polygon, Set.mem_ofPred_eq, e_add, e_half, mul_pow, I_pow_four, mul_one]
    rw [this]
    exact polygon_mirror c _
  · intro c φ
    obtain ⟨a, b⟩ := polygon_bounded (n := 5) (by norm_num) c φ
    refine ⟨_, rfl, a, b, polygon_turn c φ ?_, polygon_mirror c φ⟩
    rw [← e_nat, ← e_two_pi]; congr 1; push_cast; ring
  · intro F c d φ hF hc h1 h2
    have hne : mirror φ d c ≠ c := fun h => hc ((mirror_fix φ d c).1 h)
    have h3 : turn (-(2 * π / 5)) (mirror φ d c) ∈ Sym F := by
      rw [← image_turn]
      exact (Sym F).mul_mem ((Sym F).mul_mem h2 h1) h2
    have h6 : e (-(2 * π / 5)) ≠ 1 := by
      intro h
      have := e_mul_neg (2 * π / 5)
      rw [h, mul_one] at this
      exact h5 this
    obtain ⟨v, hv, h⟩ := shift_mem (H := Sym F) h5 h6 hne.symm h1 h3
    exact ⟨unbounded hF hv h, hne, h3⟩
  · obtain ⟨v, h1, h2, -⟩ := parallel φ c d
    exact ⟨v, h1, h2⟩

/-! ### What acts on the shift -/

/-- `turned-shift`: the three moves are the shift by `(0, 1)`. They are not the shift by `(1, 0)`, not
the shift by `(0, -1)`, and no quarter turn about any point. In general, the turn backwards, the shift
by `v` and the turn make the shift by the turned `v`. -/
theorem turned_shift :
    (∀ z, turn (π / 2) 0 (shift ⟨1, 0⟩ (turn (-(π / 2)) 0 z)) = shift ⟨0, 1⟩ z) ∧
    ¬ (∀ z, turn (π / 2) 0 (shift ⟨1, 0⟩ (turn (-(π / 2)) 0 z)) = shift ⟨1, 0⟩ z) ∧
    ¬ (∀ z, turn (π / 2) 0 (shift ⟨1, 0⟩ (turn (-(π / 2)) 0 z)) = shift ⟨0, -1⟩ z) ∧
    (∀ (c : ℂ) (θ : ℝ), (θ = π / 2 ∨ θ = -(π / 2)) →
      ¬ ∀ z, turn (π / 2) 0 (shift ⟨1, 0⟩ (turn (-(π / 2)) 0 z)) = turn θ c z) ∧
    (turn (-(π / 2)) 0 0 = 0 ∧ shift ⟨1, 0⟩ 0 = ⟨1, 0⟩ ∧ turn (π / 2) 0 ⟨1, 0⟩ = ⟨0, 1⟩) ∧
    ∀ (θ : ℝ) (v z : ℂ), turn θ 0 (shift v (turn (-θ) 0 z)) = shift (turn θ 0 v) z := by
  have g (θ : ℝ) (v z : ℂ) : turn θ 0 (shift v (turn (-θ) 0 z)) = shift (turn θ 0 v) z := by
    simp only [turn_apply, shift_apply]
    linear_combination z * e_mul_neg θ
  have q : turn (π / 2) 0 ⟨1, 0⟩ = ⟨0, 1⟩ := by
    rw [turn_apply, e_half]; apply Complex.ext <;> simp
  have m (z : ℂ) : turn (π / 2) 0 (shift ⟨1, 0⟩ (turn (-(π / 2)) 0 z)) = shift ⟨0, 1⟩ z := by
    rw [g, q]
  refine ⟨m, fun h => ?_, fun h => ?_, fun c θ hθ h => ?_, ⟨?_, ?_, q⟩, g⟩
  · have := (m 0).symm.trans (h 0)
    simp [shift_apply, Complex.ext_iff] at this
  · have := congrArg im ((m 0).symm.trans (h 0))
    simp only [shift_apply, zero_add] at this
    norm_num at this
  · have := (m c).symm.trans ((h c).trans ((turn_fix (quarter_ne hθ)).2 rfl))
    simp [shift_apply, Complex.ext_iff] at this
  · simp [turn_apply]
  · simp [shift_apply]

/-- `which-commute`: two shifts, and two turns about the same point, can always be exchanged. A shift
that is not `0` and a half turn can never be exchanged, nor can two quarter turns about different
points, nor reflections in two lines at `45°`. The rest is the explanation. -/
theorem which_commute :
    (∀ v w : ℂ, Commute (shift v) (shift w)) ∧
    (∀ v c : ℂ, v ≠ 0 → ¬ Commute (shift v) (turn π c)) ∧
    (∀ (α β : ℝ) (c : ℂ), Commute (turn α c) (turn β c)) ∧
    (∀ (α β : ℝ) (c d : ℂ), c ≠ d → (α = π / 2 ∨ α = -(π / 2)) → (β = π / 2 ∨ β = -(π / 2)) →
      ¬ Commute (turn α c) (turn β d)) ∧
    (∀ (φ : ℝ) (c : ℂ), ¬ Commute (mirror φ c) (mirror (φ + π / 4) c)) ∧
    -- vectors and angles add up
    (∀ v w : ℂ, shift v * shift w = shift (v + w)) ∧
    (∀ (α β : ℝ) (c : ℂ), turn α c * turn β c = turn (α + β) c) ∧
    -- the shift by `v` and then the half turn is the half turn and then the shift by `-v`
    (∀ v c : ℂ, turn π c * shift v = shift (-v) * turn π c) ∧
    -- turns about different points that both move something can never be exchanged
    (∀ (α β : ℝ) (c d : ℂ), c ≠ d → turn α c ≠ 1 → turn β d ≠ 1 →
      ¬ Commute (turn α c) (turn β d)) ∧
    -- two mirrors through `O` make a turn by twice the angle between them, and in the other order the
    -- turn backwards; for `45°` these are the two quarter turns
    (∀ (φ δ : ℝ) (O : ℂ), mirror (φ + δ) O * mirror φ O = turn (2 * δ) O ∧
      mirror φ O * mirror (φ + δ) O = turn (-(2 * δ)) O) ∧
    ∀ (φ : ℝ) (O : ℂ), mirror (φ + π / 4) O * mirror φ O = turn (π / 2) O ∧
      mirror φ O * mirror (φ + π / 4) O = turn (-(π / 2)) O := by
  have two (φ δ : ℝ) (O : ℂ) : mirror (φ + δ) O * mirror φ O = turn (2 * δ) O ∧
      mirror φ O * mirror (φ + δ) O = turn (-(2 * δ)) O := by
    rw [mirror_mul, mirror_mul]; constructor <;> congr 1 <;> ring
  have q (φ : ℝ) (O : ℂ) : mirror (φ + π / 4) O * mirror φ O = turn (π / 2) O ∧
      mirror φ O * mirror (φ + π / 4) O = turn (-(π / 2)) O := by
    have := two φ (π / 4) O
    rwa [show 2 * (π / 4) = π / 2 by ring] at this
  have s (v w : ℂ) : shift v * shift w = shift (v + w) :=
    IsometryEquiv.ext fun z => by rw [IsometryEquiv.mul_apply]; simp only [shift_apply]; ring
  have t (v c : ℂ) : turn π c * shift v = shift (-v) * turn π c :=
    IsometryEquiv.ext fun z => by
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply]
      simp only [shift_apply, turn_apply, e_pi]; ring
  have ne (α : ℝ) (c : ℂ) (h : turn α c ≠ 1) : e α ≠ 1 := fun h1 => h <|
    IsometryEquiv.ext fun z => by rw [turn_apply, h1]; simp
  refine ⟨fun v w => ?_, fun v c hv h => ?_, fun α β c => ?_,
    fun α β c d h a b => not_commute (quarter_ne a) (quarter_ne b) h, fun φ c h => ?_, s,
    fun α β c => turn_mul α β c, t, fun α β c d h a b => not_commute (ne _ _ a) (ne _ _ b) h, two, q⟩
  · rw [Commute, SemiconjBy, s, s, add_comm]
  · have h1 := DFunLike.congr_fun (h.eq.trans (t v c)) c
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply] at h1
    simp only [shift_apply] at h1
    exact hv (by linear_combination h1 / 2)
  · rw [Commute, SemiconjBy, turn_mul, turn_mul, add_comm]
  · have h1 := DFunLike.congr_fun (((q φ c).2.symm.trans h.eq).trans (q φ c).1) (c + 1)
    simp only [turn_apply, e_half, e_neg_half] at h1
    have := congrArg im h1
    norm_num at this

/-! ### Which kind is it? -/

/-- `which-centre`: the map `f(x, y) = (2 - y, x)` is a turn about `(1, 1)` and about no other point,
namely the quarter turn against the clock. `(1, 1)` is the only point that it leaves alone, and it sends
the arrows `(1, 0)` and `(0, 1)` to `(0, 1)` and `(-1, 0)`. -/
theorem which_centre (f : ℂ → ℂ) (hf : ∀ x y : ℝ, f ⟨x, y⟩ = ⟨2 - y, x⟩) :
    (∀ p : ℂ, (∃ θ, f = turn θ p) ↔ p.re = 1 ∧ p.im = 1) ∧
    f = turn (π / 2) ⟨1, 1⟩ ∧ (∀ x y : ℝ, f ⟨x, y⟩ = ⟨x, y⟩ ↔ x = 1 ∧ y = 1) ∧
    f ⟨1, 0⟩ - f 0 = ⟨0, 1⟩ ∧ f ⟨0, 1⟩ - f 0 = ⟨-1, 0⟩ := by
  have h1 : f = turn (π / 2) ⟨1, 1⟩ := by
    funext z
    rw [turn_apply, e_half, show f z = ⟨2 - z.im, z.re⟩ from hf z.re z.im]
    apply Complex.ext <;> simp
    ring
  have h2 (x y : ℝ) : f ⟨x, y⟩ = ⟨x, y⟩ ↔ x = 1 ∧ y = 1 := by
    rw [hf, Complex.mk.injEq]
    constructor
    · rintro ⟨a, b⟩; constructor <;> linarith
    · rintro ⟨rfl, rfl⟩; norm_num
  have h0 : f 0 = ⟨2 - 0, 0⟩ := hf 0 0
  refine ⟨fun p => ⟨?_, ?_⟩, h1, h2, ?_, ?_⟩
  · rintro ⟨θ, h⟩
    refine (h2 p.re p.im).1 ?_
    change f p = p
    rw [h, turn_apply]; simp
  · rintro ⟨a, b⟩
    exact ⟨π / 2, by rw [h1]; congr 2; exact Complex.ext a.symm b.symm⟩
  · rw [hf, h0]; apply Complex.ext <;> simp
  · rw [hf, h0]; apply Complex.ext <;> norm_num

/-- `which-kind`: the map `f(x, y) = (x + 3, 2 - y)` is a glide. It is no reflection, no turn about any
point and no shift. It is the reflection in the line `y = 1`, followed by the shift by `(3, 0)`. It
leaves no point alone, it keeps the arrow `(1, 0)` and turns `(0, 1)` round. -/
theorem which_kind (f : ℂ → ℂ) (hf : ∀ x y : ℝ, f ⟨x, y⟩ = ⟨x + 3, 2 - y⟩) :
    IsGlide f ∧ ¬ IsReflection f ∧ ¬ IsTurn f ∧ ¬ IsShift f ∧
    (∀ z, f z = shift ⟨3, 0⟩ (mirror 0 ⟨0, 1⟩ z)) ∧ line 0 ⟨0, 1⟩ = {z | z.im = 1} ∧
    (∀ z, f z ≠ z) ∧ f ⟨1, 0⟩ - f 0 = ⟨1, 0⟩ ∧ f ⟨0, 1⟩ - f 0 = ⟨0, -1⟩ := by
  have hz (z : ℂ) : f z = ⟨z.re + 3, 2 - z.im⟩ := hf z.re z.im
  have h1 (z : ℂ) : f z = shift ⟨3, 0⟩ (mirror 0 ⟨0, 1⟩ z) := by
    rw [shift_apply, mirror_apply, mul_zero, e_zero, hz]
    apply Complex.ext <;> simp
    ring
  have h2 (z : ℂ) : f z ≠ z := by
    intro h
    have := congrArg re h
    rw [hz] at this
    simp at this
  have h3 : f ⟨1, 0⟩ - f 0 = ⟨1, 0⟩ := by rw [hf, hz]; apply Complex.ext <;> simp
  have h4 : f ⟨0, 1⟩ - f 0 = ⟨0, -1⟩ := by rw [hf, hz]; apply Complex.ext <;> norm_num
  refine ⟨⟨0, ⟨0, 1⟩, 3, by norm_num, funext fun z => ?_⟩, ?_, ?_, ?_, h1, ?_, h2, h3, h4⟩
  · rw [h1, e_zero]
    congr 2
    apply Complex.ext <;> simp
  · rintro ⟨φ, c, rfl⟩
    exact h2 c (by simp [mirror_apply])
  · rintro ⟨θ, c, rfl⟩
    exact h2 c (by simp [turn_apply])
  · rintro ⟨v, rfl⟩
    have := congrArg im h4
    simp only [shift_apply, zero_add, add_sub_cancel_right] at this
    norm_num at this
  · ext z
    constructor
    · rintro ⟨t, rfl⟩; simp [e_zero]
    · intro h
      exact ⟨z.re, by rw [e_zero]; apply Complex.ext <;> simp [show z.im = 1 from h]⟩

/-- `twice-a-glide`: the map `f(x, y) = (y + 4, x + 2)`, done twice, is the shift by `(6, 6)` and by no
other vector. Every reflection done twice moves nothing, so `f` is no reflection. It is a glide: the
reflection in a line in the direction `(1, 1)`, followed by the shift by `(3, 3)` along it. -/
theorem twice_a_glide (f : ℂ → ℂ) (hf : ∀ x y : ℝ, f ⟨x, y⟩ = ⟨y + 4, x + 2⟩) :
    (∀ v : ℂ, (∀ z, f (f z) = z + v) ↔ v.re = 6 ∧ v.im = 6) ∧
    (∀ (φ : ℝ) (c z : ℂ), mirror φ c (mirror φ c z) = z) ∧ ¬ IsReflection f ∧ IsGlide f ∧
    (∀ z, f z = shift ⟨3, 3⟩ (mirror (π / 4) 1 z)) ∧
    line (π / 4) 1 = {z | ∃ t : ℝ, z = ⟨1 + t, t⟩} ∧ (3 * √2 : ℝ) * e (π / 4) = ⟨3, 3⟩ := by
  have hz (z : ℂ) : f z = ⟨z.im + 4, z.re + 2⟩ := hf z.re z.im
  have h2 (z : ℂ) : f (f z) = z + ⟨6, 6⟩ := by
    rw [hz, hz]; apply Complex.ext <;> simp <;> ring
  have h1 (z : ℂ) : f z = shift ⟨3, 3⟩ (mirror (π / 4) 1 z) := by
    rw [shift_apply, mirror_apply, show 2 * (π / 4) = π / 2 by ring, e_half, hz]
    apply Complex.ext <;> simp <;> ring
  have sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have he : e (π / 4) = ⟨√2 / 2, √2 / 2⟩ := by
    rw [e, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    apply Complex.ext <;> simp
  have h3 : (3 * √2 : ℝ) * e (π / 4) = ⟨3, 3⟩ := by
    rw [he]; apply Complex.ext <;> simp <;> linarith
  refine ⟨fun v => ?_, mirror_mirror, ?_, ⟨π / 4, 1, 3 * √2, by positivity, funext fun z => ?_⟩, h1,
    ?_, h3⟩
  · simp only [h2, add_right_inj]
    simp [Complex.ext_iff, eq_comm]
  · rintro ⟨φ, c, rfl⟩
    have := h2 0
    rw [mirror_mirror] at this
    simp [Complex.ext_iff] at this
  · rw [h3, h1]
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * (√2 / 2), by rw [he]; apply Complex.ext <;> simp⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t * √2, ?_⟩
      rw [he]; apply Complex.ext <;> simp <;> linear_combination (-t / 2) * sq

/-! ### One point for all -/

/-- A map that keeps distances sends an average to the average of the images. -/
theorem keeps_average (g : ℂ ≃ᵢ ℂ) (S : Finset ℂ) (hS : S.Nonempty) :
    g ((∑ z ∈ S, z) / S.card) = (∑ z ∈ S, g z) / S.card := by
  have h0 : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rcases forms g with ⟨a, -, h⟩ | ⟨a, -, h⟩ <;> generalize g 0 = b at h
  · simp only [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    rw [Finset.mul_sum]
  · simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      map_div₀, map_sum, map_natCast]
    field_simp

/-- A symmetry of a finite set of points leaves its average alone. -/
theorem average_fixed (S : Finset ℂ) (hS : S.Nonempty) {g : ℂ ≃ᵢ ℂ} (hg : g '' (S : Set ℂ) = S) :
    g ((∑ z ∈ S, z) / S.card) = (∑ z ∈ S, z) / S.card := by
  classical
  rw [keeps_average g S hS]
  congr 1
  have h1 : S.image g = S := by
    apply Finset.coe_injective; rw [Finset.coe_image, hg]
  conv_rhs => rw [← h1]
  exact (Finset.sum_image (f := fun z : ℂ => z) fun _ _ _ _ h => g.injective h).symm

/-- The four images of `X` in the drill `four-images`. -/
def images : Fin 4 → ℂ := ![⟨4, 2⟩, ⟨1, 3⟩, ⟨0, 0⟩, ⟨3, -1⟩]

/-- `four-images`: let `H` be a group of maps that keep distances, and let `m` list its four elements,
so that they send `X` to the four points. Then all of them leave `(2, 1)` alone, and no other point.
Each of them only exchanges the four points with each other. The average of the points is `(2, 1)`,
maps that keep distances keep averages, and the four points are not on one line. There is such a
group. -/
theorem four_images :
    (∀ (H : Subgroup (ℂ ≃ᵢ ℂ)) (X : ℂ) (m : Fin 4 ≃ H), (∀ i, (m i : ℂ ≃ᵢ ℂ) X = images i) →
      (∀ p : ℂ, (∀ g ∈ H, g p = p) ↔ p.re = 2 ∧ p.im = 1) ∧
      ∀ g ∈ H, g '' Set.range images = Set.range images) ∧
    (∑ i, images i) / 4 = ⟨2, 1⟩ ∧
    (∀ (g : ℂ ≃ᵢ ℂ) (S : Finset ℂ), S.Nonempty →
      g ((∑ z ∈ S, z) / S.card) = (∑ z ∈ S, g z) / S.card) ∧
    ¬ Collinear ℝ (Set.range images) ∧
    ∃ (H : Subgroup (ℂ ≃ᵢ ℂ)) (X : ℂ) (m : Fin 4 ≃ H), ∀ i, (m i : ℂ ≃ᵢ ℂ) X = images i := by
  refine ⟨fun H X m hm => ⟨?_, ?_⟩, ?_, keeps_average, ?_, ?_⟩
  · have key (p : ℂ) (hp : ∀ g ∈ H, g p = p) : p.re = 2 ∧ p.im = 1 := by
      have hd (i : Fin 4) : normSq (images i - p) = normSq (X - p) := by
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, ← hm i]
        conv_lhs => rw [← hp _ (m i).2]
        rw [(m i : ℂ ≃ᵢ ℂ).dist_eq]
      have a0 := hd 0
      have a1 := hd 1
      have a2 := hd 2
      simp only [images, normSq_apply, Matrix.cons_val, sub_re, sub_im] at a0 a1 a2
      constructor <;> linarith
    intro p
    refine ⟨key p, fun hp => ?_⟩
    have : Finite H := Finite.of_equiv _ m
    obtain ⟨c, hc⟩ := Lessons.PlaneGeometry.FiniteGroup.fixed H
    have hc' := key c fun g hg => hc ⟨g, hg⟩
    have : p = c := Complex.ext (hp.1.trans hc'.1.symm) (hp.2.trans hc'.2.symm)
    rw [this]
    exact fun g hg => hc ⟨g, hg⟩
  · intro g hg
    have hr : Set.range images = Set.range fun h : H => (h : ℂ ≃ᵢ ℂ) X := by
      rw [← m.surjective.range_comp]; exact congrArg _ (funext fun i => (hm i).symm)
    rw [hr, ← Set.range_comp]
    exact (Equiv.mulLeft (⟨g, hg⟩ : H)).surjective.range_comp fun h : H => (h : ℂ ≃ᵢ ℂ) X
  · simp only [images, Fin.sum_univ_four, Matrix.cons_val]
    apply Complex.ext <;> norm_num
  · intro h
    have h1 : Collinear ℝ {images 2, images 0, images 1} := h.subset (by
      rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := images 2) (by simp)).1 h1
    obtain ⟨r, hr⟩ := hv (images 0) (by simp)
    obtain ⟨s, hs⟩ := hv (images 1) (by simp)
    have a := congrArg re hr
    have b := congrArg im hr
    have c := congrArg re hs
    have d := congrArg im hs
    simp [images] at a b c d
    have : (4 : ℝ) * 3 - 2 * 1 = 0 := by rw [a, b]; nth_rw 1 [d]; nth_rw 1 [c]; ring
    norm_num at this
  · let r := turn (π / 2) ⟨2, 1⟩
    have h4 : r ^ 4 = 1 := by
      rw [turn_pow, ← turn_zero ⟨2, 1⟩]
      refine IsometryEquiv.ext fun z => ?_
      rw [turn_apply, turn_apply, e_zero, show ((4 : ℕ) : ℝ) * (π / 2) = 2 * π by push_cast; ring,
        e_two_pi]
    have hv (i : Fin 4) : (r ^ (i : ℕ)) ⟨4, 2⟩ = images i := by
      have hh (z : ℂ) : r z = ⟨2, 1⟩ + I * (z - ⟨2, 1⟩) := by rw [← e_half]; rfl
      fin_cases i <;> simp only [images, pow_succ, pow_zero, one_mul, IsometryEquiv.mul_apply, hh,
        IsometryEquiv.coe_one, id] <;> apply Complex.ext <;> norm_num
    have inj : Function.Injective images := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [images, Complex.ext_iff] at h ⊢
    refine ⟨Subgroup.zpowers r, ⟨4, 2⟩, Equiv.ofBijective
      (fun i => ⟨r ^ (i : ℕ), Subgroup.npow_mem_zpowers r i⟩) ⟨fun i j h => ?_, fun g => ?_⟩, hv⟩
    · apply inj
      have h' : r ^ (i : ℕ) = r ^ (j : ℕ) := congrArg Subtype.val h
      rw [← hv, ← hv, h']
    · obtain ⟨g, k, rfl⟩ := g
      have hk0 : 0 ≤ k % 4 := Int.emod_nonneg _ (by norm_num)
      have hk1 : k % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      refine ⟨⟨(k % 4).toNat, by omega⟩, Subtype.ext ?_⟩
      change r ^ (k % 4).toNat = r ^ k
      rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
      conv_rhs => rw [← Int.emod_add_mul_ediv k 4, zpow_add, zpow_mul]
      rw [show r ^ (4 : ℤ) = 1 by exact_mod_cast h4, one_zpow, mul_one]

/-! ### Counting -/

/-- In a finite group of maps of the plane that keep distances every map is a turn or a reflection and
not both. If there is a reflection `s`, then doing `s` and then a turn gives each reflection exactly
once. -/
theorem count (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] :
    Nat.card H = (turnsOf H).ncard + (reflectionsOf H).ncard ∧
    (∀ s ∈ reflectionsOf H, Set.BijOn (fun t => t * s) (turnsOf H) (reflectionsOf H)) ∧
    ((reflectionsOf H).ncard = 0 ∨ (reflectionsOf H).ncard = (turnsOf H).ncard) := by
  obtain ⟨c, hc⟩ := Lessons.PlaneGeometry.FiniteGroup.fixed H
  have kind (g : ℂ ≃ᵢ ℂ) (hg : g ∈ H) := of_fixed (hc ⟨g, hg⟩)
  have fin (S : Set (ℂ ≃ᵢ ℂ)) (h : S ⊆ H) : S.Finite := (Set.toFinite (H : Set (ℂ ≃ᵢ ℂ))).subset h
  have mir (g : ℂ ≃ᵢ ℂ) (h : g ∈ reflectionsOf H) : ∃ φ, g = mirror φ c := by
    obtain ⟨hg, φ, d, hd⟩ := h
    rcases kind g hg with ⟨θ, rfl⟩ | h
    · exact (turn_ne_mirror θ c φ d hd).elim
    · exact h
  have tur (g : ℂ ≃ᵢ ℂ) (h : g ∈ turnsOf H) : ∃ θ, g = turn θ c := by
    obtain ⟨hg, θ, d, hd⟩ := h
    rcases kind g hg with h | ⟨φ, rfl⟩
    · exact h
    · exact (turn_ne_mirror θ d φ c hd.symm).elim
  have bij (s) (hs : s ∈ reflectionsOf H) :
      Set.BijOn (fun t => t * s) (turnsOf H) (reflectionsOf H) := by
    obtain ⟨φ, rfl⟩ := mir s hs
    have ss : mirror φ c * mirror φ c = 1 := IsometryEquiv.ext (mirror_mirror φ c)
    refine ⟨?_, fun a _ b _ h => mul_right_cancel h, ?_⟩
    · intro t ht
      obtain ⟨θ, rfl⟩ := tur t ht
      have h1 := mirror_mul φ (φ + θ / 2) c
      rw [show 2 * (φ + θ / 2 - φ) = θ by ring] at h1
      have h2 : turn θ c * mirror φ c = mirror (φ + θ / 2) c := by
        rw [← h1, mul_assoc, ss, mul_one]
      exact ⟨H.mul_mem ht.1 hs.1, φ + θ / 2, c, congrArg (fun g : ℂ ≃ᵢ ℂ => (g : ℂ → ℂ)) h2⟩
    · intro s' hs'
      obtain ⟨ψ, rfl⟩ := mir s' hs'
      refine ⟨mirror ψ c * mirror φ c, ⟨H.mul_mem hs'.1 hs.1, _, c, by rw [mirror_mul]⟩, ?_⟩
      change mirror ψ c * mirror φ c * mirror φ c = _
      rw [mul_assoc, ss, mul_one]
  refine ⟨?_, bij, ?_⟩
  · rw [← Set.ncard_union_eq ?_ (fin _ fun g (h : g ∈ turnsOf H) => h.1)
      (fin _ fun g (h : g ∈ reflectionsOf H) => h.1)]
    · rw [show turnsOf H ∪ reflectionsOf H = H from ?_]
      · exact Nat.card_coe_set_eq (H : Set (ℂ ≃ᵢ ℂ))
      · ext g
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h
          rcases kind g h with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
          · exact .inl ⟨h, θ, c, rfl⟩
          · exact .inr ⟨h, φ, c, rfl⟩
    · refine Set.disjoint_left.2 fun g h h' => ?_
      obtain ⟨θ, rfl⟩ := tur g h
      obtain ⟨φ, hφ⟩ := mir _ h'
      exact turn_ne_mirror θ c φ c (congrArg _ hφ)
  · rcases (reflectionsOf H).eq_empty_or_nonempty with h | ⟨s, hs⟩
    · exact .inl (by rw [h, Set.ncard_empty])
    · right
      have h := Set.ncard_image_of_injective (turnsOf H) (mul_left_injective s)
      rwa [(bij s hs).image_eq] at h

theorem finite_pow {n : ℕ} (hn : 0 < n) (a : ℂ) : {z : ℂ | z ^ n = a}.Finite := by
  classical
  refine (Polynomial.nthRoots n a).toFinset.finite_toSet.subset fun z hz => ?_
  simpa [Polynomial.mem_nthRoots hn] using hz

theorem ncard_pow {n : ℕ} (hn : 0 < n) : {z : ℂ | z ^ n = 1}.ncard = n := by
  classical
  have h : {z : ℂ | z ^ n = 1} = (Polynomial.nthRootsFinset n (1 : ℂ) : Set ℂ) := by
    ext z; simp [Polynomial.mem_nthRootsFinset hn]
  rw [h, Set.ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

/-- The symmetries of a finite figure that a true turn about `0` sends to itself leave `0` alone. -/
theorem fixes_zero {F : Set ℂ} (hF : F.Finite) (hne : F.Nonempty) {θ : ℝ} (hθ : e θ ≠ 1)
    (ht : turn θ 0 ∈ Sym F) {g : ℂ ≃ᵢ ℂ} (hg : g ∈ Sym F) : g 0 = 0 := by
  obtain ⟨S, rfl⟩ := hF.exists_finset_coe
  have hS : S.Nonempty := by simpa using hne
  have h0 := (turn_fix hθ).1 (average_fixed S hS ht)
  have := average_fixed S hS hg
  rwa [h0] at this

/-- The turns of a figure with the centre `0` are counted by the angles that occur. -/
theorem turns_bij {F : Set ℂ} {n : ℕ} (hn : 0 < n) (h0 : ∀ g ∈ Sym F, g 0 = 0)
    (hT : ∀ θ, turn θ 0 ∈ Sym F ↔ e θ ^ n = 1) :
    Set.BijOn (fun g : ℂ ≃ᵢ ℂ => g 1) (turnsOf (Sym F)) {z | z ^ n = 1} := by
  have form (g) (h : g ∈ turnsOf (Sym F)) : ∃ θ, g = turn θ 0 := by
    obtain ⟨hg, θ, d, hd⟩ := h
    rcases of_fixed (h0 g hg) with h | ⟨φ, rfl⟩
    · exact h
    · exact (turn_ne_mirror θ d φ 0 hd.symm).elim
  refine ⟨fun g h => ?_, fun g h g' h' e1 => ?_, fun a ha => ?_⟩
  · obtain ⟨θ, rfl⟩ := form g h
    simpa [turn_apply] using (hT θ).1 h.1
  · obtain ⟨θ, rfl⟩ := form g h
    obtain ⟨θ', rfl⟩ := form g' h'
    simp only [turn_apply, sub_zero, mul_one, zero_add] at e1
    exact IsometryEquiv.ext fun z => by rw [turn_apply, turn_apply, e1]
  · have ha' := eq_e (Complex.norm_eq_one_of_pow_eq_one ha hn.ne')
    refine ⟨turn (arg a) 0, ⟨(hT _).2 (by rw [← ha']; exact ha), _, _, rfl⟩, ?_⟩
    simp [turn_apply, ← ha']

/-- Its reflections are counted in the same way. -/
theorem reflections_bij {F : Set ℂ} {n : ℕ} (hn : 0 < n) (h0 : ∀ g ∈ Sym F, g 0 = 0)
    (hM : ∀ φ, mirror φ 0 ∈ Sym F ↔ e (2 * φ) ^ n = 1) :
    Set.BijOn (fun g : ℂ ≃ᵢ ℂ => g 1) (reflectionsOf (Sym F)) {z | z ^ n = 1} := by
  have form (g) (h : g ∈ reflectionsOf (Sym F)) : ∃ φ, g = mirror φ 0 := by
    obtain ⟨hg, φ, d, hd⟩ := h
    rcases of_fixed (h0 g hg) with ⟨θ, rfl⟩ | h
    · exact (turn_ne_mirror θ 0 φ d hd).elim
    · exact h
  refine ⟨fun g h => ?_, fun g h g' h' e1 => ?_, fun a ha => ?_⟩
  · obtain ⟨φ, rfl⟩ := form g h
    simpa [mirror_apply] using (hM φ).1 h.1
  · obtain ⟨φ, rfl⟩ := form g h
    obtain ⟨φ', rfl⟩ := form g' h'
    simp only [mirror_apply, sub_zero, map_one, mul_one, zero_add] at e1
    exact IsometryEquiv.ext fun z => by rw [mirror_apply, mirror_apply, e1]
  · have ha' := eq_e (Complex.norm_eq_one_of_pow_eq_one ha hn.ne')
    have h2 : 2 * (arg a / 2) = arg a := by ring
    refine ⟨mirror (arg a / 2) 0, ⟨(hM _).2 (by rw [h2, ← ha']; exact ha), _, _, rfl⟩, ?_⟩
    simp [mirror_apply, h2, ← ha']

/-- All symmetries are turns or reflections if they leave `0` alone. -/
theorem finite_of {F : Set ℂ} (h0 : ∀ g ∈ Sym F, g 0 = 0) (h1 : (turnsOf (Sym F)).Finite)
    (h2 : (reflectionsOf (Sym F)).Finite) : Finite (Sym F) := by
  refine ((h1.union h2).subset fun g (hg : g ∈ Sym F) => ?_).to_subtype
  rcases of_fixed (h0 g hg) with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
  · exact .inl ⟨hg, θ, 0, rfl⟩
  · exact .inr ⟨hg, φ, 0, rfl⟩

/-- A regular polygon with `n ≥ 2` corners has `n` turns and `n` reflections. (For `n = 2` it is a pair
of points.) -/
theorem polygon_count {n : ℕ} (hn : 2 ≤ n) : Finite (Sym (polygon n 0 0)) ∧
    (turnsOf (Sym (polygon n 0 0))).ncard = n ∧ (reflectionsOf (Sym (polygon n 0 0))).ncard = n ∧
    Nat.card (Sym (polygon n 0 0)) = 2 * n := by
  have hp := Real.pi_pos
  have pos : 0 < n := by omega
  have hP : polygon n 0 0 = {z | z ^ n = 1} := by simp [polygon, e_zero]
  have hT (θ : ℝ) : turn θ 0 ∈ Sym (polygon n 0 0) ↔ e θ ^ n = 1 := by
    refine ⟨fun h => ?_, polygon_turn 0 0⟩
    have := (mem_Sym.1 h 1).2 (by simp [hP])
    simpa [hP, turn_apply] using this
  have hM (φ : ℝ) : mirror φ 0 ∈ Sym (polygon n 0 0) ↔ e (2 * φ) ^ n = 1 := by
    have h1 : turn (2 * φ) 0 = mirror φ 0 * mirror 0 0 := by rw [mirror_mul, sub_zero]
    rw [← hT, h1, (Sym _).mul_mem_cancel_right (polygon_mirror 0 0)]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : e (2 * π / n) ≠ 1 := e_ne_one (by positivity) (by
    rw [div_lt_iff₀ (by linarith)]; nlinarith)
  have hr' : e (2 * π / n) ^ n = 1 := by
    rw [← e_nat, mul_div_cancel₀ _ (by positivity), e_two_pi]
  have h0 (g) (hg : g ∈ Sym (polygon n 0 0)) : g 0 = 0 :=
    fixes_zero (by rw [hP]; exact finite_pow pos 1) (polygon_bounded pos.ne' 0 0).1 hr
      ((hT _).2 hr') hg
  have b1 := turns_bij pos h0 hT
  have b2 := reflections_bij pos h0 hM
  have c1 : (turnsOf (Sym (polygon n 0 0))).ncard = n := by
    rw [← b1.injOn.ncard_image, b1.image_eq, ncard_pow pos]
  have c2 : (reflectionsOf (Sym (polygon n 0 0))).ncard = n := by
    rw [← b2.injOn.ncard_image, b2.image_eq, ncard_pow pos]
  have f : Finite (Sym (polygon n 0 0)) :=
    finite_of h0 (Set.finite_of_ncard_pos (by omega)) (Set.finite_of_ncard_pos (by omega))
  exact ⟨f, c1, c2, by rw [(count _).1, c1, c2]; omega⟩

/-- A pinwheel with six wings: a wing is a pair of points, `1` and `3 + 4 i`, turned by a multiple of
`60°`. -/
def pinwheel : Set ℂ := {z | z ^ 6 = 1 ∨ z ^ 6 = ⟨3, 4⟩ ^ 6}

/-- The pinwheel has six turns and no reflection. -/
theorem pinwheel_count : Nat.card (Sym pinwheel) = 6 ∧ (turnsOf (Sym pinwheel)).ncard = 6 ∧
    (reflectionsOf (Sym pinwheel)).ncard = 0 := by
  have hp := Real.pi_pos
  have w6 : (⟨3, 4⟩ : ℂ) ^ 6 = ⟨11753, -10296⟩ := by
    rw [show (⟨3, 4⟩ : ℂ) ^ 6 = ((⟨3, 4⟩ : ℂ) * ⟨3, 4⟩ * ⟨3, 4⟩) * (⟨3, 4⟩ * ⟨3, 4⟩ * ⟨3, 4⟩) by ring]
    apply Complex.ext <;> simp <;> norm_num
  have one : (1 : ℂ) ∈ pinwheel := .inl (one_pow 6)
  have unit {a : ℂ} (ha : ‖a‖ = 1) (h : a ∈ pinwheel) : a ^ 6 = 1 := by
    rcases h with h | h
    · exact h
    · exfalso
      rw [w6] at h
      have h1 := congrArg normSq h
      rw [map_pow, normSq_eq_norm_sq, ha, normSq_apply] at h1
      norm_num at h1
  have hT (θ : ℝ) : turn θ 0 ∈ Sym pinwheel ↔ e θ ^ 6 = 1 := by
    constructor
    · intro h
      have := (mem_Sym.1 h 1).2 one
      rw [turn_apply, sub_zero, mul_one, zero_add] at this
      exact unit (norm_e θ) this
    · intro h
      refine mem_Sym.2 fun z => ?_
      simp only [pinwheel, Set.mem_ofPred_eq, turn_apply, sub_zero, zero_add, mul_pow, h, one_mul]
  have fin : pinwheel.Finite := (finite_pow (by norm_num) 1).union (finite_pow (by norm_num) _)
  have h0 (g) (hg : g ∈ Sym pinwheel) : g 0 = 0 :=
    fixes_zero fin ⟨1, one⟩ (θ := π) (e_ne_one hp (by linarith))
      ((hT π).2 (by rw [e_pi]; norm_num)) hg
  have b1 := turns_bij (by norm_num) h0 hT
  have c1 : (turnsOf (Sym pinwheel)).ncard = 6 := by
    rw [← b1.injOn.ncard_image, b1.image_eq, ncard_pow (by norm_num)]
  have c2 : reflectionsOf (Sym pinwheel) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro g ⟨hg, φ, d, hd⟩
    rcases of_fixed (h0 g hg) with ⟨θ, rfl⟩ | ⟨ψ, rfl⟩
    · exact turn_ne_mirror θ 0 φ d hd
    · have h1 := (mem_Sym.1 hg 1).2 one
      rw [mirror_apply, sub_zero, map_one, mul_one, zero_add] at h1
      have h2 := (mem_Sym.1 hg ⟨3, 4⟩).2 (.inr rfl)
      simp only [pinwheel, Set.mem_ofPred_eq, mirror_apply, sub_zero, zero_add, mul_pow,
        unit (norm_e _) h1, one_mul, ← map_pow, w6] at h2
      rcases h2 with h2 | h2
      · have := congrArg im h2; norm_num at this
      · have := congrArg im h2; norm_num at this
  have f : Finite (Sym pinwheel) :=
    finite_of h0 (Set.finite_of_ncard_pos (by omega)) (by rw [c2]; exact Set.finite_empty)
  refine ⟨by rw [(count _).1, c1, c2, Set.ncard_empty], c1, by rw [c2, Set.ncard_empty]⟩

/-- `mirror-and-half-turn`: if a figure with finitely many symmetries has the half turn about `P` and
the reflection in a line, then `P` lies on the line. The number of its symmetries is not determined:
there is such a figure with `4` and one with `8`. Without "finitely many": if `P` is not on the line, the
figure has the half turn about the mirror image of `P`, the two half turns make a shift that is not `0`,
and there are infinitely many symmetries. -/
theorem mirror_and_half_turn :
    (∀ (F : Set ℂ) (P c : ℂ) (φ : ℝ), Finite (Sym F) → turn π P ∈ Sym F → mirror φ c ∈ Sym F →
      P ∈ line φ c) ∧
    (∃ (F : Set ℂ) (P c : ℂ) (φ : ℝ), Finite (Sym F) ∧ turn π P ∈ Sym F ∧ mirror φ c ∈ Sym F ∧
      Nat.card (Sym F) = 4) ∧
    (∃ (F : Set ℂ) (P c : ℂ) (φ : ℝ), Finite (Sym F) ∧ turn π P ∈ Sym F ∧ mirror φ c ∈ Sym F ∧
      turn (π / 2) P ∈ Sym F ∧ Nat.card (Sym F) = 8) ∧
    -- the half turn leaves only `P` alone, and the reflection only the points of the line
    (∀ P z : ℂ, turn π P z = z ↔ z = P) ∧
    (∀ (φ : ℝ) (c z : ℂ), mirror φ c z = z ↔ z ∈ line φ c) ∧
    (∀ (H : Subgroup (ℂ ≃ᵢ ℂ)), Finite H → ∃ p : ℂ, ∀ g ∈ H, g p = p) ∧
    ∀ (F : Set ℂ) (P c : ℂ) (φ : ℝ), turn π P ∈ Sym F → mirror φ c ∈ Sym F → P ∉ line φ c →
      turn π (mirror φ c P) ∈ Sym F ∧
      (∃ v : ℂ, v ≠ 0 ∧ turn π (mirror φ c P) * turn π P = shift v) ∧ Infinite (Sym F) := by
  have hp := Real.pi_pos
  have h1 : e π ≠ 1 := e_ne_one hp (by linarith)
  have fixed (H : Subgroup (ℂ ≃ᵢ ℂ)) (h : Finite H) : ∃ p : ℂ, ∀ g ∈ H, g p = p := by
    obtain ⟨p, hp⟩ := Lessons.PlaneGeometry.FiniteGroup.fixed H
    exact ⟨p, fun g hg => hp ⟨g, hg⟩⟩
  refine ⟨fun F P c φ hF ht hm => ?_, ⟨polygon 2 0 0, 0, 0, 0, (polygon_count le_rfl).1,
    polygon_turn 0 0 (by rw [e_pi]; norm_num), polygon_mirror 0 0, (polygon_count le_rfl).2.2.2⟩,
    ⟨polygon 4 0 0, 0, 0, 0, (polygon_count (by norm_num)).1,
    polygon_turn 0 0 (by rw [e_pi]; norm_num), polygon_mirror 0 0,
    polygon_turn 0 0 (by rw [e_half, I_pow_four]), (polygon_count (by norm_num)).2.2.2⟩,
    fun P z => turn_fix h1, mirror_fix, fixed, fun F P c φ ht hm hP => ?_⟩
  · obtain ⟨p, hp⟩ := fixed _ hF
    rw [← (turn_fix h1).1 (hp _ ht)]
    exact (mirror_fix φ c p).1 (hp _ hm)
  · have h2 : turn (-π) (mirror φ c P) = turn π (mirror φ c P) :=
      IsometryEquiv.ext fun z => by rw [turn_apply, turn_apply, ← conj_e, e_pi]; simp
    have h3 : turn π (mirror φ c P) ∈ Sym F := by
      rw [← h2, ← image_turn]
      exact (Sym F).mul_mem ((Sym F).mul_mem hm ht) hm
    have hv : 2 * (mirror φ c P - P) ≠ 0 :=
      mul_ne_zero two_ne_zero (sub_ne_zero.2 fun h => hP ((mirror_fix φ c P).1 h))
    have h4 : turn π (mirror φ c P) * turn π P = shift (2 * (mirror φ c P - P)) :=
      IsometryEquiv.ext fun z => by
        rw [IsometryEquiv.mul_apply, turn_apply, turn_apply, e_pi, shift_apply]; ring
    exact ⟨h3, ⟨_, hv, h4⟩, not_finite_iff_infinite.1
      (infinite hv (h4 ▸ (Sym F).mul_mem h3 ht))⟩

/-! ### The catalogue -/

/-- `two-angles`: `20` is the least number of turns, the one by `0°` included, that a figure with
finitely many symmetries can have if it has the turns by `72°` and by `90°` about its centre `c`. It has
the turn by `18°`, and a regular polygon with `20` corners has these turns and exactly `20`. -/
theorem two_angles :
    IsLeast {n : ℕ | ∃ (F : Set ℂ) (c : ℂ), Finite (Sym F) ∧ turn (2 * π / 5) c ∈ Sym F ∧
      turn (π / 2) c ∈ Sym F ∧ n = (turnsOf (Sym F)).ncard} 20 ∧
    (∀ c : ℂ, (turn (2 * π / 5) c)⁻¹ * turn (π / 2) c = turn (π / 10) c ∧
      turn (π / 10) c ^ 4 = turn (2 * π / 5) c ∧ turn (π / 10) c ^ 5 = turn (π / 2) c ∧
      Function.Injective (fun k : Fin 20 => turn (π / 10) c ^ (k : ℕ)) ∧ turn (π / 10) c ^ 20 = 1) ∧
    turn (2 * π / 5) 0 ∈ Sym (polygon 20 0 0) ∧ turn (π / 2) 0 ∈ Sym (polygon 20 0 0) ∧
    Finite (Sym (polygon 20 0 0)) ∧ (turnsOf (Sym (polygon 20 0 0))).ncard = 20 := by
  have hp := Real.pi_pos
  have h18 (c : ℂ) : (turn (2 * π / 5) c)⁻¹ * turn (π / 2) c = turn (π / 10) c := by
    rw [turn_inv, turn_mul]; congr 1; ring
  have inj (c : ℂ) : Function.Injective (fun k : Fin 20 => turn (π / 10) c ^ (k : ℕ)) := by
    have key (j k : Fin 20) (hjk : j < k)
        (h : turn (π / 10) c ^ (j : ℕ) = turn (π / 10) c ^ (k : ℕ)) : False := by
      rw [turn_pow, turn_pow] at h
      have h1 := DFunLike.congr_fun h (c + 1)
      simp only [turn_apply, add_sub_cancel_left, mul_one, add_right_inj] at h1
      have a1 : ((j : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast hjk
      have a2 : ((k : ℕ) : ℝ) < 20 := by exact_mod_cast k.2
      have a3 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      refine e_ne_one (a := (k : ℕ) * (π / 10) - (j : ℕ) * (π / 10)) (by nlinarith) (by nlinarith) ?_
      rw [sub_eq_add_neg, e_add, ← h1, e_mul_neg]
    intro j k h
    rcases lt_trichotomy j k with hl | rfl | hl
    · exact (key j k hl h).elim
    · rfl
    · exact (key k j hl h.symm).elim
  obtain ⟨f, c1, -, -⟩ := polygon_count (n := 20) (by norm_num)
  have m1 : turn (2 * π / 5) 0 ∈ Sym (polygon 20 0 0) := polygon_turn 0 0 (by
    rw [← e_nat, show ((20 : ℕ) : ℝ) * (2 * π / 5) = (4 : ℕ) * (2 * π) by push_cast; ring, e_nat,
      e_two_pi, one_pow])
  have m2 : turn (π / 2) 0 ∈ Sym (polygon 20 0 0) := polygon_turn 0 0 (by
    rw [← e_nat, show ((20 : ℕ) : ℝ) * (π / 2) = (5 : ℕ) * (2 * π) by push_cast; ring, e_nat,
      e_two_pi, one_pow])
  refine ⟨⟨⟨_, 0, f, m1, m2, c1.symm⟩, ?_⟩, fun c => ⟨h18 c, ?_, ?_, inj c, ?_⟩, m1, m2, f, c1⟩
  · rintro n ⟨F, c, hF, h1, h2, rfl⟩
    have h3 : turn (π / 10) c ∈ Sym F := h18 c ▸ (Sym F).mul_mem ((Sym F).inv_mem h1) h2
    have hs : Set.range (fun k : Fin 20 => turn (π / 10) c ^ (k : ℕ)) ⊆ turnsOf (Sym F) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨(Sym F).pow_mem h3 k, _, c, congrArg _ (turn_pow _ c k)⟩
    have hfin : (turnsOf (Sym F)).Finite :=
      (Set.toFinite (Sym F : Set (ℂ ≃ᵢ ℂ))).subset fun g h => h.1
    have := Set.ncard_le_ncard hs hfin
    rwa [← Set.image_univ, Set.ncard_image_of_injective _ (inj c), Set.ncard_univ, Nat.card_fin]
      at this
  · rw [turn_pow]; congr 1; push_cast; ring
  · rw [turn_pow]; congr 1; push_cast; ring
  · rw [turn_pow, show ((20 : ℕ) : ℝ) * (π / 10) = 2 * π by push_cast; ring]
    exact IsometryEquiv.ext fun z => by rw [turn_apply, e_two_pi]; simp

/-- `five-mirrors`: a figure with finitely many symmetries, of which exactly `5` are reflections, has
`10` symmetries, `5` of them turns. In every finite group of maps of the plane that keep distances,
doing a reflection `s` and then a turn gives each reflection exactly once. There is such a figure, the
regular pentagon. -/
theorem five_mirrors :
    (∀ F : Set ℂ, Finite (Sym F) → (reflectionsOf (Sym F)).ncard = 5 →
      Nat.card (Sym F) = 10 ∧ (turnsOf (Sym F)).ncard = 5) ∧
    (∀ H : Subgroup (ℂ ≃ᵢ ℂ), Finite H → ∀ s ∈ reflectionsOf H,
      Set.BijOn (fun t => t * s) (turnsOf H) (reflectionsOf H)) ∧
    Finite (Sym (polygon 5 0 0)) ∧ (reflectionsOf (Sym (polygon 5 0 0))).ncard = 5 := by
  refine ⟨fun F hF h => ?_, fun H _ => (count H).2.1, (polygon_count (by norm_num)).1,
    (polygon_count (by norm_num)).2.2.1⟩
  obtain ⟨a, -, b⟩ := count (Sym F)
  omega

/-- `six-symmetries`: the pairs (number of turns, number of reflections) of the figures with exactly `6`
symmetries are `(6, 0)` and `(3, 3)`. So `(4, 2)`, `(2, 4)` and `(1, 5)` are impossible. The pinwheel has
the first and the triangle with equal sides the second. In general there are no reflections or as many
as turns, and two different reflections make a turn that moves something. -/
theorem six_symmetries :
    (∀ t r : ℕ, (∃ F : Set ℂ, Nat.card (Sym F) = 6 ∧ (turnsOf (Sym F)).ncard = t ∧
      (reflectionsOf (Sym F)).ncard = r) ↔ (t = 6 ∧ r = 0) ∨ (t = 3 ∧ r = 3)) ∧
    ((turnsOf (Sym pinwheel)).ncard = 6 ∧ (reflectionsOf (Sym pinwheel)).ncard = 0) ∧
    ((turnsOf (Sym (polygon 3 0 0))).ncard = 3 ∧
      (reflectionsOf (Sym (polygon 3 0 0))).ncard = 3) ∧
    (∀ H : Subgroup (ℂ ≃ᵢ ℂ), Finite H → Nat.card H = (turnsOf H).ncard + (reflectionsOf H).ncard ∧
      ((reflectionsOf H).ncard = 0 ∨ (reflectionsOf H).ncard = (turnsOf H).ncard)) ∧
    ∀ H : Subgroup (ℂ ≃ᵢ ℂ), Finite H → ∀ s ∈ reflectionsOf H, ∀ s' ∈ reflectionsOf H, s ≠ s' →
      s' * s ∈ turnsOf H ∧ s' * s ≠ 1 := by
  obtain ⟨p1, p2, p3⟩ := pinwheel_count
  obtain ⟨-, q2, q3, q4⟩ := polygon_count (n := 3) (by norm_num)
  refine ⟨fun t r => ⟨?_, ?_⟩, ⟨p2, p3⟩, ⟨q2, q3⟩, fun H _ => ⟨(count H).1, (count H).2.2⟩, ?_⟩
  · rintro ⟨F, h, rfl, rfl⟩
    have : Finite (Sym F) := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a, -, b⟩ := count (Sym F)
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, p1, p2, p3⟩
    · exact ⟨_, q4, q2, q3⟩
  · intro H _ s hs s' hs' hne
    have ss : s * s = 1 := by
      obtain ⟨-, φ, c, h⟩ := hs
      exact IsometryEquiv.ext fun z => by
        rw [IsometryEquiv.mul_apply, h]; exact mirror_mirror φ c z
    refine ⟨?_, fun h => hne ?_⟩
    · obtain ⟨t, ht, h⟩ := ((count H).2.1 s hs).surjOn hs'
      rw [← show t * s = s' from h, mul_assoc, ss, mul_one]
      exact ht
    · exact mul_right_cancel (ss.trans h.symm)

end

end Arche.Drills.Items.ImpossibleBrooch
