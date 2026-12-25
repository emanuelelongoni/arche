import Arche.Lessons.CompactSpaces.Circle
import Arche.Lessons.First.W4Topology.HomeomorphismTests
import Arche.Lessons.First.W4Topology.Squeeze

set_option autoImplicit false

namespace Arche.Developments.SameSpace.Claim1

/-!
Certificate for the claim `m1` of `dev.top.nearness.homeomorphism-tests.the-same-space`, stated in
the opening, the section "Nothing torn, in both directions" and the note on homomorphisms.

`IsHomeo f` is the definition of the text: `f` is continuous and has a two-sided inverse function
that is continuous. `Squeeze.h x` is `x / (1 + |x|)`. The plane is `ℝ × ℝ`.
-/

open Set Function Filter Topology
open Arche.Lessons.First.W4Topology.HomeomorphismTests (IsHomeo isHomeo_iff_open isHomeo_iff_closed)
open Arche.Lessons.First.W4Topology

/-- The homeomorphisms of Mathlib are the maps that `IsHomeo` describes. -/
theorem isHomeo_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsHomeo f ↔ ∃ e : X ≃ₜ Y, ⇑e = f := by
  constructor
  · rintro ⟨hf, g, l, r, hg⟩
    exact ⟨⟨⟨f, g, l, r⟩, hf, hg⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.continuous, e.symm, e.left_inv, e.right_inv, e.symm.continuous⟩

/-- The unit circle, as a subset of the plane. -/
def circle : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 = 1}

/-- The point `(cos 2πt, sin 2πt)` of the circle, for every real number `t`. -/
noncomputable def turn (t : ℝ) : circle :=
  ⟨(Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)), Real.cos_sq_add_sin_sq _⟩

/-- The winding map, from `[0, 1)` to the circle. -/
noncomputable def wind (t : Ico (0 : ℝ) 1) : circle := turn t

theorem continuous_turn : Continuous turn :=
  Continuous.subtype_mk (by fun_prop) _

theorem continuous_wind : Continuous wind := continuous_turn.comp continuous_subtypeVal

/-- Two numbers go to the same point only if they differ by an integer. -/
theorem turn_eq {s t : ℝ} (h : turn s = turn t) : ∃ k : ℤ, s = t + k := by
  have h1 := congrArg (fun z : circle => z.1.1) h
  have h2 := congrArg (fun z : circle => z.1.2) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h1 h2)
  refine ⟨k, ?_⟩
  have hp := Real.pi_pos
  have : 2 * Real.pi * (s - t - k) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left (by positivity)
  linarith

theorem turn_add_int (t : ℝ) (k : ℤ) : turn (t + k) = turn t := by
  have e : 2 * Real.pi * (t + k) = 2 * Real.pi * t + k * (2 * Real.pi) := by ring
  apply Subtype.ext
  change (_, _) = (_, _)
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem injective_wind : Injective wind := by
  intro s t h
  obtain ⟨k, hk⟩ := turn_eq h
  have h1 : (k : ℝ) < 1 := by linarith [s.2.2, t.2.1]
  have h2 : (-1 : ℝ) < k := by linarith [s.2.1, t.2.2]
  have : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast h1
    have h2 : -1 < k := by exact_mod_cast h2
    omega
  exact Subtype.ext (by rw [hk, this]; simp)

/-- Every point of the circle has an angle. -/
theorem surjective_wind : Surjective wind := by
  rintro ⟨⟨x, y⟩, h⟩
  have h' : x ^ 2 + y ^ 2 = 1 := h
  let z : Circle := ⟨⟨x, y⟩, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_mk]
    linarith⟩
  obtain ⟨t, ht⟩ := Arche.Lessons.CompactSpaces.Circle.winding.2.1.2 z
  refine ⟨t, Subtype.ext ?_⟩
  have e : Complex.exp ((2 * Real.pi * t.1 : ℝ) * Complex.I) = ⟨x, y⟩ := by
    rw [← Circle.coe_exp]
    exact congrArg Subtype.val ht
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  rw [Complex.exp_ofReal_mul_I_re] at h1
  rw [Complex.exp_ofReal_mul_I_im] at h2
  exact Prod.ext h1 h2

/-- The point `1 - 1/(n+1)` of `[0, 1)`; for `n = 1, 2, 3, …` it is `1/2, 2/3, 3/4, …`. -/
noncomputable def late (n : ℕ) : Ico (0 : ℝ) 1 :=
  Arche.Lessons.CompactSpaces.Circle.seqPt n

theorem late_val (n : ℕ) : (late n : ℝ) = 1 - 1 / ((n : ℝ) + 1) := rfl

/-- The number `0`, as a point of `[0, 1)`. -/
def zero : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩

theorem wind_zero : (wind zero : ℝ × ℝ) = (1, 0) := by simp [wind, turn, zero]

theorem late_to_one : Tendsto (fun n => (late n : ℝ)) atTop (𝓝 1) := by
  simpa [late_val] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The images of the late points converge to the starting point. -/
theorem wind_late : Tendsto (fun n => wind (late n)) atTop (𝓝 (wind zero)) := by
  have e : wind zero = turn 1 := by
    have := turn_add_int 0 1
    simp only [Int.cast_one, zero_add] at this
    exact this.symm
  rw [e]
  exact (continuous_turn.tendsto 1).comp late_to_one

theorem late_not_zero : ¬ Tendsto late atTop (𝓝 zero) := fun h =>
  one_ne_zero (tendsto_nhds_unique late_to_one ((continuous_subtypeVal.tendsto zero).comp h))

/-- The numbers `t` with `0 ≤ t < 1/2`. -/
def firstHalf : Set (Ico (0 : ℝ) 1) := {t | (t : ℝ) < 1 / 2}

theorem isOpen_firstHalf : IsOpen firstHalf := isOpen_lt continuous_subtypeVal continuous_const

theorem not_isOpen_image : ¬ IsOpen (wind '' firstHalf) := by
  intro h
  have h0 : wind zero ∈ wind '' firstHalf := ⟨zero, by simp [firstHalf, zero], rfl⟩
  have h1 := wind_late.eventually (h.mem_nhds h0)
  have h2 := late_to_one.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨n, ⟨t, ht, e⟩, h3⟩ := (h1.and h2).exists
  rw [injective_wind e] at ht
  exact lt_asymm ht h3

/-- The image is the half circle above the horizontal axis together with `(1, 0)`. -/
theorem image_firstHalf (z : circle) :
    z ∈ wind '' firstHalf ↔ 0 < z.1.2 ∨ z.1 = (1, 0) := by
  have hp := Real.pi_pos
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : (t : ℝ) < 1 / 2 := ht
    rcases t.2.1.eq_or_lt with h | h
    · right
      have : t = zero := Subtype.ext h.symm
      rw [this, wind_zero]
    · left
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  · obtain ⟨t, rfl⟩ := surjective_wind z
    rintro (h | h)
    · refine ⟨t, ?_, rfl⟩
      by_contra hn
      have hn' : 1 / 2 ≤ (t : ℝ) := not_lt.1 hn
      have h' : 0 < Real.sin (2 * Real.pi * t) := h
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * t - Real.pi)
        (by nlinarith) (by nlinarith [t.2.2])
      rw [Real.sin_sub_pi] at this
      linarith
    · exact ⟨zero, by simp [firstHalf, zero], Subtype.ext (wind_zero.trans h.symm)⟩

theorem strictMono_h : StrictMono Squeeze.h := by
  intro x y hxy
  have hx := Squeeze.den_pos x
  have hy := Squeeze.den_pos y
  rw [Squeeze.h, Squeeze.h, div_lt_div_iff₀ hx hy]
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> nlinarith

/-- `m1`. -/
theorem certificate :
    -- `h(x) = x / (1 + |x|)` is strictly increasing and a homeomorphism from the line to `(-1, 1)`,
    -- with inverse `y ↦ y / (1 - |y|)`
    (StrictMono (fun x : ℝ => x / (1 + |x|)) ∧
      ∃ (H : ℝ → Ioo (-1 : ℝ) 1) (G : Ioo (-1 : ℝ) 1 → ℝ),
        (∀ x, (H x : ℝ) = x / (1 + |x|)) ∧ (∀ y, G y = (y : ℝ) / (1 - |(y : ℝ)|)) ∧
        LeftInverse G H ∧ RightInverse G H ∧ Continuous H ∧ Continuous G ∧ IsHomeo H) ∧
    -- the inverse of a bijective homomorphism of groups is a homomorphism
    (∀ (A B : Type*) [Group A] [Group B] (f : A → B) (g : B → A),
      (∀ x y, f (x * y) = f x * f y) → LeftInverse g f → RightInverse g f →
        ∀ a b, g (a * b) = g a * g b) ∧
    -- the winding map is a continuous bijection onto the circle and no homeomorphism
    ((∀ t, (wind t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
      Continuous wind ∧ Bijective wind ∧
      (∀ g : circle → Ico (0 : ℝ) 1, LeftInverse g wind → RightInverse g wind →
        ¬ Continuous g) ∧ ¬ IsHomeo wind) ∧
    -- the images of `1 - 1/n` converge to `(1, 0)`, the image of `0`; these numbers do not
    -- converge to `0`
    ((∀ n, (late n : ℝ) = 1 - 1 / ((n : ℝ) + 1)) ∧ (wind zero : ℝ × ℝ) = (1, 0) ∧
      Tendsto (fun n => wind (late n)) atTop (𝓝 (wind zero)) ∧
      ¬ Tendsto late atTop (𝓝 zero)) ∧
    -- the open set `0 ≤ t < 1/2` has an image that is not open: a half circle that contains
    -- `(1, 0)` and nothing below it
    (IsOpen {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ∧
      ¬ IsOpen (wind '' {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2}) ∧
      ∀ z : circle, z ∈ wind '' {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ↔
        0 < z.1.2 ∨ z.1 = (1, 0)) ∧
    -- the two tests
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → Bijective f →
        (IsHomeo f ↔ ∀ U, IsOpen U → IsOpen (f '' U)) ∧
        (IsHomeo f ↔ ∀ C, IsClosed C → IsClosed (f '' C))) := by
  have nh : ¬ IsHomeo wind := fun h => not_isOpen_image
    ((isHomeo_iff_open continuous_wind ⟨injective_wind, surjective_wind⟩).1 h _ isOpen_firstHalf)
  refine ⟨⟨strictMono_h, Squeeze.hHomeo, Squeeze.hHomeo.symm, fun _ => rfl, fun _ => rfl,
    Squeeze.hHomeo.left_inv, Squeeze.hHomeo.right_inv, Squeeze.hHomeo.continuous,
    Squeeze.hHomeo.symm.continuous, (isHomeo_iff _).2 ⟨_, rfl⟩⟩, ?_,
    ⟨fun _ => rfl, continuous_wind, ⟨injective_wind, surjective_wind⟩,
      fun g l r hg => nh ⟨continuous_wind, g, l, r, hg⟩, nh⟩,
    ⟨late_val, wind_zero, wind_late, late_not_zero⟩,
    ⟨isOpen_firstHalf, not_isOpen_image, image_firstHalf⟩,
    fun X Y _ _ f hc hf => ⟨isHomeo_iff_open hc hf, isHomeo_iff_closed hc hf⟩⟩
  intro A B _ _ f g hf l r a b
  have : f (g a * g b) = a * b := by rw [hf, r, r]
  rw [← this, l]

end Arche.Developments.SameSpace.Claim1
