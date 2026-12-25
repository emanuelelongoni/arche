import Arche.Developments.ImpossibleBrooch.Claim1
import Arche.Lessons.First.G1Motions.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false

namespace Arche.Developments.ImpossibleBrooch.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.motions.centre.impossible-brooch`, stated in the section
"Forget the shifts" and in its two pauses.

The Euclidean plane is `ℂ`, and `ℂ ≃ᵢ ℂ` is the group of the maps of the plane that keep distances,
as in the certificate of `m1`. The group `O(2)` is the group `ℂ ≃ₗᵢ[ℝ] ℂ` of the linear maps of the
plane that keep lengths. The lines are given by a point `c` and a direction `w` of length 1.
-/

open Complex Bornology Claim1
open Arche.Lessons.First.G1Motions.Isometry
open scoped ComplexConjugate Real

/-- The line through the point `c` with the direction `w`. -/
def line (c : ℂ) (w : Circle) : Set ℂ := {z | ∃ t : ℝ, z = c + t * w}

/-- The reflection in `line c w`. The first part of the certificate says that it is the
reflection. -/
noncomputable def mirror (c : ℂ) (w : Circle) : ℂ ≃ᵢ ℂ :=
  shift c * (conjLIE.trans (rotation (w * w))).toIsometryEquiv * shift (-c)

theorem mirror_apply (c : ℂ) (w : Circle) (z : ℂ) :
    mirror c w z = c + w * w * conj (z - c) := by
  change ((w * w : Circle) : ℂ) * conj (z + -c) + c = _
  rw [Circle.coe_mul, ← sub_eq_add_neg]
  ring

theorem mul_conj_circle (w : Circle) : (w : ℂ) * conj (w : ℂ) = 1 := by simp [Complex.mul_conj]

theorem mirror_coords (c : ℂ) (w : Circle) (s t : ℝ) :
    mirror c w (c + s * w + t * (I * w)) = c + s * w - t * (I * w) := by
  rw [mirror_apply]
  have e : c + s * w + t * (I * w) - c = (s : ℂ) * w + t * (I * w) := by ring
  rw [e]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((s : ℂ) * w - t * (I * w)) * mul_conj_circle w

/-- Every point has coordinates along a line and at a right angle to it. -/
theorem exists_coords (c : ℂ) (w : Circle) (z : ℂ) :
    ∃ s t : ℝ, z = c + s * w + t * (I * w) := by
  refine ⟨((z - c) * conj (w : ℂ)).re, ((z - c) * conj (w : ℂ)).im, ?_⟩
  have h := re_add_im ((z - c) * conj (w : ℂ))
  linear_combination (-(w : ℂ)) * h - (z - c) * mul_conj_circle w

/-- The part `A` of a map `f(x) = Ax + b`. -/
noncomputable def part : (ℂ ≃ᵢ ℂ) →* (ℂ ≃ₗᵢ[ℝ] ℂ) where
  toFun f := f.toRealAffineIsometryEquiv.linearIsometryEquiv
  map_one' := by
    ext z
    have := (1 : ℂ ≃ᵢ ℂ).toRealAffineIsometryEquiv.map_vadd 0 z
    simpa using this.symm
  map_mul' f g := by
    ext z
    have h (k : ℂ ≃ᵢ ℂ) (x y : ℂ) :
        k (x + y) = k.toRealAffineIsometryEquiv.linearIsometryEquiv x + k y :=
      k.toRealAffineIsometryEquiv.map_vadd y x
    have h1 := h (f * g) z 0
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, h g, h f] at h1
    exact (add_right_cancel h1).symm

theorem part_add (f : ℂ ≃ᵢ ℂ) (x y : ℂ) : f (x + y) = part f x + f y :=
  f.toRealAffineIsometryEquiv.map_vadd y x

theorem part_apply (f : ℂ ≃ᵢ ℂ) (x : ℂ) : f x = part f x + f 0 := by
  simpa using part_add f x 0

theorem part_eq {f : ℂ ≃ᵢ ℂ} {A : ℂ ≃ₗᵢ[ℝ] ℂ} {b : ℂ} (h : ∀ x, f x = A x + b) : part f = A := by
  ext x
  have h1 := part_apply f x
  rw [h, h, map_zero, zero_add] at h1
  exact (add_right_cancel h1).symm

theorem part_shift (v : ℂ) : part (shift v) = 1 := part_eq (b := v) fun _ => rfl

theorem part_turn (c : ℂ) (a : Circle) : part (turn c a) = rotation a :=
  part_eq (b := c - a * c) fun x => by rw [turn_apply, rotation_apply]; ring

theorem part_eq_one_iff (f : ℂ ≃ᵢ ℂ) : part f = 1 ↔ ∃ v, f = shift v := by
  refine ⟨fun h => ⟨f 0, ?_⟩, ?_⟩
  · ext x
    rw [part_apply, h]
    rfl
  · rintro ⟨v, rfl⟩
    exact part_shift v

theorem conj_shift (f : ℂ ≃ᵢ ℂ) (v : ℂ) : f * shift v * f⁻¹ = shift (part f v) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, shift_apply, shift_apply, add_comm x,
    part_add, add_comm]

/-- A map of the plane that keeps distances is `Ax + b` with a linear `A` that keeps lengths. -/
theorem exists_form {f : ℂ → ℂ} (hf : ∀ x y, dist (f x) (f y) = dist x y) :
    ∃ A : ℂ →ₗ[ℝ] ℂ, (∀ x, f x = A x + f 0) ∧ ∀ x, ‖A x‖ = ‖x‖ := by
  obtain ⟨L, hL, -⟩ := exists_linearPart (V := ℂ) (W := ℂ) hf
  have h : ∀ x, f x = L x + f 0 := fun x => by simpa using hL 0 x
  refine ⟨L, h, fun x => ?_⟩
  have := hf x 0
  rwa [h x, dist_eq_norm, add_sub_cancel_right, dist_zero_right] at this

theorem form_unique {A B : ℂ →ₗ[ℝ] ℂ} {b c : ℂ} (h : ∀ x, A x + b = B x + c) : A = B ∧ b = c := by
  have h0 : b = c := by simpa using h 0
  subst h0
  exact ⟨LinearMap.ext fun x => add_right_cancel (h x), rfl⟩

/-- A map that keeps distances is an element of the group `ℂ ≃ᵢ ℂ`. -/
theorem exists_isometryEquiv {f : ℂ → ℂ} (hf : ∀ x y, dist (f x) (f y) = dist x y) :
    ∃ g : ℂ ≃ᵢ ℂ, ⇑g = f :=
  ⟨⟨Equiv.ofBijective f ((isometry_by_inner_products (V := ℂ) (W := ℂ) (X := ℂ) (Y := ℂ)).2
    inferInstance f hf), Isometry.of_dist_eq hf⟩, rfl⟩

/-- A linear map that keeps lengths is a turn about 0 or a reflection in a line through 0. -/
theorem linear_dichotomy (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (∃ a : Circle, A = rotation a) ∨ ∃ w : Circle, A = conjLIE.trans (rotation (w * w)) := by
  obtain ⟨a, h | h⟩ := linear_isometry_complex A
  · exact .inl ⟨a, h⟩
  · refine .inr ⟨Circle.exp (arg a / 2), ?_⟩
    rw [h, ← Circle.exp_add, add_halves, Circle.exp_arg]

theorem rotation_ne_mirror (a b : Circle) : rotation a ≠ conjLIE.trans (rotation b) := by
  intro h
  have h1 := congrArg (fun L : ℂ ≃ₗᵢ[ℝ] ℂ => LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) h
  have h2 : ((conjLIE.trans (rotation b)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
      ((rotation b).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := rfl
  simp only [h2, LinearMap.det_comp, det_rotation, det_conjLIE] at h1
  norm_num at h1

/-- A turn that is not the identity leaves only its centre alone. -/
theorem turn_fixed_iff {c : ℂ} {a : Circle} (ha : a ≠ 1) (x : ℂ) : turn c a x = x ↔ x = c := by
  rw [turn_apply]
  constructor
  · intro h
    have h1 : ((a : ℂ) - 1) * (x - c) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (Circle.ext (sub_eq_zero.1 h2)) ha
    · exact sub_eq_zero.1 h2
  · rintro rfl
    simp

theorem turns_not_comm {P Q : ℂ} {a b : Circle} (hPQ : P ≠ Q) (ha : a ≠ 1) (hb : b ≠ 1) :
    turn P a * turn Q b ≠ turn Q b * turn P a := by
  intro h
  have hP : turn P a P = P := (turn_fixed_iff ha P).2 rfl
  have h1 := congrArg (fun k : ℂ ≃ᵢ ℂ => k P) h
  simp only [IsometryEquiv.mul_apply, hP] at h1
  exact hPQ ((turn_fixed_iff hb P).1 ((turn_fixed_iff ha _).1 h1))

theorem commutator_turns {P Q : ℂ} {a b : Circle} (hPQ : P ≠ Q) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ v : ℂ, v ≠ 0 ∧ (turn Q b)⁻¹ * (turn P a)⁻¹ * turn Q b * turn P a = shift v := by
  obtain ⟨v, hv⟩ := (part_eq_one_iff ((turn Q b)⁻¹ * (turn P a)⁻¹ * turn Q b * turn P a)).1 (by
    simp only [map_mul, map_inv, part_turn]
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_one rotation]
    congr 1
    rw [mul_right_comm, inv_mul_cancel_right, inv_mul_cancel])
  refine ⟨v, ?_, hv⟩
  rintro rfl
  have h1 : shift 0 = 1 := by ext; simp
  rw [h1, mul_assoc, ← mul_inv_rev, inv_mul_eq_one] at hv
  exact turns_not_comm hPQ ha hb hv

theorem no_two_centres {P Q : ℂ} {a b : Circle} (hPQ : P ≠ Q) (ha : a ≠ 1) (hb : b ≠ 1)
    {F : Set ℂ} (hF : F.Nonempty) (h1 : turn P a '' F = F) (h2 : turn Q b '' F = F) :
    ¬ IsBounded F := by
  obtain ⟨v, hv, h⟩ := commutator_turns hPQ ha hb
  refine not_isBounded_of_shift hF hv ?_
  rw [← h]
  exact image_mul (image_mul (image_mul (image_inv h2) (image_inv h1)) h2) h1

/-- The claim `m2`. -/
theorem certificate :
    -- `mirror c w` is the reflection in the line through `c` with the direction `w`: every point
    -- is `c + s w + t (i w)`, where `i w` is at a right angle to `w`, and it goes to
    -- `c + s w - t (i w)`
    (∀ (c : ℂ) (w : Circle), (∀ z, ∃ s t : ℝ, z = c + s * w + t * (I * w)) ∧
      ∀ s t : ℝ, mirror c w (c + s * w + t * (I * w)) = c + s * w - t * (I * w)) ∧
    -- a map that keeps distances is `f(x) = Ax + b` with a linear `A` in exactly one way, and it is
    -- bijective, so that it belongs to the group `ℂ ≃ᵢ ℂ`
    (∀ f : ℂ → ℂ, (∀ x y, dist (f x) (f y) = dist x y) →
      (∃! p : (ℂ →ₗ[ℝ] ℂ) × ℂ, ∀ x, f x = p.1 x + p.2) ∧ ∃ g : ℂ ≃ᵢ ℂ, ⇑g = f) ∧
    -- this `A` keeps lengths; it is a turn about 0 or the reflection in a line through 0, never both
    (∀ f : ℂ → ℂ, (∀ x y, dist (f x) (f y) = dist x y) →
      ∀ (A : ℂ →ₗ[ℝ] ℂ) (b : ℂ), (∀ x, f x = A x + b) →
        (∀ x, ‖A x‖ = ‖x‖) ∧
        ((∃ a : Circle, ∀ x, A x = turn 0 a x) ∨ ∃ w : Circle, ∀ x, A x = mirror 0 w x) ∧
        ¬ ((∃ a : Circle, ∀ x, A x = turn 0 a x) ∧ ∃ w : Circle, ∀ x, A x = mirror 0 w x)) ∧
    -- `f ↦ A` is a homomorphism onto `O(2)`; its kernel is the set of the shifts; and
    -- `f t_v f⁻¹ = t_(Av)`
    (∃ p : (ℂ ≃ᵢ ℂ) →* (ℂ ≃ₗᵢ[ℝ] ℂ), (∀ f x, f x = p f x + f 0) ∧ Function.Surjective p ∧
      (p.ker : Set (ℂ ≃ᵢ ℂ)) = Set.range shift ∧
      ∀ f v, f * shift v * f⁻¹ = shift (p f v)) ∧
    -- a half turn `R` about any point, and the shift `t` by `e`: first `t` and then `R` is first `R`
    -- and then the shift by `-e`; first `R` and then `t` is, of course, `R` and then the shift by
    -- `e`; and the two results differ by `2 |e|` at every point
    (∀ c e : ℂ, turn c (Circle.exp π) * shift e = shift (-e) * turn c (Circle.exp π) ∧
      (∀ x, (turn c (Circle.exp π) * shift e) x = turn c (Circle.exp π) x - e) ∧
      (∀ x, (shift e * turn c (Circle.exp π)) x = turn c (Circle.exp π) x + e) ∧
      ∀ x, dist ((turn c (Circle.exp π) * shift e) x) ((shift e * turn c (Circle.exp π)) x)
        = 2 * ‖e‖) ∧
    -- two turns about different points, neither of them the identity
    ∀ (P Q : ℂ) (a b : Circle), P ≠ Q → turn P a ≠ 1 → turn Q b ≠ 1 →
      turn P a * turn Q b ≠ turn Q b * turn P a ∧
      (∃ v : ℂ, v ≠ 0 ∧ (turn Q b)⁻¹ * (turn P a)⁻¹ * turn Q b * turn P a = shift v) ∧
      ∀ F : Set ℂ, F.Nonempty → IsBounded F → ¬ (turn P a '' F = F ∧ turn Q b '' F = F) := by
  have ne_one : ∀ (c : ℂ) (a : Circle), turn c a ≠ 1 → a ≠ 1 := by
    rintro c a h rfl
    refine h ?_
    ext z
    rw [turn_apply]
    simp
  refine ⟨fun c w => ⟨exists_coords c w, mirror_coords c w⟩, fun f hf => ⟨?_, ?_⟩,
    fun f hf A b hA => ?_, ⟨part, part_apply, fun A => ?_, ?_, conj_shift⟩, fun c e => ?_,
    fun P Q a b hPQ ha hb => ?_⟩
  · obtain ⟨A, hA, -⟩ := exists_form hf
    refine ⟨(A, f 0), hA, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := form_unique fun x => (hp x).symm.trans (hA x)
    exact Prod.ext h1 h2
  · exact exists_isometryEquiv hf
  · obtain ⟨B, hB, hn⟩ := exists_form hf
    obtain ⟨rfl, rfl⟩ := form_unique fun x => (hA x).symm.trans (hB x)
    obtain ⟨g, rfl⟩ := exists_isometryEquiv hf
    have hp : ∀ x, A x = part g x := fun x =>
      add_right_cancel ((hA x).symm.trans (part_apply g x))
    have ht : ∀ a x, turn 0 a x = rotation a x := fun a x => by
      rw [turn_apply, rotation_apply]; ring
    have hm : ∀ w x, mirror 0 w x = conjLIE.trans (rotation (w * w)) x := fun w x => by
      rw [mirror_apply, sub_zero, zero_add]; rfl
    refine ⟨hn, ?_, ?_⟩
    · rcases linear_dichotomy (part g) with ⟨a, h⟩ | ⟨w, h⟩
      · exact .inl ⟨a, fun x => by rw [hp, h, ht]⟩
      · exact .inr ⟨w, fun x => by rw [hp, h, hm]⟩
    · rintro ⟨⟨a, h1⟩, w, h2⟩
      refine rotation_ne_mirror a (w * w) (LinearIsometryEquiv.ext fun x => ?_)
      rw [← ht, ← h1, h2, hm]
  · exact ⟨A.toIsometryEquiv, part_eq (b := 0) fun x => (add_zero _).symm⟩
  · ext f
    rw [SetLike.mem_coe, MonoidHom.mem_ker, part_eq_one_iff]
    simp only [Set.mem_range, eq_comm]
  · have h1 : ∀ x, (turn c (Circle.exp π) * shift e) x = turn c (Circle.exp π) x - e := fun x => by
      rw [IsometryEquiv.mul_apply, shift_apply, turn_apply, turn_apply, half_coe]; ring
    refine ⟨?_, h1, fun x => rfl, fun x => ?_⟩
    · ext x
      rw [h1, IsometryEquiv.mul_apply, shift_apply, sub_eq_add_neg]
    · rw [h1, IsometryEquiv.mul_apply, shift_apply, dist_eq_norm]
      have : turn c (Circle.exp π) x - e - (turn c (Circle.exp π) x + e) = -(2 * e) := by ring
      rw [this, norm_neg, norm_mul]
      norm_num
  · replace ha := ne_one P a ha
    replace hb := ne_one Q b hb
    exact ⟨turns_not_comm hPQ ha hb, commutator_turns hPQ ha hb,
      fun F hF hB h => no_two_centres hPQ ha hb hF h.1 h.2 hB⟩

end Arche.Developments.ImpossibleBrooch.Claim2
