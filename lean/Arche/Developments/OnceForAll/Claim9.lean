import Arche.Developments.OnceForAll.Claim2
import Arche.Developments.OnceForAll.Claim5
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim9
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures (groupAlg)

/-!
Certificate for the claim `m9` of `dev.alg.structures.first.once-for-all`, the problem "Find the
quotient". `ℂˣ` is the group of the complex numbers other than 0, `‖z‖` is the absolute value `|z|`,
and `Circle` is the group of the complex numbers with absolute value 1. `groupAlg G` is the group `G`
with the keys product, inverse and neutral element.
-/

/-- The positive real numbers, with multiplication. -/
abbrev Positive : Type := {x : ℝ // 0 < x}

/-- `z ↦ |z|`. -/
noncomputable def size : ℂˣ →* Positive where
  toFun z := ⟨‖(z : ℂ)‖, norm_pos_iff.2 z.ne_zero⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp)

/-- `z ↦ z / |z|`. -/
noncomputable def direction : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp)⟩
  map_one' := Circle.ext (by simp)
  map_mul' z w := Circle.ext (by
    change ((z * w : ℂˣ) : ℂ) / (‖((z * w : ℂˣ) : ℂ)‖ : ℂ) = _ / _ * (_ / _)
    simp [mul_div_mul_comm])

/-- `z ↦ z²`. -/
def square : ℂˣ →* ℂˣ := powMonoidHom 2

theorem size_onto : Function.Surjective size := by
  rintro ⟨x, hx⟩
  refine ⟨Units.mk0 (x : ℂ) (by exact_mod_cast hx.ne'), Subtype.ext ?_⟩
  change ‖(x : ℂ)‖ = x
  rw [Complex.norm_real, Real.norm_of_nonneg hx.le]

theorem direction_onto : Function.Surjective direction := by
  intro c
  refine ⟨Units.mk0 (c : ℂ) c.coe_ne_zero, Circle.ext ?_⟩
  change (c : ℂ) / (‖(c : ℂ)‖ : ℂ) = c
  simp

theorem square_onto : Function.Surjective square := by
  intro w
  -- every complex number has a square root
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) two_pos
  refine ⟨Units.mk0 z ?_, Units.ext hz⟩
  rintro rfl
  exact w.ne_zero (by rw [← hz]; simp)

/-- The values `z / |z|` agree exactly when `z` is a positive multiple of `w`. -/
theorem direction_eq (z w : ℂˣ) :
    (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (w : ℂ) / (‖(w : ℂ)‖ : ℂ) ↔ ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r * w := by
  have hz : (0 : ℝ) < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero
  have hw : (0 : ℝ) < ‖(w : ℂ)‖ := norm_pos_iff.2 w.ne_zero
  have hz' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hw' : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  constructor
  · intro h
    refine ⟨‖(z : ℂ)‖ / ‖(w : ℂ)‖, div_pos hz hw, ?_⟩
    rw [Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc, ← h, mul_div_cancel₀ _ hz']
  · rintro ⟨r, hr, h⟩
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ hr']

/-- `z² = w²` says `(z - w)(z + w) = 0`. -/
theorem square_eq (z w : ℂˣ) :
    (z : ℂ) ^ 2 = (w : ℂ) ^ 2 ↔ (z : ℂ) = w ∨ (z : ℂ) = -w := sq_eq_sq_iff_eq_or_eq_neg

/-- A homomorphism `f` of groups from `ℂˣ` onto `K` describes the quotient by its kernel relation:
if `r z w` says that `f z = f w`, then `r` is a congruence `α`, and `ℂˣ/α` is isomorphic to `K`, with
the class of `z` going to `f z`. -/
theorem quotient_is {K : Type} [Group K] (f : ℂˣ →* K) (hf : Function.Surjective f)
    (r : ℂˣ → ℂˣ → Prop) (h : ∀ z w, r z w ↔ f z = f w) :
    ∃ α : Cong (groupAlg ℂˣ), α.rel = r ∧
      ∃ F : Hom α.quotient (groupAlg K), Function.Bijective F ∧ ∀ z : ℂˣ, F (α.proj z) = f z :=
  ⟨ker (Claim5.groupHom f), funext fun z => funext fun w => propext (h z w).symm,
    Claim2.iso_onto rfl hf⟩

/-- The claim `m9`. -/
theorem certificate :
    -- 1. `z ↦ |z|` is a homomorphism onto the positive real numbers, and the quotient by the relation
    -- `|z| = |w|` is this group
    (∃ f : ℂˣ →* Positive, (∀ z, (f z : ℝ) = ‖(z : ℂ)‖) ∧ Function.Surjective f ∧
      (∀ z w, f z = f w ↔ ‖(z : ℂ)‖ = ‖(w : ℂ)‖) ∧
      ∃ α : Cong (groupAlg ℂˣ), α.rel = (fun z w : ℂˣ => ‖(z : ℂ)‖ = ‖(w : ℂ)‖) ∧
        ∃ F : Hom α.quotient (groupAlg Positive), Function.Bijective F ∧
          ∀ z : ℂˣ, F (α.proj z) = f z) ∧
    -- 2. `z ↦ z / |z|` is a homomorphism onto the circle `|z| = 1`, the values agree exactly when
    -- `z = r w` for some real `r > 0`, and the quotient by this relation is the circle
    ((∀ z : ℂ, (∃ c : Circle, (c : ℂ) = z) ↔ ‖z‖ = 1) ∧
      ∃ f : ℂˣ →* Circle, (∀ z, (f z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ∧ Function.Surjective f ∧
      (∀ z w : ℂˣ, (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (w : ℂ) / (‖(w : ℂ)‖ : ℂ) ↔
        ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r * w) ∧
      ∃ α : Cong (groupAlg ℂˣ), α.rel = (fun z w : ℂˣ => ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r * w) ∧
        ∃ F : Hom α.quotient (groupAlg Circle), Function.Bijective F ∧
          ∀ z : ℂˣ, F (α.proj z) = f z) ∧
    -- 3. `z ↦ z²` is a homomorphism onto the whole group, `z² = w²` exactly when `z = w` or `z = -w`,
    -- and the quotient by this relation is the group itself
    ∃ f : ℂˣ →* ℂˣ, (∀ z, (f z : ℂ) = (z : ℂ) ^ 2) ∧ Function.Surjective f ∧
      (∀ z w : ℂˣ, (z : ℂ) ^ 2 = (w : ℂ) ^ 2 ↔ (z : ℂ) = w ∨ (z : ℂ) = -w) ∧
      ∃ α : Cong (groupAlg ℂˣ), α.rel = (fun z w : ℂˣ => (z : ℂ) = w ∨ (z : ℂ) = -w) ∧
        ∃ F : Hom α.quotient (groupAlg ℂˣ), Function.Bijective F ∧
          ∀ z : ℂˣ, F (α.proj z) = f z := by
  have k1 : ∀ z w, size z = size w ↔ ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := fun _ _ => Subtype.ext_iff
  have k2 : ∀ z w, direction z = direction w ↔
      (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (w : ℂ) / (‖(w : ℂ)‖ : ℂ) := fun _ _ => Circle.coe_inj.symm
  have k3 : ∀ z w, square z = square w ↔ (z : ℂ) ^ 2 = (w : ℂ) ^ 2 := fun _ _ => Units.ext_iff
  refine ⟨⟨size, fun _ => rfl, size_onto, k1,
      quotient_is size size_onto _ fun z w => (k1 z w).symm⟩,
    ⟨fun z => ⟨?_, fun h => ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩,
      direction, fun _ => rfl, direction_onto, direction_eq,
      quotient_is direction direction_onto _ fun z w => ((k2 z w).trans (direction_eq z w)).symm⟩,
    square, fun _ => rfl, square_onto, square_eq,
    quotient_is square square_onto _ fun z w => ((k3 z w).trans (square_eq z w)).symm⟩
  rintro ⟨c, rfl⟩
  exact c.norm_coe

end Arche.Developments.OnceForAll.Claim9
