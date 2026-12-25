import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InAndOut.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.tensors.maps.in-and-out`, stated in the problem
"Averages that count". A linear action of `G` on `V` is a homomorphism `T` from `G` to the
operators on `V`: `T (g * h) = T g * T h` and `T 1 = 1`.
-/

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]

/-- The average of the operators `T g`. -/
noncomputable def average (T : G →* Module.End ℝ V) : Module.End ℝ V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, T g

/-- The average does not change if one more `T g` is applied. -/
theorem mul_average (T : G →* Module.End ℝ V) (g : G) : T g * average T = average T := by
  rw [average, mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => (map_mul T g h).symm

/-- A vector that all `T g` leave fixed is left fixed by the average. -/
theorem average_apply_of_fixed (T : G →* Module.End ℝ V) {v : V} (hv : ∀ g, T g v = v) :
    average T v = v := by
  have h0 : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, hv, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- The image of the average consists of the fixed vectors. -/
theorem mem_range_average (T : G →* Module.End ℝ V) (v : V) :
    v ∈ LinearMap.range (average T) ↔ ∀ g, T g v = v := by
  constructor
  · rintro ⟨u, rfl⟩ g
    exact LinearMap.congr_fun (mul_average T g) u
  · exact fun hv => ⟨v, average_apply_of_fixed T hv⟩

/-- The claim `m3`. -/
theorem certificate (G : Type*) [Group G] [Fintype G] :
    -- linear actions on a real space of finite dimension
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (T : G →* Module.End ℝ V),
      (∀ g, T g * average T = average T) ∧
      average T ^ 2 = average T ∧
      (∀ v, v ∈ LinearMap.range (average T) ↔ ∀ g, T g v = v) ∧
      (Module.finrank ℝ (LinearMap.range (average T)) : ℝ) =
        (∑ g, LinearMap.trace ℝ V (T g)) / Fintype.card G) ∧
    -- actions on a finite set: the number of orbits is the average number of fixed points
    (∀ (X : Type*) [Finite X] [MulAction G X],
      (Nat.card (MulAction.orbitRel.Quotient G X) : ℝ) =
        (∑ g : G, (Nat.card {x : X // g • x = x} : ℝ)) / Fintype.card G) := by
  have h0 : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  constructor
  · intro V _ _ _ T
    refine ⟨mul_average T, ?_, mem_range_average T, ?_⟩
    · ext v
      rw [pow_two]
      exact average_apply_of_fixed T ((mem_range_average T _).1 ⟨v, rfl⟩)
    · have hP : LinearMap.IsProj (LinearMap.range (average T)) (average T) :=
        ⟨fun v => ⟨v, rfl⟩, fun v hv => average_apply_of_fixed T ((mem_range_average T v).1 hv)⟩
      rw [← hP.trace, average, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul]
  · intro X _ _
    classical
    have := Fintype.ofFinite X
    have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    rw [eq_div_iff h0, Nat.card_eq_fintype_card]
    have h' := congrArg (Nat.cast (R := ℝ)) h
    push_cast at h'
    refine Eq.trans h'.symm (Finset.sum_congr rfl fun g _ => ?_)
    rw [← Nat.card_eq_fintype_card]
    rfl

end Arche.Developments.InAndOut.Claim3
