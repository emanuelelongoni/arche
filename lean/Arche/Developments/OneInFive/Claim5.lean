import Arche.Lessons.First.L2Volume.Units
import Mathlib.LinearAlgebra.Dimension.Free

set_option autoImplicit false

namespace Arche.Developments.OneInFive.Claim5

open Module Arche.Lessons.First.L2Volume

/-!
Certificate for the claim `m5` of `dev.lin.det.division.one-in-five`, stated in the section
"Volumes that measure bases". A basis is an ordered basis, indexed by `Fin n`, and a volume is an
alternating multilinear function of `n` vectors with values in the ring.
-/

/-- Two bases of a real space are equivalent if the determinant of the second with respect to the
first is positive. -/
def Equivalent {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ} (c d : Basis (Fin n) ℝ W) : Prop :=
  0 < c.det d

/-- The sign of a volume other than 0 decides whether two bases are equivalent. -/
theorem equivalent_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ} (c d : Basis (Fin n) ℝ W)
    {f : W [⋀^Fin n]→ₗ[ℝ] ℝ} (hf : f ≠ 0) : Equivalent c d ↔ 0 < f c * f d := by
  have e : f = f c • c.det := AlternatingMap.eq_smul_basis_det c f
  have hc : f c ≠ 0 := fun h => hf (by rw [e, h, zero_smul])
  have hd : f d = f c * c.det d := congrArg (fun g : W [⋀^Fin n]→ₗ[ℝ] ℝ => g d) e
  rw [hd, ← mul_assoc, mul_pos_iff_of_pos_left (mul_self_pos.2 hc)]
  rfl

/-- The claim `m5`. -/
theorem certificate :
    -- `(3, 1)` and `(1, 2)` are independent over the integers, and not a basis
    (LinearIndependent ℤ ![(![3, 1] : Fin 2 → ℤ), ![1, 2]] ∧
      ¬ ∃ b : Basis (Fin 2) ℤ (Fin 2 → ℤ), ⇑b = ![![3, 1], ![1, 2]]) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℝ W] (n : ℕ), 1 ≤ n → finrank ℝ W = n →
      -- an equivalence relation with exactly two classes
      (∃ e : Equivalence (Equivalent : Basis (Fin n) ℝ W → Basis (Fin n) ℝ W → Prop),
        Nat.card (Quotient ⟨Equivalent, e⟩) = 2) ∧
      -- one volume other than 0 decides, and all of them agree
      ∀ c d : Basis (Fin n) ℝ W,
        (Equivalent c d ↔ ∃ f : W [⋀^Fin n]→ₗ[ℝ] ℝ, f ≠ 0 ∧ 0 < f c * f d) ∧
        (Equivalent c d ↔ ∀ f : W [⋀^Fin n]→ₗ[ℝ] ℝ, f ≠ 0 → 0 < f c * f d)) := by
  refine ⟨⟨?_, ?_⟩, fun W _ _ n hn hW => ⟨?_, fun c d => ?_⟩⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp at h₀ h₁
    omega
  · rintro ⟨b, hb⟩
    have h := (Pi.basisFun ℤ (Fin 2)).isUnit_det b
    rw [hb, Pi.basisFun_det_apply, Matrix.det_fin_two, Int.isUnit_iff] at h
    simp at h
  · have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
    have b : Basis (Fin n) ℝ W := finBasisOfFinrankEq ℝ W hW
    exact ⟨Units.same_equivalence b, Units.two_classes hn b⟩
  · have h₀ : c.det ≠ 0 := c.det_ne_zero
    exact ⟨⟨fun h => ⟨c.det, h₀, (equivalent_iff c d h₀).1 h⟩,
        fun ⟨f, hf, h⟩ => (equivalent_iff c d hf).2 h⟩,
      ⟨fun h f hf => (equivalent_iff c d hf).1 h, fun h => (equivalent_iff c d h₀).2 (h _ h₀)⟩⟩

end Arche.Developments.OneInFive.Claim5
