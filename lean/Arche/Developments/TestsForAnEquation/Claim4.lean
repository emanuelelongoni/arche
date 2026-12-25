import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TestsForAnEquation.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.spectral.adjoint.tests-for-an-equation`, stated in the
problem "Heights and round trips".

`V` is the set of the vertices and `E` the set of the edges; the edge `e` goes from `s e` to `t e`.
Several edges between the same vertices, and edges from a vertex to itself, are allowed.
-/

variable {V E : Type*}

/-- The differences of the heights `h` along the edges. -/
def d (s t : E → V) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun h e := h (t e) - h (s e)
  map_add' h k := by funext e; simp only [Pi.add_apply]; ring
  map_smul' c h := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- What arrives at the vertex `p` minus what leaves it. -/
def dStar [Fintype E] [DecidableEq V] (s t : E → V) (g : E → ℝ) (p : V) : ℝ :=
  ∑ e with t e = p, g e - ∑ e with s e = p, g e

/-- `⟨d h, g⟩ = ⟨h, d* g⟩`. -/
theorem adjoint_eq [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V) (h : V → ℝ)
    (g : E → ℝ) : ∑ e, d s t h e * g e = ∑ p, h p * dStar s t g p := by
  have key : ∀ r : E → V, ∑ p, h p * ∑ e with r e = p, g e = ∑ e, h (r e) * g e := by
    intro r
    rw [← Finset.sum_fiberwise Finset.univ r]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  simp only [dStar, mul_sub, Finset.sum_sub_distrib, key]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => sub_mul _ _ _

/-- The tests are enough: `b` is some `d h` exactly if it passes them all. -/
theorem range_iff [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V) (b : E → ℝ) :
    (∃ h, d s t h = b) ↔ ∀ g, (∀ p, dStar s t g p = 0) → ∑ e, b e * g e = 0 := by
  classical
  constructor
  · rintro ⟨h, rfl⟩ g hg
    simp [adjoint_eq, hg]
  · intro H
    by_contra hb
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range (d s t)) hb
    have hrep : ∀ y : E → ℝ, f y = ∑ e, y e * f (Pi.single e 1) := fun y => by
      rw [LinearMap.pi_apply_eq_sum_univ f y]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [smul_eq_mul]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    refine hf ((hrep b).trans (H _ fun p => ?_))
    have h1 : f (d s t (Pi.single p 1)) = 0 := hle ⟨_, rfl⟩
    rw [hrep, adjoint_eq] at h1
    simpa [Pi.single_apply] using h1

/-- The claim `m4`. -/
theorem certificate :
    (∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V),
      -- `d*` is the adjoint of `d`
      (∀ (h : V → ℝ) (g : E → ℝ),
        ∑ e, (h (t e) - h (s e)) * g e =
          ∑ p, h p * (∑ e with t e = p, g e - ∑ e with s e = p, g e)) ∧
      -- `b` consists of differences of heights if and only if it passes all tests
      (∀ b : E → ℝ, (∃ h : V → ℝ, ∀ e, h (t e) - h (s e) = b e) ↔
        ∀ g : E → ℝ, (∀ p, ∑ e with t e = p, g e - ∑ e with s e = p, g e = 0) →
          ∑ e, b e * g e = 0)) ∧
    -- the triangle with the edges `0 → 1`, `1 → 2`, `2 → 0`
    (∀ b : Fin 3 → ℝ, (∃ h : Fin 3 → ℝ, ∀ e, h (e + 1) - h e = b e) ↔ b 0 + b 1 + b 2 = 0) := by
  refine ⟨fun s t => ⟨adjoint_eq s t, fun b => ?_⟩, fun b => ⟨?_, fun hb => ?_⟩⟩
  · exact (exists_congr fun h => funext_iff.symm).trans (range_iff s t b)
  · rintro ⟨h, hh⟩
    rw [← hh 0, ← hh 1, ← hh 2]
    change h 1 - h 0 + (h 2 - h 1) + (h 0 - h 2) = 0
    ring
  · refine ⟨![0, b 0, b 0 + b 1], fun e => ?_⟩
    fin_cases e
    · change b 0 - 0 = b 0
      ring
    · change b 0 + b 1 - b 0 = b 1
      ring
    · change 0 - (b 0 + b 1) = b 2
      linear_combination -hb

end Arche.Developments.TestsForAnEquation.Claim4
