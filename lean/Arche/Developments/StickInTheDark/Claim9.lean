import Arche.Lessons.First.W5Operators.DualNorm
import Arche.Lessons.First.W5Operators.Quotient

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.operators.dual-norm.stick-in-the-dark`, the problem
"How far away is a subspace?".

The proof is the one of the page: the space `Q H` in which the vectors of `H` count as zero, with
the length `len` of a class, comes from the certificate of `ana.operators.quotient`, and the
measurement of this space from that of `ana.operators.dual-norm`.
-/

open Arche.Lessons.First.W5Operators
open Arche.Lessons.First.W5Operators.Quotient (Q q len len_q len_le q_eq_zero_iff)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `f` is an honest measurement that shows `0` on all of `H`. -/
def Blind (H : Submodule ℝ V) (f : StrongDual ℝ V) : Prop := ‖f‖ ≤ 1 ∧ ∀ h ∈ H, f h = 0

/-- `|f x| = |f (x - h)| ≤ ‖x - h‖`. -/
theorem value_le {H : Submodule ℝ V} {f : StrongDual ℝ V} (hf : Blind H f) (x : V) {h : V}
    (hh : h ∈ H) : |f x| ≤ ‖x - h‖ := by
  have := (f.le_opNorm (x - h)).trans (mul_le_of_le_one_left (norm_nonneg _) hf.1)
  rwa [map_sub, hf.2 h hh, sub_zero] at this

/-- First take the class of a vector in `V/H`, and then apply an honest measurement of `V/H`. -/
theorem exists_blind {H : Submodule ℝ V} (hH : IsClosed (H : Set V)) {x : V} (hx : x ∉ H) :
    0 < len (q H x) ∧ ∃ f, Blind H f ∧ f x = len (q H x) := by
  have : Fact (IsClosed (H : Set V)) := ⟨hH⟩
  have ne : q H x ≠ 0 := fun h => hx (q_eq_zero_iff.1 h)
  obtain ⟨g, ng, hg⟩ := DualNorm.exists_functional (𝕜 := ℝ) ne
  have bound (y : V) : ‖((g : Q H →ₗ[ℝ] ℝ) ∘ₗ q H) y‖ ≤ 1 * ‖y‖ := by
    refine (g.le_opNorm (q H y)).trans ?_
    rw [ng]
    exact mul_le_mul_of_nonneg_left (len_le y) zero_le_one
  refine ⟨norm_pos_iff.2 ne, ((g : Q H →ₗ[ℝ] ℝ) ∘ₗ q H).mkContinuous 1 bound,
    ⟨LinearMap.mkContinuous_norm_le _ zero_le_one bound, fun h hh => ?_⟩, hg⟩
  change g (q H h) = 0
  rw [q_eq_zero_iff.2 hh, map_zero]

/-- The claim `m9`. -/
theorem certificate (H : Submodule ℝ V) (hH : IsClosed (H : Set V)) (x : V) (hx : x ∉ H) (d : ℝ)
    (hd : IsGLB {r : ℝ | ∃ h ∈ H, r = ‖x - h‖} d) :
    -- no honest measurement that is `0` on `H` shows more than the distance
    (∀ f, Blind H f → |f x| ≤ d) ∧
    -- some honest measurement that is `0` on `H` shows it
    (0 < d ∧ ∃ f, Blind H f ∧ f x = d) ∧
    -- so the distance is a maximum
    IsGreatest {r : ℝ | ∃ f, Blind H f ∧ r = |f x|} d ∧
    -- a place `h` and a measurement `f` that agree are both the best
    ∀ h ∈ H, ∀ f, Blind H f → ‖x - h‖ = |f x| →
      ‖x - h‖ = d ∧ (∀ h' ∈ H, ‖x - h‖ ≤ ‖x - h'‖) ∧ ∀ f', Blind H f' → |f' x| ≤ |f x| := by
  have low (f) (hf : Blind H f) : |f x| ≤ d :=
    hd.2 (by rintro _ ⟨h, hh, rfl⟩; exact value_le hf x hh)
  have e : len (q H x) = d := by
    refine IsGLB.unique ?_ hd
    rw [len_q]
    have b : BddBelow (Set.range fun u : H => ‖x - u‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    convert isGLB_ciInf b using 1
    ext r
    simp [eq_comm]
  obtain ⟨pos, f₀, h₀, e₀⟩ := exists_blind hH hx
  rw [e] at pos e₀
  refine ⟨low, ⟨pos, f₀, h₀, e₀⟩, ⟨⟨f₀, h₀, by rw [e₀, abs_of_pos pos]⟩, ?_⟩,
    fun h hh f hf eq => ⟨le_antisymm (eq.trans_le (low f hf)) (hd.1 ⟨h, hh, rfl⟩),
      fun h' hh' => eq.trans_le (value_le hf x hh'), fun f' hf' => ?_⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact low f hf
  · rw [← eq]
    exact value_le hf' x hh

end Arche.Developments.StickInTheDark.Claim9
