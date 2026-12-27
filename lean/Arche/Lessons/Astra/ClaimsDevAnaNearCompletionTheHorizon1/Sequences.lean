import Arche.Developments.TheHorizon.Claim2

/-! The walks along the lamps in `dev.ana.near.completion.the-horizon`, claim m11.
The first term has sequence index zero and corresponds to n = 1 in the reading. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Sequences

open Filter Topology
open Arche.Lessons.First.W5Near
open Arche.Developments.TheHorizon.Claim2 (lamp)

def doubles (j : ℕ) : OnePoint.X := ⟨2 * (j + 1), by omega⟩
def squares (j : ℕ) : OnePoint.X := ⟨(j + 1) ^ 2, Nat.one_le_pow _ _ (by omega)⟩

def walks : Set (ℕ → OnePoint.X) := {lamp, doubles, squares}

def alternate (k : OnePoint.X) (j : ℕ) : OnePoint.X :=
  if j % 2 = 0 then lamp 0 else k

private theorem escapes {x : ℕ → OnePoint.X} (hx : x ∈ walks) :
    ∀ M : ℕ, ∀ᶠ j in atTop, M < (x j).1 := by
  intro M
  filter_upwards [eventually_ge_atTop M] with j hj
  simp only [walks, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.lt_succ_of_le hj
  · change M < 2 * (j + 1)
    omega
  · change M < (j + 1)^2
    nlinarith

private theorem alternation (k : OnePoint.X) : CauchySeq (alternate k) ↔ k.1 = 1 := by
  constructor
  · intro h
    by_contra hk
    have ne : lamp 0 ≠ k := fun eq => hk (congrArg Subtype.val eq.symm)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h _ (dist_pos.mpr ne)
    have close := hN (2 * N) (by omega) (2 * N + 1) (by omega)
    rw [alternate, ite_eq_left (by omega), alternate, ite_eq_right (by omega)] at close
    exact (lt_irrefl _ close)
  · intro hk
    have eq : k = lamp 0 := Subtype.ext hk
    rw [eq, show alternate (lamp 0) = fun _ => lamp 0 by ext j; simp [alternate]]
    exact tendsto_const_nhds.cauchySeq

/-- Each walk settles, all ordered pairs approach each other, and each
walk approaches distance 1/k from the stationary lamp k. -/
theorem certificate :
    (∀ m n : OnePoint.X, dist m n = |1 / (m.1 : ℝ) - 1 / (n.1 : ℝ)|) ∧
    (∀ x ∈ walks, CauchySeq x) ∧
    (∀ x ∈ walks, ∀ y ∈ walks, Tendsto (fun j => dist (x j) (y j)) atTop (𝓝 0)) ∧
    (∀ x ∈ walks, ∀ k : OnePoint.X,
      Tendsto (fun j => dist (x j) k) atTop (𝓝 (1 / (k.1 : ℝ)))) ∧
    ∀ k : OnePoint.X, CauchySeq (alternate k) ↔ k.1 = 1 := by
  refine ⟨OnePoint.dist_def, fun x hx => ((OnePoint.cauchy_iff x).mpr (escapes hx)).1,
    fun x hx y hy => ?_, fun x hx k => ?_, alternation⟩
  · have h := (OnePoint.rec_tendsto (escapes hx)).dist (OnePoint.rec_tendsto (escapes hy))
    rwa [dist_self] at h
  · have h := (OnePoint.rec_tendsto (escapes hx)).dist (tendsto_const_nhds (x := OnePoint.rec k))
    rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (OnePoint.rec_pos k)] at h

end Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Sequences
