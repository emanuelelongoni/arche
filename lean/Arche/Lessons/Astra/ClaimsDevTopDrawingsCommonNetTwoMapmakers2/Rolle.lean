import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Rolle

open Set Filter Topology
open scoped ContDiff

private def Crowds (g : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ≠ p ∧ dist y p < ε ∧ g y = 0

private theorem vanishes {g : ℝ → ℝ} {p : ℝ} (hc : Continuous g) (h : Crowds g p) :
    g p = 0 := by
  have hp : p ∈ closure {x | g x = 0} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y,_,hy,hg⟩ := h ε hε
    exact ⟨y,hg,by rwa [dist_comm]⟩
  rw [(isClosed_eq hc continuous_const).closure_eq] at hp
  exact hp

private theorem step {g : ℝ → ℝ} {p : ℝ} (hc : Continuous g) (h : Crowds g p) :
    Crowds (deriv g) p := by
  intro ε hε
  obtain ⟨y,ne,hy,hg⟩ := h ε hε
  have hp := vanishes hc h
  rw [Real.dist_eq, abs_lt] at hy
  rcases ne.lt_or_gt with l|l
  · obtain ⟨z,⟨a,b⟩,hz⟩ := exists_deriv_eq_zero l hc.continuousOn (hg.trans hp.symm)
    exact ⟨z,b.ne, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, hz⟩
  · obtain ⟨z,⟨a,b⟩,hz⟩ := exists_deriv_eq_zero l hc.continuousOn (hp.trans hg.symm)
    exact ⟨z,a.ne', by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, hz⟩

theorem certificate (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : Set.Infinite {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ f x = 0}) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, (∃ x : ℕ → ℝ, Function.Injective x ∧
      (∀ n, x n ∈ Set.Icc (0:ℝ) 1 ∧ f (x n) = 0) ∧ Tendsto x atTop (𝓝 p)) ∧
      (∀ k : ℕ, iteratedDeriv k f p = 0) := by
  let e := Set.Infinite.natEmbedding _ hz
  let u : ℕ → ℝ := fun i => (e i).val
  obtain ⟨p,hp,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := u) (fun i => (e i).property.1)
  have hi : Function.Injective (u ∘ φ) :=
    Subtype.val_injective.comp (e.injective.comp hφ.injective)
  refine ⟨p,hp,⟨u ∘ φ, hi, fun i => (e (φ i)).property, ht⟩, ?_⟩
  have hc (k : ℕ) := hf.continuous_iteratedDeriv k (by simp)
  have crowd (k : ℕ) : Crowds (iteratedDeriv k f) p := by
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      intro ε hε
      obtain ⟨i,hit⟩ := Metric.tendsto_atTop.mp ht ε hε
      by_cases eq : (u ∘ φ) i = p
      · refine ⟨(u ∘ φ) (i+1), ?_, hit _ (by omega), (e (φ (i+1))).property.2⟩
        exact fun h => Nat.succ_ne_self i (hi (h.trans eq.symm))
      · exact ⟨_,eq,hit _ le_rfl,(e (φ i)).property.2⟩
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact step (hc k) ih
  exact fun k => vanishes (hc k) (crowd k)

end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Rolle
