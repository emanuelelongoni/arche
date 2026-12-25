import Arche.Lessons.FilterNet
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Nets of real numbers: the test with `ε`, uniqueness of the limit, and differences. The definitions
of a directed set (`Stages`) and of the convergence of a net (`reaches (record η) s`: every open set
around `s` contains all `η j` from some stage on) are those of `Arche.Lessons.FilterNet`. -/

namespace Arche.Lessons.First.W4Topology.NumberNets

open Set Arche.FilterNet

variable {I : Type*} [Preorder I]

/-- The net `η` of real numbers converges to `s`. -/
def Converges (η : I → ℝ) (s : ℝ) : Prop := reaches (record η) s

/-- The definition, written out. -/
theorem converges_def (η : I → ℝ) (s : ℝ) : Converges η s ↔
    ∀ U : Set ℝ, IsOpen U → s ∈ U → ∃ i, ∀ j, i ≤ j → η j ∈ U := Iff.rfl

theorem converges_iff (η : I → ℝ) (s : ℝ) :
    Converges η s ↔ ∀ ε : ℝ, 0 < ε → ∃ i, ∀ j, i ≤ j → |η j - s| < ε := by
  rw [converges_def]
  constructor
  · intro h ε hε
    obtain ⟨i, hi⟩ := h (Metric.ball s ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨i, fun j hj => by simpa [Real.dist_eq] using hi j hj⟩
  · intro h U hU hs
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU s hs
    obtain ⟨i, hi⟩ := h ε hε
    exact ⟨i, fun j hj => hb (by simpa [Real.dist_eq] using hi j hj)⟩

theorem Converges.unique (hI : Stages I) {η : I → ℝ} {s t : ℝ} (hs : Converges η s)
    (ht : Converges η t) : s = t := by
  by_contra hne
  have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨i, hi⟩ := (converges_iff η s).1 hs _ (half_pos hpos)
  obtain ⟨j, hj⟩ := (converges_iff η t).1 ht _ (half_pos hpos)
  obtain ⟨k, hik, hjk⟩ := hI.2 i j
  have h1 := hi k hik
  have h2 := hj k hjk
  have h3 := abs_sub_le s (η k) t
  rw [abs_sub_comm s (η k)] at h3
  linarith

theorem Converges.sub (hI : Stages I) {η ν : I → ℝ} {s t : ℝ} (hs : Converges η s)
    (ht : Converges ν t) : Converges (fun i => η i - ν i) (s - t) := by
  rw [converges_iff]
  intro ε hε
  obtain ⟨i, hi⟩ := (converges_iff η s).1 hs _ (half_pos hε)
  obtain ⟨j, hj⟩ := (converges_iff ν t).1 ht _ (half_pos hε)
  obtain ⟨k, hik, hjk⟩ := hI.2 i j
  refine ⟨k, fun l hl => ?_⟩
  have h1 := abs_lt.1 (hi l (hik.trans hl))
  have h2 := abs_lt.1 (hj l (hjk.trans hl))
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end Arche.Lessons.First.W4Topology.NumberNets
