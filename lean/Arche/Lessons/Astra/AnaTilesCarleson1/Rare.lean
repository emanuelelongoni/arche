import Arche.Lessons.Astra.AnaTilesCarleson1.Sparse

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Rare
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Partition
open Arche.Lessons.Astra.AnaTilesCarleson1.Decay Arche.Lessons.Astra.AnaTilesCarleson1.Basic
open Arche.Lessons.Astra.AnaTilesCarleson1.Sparse


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

/-- Step 5. Use the slightly larger measurable set J ∩ E_ω
that contains all the active points of every long tile. -/
theorem rare (he : MeasurableSet E) (r : Measurable ξ)
    (h : Mass T E ξ m) (q : Tree T t) (p : J ∈ parts T) (hs : s ∈ T)
    (long : 2*J.len < s.I.len) :
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ J.box ∧ volume.real G ≤ M * m * J.len ∧
      ∀ b ∈ T, 2*J.len < b.I.len → J.box ∩ active E ξ b ⊆ G := by
  obtain ⟨u,hu,v,f,b,d,e⟩ := supertile q p hs long
  let G := J.box ∩ region E ξ v.ω
  have g : MeasurableSet G := measurableSet_Ico.inter (meas he r _)
  have sub : G ⊆ J.box := inter_subset_left
  refine ⟨G,g,sub,?_,?_⟩
  · have l := Mpos
    have j := pos J
    have fg : volume G ≠ ⊤ := (measure_mono sub |>.trans_lt measure_Ico_lt_top).ne
    calc
      _ = ∫ _ in G, (1:ℝ) := by rw [setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ ∫ x in G, M * J.len * weight v.I x :=
        setIntegral_mono_on (integrableOn_const fg)
          ((weight_int _).const_mul _).integrableOn g (fun x hx => cost b (d x (sub hx)))
      _ ≤ _ := by
        rw [integral_const_mul,mul_right_comm M m]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (setIntegral_mono_set (weight_int _).integrableOn
          (Eventually.of_forall fun _ => (weight_pos _ _).le) (Eventually.of_forall
            (show G ⊆ region E ξ v.ω from inter_subset_right))).trans (h.2 _ hu _ f)
  · intro l hl z x hx
    exact ⟨hx.1,hx.2.1,e l hl z (high _ hx.2.2)⟩

theorem off (φ : Wave) (a : Tile → ℂ) {G : Set ℝ}
    (b : ∀ s ∈ U, J.box ∩ active E ξ s ⊆ G) (hx : x ∈ J.box) (hn : x ∉ G) :
    sel (packet φ) a E ξ U x = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  exact indicator_of_notMem (fun y => hn (b _ hs ⟨hx,y⟩)) _
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Rare

