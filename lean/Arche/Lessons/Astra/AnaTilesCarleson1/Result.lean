import Arche.Lessons.Astra.AnaTilesCarleson1.Examples
import Arche.Lessons.Astra.AnaTilesCarleson1.Phase
import Arche.Lessons.Astra.AnaTilesCarleson1.Sum
import Arche.Lessons.Astra.AnaTilesCarleson1.Top

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Result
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Decay
open Arche.Lessons.Astra.AnaTilesCarleson1.Norms
open Arche.Lessons.Astra.AnaTilesCarleson1.Bounds
open Arche.Lessons.Astra.AnaTilesCarleson1.Basic
open Arche.Lessons.Astra.AnaTilesCarleson1.Top


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem bound (ok : Allowed φ) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (tr : Tree T t) :
    (∫ x, ‖sel (packet φ) a E ξ T x‖) ≤ (A φ + Sum.total φ) * σ * m * t.I.len := by
  have tr' : Tree (T.erase t) t := fun s hs => tr s (Finset.mem_of_mem_erase hs)
  have tail := Sum.subtotal ok he r (erase_size _ h) (erase_mass _ q) tr' (strict_top tr)
  rw [add_mul,add_mul,add_mul]
  by_cases p : t ∈ T
  · have v (x) : sel (packet φ) a E ξ T x =
        (active E ξ t).indicator (piece (packet φ) a t) x +
        sel (packet φ) a E ξ (T.erase t) x :=
      (Finset.add_sum_erase T (fun s => (active E ξ s).indicator (piece (packet φ) a s) x) p).symm
    have i := (selected_int φ a he r t).norm
    have j := (sum_int φ a he r (T.erase t)).norm
    refine le_trans ?_ (add_le_add (single_top φ he r h q p) tail)
    rw [← integral_add i j]
    refine integral_mono (sum_int φ a he r T).norm (i.add j) (fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [v];exact norm_add_le _ _
  rw [Finset.erase_eq_of_notMem p] at tail
  exact tail.trans (le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (mul_nonneg (Ann _) h.1) q.1) (pos _).le))

theorem supported_l2 {h : Sig} (he : MeasurableSet E) (fe : volume E < ∞)
    (mh : Measurable h) (le : ∀ x ∈ E, ‖h x‖ ≤ 1) (out : ∀ x ∉ E, h x = 0) : MemLp h 2 volume := by
  apply (memLp_indicator_const 2 he.nullMeasurableSet (1:ℝ) (Or.inr fe.ne)).mono'
    mh.aestronglyMeasurable
  filter_upwards with x
  by_cases b : x ∈ E
  · rw [indicator_of_mem b];exact le x b
  rw [indicator_of_notMem b,out x b,norm_zero]

theorem integrals {f h : Sig} (φ : Wave) (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (ξ : ℝ → ℝ) (s : Tile) :
    Integrable (fun x => f x * conj (packet φ s x)) ∧
    IntegrableOn (fun x => packet φ s x * conj (h x)) (ξ ⁻¹' s.ω.second.box) := by
  have hp : MemLp (packet φ s) 2 volume := by
    rw [show packet φ s = ⇑(Packets.wave φ s) from (funext (Packets.as_packet φ s)).symm]
    exact (Packets.wave φ s).memLp 2 (by simp)
  exact ⟨hf.integrable_mul hp.star,(hp.integrable_mul hh.star).integrableOn⟩

/-- The contribution of one tree. Size and mass are expressed by
their defining systems of bounds, over all upper subtrees with any
top and over all supertiles respectively. The constant precedes all
choices of data, the tree and its top. -/
theorem certificate (φ : Wave) (ok : Allowed φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Set ℝ), MeasurableSet E → volume E < ∞ →
    ∀ ξ : ℝ → ℝ, Measurable ξ → ∀ f : Sig, MemLp f 2 volume →
    ∀ h : Sig, Measurable h → (∀ x ∈ E, ‖h x‖ ≤ 1) → (∀ x ∉ E, h x = 0) →
    ∀ (T : Finset Tile) (t : Tile), Tree T t → ∀ σ m : ℝ,
      Size T (coef φ f) σ → Mass T E ξ m →
      (∀ s ∈ T, Integrable (fun x => f x * conj (packet φ s x)) ∧
        IntegrableOn (fun x => packet φ s x * conj (h x)) (ξ ⁻¹' s.ω.second.box)) ∧
      model φ T f h ξ ≤ C * σ * m * t.I.len := by
  refine ⟨A φ + Sum.total φ,add_nonneg (Ann _) (Sum.total_nn _),?_⟩
  intro E he fe ξ r f hf h mh le out T t tr σ m sz ma
  exact ⟨fun s _ => integrals φ hf (supported_l2 he fe mh le out) ξ s,
    (Phase.align φ f he r mh le out T).trans
      (bound ok he r (Phase.adjust sz h ξ) ma tr)⟩
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Result

