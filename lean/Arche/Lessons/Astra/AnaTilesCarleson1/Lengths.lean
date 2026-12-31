import Arche.Lessons.Astra.AnaTilesCarleson1.Grid

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Lengths
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem geometric (S : Finset ℝ) (h : ∀ l ∈ S, ∃ I : D, I.len = l)
    (b : ℝ) (hb : 0 ≤ b) (p : ∀ l ∈ S, l ≤ b) :
    ∑ l ∈ S, l ≤ 2*b := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simp [hb]
  | insert l S lt ih =>
    obtain ⟨J,rfl⟩ := h l (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert (fun a => (lt _ a).false)]
    have q (x) (hx : x ∈ S) := h x (Finset.mem_insert_of_mem hx)
    have z (x) (hx : x ∈ S) : x ≤ J.len/2 := by
      obtain ⟨I,rfl⟩ := q x hx
      linarith [twice (lt _ hx)]
    linarith [ih q _ (half_pos (pos _)).le z,p _ (Finset.mem_insert_self _ _)]

def lengths (T : Finset Tile) := T.image fun s => s.I.len

theorem over_lengths {M : Type*} [AddCommMonoid M] (T : Finset Tile) (f : Tile → M) :
    ∑ s ∈ T, f s = ∑ l ∈ lengths T, ∑ s ∈ T with s.I.len = l, f s :=
  (Finset.sum_fiberwise_of_maps_to (s := T) (t := lengths T) (g := fun s : Tile => s.I.len)
    (fun _ hs => Finset.mem_image_of_mem (fun s : Tile => s.I.len) hs) f).symm

theorem short_lengths (p : ∀ s ∈ T, s.I.len ≤ 2*J.len) :
    ∑ l ∈ lengths T, l ≤ 4*J.len := by
  rw [show 4*J.len = 2*(2*J.len) by ring]
  apply geometric _ _ _ (by linarith [pos J])
  · intro l hl
    obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hl
    exact p _ h
  · intro l hl
    obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨s.I,rfl⟩
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Lengths

