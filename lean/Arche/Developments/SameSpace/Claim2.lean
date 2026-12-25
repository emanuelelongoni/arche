import Mathlib
import Arche.Developments.OpenSetsOnly.Claim1
import Arche.Lessons.First.W4Topology.Squeeze

set_option autoImplicit false

namespace Arche.Developments.SameSpace.Claim2

/-!
Certificate for the claim `m2` of `dev.top.nearness.homeomorphism-tests.the-same-space`, stated in
the section "What can be carried over".

`X ≃ₜ Y` is the type of all homeomorphisms from `X` to `Y`. A distance is a function `d` of two
points with `IsMetric d`; `IsOpenFor d` and `ConvergesFor d` are its open sets and its convergent
sequences, defined with balls. `Squeeze.h x` is `x / (1 + |x|)`.
-/

open Set Filter Topology
open Arche.Developments.OpenSetsOnly.Claim1 (IsMetric IsOpenFor ConvergesFor ball)
open Arche.Lessons.First.W4Topology

/-- The terms of `a` come as close to each other as one likes, from some place on. -/
def CauchyFor {X : Type*} (d : X → X → ℝ) (a : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (a m) (a n) < ε

/-- Every Cauchy sequence converges. -/
def CompleteFor {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ a : ℕ → X, CauchyFor d a → ∃ x, ConvergesFor d a x

/-- Each point forms an open set by itself. -/
def PointsOpen (X : Type*) [TopologicalSpace X] : Prop := ∀ x : X, IsOpen ({x} : Set X)

/-- The space is a union of two open sets that have no common point and are not empty. -/
def InTwoParts (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∩ V = ∅ ∧ U ∪ V = univ

/-- Every continuous real function on the space is bounded. -/
def FunctionsBounded (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ C, ∀ x, |f x| ≤ C

section carried
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem pointsOpen (e : X ≃ₜ Y) (h : PointsOpen X) : PointsOpen Y := fun y => by
  have := e.isOpenMap _ (h (e.symm y))
  rwa [image_singleton, e.apply_symm_apply] at this

theorem inTwoParts (e : X ≃ₜ Y) : InTwoParts X → InTwoParts Y := by
  rintro ⟨U, V, hU, hV, nU, nV, h1, h2⟩
  refine ⟨e '' U, e '' V, e.isOpenMap _ hU, e.isOpenMap _ hV, nU.image _, nV.image _, ?_, ?_⟩
  · rw [← image_inter e.injective, h1, image_empty]
  · rw [← image_union, h2, image_univ, e.surjective.range_eq]

theorem functionsBounded (e : X ≃ₜ Y) (h : FunctionsBounded X) : FunctionsBounded Y := by
  intro f hf
  obtain ⟨C, hC⟩ := h (f ∘ e) (hf.comp e.continuous)
  refine ⟨C, fun y => ?_⟩
  have := hC (e.symm y)
  rwa [Function.comp_apply, e.apply_symm_apply] at this

end carried

section borrowed
/-! A distance borrowed from the line: `|f x - f y|`. -/
variable {X : Type*} {f : X → ℝ}

theorem borrowed_metric (hf : Function.Injective f) : IsMetric (fun x y => |f x - f y|) where
  nonneg _ _ := abs_nonneg _
  eq_zero x y := by rw [abs_eq_zero, sub_eq_zero, hf.eq_iff]
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem borrowed_open [TopologicalSpace X] (hf : IsInducing f) (U : Set X) :
    IsOpen U ↔ IsOpenFor (fun x y => |f x - f y|) U := by
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ => ?_
  rw [hf.nhds_eq_comap, (Metric.nhds_basis_ball.comap f).mem_iff]
  rfl

theorem borrowed_complete (hf : Function.Surjective f) :
    CompleteFor (fun x y => |f x - f y|) := by
  intro a ha
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff (u := f ∘ a).2 ha)
  obtain ⟨x, rfl⟩ := hf z
  exact ⟨x, Metric.tendsto_atTop.1 hz⟩

end borrowed

/-- The usual distance on a set of real numbers. -/
def usual (S : Set ℝ) (x y : S) : ℝ := |(x : ℝ) - y|

/-- The numbers `h(1), h(2), h(3), …` as points of `(-1, 1)`. -/
noncomputable def squeezed (n : ℕ) : Ioo (-1 : ℝ) 1 := Squeeze.hHomeo ((n : ℝ) + 1)

theorem squeezed_val (n : ℕ) : (squeezed n : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  change ((n : ℝ) + 1) / (1 + |(n : ℝ) + 1|) = _
  rw [abs_of_nonneg (by positivity)]
  congr 1
  ring

theorem cauchy_dh : CauchyFor Squeeze.dh (fun n : ℕ => (n : ℝ) + 1) :=
  Squeeze.squeeze.2.2.2.2.2.1

theorem no_limit_dh (x : ℝ) : ¬ ConvergesFor Squeeze.dh (fun n : ℕ => (n : ℝ) + 1) x :=
  Squeeze.no_limit x

theorem line_complete : CompleteFor (fun x y : ℝ => |x - y|) :=
  borrowed_complete (f := id) Function.surjective_id

theorem interval_not_limit (x : Ioo (-1 : ℝ) 1) : ¬ ConvergesFor (usual _) squeezed x := by
  intro h
  refine no_limit_dh (Squeeze.g x) fun r hr => ?_
  obtain ⟨N, hN⟩ := h r hr
  refine ⟨N, fun n hn => ?_⟩
  have h1 : |Squeeze.h ((n : ℝ) + 1) - x| < r := hN n hn
  have h2 : Squeeze.dh ((n : ℝ) + 1) (Squeeze.g x) < r := by rwa [Squeeze.dh, Squeeze.h_g x.2]
  exact h2

theorem interval_not_complete : ¬ CompleteFor (usual (Ioo (-1) 1)) := fun h =>
  let ⟨x, hx⟩ := h squeezed cauchy_dh
  interval_not_limit x hx

theorem line_not_cauchy : ¬ CauchyFor (fun x y : ℝ => |x - y|) (fun n : ℕ => (n : ℝ) + 1) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  have := hN (N + 1) (Nat.le_succ N) N le_rfl
  push_cast at this
  rw [show (N : ℝ) + 1 + 1 - (N + 1) = 1 by ring, abs_one] at this
  exact lt_irrefl _ this

/-- `m2`. -/
theorem certificate :
    -- what a homeomorphism carries over
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y),
      (∀ (x : ℕ → X) (p : X),
        Tendsto x atTop (𝓝 p) ↔ Tendsto (fun n => f (x n)) atTop (𝓝 (f p))) ∧
      (PointsOpen X ↔ PointsOpen Y) ∧ (InTwoParts X ↔ InTwoParts Y) ∧
      (FunctionsBounded X ↔ FunctionsBounded Y)) ∧
    -- the line is complete, `(-1, 1)` is not, and they are homeomorphic by `h`
    (CompleteFor (fun x y : ℝ => |x - y|) ∧ ¬ CompleteFor (usual (Ioo (-1) 1)) ∧
      ∃ H : ℝ ≃ₜ Ioo (-1 : ℝ) 1, (∀ x, (H x : ℝ) = x / (1 + |x|)) ∧
        -- `1, 2, 3, …` is no Cauchy sequence, its image `1/2, 2/3, 3/4, …` is one, without a limit
        ¬ CauchyFor (fun x y : ℝ => |x - y|) (fun n : ℕ => (n : ℝ) + 1) ∧
        (∀ n : ℕ, (H ((n : ℝ) + 1) : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 2)) ∧
        CauchyFor (usual (Ioo (-1) 1)) (fun n : ℕ => H ((n : ℝ) + 1)) ∧
        ¬ ∃ x, ConvergesFor (usual (Ioo (-1) 1)) (fun n : ℕ => H ((n : ℝ) + 1)) x) ∧
    -- the new distance on the line
    (∃ d : ℝ → ℝ → ℝ, (∀ x y, d x y = |x / (1 + |x|) - y / (1 + |y|)|) ∧ IsMetric d ∧
      (∀ U : Set ℝ, IsOpen U ↔ IsOpenFor d U) ∧ CauchyFor d (fun n : ℕ => (n : ℝ) + 1) ∧
      ¬ ∃ x, ConvergesFor d (fun n : ℕ => (n : ℝ) + 1) x) := by
  have hi : Function.Injective Squeeze.h := Function.LeftInverse.injective Squeeze.g_h
  have hind : IsInducing Squeeze.h := IsInducing.subtypeVal.comp Squeeze.hHomeo.isInducing
  exact ⟨fun X Y _ _ f => ⟨fun x p => f.isInducing.tendsto_nhds_iff,
      ⟨pointsOpen f, pointsOpen f.symm⟩, ⟨inTwoParts f, inTwoParts f.symm⟩,
      ⟨functionsBounded f, functionsBounded f.symm⟩⟩,
    ⟨line_complete, interval_not_complete, Squeeze.hHomeo, fun _ => rfl, line_not_cauchy,
      squeezed_val, cauchy_dh, fun ⟨x, hx⟩ => interval_not_limit x hx⟩,
    ⟨Squeeze.dh, fun _ _ => rfl, borrowed_metric hi, borrowed_open hind, cauchy_dh,
      fun ⟨x, hx⟩ => no_limit_dh x hx⟩⟩

end Arche.Developments.SameSpace.Claim2
