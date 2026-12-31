import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Vertical
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Sides

/-! A transverse line in any adapted box has a single crossing on a sufficiently short segment. A locally constant regular-ray count therefore differs on the two halves of the box. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Parity

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Boxes Vertical Sides
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {S : Type} [TopologicalSpace S] [ChartedSpace P S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S] [SecondCountableTopology S]
variable {F : S → E} {D : E → ℕ}

/-- The conclusions of Steps 1 and 2, only used off the image. -/
structure Counts (F : S → E) (D : E → ℕ) : Prop where
  binary : ∀ x, D x = 0 ∨ D x = 1
  near : ∀ {y}, y ∉ range F → ∀ᶠ z in 𝓝 y, D z = D y
  count : ∀ {y}, y ∉ range F → ∀ {u}, ‖u‖ = 1 →
    (∀ p : S, ∀ t : ℝ, 0 < t → y + t • u = F p → u ∉ range (T F p)) →
    (hits (range F) y u).Finite ∧ D y = (hits (range F) y u).ncard % 2

variable (B : Box (range F))
  (sm : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ F)
  (inj : ∀ p : S, Injective (mfderiv (𝓡 2) 𝓘(ℝ,E) F p))
  (C : Counts F D)

lemma short {q u : E} (hq : q ∈ B.ψ.source) (hm : q ∈ range F) (hu : ⟪B.g q,u⟫ ≠ 0) :
    ∃ s : ℝ, 0 < s ∧
      (∀ t ∈ Icc (-s) s, q + t • u ∈ range F → t = 0) ∧
      ((q + s • u ∈ B.high ∧ q - s • u ∈ B.low) ∨
       (q + s • u ∈ B.low ∧ q - s • u ∈ B.high)) := by
  let pair (t : ℝ) := (q + t • u ∈ B.high ∧ q - t • u ∈ B.low) ∨
    (q + t • u ∈ B.low ∧ q - t • u ∈ B.high)
  have both : ∀ᶠ t : ℝ in 𝓝[>] 0, pair t := by
    rcases hu.lt_or_gt with h|h
    · have h' : 0 < ⟪B.g q,-u⟫ := by rw [inner_neg_right]; exact neg_pos.mpr h
      filter_upwards [B.away hq hm h,B.toward hq hm h'] with t a b
      exact .inr ⟨a,by simpa only [smul_neg,← sub_eq_add_neg] using b⟩
    · have h' : ⟪B.g q,-u⟫ < 0 := by rw [inner_neg_right]; exact neg_neg_of_pos h
      filter_upwards [B.toward hq hm h,B.away hq hm h'] with t a b
      exact .inl ⟨a,by simpa only [smul_neg,← sub_eq_add_neg] using b⟩
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp both
  obtain ⟨s,a,b⟩ := exists_between (show 0 < r from hr)
  refine ⟨s,a,?_,h ⟨a,b⟩⟩
  rintro t ⟨l,r⟩ e
  rcases lt_trichotomy t 0 with lt|eq|gt
  · have m : q - (-t) • u ∈ range F := by simpa using e
    rcases h (show -t ∈ Ioo (0:ℝ) _ from ⟨by linarith,by linarith⟩) with g|g
    · exact (B.off_low g.2 m).elim
    · exact (B.off_high g.2 m).elim
  · exact eq
  · rcases h ⟨gt,r.trans_lt b⟩ with g|g
    · exact (B.off_high g.1 e).elim
    · exact (B.off_low g.1 e).elim

include C
lemma same {U : Set E} (c : IsPreconnected U) (out : ∀ {x}, x ∈ U → x ∉ range F)
    {x y} (hx : x ∈ U) (hy : y ∈ U) : D x = D y := by
  exact c.constant (fun z hz => (continuousAt_const.congr_of_eventuallyEq
    (C.near (out hz))).continuousWithinAt) hx hy

lemma above {x y} (hx : x ∈ B.high) (hy : y ∈ B.high) : D x = D y :=
  same C B.upper B.off_high hx hy
lemma below {x y} (hx : x ∈ B.low) (hy : y ∈ B.low) : D x = D y :=
  same C B.lower B.off_low hx hy

include sm inj
theorem different {p : S} (hp : F p ∈ B.ψ.source)
    {x y} (hx : x ∈ B.high) (hy : y ∈ B.low) : D x ≠ D y := by
  obtain ⟨q,u,hq,hu,tr⟩ := line sm inj B hp
  have nh : ⟪B.g (F q),u⟫ ≠ 0 := mt (geom sm inj B hq u).mpr
    (tr q 0 (by simp))
  obtain ⟨s,hs,iso,side⟩ := short B hq ⟨q,rfl⟩ nh
  have cross : D (F q - s • u) ≠ D (F q + s • u) := by
    have l : F q - s • u ∉ range F := side.elim
      (fun h => B.off_low h.2) (fun h => B.off_high h.2)
    have r : F q + s • u ∉ range F := side.elim
      (fun h => B.off_high h.1) (fun h => B.off_low h.1)
    have lo := C.count l hu (fun x t _ h => tr x (t-s) (by rw [← h]; module))
    have hi := C.count r hu (fun x t _ h => tr x (s+t) (by rw [← h]; module))
    rw [lo.2,hi.2]
    exact crossing (range F) (F q) u ⟨q,rfl⟩ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) s hs iso hi.1
  rcases side with h|h
  · rw [above B C hx h.1,below B C hy h.2]; exact cross.symm
  · rw [above B C hx h.2,below B C hy h.1]; exact cross

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Parity
