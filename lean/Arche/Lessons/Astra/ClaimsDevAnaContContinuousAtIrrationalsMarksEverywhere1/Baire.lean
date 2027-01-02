import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Baire

open Metric Set
open scoped Topology

/-- The window conditions are open and dense. Include the complement
of each forbidden point in the same countable intersection. -/
theorem outside (S : Set ℝ) (hc : S.Countable) (hd : Dense S)
    (f : ℝ → ℝ) (hf : ∀ x ∈ S, ContinuousAt f x) :
    ∃ x ∉ S, ContinuousAt f x := by
  let : Countable S := hc.to_subtype
  let U (n : ℕ) := {x : ℝ | ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V,
    dist (f y) (f z) < 1 / ((n : ℝ)+1)}
  have ho (n) : IsOpen (U n) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨V,hV,h⟩
    exact Filter.mem_of_superset (eventually_eventually_nhds.mpr hV)
      fun y hy => ⟨V,hy,h⟩
  have hu (n) : Dense (U n) := by
    apply hd.mono
    intro x hx
    let r : ℝ := 1 / ((n : ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    refine ⟨f ⁻¹' ball (f x) (r/2), hf x hx (ball_mem_nhds _ (half_pos hr)), ?_⟩
    intro y hy z hz
    have hy' : dist (f y) (f x) < r/2 := hy
    have hz' : dist (f z) (f x) < r/2 := hz
    change dist (f y) (f z) < r
    linarith [dist_triangle_right (f y) (f z) (f x)]
  let A : ℕ ⊕ S → Set ℝ := Sum.elim U fun s => {s.val}ᶜ
  have h : Dense (⋂ i, A i) := by
    apply dense_iInter_of_isOpen
    · rintro (n|s)
      · exact ho n
      · exact isClosed_singleton.isOpen_compl
    · rintro (n|s)
      · exact hu n
      · exact dense_compl_singleton s.val
  obtain ⟨x,hx⟩ := h.nonempty
  have hall := mem_iInter.mp hx
  refine ⟨x, fun hxs => hall (.inr ⟨x,hxs⟩) rfl, Metric.continuousAt_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨V,hV,hsmall⟩ := show x ∈ U n from hall (.inl n)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨δ,hδ,fun {y} hy => (hsmall y (sub hy) x (mem_of_mem_nhds hV)).trans hn⟩

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Baire
