import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Balls
open MeasureTheory Set Metric
open scoped Pointwise
noncomputable section
variable {d N : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable (Λ : AddSubgroup (Space d)) [DiscreteTopology Λ]
  (v : Fin N → Space d) (r : ℝ)

/-- Each index and lattice translate contributes one on its open ball. -/
def copies (a t : Space d) : ℝ :=
  ∑' x : Λ, (ball (a + x.val) (r/2)).indicator (fun _ => (1 : ℝ)) t

def count (t : Space d) := ∑ j, copies Λ r (v j) t

def lens (x : Space d) := volume.real (ball (0 : Space d) (r/2) ∩ ball x (r/2))

omit [DiscreteTopology Λ] in
lemma periodic (x : Λ) (t : Space d) : count Λ v r (x.val + t) = count Λ v r t := by
  unfold count copies
  apply Finset.sum_congr rfl
  intro j _
  rw [← (Equiv.addRight x).tsum_eq (fun y : Λ =>
    (ball (v j + y.val) (r/2)).indicator (fun _ => (1 : ℝ)) (x.val + t))]
  apply tsum_congr
  intro y
  simp only [Equiv.coe_addRight, AddSubgroup.coe_add, indicator, mem_ball,
    ← add_assoc, add_comm x.val t, dist_add_right]

variable {S : Set (Space d)}

lemma support (a : Space d) (hs : Bornology.IsBounded S) :
    ∃ u : Finset Λ, ∀ x : Λ, x ∉ u → ∀ t ∈ S, t ∉ ball (a + x.val) (r/2) := by
  classical
  have h : ((S - ball a (r/2)) ∩ (Λ : Set (Space d))).Finite :=
    finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete (hs.sub isBounded_ball)
      AddSubgroup.isClosed_of_discreteTopology
  let z := h.preimage (f := fun x : Λ => x.val) Subtype.coe_injective.injOn
  refine ⟨z.toFinset, fun x hx t ht hm => hx (z.mem_toFinset.mpr ⟨?_, x.property⟩)⟩
  refine ⟨t, ht, t - x.val, ?_, by simp⟩
  rw [mem_ball, ← dist_add_right _ _ x.val, sub_add_cancel]
  exact hm

/-- On any bounded measurable region the apparent infinite sum reduces
to a single finite sum, even with a locally integrable weight. -/
lemma weighted (a : Space d) (hs : Bornology.IsBounded S) (hm : MeasurableSet S)
    (w : Space d → ℝ) (hw : IntegrableOn w S) :
    IntegrableOn (fun t => copies Λ r a t * w t) S ∧
    (∫ t in S, copies Λ r a t * w t) =
      ∑' x : Λ, ∫ t in S, (ball (a + x.val) (r/2)).indicator w t := by
  classical
  obtain ⟨u, hu⟩ := support Λ r a hs
  let g := fun x : Λ => (ball (a + x.val) (r/2)).indicator w
  have hg (x : Λ) (_ : x ∈ u) : Integrable (g x) (volume.restrict S) :=
    Integrable.indicator hw measurableSet_ball
  have he : EqOn (fun t => copies Λ r a t * w t) (fun t => ∑ x ∈ u, g x t) S := by
    intro t ht
    simp only [copies]
    rw [tsum_eq_sum (s := u) (fun x hx => indicator_of_notMem (hu x hx t ht) (fun _ => (1 : ℝ))),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [g, indicator]
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum u hg) he.symm hm, ?_⟩
  rw [setIntegral_congr_fun hm he, integral_finsetSum u hg, tsum_eq_sum (s := u)]
  · intro x hx
    exact (setIntegral_congr_fun hm (g := fun _ => (0 : ℝ))
      (fun t ht => indicator_of_notMem (hu x hx t ht) _)).trans (by simp)

lemma localCount (hs : Bornology.IsBounded S) (hm : MeasurableSet S) :
    IntegrableOn (count Λ v r) S := by
  apply integrable_finsetSum
  intro j _
  simpa [IntegrableOn] using (weighted Λ r (v j) hs hm (fun _ => 1)
    (integrableOn_const hs.measure_lt_top.ne)).1

variable [Countable Λ]

lemma unfoldCell (hs : Bornology.IsBounded S) (hm : MeasurableSet S)
    (hf : IsAddFundamentalDomain Λ S volume)
    (w : Space d → ℝ) (hw : ∀ U, Bornology.IsBounded U → MeasurableSet U → IntegrableOn w U)
    (hp : ∀ (x : Λ) t, w (x.val + t) = w t) :
    IntegrableOn (fun t => count Λ v r t * w t) S ∧
    (∫ t in S, count Λ v r t * w t) = ∑ j, ∫ t in ball (v j) (r/2), w t := by
  have hi (j : Fin N) (_ : j ∈ Finset.univ) :=
    (weighted Λ r (v j) hs hm w (hw S hs hm)).1
  simp only [count, Finset.sum_mul]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(weighted Λ r (v j) hs hm w (hw S hs hm)).2,
    ← integral_indicator measurableSet_ball,
    hf.integral_eq_tsum'' _ ((integrable_indicator_iff measurableSet_ball).mpr
      (hw _ isBounded_ball measurableSet_ball)),
    ← (Equiv.neg Λ).tsum_eq (fun x : Λ =>
      ∫ t in S, (ball (v j + x.val) (r/2)).indicator w t)]
  refine tsum_congr fun x => setIntegral_congr_fun hm fun t _ => ?_
  change (ball (v j + ((-x : Λ) : Space d)) (r/2)).indicator w t =
    (ball (v j) (r/2)).indicator w (x.val + t)
  simp only [indicator, mem_ball, AddSubgroup.coe_neg, hp]
  rw [← dist_add_right t _ x.val, neg_add_cancel_right, add_comm t]

omit [DiscreteTopology Λ] [Countable Λ] in
lemma overlap (a b : Space d) :
    (∫ t in ball b (r/2), (ball a (r/2)).indicator (fun _ => (1 : ℝ)) t) =
      lens r (a - b) := by
  rw [← integral_indicator measurableSet_ball, indicator_indicator,
    ← integral_add_right_eq_self _ b]
  unfold lens
  rw [← integral_indicator_one (measurableSet_ball.inter measurableSet_ball)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [indicator, mem_inter_iff, mem_ball, Pi.one_apply]
  rw [← dist_add_right t 0 b, ← dist_add_right t (a-b) b, zero_add, sub_add_cancel]

def pairs := ∑ l, ∑ j, ∑' x : Λ, lens r (x.val + v j - v l)

lemma moments (hs : Bornology.IsBounded S) (hm : MeasurableSet S)
    (hf : IsAddFundamentalDomain Λ S volume) :
    IntegrableOn (fun t => count Λ v r t ^ 2) S ∧
    (∫ t in S, count Λ v r t) = N * volume.real (ball (0 : Space d) (r/2)) ∧
    (∫ t in S, count Λ v r t ^ 2) = pairs Λ v r := by
  obtain ⟨hi, he⟩ := unfoldCell Λ v r hs hm hf _ (fun _ => localCount Λ v r) (periodic Λ v r)
  simp only [← sq] at hi he
  refine ⟨hi, ?_, ?_⟩
  · have h := (unfoldCell Λ v r hs hm hf (fun _ => 1)
      (fun _ hu _ => integrableOn_const hu.measure_lt_top.ne) (by simp)).2
    simpa [setIntegral_const, measureReal_ball] using h
  · rw [he]
    refine Finset.sum_congr rfl fun l _ => ?_
    let s := ball (v l) (r/2)
    have h (j : Fin N) := weighted Λ r (v j) (S := s) isBounded_ball measurableSet_ball
      (fun _ => 1) (integrableOn_const measure_ball_lt_top.ne)
    simp only [mul_one] at h
    unfold count
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h j).2]
    refine tsum_congr fun x => ?_
    rw [add_comm x.val]
    exact overlap r _ _

end
end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Balls

