import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Flow
import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Perturb

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Operator
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

variable {A B X Y : ℝ → E →L[ℝ] E} {L ε : ℝ}


lemma radius (ca : ContinuousOn A (Icc a c)) (hl : 0 ≤ L)
    (bl : ∀ t ∈ Icc a c, ‖A t‖ ≤ L)
    (hx : Fundamental A a c X) (v : E) (hv : ‖v‖ ≤ 1) :
    Solves (affine A 0) (closedBall 0 (Real.exp (L * (c-a)))) (Icc a c) (fun t => X t v) := by
  have sol := Flow.apply hx v
  refine ⟨?_,sol.deriv⟩
  intro t ht
  have sub : Icc a t ⊆ Icc a c := Icc_subset_Icc_right ht.2
  have q := Linear.growth ht.1 ht.2 (ca.mono sub)
    (g := (0 : ℝ → E)) continuousOn_const hl le_rfl
    (fun s hs => bl s (sub hs)) (fun s _ => by simp) (sol.mono sub)
  rw [mem_closedBall,dist_zero_right]
  simp only [hx.1,ContinuousLinearMap.id_apply,zero_mul,add_zero] at q
  exact q.trans (mul_le_of_le_one_left (Real.exp_pos _).le hv)

/-- Steps 2 and 3. Use a single closed ball for both motions, compare
their laws on it, then take the operator norm. -/
theorem bound (ac : a ≤ c) (ca : ContinuousOn A (Icc a c)) (cb : ContinuousOn B (Icc a c))
    (bl : ∀ t ∈ Icc a c, ‖A t‖ ≤ L)
    (be : ∀ t ∈ Icc a c, ‖A t - B t‖ ≤ ε)
    (hx : Fundamental A a c X) (hy : Fundamental B a c Y) :
    ‖X c - Y c‖ ≤ ε * (c-a) * Real.exp ((2*L+ε)*(c-a)) := by
  have hl := (norm_nonneg _).trans (bl _ (left_mem_Icc.mpr ac))
  have he := (norm_nonneg _).trans (be _ (left_mem_Icc.mpr ac))
  have pos := add_nonneg hl he
  let R := Real.exp ((L+ε)*(c-a))
  have pr : 0 < R := Real.exp_pos _
  have gap := sub_nonneg.mpr ac
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  have bx : ∀ t ∈ Icc a c, ‖A t‖ ≤ L+ε := fun t ht => (bl t ht).trans (le_add_of_nonneg_right he)
  have by' (t) (ht : t ∈ Icc a c) : ‖B t‖ ≤ L+ε := by
    have q := norm_le_norm_add_norm_sub' (B t) (A t)
    rw [norm_sub_rev] at q
    exact q.trans (add_le_add (bl t ht) (be t ht))
  have sx := radius ca pos bx hx v hv.le
  have sy := radius cb pos by' hy v hv.le
  have lips (t) (ht : t ∈ Icc a c) (u : E) (_ : u ∈ closedBall (0:E) R)
      (w : E) (_ : w ∈ closedBall (0:E) R) :
      ‖affine A 0 (t,u) - affine A 0 (t,w)‖ ≤ L * ‖u-w‖ := by
    simp only [affine,Pi.zero_apply,add_zero,← map_sub]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bl t ht) (norm_nonneg _))
  have change (t) (ht : t ∈ Icc a c) (u : E) (hu : u ∈ closedBall (0:E) R) :
      ‖affine A 0 (t,u) - affine B 0 (t,u)‖ ≤ ε * R := by
    rw [mem_closedBall,dist_zero_right] at hu
    simp only [affine,Pi.zero_apply,add_zero]
    exact ((A t - B t).le_opNorm u).trans (mul_le_mul (be t ht) hu (norm_nonneg _) he)
  have q := Perturb.estimate hl (mul_nonneg he pr.le)
    (Linear.cont ca continuousOn_const) (Linear.cont cb continuousOn_const) lips change sx sy
    (right_mem_Icc.mpr ac)
  simp only [hx.1,hy.1,sub_self,norm_zero,zero_add] at q
  refine q.trans_eq ?_
  rw [show (2*L+ε)*(c-a) = (L+ε)*(c-a) + L*(c-a) by ring,Real.exp_add]
  unfold R; ring
theorem unique (ca : ContinuousOn A (Icc a c))
    (hx : Fundamental A a c X) (hy : Fundamental A a c Y) : EqOn Y X (Icc a c) := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn ca
  intro t ht
  have sub : Icc a t ⊆ Icc a c := Icc_subset_Icc_right ht.2
  have q := bound (X := Y) (Y := X) ht.1 (ca.mono sub) (ca.mono sub)
    (fun s hs => hL s (sub hs)) (ε := 0) (fun _ _ => by simp)
    ⟨hy.1,fun s hs => (hy.2 s (sub hs)).mono sub⟩ ⟨hx.1,fun s hs => (hx.2 s (sub hs)).mono sub⟩
  rw [zero_mul,zero_mul] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp q)

theorem continuity (ac : a ≤ c) (ca : ContinuousOn A (Icc a c)) {η : ℝ} (pos : 0 < η) :
    ∃ δ > 0, ∀ B : ℝ → E →L[ℝ] E, ContinuousOn B (Icc a c) →
      (∀ t ∈ Icc a c, ‖A t - B t‖ ≤ δ) → ∀ X Y,
      Fundamental A a c X → Fundamental B a c Y → ‖X c - Y c‖ < η := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn ca
  let f := fun r : ℝ => r*(c-a)*Real.exp ((2*L+r)*(c-a))
  have cf : Continuous f := by unfold f; fun_prop
  have less : ∀ᶠ r in 𝓝[>] (0:ℝ), f r < η :=
    (cf.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simpa [f] using pos : f 0 < η))
  obtain ⟨δ,pδ,small⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and less).exists
  exact ⟨δ,pδ,fun _ cb h _ _ hx hy => (bound ac ca cb hL h hx hy).trans_lt small⟩

end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Operator

