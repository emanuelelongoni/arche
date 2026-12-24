import Arche.Lessons.ComplexDynamics.Shared
import Arche.Lessons.ComplexAnalysis.Rouche

/-! The Julia set of a polynomial has no isolated points and no interior points. -/

open Set Metric Filter Topology Polynomial
open Arche.Lessons.ComplexDynamics.FatouJulia Arche.Lessons.ComplexDynamics.Shared
open Arche.Lessons.ComplexAnalysis.Argument
namespace Arche.Lessons.ComplexDynamics.Perfect

variable {P : ℂ[X]} {z₀ : ℂ} {s : ℝ}

/-- Step 1. An open subset of the boundary would consist of interior points of `K`. -/
lemma no_interior (hd : 2 ≤ P.natDegree) : interior (julia P) = ∅ := by
  by_contra! h
  obtain ⟨z, hz⟩ := h
  exact (interior_subset hz).2 (interior_mono (julia_sub hd) hz)

/-! ### Step 2 -/

lemma punctured (z₀ : ℂ) (s : ℝ) : IsPreconnected (closedBall z₀ s \ {z₀}) := by
  have e : closedBall z₀ s \ {z₀} =
      (fun q : ℝ × ℝ => z₀ + q.1*Complex.exp (q.2*Complex.I)) '' (Ioc 0 s ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_closedBall, dist_eq_norm] at h1
      exact ⟨(‖z-z₀‖, (z-z₀).arg), ⟨⟨norm_pos_iff.mpr (sub_ne_zero.mpr h2), h1⟩, trivial⟩, by
        simp only [Complex.norm_mul_exp_arg_mul_I]; ring⟩
    · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h1]
        exact h2
      · intro h
        have h : (t:ℂ)*Complex.exp (θ*Complex.I) = 0 := by simpa using h
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne') (Complex.exp_ne_zero _) h
  rw [e]
  exact (isPreconnected_Ioc.prod isPreconnected_univ).image _ (by fun_prop)

lemma isolated (hd : 2 ≤ P.natDegree) (hz : z₀ ∈ julia P) (hs : 0 < s)
    (h : closedBall z₀ s ∩ julia P ⊆ {z₀}) : closedBall z₀ s ∩ filled P = {z₀} := by
  have hK := julia_sub hd hz
  have cover : closedBall z₀ s \ {z₀} ⊆ interior (filled P) ∪ (filled P)ᶜ := by
    intro w hw
    by_cases k : w ∈ filled P
    · refine .inl (by_contra fun hi => hw.2 (h ⟨hw.1, subset_closure k, hi⟩))
    · exact .inr k
  rcases (punctured z₀ s).subset_or_subset isOpen_interior
    (compact_filled hd).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover with a | a
  · refine (hz.2 (mem_interior.mpr ⟨ball z₀ s, fun w hw => ?_, isOpen_ball, mem_ball_self hs⟩)).elim
    by_cases e : w = z₀
    · exact e ▸ hK
    · exact interior_subset (a ⟨ball_subset_closedBall hw, e⟩)
  · ext w
    constructor
    · intro hw
      by_contra e
      exact a ⟨hw.1, e⟩ hw.2
    · rintro rfl
      exact ⟨mem_closedBall_self hs.le, hK⟩

/-! ### Step 3 -/

lemma escape_compact (hd : 2 ≤ P.natDegree) {S : Set ℂ} (hS : IsCompact S)
    (h : Disjoint S (filled P)) : ToInfinity (iter P) S := by
  refine hS.induction_on (p := ToInfinity (iter P)) (fun M => by simp)
    (fun A B hAB hB M => (hB M).mono fun n hn z hz => hn z (hAB hz))
    (fun A B hA hB M => ((hA M).and (hB M)).mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z)) ?_
  intro z hz
  obtain ⟨r, hr, e⟩ := uniform_escape hd (disjoint_left.mp h hz)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr), e⟩

-- A function without zeros on the circle and with a zero in the disc has a positive count.
lemma count_ne_zero {f : ℂ → ℂ} (hs : 0 < s) (hf : AnalyticOnNhd ℂ f (closedBall z₀ s))
    (hn : ∀ z ∈ sphere z₀ s, f z ≠ 0) (h0 : f z₀ = 0) : count f (closedBall z₀ s) ≠ 0 := by
  have fin := finiteZeros hs.le hf hn
  have mem := mem_closedBall_self (x := z₀) hs.le
  rw [count, dite_eq_left fin]
  intro e
  have o := (Finset.sum_eq_zero_iff.mp e) z₀ (fin.mem_toFinset.mpr ⟨mem, h0⟩)
  rw [analyticOrderNatAt, ENat.toNat_eq_zero, (hf z₀ mem).analyticOrderAt_eq_zero] at o
  rcases o with o | o
  · exact o h0
  · have eq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall z₀ s).isPreconnected mem (analyticOrderAt_eq_top.mp o)
    have hw := circleMap_mem_sphere z₀ hs.le 0
    exact hn _ hw (eq (sphere_subset_closedBall hw))

lemma single (hd : 2 ≤ P.natDegree) (hs : 0 < s) (h : closedBall z₀ s ∩ filled P = {z₀}) :
    filled P = {z₀} := by
  obtain ⟨R, h0, hR⟩ := radius hd
  have KR (z : ℂ) (hz : z ∈ filled P) (n : ℕ) : ‖iter P n z‖ ≤ R := by
    rw [filled_eq h0 hR] at hz
    exact hz n
  have hz : z₀ ∈ filled P := (h.symm.subset rfl).2
  have dis : Disjoint (sphere z₀ s) (filled P) := by
    rw [disjoint_left]
    intro z h1 h2
    have e : z = z₀ := h.subset ⟨sphere_subset_closedBall h1, h2⟩
    rw [e, mem_sphere, dist_self] at h1
    exact hs.ne h1
  obtain ⟨n, hn⟩ := (escape_compact hd (isCompact_sphere z₀ s) dis (3*R+1)).exists
  have all (w : ℂ) (hw : w ∈ filled P) : w = iter P n z₀ := by
    let F := fun z => iter P n z - iter P n z₀
    let G := fun _ : ℂ => iter P n z₀ - w
    have an : AnalyticOnNhd ℂ F (closedBall z₀ s) := fun z _ =>
      ((iter_diff n).analyticAt z).sub analyticAt_const
    have lower (z : ℂ) (hz' : z ∈ sphere z₀ s) : 2*R < ‖F z‖ := by
      have := norm_sub_norm_le (iter P n z) (iter P n z₀)
      linarith [hn z hz', KR z₀ hz n]
    have upper : ‖iter P n z₀ - w‖ ≤ 2*R := by
      have := norm_sub_le (iter P n z₀) w
      have h2 : ‖w‖ ≤ R := KR w hw 0
      linarith [KR z₀ hz n]
    have cmp := ComplexAnalysis.Rouche.rouche (g := G) hs.le an (fun _ _ => analyticAt_const)
      fun z hz' => upper.trans_lt (lower z hz')
    have pos := count_ne_zero hs an (fun z hz' e => by
      have := lower z hz'
      rw [e, norm_zero] at this
      linarith) (sub_self _)
    obtain ⟨z, hzE, e⟩ : ∃ z ∈ closedBall z₀ s, F z + G z = 0 := by
      by_contra! no
      have : zeros (fun z => F z + G z) (closedBall z₀ s) = ∅ :=
        eq_empty_of_forall_notMem fun z hz => no z hz.1 hz.2
      exact pos (by rw [cmp]; simp [count, this])
    have e : iter P n z = w := by simp only [F, G] at e; linear_combination e
    have hzK : z ∈ filled P := by
      obtain ⟨M, hM⟩ := hw
      have inv : ∀ m, iter P m z ∈ filled P → z ∈ filled P := by
        intro m
        induction m with
        | zero => exact id
        | succ m ih => exact fun h => ih (by rw [iter_succ] at h; exact preimage_filled.subset h)
      exact inv n (e ▸ ⟨M, hM⟩)
    rw [← e, h.subset ⟨hzE, hzK⟩]
  refine Subset.antisymm (fun w hw => (all w hw).trans (all z₀ hz).symm) ?_
  rintro _ rfl
  exact hz

/-! ### Step 4 -/

lemma not_single (hd : 2 ≤ P.natDegree) : filled P ≠ {z₀} := by
  intro h
  obtain ⟨α, -, hα⟩ := only_root hd (c := z₀) (e := z₀) fun w hw => by
    have : w ∈ filled P := preimage_filled.subset (show P.eval w ∈ filled P by rw [h, hw]; rfl)
    rwa [h] at this
  have := disc_of_power hd hα
  rw [h, interior_singleton] at this
  exact this

/-- ana.complex-dynamics.perfect.proof. Each disc around a point of the Julia set of a polynomial
of degree at least `2` contains infinitely many points of it, and it has no interior points. -/
theorem perfect (P : ℂ[X]) (hd : 2 ≤ P.natDegree) :
    (∀ z ∈ julia P, ∀ ε > 0, (ball z ε ∩ julia P).Infinite) ∧ interior (julia P) = ∅ := by
  refine ⟨fun z hz ε hε fin => ?_, no_interior hd⟩
  -- finitely many points in a disc make the centre isolated
  have cl : IsClosed ((ball z ε ∩ julia P) \ {z}) := (fin.subset sdiff_subset).isClosed
  obtain ⟨t, ht, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds z hε) (cl.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine not_single hd (single hd ht (isolated hd hz ht fun w hw => ?_))
  by_contra e
  exact (hs hw.1).2 ⟨⟨(hs hw.1).1, hw.2⟩, e⟩

end Arche.Lessons.ComplexDynamics.Perfect
