import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Chords
open Set Filter Topology
noncomputable section

abbrev J := Icc (0:ℝ) 1

structure Loaded (f u : ℝ → ℝ) : Prop where
  cf : ContinuousOn f J
  pos : ∀ x ∈ J, 0 ≤ f x
  cu : ContinuousOn u J
  left : u 0 = 0
  right : u 1 = 0
  diff : DifferentiableOn ℝ u J
  diff' : DifferentiableOn ℝ (deriv u) (Ioo 0 1)
  law : ∀ x ∈ Ioo 0 1, deriv (deriv u) x = -f x

/-- Use the nodal interpolation characterization from ana.pieces.string-exact. -/
structure Polygon (u v : ℝ → ℝ) (s : Finset ℝ) : Prop where
  nodes : ↑s ⊆ J
  ends : 0 ∈ s ∧ 1 ∈ s
  cont : ContinuousOn v J
  exactAt : ∀ x ∈ s, v x = u x
  pieces : ∀ x ∈ J, ∃ a ∈ s, ∃ b ∈ s, a < b ∧ x ∈ Icc a b ∧
    ∃ c d : ℝ, ∀ y ∈ Icc a b, v y = c*y+d

variable {f u v : ℝ → ℝ} {s : Finset ℝ}

private lemma below (h : Loaded f u) (p : Polygon u v s) :
    ∀ x ∈ J, v x ≤ u x := by
  have hc : ConcaveOn ℝ J u := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) h.cu (h.diff.mono interior_subset)
    · simpa only [J, interior_Icc] using h.diff'
    · intro x hx
      rw [interior_Icc] at hx
      exact (h.law x hx).trans_le (neg_nonpos.mpr (h.pos x (Ioo_subset_Icc_self hx)))
  intro x hx
  obtain ⟨a,ha,b,hb,hab,⟨l,r⟩,c,d,eq⟩ := p.pieces x hx
  have t := sub_pos.mpr hab
  let A := (b-x)/(b-a)
  let B := (x-a)/(b-a)
  have e : A+B = 1 := by unfold A B; field_simp; ring
  have m : A*a+B*b = x := by unfold A B; field_simp; ring
  have q := hc.2 (p.nodes ha) (p.nodes hb) (show 0 ≤ A from div_nonneg (by linarith) t.le)
    (show 0 ≤ B from div_nonneg (by linarith) t.le) e
  simp only [smul_eq_mul,m,← p.exactAt a ha,← p.exactAt b hb,eq a (left_mem_Icc.mpr hab.le),
    eq b (right_mem_Icc.mpr hab.le)] at q
  rw [eq x ⟨l,r⟩]
  linarith [congrArg (fun y => c*y) m, congrArg (fun y => d*y) e]

private lemma less (h : Loaded f u) (p : Polygon u v s) (load : ∃ x ∈ J, 0 < f x) :
    (∫ x in (0:ℝ)..1, v x) < ∫ x in (0:ℝ)..1, u x := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one p.cont h.cu (fun x hx => below h p x (Ioc_subset_Icc_self hx))
  by_contra! he
  obtain ⟨x,hx,hpos⟩ := load
  obtain ⟨a,ha,b,hb,hab,hx',c,d,eq⟩ := p.pieces x hx
  have sub : Icc a b ⊆ J := Icc_subset_Icc (p.nodes ha).1 (p.nodes hb).2
  have z : EqOn f (fun _ => 0) (Ioo a b) := by
    intro y hy
    have eu : u =ᶠ[𝓝 y] fun t => c*t+d := by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with t ht
      exact (le_antisymm (he t (sub ht)) (below h p t (sub ht))).trans (eq t ht)
    have e : deriv (deriv u) y = 0 := by
      rw [eu.deriv.deriv_eq]
      have dc : deriv (fun t => c*t+d) = fun _ => c := by
        funext t
        simp
      rw [dc, deriv_const]
    rw [h.law y ⟨lt_of_le_of_lt (p.nodes ha).1 hy.1, lt_of_lt_of_le hy.2 (p.nodes hb).2⟩] at e
    exact neg_eq_zero.mp e
  exact hpos.ne' (z.of_subset_closure (h.cf.mono sub) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne]) hx')

private lemma steeper (h : Loaded f u) (p : Polygon u v s) {b : ℝ} (hb : b ∈ s)
    (hb0 : 0 < b) (load : ∀ x ∈ Ioo 0 b, 0 < f x) :
    slope v 0 b < derivWithin u (Icc 0 b) 0 := by
  have sub : Icc 0 b ⊆ J := Icc_subset_Icc le_rfl (p.nodes hb).2
  have hc : StrictConcaveOn ℝ (Icc 0 b) u := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (h.cu.mono sub)
    intro x hx
    rw [interior_Icc] at hx
    exact (h.law x ⟨hx.1, lt_of_lt_of_le hx.2 (p.nodes hb).2⟩).trans_lt (neg_neg_of_pos (load x hx))
  have e : slope v 0 b = slope u 0 b := by
    rw [slope_def_field, slope_def_field, p.exactAt b hb, p.exactAt 0 p.ends.1]
  rw [e]
  exact hc.slope_lt_derivWithin (left_mem_Icc.mpr hb0.le) (right_mem_Icc.mpr hb0.le)
    hb0 (h.diff.mono sub _ (left_mem_Icc.mpr hb0.le))

theorem certificate :
    (∀ (f u v : ℝ → ℝ) (s : Finset ℝ), Loaded f u → Polygon u v s →
      (∀ x ∈ s, v x = u x) ∧ (∀ x ∈ J, v x ≤ u x) ∧
      ((∫ x in (0:ℝ)..1, v x) ≤ ∫ x in (0:ℝ)..1, u x) ∧
      ((∃ x ∈ J, 0 < f x) → (∫ x in (0:ℝ)..1, v x) < ∫ x in (0:ℝ)..1, u x) ∧
      ∀ b ∈ s, 0 < b → (∀ x ∈ Ioo 0 b, 0 < f x) →
        slope v 0 b < derivWithin u (Icc 0 b) 0) ∧
    ∃ f u v : ℝ → ℝ, Loaded f u ∧ Polygon u v {0,1} ∧
      ((∫ x in (0:ℝ)..1, v x) < ∫ x in (0:ℝ)..1, u x) ∧
      slope v 0 1 < derivWithin u J 0 := by
  constructor
  · intro f u v s h p
    exact ⟨p.exactAt, below h p, intervalIntegral.integral_mono_on zero_le_one
      (p.cont.intervalIntegrable_of_Icc zero_le_one) (h.cu.intervalIntegrable_of_Icc zero_le_one)
      (below h p), less h p, fun _ hb => steeper h p hb⟩
  · let U (x : ℝ) := x-x^2
    have d : deriv U = fun x => 1-2*x := by
      funext x
      simp [U]
    have h : Loaded (fun _ => 2) U := by
      refine ⟨continuousOn_const, fun _ _ => by norm_num, by unfold U; fun_prop,
        by norm_num [U], by norm_num [U], by unfold U; fun_prop, ?_, ?_⟩
      · rw [d]; fun_prop
      · intro x _
        rw [d]
        simp
    have p : Polygon U (fun _ => 0) {0,1} := by
      refine ⟨?_, by simp, continuousOn_const, ?_, fun x hx =>
        ⟨0, by simp, 1, by simp, zero_lt_one, hx, 0, 0, by simp⟩⟩
      · simp [J, Set.insert_subset_iff]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> norm_num [U]
    exact ⟨_, _, _, h, p, less h p ⟨0, by simp [J], by norm_num⟩,
      steeper h p (by simp) zero_lt_one (fun _ _ => by norm_num)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Chords
