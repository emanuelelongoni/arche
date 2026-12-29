import Mathlib

set_option autoImplicit false
open Set Filter Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Corners

def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
def inside : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

noncomputable def xx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  deriv (deriv (fun x => u (x,p.2))) p.1

def twice (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ inside, DifferentiableAt ℝ (fun x => u (x,p.2)) p.1 ∧
    DifferentiableAt ℝ (deriv (fun x => u (x,p.2))) p.1

private lemma zero_one : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

private lemma vertical {u : ℝ × ℝ → ℝ} (hu : ContinuousOn u square)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun y => u (x,y)) (𝓝[>] (0 : ℝ)) (𝓝 (u (x,0))) := by
  apply (hu (x,0) ⟨hx,zero_one⟩).tendsto.comp (f := fun y => (x,y))
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  exact ⟨hx, Ioo_subset_Icc_self hy⟩

/-- A negative limiting tangential second derivative would force a fixed positive
midpoint excess on every short parallel segment, including in the boundary limit. -/
private lemma corner {u v : ℝ × ℝ → ℝ} (hu : ContinuousOn u square) (htu : twice u)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, u (x,0) = 0)
    (hv : ContinuousOn v square) (he : EqOn v (xx u) inside) : 0 ≤ v (0,0) := by
  by_contra! h
  let c := -v (0,0) / 4
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨δ, hδ, bd⟩ := Metric.continuousWithinAt_iff.mp
    (hv (0,0) ⟨zero_one,zero_one⟩) (2*c) (by positivity)
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have sub : Ioo (0 : ℝ) d ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hd1
  have sub' : Icc (0 : ℝ) d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hd1
  have mid (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) d) :
      u (0,y)/2 + u (d,y)/2 + c*d^2/4 ≤ u (d/2,y) := by
    let f (x : ℝ) := u (x,y) + c*x^2
    let g (x : ℝ) := deriv (fun s => u (s,y)) x + 2*c*x
    have hf : ContinuousOn f (Icc 0 d) := by
      exact (hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨sub' hx, Ioo_subset_Icc_self (sub hy)⟩)).add (by fun_prop)
    have hcon : ConcaveOn ℝ (Icc 0 d) f := by
      apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 d)
        (f' := g) (f'' := fun x => xx u (x,y) + 2*c) hf
      all_goals rw [interior_Icc]; intro x hx
      · have der : HasDerivAt (fun x : ℝ => c*x^2) (2*c*x) x := by
          convert ((hasDerivAt_pow 2 x).const_mul c) using 1
          norm_num; ring
        exact ((htu (x,y) ⟨sub hx,sub hy⟩).1.hasDerivAt.add der).hasDerivWithinAt
      · have der : HasDerivAt (fun x : ℝ => 2*c*x) (2*c) x := by
          simpa using (hasDerivAt_id' x).const_mul (2*c)
        exact ((htu (x,y) ⟨sub hx,sub hy⟩).2.hasDerivAt.add der).hasDerivWithinAt
      · have p : (x,y) ∈ inside := ⟨sub hx,sub hy⟩
        have hdist : dist (x,y) ((0,0) : ℝ × ℝ) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
            abs_of_pos hx.1, abs_of_pos hy.1]
          exact (max_lt hx.2 hy.2).trans_le (min_le_left _ _)
        have hh := bd ⟨Ioo_subset_Icc_self p.1, Ioo_subset_Icc_self p.2⟩ hdist
        rw [Real.dist_eq, he p] at hh
        have h' := (abs_lt.mp hh).2
        unfold c at *
        linarith
    have hmid := hcon.2 (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, f, zero_pow (by decide : 2 ≠ 0),
      add_zero, show (1:ℝ)/2*d = d/2 by ring] at hmid
    linarith
  have hm : d/2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd' : d ∈ Icc (0 : ℝ) 1 := ⟨hd.le, hd1⟩
  have lim := le_of_tendsto_of_tendsto
    ((((vertical hu 0 zero_one).div_const 2).add ((vertical hu d hd').div_const 2)).add_const (c*d^2/4))
    (vertical hu (d/2) hm) (eventually_of_mem (Ioo_mem_nhdsGT hd) mid)
  rw [hb _ zero_one, hb _ hd', hb _ hm] at lim
  linarith [show 0 < c*d^2 by positivity]

noncomputable def yy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  deriv (deriv (fun y => u (p.1,y))) p.2

/-- Paper lantern, m4. The pure partial derivatives of a classical solution cannot
both extend continuously to the closed square. The two sides at the origin suffice. -/
theorem certificate (u : ℝ × ℝ → ℝ) (hu : ContinuousOn u square)
    (hb : ∀ p ∈ square \ inside, u p = 0)
    (hx : twice u) (hy : twice (u ∘ Prod.swap))
    (pde : ∀ p ∈ inside, -xx u p - yy u p = 1) :
    ¬ ∃ v w : ℝ × ℝ → ℝ, ContinuousOn v square ∧ ContinuousOn w square ∧
      EqOn v (xx u) inside ∧ EqOn w (yy u) inside := by
  rintro ⟨v,w,hv,hw,ev,ew⟩
  have vx := corner hu hx (fun x h => hb (x,0) ⟨⟨h,zero_one⟩,fun e => lt_irrefl _ e.2.1⟩) hv ev
  have sw : MapsTo Prod.swap square square := fun _ h => ⟨h.2,h.1⟩
  have wy : 0 ≤ w (0,0) := corner (v := w ∘ Prod.swap) (hu.comp continuous_swap.continuousOn sw) hy
    (fun y h => hb (0,y) ⟨⟨zero_one,h⟩,fun e => lt_irrefl _ e.1.1⟩)
    (hw.comp continuous_swap.continuousOn sw) (fun p h => ew (show p.swap ∈ inside from ⟨h.2,h.1⟩))
  have hd : Tendsto (fun t : ℝ => (t,t)) (𝓝[>] 0) (𝓝[square] (0,0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Tendsto.prodMk_nhds nhdsWithin_le_nhds nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self ht⟩
  have lim : Tendsto (fun t : ℝ => -v (t,t) - w (t,t)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h : (t,t) ∈ inside := ⟨ht,ht⟩
    rw [ev h, ew h, pde _ h]
  have hs : -v (0,0) - w (0,0) = 1 := tendsto_nhds_unique
    (((hv _ ⟨zero_one,zero_one⟩).tendsto.comp hd).neg.sub
      ((hw _ ⟨zero_one,zero_one⟩).tendsto.comp hd)) lim
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Corners
