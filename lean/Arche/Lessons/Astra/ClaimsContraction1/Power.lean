import Arche.Lessons.Contractions.Power

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsContraction1.Power
noncomputable section

open Filter Topology Function

theorem power {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → X) (m : ℕ) (hm : 1 ≤ m) (q : ℝ) (hq : 0 ≤ q) (hl : q < 1)
    (h : ∀ x y, dist (T^[m] x) (T^[m] y) ≤ q * dist x y) :
    ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧
      ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  obtain ⟨p,hp,uniq⟩ := Arche.Lessons.Contractions.Power.power T m hm q hq hl h
  have hc : ContractingWith ⟨q,hq⟩ (T^[m]) :=
    ⟨hl,lipschitzWith_iff_dist_le_mul.mpr h⟩
  have e := hc.fixedPoint_unique (IsFixedPt.iterate (show IsFixedPt T p from hp) m)
  refine ⟨p,hp,uniq,fun x => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have all : ∀ᶠ n : ℕ in atTop, ∀ i : Fin m,
      dist (T^[m*n+i.val] x) p < ε := by
    refine Filter.eventually_all.mpr fun i => ?_
    have a := hc.tendsto_iterate_fixedPoint (T^[i.val] x)
    rw [← e] at a
    simpa only [iterate_add_apply,iterate_mul] using Metric.tendsto_nhds.mp a ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 all
  refine eventually_atTop.2 ⟨N*m,fun n hn => ?_⟩
  have a := hN (n/m) ((Nat.le_div_iff_mul_le hm).2 hn) ⟨n%m,Nat.mod_lt n hm⟩
  simpa only [Nat.div_add_mod] using a

/-- In particular X may be any nonempty closed bounded real interval. -/
theorem compact {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X → X) (h : ∀ x y, x ≠ y → dist (T x) (T y) < dist x y) :
    ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧
      ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  obtain ⟨p,hp,uniq⟩ := Arche.Lessons.Contractions.Power.compactWeak T h
  have le (x y) : dist (T x) (T y) ≤ dist x y := by
    by_cases e : x = y
    · simp [e]
    exact (h x y e).le
  have ct : Continuous T := (show LipschitzWith 1 T from
    LipschitzWith.of_dist_le_mul fun x y => by simpa using le x y).continuous
  refine ⟨p,hp,uniq,fun x => ?_⟩
  let u := fun n : ℕ => T^[n] x
  let d := fun n => dist (u n) p
  have step (n) : u (n+1) = T (u n) := iterate_succ_apply' _ _ _
  have anti : Antitone d := antitone_nat_of_succ_le fun n => by
    simpa only [d,step,hp] using (show dist (u (n+1)) (T p) ≤ dist (u n) p by
      rw [step]; exact le _ _)
  have lim := tendsto_atTop_ciInf anti ⟨0,by rintro _ ⟨i,rfl⟩; exact dist_nonneg⟩
  obtain ⟨y,φ,hφ,conv⟩ := CompactSpace.tendsto_subseq u
  have e : dist y p = ⨅ n, d n :=
    tendsto_nhds_unique (conv.dist tendsto_const_nhds) (lim.comp hφ.tendsto_atTop)
  have e' : dist (T y) p = ⨅ n, d n := by
    have l := lim.comp (tendsto_atTop_mono (fun n => Nat.le_succ (φ n)) hφ.tendsto_atTop)
    simp only [comp_def,d,step] at l
    exact tendsto_nhds_unique (((ct.tendsto y).comp conv).dist tendsto_const_nhds) l
  have yp : y = p := by
    by_contra ne
    have a := h y p ne
    rw [hp,e,e'] at a
    exact (lt_irrefl _ a)
  rw [yp,dist_self] at e
  rw [← e] at lim
  exact tendsto_iff_dist_tendsto_zero.mpr lim

end
end Arche.Lessons.Astra.ClaimsContraction1.Power
