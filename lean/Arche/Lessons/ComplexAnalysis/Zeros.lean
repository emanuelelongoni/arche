import Mathlib

open Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Zeros

variable {U : Set ℂ} {a : ℂ} {f g h : ℂ → ℂ}

private lemma atCentre (hg : ContinuousAt g a) (hh : ContinuousAt h a)
    (e : ∀ᶠ z in 𝓝[≠] a, g z = h z) : g a = h a :=
  tendsto_nhds_unique ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' e)
    (hh.tendsto.mono_left nhdsWithin_le_nhds)

private lemma compareOrders {m n : ℕ} (hg : ContinuousAt g a) (hh : ContinuousAt h a)
    (hn : g a ≠ 0)
    (e : ∀ᶠ z in 𝓝[≠] a, (z-a)^m * g z = (z-a)^n * h z) : n ≤ m := by
  by_contra! lt
  have eq : ∀ᶠ z in 𝓝[≠] a, g z = (z-a)^(n-m) * h z := by
    filter_upwards [e, self_mem_nhdsWithin] with z he hz
    apply mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr (show z ≠ a from hz)))
    rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le lt.le]
  have lim := atCentre hg (((continuousAt_id.sub continuousAt_const).pow (n-m)).mul hh) eq
  exact hn (by simpa [zero_pow (Nat.sub_pos_of_lt lt).ne'] using lim)

/-- ana.complex.local-form.proof. The shifted series defines the unit on the whole open set. -/
theorem localForm (o : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) :
    (∀ᶠ z in 𝓝 a, f z = 0) ∨
    ∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g U ∧ g a ≠ 0 ∧
      (∀ z ∈ U, f z = (z-a)^m * g z) ∧
      (∀ (n : ℕ) (h : ℂ → ℂ), DifferentiableOn ℂ h U → h a ≠ 0 →
        (∀ z ∈ U, f z = (z-a)^n * h z) → m = n ∧ EqOn g h U) ∧
      ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  by_cases zero : ∀ᶠ z in 𝓝 a, f z = 0
  · exact Or.inl zero
  obtain ⟨p,hp⟩ := hf.analyticAt (o.mem_nhds ha)
  have pn : p ≠ 0 := fun e => zero (hp.locally_zero_iff.mpr e)
  let g := (swap dslope a)^[p.order] f
  have shifted (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      AnalyticAt ℂ ((swap dslope a)^[n] f) z := by
    induction n with
    | zero => exact hf.analyticAt (o.mem_nhds hz)
    | succ n ih => rw [iterate_succ_apply']; exact ih.dslope a
  have dg : DifferentiableOn ℂ g U :=
    fun z hz => (shifted p.order z hz).differentiableAt.differentiableWithinAt
  have gn : g a ≠ 0 := hp.iterate_dslope_fslope_ne_zero pn
  have fact (z : ℂ) : f z = (z-a)^p.order * g z := hp.eq_pow_order_mul_iterate_dslope z
  have cg := dg.continuousOn.continuousAt (o.mem_nhds ha)
  refine Or.inr ⟨p.order,g,dg,gn,fun z _ => fact z,?_,?_⟩
  · intro n h dh hn he
    have ch := dh.continuousOn.continuousAt (o.mem_nhds ha)
    have e : ∀ᶠ z in 𝓝[≠] a, (z-a)^p.order * g z = (z-a)^n * h z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ha)] with z hz
      exact (fact z).symm.trans (he z hz)
    have en := le_antisymm (compareOrders ch cg hn (e.mono fun _ t => t.symm))
      (compareOrders cg ch gn e)
    subst n
    have off (z : ℂ) (hz : z ∈ U) (ne : z ≠ a) : g z = h z :=
      mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr ne)) ((fact z).symm.trans (he z hz))
    refine ⟨rfl, fun z hz => ?_⟩
    by_cases ne : z = a
    · subst z
      apply atCentre cg ch
      filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ha), self_mem_nhdsWithin]
        with y hy yn using off y hy yn
    exact off z hz ne
  · filter_upwards [(cg.eventually_ne gn).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z nz ne
    rw [fact]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ne)) nz

/-- ana.complex.identity.proof. Accumulation gives a germ, then connectedness propagates it. -/
theorem identity (o : IsOpen U) (c : IsConnected U) (ha : a ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (z : ℕ → ℂ) (_hz : ∀ n, z n ∈ U) (ne : ∀ n, z n ≠ a)
    (lim : Tendsto z atTop (𝓝 a)) (eq : ∀ n, f (z n) = g (z n)) : EqOn f g U := by
  let A := interior {x | (f-g) x = 0}
  have dich (x) (hx : x ∈ U) : x ∈ A ∨ ∀ᶠ y in 𝓝[≠] x, (f-g) y ≠ 0 := by
    rcases localForm o hx (hf.sub hg) with h | ⟨_,_,_,_,_,_,h⟩
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr h)
    exact Or.inr h
  have start : a ∈ A := by
    refine (dich a ha).resolve_right fun h => ?_
    have t : Tendsto z atTop (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall ne⟩
    obtain ⟨n,hn⟩ := (t.eventually h).exists
    exact hn (sub_eq_zero.mpr (eq n))
  have rest : IsOpen (U \ A) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h := eventually_nhdsWithin_iff.mp ((dich x hx.1).resolve_left hx.2)
    filter_upwards [o.mem_nhds hx.1,h] with y hy e
    by_cases hyx : y = x
    · exact hyx.symm ▸ hx
    exact ⟨hy, fun hA => e hyx (interior_subset hA)⟩
  have all := c.isPreconnected.subset_left_of_subset_union (show IsOpen A from isOpen_interior)
    rest (by exact disjoint_left.mpr fun _ h k => k.2 h)
    (by intro x hx; by_cases h : x ∈ A; exact .inl h; exact .inr ⟨hx,h⟩) ⟨a,ha,start⟩
  exact fun _ hx => sub_eq_zero.mp (interior_subset (all hx))

