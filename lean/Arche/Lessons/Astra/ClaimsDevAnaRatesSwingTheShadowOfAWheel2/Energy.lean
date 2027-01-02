import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Curves
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Energy

open Filter Topology Set

lemma stays {V : ℝ → ℝ} {a w : ℝ} (d : Curves.Data V a w) (U : Set ℝ)
    (hu : U ∈ 𝓝 a) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ x, Shared.Motion V a h x → ∀ t, x t ∈ U := by
  have near : ∀ᶠ y in 𝓝 a, y ∈ U ∧ HasDerivAt V (deriv V y) y ∧ (y ≠ a → V a < V y) :=
    (eventually_mem_set.mpr hu).and (d.1.1.and (eventually_nhdsWithin_iff.mp d.2.1))
  obtain ⟨b,c,⟨hb,hc⟩,hin⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨l,hbl,hl⟩ := exists_between hb
  obtain ⟨r,hr,hrc⟩ := exists_between hc
  have box {y} (hy : y ∈ Icc l r) := hin (show y ∈ Ioo b c from
    ⟨hbl.trans_le hy.1,hy.2.trans_lt hrc⟩)
  have lr := hl.trans hr
  have vl := (box (left_mem_Icc.mpr lr.le)).2.2 hl.ne
  have vr := (box (right_mem_Icc.mpr lr.le)).2.2 hr.ne'
  have shift : Tendsto (fun h => a + h) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have pot := d.1.1.self_of_nhds.continuousAt.tendsto.comp shift
  filter_upwards [shift.eventually (Ioo_mem_nhds hl hr),
    pot.eventually (gt_mem_nhds vl),pot.eventually (gt_mem_nhds vr)] with h hi lo ro
  change V (a+h) < V l at lo
  change V (a+h) < V r at ro
  intro x m
  let E := fun t => V (x t) + (deriv x t)^2 / 2
  have dx (t) := (m.2.2 t).1
  have dv (t) := (m.2.2 t).2
  have e0 (t) (ht : x t ∈ Icc l r) : HasDerivAt E 0 t := by
    convert (((box ht).2.1).comp t (dx t)).add (((dv t).pow 2).div_const 2) using 1
    · funext s; simp [E, div_eq_mul_inv]
    ring
  let S := {t | x t ∈ Ioo l r ∧ E t = V (a+h)}
  have closed : IsClosed S := by
    refine isClosed_iff_frequently.mpr fun t ht => ?_
    have p : x t ∈ Icc l r := isClosed_Icc.mem_of_frequently_of_tendsto
      (ht.mono fun _ hu' => Ioo_subset_Icc_self hu'.1) (dx t).continuousAt
    have q : E t = V (a+h) := tendsto_nhds_unique_of_frequently_eq
      (e0 t p).continuousAt.tendsto tendsto_const_nhds (ht.mono fun _ h' => h'.2)
    have wall : V (x t) ≤ V (a+h) := by
      rw [← q]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨⟨p.1.lt_of_ne ?_, p.2.lt_of_ne ?_⟩,q⟩
    · intro he
      rw [← he] at wall
      exact lo.not_ge wall
    · intro he
      rw [he] at wall
      exact ro.not_ge wall
  have opened : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    obtain ⟨u,v,ht',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((dx t).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht.1))
    have ez (s) (hs : s ∈ Ioo u v) := e0 s (Ioo_subset_Icc_self (hsub hs))
    refine mem_of_superset (Ioo_mem_nhds ht'.1 ht'.2) fun s hs => ⟨hsub hs,?_⟩
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (ez y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (ez y hy).deriv) hs ht').trans ht.2
  have initial : 0 ∈ S := by
    change x 0 ∈ Ioo l r ∧ V (x 0) + (deriv x 0)^2 / 2 = V (a+h)
    rw [m.1,m.2.1]
    exact ⟨hi,by ring⟩
  have allS := (isClopen_iff.mp ⟨closed,opened⟩).resolve_left
    (show S.Nonempty from ⟨0,initial⟩).ne_empty
  intro t
  have ht : t ∈ S := allS.symm ▸ mem_univ t
  exact (box (Ioo_subset_Icc_self ht.1)).1

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Energy
