import Mathlib
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Values
open MeasureTheory Set Real Filter Topology
noncomputable section

open ProbabilityTheory Finset
open scoped Classical

theorem certificate {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (ind : iIndepFun X P) (id : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (((Finset.range n).image fun i => X i ω).card : ℝ) / n)
      atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := exists_injective_nat α
  let f (k : ℕ) (x : α) : ℝ := if k ≤ j x then 1 else 0
  have mf (k) : Measurable (f k) := measurable_of_countable _
  have m (k) := (mf k).comp_aemeasurable (id 0).aemeasurable_fst
  have b (k) : ∀ᵐ ω ∂P, ‖f k (X 0 ω)‖ ≤ (1:ℝ) := by
    exact .of_forall fun ω => by unfold f; split <;> simp
  have lim : Tendsto (fun k => ∫ ω, f k (X 0 ω) ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (m k).aestronglyMeasurable) (integrable_const _) b
    refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (j (X 0 ω))] with k hk
    simp [f,hk.not_ge]
  have ll (k) := strong_law_ae_real (fun i => f k ∘ X i)
    (Integrable.of_bound (m k).aestronglyMeasurable 1 (b k))
    (fun i l hil => (ind.indepFun hil).comp (mf k) (mf k)) (fun i => (id i).comp (mf k))
  filter_upwards [ae_all_iff.mpr ll] with ω h
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le (by positivity),fun a ha => ?_⟩
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds ha)).exists
  have u := (tendsto_const_nhds (x := (k:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [((u.add (h k)).eventually (gt_mem_nhds (by simpa using hk)))] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let S := (Finset.range n).filter fun i => k ≤ j (X i ω)
  have sub : ((Finset.range n).image fun i => j (X i ω)) ⊆ Finset.range k ∪ S.image (fun i => j (X i ω)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rcases lt_or_ge (j (X i ω)) k with h'|h'
    · exact Finset.mem_union_left _ (mem_range.mpr h')
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_filter.mpr ⟨hi,h'⟩))
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_image_le _))
  rw [← show j ∘ (fun i => X i ω) = (fun i => j (X i ω)) from rfl,
    ← Finset.image_image,card_image_of_injective _ hj,card_range] at le
  simp only [Function.comp_apply,f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast le

end
end Arche.Lessons.Astra.ClaimsAveragesSettle1.Values
