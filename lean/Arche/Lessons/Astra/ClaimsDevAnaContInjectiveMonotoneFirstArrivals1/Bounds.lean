import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Bounds

private theorem barriers {I : Set ℝ} [OrdConnected I] {f : I → ℝ}
    (hf : StrictMono f ∨ StrictAnti f) {X : Type} [TopologicalSpace X]
    (g : X → I) (h : Continuous (f ∘ g)) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    rcases hf with u|u
    · exact (h.continuousAt.eventually (lt_mem_nhds (u ha))).mono fun y hy =>
        u.lt_iff_lt.mp hy
    · exact (h.continuousAt.eventually (gt_mem_nhds (u ha))).mono fun y hy =>
        u.lt_iff_gt.mp hy
  · intro a ha
    rcases hf with u|u
    · exact (h.continuousAt.eventually (gt_mem_nhds (u ha))).mono fun y hy =>
        u.lt_iff_lt.mp hy
    · exact (h.continuousAt.eventually (lt_mem_nhds (u ha))).mono fun y hy =>
        u.lt_iff_gt.mp hy

theorem m2 {I : Set ℝ} [OrdConnected I] (f : I → ℝ) (hf : StrictMono f ∨ StrictAnti f) :
    ∃ g : range f → I, Continuous g ∧ (∀ t, f (g t) = t.val) ∧
      ∀ x, g ⟨f x, mem_range_self x⟩ = x := by
  have hi : Function.Injective f := hf.elim StrictMono.injective StrictAnti.injective
  choose g hg using (fun t : range f => t.property)
  refine ⟨g, barriers hf g ?_, hg, fun x => hi (hg _)⟩
  rw [show f ∘ g = Subtype.val from funext hg]
  exact continuous_subtypeVal

theorem m6 {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    sSup (f '' Iio x) ≤ f x ∧ f x ≤ sInf (f '' Ioi x) ∧
      (ContinuousAt f x ↔ sSup (f '' Iio x) = sInf (f '' Ioi x)) := by
  rw [← hf.leftLim_eq_sSup, ← hf.rightLim_eq_sInf]
  exact ⟨hf.leftLim_le le_rfl, hf.le_rightLim le_rfl, hf.continuousAt_iff_leftLim_eq_rightLim⟩

theorem m4 (n : ℕ) (hn : 1 ≤ n) :
    (∀ a : ℝ, 0 ≤ a → ∃! x : ℝ, 0 ≤ x ∧ x^n = a) ∧
    ∃ root : Ici (0 : ℝ) → Ici (0 : ℝ), Continuous root ∧
      ∀ a, (root a).val ^ n = a.val := by
  have hn' : n ≠ 0 := by omega
  let f : Ici (0 : ℝ) → ℝ := fun x => x.val ^ n
  have hm : StrictMono f := fun x y h => pow_lt_pow_left₀ (show x.val < y.val from h) x.property hn'
  have hex (a : Ici (0 : ℝ)) : ∃ x : Ici (0 : ℝ), f x = a.val := by
    have ha := a.property
    change 0 ≤ a.val at ha
    have h : a.val ∈ Icc ((0 : ℝ)^n) ((1+a.val)^n) :=
      ⟨by simpa [zero_pow hn'] using ha, le_trans (by linarith : a.val ≤ 1+a.val)
        (le_self_pow₀ (by linarith) hn')⟩
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1+a.val)
      (continuous_id.pow n).continuousOn h
    exact ⟨⟨x,hx.1⟩,he⟩
  choose g hg using hex
  refine ⟨?_, g, barriers (.inl hm) g ?_, hg⟩
  · intro a ha
    refine ⟨(g ⟨a,ha⟩).val, ⟨(g ⟨a,ha⟩).property,hg _⟩, ?_⟩
    rintro y ⟨hy,he⟩
    exact congrArg Subtype.val (hm.injective
      (show f ⟨y,hy⟩ = f (g ⟨a,ha⟩) from he.trans (hg ⟨a,ha⟩).symm))
  · rw [show f ∘ g = Subtype.val from funext hg]
    exact continuous_subtypeVal

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Bounds
