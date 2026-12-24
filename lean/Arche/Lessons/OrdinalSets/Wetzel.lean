import Mathlib

namespace Arche.Lessons.OrdinalSets.Wetzel

open Set Cardinal Ordinal

private abbrev W := (ω₁ : Ordinal.{0}).ToType

private lemma sizeW : #W = ℵ₁ := by simp [W]

private lemma small (i : W) : (Iio i).Countable := by
  have h := mk_Iio_lt i (by rw [sizeW, ord_aleph, type_toType])
  rw [sizeW, lt_aleph_one_iff, mk_le_aleph0_iff] at h
  exact countable_coe_iff.mp h

private lemma large : Uncountable W :=
  aleph0_lt_mk_iff.mp (by rw [sizeW]; exact aleph0_lt_aleph_one)

private lemma pick {X : Type} [Uncountable X] : Nonempty (W ↪ X) :=
  (le_def _ _).mp (by rw [sizeW, aleph_one_le_iff, aleph0_lt_mk_iff]; infer_instance)

private lemma ch :
    (∀ S : Set ℝ, ¬ S.Countable → #S = #ℝ) ↔ #ℝ = ℵ₁ := by
  constructor
  · intro h
    obtain ⟨e⟩ := pick (X := ℝ)
    have he := mk_range_eq e e.injective
    rw [sizeW] at he
    exact (h _ (fun hc => aleph0_lt_aleph_one.not_ge
      (he ▸ mk_le_aleph0_iff.mpr hc.to_subtype : ℵ₁ ≤ ℵ₀))).symm.trans he
  · intro h S hs
    apply le_antisymm (mk_set_le _)
    rw [h, aleph_one_le_iff, ← not_le, mk_le_aleph0_iff, countable_coe_iff]
    exact hs

private lemma bound {X I : Type} (s : I → Set X) (hi : #I ≤ ℵ₁)
    (hs : ∀ i, (s i).Countable) : #(⋃ i, s i) ≤ ℵ₁ := by
  apply (mk_iUnion_le s).trans
  exact (mul_le_mul' hi (ciSup_le' fun i =>
    (mk_le_aleph0_iff.mpr (hs i).to_subtype).trans aleph0_lt_aleph_one.le)).trans_eq
      (mul_eq_self aleph0_lt_aleph_one.le)

private lemma recursion {X : Type}
    (P : ∀ i : W, (Iio i → X) → X → Prop)
    (step : ∀ i f, ∃ x, P i f x) :
    ∃ a : W → X, ∀ i, P i (fun j => a j) (a i) := by
  classical
  let F (i : W) (f : ∀ j : W, j < i → X) :=
    (step i (fun j => f j j.property)).choose
  refine ⟨wellFounded_lt.fix (C := fun _ : W => X) F, fun i => ?_⟩
  rw [WellFounded.fix_eq]
  exact (step i _).choose_spec

open Filter

private def Family := ∃ F : Set (ℂ → ℂ), ¬ F.Countable ∧
  (∀ f ∈ F, Differentiable ℂ f) ∧ ∀ z, ((fun f => f z) '' F).Countable

private lemma necessary (h : Family) : #ℝ = ℵ₁ := by
  classical
  by_contra hn
  have lt : ℵ₁ < #ℂ := by
    rw [mk_complex]
    rw [mk_real] at hn
    exact lt_of_le_of_ne aleph_one_le_continuum (Ne.symm hn)
  obtain ⟨F,hF,ent,vals⟩ := h
  have : Uncountable F := not_countable_iff.mp (mt countable_coe_iff.mp hF)
  obtain ⟨e⟩ := pick (X := F)
  let f (i : W) := (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let bad (p : W × W) := {z | p.1 ≠ p.2 ∧ f p.1 z = f p.2 z}
  have few (p : W × W) : (bad p).Countable := by
    apply IsLindelof.of_coe.countable_of_isDiscrete
    apply isDiscrete_iff_nhdsNE.mpr
    intro z hz
    rw [inf_principal_eq_bot]
    by_contra hn'
    have an (i : W) : AnalyticOnNhd ℂ (f i) Set.univ :=
      fun w _ => (ent _ (e i).property).analyticAt w
    apply hz.1
    apply inj
    apply (an p.1).eq_of_frequently_eq (z₀ := z) (an p.2)
    intro he
    exact hn' (he.mono fun _ hne heq => hne heq.2)
  have size := bound bad (by simp [mk_prod, mul_eq_self aleph0_lt_aleph_one.le]) few
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr (show (⋃ p, bad p) ≠ Set.univ by
    intro he
    rw [he,mk_univ] at size
    exact lt.not_ge size)
  have sep : Function.Injective (fun i => f i z) := by
    intro i j he
    by_contra hne
    exact hz (mem_iUnion.mpr ⟨(i,j),hne,he⟩)
  have hc := (vals z).mono (show range (fun i => f i z) ⊆ (fun f : ℂ → ℂ => f z) '' F from
    range_subset_iff.mpr fun i => ⟨_,(e i).property,rfl⟩)
  have hc' := mk_le_aleph0_iff.mpr hc.to_subtype
  rw [mk_range_eq _ sep,sizeW] at hc'
  exact aleph0_lt_aleph_one.not_ge hc'

private lemma interpolate (D : Set ℂ) (hd : Dense D)
    (w : ℕ → ℂ) (hw : Function.Injective w) (g : ℕ → ℂ → ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ n, f (w n) ∈ D ∧ f (w n) ≠ g n (w n) := by
  classical
  let P (n : ℕ) (z : ℂ) := ∏ i ∈ Finset.range n, (z - w i)
  let B (n : ℕ) := ∏ i ∈ Finset.range n, ((n : ℝ) + ‖w i‖)
  let good (n : ℕ) (v : ℂ) := v ∈ D ∧ v ≠ g n (w n)
  have step (n : ℕ) (s : ℂ) : ∃ a : ℂ, ‖a‖ * B n ≤ (1/2 : ℝ)^n ∧
      good n (s + a * P n (w n)) := by
    have hp : P n (w n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr (hw.ne (Finset.mem_range.mp hi).ne')
    have hb : 0 < B n := by
      apply Finset.prod_pos
      intro i hi
      have : 0 < n := Nat.zero_lt_of_lt (Finset.mem_range.mp hi)
      positivity
    obtain ⟨v,hv,dist⟩ := (hd.sdiff_singleton (g n (w n))).exists_dist_lt s
      (show 0 < ((1/2 : ℝ)^n / B n) * ‖P n (w n)‖ by positivity)
    refine ⟨(v-s) / P n (w n), ?_, ?_⟩
    · rw [dist_comm, dist_eq_norm] at dist
      rw [norm_div]
      exact ((lt_div_iff₀ hb).mp ((div_lt_iff₀ (norm_pos_iff.mpr hp)).mpr dist)).le
    · rw [div_mul_cancel₀ _ hp, add_comm, sub_add_cancel]
      exact hv
  let F (n : ℕ) (a : ∀ i : ℕ, i < n → ℂ) :=
    (step n (∑ i : Fin n, a i i.isLt * P i (w n))).choose
  let a := wellFounded_lt.fix (C := fun _ : ℕ => ℂ) F
  let t (i : ℕ) (z : ℂ) := a i * P i z
  have coeff (n : ℕ) : ‖a n‖ * B n ≤ (1/2 : ℝ)^n ∧
      good n ((∑ i ∈ Finset.range n, t i (w n)) + a n * P n (w n)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have eq : a n = F n (fun i _ => a i) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step n _).choose_spec
  have conv : SummableLocallyUniformlyOn t Set.univ := by
    apply SummableLocallyUniformlyOn.of_locally_bounded_eventually isOpen_univ
    intro K _ hk
    obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (continuousOn_id' (s := K))
    refine ⟨fun n => (1/2 : ℝ)^n, summable_geometric_of_lt_one (by norm_num) (by norm_num), ?_⟩
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
    intro z hz
    apply le_trans _ (coeff n).1
    simp only [t, P, norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact (norm_sub_le _ _).trans (add_le_add_left ((hR z hz).trans hn) _)
  refine ⟨fun z => ∑' i, t i z, differentiableOn_univ.mp
    (conv.differentiableOn isOpen_univ ?_), ?_⟩
  · intro i z _
    unfold t P
    fun_prop
  · intro n
    change good n (∑' i, t i (w n))
    rw [tsum_eq_sum (s := Finset.range (n+1)), Finset.sum_range_succ]
    · exact (coeff n).2
    · intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      have zero : P i (w n) = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self _)
      simp [t,zero]

private lemma sufficient (h : #ℝ = ℵ₁) : Family := by
  classical
  -- The left summand indexes the finite ordinals, the right the infinite ones.
  have he : #(ℕ ⊕ W) = #ℂ := by
    rw [mk_complex, ← mk_real, h, mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      mk_nat, sizeW, Cardinal.add_eq_right aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le]
  obtain ⟨z⟩ := Cardinal.eq.mp he
  let r : ℚ → ℝ := Rat.cast
  let q := Complex.equivRealProdCLM.symm
  let D := range (q ∘ Prod.map r r)
  have hr : DenseRange r := Rat.denseRange_cast
  have hd : Dense D := q.surjective.denseRange.comp (hr.prodMap hr) q.continuous
  let T (i : W) := range (Sum.inl : ℕ → ℕ ⊕ W) ∪ Sum.inr '' Iio i
  have step (i : W) (f : Iio i → (ℂ → ℂ)) :
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ j, g ≠ f j) ∧ ∀ j ∈ T i, g (z j) ∈ D := by
    have hc : (T i).Countable := (countable_range _).union ((small i).image _)
    have hi : (T i).Infinite := (infinite_range_of_injective Sum.inl_injective).mono
      subset_union_left
    let := hc.toEncodable
    have := hi.to_subtype
    let := Denumerable.ofEncodableOfInfinite (T i)
    let e := (Denumerable.eqv (T i)).symm
    let w (n : ℕ) := z (e n)
    have hw : Function.Injective w := z.injective.comp (Subtype.val_injective.comp e.injective)
    have := (small i).to_subtype
    -- The zero function fills unused slots, including the empty first stage.
    let old := enumerateCountable (countable_range f) 0
    obtain ⟨g,hg,hv⟩ := interpolate D hd w hw old
    refine ⟨g,hg,?_,?_⟩
    · intro j heq
      obtain ⟨n,hn⟩ := subset_range_enumerate (countable_range f) 0 (mem_range_self j)
      exact (hv n).2 (congrFun (heq.trans hn.symm) _)
    · intro j hj
      obtain ⟨n,hn⟩ := e.surjective ⟨j,hj⟩
      simpa only [w,hn] using (hv n).1
  obtain ⟨f,hf⟩ := recursion (X := ℂ → ℂ) (fun i a g => Differentiable ℂ g ∧
    (∀ j, g ≠ a j) ∧ ∀ j ∈ T i, g (z j) ∈ D) step
  have ne (i j : W) (hji : j < i) : f i ≠ f j := (hf i).2.1 ⟨j,hji⟩
  have inj : Function.Injective f := fun i j eq =>
    le_antisymm (le_of_not_gt fun l => ne i j l eq) (le_of_not_gt fun l => ne j i l eq.symm)
  refine ⟨range f, ?_, ?_ , ?_⟩
  · intro hc
    have hn := mk_le_aleph0_iff.mpr hc.to_subtype
    rw [mk_range_eq _ inj,sizeW] at hn
    exact aleph0_lt_aleph_one.not_ge hn
  · rintro _ ⟨i,rfl⟩
    exact (hf i).1
  · intro x
    obtain ⟨j,rfl⟩ := z.surjective x
    have hc : D.Countable := countable_range _
    cases j with
    | inl n =>
      apply hc.mono
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact (hf i).2.2 _ (Or.inl (mem_range_self n))
    | inr k =>
      apply (hc.union (((small k).insert k).image (fun i => f i (z (.inr k))))).mono
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rcases lt_or_ge k i with l | le
      · exact Or.inl ((hf i).2.2 _ (Or.inr ⟨k,l,rfl⟩))
      · exact Or.inr ⟨i,(lt_or_eq_of_le le).symm,rfl⟩

/-- logic.sets.wetzel.proof -/
theorem wetzel : (∀ S : Set ℝ, ¬ S.Countable → #S = #ℝ) ↔
    ∃ F : Set (ℂ → ℂ), ¬ F.Countable ∧
      (∀ f ∈ F, Differentiable ℂ f) ∧ ∀ z, ((fun f => f z) '' F).Countable :=
  ch.trans ⟨sufficient, necessary⟩

end Arche.Lessons.OrdinalSets.Wetzel
