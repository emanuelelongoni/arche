import Mathlib

namespace Trial

open ContinuousMap Filter Metric Set Topology
open scoped intervalIntegral

abbrev I01 := Icc (0 : ℝ) 1

/-! Option 0: a compact set of maps has a common margin at each place. -/

lemma compact_has_common_margin {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : Set C(K, ℝ)) (hF : IsCompact F) (x : K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ f ∈ F, dist (f y) (f x) < ε := by
  let W : Set (K × C(K, ℝ)) := {p | dist (p.2 p.1) (p.2 x) < ε}
  have hW : IsOpen W :=
    isOpen_lt
      (continuous_dist.comp
        ((continuous_eval.comp continuous_swap).prodMk
          ((continuous_eval_const x).comp continuous_snd)))
      continuous_const
  have hsub : ({x} : Set K) ×ˢ F ⊆ W := by
    intro p hp
    rcases (mem_prod.mp hp) with ⟨hx, _hf⟩
    rw [mem_singleton_iff] at hx
    show dist (p.2 p.1) (p.2 x) < ε
    rw [hx]
    simpa [dist_self] using hε
  obtain ⟨U, V, hUo, _hVo, hxU, hFV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hF hW hsub
  refine ⟨U, hUo, hxU (mem_singleton x), fun y hy f hf => ?_⟩
  have : (y, f) ∈ W := hUV ⟨hy, hFV hf⟩
  exact this

/-! Option 1 fails: compact closure does not imply closed. -/

lemma dist_const (a b : ℝ) :
    dist (ContinuousMap.const I01 a) (ContinuousMap.const I01 b) = dist a b := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro
    simp
  · simpa using ContinuousMap.dist_apply_le_dist (f := ContinuousMap.const I01 a)
      (g := ContinuousMap.const I01 b) (⟨0, by norm_num⟩ : I01)

lemma isometry_const : Isometry (ContinuousMap.const I01 : ℝ → C(I01, ℝ)) :=
  Isometry.of_dist_eq dist_const

def openConsts : Set C(I01, ℝ) := ContinuousMap.const I01 '' Ioo (0 : ℝ) 1

lemma openConsts_relatively_compact : IsCompact (closure openConsts) := by
  have hK : IsCompact (ContinuousMap.const I01 '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image isometry_const.continuous
  have hcl : IsClosed (ContinuousMap.const I01 '' Icc (0 : ℝ) 1) := hK.isClosed
  have hsub : openConsts ⊆ ContinuousMap.const I01 '' Icc (0 : ℝ) 1 :=
    image_mono Ioo_subset_Icc_self
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hcl)

lemma openConsts_not_closed : ¬ IsClosed openConsts := by
  intro h
  have h0cl : ContinuousMap.const I01 (0 : ℝ) ∈ closure openConsts := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) (1 / 2)
    have htpos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨ContinuousMap.const I01 t, ⟨t, ⟨htpos, ht1⟩, rfl⟩, ?_⟩
    rw [dist_const, Real.dist_eq, abs_sub_comm, sub_zero, abs_of_pos htpos]
    exact (min_le_left (ε / 2) (1 / 2)).trans_lt (half_lt_self hε)
  have h0 : ContinuousMap.const I01 (0 : ℝ) ∈ openConsts := by
    rwa [← h.closure_eq]
  rcases h0 with ⟨t, ht, heq⟩
  have : t = 0 := by
    have := congrArg (fun f : C(I01, ℝ) => f ⟨0, by norm_num⟩) heq
    simpa using this
  exact ht.1.ne' this

/-! Option 2: closed + both Ascoli conditions ⇒ compact. -/

lemma equicontinuous_of_common_margin {K : Type*} [TopologicalSpace K]
    (F : Set C(K, ℝ))
    (h : ∀ x : K, ∀ ε > 0, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ f ∈ F, dist (f y) (f x) < ε) :
    Equicontinuous ((↑) : F → K → ℝ) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨U, hUo, hx, hU⟩ := h x ε hε
  filter_upwards [hUo.mem_nhds hx] with y hy f
  rw [dist_comm]
  exact hU y hy f.1 f.2

lemma uniformly_bounded_of_local {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : Set C(K, ℝ))
    (heq : Equicontinuous ((↑) : F → K → ℝ))
    (hpt : ∀ x : K, Bornology.IsBounded ((fun f : C(K, ℝ) => f x) '' F)) :
    ∃ C : ℝ, ∀ f ∈ F, ∀ x : K, |f x| ≤ C := by
  have hloc : ∀ x : K, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧
      ∃ M : ℝ, ∀ f ∈ F, ∀ y ∈ U, |f y| ≤ M := by
    intro x
    have hxeq : EquicontinuousAt ((↑) : F → K → ℝ) x := heq x
    rw [Metric.equicontinuousAt_iff_right] at hxeq
    obtain ⟨U, hUss, hUo, hxU⟩ := mem_nhds_iff.mp (hxeq 1 one_pos)
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).1 (hpt x)
    refine ⟨U, hUo, hxU, r + 1, fun f hf y hy => ?_⟩
    have hdf : dist (f x) (f y) < 1 := hUss hy ⟨f, hf⟩
    have hfx : |f x| ≤ r := by
      have : f x ∈ closedBall (0 : ℝ) r := hr ⟨f, hf, rfl⟩
      simpa [mem_closedBall, Real.dist_eq] using this
    have : |f y| ≤ |f x| + dist (f x) (f y) := by
      calc |f y|
          = |f x + (f y - f x)| := by simp
        _ ≤ |f x| + |f y - f x| := abs_add_le _ _
        _ = |f x| + dist (f y) (f x) := by rw [Real.dist_eq]
        _ = |f x| + dist (f x) (f y) := by rw [dist_comm]
    linarith
  choose U hUo hxU M hM using hloc
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  rcases t.eq_empty_or_nonempty with ht0 | htne
  · refine ⟨0, fun f hf x => ?_⟩
    have : x ∈ (∅ : Set K) := by
      simpa [ht0] using ht (mem_univ x)
    exact this.elim
  · refine ⟨t.sup' htne M, fun f hf x => ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact (hM i f hf x hxi).trans (Finset.le_sup' M hi)

lemma closed_both_conditions_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : Set C(K, ℝ)) (hcl : IsClosed F)
    (hmargin : ∀ x : K, ∀ ε > 0, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ f ∈ F, dist (f y) (f x) < ε)
    (hpt : ∀ x : K, Bornology.IsBounded ((fun f : C(K, ℝ) => f x) '' F)) :
    IsCompact F := by
  have heq : Equicontinuous ((↑) : F → K → ℝ) :=
    equicontinuous_of_common_margin F hmargin
  obtain ⟨C, hC⟩ := uniformly_bounded_of_local F heq hpt
  let e := isometryEquivBoundedOfCompact K ℝ
  let A := e '' F
  have hAclosed : IsClosed A := e.toHomeomorph.isClosedMap F hcl
  have hin : ∀ f x, f ∈ A → f x ∈ Icc (-C) C := by
    intro f x hf
    rcases hf with ⟨g, hg, rfl⟩
    have : |g x| ≤ C := hC g hg x
    exact abs_le.mp this
  have heqA : Equicontinuous ((↑) : A → K → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    have hxeq := heq x
    rw [Metric.equicontinuousAt_iff_right] at hxeq
    intro ε hε
    filter_upwards [hxeq ε hε] with y hy f
    rcases f with ⟨f, ⟨g, hg, rfl⟩⟩
    exact hy ⟨g, hg⟩
  have hAcomp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Icc (-C) C) isCompact_Icc A hAclosed hin heqA
  have : F = e.symm '' A := by
    ext f
    simp [A]
  rw [this]
  exact hAcomp.image e.symm.continuous

/-! Option 3: Heine–Borel in ℝⁿ, but not for maps. -/

lemma heine_borel {n : ℕ} (s : Set (Fin n → ℝ))
    (hc : IsClosed s) (hb : Bornology.IsBounded s) : IsCompact s :=
  (isCompact_iff_isClosed_bounded).2 ⟨hc, hb⟩

noncomputable def sine (n : ℕ) : C(I01, ℝ) :=
  ⟨fun x => Real.sin (n * Real.pi * x.1), by fun_prop⟩

noncomputable def sines : Set C(I01, ℝ) := sine '' {n : ℕ | 1 ≤ n}

lemma sines_bounded : Bornology.IsBounded sines := by
  refine (isBounded_iff_subset_closedBall (0 : C(I01, ℝ))).2 ⟨1, ?_⟩
  intro f hf
  rcases hf with ⟨n, _hn, rfl⟩
  rw [mem_closedBall, ContinuousMap.dist_le_iff_of_nonempty]
  intro x
  simpa [sine] using Real.abs_sin_le_one _

lemma integral_cos_int_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (k * Real.pi * x) = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hc : (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hc]
    simp [intervalIntegral.integral_cos, Real.sin_int_mul_pi, smul_eq_mul, hk]

lemma two_sin_mul_sin (a b : ℝ) :
    2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

lemma integral_sin_pi_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, Real.sin (n * Real.pi * x) ^ 2 = 1 / 2 := by
  have hform : ∀ x, Real.sin (n * Real.pi * x) ^ 2 =
      1 / 2 - Real.cos ((2 * n : ℤ) * Real.pi * x) / 2 := by
    intro x
    have := Real.sin_sq_eq_half_sub (n * Real.pi * x)
    simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using this
  simp_rw [hform]
  have hne : (2 * n : ℤ) ≠ 0 := by
    have : (0 : ℤ) < n := Int.natCast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    omega
  have hI : IntervalIntegrable
      (fun x => (1 / 2 : ℝ) - Real.cos ((2 * n : ℤ) * Real.pi * x) / 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, intervalIntegral.integral_div,
    integral_cos_int_pi]
  · simp [hne]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma integral_sin_pi_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    ∫ x in (0 : ℝ)..1, Real.sin (n * Real.pi * x) * Real.sin (m * Real.pi * x) = 0 := by
  have hform : ∀ x,
      Real.sin (n * Real.pi * x) * Real.sin (m * Real.pi * x) =
        (Real.cos (((n : ℤ) - (m : ℤ)) * Real.pi * x) -
          Real.cos (((n : ℤ) + (m : ℤ)) * Real.pi * x)) / 2 := by
    intro x
    have h := two_sin_mul_sin (n * Real.pi * x) (m * Real.pi * x)
    have ha : ((n : ℤ) - (m : ℤ) : ℝ) * Real.pi * x =
        n * Real.pi * x - m * Real.pi * x := by push_cast; ring
    have hb : ((n : ℤ) + (m : ℤ) : ℝ) * Real.pi * x =
        n * Real.pi * x + m * Real.pi * x := by push_cast; ring
    rw [ha, hb]
    linarith
  simp_rw [hform]
  have hne1 : ((n : ℤ) - (m : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (Int.natCast_inj.not.mpr hne)
  have hne2 : ((n : ℤ) + (m : ℤ)) ≠ 0 := by
    have : (0 : ℤ) < n := Int.natCast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    have : (0 : ℤ) < m := Int.natCast_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
    omega
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_cos_int_pi,
    integral_cos_int_pi]
  · simp [hne1, hne2]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma dist_sine_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    (1 : ℝ) ≤ dist (sine n) (sine m) := by
  have hsq :
      ∫ x in (0 : ℝ)..1,
          (Real.sin (n * Real.pi * x) - Real.sin (m * Real.pi * x)) ^ 2 = 1 := by
    have hcongr : ∀ x,
        (Real.sin (n * Real.pi * x) - Real.sin (m * Real.pi * x)) ^ 2 =
          Real.sin (n * Real.pi * x) ^ 2
            - 2 * Real.sin (n * Real.pi * x) * Real.sin (m * Real.pi * x)
            + Real.sin (m * Real.pi * x) ^ 2 := by
      intro x; ring
    simp_rw [hcongr]
    have hI1 := Continuous.intervalIntegrable
      (f := fun x => Real.sin (n * Real.pi * x) ^ 2) (by fun_prop) (0 : ℝ) 1
    have hI2 := Continuous.intervalIntegrable
      (f := fun x => (2 : ℝ) * Real.sin (n * Real.pi * x) * Real.sin (m * Real.pi * x))
      (by fun_prop) (0 : ℝ) 1
    have hI3 := Continuous.intervalIntegrable
      (f := fun x => Real.sin (m * Real.pi * x) ^ 2) (by fun_prop) (0 : ℝ) 1
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_sin_pi_sq hn, integral_sin_pi_sq hm,
      integral_sin_pi_mul hn hm hne]
    · ring
    · exact hI1
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact hI3
  have hbd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (Real.sin (n * Real.pi * x) - Real.sin (m * Real.pi * x)) ^ 2 ≤
        dist (sine n) (sine m) ^ 2 := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hle : dist (sine n ⟨x, hxI⟩) (sine m ⟨x, hxI⟩) ≤ dist (sine n) (sine m) :=
      ContinuousMap.dist_apply_le_dist _
    have : |Real.sin (n * Real.pi * x) - Real.sin (m * Real.pi * x)| ≤
        dist (sine n) (sine m) := by
      simpa [sine, Real.dist_eq] using hle
    exact sq_le_sq.2 (by rwa [abs_of_nonneg dist_nonneg])
  have hmono :
      ∫ x in (0 : ℝ)..1,
          (Real.sin (n * Real.pi * x) - Real.sin (m * Real.pi * x)) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, dist (sine n) (sine m) ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hbd
  have hrhs : ∫ x in (0 : ℝ)..1, dist (sine n) (sine m) ^ 2 =
      dist (sine n) (sine m) ^ 2 := by
    simp [intervalIntegral.integral_const]
  have h1 : (1 : ℝ) ≤ dist (sine n) (sine m) ^ 2 := by linarith
  have : (1 : ℝ) ≤ |dist (sine n) (sine m)| :=
    sq_le_sq.1 (by simpa using h1)
  rwa [abs_of_nonneg dist_nonneg] at this

lemma sines_injOn : Set.InjOn sine {n : ℕ | 1 ≤ n} := by
  intro n hn m hm e
  by_contra hne
  have := dist_sine_ge hn hm hne
  simp [e] at this
  linarith

lemma sines_closed : IsClosed sines := by
  refine isClosed_of_closure_subset fun f hf => ?_
  rw [Metric.mem_closure_iff] at hf
  obtain ⟨g, hg, hd⟩ := hf (1 / 2) (by norm_num)
  rcases hg with ⟨n, hn, rfl⟩
  have : f ∈ closure ({sine n} : Set C(I01, ℝ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g', hg', hdg⟩ := hf (min ε (1 / 2)) (lt_min hε (by norm_num))
    rcases hg' with ⟨m, hm, rfl⟩
    have : m = n := by
      by_contra hne
      have hge := dist_sine_ge hn hm (Ne.symm hne)
      have : dist (sine m) (sine n) < 1 :=
        calc dist (sine m) (sine n)
            ≤ dist (sine m) f + dist f (sine n) := dist_triangle _ _ _
          _ < min ε (1 / 2) + 1 / 2 := add_lt_add_of_lt_of_le hdg hd.le
          _ ≤ 1 / 2 + 1 / 2 := add_le_add_right (min_le_right _ _) _
          _ = 1 := by norm_num
      linarith
    subst this
    exact ⟨sine n, rfl, hdg.trans_le (min_le_left _ _)⟩
  simpa [closure_singleton] using this

lemma sines_not_compact : ¬ IsCompact sines := by
  intro h
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    h.tendsto_subseq (x := fun n : ℕ => sine (n + 1))
      (fun n => ⟨n + 1, Nat.le_add_left 1 n, rfl⟩)
  have hcauchy := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  have hne : φ N + 1 ≠ φ (N + 1) + 1 := by
    have : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
    omega
  have hge := dist_sine_ge (Nat.le_add_left 1 (φ N)) (Nat.le_add_left 1 (φ (N + 1))) hne
  have hlt : dist (sine (φ N + 1)) (sine (φ (N + 1) + 1)) < 1 := hN (N + 1) (Nat.le_succ N)
  linarith

theorem main :
    (∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] (F : Set C(K, ℝ)),
      IsCompact F → ∀ x : K, ∀ ε > 0,
        ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ f ∈ F, dist (f y) (f x) < ε) ∧
    ¬ (∀ {K : Type} [TopologicalSpace K] [CompactSpace K] (F : Set C(K, ℝ)),
      IsCompact (closure F) → IsClosed F) ∧
    (∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] (F : Set C(K, ℝ)),
      IsClosed F →
      (∀ x : K, ∀ ε > 0, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, ∀ f ∈ F, dist (f y) (f x) < ε) →
      (∀ x : K, Bornology.IsBounded ((fun f : C(K, ℝ) => f x) '' F)) →
      IsCompact F) ∧
    (∀ {n : ℕ} (s : Set (Fin n → ℝ)),
      IsClosed s → Bornology.IsBounded s → IsCompact s) ∧
    ¬ (∀ {K : Type} [TopologicalSpace K] [CompactSpace K] (F : Set C(K, ℝ)),
      IsClosed F → Bornology.IsBounded F → IsCompact F) ∧
    IsCompact (closure openConsts) ∧
    ¬ IsClosed openConsts ∧
    IsClosed sines ∧
    Bornology.IsBounded sines ∧
    ¬ IsCompact sines := by
  refine ⟨?opt0, ?opt1, ?opt2, heine_borel, ?opt3, openConsts_relatively_compact,
    openConsts_not_closed, sines_closed, sines_bounded, sines_not_compact⟩
  · intro K _ _ F hF x ε hε
    exact compact_has_common_margin F hF x hε
  · intro h
    exact openConsts_not_closed (h openConsts_relatively_compact)
  · intro K _ _ F
    exact closed_both_conditions_compact
  · intro h
    exact sines_not_compact (h sines_closed sines_bounded)

end Trial
