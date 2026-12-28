import Mathlib

/-!
Certificates for claims of the inquiry "Exactly twice" (continuity), batch Cont2.
-/

namespace Arche.Lessons.Claims.Cont2

open Set Filter Topology

/-! ### The level path -/

/-- The first way: up to `1/2`, level, and up to `1`. -/
noncomputable def wayF (x : ℝ) : ℝ := min (3 * x / 2) (max (1 / 2) (3 * x / 2 - 1 / 2))

noncomputable def swing (u : ℝ) : ℝ := u * Real.sin (3 * Real.pi / 4 / u)

/-- The second way: swings around `1/2` that gather at `1/2`, then straight up. -/
noncomputable def wayG (t : ℝ) : ℝ := 1 / 2 + swing (max (1 / 2 - t) 0) + max (t - 1 / 2) 0

lemma abs_swing_le (u : ℝ) : |swing u| ≤ |u| := by
  unfold swing
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma continuous_swing : Continuous swing := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h : u = 0
  · subst h
    have h0 : swing 0 = 0 := by simp [swing]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun v => ?_) (by simpa using (continuous_abs.tendsto (0 : ℝ)))
    simpa [Real.norm_eq_abs] using abs_swing_le v
  · unfold swing
    exact continuousAt_id.mul
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id h))

lemma continuous_wayF : Continuous wayF := by unfold wayF; fun_prop

lemma continuous_wayG : Continuous wayG := by
  unfold wayG
  exact (continuous_const.add (continuous_swing.comp (by fun_prop))).add (by fun_prop)

lemma wayG_left {t : ℝ} (h : t ≤ 1 / 2) : wayG t = 1 / 2 + swing (1 / 2 - t) := by
  unfold wayG
  rw [max_eq_left (by linarith), max_eq_right (by linarith), add_zero]

lemma wayG_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : wayG t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total t (1 / 2) with h | h
  · rw [wayG_left h]
    have := abs_swing_le (1 / 2 - t)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t)] at this
    have := abs_le.1 this
    constructor <;> linarith [ht.1, this.1, this.2]
  · have : wayG t = t := by
      unfold wayG
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      simp [swing]
    rw [this]; exact ht

lemma wayF_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : wayF x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  unfold wayF
  constructor
  · exact le_min (by linarith) (le_trans (by norm_num) (le_max_left _ _))
  · exact le_trans (min_le_right _ _) (max_le (by norm_num) (by linarith))

lemma wayF_gt {x : ℝ} (h : 1 / 2 < wayF x) : 2 / 3 < x := by
  unfold wayF at h
  have := (lt_min_iff.1 h).2
  rcases lt_max_iff.1 this with h' | h'
  · exact absurd h' (lt_irrefl _)
  · linarith

lemma wayF_lt {x : ℝ} (h : wayF x < 1 / 2) : x < 1 / 3 := by
  unfold wayF at h
  rcases min_lt_iff.1 h with h' | h'
  · linarith
  · exact absurd (lt_of_le_of_lt (le_max_left _ _) h') (lt_irrefl _)

/-- Points arbitrarily close to `1/2` from the left with the second way above and below `1/2`. -/
lemma swing_both (η : ℝ) (hη : 0 < η) :
    (∃ u, 0 < u ∧ u < η ∧ 0 < swing u) ∧ (∃ u, 0 < u ∧ u < η ∧ swing u < 0) := by
  have key : ∀ a : ℝ, 0 < a → ∃ k : ℕ, ∃ u : ℝ, 0 < u ∧ u < η ∧
      3 * Real.pi / 4 / u = a + k * (2 * Real.pi) := by
    intro a ha
    have hπ := Real.pi_pos
    obtain ⟨k, hk⟩ := exists_nat_gt (3 * Real.pi / 4 / η / (2 * Real.pi))
    refine ⟨k, 3 * Real.pi / 4 / (a + k * (2 * Real.pi)), ?_, ?_, ?_⟩
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity), div_lt_iff₀ hη] at hk
      nlinarith [mul_pos hη ha]
    · have : a + k * (2 * Real.pi) ≠ 0 := by positivity
      field_simp
  have hπ := Real.pi_pos
  constructor
  · obtain ⟨k, u, hu, huη, he⟩ := key (Real.pi / 2) (by positivity)
    refine ⟨u, hu, huη, ?_⟩
    unfold swing
    rw [he, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    exact hu
  · obtain ⟨k, u, hu, huη, he⟩ := key (Real.pi / 2 + Real.pi) (by positivity)
    refine ⟨u, hu, huη, ?_⟩
    unfold swing
    rw [he, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith

/-- level-path -/
theorem level_path :
    ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      f 0 = 0 ∧ g 0 = 0 ∧ f 1 = 1 ∧ g 1 = 1 ∧
      ¬ ∃ s t : ℝ → ℝ, ContinuousOn s (Icc 0 1) ∧ ContinuousOn t (Icc 0 1) ∧
        MapsTo s (Icc 0 1) (Icc 0 1) ∧ MapsTo t (Icc 0 1) (Icc 0 1) ∧
        s 0 = 0 ∧ t 0 = 0 ∧ s 1 = 1 ∧ t 1 = 1 ∧ EqOn (f ∘ s) (g ∘ t) (Icc 0 1) := by
  refine ⟨wayF, wayG, continuous_wayF.continuousOn, continuous_wayG.continuousOn,
    fun _ h => wayF_mem h, fun _ h => wayG_mem h, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wayF; norm_num
  · rw [wayG_left (by norm_num)]
    unfold swing
    have : 3 * Real.pi / 4 / (1 / 2 - 0) = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  · unfold wayF; norm_num
  · unfold wayG swing
    rw [max_eq_right (by norm_num), max_eq_left (by norm_num)]
    norm_num
  rintro ⟨s, t, hs, ht, -, -, -, ht0, -, ht1, heq⟩
  set S : Set ℝ := Icc 0 1 ∩ t ⁻¹' Ici (1 / 2) with hS
  have hSc : IsClosed S := ht.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, by simp [ht1]; norm_num⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hmem := hSc.csInf_mem hSne hSb
  set τ := sInf S with hτ
  have hτ01 : τ ∈ Icc (0 : ℝ) 1 := hmem.1
  have hτge : 1 / 2 ≤ t τ := hmem.2
  have hbefore : ∀ x ∈ Icc (0 : ℝ) 1, x < τ → t x < 1 / 2 := by
    intro x hx hlt
    by_contra hc
    exact absurd (csInf_le hSb ⟨hx, not_lt.1 hc⟩) (not_le.2 hlt)
  have hτpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ01.1 with h | h
    · exact h
    · rw [← h, ht0] at hτge; norm_num at hτge
  have htτ : t τ = 1 / 2 := by
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hτ01.2
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hτ01.1 (ht.mono hsub)
      (show (1 / 2 : ℝ) ∈ Icc (t 0) (t τ) from ⟨by rw [ht0]; norm_num, hτge⟩)
    have : τ ≤ c := csInf_le hSb ⟨hsub hc, by simp [hce]⟩
    rw [le_antisymm hc.2 this] at hce; exact hce
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hs τ hτ01 (1 / 6) (by norm_num)
  set τ1 := max 0 (τ - δ / 2) with hτ1
  have hτ1lt : τ1 < τ := max_lt hτpos (by linarith)
  have hτ10 : 0 ≤ τ1 := le_max_left _ _
  have hτ11 : τ1 ∈ Icc (0 : ℝ) 1 := ⟨hτ10, le_trans hτ1lt.le hτ01.2⟩
  have htτ1 := hbefore τ1 hτ11 hτ1lt
  have hsub : Icc τ1 τ ⊆ Icc 0 1 := Icc_subset_Icc hτ10 hτ01.2
  have hhit : ∀ u, 0 < u → u < 1 / 2 - t τ1 → ∃ x ∈ Icc (0 : ℝ) 1,
      dist (s x) (s τ) < 1 / 6 ∧ wayF (s x) = 1 / 2 + swing u := by
    intro u hu hu'
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hτ1lt.le (ht.mono hsub)
      (show (1 / 2 - u : ℝ) ∈ Icc (t τ1) (t τ) from ⟨by linarith, by rw [htτ]; linarith⟩)
    refine ⟨c, hsub hc, hcont c (hsub hc) ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      have h1 : τ - δ / 2 ≤ τ1 := le_max_right _ _
      constructor <;> linarith [hc.1, hc.2]
    · have := heq (hsub hc)
      simp only [Function.comp] at this
      rw [this, hce, wayG_left (by linarith)]
      congr 2; ring
  obtain ⟨⟨u, hu, huη, hup⟩, ⟨v, hv, hvη, hvn⟩⟩ := swing_both (1 / 2 - t τ1) (by linarith)
  obtain ⟨x, -, hxd, hxe⟩ := hhit u hu huη
  obtain ⟨y, -, hyd, hye⟩ := hhit v hv hvη
  have h1 := wayF_gt (x := s x) (by rw [hxe]; linarith)
  have h2 := wayF_lt (x := s y) (by rw [hye]; linarith)
  rw [Real.dist_eq, abs_lt] at hxd hyd
  linarith [hxd.1, hxd.2, hyd.1, hyd.2]

/-! ### Covering loops -/

/-- A stretch that covers `[c, d]` has a part whose values are exactly `[c, d]`. -/
lemma exact_cover {g : ℝ → ℝ} {a b c d : ℝ} (hg : ContinuousOn g (Icc a b)) (hcd : c ≤ d)
    (h : Icc c d ⊆ g '' Icc a b) :
    ∃ p q, p ≤ q ∧ Icc p q ⊆ Icc a b ∧ g '' Icc p q = Icc c d := by
  obtain ⟨x, hx, hgx⟩ := h (left_mem_Icc.2 hcd)
  obtain ⟨y, hy, hgy⟩ := h (right_mem_Icc.2 hcd)
  have main : ∀ x y c d : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      g x = c → g y = d → ∃ p q, p ≤ q ∧ Icc p q ⊆ Icc a b ∧ g '' Icc p q = uIcc c d := by
    intro x y c d hx hy hxy hgx hgy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    -- the last place with value c
    set S := Icc x y ∩ g ⁻¹' {c}
    have hSc : IsClosed S := (hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
    have hSne : S.Nonempty := ⟨x, left_mem_Icc.2 hxy, hgx⟩
    have hSb : BddAbove S := ⟨y, fun z hz => hz.1.2⟩
    have hp := hSc.csSup_mem hSne hSb
    set p := sSup S
    have hsub2 : Icc p y ⊆ Icc x y := Icc_subset_Icc hp.1.1 le_rfl
    set T := Icc p y ∩ g ⁻¹' {d}
    have hTc : IsClosed T := (hg.mono (hsub2.trans hsub)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
    have hTne : T.Nonempty := ⟨y, right_mem_Icc.2 hp.1.2, hgy⟩
    have hTb : BddBelow T := ⟨p, fun z hz => hz.1.1⟩
    have hq := hTc.csInf_mem hTne hTb
    set q := sInf T
    have hpq : p ≤ q := hq.1.1
    have hsub3 : Icc p q ⊆ Icc a b := (Icc_subset_Icc le_rfl hq.1.2).trans (hsub2.trans hsub)
    have hgp : g p = c := hp.2
    have hgq : g q = d := hq.2
    have hc := hg.mono hsub3
    have onlyc : ∀ z ∈ Icc p q, g z = c → z = p := by
      intro z hz hzc
      exact le_antisymm (le_csSup hSb ⟨⟨hp.1.1.trans hz.1, hz.2.trans hq.1.2⟩, hzc⟩) hz.1
    have onlyd : ∀ z ∈ Icc p q, g z = d → z = q := by
      intro z hz hzd
      exact le_antisymm hz.2 (csInf_le hTb ⟨⟨hz.1, hz.2.trans hq.1.2⟩, hzd⟩)
    refine ⟨p, q, hpq, hsub3, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      by_contra hv
      rw [Set.mem_uIcc] at hv
      push Not at hv
      have h1 : Icc p z ⊆ Icc p q := Icc_subset_Icc le_rfl hz.2
      have h2 : Icc z q ⊆ Icc p q := Icc_subset_Icc hz.1 le_rfl
      have key : (c ∈ uIcc (g z) (g q) ∧ c ≠ d) ∨ (d ∈ uIcc (g p) (g z) ∧ c ≠ d) ∨ c = d := by
        by_cases hcd' : c = d
        · exact Or.inr (Or.inr hcd')
        rcases lt_or_gt_of_ne hcd' with hlt | hlt
        · rcases lt_or_ge (g z) c with hzc | hzc
          · left; refine ⟨?_, hcd'⟩; rw [hgq, Set.mem_uIcc]; left; exact ⟨hzc.le, hlt.le⟩
          · right; left; refine ⟨?_, hcd'⟩; rw [hgp, Set.mem_uIcc]; left
            exact ⟨hlt.le, (hv.1 hzc).le⟩
        · rcases lt_or_ge (g z) d with hzd | hzd
          · right; left; refine ⟨?_, hcd'⟩; rw [hgp, Set.mem_uIcc]; right
            exact ⟨hzd.le, hlt.le⟩
          · left; refine ⟨?_, hcd'⟩; rw [hgq, Set.mem_uIcc]; right
            exact ⟨hlt.le, (hv.2 hzd).le⟩
      rcases key with ⟨hk, hne⟩ | ⟨hk, hne⟩ | hcd'
      · have hcz : ContinuousOn g (uIcc z q) := by
          rw [uIcc_of_le hz.2]; exact hc.mono h2
        obtain ⟨w, hw, hwe⟩ := intermediate_value_uIcc hcz hk
        rw [uIcc_of_le hz.2] at hw
        have hwp := onlyc w (h2 hw) hwe
        have hzp : z = p := le_antisymm (hwp ▸ hw.1) hz.1
        rw [hzp, hgp] at hv
        rcases le_total c d with h' | h'
        · exact absurd (hv.1 le_rfl) (not_lt.2 h')
        · rcases lt_or_eq_of_le h' with h'' | h''
          · exact absurd (hv.2 h''.le) (lt_irrefl _)
          · exact hne h''.symm
      · have hcz : ContinuousOn g (uIcc p z) := by
          rw [uIcc_of_le hz.1]; exact hc.mono h1
        obtain ⟨w, hw, hwe⟩ := intermediate_value_uIcc hcz hk
        rw [uIcc_of_le hz.1] at hw
        have hwq := onlyd w (h1 hw) hwe
        have hzq : z = q := le_antisymm hz.2 (hwq ▸ hw.2)
        rw [hzq, hgq] at hv
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact absurd (hv.1 h'.le) (lt_irrefl _)
        · exact absurd (hv.2 le_rfl) (not_lt.2 h'.le)
      · have hz' := hv.1
        have hz'' := hv.2
        rw [← hcd'] at hz' hz''
        have hzne : g z ≠ c := fun h => by
          have := hz' h.ge
          rw [h] at this
          exact lt_irrefl _ this
        have hpq' : p = q := (onlyc q (right_mem_Icc.2 hpq) (by rw [hgq, hcd'])).symm
        have : z = p := le_antisymm (hpq' ▸ hz.2) hz.1
        exact hzne (by rw [this, hgp])
    · have hcz : ContinuousOn g (uIcc p q) := by rwa [uIcc_of_le hpq]
      have := intermediate_value_uIcc hcz
      rwa [uIcc_of_le hpq, hgp, hgq] at this
  rcases le_total x y with hxy | hxy
  · have := main x y c d hx hy hxy hgx hgy
    rwa [uIcc_of_le hcd] at this
  · have := main y x d c hy hx hxy hgy hgx
    rwa [uIcc_of_ge hcd] at this

lemma iterate_contOn {J : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f J) (hm : MapsTo f J J) :
    ∀ n, ContinuousOn (f^[n]) J
  | 0 => continuousOn_id
  | n + 1 => by
      rw [Function.iterate_succ]
      exact (iterate_contOn hf hm n).comp hf hm

lemma chain {J : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f J) (hm : MapsTo f J J) :
    ∀ (m : ℕ) (a b : ℕ → ℝ) (c d : ℝ), c ≤ d → (∀ k ≤ m, a k ≤ b k) →
      (∀ k ≤ m, Icc (a k) (b k) ⊆ J) →
      (∀ k < m, Icc (a (k + 1)) (b (k + 1)) ⊆ f '' Icc (a k) (b k)) →
      Icc c d ⊆ f '' Icc (a m) (b m) →
      ∃ p q, p ≤ q ∧ Icc p q ⊆ Icc (a 0) (b 0) ∧ f^[m + 1] '' Icc p q = Icc c d ∧
        ∀ x ∈ Icc p q, ∀ k ≤ m, f^[k] x ∈ Icc (a k) (b k) := by
  intro m
  induction m with
  | zero =>
      intro a b c d hcd hab hJ _ hlast
      obtain ⟨p, q, hpq, hsub, himg⟩ := exact_cover (hf.mono (hJ 0 le_rfl)) hcd hlast
      refine ⟨p, q, hpq, hsub, by simpa using himg, ?_⟩
      intro x hx k hk
      obtain rfl : k = 0 := by omega
      exact hsub hx
  | succ m ih =>
      intro a b c d hcd hab hJ hcov hlast
      obtain ⟨p', q', hpq', hsub', himg', hit⟩ := ih (fun k => a (k + 1)) (fun k => b (k + 1)) c d
        hcd (fun k hk => hab _ (by omega)) (fun k hk => hJ _ (by omega))
        (fun k hk => hcov _ (by omega)) hlast
      have h01 : Icc p' q' ⊆ f '' Icc (a 0) (b 0) := hsub'.trans (hcov 0 (by omega))
      obtain ⟨p, q, hpq, hsub, himg⟩ := exact_cover (hf.mono (hJ 0 (by omega))) hpq' h01
      refine ⟨p, q, hpq, hsub, ?_, ?_⟩
      · rw [Function.iterate_succ, image_comp, himg, himg']
      · intro x hx k hk
        cases k with
        | zero => exact hsub hx
        | succ k =>
            rw [Function.iterate_succ_apply]
            exact hit (f x) (himg ▸ mem_image_of_mem f hx) k (by omega)

/-- covering-loop -/
theorem covering_loop (J : Set ℝ) (hJ : J.OrdConnected) (f : ℝ → ℝ) (hf : ContinuousOn f J)
    (hm : MapsTo f J J) (n : ℕ) (hn : 1 ≤ n) (a b : ℕ → ℝ) (hab : ∀ k < n, a k < b k)
    (hsub : ∀ k < n, Icc (a k) (b k) ⊆ J)
    (hcov : ∀ k < n - 1, Icc (a (k + 1)) (b (k + 1)) ⊆ f '' Icc (a k) (b k))
    (hloop : Icc (a 0) (b 0) ⊆ f '' Icc (a (n - 1)) (b (n - 1))) :
    ∃ x ∈ Icc (a 0) (b 0), f^[n] x = x ∧ ∀ k < n, f^[k] x ∈ Icc (a k) (b k) := by
  have _ := hJ
  have h0 : a 0 ≤ b 0 := (hab 0 (by omega)).le
  obtain ⟨p, q, hpq, hpsub, himg, hit⟩ := chain hf hm (n - 1) a b (a 0) (b 0) h0
    (fun k hk => (hab k (by omega)).le) (fun k hk => hsub k (by omega)) hcov hloop
  rw [show n - 1 + 1 = n by omega] at himg
  have hcont : ContinuousOn (fun x => f^[n] x - x) (Icc p q) :=
    ((iterate_contOn hf hm n).mono (hpsub.trans (hsub 0 (by omega)))).sub continuousOn_id
  obtain ⟨u, hu, hue⟩ : a 0 ∈ f^[n] '' Icc p q := himg ▸ left_mem_Icc.2 h0
  obtain ⟨v, hv, hve⟩ : b 0 ∈ f^[n] '' Icc p q := himg ▸ right_mem_Icc.2 h0
  have huv : uIcc u v ⊆ Icc p q := uIcc_subset_Icc hu hv
  have h0mem : (0 : ℝ) ∈ uIcc (f^[n] u - u) (f^[n] v - v) := by
    rw [Set.mem_uIcc]; left
    rw [hue, hve]
    constructor
    · linarith [(hpsub hu).1]
    · linarith [(hpsub hv).2]
  obtain ⟨z, hz, hze⟩ := intermediate_value_uIcc (hcont.mono huv) h0mem
  have hz' := huv hz
  exact ⟨z, hpsub hz', by simpa [sub_eq_zero] using hze, fun k hk => hit z hz' k (by omega)⟩

/-! ### Period five without period three -/

/-- five-not-three -/
theorem five_not_three (f : ℝ → ℝ) (h1 : f 1 = 3) (h2 : f 2 = 5) (h3 : f 3 = 4) (h4 : f 4 = 2)
    (h5 : f 5 = 1)
    (a1 : ∀ x ∈ Icc (1 : ℝ) 2, f x = f 1 + (x - 1) * (f 2 - f 1))
    (a2 : ∀ x ∈ Icc (2 : ℝ) 3, f x = f 2 + (x - 2) * (f 3 - f 2))
    (a3 : ∀ x ∈ Icc (3 : ℝ) 4, f x = f 3 + (x - 3) * (f 4 - f 3))
    (a4 : ∀ x ∈ Icc (4 : ℝ) 5, f x = f 4 + (x - 4) * (f 5 - f 4)) :
    Function.minimalPeriod f 1 = 5 ∧ ∀ x ∈ Icc (1 : ℝ) 5, Function.minimalPeriod f x ≠ 3 := by
  constructor
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    apply Function.minimalPeriod_eq_prime
    · simp [Function.IsPeriodicPt, Function.IsFixedPt, h1, h2, h3, h4, h5]
    · simp [Function.IsFixedPt, h1]
  · intro x hx h
    have h33 : f (f (f x)) = x := by
      have := Function.iterate_minimalPeriod (f := f) (x := x)
      rw [h] at this
      simpa using this
    have step : ∀ y ∈ Icc (1 : ℝ) 5,
        (y ∈ Icc (1 : ℝ) 2 ∧ f y = 2 * y + 1) ∨ (y ∈ Icc (2 : ℝ) 3 ∧ f y = 7 - y) ∨
        (y ∈ Icc (3 : ℝ) 4 ∧ f y = 10 - 2 * y) ∨ (y ∈ Icc (4 : ℝ) 5 ∧ f y = 6 - y) := by
      intro y hy
      rcases le_total y 2 with c2 | c2
      · have m : y ∈ Icc (1 : ℝ) 2 := ⟨hy.1, c2⟩
        exact Or.inl ⟨m, by rw [a1 y m, h1, h2]; ring⟩
      rcases le_total y 3 with c3 | c3
      · have m : y ∈ Icc (2 : ℝ) 3 := ⟨c2, c3⟩
        exact Or.inr (Or.inl ⟨m, by rw [a2 y m, h2, h3]; ring⟩)
      rcases le_total y 4 with c4 | c4
      · have m : y ∈ Icc (3 : ℝ) 4 := ⟨c3, c4⟩
        exact Or.inr (Or.inr (Or.inl ⟨m, by rw [a3 y m, h3, h4]; ring⟩))
      · have m : y ∈ Icc (4 : ℝ) 5 := ⟨c4, hy.2⟩
        exact Or.inr (Or.inr (Or.inr ⟨m, by rw [a4 y m, h4, h5]; ring⟩))
    have range : ∀ y ∈ Icc (1 : ℝ) 5, f y ∈ Icc (1 : ℝ) 5 := by
      intro y hy
      rcases step y hy with ⟨m, e⟩ | ⟨m, e⟩ | ⟨m, e⟩ | ⟨m, e⟩ <;> rw [e] <;>
        constructor <;> linarith [m.1, m.2]
    have hfix : x = 10 / 3 := by
      have hy := range x hx
      have hz := range _ hy
      rcases step x hx with ⟨m, e⟩ | ⟨m, e⟩ | ⟨m, e⟩ | ⟨m, e⟩ <;>
      rcases step _ hy with ⟨m', e'⟩ | ⟨m', e'⟩ | ⟨m', e'⟩ | ⟨m', e'⟩ <;>
      rcases step _ hz with ⟨m'', e''⟩ | ⟨m'', e''⟩ | ⟨m'', e''⟩ | ⟨m'', e''⟩ <;>
      obtain ⟨l, r⟩ := m <;> obtain ⟨l', r'⟩ := m' <;> obtain ⟨l'', r''⟩ := m'' <;>
      linarith
    have hfx : Function.IsPeriodicPt f 1 x := by
      have m : x ∈ Icc (3 : ℝ) 4 := by rw [hfix]; constructor <;> norm_num
      have : f x = x := by rw [a3 x m, h3, h4, hfix]; norm_num
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using this
    have := hfx.minimalPeriod_le one_pos
    omega

/-! ### The egg -/

abbrev E := EuclideanSpace ℝ (Fin 2)

open scoped RealInnerProductSpace

/-- The unit vector pointing from `Y` to `X`. -/
noncomputable def u (X Y : E) : E := ‖X - Y‖⁻¹ • (X - Y)

lemma norm_u {X Y : E} (h : X ≠ Y) : ‖u X Y‖ = 1 :=
  norm_smul_inv_norm (sub_ne_zero.2 h)

lemma dist_ge {P Q Z : E} (h : P ≠ Q) : dist P Q + ⟪u P Q, Z - P⟫ ≤ dist Z Q := by
  have h1 : ⟪u P Q, Z - Q⟫ ≤ ‖Z - Q‖ := by
    have := real_inner_le_norm (u P Q) (Z - Q)
    rwa [norm_u h, one_mul] at this
  have h2 : ⟪u P Q, P - Q⟫ = ‖P - Q‖ := by
    have : ‖P - Q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    rw [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h3 : Z - P = (Z - Q) - (P - Q) := by abel
  rw [dist_eq_norm, dist_eq_norm, h3, inner_sub_right, h2]
  linarith

lemma exit_point {K : Set E} (hK : IsCompact K) {X : E} (hX : X ∈ K) {v : E} (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ X + t • v ∈ frontier K := by
  set T : Set ℝ := {t | 0 ≤ t ∧ X + t • v ∈ K} with hT
  have hTc : IsClosed T :=
    isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop : Continuous fun t : ℝ => X + t • v))
  have hTb : BddAbove T := by
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine ⟨(C + ‖X‖) / ‖v‖, fun t ht => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hv)]
    have h1 : ‖t • v‖ ≤ ‖X + t • v‖ + ‖X‖ := by
      have := norm_sub_le (X + t • v) X
      simpa using this
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
    linarith [hC _ ht.2]
  have hTne : T.Nonempty := ⟨0, le_rfl, by simpa using hX⟩
  have hm := hTc.csSup_mem hTne hTb
  refine ⟨sSup T, hm.1, subset_closure hm.2, fun hint => ?_⟩
  have hopen : IsOpen ((fun t : ℝ => X + t • v) ⁻¹' interior K) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (sSup T) hint
  have : sSup T + ε / 2 ∈ T := by
    refine ⟨by linarith [hm.1], ?_⟩
    have : sSup T + ε / 2 ∈ Metric.ball (sSup T) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    exact interior_subset (hball this : X + (sSup T + ε / 2) • v ∈ interior K)
  linarith [le_csSup hTb this]

lemma between_boundary {K : Set E} (hK : IsCompact K) {X : E} (hX : X ∈ K) :
    ∃ A ∈ frontier K, ∃ B ∈ frontier K, X ∈ segment ℝ A B := by
  set v : E := EuclideanSpace.single 0 1 with hv
  have hv0 : v ≠ 0 := by
    intro h
    have := congrArg (fun w : E => w 0) h
    simp [hv] at this
  obtain ⟨s, hs, hA⟩ := exit_point hK hX hv0
  obtain ⟨t, ht, hB⟩ := exit_point hK hX (neg_ne_zero.2 hv0)
  refine ⟨_, hA, _, hB, ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h | h
  · have hs0 : s = 0 := by linarith
    rw [hs0, zero_smul, add_zero]
    exact left_mem_segment _ _ _
  · refine ⟨t / (s + t), s / (s + t), div_nonneg ht h.le, div_nonneg hs h.le, ?_, ?_⟩
    · rw [← add_div, add_comm, div_self h.ne']
    · have e1 : t / (s + t) + s / (s + t) = 1 := by
        rw [← add_div, add_comm, div_self h.ne']
      have e2 : t / (s + t) * s - s / (s + t) * t = 0 := by ring
      calc (t / (s + t)) • (X + s • v) + (s / (s + t)) • (X + t • -v)
          = (t / (s + t) + s / (s + t)) • X + (t / (s + t) * s - s / (s + t) * t) • v := by module
        _ = X := by rw [e1, e2, one_smul, zero_smul, add_zero]

lemma le_on_of_frontier {K : Set E} (hK : IsCompact K) {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    {M : ℝ} (h : ∀ X ∈ frontier K, F X ≤ M) : ∀ X ∈ K, F X ≤ M := by
  intro X hX
  obtain ⟨A, hA, B, hB, hseg⟩ := between_boundary hK hX
  exact le_trans (hF.le_on_segment (mem_univ _) (mem_univ _) hseg) (max_le (h A hA) (h B hB))

lemma convex_dist (Q : E) : ConvexOn ℝ univ (fun X => dist X Q) := convexOn_univ_dist Q

lemma frontier_not_segment {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (A B : E) : ∃ X ∈ frontier K, X ∉ segment ℝ A B := by
  by_contra h
  push Not at h
  have hsub : K ⊆ segment ℝ A B := by
    intro X hX
    obtain ⟨C, hC, D, hD, hseg⟩ := between_boundary hK hX
    exact (convex_segment A B).segment_subset (h C hC) (h D hD) hseg
  obtain ⟨z, hz⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have key : ∀ i : Fin 2, ∃ a : ℝ,
      (EuclideanSpace.single i (ε / 2) : E) = a • (B - A) := by
    intro i
    have h1 : z + EuclideanSpace.single i (ε / 2) ∈ segment ℝ A B := by
      refine hsub (interior_subset (hball ?_))
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h2 : z ∈ segment ℝ A B := hsub (interior_subset hz)
    rw [segment_eq_image'] at h1 h2
    obtain ⟨t1, -, e1⟩ := h1
    obtain ⟨t2, -, e2⟩ := h2
    refine ⟨t1 - t2, ?_⟩
    have : (EuclideanSpace.single i (ε / 2) : E)
        = (z + EuclideanSpace.single i (ε / 2)) - z := by abel
    rw [this, ← e1]
    conv_lhs => arg 2; rw [← e2]
    module
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  have a0 := congrArg (fun w : E => w 0) ha
  have a1 := congrArg (fun w : E => w 1) ha
  have b0 := congrArg (fun w : E => w 0) hb
  have b1 := congrArg (fun w : E => w 1) hb
  simp at a0 a1 b0 b1
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at a0; simp at a0; linarith
  have h1 : B 1 - A 1 = 0 := by
    rcases a1 with h | h
    · exact absurd h ha0
    · exact h
  rw [h1, mul_zero] at b1
  linarith

lemma frontier_two {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ A ∈ frontier K, ∃ B ∈ frontier K, A ≠ B := by
  obtain ⟨A, hA, -⟩ := frontier_not_segment hK hint 0 0
  obtain ⟨B, hB, hBA⟩ := frontier_not_segment hK hint A A
  rw [segment_same, mem_singleton_iff] at hBA
  exact ⟨A, hA, B, hB, Ne.symm hBA⟩

noncomputable def per (P Q R : E) : ℝ := dist P Q + dist Q R + dist R P

lemma per_distinct {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty)
    {P Q R : E} (hP : P ∈ frontier K) (hR : R ∈ frontier K)
    (hmax : ∀ X ∈ frontier K, ∀ Y ∈ frontier K, ∀ Z ∈ frontier K, per X Y Z ≤ per P Q R) :
    P ≠ Q := by
  rintro rfl
  by_cases hPR : P = R
  · subst hPR
    obtain ⟨A, hA, B, hB, hAB⟩ := frontier_two hK hint
    have := hmax A hA B hB A hA
    simp only [per, dist_self, add_zero] at this
    linarith [dist_pos.2 hAB, dist_nonneg (x := B) (y := A)]
  · obtain ⟨X, hX, hXn⟩ := frontier_not_segment hK hint P R
    have h1 := hmax P hP X hX R hR
    simp only [per, dist_self, zero_add] at h1
    have h2 : dist P R < dist P X + dist X R := by
      refine lt_of_le_of_ne (dist_triangle _ _ _) (fun h => hXn ?_)
      exact mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 h.symm)
    rw [dist_comm R P] at h1
    linarith

lemma per_angle {K : Set E} (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (huniq : ∀ P ∈ frontier K, ∃! ν : E, ‖ν‖ = 1 ∧ ∀ x ∈ K, ⟪ν, x - P⟫ ≤ 0)
    {P Q R : E} (hP : P ∈ frontier K) (hQ : Q ∈ K) (hR : R ∈ K)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hmax : ∀ X ∈ frontier K, dist X Q + dist X R ≤ dist P Q + dist P R) :
    ∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - P⟫ ≤ 0) →
      (∃ c : ℝ, 0 < c ∧ u P Q + u P R = c • ν) ∧ ⟪ν, u Q P⟫ = ⟪ν, u R P⟫ := by
  intro ν hν hsup
  have hconv : ConvexOn ℝ univ (fun X => dist X Q + dist X R) :=
    (convex_dist Q).add (convex_dist R)
  have hle := le_on_of_frontier hK hconv hmax
  have hw : ∀ x ∈ K, ⟪u P Q + u P R, x - P⟫ ≤ 0 := by
    intro x hx
    have := hle x hx
    rw [inner_add_left]
    linarith [dist_ge (Z := x) hPQ, dist_ge (Z := x) hPR]
  set w := u P Q + u P R with hwdef
  have hw0 : w ≠ 0 := by
    intro h
    set a := ‖P - Q‖ with ha
    set b := ‖P - R‖ with hb
    have ha0 : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hPQ)
    have hb0 : 0 < b := norm_pos_iff.2 (sub_ne_zero.2 hPR)
    have h' : a⁻¹ • (P - Q) + b⁻¹ • (P - R) = 0 := h
    have h'' : (a + b) • P = b • Q + a • R := by
      have := congrArg (fun v : E => (a * b) • v) h'
      simp only [smul_add, smul_smul, smul_zero] at this
      rw [show a * b * a⁻¹ = b by field_simp, show a * b * b⁻¹ = a by field_simp] at this
      rw [← sub_eq_zero]
      rw [← this]; module
    have hab : a + b ≠ 0 := by positivity
    have hPeq : P = (b / (a + b)) • Q + (a / (a + b)) • R := by
      calc P = (a + b)⁻¹ • ((a + b) • P) := by rw [inv_smul_smul₀ hab]
        _ = _ := by rw [h'']; module
    have : P ∈ interior K := by
      rw [hPeq]
      exact hs hQ hR hQR (by positivity) (by positivity)
        (by rw [← add_div, add_comm, div_self hab])
    exact hP.2 this
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hν' : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw0
  have heq : ν = ‖w‖⁻¹ • w := by
    refine (huniq P hP).unique ⟨hν, hsup⟩ ⟨hν', fun x hx => ?_⟩
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hw x hx)
  refine ⟨⟨‖w‖, hwn, by rw [heq, smul_inv_smul₀ hwn.ne']⟩, ?_⟩
  have hflip : ∀ X Y : E, u X Y = -u Y X := by
    intro X Y
    simp only [u]
    rw [norm_sub_rev, ← smul_neg, neg_sub]
  rw [hflip Q P, hflip R P, inner_neg_right, inner_neg_right, neg_inj, heq,
    real_inner_smul_left, real_inner_smul_left, hwdef, inner_add_left, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_u hPQ, norm_u hPR,
    real_inner_comm (u P Q) (u P R)]
  ring

/-- egg -/
theorem egg (K : Set E) (hK : IsCompact K) (hs : StrictConvex ℝ K) (hint : (interior K).Nonempty)
    (huniq : ∀ P ∈ frontier K, ∃! ν : E, ‖ν‖ = 1 ∧ ∀ x ∈ K, ⟪ν, x - P⟫ ≤ 0) :
    (∃ P ∈ frontier K, ∃ Q ∈ frontier K, ∃ R ∈ frontier K,
      ∀ X ∈ frontier K, ∀ Y ∈ frontier K, ∀ Z ∈ frontier K, per X Y Z ≤ per P Q R) ∧
    ∀ P ∈ frontier K, ∀ Q ∈ frontier K, ∀ R ∈ frontier K,
      (∀ X ∈ frontier K, ∀ Y ∈ frontier K, ∀ Z ∈ frontier K, per X Y Z ≤ per P Q R) →
      (P ≠ Q ∧ Q ≠ R ∧ R ≠ P) ∧
      (∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - P⟫ ≤ 0) →
        (∃ c : ℝ, 0 < c ∧ u P Q + u P R = c • ν) ∧ ⟪ν, u Q P⟫ = ⟪ν, u R P⟫) ∧
      (∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - Q⟫ ≤ 0) →
        (∃ c : ℝ, 0 < c ∧ u Q R + u Q P = c • ν) ∧ ⟪ν, u R Q⟫ = ⟪ν, u P Q⟫) ∧
      (∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - R⟫ ≤ 0) →
        (∃ c : ℝ, 0 < c ∧ u R P + u R Q = c • ν) ∧ ⟪ν, u P R⟫ = ⟪ν, u Q R⟫) := by
  have hFc : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier (hK.isClosed.frontier_subset)
  constructor
  · obtain ⟨A, hA, -⟩ := frontier_two hK hint
    have hne : (frontier K ×ˢ frontier K ×ˢ frontier K).Nonempty := ⟨(A, A, A), hA, hA, hA⟩
    have hc : Continuous (fun p : E × E × E => per p.1 p.2.1 p.2.2) := by
      unfold per
      exact ((continuous_fst.dist (continuous_fst.comp continuous_snd)).add
        ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).add
        ((continuous_snd.comp continuous_snd).dist continuous_fst)
    obtain ⟨p, hp, hmax⟩ := (hFc.prod (hFc.prod hFc)).exists_isMaxOn hne hc.continuousOn
    exact ⟨p.1, hp.1, p.2.1, hp.2.1, p.2.2, hp.2.2, fun X hX Y hY Z hZ =>
      isMaxOn_iff.1 hmax (X, Y, Z) (Set.mk_mem_prod hX (Set.mk_mem_prod hY hZ))⟩
  · intro P hP Q hQ R hR hmax
    have rot : ∀ X Y Z : E, per X Y Z = per Y Z X := by
      intro X Y Z; unfold per; ring
    have hmax2 : ∀ X ∈ frontier K, ∀ Y ∈ frontier K, ∀ Z ∈ frontier K, per X Y Z ≤ per Q R P :=
      fun X hX Y hY Z hZ => (hmax X hX Y hY Z hZ).trans_eq (rot P Q R)
    have hmax3 : ∀ X ∈ frontier K, ∀ Y ∈ frontier K, ∀ Z ∈ frontier K, per X Y Z ≤ per R P Q :=
      fun X hX Y hY Z hZ => (hmax2 X hX Y hY Z hZ).trans_eq (rot Q R P)
    have d1 := per_distinct hK hint hP hR hmax
    have d2 := per_distinct hK hint hQ hP hmax2
    have d3 := per_distinct hK hint hR hQ hmax3
    have mem : ∀ X ∈ frontier K, X ∈ K := fun X hX => hK.isClosed.frontier_subset hX
    have big : ∀ A B C : E, A ∈ frontier K → B ∈ frontier K → C ∈ frontier K →
        (∀ X ∈ frontier K, ∀ Y ∈ frontier K, ∀ Z ∈ frontier K, per X Y Z ≤ per A B C) →
        A ≠ B → B ≠ C → C ≠ A →
        ∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - A⟫ ≤ 0) →
          (∃ c : ℝ, 0 < c ∧ u A B + u A C = c • ν) ∧ ⟪ν, u B A⟫ = ⟪ν, u C A⟫ := by
      intro A B C hA hB hC hm hAB hBC hCA
      refine per_angle hK hs huniq hA (mem B hB) (mem C hC) hAB hCA.symm hBC (fun X hX => ?_)
      have := hm X hX B hB C hC
      unfold per at this
      rw [dist_comm C X, dist_comm C A] at this
      linarith
    exact ⟨⟨d1, d2, d3⟩, big P Q R hP hQ hR hmax d1 d2 d3, big Q R P hQ hR hP hmax2 d2 d3 d1,
      big R P Q hR hP hQ hmax3 d3 d1 d2⟩

/-- two-point-path -/
theorem two_point_path (K : Set E) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (hint : (interior K).Nonempty)
    (huniq : ∀ P ∈ frontier K, ∃! ν : E, ‖ν‖ = 1 ∧ ∀ x ∈ K, ⟪ν, x - P⟫ ≤ 0)
    (P Q : E) (hP : P ∈ frontier K) (hQ : Q ∈ frontier K)
    (hmax : ∀ X ∈ frontier K, ∀ Y ∈ frontier K, dist X Y ≤ dist P Q) :
    P ≠ Q ∧
    (∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - P⟫ ≤ 0) → ν = u P Q) ∧
    (∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - Q⟫ ≤ 0) → ν = u Q P) := by
  have _ := hs
  have hPQ : P ≠ Q := by
    rintro rfl
    obtain ⟨A, hA, B, hB, hAB⟩ := frontier_two hK hint
    have := hmax A hA B hB
    rw [dist_self] at this
    exact hAB (dist_le_zero.1 this)
  have one : ∀ A B : E, A ∈ frontier K → A ≠ B → (∀ X ∈ frontier K, dist X B ≤ dist A B) →
      ∀ ν : E, ‖ν‖ = 1 → (∀ x ∈ K, ⟪ν, x - A⟫ ≤ 0) → ν = u A B := by
    intro A B hA hAB hm ν hν hsup
    have hle := le_on_of_frontier hK (convex_dist B) hm
    refine (huniq A hA).unique ⟨hν, hsup⟩ ⟨norm_u hAB, fun x hx => ?_⟩
    have := hle x hx
    linarith [dist_ge (Z := x) hAB]
  refine ⟨hPQ, one P Q hP hPQ (fun X hX => hmax X hX Q hQ), one Q P hQ hPQ.symm (fun X hX => ?_)⟩
  rw [dist_comm Q P]
  exact hmax X hX P hP

/-! ### Fading function, roots, the two ends -/

/-- fades -/
theorem fades (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 < f x)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) :
    (∃ x, ∀ y, f y ≤ f x) ∧ ¬ ∃ x, ∀ y, f x ≤ f y := by
  constructor
  · apply hf.exists_forall_ge' 0
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨hbot.eventually_le_const (hpos 0), htop.eventually_le_const (hpos 0)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (htop.eventually_lt_const (hpos x)).exists
    exact absurd (hx y) (not_le.2 hy)

/-- root-table -/
theorem root_table (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt (sub_nonneg.2 hxy)
  have : Real.sqrt y ≤ Real.sqrt x + Real.sqrt (y - x) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (y - x))]
  linarith

/-- two-ends -/
theorem two_ends (f : ℝ → ℝ) (hf : ContinuousOn f (Ioo 0 1)) :
    UniformContinuousOn f (Ioo 0 1) ↔
      ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ EqOn g f (Ioo 0 1) := by
  constructor
  · intro hu
    have lim : ∀ a ∈ Icc (0 : ℝ) 1, ∃ l, Tendsto f (𝓝[Ioo 0 1] a) (𝓝 l) := by
      intro a ha
      have hne : (𝓝[Ioo (0 : ℝ) 1] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ha
      have hc : Cauchy (𝓝[Ioo (0 : ℝ) 1] a) := cauchy_nhds.mono nhdsWithin_le_nhds
      have hfc : Cauchy (map f (𝓝[Ioo (0 : ℝ) 1] a)) :=
        hc.map_of_le hu (le_principal_iff.2 self_mem_nhdsWithin)
      exact CompleteSpace.complete hfc
    obtain ⟨l0, h0⟩ := lim 0 (by norm_num)
    obtain ⟨l1, h1⟩ := lim 1 (by norm_num)
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h0
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h1
    refine ⟨extendFrom (Ioo 0 1) f, continuousOn_Icc_extendFrom_Ioo hf h0 h1, ?_⟩
    intro x hx
    exact extendFrom_extends hf x hx
  · rintro ⟨g, hg, he⟩
    exact ((isCompact_Icc.uniformContinuousOn_of_continuous hg).mono Ioo_subset_Icc_self).congr he

/-! ### The climbers, up to a hair -/

section Graph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `x` has odd degree and every vertex other than `x`, `y` has even degree, then `y` can be
reached from `x`. -/
lemma reach_of_parity [DecidableEq V] (x y : V) (hx : Odd (G.degree x))
    (h : ∀ v, v ≠ x → v ≠ y → Even (G.degree v)) : G.Reachable x y := by
  classical
  by_contra hxy
  set S : Set V := {v | G.Reachable x v} with hS
  have hdeg : ∀ v : S, (G.induce S).degree v = G.degree v.1 := by
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_congr
      { toFun := fun w => ⟨w.1.1, w.2⟩
        invFun := fun w => ⟨⟨w.1, v.2.trans (SimpleGraph.Adj.reachable w.2)⟩, w.2⟩
        left_inv := fun w => rfl
        right_inv := fun w => rfl }
  have hev := (G.induce S).even_card_odd_degree_vertices
  have hxS : x ∈ S := SimpleGraph.Reachable.refl x
  have : (Finset.univ.filter fun v : S => Odd ((G.induce S).degree v)) = {⟨x, hxS⟩} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdeg]
    constructor
    · intro hv
      by_contra hne
      have h1 : v.1 ≠ x := fun e => hne (Subtype.ext e)
      have h2 : v.1 ≠ y := fun e => hxy (e ▸ v.2)
      exact (Nat.not_even_iff_odd.2 hv) (h _ h1 h2)
    · rintro rfl; exact hx
  rw [this, Finset.card_singleton] at hev
  exact Nat.not_even_one hev

end Graph

section Grid

variable (n T : ℕ)

def nb (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => j.val + 1 = i.val ∨ i.val + 1 = j.val

def upN (A : Fin (n + 1) → ℕ) (i : Fin (n + 1)) := (nb n i).filter fun j => A j = A i + 1
def dnN (A : Fin (n + 1) → ℕ) (i : Fin (n + 1)) := (nb n i).filter fun j => A j + 1 = A i

lemma card_up_dn (A : Fin (n + 1) → ℕ)
    (hA : ∀ i j : Fin (n + 1), i.val + 1 = j.val → A j = A i + 1 ∨ A j + 1 = A i)
    (i : Fin (n + 1)) : (upN n A i).card + (dnN n A i).card = (nb n i).card := by
  rw [upN, dnN, ← Finset.card_union_of_disjoint, ← Finset.filter_or, Finset.filter_true_of_mem]
  · intro j hj
    simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with h | h
    · rcases hA j i h with h' | h'
      · right; omega
      · left; omega
    · exact hA i j h
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega

lemma card_nb_zero (hn : 0 < n) : (nb n 0).card = 1 := by
  have : nb n 0 = {⟨1, by omega⟩} := by
    ext j
    rw [nb, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    change (_ ∧ (j.val + 1 = 0 ∨ 0 + 1 = j.val)) ↔ j.val = 1
    simp only [Finset.mem_univ, true_and]
    omega
  rw [this, Finset.card_singleton]

lemma card_nb_last (hn : 0 < n) : (nb n (Fin.last n)).card = 1 := by
  have : nb n (Fin.last n) = {⟨n - 1, by omega⟩} := by
    ext j
    have := j.isLt
    simp [nb, Fin.ext_iff]
    omega
  rw [this, Finset.card_singleton]

lemma card_nb_mid (i : Fin (n + 1)) (h0 : i ≠ 0) (h1 : i ≠ Fin.last n) : (nb n i).card = 2 := by
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
  have hin : i.val < n := by
    have := i.isLt
    have : i.val ≠ n := fun h => h1 (Fin.ext h)
    omega
  have : nb n i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext j
    simp [nb, Fin.ext_iff]
    omega
  rw [this, Finset.card_pair]
  simp only [ne_eq, Fin.mk.injEq]
  omega

/-- The discrete climbers: two mountains with steps of exactly one. -/
lemma climbers_discrete (A B : Fin (n + 1) → ℕ) (hn : 0 < n) (hT : 0 < T)
    (hA : ∀ i j : Fin (n + 1), i.val + 1 = j.val → A j = A i + 1 ∨ A j + 1 = A i)
    (hB : ∀ i j : Fin (n + 1), i.val + 1 = j.val → B j = B i + 1 ∨ B j + 1 = B i)
    (A0 : A 0 = 0) (B0 : B 0 = 0) (An : A (Fin.last n) = T) (Bn : B (Fin.last n) = T)
    (Ale : ∀ i, A i ≤ T) (Ble : ∀ i, B i ≤ T) :
    ∃ L : ℕ, 0 < L ∧ ∃ p q : ℕ → Fin (n + 1), p 0 = 0 ∧ q 0 = 0 ∧ p L = Fin.last n ∧
      q L = Fin.last n ∧ (∀ r ≤ L, A (p r) = B (q r)) ∧
      ∀ r < L, p (r + 1) ∈ nb n (p r) ∧ q (r + 1) ∈ nb n (q r) := by
  classical
  let V := {v : Fin (n + 1) × Fin (n + 1) // A v.1 = B v.2}
  let G : SimpleGraph V :=
    { Adj := fun v w => w.1.1 ∈ nb n v.1.1 ∧ w.1.2 ∈ nb n v.1.2
      symm := ⟨fun v w h => by
        simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun v h => by
        simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega⟩ }
  have deg : ∀ v : V, G.degree v
      = (upN n A v.1.1).card * (upN n B v.1.2).card
        + (dnN n A v.1.1).card * (dnN n B v.1.2).card := by
    intro v
    rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_union_of_disjoint,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    · refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨h1, h2⟩ := hw
        have hv := v.2
        have hw' := w.2
        have s1 : A w.1.1 = A v.1.1 + 1 ∨ A w.1.1 + 1 = A v.1.1 := by
          have h := h1
          simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rcases h with h | h
          · rcases hA _ _ h with h' | h'
            · right; omega
            · left; omega
          · exact hA _ _ h
        rcases s1 with s | s
        · apply Finset.mem_union_left
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.2 ⟨h1, s⟩, Finset.mem_filter.2 ⟨h2, by omega⟩⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.2 ⟨h1, s⟩, Finset.mem_filter.2 ⟨h2, by omega⟩⟩
      · intro a _ b _ h
        exact Subtype.ext h
      · intro b hb
        have hv := v.2
        have : b.1 ∈ nb n v.1.1 ∧ b.2 ∈ nb n v.1.2 ∧ A b.1 = B b.2 := by
          rcases Finset.mem_union.1 hb with h | h <;>
          · rw [Finset.mem_product] at h
            obtain ⟨h1, h2⟩ := h
            simp only [upN, dnN, Finset.mem_filter] at h1 h2
            exact ⟨h1.1, h2.1, by omega⟩
        refine ⟨⟨b, this.2.2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨this.1, this.2.1⟩
    · rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_product] at h1 h2
      have a := (Finset.mem_filter.1 h1.1).2
      have b := (Finset.mem_filter.1 h2.1).2
      omega
  have h00 : A 0 = B 0 := by rw [A0, B0]
  have hnn : A (Fin.last n) = B (Fin.last n) := by rw [An, Bn]
  let x : V := ⟨(0, 0), h00⟩
  let y : V := ⟨(Fin.last n, Fin.last n), hnn⟩
  have dn0 : ∀ (C : Fin (n + 1) → ℕ) i, C i = 0 → (dnN n C i).card = 0 := by
    intro C i h
    rw [Finset.card_eq_zero, dnN, Finset.filter_eq_empty_iff]
    intro j _; omega
  have upT : ∀ (C : Fin (n + 1) → ℕ) i, (∀ j, C j ≤ T) → C i = T → (upN n C i).card = 0 := by
    intro C i hC h
    rw [Finset.card_eq_zero, upN, Finset.filter_eq_empty_iff]
    intro j _; have := hC j; omega
  have hx : Odd (G.degree x) := by
    rw [deg]
    have a := card_up_dn n A hA 0
    have b := card_up_dn n B hB 0
    rw [card_nb_zero n hn] at a b
    have c := dn0 A 0 A0
    have d := dn0 B 0 B0
    change Odd ((upN n A 0).card * (upN n B 0).card + (dnN n A 0).card * (dnN n B 0).card)
    rw [c, d, show (upN n A 0).card = 1 by omega, show (upN n B 0).card = 1 by omega]
    decide
  have hev : ∀ v : V, v ≠ x → v ≠ y → Even (G.degree v) := by
    rintro ⟨⟨i, j⟩, hij⟩ h1 h2
    rw [deg]
    change Even ((upN n A i).card * (upN n B j).card + (dnN n A i).card * (dnN n B j).card)
    have a := card_up_dn n A hA i
    have b := card_up_dn n B hB j
    have hne : Fin.last n ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hij' : A i = B j := hij
    have midcase : ∀ (C : Fin (n + 1) → ℕ), C 0 = 0 → C (Fin.last n) = T → (∀ k, C k ≤ T) →
        ∀ k, k ≠ 0 → k ≠ Fin.last n →
        (upN n C k).card + (dnN n C k).card = (nb n k).card →
        (upN n C k).card + (dnN n C k).card = 2 := by
      intro C _ _ _ k k0 k1 h
      rw [h, card_nb_mid n k k0 k1]
    by_cases hi : i = 0 ∨ i = Fin.last n
    · by_cases hj : j = 0 ∨ j = Fin.last n
      · exfalso
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact h1 rfl
        · rw [A0, Bn] at hij'; omega
        · rw [An, B0] at hij'; omega
        · exact h2 rfl
      · rw [not_or] at hj
        have b2 := midcase B B0 Bn Ble j hj.1 hj.2 b
        rcases hi with rfl | rfl
        · rw [card_nb_zero n hn] at a
          have c := dn0 A 0 A0
          have d := dn0 B j (by omega)
          rw [c, zero_mul, add_zero, show (upN n A 0).card = 1 by omega, one_mul,
            show (upN n B j).card = 2 by omega]
          decide
        · rw [card_nb_last n hn] at a
          have c := upT A _ Ale An
          have d := upT B j Ble (by omega)
          rw [c, zero_mul, zero_add, show (dnN n A (Fin.last n)).card = 1 by omega, one_mul,
            show (dnN n B j).card = 2 by omega]
          decide
    · rw [not_or] at hi
      have a2 := midcase A A0 An Ale i hi.1 hi.2 a
      by_cases hj : j = 0 ∨ j = Fin.last n
      · rcases hj with rfl | rfl
        · rw [card_nb_zero n hn] at b
          have c := dn0 B 0 B0
          have d := dn0 A i (by omega)
          rw [c, mul_zero, add_zero, show (upN n B 0).card = 1 by omega, mul_one,
            show (upN n A i).card = 2 by omega]
          decide
        · rw [card_nb_last n hn] at b
          have c := upT B _ Ble Bn
          have d := upT A i Ale (by omega)
          rw [c, mul_zero, zero_add, show (dnN n B (Fin.last n)).card = 1 by omega, mul_one,
            show (dnN n A i).card = 2 by omega]
          decide
      · rw [not_or] at hj
        have b2 := midcase B B0 Bn Ble j hj.1 hj.2 b
        have : ∀ p q r s : ℕ, p + q = 2 → r + s = 2 → Even (p * r + q * s) := by
          intro p q r s h h'
          have hp : p ≤ 2 := by omega
          have hr : r ≤ 2 := by omega
          obtain rfl : q = 2 - p := by omega
          obtain rfl : s = 2 - r := by omega
          interval_cases p <;> interval_cases r <;> decide
        exact this _ _ _ _ a2 b2
  obtain ⟨w⟩ := reach_of_parity G x y hx hev
  have hxy : x ≠ y := by
    intro h
    have := congrArg (fun v : V => v.1.1.val) h
    simp [x, y] at this
    omega
  refine ⟨w.length, ?_, fun r => (w.getVert r).1.1, fun r => (w.getVert r).1.2, ?_, ?_, ?_, ?_,
    fun r _ => (w.getVert r).2, fun r hr => w.adj_getVert_succ hr⟩
  · exact Nat.pos_of_ne_zero (fun h => hxy (SimpleGraph.Walk.eq_of_length_eq_zero h))
  all_goals simp [x, y]

end Grid

/-- The piecewise linear way through the points `p 0, …, p L` at the times `r / L`. -/
noncomputable def interp (L : ℕ) (p : ℕ → ℝ) (τ : ℝ) : ℝ :=
  p 0 + ∑ i ∈ Finset.range L, (p (i + 1) - p i) * max 0 (min 1 (L * τ - i))

lemma continuous_interp (L : ℕ) (p : ℕ → ℝ) : Continuous (interp L p) := by
  unfold interp; fun_prop

lemma interp_eq (L : ℕ) (p : ℕ → ℝ) (τ : ℝ) (r : ℕ) (hr : r < L) (h1 : (r : ℝ) ≤ L * τ)
    (h2 : L * τ ≤ r + 1) : interp L p τ = p r + (p (r + 1) - p r) * (L * τ - r) := by
  unfold interp
  have hsplit : Finset.range L = Finset.range (r + 1) ∪ Finset.Ico (r + 1) L := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hr]
  rw [hsplit, Finset.sum_union (by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.sum_range_succ]
  have z : ∑ i ∈ Finset.Ico (r + 1) L, (p (i + 1) - p i) * max 0 (min 1 (L * τ - i)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have : ((r : ℝ) + 1) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), mul_zero]
  have o : ∑ i ∈ Finset.range r, (p (i + 1) - p i) * max 0 (min 1 (L * τ - i)) = p r - p 0 := by
    rw [← Finset.sum_range_sub p r]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : (i : ℝ) + 1 ≤ r := by exact_mod_cast Finset.mem_range.1 hi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  rw [z, o, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma exists_piece (L : ℕ) (hL : 0 < L) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ r < L, (r : ℝ) ≤ L * τ ∧ L * τ ≤ r + 1 := by
  have h0 : 0 ≤ (L : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ.1
  rcases lt_or_eq_of_le hτ.2 with h | h
  · refine ⟨⌊(L : ℝ) * τ⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    rw [Nat.floor_lt h0]
    exact mul_lt_of_lt_one_right (by exact_mod_cast hL) h
  · refine ⟨L - 1, by omega, ?_, ?_⟩ <;> rw [h, Nat.cast_sub (by omega : 1 ≤ L)] <;> simp

/-- A mountain with steps of exactly one that stays close to `f`. -/
lemma discretise (f : ℝ → ℝ) (hm : MapsTo f (Icc 0 1) (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ 1 / M → |f x - f y| < 1 / N) :
    ∃ A : Fin (2 * M + 1) → ℕ,
      (∀ i j : Fin (2 * M + 1), i.val + 1 = j.val → A j = A i + 1 ∨ A j + 1 = A i) ∧
      A 0 = 0 ∧ A (Fin.last (2 * M)) = 2 * N ∧ (∀ i, A i ≤ 2 * N) ∧
      ∀ i : Fin (2 * M + 1), |(A i : ℝ) / (2 * N) - f (i.val / (2 * M : ℕ))| ≤ 3 / N := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun i => ⌊(N : ℝ) * f (i / M)⌋₊ with ha
  have hpt : ∀ i ≤ M, ((i : ℝ) / M) ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hMr]; exact_mod_cast hi
  have hfa : ∀ i ≤ M, (a i : ℝ) ≤ N * f (i / M) ∧ N * f (i / M) < a i + 1 := by
    intro i hi
    have := (hm (hpt i hi)).1
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have haN : ∀ i ≤ M, a i ≤ N := by
    intro i hi
    have h := (hm (hpt i hi)).2
    have : (a i : ℝ) ≤ N := (hfa i hi).1.trans (mul_le_of_le_one_right hNr.le h)
    exact_mod_cast this
  have hstep : ∀ i < M, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1 := by
    intro i hi
    have hd := hf _ (hpt (i + 1) hi) _ (hpt i hi.le) (by
      rw [div_sub_div_same, Nat.cast_add_one, add_sub_cancel_left, abs_of_pos (by positivity)])
    rw [abs_lt] at hd
    have e : (N : ℝ) * (1 / N) = 1 := by field_simp
    have u1 := mul_lt_mul_of_pos_left hd.1 hNr
    have u2 := mul_lt_mul_of_pos_left hd.2 hNr
    rw [mul_neg, e, mul_sub] at u1
    rw [e, mul_sub] at u2
    have p := hfa i hi.le
    have q := hfa (i + 1) hi
    constructor
    · have : (a (i + 1) : ℝ) < a i + 2 := by linarith [p.2, q.1]
      have : a (i + 1) < a i + 2 := by exact_mod_cast this
      omega
    · have : (a i : ℝ) < a (i + 1) + 2 := by linarith [p.1, q.2]
      have : a i < a (i + 1) + 2 := by exact_mod_cast this
      omega
  set mid : ℕ → ℕ := fun i =>
    if a i < a (i + 1) then 2 * a i + 1 else if a (i + 1) < a i then 2 * a i - 1
    else if a i < N then 2 * a i + 1 else 2 * a i - 1 with hmid
  set W : ℕ → ℕ := fun k => if k % 2 = 0 then 2 * a (k / 2) else mid (k / 2) with hW
  have Weven : ∀ i, W (2 * i) = 2 * a i := by
    intro i; simp [hW]
  have Wodd : ∀ i, W (2 * i + 1) = mid i := by
    intro i
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [hW, h1, h2]
  have hmids : ∀ i < M, (mid i = 2 * a i + 1 ∨ mid i + 1 = 2 * a i) ∧
      (mid i = 2 * a (i + 1) + 1 ∨ mid i + 1 = 2 * a (i + 1)) ∧ mid i ≤ 2 * N := by
    intro i hi
    have s := hstep i hi
    have b1 := haN i hi.le
    have b2 := haN (i + 1) hi
    simp only [hmid]
    split_ifs <;> omega
  have a0 : a 0 = 0 := by simp [ha, h0]
  have aM : a M = N := by
    have : (M : ℝ) / M = 1 := div_self hMr.ne'
    simp [ha, this, h1]
  refine ⟨fun k => W k.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    rw [← hij]
    have hj := j.isLt
    rcases Nat.even_or_odd' i.val with ⟨m, hm' | hm'⟩
    · rw [hm', Weven, Wodd]
      have := (hmids m (by omega)).1
      omega
    · rw [hm', show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Weven, Wodd]
      have := (hmids m (by omega)).2.1
      omega
  · change W 0 = 0
    rw [show (0 : ℕ) = 2 * 0 by rfl, Weven, a0]
  · change W (2 * M) = 2 * N
    rw [Weven, aM]
  · intro k
    dsimp only
    have hk := k.isLt
    rcases Nat.even_or_odd' k.val with ⟨m, hm' | hm'⟩
    · rw [hm', Weven]
      have := haN m (by omega)
      omega
    · rw [hm', Wodd]
      exact (hmids m (by omega)).2.2
  · intro k
    dsimp only
    have hk := k.isLt
    have h3 : (3 : ℝ) / N = 1 / N + 2 / N := by ring
    have base : ∀ i ≤ M, |(a i : ℝ) / N - f (i / M)| ≤ 1 / N := by
      intro i hi
      have p := hfa i hi
      have : (a i : ℝ) / N - f (i / M) = ((a i : ℝ) - N * f (i / M)) / N := by
        field_simp
      rw [this, abs_div, abs_of_pos hNr]
      gcongr
      rw [abs_le]
      constructor <;> linarith [p.1, p.2]
    have cast2 : ∀ m : ℕ, ((2 * m : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) = m / M := by
      intro m
      push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]
    have half : ∀ m : ℕ, ((2 * m : ℕ) : ℝ) / (2 * N) = m / N := by
      intro m
      push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]
    rcases Nat.even_or_odd' k.val with ⟨m, hm' | hm'⟩
    · rw [hm', Weven, half, cast2]
      refine (base m (by omega)).trans ?_
      gcongr; norm_num
    · rw [hm', Wodd]
      have hmM : m < M := by omega
      have hy : (((2 * m + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 * M))]
        exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * M)
      have hd := hf _ hy _ (hpt m hmM.le) (by
        have e : (((2 * m + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) - (m : ℝ) / M = 1 / (2 * M) := by
          push_cast; field_simp; ring
        rw [e, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le hMr (by linarith))
      have hmd : |(mid m : ℝ) / (2 * N) - (a m : ℝ) / N| ≤ 1 / N := by
        have h := (hmids m hmM).1
        have e : (mid m : ℝ) / (2 * N) - (a m : ℝ) / N = ((mid m : ℝ) - 2 * a m) / (2 * N) := by
          field_simp
        have : |(mid m : ℝ) - 2 * a m| ≤ 1 := by
          rcases h with h | h
          · have : (mid m : ℝ) = 2 * a m + 1 := by exact_mod_cast h
            rw [this]; norm_num
          · have : (mid m : ℝ) + 1 = 2 * a m := by exact_mod_cast h
            rw [← this]; norm_num
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
        calc |(mid m : ℝ) - 2 * a m| / (2 * N) ≤ 1 / (2 * N) := by gcongr
          _ ≤ 1 / N := one_div_le_one_div_of_le hNr (by linarith)
      have b := base m hmM.le
      rw [h3, show (2 : ℝ) / N = 1 / N + 1 / N by ring]
      rw [abs_le] at b hmd ⊢
      have hd' := abs_le.1 hd.le
      constructor <;> linarith [b.1, b.2, hmd.1, hmd.2, hd'.1, hd'.2]

/-- nearly -/
theorem nearly (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfm : MapsTo f (Icc 0 1) (Icc 0 1)) (hgm : MapsTo g (Icc 0 1) (Icc 0 1))
    (f0 : f 0 = 0) (g0 : g 0 = 0) (f1 : f 1 = 1) (g1 : g 1 = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ s t : ℝ → ℝ, ContinuousOn s (Icc 0 1) ∧ ContinuousOn t (Icc 0 1) ∧
      MapsTo s (Icc 0 1) (Icc 0 1) ∧ MapsTo t (Icc 0 1) (Icc 0 1) ∧
      s 0 = 0 ∧ t 0 = 0 ∧ s 1 = 1 ∧ t 1 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, |f (s τ) - g (t τ)| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (9 / ε)
  have hNr : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hNr
  have huc : ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) → ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ → |h x - h y| < 1 / N := by
    intro h hh
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hh) (1 / N) (by positivity)
    exact ⟨δ, hδ, fun x hx y hy hxy => H x hx y hy hxy⟩
  obtain ⟨δ1, hδ1, H1⟩ := huc f hf
  obtain ⟨δ2, hδ2, H2⟩ := huc g hg
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / min δ1 δ2)
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have hMr : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMn : 0 < M := by exact_mod_cast hMr
  have hMδ : 1 / (M : ℝ) < min δ1 δ2 := by
    rw [div_lt_iff₀ hMr]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  obtain ⟨A, hA, A0, An, Ale, Ac⟩ := discretise f hfm f0 f1 M N hMn hNn (fun x hx y hy h =>
    H1 x hx y hy (lt_of_le_of_lt h (lt_of_lt_of_le hMδ (min_le_left _ _))))
  obtain ⟨B, hB, B0, Bn, Ble, Bc⟩ := discretise g hgm g0 g1 M N hMn hNn (fun x hx y hy h =>
    H2 x hx y hy (lt_of_le_of_lt h (lt_of_lt_of_le hMδ (min_le_right _ _))))
  obtain ⟨L, hL, p, q, p0, q0, pL, qL, heq, hadj⟩ := climbers_discrete (2 * M) (2 * N) A B
    (by omega) (by omega) hA hB A0 B0 An Bn Ale Ble
  set D : ℝ := ((2 * M : ℕ) : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact_mod_cast (by omega : 0 < 2 * M)
  have hD1 : 1 / D ≤ 1 / (M : ℝ) := by
    refine one_div_le_one_div_of_le hMr ?_
    rw [hD]; exact_mod_cast (by omega : M ≤ 2 * M)
  have hpt : ∀ i : Fin (2 * M + 1), ((i.val : ℝ) / D) ∈ Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hDpos, hD]
    exact_mod_cast (by omega : i.val ≤ 2 * M)
  -- properties of the interpolated way
  have way : ∀ w : ℕ → Fin (2 * M + 1), w 0 = 0 → w L = Fin.last (2 * M) →
      (∀ r < L, w (r + 1) ∈ nb (2 * M) (w r)) →
      let s := interp L (fun r => (w r).val / D)
      s 0 = 0 ∧ s 1 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ r < L, (r : ℝ) ≤ L * τ → L * τ ≤ r + 1 →
        s τ ∈ Icc (0 : ℝ) 1 ∧ |s τ - (w r).val / D| ≤ 1 / D := by
    intro w w0 wL wadj s
    have main : ∀ τ : ℝ, ∀ r < L, (r : ℝ) ≤ L * τ → L * τ ≤ r + 1 →
        s τ ∈ Icc (0 : ℝ) 1 ∧ |s τ - (w r).val / D| ≤ 1 / D := by
      intro τ r hr h1 h2
      have e : s τ = (w r).val / D + ((w (r + 1)).val / D - (w r).val / D) * (L * τ - r) :=
        interp_eq L _ τ r hr h1 h2
      set θ := (L : ℝ) * τ - r with hθ
      have θ0 : 0 ≤ θ := by linarith
      have θ1 : θ ≤ 1 := by linarith
      constructor
      · have x := hpt (w r)
        have y := hpt (w (r + 1))
        rw [e]
        constructor
        · nlinarith [x.1, y.1, mul_nonneg y.1 θ0, mul_nonneg x.1 (sub_nonneg.2 θ1)]
        · nlinarith [x.2, y.2, mul_le_mul_of_nonneg_right y.2 θ0,
            mul_le_mul_of_nonneg_right x.2 (sub_nonneg.2 θ1)]
      · have hd : |((w (r + 1)).val / D - (w r).val / D : ℝ)| ≤ 1 / D := by
          rw [div_sub_div_same, abs_div, abs_of_pos hDpos]
          gcongr
          have := wadj r hr
          simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rw [abs_le]
          rcases this with h | h
          · have : ((w (r + 1)).val : ℝ) + 1 = (w r).val := by exact_mod_cast h
            constructor <;> linarith
          · have : ((w r).val : ℝ) + 1 = (w (r + 1)).val := by exact_mod_cast h
            constructor <;> linarith
        rw [e, add_sub_cancel_left, abs_mul, abs_of_nonneg θ0]
        exact (mul_le_of_le_one_right (abs_nonneg _) θ1).trans hd
    refine ⟨?_, ?_, fun τ _ r hr h1 h2 => main τ r hr h1 h2⟩
    · have := interp_eq L (fun r => ((w r).val : ℝ) / D) 0 0 hL (by simp) (by simp)
      simpa [s, w0] using this
    · have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have := interp_eq L (fun r => ((w r).val : ℝ) / D) 1 (L - 1) (by omega)
        (by rw [hL1]; linarith) (by rw [hL1]; linarith)
      rw [show L - 1 + 1 = L by omega, hL1] at this
      have h2 : ((w L).val : ℝ) / D = 1 := by
        rw [wL, Fin.val_last, ← hD, div_self hDpos.ne']
      change interp L _ 1 = 1
      rw [this, h2]; ring
  obtain ⟨s0, s1, sm⟩ := way p p0 pL (fun r hr => (hadj r hr).1)
  obtain ⟨t0, t1, tm⟩ := way q q0 qL (fun r hr => (hadj r hr).2)
  refine ⟨_, _, (continuous_interp _ _).continuousOn, (continuous_interp _ _).continuousOn,
    ?_, ?_, s0, t0, s1, t1, ?_⟩
  · intro τ hτ
    obtain ⟨r, hr, h1, h2⟩ := exists_piece L hL τ hτ
    exact (sm τ hτ r hr h1 h2).1
  · intro τ hτ
    obtain ⟨r, hr, h1, h2⟩ := exists_piece L hL τ hτ
    exact (tm τ hτ r hr h1 h2).1
  · intro τ hτ
    obtain ⟨r, hr, h1, h2⟩ := exists_piece L hL τ hτ
    obtain ⟨ms, ds⟩ := sm τ hτ r hr h1 h2
    obtain ⟨mt, dt⟩ := tm τ hτ r hr h1 h2
    have u1 := H1 _ ms _ (hpt (p r)) (lt_of_le_of_lt (ds.trans hD1)
      (lt_of_lt_of_le hMδ (min_le_left _ _)))
    have u2 := H2 _ mt _ (hpt (q r)) (lt_of_le_of_lt (dt.trans hD1)
      (lt_of_lt_of_le hMδ (min_le_right _ _)))
    have v1 := Ac (p r)
    have v2 := Bc (q r)
    rw [← heq r hr.le] at v2
    rw [abs_lt] at u1 u2
    rw [abs_le] at v1 v2
    have fin : 8 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNr]
      rw [div_lt_iff₀ hε] at hN
      linarith
    have e8 : 8 / (N : ℝ) = 1 / N + 3 / N + (3 / N + 1 / N) := by ring
    rw [abs_lt]
    constructor <;>
      linarith [u1.1, u1.2, u2.1, u2.2, v1.1, v1.2, v2.1, v2.2]

end Arche.Lessons.Claims.Cont2
