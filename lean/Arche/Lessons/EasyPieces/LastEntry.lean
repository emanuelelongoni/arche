import Mathlib

/-! Certificate of `dev.ana.duality.separation.last-entry/which-case`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open scoped ZeroAtInfty Topology
open Filter

namespace Arche.Lessons.EasyPieces.LastEntry

abbrev E := C₀(ℕ, ℝ)

noncomputable def w (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n

lemma w_pos (n : ℕ) : 0 < w n := by
  unfold w
  positivity

lemma summable_w : Summable w := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
    exact summable_geometric_of_norm_lt_one (by norm_num)
  change Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
  exact hgeom.mul_left (1 / 2 : ℝ)

lemma tsum_w : ∑' n, w n = 1 := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
    exact summable_geometric_of_norm_lt_one (by norm_num)
  calc
    (∑' n, w n) = ∑' n, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := rfl
    _ = (1 / 2 : ℝ) * ∑' n, (1 / 2 : ℝ) ^ n := hgeom.tsum_mul_left _
    _ = 1 := by rw [tsum_geometric_two]; norm_num

lemma point_norm_le (x : E) (n : ℕ) : |x n| ≤ ‖x‖ := by
  have h := BoundedContinuousFunction.norm_coe_le_norm x.toBCF n
  simpa [Real.norm_eq_abs] using h

lemma summable_weighted (x : E) : Summable (fun n => w n * x n) := by
  refine Summable.of_norm_bounded (summable_w.mul_right ‖x‖) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (w_pos n))]
  exact mul_le_mul_of_nonneg_left (point_norm_le x n) (le_of_lt (w_pos n))

noncomputable def Ffun (x : E) : ℝ := ∑' n, w n * x n

noncomputable def Flin : E →ₗ[ℝ] ℝ where
  toFun := Ffun
  map_add' := by
    intro x y
    unfold Ffun
    have hx := summable_weighted x
    have hy := summable_weighted y
    calc
      (∑' n, w n * (x + y) n) = ∑' n, (w n * x n + w n * y n) := by
        congr 1
        ext n
        simp [mul_add]
      _ = (∑' n, w n * x n) + ∑' n, w n * y n := Summable.tsum_add hx hy
  map_smul' := by
    intro r x
    unfold Ffun
    have hx := summable_weighted x
    calc
      (∑' n, w n * (r • x) n) = ∑' n, r * (w n * x n) := by
        congr 1
        ext n
        simp [mul_left_comm]
      _ = r * ∑' n, w n * x n := hx.tsum_mul_left r

lemma norm_Ffun_le (x : E) : ‖Ffun x‖ ≤ ‖x‖ := by
  have hhas : HasSum (fun n => w n * ‖x‖) ‖x‖ := by
    have h := summable_w.hasSum
    have h1 : (∑' n, w n) = 1 := tsum_w
    rw [h1] at h
    simpa using h.mul_right ‖x‖
  refine tsum_of_norm_bounded hhas ?_
  intro n
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (w_pos n))]
  exact mul_le_mul_of_nonneg_left (point_norm_le x n) (le_of_lt (w_pos n))

noncomputable def F : E →L[ℝ] ℝ :=
  Flin.mkContinuous 1 (by
    intro x
    change ‖Ffun x‖ ≤ 1 * ‖x‖
    simpa using norm_Ffun_le x)

lemma F_apply (x : E) : F x = ∑' n, w n * x n := rfl

lemma F_abs_le (x : E) : |F x| ≤ ‖x‖ := by
  change |Ffun x| ≤ ‖x‖
  simpa [Real.norm_eq_abs] using norm_Ffun_le x

noncomputable def finiteSeq (f : ℕ → ℝ) (hfin : {n : ℕ | f n ≠ 0}.Finite) : E where
  toContinuousMap :=
    { toFun := f
      continuous_toFun := continuous_of_discreteTopology }
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite]
    exact tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.mpr (by simpa using hfin))

noncomputable def u (N : ℕ) : E :=
  finiteSeq (fun n => if n < N then (1 : ℝ) else 0) (by
    have hsub : {n : ℕ | (if n < N then (1 : ℝ) else 0) ≠ 0} ⊆ (Finset.range N : Set ℕ) := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      by_contra h
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
      simp [h] at hn
    exact (Finset.finite_toSet (Finset.range N)).subset hsub)

@[simp] lemma u_apply (N n : ℕ) : u N n = if n < N then (1 : ℝ) else 0 := rfl

noncomputable def b (t : ℝ) : E :=
  finiteSeq (fun n => if n = 0 then (2 + t : ℝ) else if n = 1 then (-2 * t : ℝ) else 0) (by
    have hsub : {n : ℕ | (if n = 0 then (2 + t : ℝ) else if n = 1 then (-2 * t : ℝ) else 0) ≠ 0}
        ⊆ ({0, 1} : Set ℕ) := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      by_cases h0 : n = 0
      · simp [h0]
      · by_cases h1 : n = 1
        · simp [h1]
        · simp [h0, h1] at hn
    exact (Set.toFinite ({0, 1} : Set ℕ)).subset hsub)

@[simp] lemma b_apply (t : ℝ) (n : ℕ) :
    b t n = if n = 0 then (2 + t : ℝ) else if n = 1 then (-2 * t : ℝ) else 0 := rfl

@[simp] lemma b_apply_0 (t : ℝ) : b t 0 = 2 + t := rfl
@[simp] lemma b_apply_1 (t : ℝ) : b t 1 = -2 * t := rfl

noncomputable def Bset : Set E := {x | F x = 1}
noncomputable def Aset : Set E := Metric.closedBall 0 1
noncomputable def Aball : Set E := Metric.ball 0 1

lemma sum_w_range (N : ℕ) :
    ∑ n ∈ Finset.range N, w n = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp [w]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold w
      rw [pow_succ']
      ring

lemma F_u (N : ℕ) : F (u N) = ∑ n ∈ Finset.range N, w n := by
  rw [F_apply, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl ?_
    intro n hn
    have hnlt : n < N := Finset.mem_range.mp hn
    simp [u_apply, hnlt]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [u_apply, hn]

lemma F_u_eq (N : ℕ) : F (u N) = 1 - (1 / 2 : ℝ) ^ N := by
  rw [F_u, sum_w_range]

lemma tendsto_F_u : Tendsto (fun N => F (u N)) atTop (𝓝 1) := by
  have hp : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have ht : Tendsto (fun N : ℕ => 1 - (1 / 2 : ℝ) ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hp
  simpa [F_u_eq] using ht

lemma norm_u_le (N : ℕ) : ‖u N‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  rw [BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)]
  intro n
  rw [Real.norm_eq_abs]
  by_cases h : n < N <;> simp [u_apply, h]

lemma norm_u (N : ℕ) (hN : 0 < N) : ‖u N‖ = 1 := by
  refine le_antisymm (norm_u_le N) ?_
  have h0 := point_norm_le (u N) 0
  have hu0 : u N 0 = 1 := by simp [u_apply, hN]
  rw [hu0, abs_one] at h0
  exact h0

lemma u_mem_Aset (N : ℕ) : u N ∈ Aset := by
  simpa [Aset, Metric.mem_closedBall] using norm_u_le N

lemma F_lt_one {x : E} (hx : ‖x‖ ≤ 1) : F x < 1 := by
  have hxabs : ∀ n, |x n| ≤ 1 := fun n => (point_norm_le x n).trans hx
  have hxle : ∀ n, x n ≤ 1 := fun n => (le_abs_self (x n)).trans (hxabs n)
  have hev : ∀ᶠ n in cofinite, x n < (1 : ℝ) := by
    have ht : Tendsto x cofinite (𝓝 0) := by
      have h0 := x.zero_at_infty'
      rw [Filter.cocompact_eq_cofinite] at h0
      exact h0
    exact ht (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_cofinite] at hev
  have hex : ∃ n0, x n0 < 1 := by
    by_contra h
    push Not at h
    have hsub : (Set.univ : Set ℕ) ⊆ {n : ℕ | ¬ x n < 1} := by
      intro n _
      exact not_lt.mpr (h n)
    have huf : (Set.univ : Set ℕ).Finite := hev.subset hsub
    exact (Set.infinite_univ (α := ℕ)) huf
  obtain ⟨n0, hn0⟩ := hex
  let d : ℕ → ℝ := fun n => w n * (1 - x n)
  have hd_summ : Summable d := by
    have hsub : Summable (fun n => w n - w n * x n) :=
      summable_w.sub (summable_weighted x)
    have heq : (fun n => w n - w n * x n) = d := by
      funext n
      simp [d, mul_sub]
    rwa [heq] at hsub
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n =>
    mul_nonneg (le_of_lt (w_pos n)) (sub_nonneg.mpr (hxle n))
  have hd_pos_at : 0 < d n0 := mul_pos (w_pos n0) (sub_pos.mpr hn0)
  have hsum_pos : 0 < ∑' n, d n := by
    have hlt := Summable.tsum_lt_tsum_of_nonneg (f := fun _ : ℕ => (0 : ℝ)) (g := d)
      (by intro n; norm_num) (by intro n; exact hd_nonneg n) (by simpa using hd_pos_at) hd_summ
    have hzero : (∑' n : ℕ, (0 : ℝ)) = 0 := hasSum_zero.tsum_eq
    rwa [hzero] at hlt
  have hsum_eq : (∑' n, d n) = 1 - F x := by
    have hts := Summable.tsum_sub summable_w (summable_weighted x)
    calc
      (∑' n, d n) = ∑' n, (w n - w n * x n) := by
        congr 1
        ext n
        simp [d, mul_sub]
      _ = (∑' n, w n) - (∑' n, w n * x n) := hts
      _ = 1 - F x := by rw [tsum_w, F_apply]
  linarith

lemma F_lt_one_on_Aset {x : E} (hx : x ∈ Aset) : F x < 1 := by
  apply F_lt_one
  simpa [Aset, Metric.mem_closedBall] using hx

lemma F_no_max_on_Aset :
    ¬ ∃ x ∈ Aset, ∀ y ∈ Aset, F y ≤ F x := by
  rintro ⟨x, hx, hmax⟩
  have hxlt := F_lt_one_on_Aset hx
  have hle : (1 : ℝ) ≤ F x :=
    le_of_tendsto tendsto_F_u
      (Filter.Eventually.of_forall fun N => hmax (u N) (u_mem_Aset N))
  linarith

lemma B_mem_iff (x : E) : x ∈ Bset ↔ F x = 1 := Iff.rfl

lemma disjoint_Aset_Bset : Aset ∩ Bset = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hlt := F_lt_one_on_Aset h.1
  have heq : F x = 1 := h.2
  linarith

lemma disjoint_Aball_Bset : Aball ∩ Bset = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hnorm : ‖x‖ < 1 := by
    simpa [Aball, Metric.mem_ball] using h.1
  have hlt := F_lt_one (le_of_lt hnorm)
  have heq : F x = 1 := h.2
  linarith

lemma not_compact_Aset : ¬ IsCompact Aset := by
  intro hAcomp
  have himg : IsCompact (F '' Aset) := hAcomp.image F.continuous
  have hclosed : IsClosed (F '' Aset) := himg.isClosed
  have hmem : (1 : ℝ) ∈ closure (F '' Aset) := by
    refine mem_closure_of_tendsto tendsto_F_u ?_
    exact Filter.Eventually.of_forall fun N => ⟨u N, u_mem_Aset N, rfl⟩
  rw [hclosed.closure_eq] at hmem
  obtain ⟨x, hx, hFx⟩ := hmem
  have hlt := F_lt_one_on_Aset hx
  linarith

lemma F_b (t : ℝ) : F (b t) = 1 := by
  rw [F_apply, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [w, b_apply]
    ring
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [b_apply, h0, h1]

lemma b_mem_Bset (t : ℝ) : b t ∈ Bset := by
  simp [Bset, F_b]

lemma not_bounded_Bset : ¬ Bornology.IsBounded Bset := by
  intro hbdd
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hb0mem : b 0 ∈ Bset := b_mem_Bset 0
  have hr2 : 2 ≤ r := by
    have hmem := hr hb0mem
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    have hp := point_norm_le (b 0) 0
    have hb00 : b 0 0 = 2 := by simp
    rw [hb00, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
    linarith
  have hbrmem : b r ∈ Bset := b_mem_Bset r
  have hmemr := hr hbrmem
  simp only [Metric.mem_closedBall, dist_zero_right] at hmemr
  have hp := point_norm_le (b r) 0
  have hbr0 : b r 0 = 2 + r := by simp
  rw [hbr0, abs_of_nonneg (by linarith)] at hp
  linarith

lemma not_compact_Bset : ¬ IsCompact Bset := by
  intro hcomp
  exact not_bounded_Bset hcomp.isBounded

noncomputable def R (N : ℕ) : ℝ := 1 / (1 - (1 / 2 : ℝ) ^ (N + 1))

noncomputable def v (N : ℕ) : E := R N • u (N + 1)

lemma F_v (N : ℕ) : F (v N) = 1 := by
  rw [v, map_smul, F_u_eq]
  unfold R
  rw [smul_eq_mul]
  have hp_lt : (1 / 2 : ℝ) ^ (N + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have hne : (1 : ℝ) - (1 / 2 : ℝ) ^ (N + 1) ≠ 0 := by linarith
  field_simp [hne]

lemma v_mem_Bset (N : ℕ) : v N ∈ Bset := by
  simp [Bset, F_v]

lemma tendsto_R : Tendsto R atTop (𝓝 1) := by
  have hp0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hp : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hp0
  have hden : Tendsto (fun N : ℕ => (1 : ℝ) - (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hp
  have hinv := hden.inv₀ (a := (1 : ℝ)) (by norm_num)
  have hRfun : (fun N : ℕ => R N) =
      (fun N : ℕ => (1 - (1 / 2 : ℝ) ^ (N + 1))⁻¹) := by
    funext N
    unfold R
    rw [one_div]
  change Tendsto (fun N : ℕ => R N) atTop (𝓝 1)
  rw [hRfun]
  simpa using hinv

lemma tendsto_norm_v_sub :
    Tendsto (fun N : ℕ => ‖v N - u (N + 1)‖) atTop (𝓝 0) := by
  have hRsub : Tendsto (fun N : ℕ => R N - 1) atTop (𝓝 0) := by
    simpa using tendsto_R.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have habs : Tendsto (fun N : ℕ => |R N - 1|) atTop (𝓝 0) := by
    simpa using hRsub.abs
  have heq : (fun N : ℕ => ‖v N - u (N + 1)‖) = (fun N : ℕ => |R N - 1|) := by
    funext N
    have hsub : v N - u (N + 1) = (R N - 1) • u (N + 1) := by
      rw [v]
      have h := (sub_smul (R N) (1 : ℝ) (u (N + 1))).symm
      simpa only [one_smul] using h
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_u (N + 1) (Nat.succ_pos N), mul_one]
  rwa [heq]

def IsWall (ℓ : E →L[ℝ] ℝ) (c : ℝ) : Prop :=
  (∀ a ∈ Aset, ℓ a ≤ c) ∧ (∀ b ∈ Bset, c ≤ ℓ b)

def HasGapWall : Prop :=
  ∃ ℓ : E →L[ℝ] ℝ, ∃ c₁ c₂ : ℝ,
    c₁ < c₂ ∧ (∀ a ∈ Aset, ℓ a ≤ c₁) ∧ (∀ b ∈ Bset, c₂ ≤ ℓ b)

lemma no_gap : ¬ HasGapWall := by
  rintro ⟨ℓ, c₁, c₂, hc, hA, hB⟩
  let δ : ℝ := c₂ - c₁
  have hδpos : 0 < δ := sub_pos.mpr hc
  have hbound : ∀ N : ℕ, δ ≤ ‖ℓ‖ * ‖v N - u (N + 1)‖ := by
    intro N
    have hb := hB (v N) (v_mem_Bset N)
    have ha := hA (u (N + 1)) (u_mem_Aset (N + 1))
    have hdiff : δ ≤ ℓ (v N) - ℓ (u (N + 1)) := by
      dsimp [δ]
      linarith
    calc
      δ ≤ ℓ (v N) - ℓ (u (N + 1)) := hdiff
      _ = ℓ (v N - u (N + 1)) := (map_sub ℓ _ _).symm
      _ ≤ |ℓ (v N - u (N + 1))| := le_abs_self _
      _ = ‖ℓ (v N - u (N + 1))‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖ℓ‖ * ‖v N - u (N + 1)‖ := ℓ.le_opNorm (v N - u (N + 1))
  have hseq0 : Tendsto (fun N : ℕ => ‖ℓ‖ * ‖v N - u (N + 1)‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖ℓ‖)).mul tendsto_norm_v_sub
    simpa using h
  have hle0 : δ ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := δ)) hseq0
      (Filter.Eventually.of_forall hbound)
  linarith

lemma convex_Bset : Convex ℝ Bset := by
  intro x hx y hy a b ha hb hab
  simp only [Bset, Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy]
  simpa using hab

lemma open_convex_ball : IsOpen Aball ∧ Convex ℝ Aball := by
  constructor
  · simp [Aball, Metric.isOpen_ball]
  · simp [Aball, convex_ball]

lemma open_ball_wall :
    ∃ ℓ : E →L[ℝ] ℝ, ∃ c : ℝ,
      (∀ a ∈ Aball, ℓ a < c) ∧
      (∀ b ∈ Bset, c ≤ ℓ b) ∧
      (∀ a ∈ Aset, ℓ a ≤ c) := by
  refine ⟨F, 1, ?_, ?_, ?_⟩
  · intro a ha
    have hnorm : ‖a‖ < 1 := by
      simpa [Aball, Metric.mem_ball] using ha
    exact F_lt_one (le_of_lt hnorm)
  · intro b hb
    have hb' : F b = 1 := hb
    linarith
  · intro a ha
    exact le_of_lt (F_lt_one_on_Aset ha)

lemma wall_exists : ∃ ℓ : E →L[ℝ] ℝ, ∃ c : ℝ, IsWall ℓ c := by
  refine ⟨F, 1, ?_, ?_⟩
  · intro a ha
    exact le_of_lt (F_lt_one_on_Aset ha)
  · intro b hb
    have hb' : F b = 1 := hb
    linarith

theorem main :
    (∀ x : E, |F x| ≤ ‖x‖) ∧
    (∀ N : ℕ, F (u N) = 1 - (1 / 2 : ℝ) ^ N) ∧
    Tendsto (fun N : ℕ => F (u N)) atTop (𝓝 1) ∧
    (∀ x ∈ Aset, F x < 1) ∧
    (¬ ∃ x ∈ Aset, ∀ y ∈ Aset, F y ≤ F x) ∧
    (∀ x ∈ Bset, F x = 1) ∧
    Aset ∩ Bset = ∅ ∧
    Aball ∩ Bset = ∅ ∧
    IsOpen Aball ∧ Convex ℝ Aball ∧ Convex ℝ Bset ∧
    (¬ IsCompact Aset) ∧
    (∀ t : ℝ, b t ∈ Bset) ∧
    (¬ Bornology.IsBounded Bset) ∧
    (¬ IsCompact Bset) ∧
    (∀ N : ℕ, v N ∈ Bset) ∧
    Tendsto (fun N : ℕ => ‖v N - u (N + 1)‖) atTop (𝓝 0) ∧
    (∃ ℓ : E →L[ℝ] ℝ, ∃ c : ℝ,
      (∀ a ∈ Aball, ℓ a < c) ∧
      (∀ b ∈ Bset, c ≤ ℓ b) ∧
      (∀ a ∈ Aset, ℓ a ≤ c)) ∧
    (∃ ℓ : E →L[ℝ] ℝ, ∃ c : ℝ, IsWall ℓ c) ∧
    ¬ HasGapWall := by
  refine ⟨F_abs_le, F_u_eq, tendsto_F_u, ?_, F_no_max_on_Aset, ?_,
    disjoint_Aset_Bset, disjoint_Aball_Bset, open_convex_ball.1, open_convex_ball.2,
    convex_Bset, not_compact_Aset, b_mem_Bset, not_bounded_Bset, not_compact_Bset,
    v_mem_Bset, tendsto_norm_v_sub, open_ball_wall, wall_exists, no_gap⟩
  · intro x hx
    exact F_lt_one_on_Aset hx
  · intro x hx
    exact hx

end Arche.Lessons.EasyPieces.LastEntry
