import Mathlib

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Weierstrass
variable (L : PeriodPair)

open Finset ZLattice Module

-- Specialize the box argument of Mathlib.Algebra.Module.ZLattice.Summable
-- (Andrew Yang, 2025, Apache 2.0) with the exact planar shell cardinality.
set_option maxHeartbeats 600000 in
lemma shells : Summable (fun l : L.lattice => ‖l‖ ^ (-3 : ℝ)) := by
  classical
  let b := L.latticeBasis
  let δ := normBound b
  have hd : 0 < δ := normBound_pos b
  let s (n : ℕ) := Fintype.piFinset fun _ : Fin 2 => Icc (-n : ℤ) n
  have hs {i j : ℕ} (h : i ≤ j) : s i ⊆ s j := by grind
  have cardBox (k : ℕ) : #(s k) = (2*k+1)^2 := by
    simp only [s, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    congr 1
    omega
  have shellCard (k : ℕ) : #(s (k+1) \ s k) = 8*(k+1) := by
    rw [card_sdiff_of_subset (hs (by omega)), cardBox, cardBox,
      Nat.sub_eq_iff_eq_add (by gcongr; omega)]
    ring
  refine summable_of_sum_le (fun _ => by positivity)
    (c := 8 * δ ^ (-3 : ℝ) * ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)) ?_
  intro u
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] L.lattice :=
    (b.repr ≪≫ₗ Finsupp.linearEquivFunOnFinite _ _ _).symm
  obtain ⟨u, rfl⟩ : ∃ v : Finset _, u = v.image e.toEmbedding :=
    ⟨u.image e.symm.toEmbedding, Finset.coe_injective (by simpa using (e.image_symm_image _).symm)⟩
  rw [sum_image (e.toEmbedding.injective.injOn)]
  obtain ⟨n, hn⟩ : ∃ n, u ⊆ s n := by
    obtain ⟨r, hr, hr'⟩ := u.finite_toSet.isCompact.isBounded.subset_closedBall_lt 0 0
    refine ⟨⌊r⌋.toNat, fun x hx => ?_⟩
    have hr'' : ⌊r⌋ ⊔ 0 = ⌊r⌋ := by rw [sup_eq_left]; positivity
    have := hr' hx
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le,
      Int.norm_eq_abs, ← Int.cast_abs, ← Int.le_floor] at this
    simpa only [s, Int.ofNat_toNat, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le, hr'']
  refine (sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)).trans ?_
  have hs0 : s 0 = {0} := by ext; simp [s, funext_iff]
  change ∑ x ∈ s n, ‖e x‖ ^ (-3 : ℝ) ≤ _
  rw [sum_eq_sum_range_sdiff _ @hs]
  simp only [hs0, sum_singleton, map_zero, norm_zero,
    Real.zero_rpow (by norm_num : (-3 : ℝ) ≠ 0), zero_add]
  calc
    _ ≤ ∑ k ∈ range n, ∑ _v ∈ (s (k+1) \ s k), ((k+1 : ℝ)*δ)^(-3 : ℝ) := by
      refine sum_le_sum fun k _ => sum_le_sum fun v hv => ?_
      rw [← Nat.cast_succ (R := ℝ) k]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      obtain ⟨j,hj⟩ : ∃ i, v i ∉ Icc (-k : ℤ) k := by simpa only [s, Fintype.mem_piFinset, not_forall] using (mem_sdiff.mp hv).2
      rw [mul_comm]
      apply le_norm_of_le_abs_repr b _ _ j
      suffices ↑k + 1 ≤ |v j| by simpa [e] using this
      by_contra! hsmall
      rw [Int.lt_add_one_iff, abs_le, ← Finset.mem_Icc] at hsmall
      exact hj hsmall
    _ = 8 * δ ^ (-3 : ℝ) * ∑ k ∈ range n, (↑(k+1) : ℝ)^(-2 : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_const, nsmul_eq_mul, shellCard]
      push_cast
      rw [Real.mul_rpow (by positivity) hd.le]
      norm_num [Real.rpow_neg (by positivity : 0 ≤ (k : ℝ)+1)]
      field_simp
    _ ≤ _ := by
      gcongr
      have h := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).sum_le_tsum
        (range (n+1)) (fun _ _ => by positivity)
      simpa [sum_range_succ', Real.zero_rpow] using h

-- The rank-two lattice summability estimate and the 10R majorant.
lemma convergence :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) =>
      1 / (z - l) ^ 2 - 1 / l ^ 2) ℘[L] := by
  have cube : Summable (fun l : L.lattice => ‖l‖ ^ (-3 : ℝ)) :=
    shells L
  refine L.hasSumLocallyUniformly_aux _ (fun r l => 10 * r * ‖l‖ ^ (-3 : ℝ))
    (fun _ _ => cube.mul_left _) ?_
  intro r hr
  filter_upwards [eventually_ge_atTop (2 * r)] with R hR
  intro z hz l hl
  exact PeriodPair.weierstrassP_bound r hr z hz l (hl.symm ▸ hR)

set_option maxHeartbeats 800000 in
lemma finiteRegular (s : Finset L.lattice) :
    DifferentiableOn ℂ (fun z : ℂ => ∑ l ∈ s, (1 / (z-l)^2 - 1 / l^2)) L.latticeᶜ := by
  refine .fun_sum fun i _ => .sub (.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
  intro x hx
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hx (h.symm ▸ i.property : x ∈ L.lattice)))

lemma regular : DifferentiableOn ℂ ℘[L] L.latticeᶜ :=
  (convergence L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall (finiteRegular L)) L.isClosed_lattice.isOpen_compl

lemma doublePole (l : L.lattice) : meromorphicOrderAt ℘[L] l = -2 := by
  let a : ℂ → ℂ := fun z => L.weierstrassPExcept l z - 1 / (l : ℂ)^2
  have ha : AnalyticAt ℂ a l := (L.analyticAt_weierstrassPExcept l).sub analyticAt_const
  have splitPole : ℘[L] = fun z => a z + 1 / (z - l)^2 := by
    funext z
    rw [← L.weierstrassPExcept_add l]
    unfold a
    ring
  have hm : MeromorphicAt ℘[L] l := by
    rw [splitPole]
    have := ha.meromorphicAt
    fun_prop
  rw [show (-2 : WithTop ℤ) = ↑(-2 : ℤ) by simp, meromorphicOrderAt_eq_int_iff hm]
  refine ⟨fun z => (z - (l : ℂ))^2 * a z + 1, by fun_prop, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ↑l)
  have hn := sub_ne_zero.mpr hz
  rw [splitPole]
  simp only [zpow_neg, zpow_ofNat, smul_eq_mul]
  field_simp

lemma symmetry (z : ℂ) : ℘[L] (-z) = ℘[L] z := by
  unfold weierstrassP
  rw [← (Equiv.neg L.lattice).tsum_eq]
  congr with l
  simp only [Equiv.neg_apply, Submodule.coe_neg]
  ring

-- Pass from finite derivatives to the locally uniform limit.
set_option maxHeartbeats 800000 in
lemma derivative (z : ℂ) (hz : z ∉ L.lattice) : deriv ℘[L] z = ℘'[L] z := by
  have limit := (convergence L).tendstoLocallyUniformlyOn.deriv
    (.of_forall (finiteRegular L)) L.isClosed_lattice.isOpen_compl
  refine tendsto_nhds_unique (limit.tendsto_at hz) ?_
  refine Tendsto.congr' (.of_forall fun s => ?_) (L.hasSum_derivWeierstrassP z)
  have hn (l : L.lattice) : z - l ≠ 0 :=
    sub_ne_zero.mpr (fun h => hz (h.symm ▸ l.property : z ∈ L.lattice))
  dsimp only [Function.comp_apply]
  rw [deriv_fun_sum]
  · refine sum_congr rfl fun l _ => ?_
    have h := hn l
    rw [deriv_fun_sub (.fun_div (by fun_prop) (by fun_prop) (by simpa)) (by fun_prop),
      deriv_const]
    simp_rw [← zpow_natCast, one_div, ← zpow_neg, Nat.cast_ofNat]
    rw [deriv_comp_sub_const (f := (· ^ (-2 : ℤ))), deriv_zpow]
    simp
    field_simp
  · intro l _
    exact .sub (.div (by fun_prop) (by fun_prop) (pow_ne_zero _ (hn l))) (by fun_prop)

lemma shiftDerivative (z : ℂ) (l : L.lattice) : ℘'[L] (z + l) = ℘'[L] z := by
  unfold derivWeierstrassP
  rw [← (Equiv.addRight l).tsum_eq]
  simp only [Equiv.coe_addRight, Submodule.coe_add, add_sub_add_right_eq_sub]

-- Fill the poles with zero only for the purpose of composing periods.
open Classical in
def filled (z : ℂ) := if z ∈ L.lattice then 0 else ℘[L] z

lemma generator (l : L.lattice) (hl : (l : ℂ) / 2 ∉ L.lattice) :
    Function.Periodic (filled L) (l : ℂ) := by
  have shift (x : ℂ) : x + l ∈ L.lattice ↔ x ∈ L.lattice :=
    ⟨fun h => by simpa using sub_mem h l.property, fun h => add_mem h l.property⟩
  have same : Set.EqOn (fun x => ℘[L] (x + l)) ℘[L] L.latticeᶜ := by
    apply IsOpen.eqOn_of_deriv_eq (𝕜 := ℂ) L.isClosed_lattice.isOpen_compl
      ?_ ?_ (regular L) ?_ (x := -((l : ℂ)/2)) ?_ ?_
    · exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
        (countable_of_Lindelof_of_discrete (X := L.lattice))).2
    · exact (regular L).comp (f := (· + (l : ℂ))) (by fun_prop)
        (fun x hx h => hx ((shift x).mp h))
    · intro x hx
      rw [deriv_comp_add_const, derivative L _ (mt (shift x).mp hx),
        derivative L x hx, shiftDerivative]
    · simpa only [Set.mem_compl_iff, SetLike.mem_coe, neg_mem_iff] using hl
    · rw [show -((l : ℂ)/2) + l = (l : ℂ)/2 by ring, symmetry]
  intro x
  unfold filled
  rw [shift]
  split
  · rfl
  · exact same (by assumption)

/-- ana.elliptic.weierstrass.proof. Absolute convergence, regularity, double
poles, parity, derivative series and all lattice translations off the poles. -/
theorem series :
    (∀ z : ℂ, Summable (fun l : L.lattice => ‖1 / (z - l)^2 - 1 / l^2‖)) ∧
    DifferentiableOn ℂ ℘[L] L.latticeᶜ ∧
    (∀ l : L.lattice, meromorphicOrderAt ℘[L] l = -2) ∧
    (∀ z, ℘[L] (-z) = ℘[L] z) ∧
    (∀ z ∉ L.lattice, deriv ℘[L] z = ℘'[L] z) ∧
    ∀ z ∉ L.lattice, ∀ w ∈ L.lattice, ℘[L] (z+w) = ℘[L] z := by
  refine ⟨fun z => ((convergence L).hasSum (x := z)).summable.norm, regular L,
    doublePole L, symmetry L, derivative L, ?_⟩
  have p := generator L ⟨_, L.ω₁_mem_lattice⟩ L.ω₁_div_two_notMem_lattice
  have q := generator L ⟨_, L.ω₂_mem_lattice⟩ L.ω₂_div_two_notMem_lattice
  intro z hz w hw
  have hn : z + w ∉ L.lattice := fun h => hz (by simpa using sub_mem h hw)
  obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp hw
  have h := ((p.zsmul m).add_period (q.zsmul n)) z
  change filled L (z + (m • L.ω₁ + n • L.ω₂)) = filled L z at h
  rw [zsmul_eq_mul, zsmul_eq_mul, filled, filled, ite_eq_right hn, ite_eq_right hz] at h
  exact h


end Arche.Lessons.Elliptic.Weierstrass
