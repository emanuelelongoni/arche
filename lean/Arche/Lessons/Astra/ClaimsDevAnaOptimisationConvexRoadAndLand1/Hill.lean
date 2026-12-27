import Mathlib

open Set Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Hill

def f (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2 * (1-p.1)^3

private theorem cross (p : ℝ × ℝ) (hp : 1 < p.1) (γ : Path (0,0) p) :
    ∃ t, 1 < f (γ t) := by
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty)
    ((γ.continuous.snd.pow 2).continuousOn)
  have ev : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 + d < p.1 ∧ (γ u).2^2 * d^2 < 1 :=
    mem_nhdsWithin_of_mem_nhds <| ((isOpen_lt (by fun_prop : Continuous fun d : ℝ => 1+d) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun d : ℝ => (γ u).2^2*d^2) continuous_const)).mem_nhds
      (by constructor <;> simp only [Set.mem_ofPred_eq, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero] <;> first | exact hp | exact zero_lt_one)
  obtain ⟨d, ⟨hd, hb⟩, hd0⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < d at hd0
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 γ.continuous.fst (show 1+d ∈
    Icc (γ 0).1 (γ 1).1 from by rw [γ.source, γ.target]; exact ⟨by dsimp; linarith, hd.le⟩)
  change (γ t).1 = _ at ht
  have lt := (mul_le_mul_of_nonneg_right (hu (mem_univ t)) (sq_nonneg d)).trans_lt hb
  change (γ t).2^2*d^2 < 1 at lt
  refine ⟨t, ?_⟩
  unfold f
  rw [ht]
  nlinarith [mul_lt_mul_of_pos_right lt hd0]

private theorem low (e : ℝ) (he : 0 < e) :
    JoinedIn {p | f p < 1+e} (0,0) (5,1) := by
  obtain ⟨d, hd, h⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1)
    (show 0 < e/3 by positivity))
  obtain ⟨hd1, hde⟩ := lt_min_iff.mp h
  have he' : (1+d)^2 < 1+e := by nlinarith
  obtain ⟨M,hM⟩ := exists_gt (max (1:ℝ) (25 / d^3))
  obtain ⟨hm, hm'⟩ := max_lt_iff.mp hM
  have big : 25 < M^2 * d^3 := by
    exact ((div_lt_iff₀ (by positivity : 0 < d^3)).mp hm').trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  refine JoinedIn.trans (y := (1+d,0)) ?_ (JoinedIn.trans (y := (1+d,M)) ?_
    (JoinedIn.trans (y := (5,M)) ?_ ?_))
  all_goals
    apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    simp only [mem_ofPred_eq, f, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
  · have h1 : b * (1+d) ≤ 1+d := by nlinarith
    nlinarith [mul_nonneg hb (show 0 ≤ 1+d by positivity)]
  · rw [← add_mul, hab, one_mul]
    exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg _) (by rw [show 1-(1+d) = -d by ring, neg_pow]; norm_num; positivity))) he'
  · rw [← add_mul a b M, hab, one_mul]
    set x := a*(1+d)+b*5
    have xl : 1+d ≤ x := by unfold x; nlinarith
    have xr : x ≤ 5 := by unfold x; nlinarith
    have h3 := pow_le_pow_left₀ hd.le (show d ≤ x-1 by linarith) 3
    rw [show 1-x = -(x-1) by ring, neg_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg M)]
  · rw [← add_mul, hab, one_mul]
    have y : 1 ≤ a*M+b := by nlinarith
    nlinarith

theorem passes :
    (∀ p : ℝ × ℝ, 1 < p.1 → ∀ γ : Path (0,0) p, ∃ t, 1 < f (γ t)) ∧
    (∀ e : ℝ, 0 < e → ∃ γ : Path ((0,0) : ℝ × ℝ) (5,1), ∀ t, f (γ t) < 1+e) :=
  ⟨cross, low⟩

end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Hill
