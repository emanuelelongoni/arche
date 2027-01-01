import Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Examples

open Filter Shared
open scoped Topology

private lemma valid (a b : ℕ → ℕ) (ha : a 0 = 0) (hb : b 0 = 0)
    (step : ∀ i, (a (i+1) = a i + 1 ∧ b (i+1) = b i) ∨
      (a (i+1) = a i ∧ b (i+1) = b i + 1) ∨ (a (i+1) = a i + 1 ∧ b (i+1) = b i + 1))
    (big : ∀ n, ∃ k, ∀ i ≥ k, n ≤ a i ∧ n ≤ b i) :
    Valid (fun i => 2 ^ a i) (fun i => 3 * 2 ^ b i) := by
  have ta : Tendsto a atTop atTop := tendsto_atTop.2 fun n => by
    obtain ⟨k,hk⟩ := big n
    exact eventually_atTop.2 ⟨k,fun i hi => (hk i hi).1⟩
  have tb : Tendsto b atTop atTop := tendsto_atTop.2 fun n => by
    obtain ⟨k,hk⟩ := big n
    exact eventually_atTop.2 ⟨k,fun i hi => (hk i hi).2⟩
  have t := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  refine ⟨by simp [ha], by simp [hb], ?_, t.comp ta,
    (t.comp tb).const_mul_atTop (by norm_num : (0:ℝ) < 3)⟩
  intro i
  dsimp only
  rcases step i with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨by rw [u,pow_succ,mul_comm], by rw [v]⟩
  · exact .inr (.inl ⟨by rw [u], by rw [v,pow_succ]; ring⟩)
  · exact .inr (.inr ⟨by rw [u,pow_succ,mul_comm], by rw [v,pow_succ]; ring⟩)

private lemma ratio (a b : ℕ) (d : ℤ) (h : (b:ℤ) - a = d) :
    (2:ℝ)^a / (2^a + 3 * 2^b) = level d := by
  rw [level, ← h, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  field_simp

/-- Delay one of the two doublings until the desired exponent difference has been reached. -/
lemma interior (d : ℤ) : Possible (level d) := by
  refine ⟨_,_, valid (fun i => i - d.toNat) (fun i => i - (-d).toNat)
    (Nat.zero_sub _) (Nat.zero_sub _) (by intro i; omega) (fun n => ⟨n+d.natAbs,by intros; omega⟩), ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop d.natAbs] with i hi
  exact (ratio (i - d.toNat) (i - (-d).toNat) d (by omega)).symm

/-- Doubling syrup and water alternately gives different constant even and odd subsequences. -/
lemma oscillate : ∃ m n, Valid m n ∧ ¬ ∃ L, Tendsto (share m n) atTop (𝓝 L) := by
  refine ⟨_,_, valid (fun i => (i+1)/2) (fun i => i/2)
    rfl rfl (by intro i; omega) (fun n => ⟨2*n,by intros; omega⟩), ?_⟩
  rintro ⟨L,h⟩
  have even : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  have odd : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i+1; omega) tendsto_id
  have e : L = level 0 := tendsto_nhds_unique (h.comp even)
    (tendsto_const_nhds.congr fun i => (ratio ((2*i+1)/2) (2*i/2) 0 (by omega)).symm)
  have o : L = level (-1) := tendsto_nhds_unique (h.comp odd)
    (tendsto_const_nhds.congr fun i => (ratio ((2*i+1+1)/2) ((2*i+1)/2) (-1) (by omega)).symm)
  norm_num [level] at e o
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Examples
