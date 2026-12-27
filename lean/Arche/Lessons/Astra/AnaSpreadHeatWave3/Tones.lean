import Arche.Lessons.Astra.AnaSpreadHeatWave3.Nodes
import Arche.Lessons.Astra.AnaSpreadHeatWave3.Pluck
import Arche.Lessons.Astra.AnaSpreadHeatWave3.Strike
open Filter Topology
namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Tones

open Real Pluck Strike

lemma missing {a : ℝ} (ha : 0 < a) (hb : a < 1) {n : ℕ} (hn : 0 < n) :
    b a n = 0 ↔ sin (n*π*a) = 0 := by
  have h : 0 < 1-a := by linarith
  have t : 0 < (n:ℝ)^2*π^2*a*(1-a) := by positivity
  rw [formula ha hb hn, div_eq_zero_iff]
  simp [t.ne']

def nodes : Prop :=
  (∀ n : ℕ, 0 < n → ((b (1/2) n = 0 ↔ 2 ∣ n) ∧ (b (1/3) n = 0 ↔ 3 ∣ n))) ∧
  (∀ p q : ℕ, 0 < p → p < q → p.Coprime q → ∀ n : ℕ, 0 < n →
    (b (p / (q:ℝ)) n = 0 ↔ q ∣ n)) ∧
  ∀ a : ℝ, 0 < a → a < 1 → ((∀ n : ℕ, 0 < n → b a n ≠ 0) ↔ Irrational a)

lemma classify : nodes := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [missing (by norm_num : (0:ℝ) < 1/2) (by norm_num) hn,
        missing (by norm_num : (0:ℝ) < 1/3) (by norm_num) hn]
    exact ⟨Nodes.half n,Nodes.third n⟩
  · intro p q hp hq h n hn
    have k := hp.trans hq
    have l : (p:ℝ)/q < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hq)
    exact (missing (by positivity) l hn).trans (Nodes.rational n p q k h)
  · intro a ha hb
    rw [← Nodes.irrational]
    exact forall_congr' fun n => forall_congr' fun hn => not_congr (missing ha hb hn)

noncomputable def C (a v c : ℝ) := 2*v*a*(1-a)/c

def struck (a δ v c : ℝ) (n : ℕ) : Prop :=
  d a δ v n = 4*v/(n*π)*sin (n*π*a)*sin (n*π*δ) ∧
  s a δ v c n = 4*v/(n^2*π^2*c)*sin (n*π*a)*sin (n*π*δ) ∧
  |s a δ v c n| ≤ 4*v*δ/(n*π*c) ∧ |s a δ v c n| ≤ 4*v/(n^2*π^2*c) ∧
  ((n:ℝ) < 1/(π*δ) → 4*v*δ/(n*π*c) < 4*v/(n^2*π^2*c))

theorem certificate : nodes ∧
    (∀ a : ℝ, 0 < a → a < 1 → ∀ n : ℕ, 0 < n →
      b a n = 2*sin (n*π*a)/(n^2*π^2*a*(1-a)) ∧
      |b a n| ≤ 2/(n^2*π^2*a*(1-a)) ∧
      (b a n = 0 ↔ sin (n*π*a) = 0) ∧
      (b a n = 0 ↔ ∃ k : ℤ, (n:ℝ)*a = k)) ∧
    ∀ a δ v c : ℝ, 0 < δ → 0 < v → 0 < c → 0 ≤ a-δ → a+δ ≤ 1 →
    ∀ n : ℕ, 0 < n → struck a δ v c n ∧ (b a n ≠ 0 →
      s a δ v c n / b a n = C a v c * sin (n*π*δ) ∧
      |s a δ v c n / b a n| ≤ C a v c ∧
      (n*π*δ ≤ 1 → |s a δ v c n / b a n - C a v c * (n*π*δ)| ≤
        C a v c * (n*π*δ)^3/6) ∧
      ∀ m : ℕ, n < m → (m:ℝ) ≤ 1/(2*δ) → b a m ≠ 0 →
        s a δ v c n / b a n < s a δ v c m / b a m) := by
  refine ⟨classify,?_,?_⟩
  · intro a ha hb n hn
    have z := missing ha hb hn
    refine ⟨formula ha hb hn,?_,z,z.trans (Nodes.integer n a)⟩
    have h : 0 < 1-a := by linarith
    have t : 0 < (n:ℝ)^2*π^2*a*(1-a) := by positivity
    rw [formula ha hb hn, abs_div, abs_of_pos t, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (by linarith [abs_sin_le_one (n*π*a)]) t.le
  intro a δ v c hδ hv hc l r n hn
  have ha : 0 < a := by linarith
  have hb : a < 1 := by linarith
  have hp : 0 < 1-a := by linarith
  have pos : 0 < C a v c := by unfold C; positivity
  have ratio (k : ℕ) (hk : 0 < k) (h : b a k ≠ 0) :
      s a δ v c k / b a k = C a v c * sin (k*π*δ) := by
    have nz := mt (missing ha hb hk).mpr h
    rw [(stroke hδ hv hc l r hk).2.1, formula ha hb hk, C]
    field_simp
    ring
  refine ⟨stroke hδ hv hc l r hn,fun h => ?_⟩
  rw [ratio n hn h]
  refine ⟨rfl,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos pos]
    exact mul_le_of_le_one_right pos.le (abs_sin_le_one _)
  · intro small
    have p : 0 ≤ (n:ℝ)*π*δ := by positivity
    have e := Real.abs_sin_sub_sum_range_le (show |(n:ℝ)*π*δ| ≤ 1 by rwa [abs_of_nonneg p]) 1
    norm_num [Nat.factorial,abs_of_nonneg p] at e
    rw [← mul_sub,abs_mul,abs_of_pos pos,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left e pos.le
  · intro m hm hbound hne
    rw [ratio m (hn.trans hm) hne]
    apply mul_lt_mul_of_pos_left _ pos
    apply sin_lt_sin_of_lt_of_le_pi_div_two
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · have k := (le_div_iff₀ (by positivity : 0 < 2*δ)).mp hbound
      linarith [mul_le_mul_of_nonneg_right k pi_pos.le]
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (by exact_mod_cast hm) pi_pos) hδ

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Tones
