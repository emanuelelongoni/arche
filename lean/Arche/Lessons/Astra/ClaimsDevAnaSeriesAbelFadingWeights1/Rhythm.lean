import Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Series
import Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Ordinary
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Rhythm

open Filter Finset
open scoped Topology

noncomputable def mean (e : ℕ → ℝ) (x : ℝ) := ∑' i : ℕ, (1-x)*x^i*e i

lemma count (m : ℕ) (e : ℕ → ℝ) (bit : ∀ i, e i = 0 ∨ e i = 1) :
    ∑ i ∈ range m, e i = ((range m).filter fun i => e i = 1).card := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases bit i with h|h <;> simp [h]

lemma cancel (m : ℕ) (x y : ℝ) (hu : x < 1) :
    (1-x)*y/(1-x^m) = y/(∑ i ∈ range m, x^i) := by
  have h := geom_sum_mul x m
  have eq : 1-x^m = (∑ i ∈ range m, x^i)*(1-x) := by linarith
  rw [eq,mul_comm (∑ i ∈ range m, x^i)]
  exact mul_div_mul_left _ _ (sub_pos.mpr hu).ne'

lemma boundary (m : ℕ) (hm : 0 < m) (e : ℕ → ℝ)
    (form : ∀ x : ℝ, 0 ≤ x → x < 1 →
      mean e x = (1-x)*(∑ i ∈ range m, e i*x^i)/(1-x^m)) :
    Tendsto (mean e) (𝓝[<] 1) (𝓝 ((∑ i ∈ range m, e i)/(m:ℝ))) := by
  have c : ContinuousAt (fun x : ℝ => (∑ i ∈ range m, e i*x^i)/(∑ i ∈ range m, x^i)) 1 := by
    have a : Continuous (fun x : ℝ => ∑ i ∈ range m, e i*x^i) :=
      continuous_finsetSum (f := fun i (x : ℝ) => e i*x^i) _ (fun _ _ => by fun_prop)
    have b : Continuous (fun x : ℝ => ∑ i ∈ range m, x^i) :=
      continuous_finsetSum (f := fun i (x : ℝ) => x^i) _ (fun _ _ => by fun_prop)
    exact a.continuousAt.div b.continuousAt (by simp [hm.ne'])
  have t := c.continuousWithinAt (s := Set.Iio 1)
  unfold ContinuousWithinAt at t
  simp only [one_pow,mul_one,sum_const,card_range,nsmul_eq_mul] at t
  apply t.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    self_mem_nhdsWithin] with x hx hu
  rw [form x (le_of_lt hx) hu, cancel m _ _ hu]

theorem certificate (m c : ℕ) (hm : 0 < m) (e : ℕ → ℝ)
    (per : ∀ i, e (i+m) = e i) (bit : ∀ i, e i = 0 ∨ e i = 1)
    (hc : ((range m).filter fun i => e i = 1).card = c) :
    (∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun i : ℕ => (1-x)*x^i*e i)
      ((1-x)*(∑ i ∈ range m, e i*x^i)/(1-x^m))) ∧
    Tendsto (mean e) (𝓝[<] 1) (𝓝 ((c:ℝ)/m)) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, e i) / (n:ℝ)) atTop (𝓝 ((c:ℝ)/m)) := by
  have w := Series.weighted m hm e per bit
  rw [← hc, ← count m e bit]
  exact ⟨w, boundary m hm e (fun x hx hu => (w x hx hu).tsum_eq),
    Ordinary.average m hm e per bit⟩

example : mean (fun _ => 1) 0 = 1 := by simp [mean, zero_pow_eq]

end Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Rhythm
