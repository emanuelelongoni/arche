import Arche.Developments.DoublingForEver.Claim6
import Arche.Developments.DoublingForEver.Claim7
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaTauberianMethodsDoublingForEver1.Methods
open Arche.Developments.DoublingForEver Finset Filter Topology
noncomputable section

def powers (z : ℝ) (i : ℕ) := z^i
def Abel (z : ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n : ℕ => z^n * x^n)) ∧
  Tendsto (Claim6.f (powers z)) (𝓝[<] 1) (𝓝 (1/(1-z)))

lemma necessary {z : ℝ} (hz : z ≠ 1) (h : Abel z) : -1 ≤ z ∧ z < 1 := by
  suffices |z| ≤ 1 from ⟨(abs_le.mp this).1, lt_of_le_of_ne (abs_le.mp this).2 hz⟩
  by_contra! hbig
  have sm := h.1 (1/|z|) (by positivity) ((div_lt_one (by positivity : 0 < |z|)).mpr hbig)
  simp only [← mul_pow] at sm
  have bad := summable_geometric_iff_norm_lt_one.mp sm
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1/|z|),
    mul_one_div_cancel (by linarith : |z| ≠ 0)] at bad
  exact lt_irrefl _ bad

lemma sufficesAvg {z : ℝ} (hz : z ≠ 1) (h : -1 ≤ z ∧ z < 1) :
    Tendsto (Claim6.average (powers z)) atTop (𝓝 (1/(1-z))) := by
  have hb : |z| ≤ 1 := abs_le.mpr ⟨h.1,h.2.le⟩
  have small : Tendsto (fun n : ℕ => (1-z^(n+1)) / ((n:ℝ)+1)) atTop (𝓝 0) := by
    have lim : Tendsto (fun n : ℕ => 2 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun n => ?_) lim
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < n+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := abs_sub (1:ℝ) (z^(n+1))
    rw [abs_one, abs_pow] at this
    linarith [(pow_le_one₀ (abs_nonneg z) hb : |z|^(n+1) ≤ 1)]
  have l := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((small.const_mul z).div_const (1-z))).div_const (1-z)
  rw [mul_zero, zero_div, sub_zero] at l
  apply l.congr
  intro n
  have eq (i : ℕ) : Claim6.partialSum (powers z) i = (1-z^(i+1))/(1-z) :=
    Claim7.closed hz i
  have g : (∑ i ∈ range (n+1), z^(i+1)) = z*((1-z^(n+1))/(1-z)) := by
    rw [← Claim7.closed hz n, Claim7.partialSum, mul_sum]
    exact sum_congr rfl fun i _ => pow_succ' z i
  simp only [Claim6.average, eq, ← sum_div, sum_sub_distrib, g, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
  have ne : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp

theorem certificate (z : ℝ) (hz : z ≠ 1) :
    (Tendsto (Claim6.average (powers z)) atTop (𝓝 (1/(1-z))) ↔ -1 ≤ z ∧ z < 1) ∧
    (Abel z ↔ -1 ≤ z ∧ z < 1) ∧
    (∀ t : ℝ, Summable (fun n => Claim7.weight t n * Claim7.partialSum z n)) ∧
    (Tendsto (Claim7.average z) atTop (𝓝 (1/(1-z))) ↔ z < 1) := by
  have bridge (h : Tendsto (Claim6.average (powers z)) atTop (𝓝 (1/(1-z)))) :
      Abel z :=
    ⟨fun _ h0 h1 => (Claim6.inside h h0 h1).2.summable, Claim6.frobenius h⟩
  refine ⟨⟨fun h => necessary hz (bridge h), sufficesAvg hz⟩,
    ⟨necessary hz, fun h => bridge (sufficesAvg hz h)⟩,
    fun t => (Claim7.value hz t).summable, ⟨fun h => ?_, Claim7.below⟩⟩
  exact (Claim7.certificate.2.2.2.2.2.1 z hz).mp ⟨_,h⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaTauberianMethodsDoublingForEver1.Methods
