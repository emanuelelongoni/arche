import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Still

open MeasureTheory Set Filter Topology
open scoped Real
noncomputable section

abbrev R := AddCircle (2*π)
local instance : Fact (0 < 2*π) := ⟨by positivity⟩
abbrev μ : Measure R := AddCircle.haarAddCircle
abbrev X := Lp ℂ 2 μ

def E (t : ℝ) : X →L[ℂ] X :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right μ (-(t : R)))).toContinuousLinearMap

def S (_ : ℝ) : X →L[ℂ] X := 1

def stable (T : ℝ) : Prop := ∃ K k₁ : ℝ, 0 < k₁ ∧
  ∀ k : ℝ, 0 < k → k ≤ k₁ → ∀ n : ℕ, n*k ≤ T → ‖S k ^ n‖ ≤ K

/-- Uniform smallness of the local error divided by k on a dense set. -/
def consistent (T : ℝ) : Prop := ∃ D : Set X, Dense D ∧
  ∀ u ∈ D, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ →
    ∀ t ∈ Icc 0 (T-k), ‖S k (E t u) - E k (E t u)‖ ≤ ε*k

private lemma start (x : X) : E 0 x = x := by
  change Lp.compMeasurePreserving _ (measurePreserving_add_right μ (-(↑(0:ℝ):R))) x = x
  simp
  exact Lp.compMeasurePreserving_id_apply x

private lemma group (s t : ℝ) (x : X) : E s (E t x) = E (t+s) x := by
  refine (Lp.compMeasurePreserving_comp_apply x (measurePreserving_add_right μ (-(t:R)))
    (measurePreserving_add_right μ (-(s:R)))).symm.trans ?_
  have e : (· + -(t:R)) ∘ (· + -(s:R)) = (· + -(↑(t+s):R)) := by
    funext v
    rw [Function.comp_apply, AddCircle.coe_add]
    abel
  change _ = Lp.compMeasurePreserving _ (measurePreserving_add_right μ (-(↑(t+s):R))) x
  simp only [e]

private lemma stationary (T : ℝ) (hc : consistent T) (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) :
    ∀ x, E r x = x := by
  obtain ⟨D, hd, h⟩ := hc
  have eq : D ⊆ {u | E r u = u} := by
    intro u hu
    change E r u = u
    by_contra hne
    let ε := dist u (E r u) / (2*r)
    have hp := dist_pos.mpr (Ne.symm hne)
    obtain ⟨δ, hδ, H⟩ := h u hu ε (by unfold ε; positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (r/δ)
    have hn' : 0 < (n:ℝ) := (by positivity : 0 < r/δ).trans hn
    let k := r/n
    have hk : 0 < k := by unfold k; positivity
    have hkδ : k < δ := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
    have nk : n * k = r := mul_div_cancel₀ _ hn'.ne'
    let v (i : ℕ) := E (i*k) u
    have hle : dist (v 0) (v n) ≤ ∑ _i ∈ Finset.range n, ε*k := by
      refine (dist_le_range_sum_dist v n).trans (Finset.sum_le_sum ?_)
      intro i hi
      have il : (i:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
      have he := H k hk hkδ (i*k) ⟨by positivity, by nlinarith⟩
      rw [group] at he
      unfold v
      rw [dist_eq_norm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact he
    simp only [v, Nat.cast_zero, zero_mul, start, nk, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hle
    rw [mul_left_comm, nk, show ε * r = dist u (E r u) / 2 by unfold ε; field_simp] at hle
    linarith
  exact fun x => closure_minimal eq (isClosed_eq (E r).continuous continuous_id) (hd x)

private lemma moves (r : ℝ) (hr : 0 < r) (hrπ : r ≤ π) : ¬ ∀ x, E r x = x := by
  intro h
  let f : C(R,ℂ) := ⟨fun z => ↑‖z‖, by fun_prop⟩
  let x : X := ContinuousMap.toLp 2 μ ℂ f
  have hx : ⇑x =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
  have hm := measurePreserving_add_right μ (-(r:R))
  have hxy : ⇑(E r x) =ᵐ[μ] f ∘ (· + -(r:R)) :=
    (Lp.coeFn_compMeasurePreserving x hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hx)
  rw [h] at hxy
  have he := (Continuous.ae_eq_iff_eq μ f.continuous
    (f.continuous.comp (continuous_id.add continuous_const))).mp (hx.symm.trans hxy)
  have hh := congrFun he 0
  have hn : ‖(r:R)‖ = r := by
    rw [(AddCircle.norm_coe_eq_abs_iff _ (by positivity)).mpr, abs_of_pos hr]
    rw [abs_of_pos hr, abs_of_pos (by positivity : 0 < 2*π)]
    linarith
  simp [f, hn] at hh
  exact hr.ne (by exact_mod_cast hh)

theorem certificate (T : ℝ) (hT : 0 < T) :
    stable T ∧ ¬ consistent T ∧ ∀ k : ℝ, ∀ n : ℕ, ∀ x : X, (S k ^ n) x = x := by
  refine ⟨⟨1,1,one_pos,fun k _ _ n _ => ?_⟩, fun hc => ?_, by simp [S]⟩
  · simp only [S, one_pow]
    exact ContinuousLinearMap.norm_id_le
  · let r := min T π
    have hr : 0 < r := lt_min hT Real.pi_pos
    exact moves r hr (min_le_right _ _) (stationary T hc r hr (min_le_left _ _))

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Still
