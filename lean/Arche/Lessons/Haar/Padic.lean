import Mathlib
namespace Arche.Lessons.Haar.Padic
open PadicInt Set
open scoped Topology
variable {p : ℕ} [Fact p.Prime]

private lemma small {U : Set ℤ_[p]} (h : U ∈ 𝓝 0) :
      ∃ k : ℕ, ∀ x ∈ Ideal.span {(p : ℤ_[p])^k}, x ∈ U := by
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p he
  refine ⟨k, fun x hx => hb ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact ((x.norm_le_pow_iff_mem_span_pow k).mpr hx).trans_lt hk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma square (a : E →L[ℂ] E) (ha : ‖a - 1‖ ≤ 1/2) :
    3/2 * ‖a - 1‖ ≤ ‖a^2 - 1‖ := by
  let b := a - 1
  have id : a^2 - 1 - b*b = (2 : ℂ) • b := by
    rw [two_smul]
    dsimp [b]
    noncomm_ring
  have t := norm_sub_le (a^2 - 1) (b*b)
  rw [id, norm_smul, Complex.norm_ofNat] at t
  change ‖b‖ ≤ 1/2 at ha
  change 3/2 * ‖b‖ ≤ _
  nlinarith [norm_mul_le b b, norm_nonneg b]

variable (ρ : ℤ_[p] → (E →L[ℂ] E)) (hc : Continuous ρ) (h0 : ρ 0 = 1)
    (ha : ∀ x y, ρ (x+y) = ρ x * ρ y)
include hc h0 ha

private lemma kills : ∃ k : ℕ, ∀ x ∈ Ideal.span {(p : ℤ_[p])^k}, ρ x = 1 := by
  have nb : {x | ‖ρ x - 1‖ < 1/2} ∈ 𝓝 (0 : ℤ_[p]) :=
    (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds (by simp [h0])
  obtain ⟨k, hk⟩ := small nb
  refine ⟨k, ?_⟩
  let I := Ideal.span {(p : ℤ_[p])^k}
  have grow (n : ℕ) (x : ℤ_[p]) (hx : x ∈ I) :
      (3/2 : ℝ)^n * ‖ρ x - 1‖ ≤ 1/2 := by
    induction n generalizing x with
    | zero => simpa using le_of_lt (show ‖ρ x - 1‖ < 1/2 from hk x hx)
    | succ n ih =>
      have t := ih (x+x) (I.add_mem hx hx)
      rw [ha, ← pow_two] at t
      rw [pow_succ, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left
        (square _ (le_of_lt (hk x hx))) (by positivity)) t
  intro x hx
  rw [← sub_eq_zero, ← norm_eq_zero]
  by_contra hn
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt ((1/2) / ‖ρ x - 1‖) (by norm_num : (1:ℝ) < 3/2)
  exact (not_lt_of_ge (grow n x hx)) ((div_lt_iff₀ hp).mp hn')

/-- x.top.haar.padic.solution -/
theorem classification : ¬ Function.Injective ρ ∧ (range ρ).Finite := by
  obtain ⟨k,hk⟩ := kills ρ hc h0 ha
  constructor
  · intro inj
    have e := inj ((hk _ (Ideal.subset_span (Set.mem_singleton ((p : ℤ_[p])^k)))).trans h0.symm)
    have hp : 0 < p := (Fact.out : p.Prime).pos
    exact (pow_ne_zero k (by exact_mod_cast hp.ne' : (p : ℤ_[p]) ≠ 0)) e
  · refine ((finite_Iio (p^k)).image (fun n : ℕ => ρ n)).subset ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨x.appr k, x.appr_lt k, ?_⟩
    have t := ha (x - ↑(x.appr k)) ↑(x.appr k)
    rw [sub_add_cancel, hk _ (x.appr_spec k), one_mul] at t
    exact t.symm
end Arche.Lessons.Haar.Padic
