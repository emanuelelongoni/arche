import Arche.Lessons.FourierPointwise.Lacunary

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Gap
open Filter Topology Arche.Lessons.FourierPointwise Lacunary
open Shared (coeff)
open Arche.Lessons.FourierSeries Bessel

/-- Specialize the Fejér argument of Lacunary.lacunary to one residue class.
The existential constant of the general theorem would lose the factor two. -/
theorem certificate :
    (∀ lam : ℕ → ℤ, (∀ k, 1 ≤ lam k) → (∀ k, 3 * lam k ≤ lam (k+1)) →
      ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      (∀ n, (∀ k, n ≠ lam k) → coeff f n = 0) →
      ∃ x₀, IsMaxOn (fun x => ‖f x‖) Set.univ x₀ ∧
        Summable (fun k => ‖coeff f (lam k)‖) ∧ ∑' k, ‖coeff f (lam k)‖ ≤ 2 * ‖f x₀‖) ∧
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
      (∀ k : ℕ, coeff f (3^k) = 1 / ((k:ℂ)+1)) ∧
      (∀ n, (∀ k : ℕ, n ≠ 3^k) → coeff f n = 0) := by
  suffices bd : ∀ lam : ℕ → ℤ, (∀ k, 1 ≤ lam k) → (∀ k, 3 * lam k ≤ lam (k+1)) →
      ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      (∀ n, (∀ k, n ≠ lam k) → coeff f n = 0) →
      ∃ x₀, IsMaxOn (fun x => ‖f x‖) Set.univ x₀ ∧
        Summable (fun k => ‖coeff f (lam k)‖) ∧ ∑' k, ‖coeff f (lam k)‖ ≤ 2 * ‖f x₀‖ by
    refine ⟨bd, ?_⟩
    rintro ⟨f,hf,per,h,h0⟩
    obtain ⟨_,_,hs,_⟩ := bd (fun k => 3^k) (fun k => one_le_pow₀ (by norm_num))
      (fun k => by rw [pow_succ']) f hf per h0
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (hs.congr fun k => ?_))
    rw [h, norm_div, norm_one, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
  intro lam h1 hg' f hf per h0
  have hq : (1:ℝ) < 3 := by norm_num
  have hg : ∀ k, 3 * (lam k : ℝ) ≤ lam (k+1) := fun k => by exact_mod_cast hg' k
  have hm := Lacunary.mono hq h1 hg
  let g : F := Absolutely.lift per hf
  have ag (n : ℤ) : a g n = coeff f n := Absolutely.coeff_lift per hf n
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.norm.continuousOn
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hA (y : Bessel.T) : ‖g y‖ ≤ ‖f x₀‖ := ht (Set.mem_univ y)
  have fin (m : ℕ) : ∑ k ∈ Finset.range m, ‖coeff f (lam k)‖ ≤ 2 * ‖f x₀‖ := by
    have lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range m, ‖Fejer.w N (lam k)‖ * ‖coeff f (lam k)‖)
        atTop (𝓝 (∑ k ∈ Finset.range m, 1 * ‖coeff f (lam k)‖)) :=
      tendsto_finsetSum _ fun k _ => (weight (lam k)).mul_const _
    simp only [one_mul] at lim
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with N hN hN0
    have p := polynomial hq h1 hg (r := 1) le_rfl (by norm_num) (by norm_num) N (fun k => Fejer.w N (lam k) * a g (lam k))
      (A := ‖f x₀‖) fun x => by
        rw [← averageSum hm h1 g (fun n hn => (ag n).trans (h0 n hn))]
        exact average g hA hN0 _
    norm_num at p
    refine le_trans ?_ p
    simp only [ag]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
      fun _ _ _ => by positivity
  have s1 : Summable (fun k => ‖coeff f (lam k)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) fin
  exact ⟨x₀, fun y _ => hA y, s1, Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fin⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Gap
