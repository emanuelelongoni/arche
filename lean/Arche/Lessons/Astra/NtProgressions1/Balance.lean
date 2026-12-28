import Arche.Lessons.DedekindZeta.SharedCharacters
import Arche.Lessons.ElementaryPrimes.MangoldtSums
import Arche.Lessons.Series.Dirichlet
import TauCeti.Analysis.Normed.Module.Basic

/-! Steps 1–3 of nt.progressions.product-in-order.proof. All conditional sums are in
increasing order, with range n denoting the cutoff strictly below n. -/
noncomputable section
namespace Arche.Lessons.Astra.NtProgressions1.Balance
open Filter Finset Topology ArithmeticFunction
open Arche.Lessons.Series.Dirichlet
open Arche.Lessons.ElementaryPrimes

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Full periods sum to zero even with a shifted starting point. -/
lemma run (hχ : χ ≠ 1) (m N : ℕ) :
    ‖∑ i ∈ range N, χ ↑(m + i)‖ ≤ (q : ℝ) := by
  let S := fun k => ∑ i ∈ range k, χ ↑(m + i)
  have full : S q = 0 := by
    let e : Fin q ≃ ZMod q :=
      ⟨fun n => n.val, fun n => ⟨n.val, n.val_lt⟩,
        fun n => Fin.ext (ZMod.val_natCast_of_lt n.isLt), ZMod.natCast_zmod_val⟩
    simp only [S, Nat.cast_add]
    rw [← Fin.sum_univ_eq_sum_range, ← χ.sum_eq_zero_of_ne_one hχ]
    exact (e.trans (Equiv.addLeft (m : ZMod q))).sum_comp χ
  have period : Function.Periodic S q := by
    intro n
    rw [add_comm, show S (q+n) = S q + ∑ i ∈ range n, χ ↑(m+(q+i)) from
      sum_range_add _ _ _, full, zero_add]
    simp [S]
  change ‖S N‖ ≤ _
  rw [← period.map_mod_nat N]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_card_nsmul _ _ 1 (fun i _ => χ.norm_le_one _)).trans
    (by simpa using (Nat.mod_lt N (NeZero.pos q)).le)

theorem one (hχ : χ ≠ 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, χ k / (k : ℂ)) atTop (𝓝 (χ.LFunction 1)) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  refine (Arche.Lessons.DedekindZeta.SharedCharacters.tendsto_LFunction χ hχ
    (s := 1) (by simp)).congr fun n => ?_
  rw [sum_range_succ']
  simp [Arche.Lessons.AnalyticPrimes.Characters.partialSums, Complex.cpow_neg, div_eq_mul_inv]

/-- At the first omitted integer m the summation-by-parts bound is q/m. -/
lemma tail (hχ : χ ≠ 1) (m : ℕ) (hm : 0 < m) :
    ‖χ.LFunction 1 - ∑ k ∈ range m, χ k / (k : ℂ)‖ ≤ (q : ℝ) / m := by
  have lim := ((one hχ).comp (tendsto_atTop_mono (f := id) (g := fun n : ℕ => m+n)
    (fun n => Nat.le_add_left _ _) tendsto_id)).sub_const (∑ k ∈ range m, χ k / (k : ℂ))
  apply le_of_tendsto lim.norm
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, sum_range_add, add_sub_cancel_left]
  let w := fun i : ℕ => ((↑(m+i) : ℝ))⁻¹
  have hw : Antitone w := by
    intro i j h
    simpa only [w, one_div] using one_div_le_one_div_of_le (by positivity : 0 < (↑(m+i) : ℝ))
      (show (↑(m+i) : ℝ) ≤ ↑(m+j) by exact_mod_cast Nat.add_le_add_left h m)
  have b := TauCeti.norm_sum_range_smul_le_of_antitoneOn (n := n) (w := w)
    (fun k _ => run hχ m k) (hw.antitoneOn _) (by unfold w; positivity)
  simpa only [w, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.add_zero,
    div_eq_mul_inv, mul_comm] using b

/-- The same estimate at a real cutoff, since the first omitted integer exceeds y. -/
lemma tail_real (hχ : χ ≠ 1) {y : ℝ} (hy : 1 ≤ y) :
    ‖χ.LFunction 1 - ∑ k ∈ range (⌊y⌋₊+1), χ k / (k : ℂ)‖ ≤ (q : ℝ) / y := by
  refine (tail hχ _ (Nat.succ_pos _)).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (zero_lt_one.trans_le hy) ?_)
  rw [Nat.cast_add_one]
  exact (Nat.lt_floor_add_one y).le

private lemma logWeight {x y : ℝ} (hx : 3 ≤ x) (h : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le h
  have a : 1 ≤ Real.log x := (Real.le_log_iff_exp_le xp).mpr (Real.exp_one_lt_three.le.trans hx)
  have b := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne', le_sub_iff_add_le, le_div_iff₀ xp] at b
  rw [div_le_div_iff₀ yp xp]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h)]

/-- The other series of Step 1, dropping the first three indices for monotonicity. -/
lemma logarithmic (hχ : χ ≠ 1) :
    ∃ z : ℂ, Tendsto (fun n : ℕ => ∑ k ∈ range n,
      χ k / (k : ℂ) * (Real.log k : ℂ)) atTop (𝓝 z) := by
  let w := fun i : ℕ => Real.log (↑(3+i)) / ↑(3+i)
  have hw : Antitone w := by
    intro i j h
    apply logWeight <;> exact_mod_cast (by omega)
  have lim : Tendsto w atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id) (g := fun i : ℕ => 3+i)
        (fun i => Nat.le_add_left _ _) tendsto_id))
  obtain ⟨z,hz⟩ := (dirichlet w hw lim).1 (fun i => χ ↑(3+i)) q (fun n => run hχ 3 (n+1))
  let f := fun k : ℕ => χ k / (k : ℂ) * (Real.log k : ℂ)
  refine ⟨(∑ k ∈ range 3, f k) + z, (tendsto_add_atTop_iff_nat 3).1 ?_⟩
  refine (hz.const_add _).congr fun n => ?_
  change _ = ∑ k ∈ range (n+3), f k
  rw [add_comm n, sum_range_add]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [f, w, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

private lemma upto (f : ℕ → ℂ) (h : f 0 = 0) (N : ℕ) :
    ∑ i ∈ Ioc 0 N, f i = ∑ i ∈ range (N+1), f i := by
  rw [show Ioc 0 N = (range (N+1)).erase 0 by ext i; simp; omega]
  rw [sum_erase_eq_sub (by simp), h, sub_zero]

def weight (χ : DirichletCharacter ℂ q) (d : ℕ) : ℂ := χ d / (d : ℂ) * (vonMangoldt d : ℂ)

omit [NeZero q] in
lemma weight_norm (χ : DirichletCharacter ℂ q) (d : ℕ) :
    ‖weight χ d‖ ≤ vonMangoldt d / d := by
  rw [weight, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]
  calc
    _ ≤ 1 / (d : ℝ) * vonMangoldt d := by gcongr; exact χ.norm_le_one _
    _ = _ := by ring

/- Collect the divisors giving log m, and then sum first over the cofactor. -/
omit [NeZero q] in
lemma rearrange (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ k ∈ range (N+1), χ k / (k : ℂ) * (Real.log k : ℂ)) =
    ∑ d ∈ Ioc 0 N, weight χ d * ∑ k ∈ range (N/d+1), χ k / (k : ℂ) := by
  rw [← upto _ (by simp)]
  simp_rw [← upto (fun k : ℕ => χ k / (k : ℂ)) (by simp), mul_sum]
  rw [← Defs.pairsNat N (fun d k => weight χ d * (χ k / (k : ℂ)))]
  refine sum_congr rfl fun m _ => ?_
  rw [← vonMangoldt_sum, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have e₁ : χ m = χ d * χ ↑(m/d) := by rw [← map_mul, ← Nat.cast_mul, e]
  have e₂ : (m : ℂ) = d * (↑(m/d) : ℂ) := by rw [← Nat.cast_mul, e]
  rw [e₁, e₂, weight, div_mul_eq_div_div]
  ring

private lemma error (hχ : χ ≠ 1) {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    ‖weight χ d * (χ.LFunction 1 - ∑ k ∈ range (N/d+1), χ k / (k : ℂ))‖ ≤
      (q : ℝ) / N * vonMangoldt d := by
  have hn : (N : ℝ) < ((↑(N/d+1) : ℝ) * d) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))
  rw [norm_mul]
  calc
    _ ≤ vonMangoldt d / (d : ℝ) * ((q : ℝ) / ↑(N/d+1)) :=
      mul_le_mul (weight_norm χ d) (tail hχ _ (Nat.succ_pos _)) (norm_nonneg _)
        (div_nonneg vonMangoldt_nonneg (by positivity))
    _ = (q : ℝ) / (↑(N/d+1) * d : ℝ) * vonMangoldt d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hn.le) vonMangoldt_nonneg

/-- Step 2. The error in replacing the inner sum by L(1,χ) is at most 5q. -/
lemma balance (hχ : χ ≠ 1) (N : ℕ) (hN : 0 < N) :
    ‖(∑ d ∈ Ioc 0 N, weight χ d) * χ.LFunction 1 -
      ∑ k ∈ range (N+1), χ k / (k : ℂ) * (Real.log k : ℂ)‖ ≤ 5 * q := by
  rw [rearrange, sum_mul, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hψ := MangoldtSums.psi_le (show 1 ≤ (N : ℝ) by exact_mod_cast hN)
  rw [Chebyshev.psi, Nat.floor_natCast] at hψ
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun d hd =>
    error hχ hN (mem_Ioc.mp hd).1)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ (q : ℝ) / N)).trans_eq ?_
  field_simp

lemma bounded (hχ : χ ≠ 1) : ∃ M : ℝ, ∀ n : ℕ, ‖∑ d ∈ range (n+1), weight χ d‖ ≤ M := by
  obtain ⟨z,hz⟩ := logarithmic hχ
  obtain ⟨C,hC⟩ := hz.norm.bddAbove_range
  have hc : 0 ≤ C := le_trans (norm_nonneg _) (hC ⟨0,rfl⟩)
  have hu := norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hχ)
  refine ⟨(5*q + C) / ‖χ.LFunction 1‖, fun n => ?_⟩
  rw [le_div_iff₀ hu, ← norm_mul, ← upto _ (by simp [weight])]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp; positivity
  · exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (balance hχ n hn) (hC ⟨n+1,rfl⟩))

/-- The nonprime terms of Λ are precisely the higher powers. Mathlib bounds their
absolute sum by grouping by the prime base, here with the sole residue class modulo one. -/
lemma powers : Summable (fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / n) := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr fun n => ?_
  rw [vonMangoldt.residueClass, Set.indicator_of_mem (by exact Subsingleton.elim _ _)]

lemma primeBound (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ n : ℕ, ‖∑ p ∈ range (n+1), (if p.Prime then weight χ p else 0)‖ ≤ B := by
  obtain ⟨M,hM⟩ := bounded hχ
  let g := fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / n
  refine ⟨M + ∑' n, g n, fun n => ?_⟩
  have b : ‖(∑ p ∈ range (n+1), weight χ p) -
      ∑ p ∈ range (n+1), (if p.Prime then weight χ p else 0)‖ ≤ ∑' p, g p := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := g) ?_).trans (powers.sum_le_tsum _
      (fun p _ => div_nonneg (ite_nonneg le_rfl vonMangoldt_nonneg) (by positivity))))
    intro p _
    by_cases h : p.Prime
    · simp [g,h]
    · simpa only [g,h,ite_false,sub_zero] using weight_norm χ p
  rw [norm_sub_rev] at b
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add b (hM n)).trans_eq (add_comm _ _))

/-- The ordered prime sum converges by the Dirichlet test with weights 1/log p. -/
theorem primes (hχ : χ ≠ 1) :
    ∃ z : ℂ, Tendsto (fun n : ℕ => ∑ p ∈ (range n).filter Nat.Prime, χ p / (p : ℂ))
      atTop (𝓝 z) := by
  obtain ⟨B,hB⟩ := primeBound hχ
  let w := fun i : ℕ => (Real.log (↑(max 2 i)))⁻¹
  have hw : Antitone w := by
    intro i j h
    have hi : 1 < (↑(max 2 i) : ℝ) := by exact_mod_cast (by omega : 1 < max 2 i)
    simpa only [one_div, w] using one_div_le_one_div_of_le (Real.log_pos hi)
      (Real.log_le_log (zero_lt_one.trans hi) (show (↑(max 2 i) : ℝ) ≤ ↑(max 2 j) by
        exact_mod_cast (by omega : max 2 i ≤ max 2 j)))
  have lim : Tendsto w atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (g := fun n : ℕ => max 2 n)
        (fun n => le_max_right _ _) tendsto_id))).inv_tendsto_atTop
  obtain ⟨z,hz⟩ := (dirichlet w hw lim).1 (fun i => if i.Prime then weight χ i else 0) B hB
  refine ⟨z, hz.congr fun n => ?_⟩
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · have hn : (Real.log p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp only [hp, ite_true, weight, vonMangoldt_apply_prime hp, Complex.real_smul]
    simp only [w, max_eq_right hp.two_le, Complex.ofReal_inv]
    field_simp
  · simp [hp]

end Arche.Lessons.Astra.NtProgressions1.Balance
