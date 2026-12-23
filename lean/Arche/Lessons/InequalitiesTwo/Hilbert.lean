import Arche.Lessons.Inequalities.Holder
import Arche.Lessons.GammaFunction.Reflection

namespace Arche.Lessons.InequalitiesTwo.Hilbert
open Real MeasureTheory Set

variable {p q : ℝ}

/-- The function of step 1, with a power of the quotient. -/
noncomputable def g (q m x : ℝ) : ℝ := 1/(m+x) * (m/x)^(1/q)

/-- The integral of step 1, by the substitution `x = ms` and the reflection formula. -/
lemma g_integral (hp : 1 < p) (h : 1/p + 1/q = 1) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (g q m) (Ioi 0) ∧ ∫ x in Ioi 0, g q m x = π / sin (π/p) := by
  have P : 0 < p := by linarith
  have a0 : 0 < 1/p := one_div_pos.mpr P
  have a1 : 1/p < 1 := (div_lt_one P).mpr hp
  have r := (GammaFunction.Reflection.products a0 a1).2
  have v : ∫ x in Ioi 0, g q m x = π / sin (π/p) := by
    have s := integral_comp_mul_left_Ioi (g q m) 0 hm
    rw [mul_zero, smul_eq_mul] at s
    have e : ∀ s ∈ Ioi (0:ℝ), g q m (m*s) = m⁻¹ * (s^(1/p-1)/(1+s)) := by
      intro s hs
      have hs' : 0 < s := hs
      have : 0 < 1 + s := by linarith
      rw [g, show m/(m*s) = s⁻¹ by field_simp, inv_rpow hs'.le, ← rpow_neg hs'.le,
        show 1/p - 1 = -(1/q) by linarith]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, r, mul_one_div] at s
    exact (mul_left_cancel₀ (inv_ne_zero hm.ne') s).symm
  refine ⟨?_, v⟩
  by_contra k
  rw [integral_undef k] at v
  have : 0 < sin (π/p) := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hp)
  exact (div_pos pi_pos this).ne v

lemma g_nonneg {m x : ℝ} (hm : 0 < m) (hx : 0 < x) : 0 ≤ g q m x := by unfold g; positivity

lemma g_antitone (hq : 1 < q) {m : ℝ} (hm : 0 < m) : AntitoneOn (g q m) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  unfold g
  gcongr

/-- Step 1 for finitely many terms: every value is at most the integral over the interval before it. -/
lemma row_finite (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1) {m : ℝ} (hm : 0 < m) (N : ℕ) :
    ∑ n ∈ Finset.range N, g q m (n+1) ≤ π / sin (π/p) := by
  obtain ⟨i, v⟩ := g_integral hp h hm
  have s := AntitoneOn.sum_le_integral_of_integrableOn (f := g q m) (x₀ := 0) (a := N)
    ((g_antitone hq hm).mono Ioc_subset_Ioi_self)
    ((i.mono_set Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm)
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at s
  refine s.trans ?_
  rw [intervalIntegral.integral_of_le N.cast_nonneg, ← v]
  refine setIntegral_mono_set i ?_ (.of_forall fun x hx => hx.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using g_nonneg hm hx

/-- Step 1, and step 2 after an exchange of `p` and `q`: the series in one index. -/
lemma row (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1) (m : ℕ) :
    Summable (fun n : ℕ => 1/(((m:ℝ)+1)+(n+1)) * (((m:ℝ)+1)/(n+1))^(1/q)) ∧
    ∑' n : ℕ, 1/(((m:ℝ)+1)+(n+1)) * (((m:ℝ)+1)/(n+1))^(1/q) ≤ π / sin (π/p) := by
  have hm : (0:ℝ) < m+1 := by positivity
  have nn (n : ℕ) : 0 ≤ 1/(((m:ℝ)+1)+(n+1)) * (((m:ℝ)+1)/(n+1))^(1/q) := by positivity
  exact ⟨summable_of_sum_range_le nn (row_finite hp hq h hm),
    Real.tsum_le_of_sum_range_le nn (row_finite hp hq h hm)⟩

lemma sin_conj (h : 1/p + 1/q = 1) : sin (π/q) = sin (π/p) := by
  rw [← sin_pi_sub (π/p)]
  congr 1
  linear_combination π * h

/-- The finite inequality of Hölder for any finite index set. -/
lemma holder_finite {ι : Type*} [Fintype ι] (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, a i * b i ≤ (∑ i, a i ^ p)^(1/p) * (∑ i, b i ^ q)^(1/q) := by
  let e := (Fintype.equivFin ι).symm
  have k := Inequalities.Holder.holder (a := a ∘ e) (b := b ∘ e) hp hq h
    (fun i => ha _) (fun i => hb _)
  unfold Inequalities.Holder.size at k
  simp only [Function.comp] at k
  rwa [e.sum_comp (fun i => a i * b i), e.sum_comp (fun i => a i ^ p),
    e.sum_comp (fun i => b i ^ q)] at k

variable {a b : ℕ → ℝ}

/-- The term with the indices `m+1` and `n+1`. The text counts from `1`. -/
noncomputable def term (a b : ℕ → ℝ) (m n : ℕ) : ℝ := a m * b n / (((m:ℝ)+1) + ((n:ℝ)+1))

/-- Step 3: finitely many terms. -/
lemma finite_terms (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (a0 : ∀ m, 0 ≤ a m) (b0 : ∀ n, 0 ≤ b n) (M N : ℕ) :
    ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, term a b m n ≤
      π / sin (π/p) * ((∑ m ∈ Finset.range M, a m ^ p)^(1/p) *
        (∑ n ∈ Finset.range N, b n ^ q)^(1/q)) := by
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  have h' : 1/q + 1/p = 1 := by linarith
  have K0 : 0 < π / sin (π/p) :=
    div_pos pi_pos (sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hp))
  let u := fun z : Fin M × Fin N => a z.1 / (((z.1:ℝ)+1)+((z.2:ℝ)+1))^(1/p) *
    (((z.1:ℝ)+1)/((z.2:ℝ)+1))^(1/(p*q))
  let v := fun z : Fin M × Fin N => b z.2 / (((z.1:ℝ)+1)+((z.2:ℝ)+1))^(1/q) *
    (((z.2:ℝ)+1)/((z.1:ℝ)+1))^(1/(p*q))
  have uv (z) : u z * v z = term a b z.1 z.2 := by
    simp only [u, v, term]
    have x : (0:ℝ) < (z.1:ℝ)+1 := by positivity
    have y : (0:ℝ) < (z.2:ℝ)+1 := by positivity
    set X := (z.1:ℝ)+1
    set Y := (z.2:ℝ)+1
    have one : (X/Y)^(1/(p*q)) * (Y/X)^(1/(p*q)) = 1 := by
      rw [← mul_rpow (by positivity) (by positivity), show X/Y*(Y/X) = 1 by field_simp, one_rpow]
    have two : (X+Y)^(1/p) * (X+Y)^(1/q) = X+Y := by
      rw [← rpow_add (by positivity), h, rpow_one]
    calc
      _ = a z.1 * b z.2 / ((X+Y)^(1/p) * (X+Y)^(1/q)) *
          ((X/Y)^(1/(p*q)) * (Y/X)^(1/(p*q))) := by field_simp
      _ = _ := by rw [one, two, mul_one]
  have u0 (z) : 0 ≤ u z := by have := a0 z.1; positivity
  have v0 (z) : 0 ≤ v z := by have := b0 z.2; positivity
  have up (z) : u z ^ p = a z.1 ^ p *
      (1/(((z.1:ℝ)+1)+((z.2:ℝ)+1)) * (((z.1:ℝ)+1)/((z.2:ℝ)+1))^(1/q)) := by
    simp only [u]
    have := a0 z.1
    rw [mul_rpow (by positivity) (by positivity), div_rpow this (by positivity),
      ← rpow_mul (by positivity), ← rpow_mul (by positivity), one_div_mul_cancel P.ne', rpow_one,
      show 1/(p*q)*p = 1/q by field_simp]
    ring
  have vp (z) : v z ^ q = b z.2 ^ q *
      (1/(((z.2:ℝ)+1)+((z.1:ℝ)+1)) * (((z.2:ℝ)+1)/((z.1:ℝ)+1))^(1/p)) := by
    simp only [v]
    have := b0 z.2
    rw [mul_rpow (by positivity) (by positivity), div_rpow this (by positivity),
      ← rpow_mul (by positivity), ← rpow_mul (by positivity), one_div_mul_cancel Q.ne', rpow_one,
      show 1/(p*q)*q = 1/p by field_simp, add_comm ((z.1:ℝ)+1)]
    ring
  have A0 : 0 ≤ ∑ m ∈ Finset.range M, a m ^ p := Finset.sum_nonneg fun m _ => rpow_nonneg (a0 m) _
  have B0 : 0 ≤ ∑ n ∈ Finset.range N, b n ^ q := Finset.sum_nonneg fun n _ => rpow_nonneg (b0 n) _
  have U : ∑ z, u z ^ p ≤ π / sin (π/p) * ∑ m ∈ Finset.range M, a m ^ p := by
    simp_rw [up]
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun m => a m ^ p), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp only
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (a0 m) _)
    have r := row_finite hp hq h (m := (m:ℝ)+1) (by positivity) N
    rw [← Fin.sum_univ_eq_sum_range (fun n => g q ((m:ℝ)+1) (n+1))] at r
    exact r
  have V : ∑ z, v z ^ q ≤ π / sin (π/p) * ∑ n ∈ Finset.range N, b n ^ q := by
    simp_rw [vp]
    rw [Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range (fun n => b n ^ q), Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    dsimp only
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (b0 n) _)
    have r := row_finite hq hp h' (m := (n:ℝ)+1) (by positivity) M
    rw [← Fin.sum_univ_eq_sum_range (fun m => g p ((n:ℝ)+1) (m+1)), sin_conj h] at r
    exact r
  have ho := holder_finite hp hq h u0 v0
  simp_rw [uv] at ho
  rw [Fintype.sum_prod_type] at ho
  dsimp only at ho
  have range : ∑ m : Fin M, ∑ n : Fin N, term a b m n =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, term a b m n := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => ∑ n ∈ Finset.range N, term a b m n)]
    exact Finset.sum_congr rfl fun m _ => Fin.sum_univ_eq_sum_range (fun n => term a b m n) N
  rw [range] at ho
  refine ho.trans ((mul_le_mul
    (rpow_le_rpow (Finset.sum_nonneg fun z _ => rpow_nonneg (u0 z) _) U (one_div_pos.mpr P).le)
    (rpow_le_rpow (Finset.sum_nonneg fun z _ => rpow_nonneg (v0 z) _) V (one_div_pos.mpr Q).le)
    (rpow_nonneg (Finset.sum_nonneg fun z _ => rpow_nonneg (v0 z) _) _)
    (rpow_nonneg (mul_nonneg K0.le A0) _)).trans (le_of_eq ?_))
  rw [mul_rpow K0.le A0, mul_rpow K0.le B0]
  calc
    _ = ((π / sin (π/p))^(1/p) * (π / sin (π/p))^(1/q)) *
        ((∑ m ∈ Finset.range M, a m ^ p)^(1/p) * (∑ n ∈ Finset.range N, b n ^ q)^(1/q)) := by ring
    _ = _ := by rw [← rpow_add K0, h, rpow_one]

/-- ana.inequalities-two.hilbert.proof. The double series converges, as a family over all pairs and as
an iterated series, and has the bound of the statement. -/
theorem hilbert (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (a0 : ∀ m, 0 ≤ a m) (b0 : ∀ n, 0 ≤ b n)
    (ha : Summable fun m => a m ^ p) (hb : Summable fun n => b n ^ q) :
    Summable (fun z : ℕ × ℕ => term a b z.1 z.2) ∧
    (∀ m, Summable fun n => term a b m n) ∧ (Summable fun m => ∑' n, term a b m n) ∧
    ∑' m, ∑' n, term a b m n ≤
      π / sin (π/p) * (∑' m, a m ^ p)^(1/p) * (∑' n, b n ^ q)^(1/q) := by
  have K0 : 0 < π / sin (π/p) := div_pos pi_pos
    (sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith)) (div_lt_self pi_pos hp))
  have t0 (z : ℕ × ℕ) : 0 ≤ term a b z.1 z.2 := by
    have := a0 z.1
    have := b0 z.2
    unfold term; positivity
  have bd (s : Finset (ℕ × ℕ)) : ∑ z ∈ s, term a b z.1 z.2 ≤
      π / sin (π/p) * (∑' m, a m ^ p)^(1/p) * (∑' n, b n ^ q)^(1/q) := by
    obtain ⟨M, hM⟩ := (s.image Prod.fst).exists_nat_subset_range
    obtain ⟨N, hN⟩ := (s.image Prod.snd).exists_nat_subset_range
    have sub : s ⊆ Finset.range M ×ˢ Finset.range N := fun z hz =>
      Finset.mem_product.mpr ⟨hM (Finset.mem_image_of_mem _ hz), hN (Finset.mem_image_of_mem _ hz)⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun z _ _ => t0 z).trans ?_
    rw [Finset.sum_product, mul_assoc]
    refine (finite_terms hp hq h a0 b0 M N).trans (mul_le_mul_of_nonneg_left ?_ K0.le)
    have A := ha.sum_le_tsum (Finset.range M) fun m _ => rpow_nonneg (a0 m) p
    have B := hb.sum_le_tsum (Finset.range N) fun n _ => rpow_nonneg (b0 n) q
    have A0 : 0 ≤ ∑ m ∈ Finset.range M, a m ^ p :=
      Finset.sum_nonneg fun m _ => rpow_nonneg (a0 m) _
    have B0 : 0 ≤ ∑ n ∈ Finset.range N, b n ^ q :=
      Finset.sum_nonneg fun n _ => rpow_nonneg (b0 n) _
    exact mul_le_mul (rpow_le_rpow A0 A (one_div_pos.mpr (by linarith)).le)
      (rpow_le_rpow B0 B (one_div_pos.mpr (by linarith)).le) (rpow_nonneg B0 _)
      (rpow_nonneg (A0.trans A) _)
  have sm := summable_of_sum_le t0 bd
  refine ⟨sm, fun m => sm.prod_factor m, sm.prod, ?_⟩
  rw [← sm.tsum_prod]
  exact sm.tsum_le_of_sum_le bd

/-- The remarks after the statement: the constant for `p = q = 2`, and the divergence of the series of
the factors alone. -/
theorem remarks : π / sin (π/2) = π ∧ ∀ m : ℕ, ¬ Summable fun n : ℕ => 1/((m:ℝ) + ((n:ℝ)+1)) := by
  refine ⟨by simp, fun m s => not_summable_one_div_natCast ((summable_nat_add_iff (m+1)).mp
    (s.congr fun n => ?_))⟩
  push_cast; ring

end Arche.Lessons.InequalitiesTwo.Hilbert
