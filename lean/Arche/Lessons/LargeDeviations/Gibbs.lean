import Arche.Lessons.LargeDeviations.SanovConvex

namespace Arche.Lessons.LargeDeviations.Gibbs
open Finset Real Filter Topology MeasureTheory ProbabilityTheory
open LargeDeviations.Types LargeDeviations.Projection LargeDeviations.SanovConvex
open scoped Nat
noncomputable section
set_option linter.deprecated false
set_option linter.unusedSectionVars false
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The event that the observed frequencies lie in `Γ`. -/
abbrev In (Γ : Set (stdSimplex ℝ S)) {n : ℕ} (x : Fin n → S) : Prop := freq x ∈ Subtype.val '' Γ

/-! ### Step 1: the frequencies -/

/-- Step 1: part (a), with the probability of the condition on the right side. -/
theorem frequencies {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    {ps : stdSimplex ℝ S} (hs : IsNearest (closure Γ) q ps)
    (uniq : ∀ r, IsNearest (closure Γ) q r → r = ps)
    (inf : ⨅ p ∈ interior Γ, D p.1 q = D ps.1 q) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      Pr q n (fun x => (∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) ≤ exp (-(c * n)) * Pr q n (In Γ) := by
  let F : Set (stdSimplex ℝ S) := closure Γ ∩ ⋃ a, {p | ε ≤ |p.1 a - ps.1 a|}
  have hF : IsClosed F := isClosed_closure.inter (isClosed_iUnion_of_finite fun a =>
    isClosed_le continuous_const
      (((continuous_apply a).comp continuous_subtypeVal).sub continuous_const).abs)
  have far {n : ℕ} (x : Fin n → S) (h : (∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) :
      freq x ∈ Subtype.val '' F := by
    obtain ⟨⟨a, ha⟩, p, hp, e⟩ := h
    exact ⟨p, ⟨subset_closure hp, Set.mem_iUnion.mpr ⟨a, by rw [← e] at ha; exact ha⟩⟩, e⟩
  have nn (a : S) := (hq a).le
  rcases F.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    refine le_trans (le_of_eq ?_) (mul_nonneg (exp_pos _).le (Pr_nonneg nn n _))
    refine sum_eq_zero fun x _ => ite_eq_right fun h => ?_
    obtain ⟨p, hp, -⟩ := far x h
    rwa [h0] at hp
  obtain ⟨r, hr, hmin⟩ := hF.isCompact.exists_isMinOn hne
    ((continuous_kl hq).comp continuous_subtypeVal).continuousOn
  have hmin' : ∀ p ∈ F, kl r.1 q ≤ kl p.1 q := fun p hp => hmin hp
  -- the smallest value on `F` is larger than `D*`
  have gap : 0 < kl r.1 q - kl ps.1 q := by
    rw [sub_pos]
    by_contra h
    have : r = ps := uniq r ((isNearest_iff hq).mpr
      ⟨hr.1, fun p hp => (not_lt.mp h).trans (((isNearest_iff hq).mp hs).2 p hp)⟩)
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hr.2
    rw [this] at ha
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero] at ha
    linarith
  set δ := kl r.1 q - kl ps.1 q with hδ
  refine ⟨δ / 2, half_pos gap, ?_⟩
  filter_upwards [lower hq inf (η := δ / 4) (by linarith), eventually_ge_atTop 1,
    (tendsto_log_div (Fintype.card S)).eventually (gt_mem_nhds (show 0 < δ / 4 by linarith))]
    with n h1 hn h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ n0] at h2
  calc _ ≤ Pr q n fun x => freq x ∈ Subtype.val '' F := Pr_mono nn far
    _ ≤ (n + 1 : ℝ) ^ Fintype.card S * exp (-(n * kl r.1 q)) :=
        sanov_upper hq (by omega) _ _ (by rintro _ ⟨p, hp, rfl⟩ _; exact hmin' p hp)
    _ ≤ exp (-(δ / 2 * n)) * exp (-(n * (kl ps.1 q + δ / 4))) := by
        rw [← exp_log (show (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card S by positivity), ← exp_add,
          ← exp_add, exp_le_exp, log_pow]
        have : n * kl r.1 q = n * kl ps.1 q + δ * n := by rw [hδ]; ring
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le

/-! ### Step 2: drawing from an urn -/

/-- The number of `i < j` with `a i = a j`. -/
def before {k : ℕ} (a : Fin k → S) (j : Fin k) : ℕ :=
  ∑ i, if i < j ∧ a i = a j then 1 else 0

/-- The balls that can be drawn at the places `j`, multiplied. -/
theorem prod_draws (l : S → ℕ) {k : ℕ} (a : Fin k → S) :
    ∏ b, (l b).descFactorial (count a b) = ∏ j, (l (a j) - before a j) := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    let a' : Fin k → S := fun i => a i.castSucc
    have h1 (b : S) : count a b = count a' b + if a (Fin.last k) = b then 1 else 0 := by
      rw [count, Fin.sum_univ_castSucc]; rfl
    have h2 (j : Fin k) : before a j.castSucc = before a' j := by
      rw [before, Fin.sum_univ_castSucc]
      simp [before, a', (Fin.castSucc_lt_last j).not_gt]
    have h3 : before a (Fin.last k) = count a' (a (Fin.last k)) := by
      rw [before, Fin.sum_univ_castSucc]
      simp [count, a', Fin.castSucc_lt_last]
    rw [Fin.prod_univ_castSucc, h3, prod_congr rfl fun j _ => congrArg (l (a j.castSucc) - ·) (h2 j)]
    change _ = (∏ j, (l (a' j) - before a' j)) * _
    rw [← ih a']
    rw [← mul_prod_erase univ _ (mem_univ (a (Fin.last k))),
      ← mul_prod_erase univ (fun b => (l b).descFactorial (count a' b))
        (mem_univ (a (Fin.last k))), h1, if_pos rfl, Nat.descFactorial_succ,
      prod_congr rfl fun b hb => by rw [h1 b, if_neg (ne_of_mem_erase hb).symm, add_zero]]
    ring

theorem count_append {k m : ℕ} (a : Fin k → S) (y : Fin m → S) (b : S) :
    count (Fin.append a y) b = count a b + count y b := by
  simp only [count, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The number of sequences with the table `l` that begin with `a`. -/
def Tp {k m : ℕ} (l : S → ℕ) (a : Fin k → S) : ℕ :=
  ∑ x : Fin (k + m) → S, if count x = l ∧ ∀ j, x (Fin.castAdd m j) = a j then 1 else 0

theorem Tp_eq {k m : ℕ} (l : S → ℕ) (a : Fin k → S) :
    Tp (m := m) l a = ∑ y : Fin m → S, if (∀ b, count a b + count y b = l b) then 1 else 0 := by
  have e : Tp (m := m) l a = ∑ u : Fin k → S, ∑ y : Fin m → S,
      if (∀ b, count u b + count y b = l b) ∧ u = a then 1 else 0 := by
    rw [Tp, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.appendEquiv k m) _ _ fun u => ?_).symm
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, funext_iff, count_append, Fin.append_left]
  rw [e, sum_eq_single a]
  · simp
  · intro u _ hu; simp [hu]
  · simp

/-- All orders are equally likely: the count of the sequences that begin with `a`. -/
theorem Tp_mul {k m : ℕ} (l : S → ℕ) (hl : ∑ b, l b = k + m) (a : Fin k → S) :
    Tp (m := m) l a * (k + m).descFactorial k = T (k + m) l * ∏ j, (l (a j) - before a j) := by
  rw [← prod_draws, Tp_eq]
  by_cases h : ∀ b, count a b ≤ l b
  · have e : (∑ y : Fin m → S, if (∀ b, count a b + count y b = l b) then 1 else 0) =
        T m fun b => l b - count a b := by
      refine sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      rw [funext_iff]
      exact forall_congr' fun b => by have := h b; omega
    have s : ∑ b, (l b - count a b) = m := by
      have h1 : ∑ b, (l b - count a b) + ∑ b, count a b = ∑ b, l b := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => Nat.sub_add_cancel (h b)
      rw [sum_count, hl] at h1; omega
    rw [e]
    have h1 := T_mul m _ s
    have h2 := T_mul (k + m) l hl
    have h3 : ∏ b, (l b)! = (∏ b, (l b - count a b)!) * ∏ b, (l b).descFactorial (count a b) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun b _ => (Nat.factorial_mul_descFactorial (h b)).symm
    have h4 := Nat.factorial_mul_descFactorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at h4
    have pos : 0 < ∏ b, (l b - count a b)! := prod_pos fun b _ => Nat.factorial_pos _
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    calc _ = (T m (fun b => l b - count a b) * ∏ b, (l b - count a b)!) *
          (k + m).descFactorial k := by ring
      _ = (k + m)! := by rw [h1, h4]
      _ = _ := by rw [← h2, h3]; ring
  · push Not at h
    obtain ⟨b, hb⟩ := h
    rw [prod_eq_zero (mem_univ b) (Nat.descFactorial_eq_zero_iff_lt.mpr hb), mul_zero,
      sum_eq_zero, zero_mul]
    intro y _
    exact ite_eq_right fun h => by have := h b; omega

/-- Two products of factors from `[0,1]`. -/
theorem prod_diff {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) : |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have a1 : |∏ i ∈ s, x i| ≤ 1 := by
      rw [abs_of_nonneg (prod_nonneg fun i _ => (hx i).1)]
      exact prod_le_one₀ (fun i _ => (hx i).1) fun i _ => (hx i).2
    have a2 : |y i| ≤ 1 := by rw [abs_of_nonneg (hy i).1]; exact (hy i).2
    calc _ = |(x i - y i) * ∏ i ∈ s, x i + y i * (∏ i ∈ s, x i - ∏ i ∈ s, y i)| := by ring_nf
      _ ≤ |x i - y i| * |∏ i ∈ s, x i| + |y i| * |∏ i ∈ s, x i - ∏ i ∈ s, y i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x i - y i| * 1 + 1 * ∑ i ∈ s, |x i - y i| := by gcongr
      _ = _ := by ring

theorem sum_lt {k : ℕ} (j : Fin k) : (∑ i : Fin k, if i < j then 1 else 0) = (j : ℕ) := by
  rw [← card_filter, ← Fin.card_Iio j]
  congr 1
  ext i
  simp

theorem before_le {k : ℕ} (a : Fin k → S) (j : Fin k) : before a j ≤ j := by
  calc before a j ≤ ∑ i : Fin k, if i < j then 1 else 0 :=
        sum_le_sum fun i _ => by by_cases h : i < j <;> simp [h]; split_ifs <;> simp
    _ = j := sum_lt j

/-- Step 2, for the factors `w j`. If a factor is larger than `1`, an earlier one is `0`, so the
factors are replaced by `min (w j) 1`. -/
theorem draws_near {k m : ℕ} (hm : 0 < m) (l : S → ℕ) (hl : ∑ b, l b = k + m) (a : Fin k → S) :
    |∏ j : Fin k, (((l (a j) - before a j : ℕ) : ℝ) / ((k + m : ℕ) - (j : ℕ) : ℝ)) -
      ∏ j, (l (a j) : ℝ) / (k + m : ℕ)| ≤ k ^ 2 / m := by
  set w : Fin k → ℝ := fun j => ((l (a j) - before a j : ℕ) : ℝ) / ((k + m : ℕ) - (j : ℕ) : ℝ)
    with hw
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have den (j : Fin k) : (m : ℝ) < ((k + m : ℕ) : ℝ) - (j : ℕ) := by
    have : ((j : ℕ) : ℝ) < k := by exact_mod_cast j.2
    push_cast; linarith
  have w0 (j) : 0 ≤ w j := div_nonneg (Nat.cast_nonneg _) (m0.trans (den j)).le
  have n0 : (0 : ℝ) < (k + m : ℕ) := by push_cast; positivity
  have lle (b : S) : l b ≤ k + m := hl ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
  have p01 (j : Fin k) : 0 ≤ (l (a j) : ℝ) / (k + m : ℕ) ∧ (l (a j) : ℝ) / (k + m : ℕ) ≤ 1 :=
    ⟨by positivity, (div_le_one n0).mpr (by exact_mod_cast lle _)⟩
  have cut : ∏ j, w j = ∏ j, min (w j) 1 := by
    by_cases h : ∀ b, count a b ≤ l b
    · refine prod_congr rfl fun j _ => (min_eq_left ?_).symm
      rw [hw, div_le_one (m0.trans (den j)), le_sub_iff_add_le]
      -- the earlier draws of other values are among the other balls
      have h1 : (j : ℕ) ≤ before a j + ∑ b ∈ univ.erase (a j), count a b := by
        rw [← sum_lt j, before]
        simp only [count]
        rw [sum_comm, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : a i = a j
        · simp [hi]
        · rw [sum_eq_single_of_mem (a i) (mem_erase.mpr ⟨hi, mem_univ _⟩)
            fun b _ hb => if_neg hb.symm, if_pos rfl]
          split_ifs <;> simp
      have h2 : ∑ b ∈ univ.erase (a j), count a b ≤ ∑ b ∈ univ.erase (a j), l b :=
        sum_le_sum fun b _ => h b
      have h3 := add_sum_erase univ l (mem_univ (a j))
      have h4 := before_le a j
      have h5 := j.2
      have : l (a j) - before a j + (j : ℕ) ≤ k + m := by omega
      exact_mod_cast this
    · push Not at h
      obtain ⟨b, hb⟩ := h
      have z : ∏ j, (l (a j) - before a j) = 0 := by
        rw [← prod_draws]
        exact prod_eq_zero (mem_univ b) (Nat.descFactorial_eq_zero_iff_lt.mpr hb)
      obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.mp z
      have : w j = 0 := by simp only [hw, hj, Nat.cast_zero, zero_div]
      rw [prod_eq_zero (mem_univ j) this,
        prod_eq_zero (mem_univ j) (by rw [this]; exact min_eq_left zero_le_one)]
  rw [cut]
  refine (prod_diff univ _ _ (fun j => ⟨le_min (w0 j) zero_le_one, min_le_right _ _⟩)
    p01).trans ?_
  have each (j : Fin k) : |min (w j) 1 - (l (a j) : ℝ) / (k + m : ℕ)| ≤ k / m := by
    set p := (l (a j) : ℝ) / (k + m : ℕ) with hp
    set v := ((l (a j) : ℝ) - before a j) / (((k + m : ℕ) : ℝ) - (j : ℕ)) with hv
    have dj := m0.trans (den j)
    have wv : w j = max v 0 := by
      rcases le_total (before a j) (l (a j)) with h | h
      · have : 0 ≤ v := div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) dj.le
        rw [max_eq_left this, hv, hw]; simp only [Nat.cast_sub h]
      · have : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) dj.le
        rw [max_eq_right this, hw]; simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]
    have s1 : |min (w j) 1 - p| ≤ |v - p| := by
      rw [wv]
      have := p01 j
      rcases le_total v 0 with h | h
      · rw [max_eq_right h, min_eq_left zero_le_one, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h]
        rcases le_total v 1 with h' | h'
        · rw [min_eq_left h']
        · rw [min_eq_right h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
    have s2 : v - p = ((j : ℕ) * p - before a j) / (((k + m : ℕ) : ℝ) - (j : ℕ)) := by
      have hl' : (l (a j) : ℝ) = p * (k + m : ℕ) := by rw [hp, div_mul_cancel₀ _ n0.ne']
      rw [hv, hl', eq_div_iff dj.ne', sub_mul, div_mul_cancel₀ _ dj.ne']; ring
    refine s1.trans ?_
    rw [s2, abs_div, abs_of_pos dj]
    have b1 : (before a j : ℝ) ≤ (j : ℕ) := by exact_mod_cast before_le a j
    have b2 : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast j.2.le
    have b3 : 0 ≤ ((j : ℕ) : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) (p01 j).1
    have b4 : ((j : ℕ) : ℝ) * p ≤ (j : ℕ) := mul_le_of_le_one_right (Nat.cast_nonneg _) (p01 j).2
    have b5 : (0 : ℝ) ≤ before a j := Nat.cast_nonneg _
    exact div_le_div₀ (Nat.cast_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) m0 (den j).le
  refine (sum_le_card_nsmul univ _ _ fun j _ => each j).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Step 2: given the frequencies, the first `k` observations are almost independent. -/
theorem urn {q : S → ℝ} (hq : ∀ a, 0 < q a) {k m : ℕ} (hm : 0 < m) (x₀ : Fin (k + m) → S)
    (a : Fin k → S) :
    |Pr q (k + m) (fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ count x = count x₀) -
      (∏ j, freq x₀ (a j)) * Pr q (k + m) (fun x => count x = count x₀)| ≤
      k ^ 2 / m * Pr q (k + m) (fun x => count x = count x₀) := by
  set l := count x₀ with hl
  have e : Pr q (k + m) (fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ count x = l) =
      Tp (m := m) l a * ∏ b, q b ^ l b := by
    unfold Pr Tp
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : count x = l ∧ ∀ j, x (Fin.castAdd m j) = a j
    · rw [if_pos h, if_pos h.symm, weight_eq, h.1, one_mul]
    · rw [if_neg h, if_neg fun h' => h h'.symm, zero_mul]
  have pd : ((k + m).descFactorial k : ℝ) = ∏ j : Fin k, (((k + m : ℕ) : ℝ) - (j : ℕ)) := by
    rw [Nat.descFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range fun i => k + m - i]
    push_cast
    refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (by have := j.2; omega)]; push_cast; ring
  have pos : (0 : ℝ) < (k + m).descFactorial k := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => by
      have := Nat.descFactorial_eq_zero_iff_lt.mp h; omega
  have r : (Tp (m := m) l a : ℝ) = (∏ j : Fin k,
      (((l (a j) - before a j : ℕ) : ℝ) / ((k + m : ℕ) - (j : ℕ) : ℝ))) * T (k + m) l := by
    rw [prod_div_distrib, ← pd, div_mul_eq_mul_div, eq_div_iff pos.ne']
    have := Tp_mul (m := m) l (sum_count x₀) a
    rw [mul_comm (T _ _)] at this
    exact_mod_cast this
  have P0 := Pr_nonneg (fun a => (hq a).le) (k + m) (fun x => count x = l)
  rw [e, r, mul_assoc, ← Pr_count, ← sub_mul, abs_mul, abs_of_nonneg P0]
  exact mul_le_mul_of_nonneg_right (draws_near hm l (sum_count x₀) a) P0

/-! ### Step 3: the first observations -/

theorem first_observations {q : S → ℝ} (hq : ∀ a, 0 < q a) (Γ : Set (stdSimplex ℝ S))
    (ps : stdSimplex ℝ S) {k m : ℕ} (hm : 0 < m) (a : Fin k → S) {ε : ℝ} (hε : 0 < ε) :
    |Pr q (k + m) (fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ In Γ x) -
      (∏ j, ps.1 (a j)) * Pr q (k + m) (In Γ)| ≤ (k ^ 2 / m + k * ε) * Pr q (k + m) (In Γ) +
        Pr q (k + m) (fun x => (∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) := by
  have hn : k + m ≠ 0 := by omega
  have nn (a : S) := (hq a).le
  rw [Pr_eq_sum q _ fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ In Γ x, Pr_eq_sum q _ (In Γ),
    Pr_eq_sum q _ fun x => (∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  by_cases h : ∃ x₀ : Fin (k + m) → S, In Γ x₀ ∧ count x₀ = fun a => (c a : ℕ)
  swap
  · push Not at h
    have z (E : (Fin (k + m) → S) → Prop) (hE : ∀ x, E x → In Γ x) :
        Pr q (k + m) (fun x => E x ∧ count x = fun a => (c a : ℕ)) = 0 :=
      sum_eq_zero fun x _ => ite_eq_right fun hx => h x (hE x hx.1) hx.2
    rw [z _ fun x hx => hx.2, z _ fun x hx => hx, z _ fun x hx => hx.2]
    simp
  obtain ⟨x₀, h1, h2⟩ := h
  rw [← h2]
  have fr (x : Fin (k + m) → S) (hx : count x = count x₀) : freq x = freq x₀ :=
    (freq_eq_iff hn x x₀).mpr hx
  have e1 : Pr q (k + m) (fun x => ((∀ j, x (Fin.castAdd m j) = a j) ∧ In Γ x) ∧
      count x = count x₀) =
      Pr q (k + m) (fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ count x = count x₀) := by
    congr 1; funext x
    exact propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [In, fr x h.2]; exact h1⟩, h.2⟩⟩
  have e2 : Pr q (k + m) (fun x => In Γ x ∧ count x = count x₀) =
      Pr q (k + m) (fun x => count x = count x₀) := by
    congr 1; funext x
    exact propext ⟨fun h => h.2, fun h => ⟨by rw [In, fr x h]; exact h1, h⟩⟩
  rw [e1, e2]
  set P := Pr q (k + m) (fun x => count x = count x₀) with hP
  have P0 : 0 ≤ P := Pr_nonneg nn _ _
  have u := urn hq hm x₀ a
  rw [← hP] at u
  have f01 (j : Fin k) : 0 ≤ freq x₀ (a j) ∧ freq x₀ (a j) ≤ 1 :=
    mem_Icc_of_mem_stdSimplex (freq_mem hn x₀) (a j)
  have p01 (j : Fin k) : 0 ≤ ps.1 (a j) ∧ ps.1 (a j) ≤ 1 := mem_Icc_of_mem_stdSimplex ps.2 (a j)
  have main : |∏ j, freq x₀ (a j) - ∏ j, ps.1 (a j)| * P ≤ k * ε * P +
      Pr q (k + m) (fun x => ((∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) ∧ count x = count x₀) := by
    by_cases far : ∃ a, ε ≤ |freq x₀ a - ps.1 a|
    · -- far from `p*` the difference is at most `1`
      have e3 : Pr q (k + m) (fun x => ((∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) ∧
          count x = count x₀) = P := by
        rw [hP]; congr 1; funext x
        exact propext ⟨fun h => h.2, fun h => ⟨by rw [In, fr x h]; exact ⟨far, h1⟩, h⟩⟩
      rw [e3]
      have b (y : Fin k → ℝ) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1) : 0 ≤ ∏ j, y j ∧ ∏ j, y j ≤ 1 :=
        ⟨prod_nonneg fun j _ => (hy j).1, prod_le_one₀ (fun j _ => (hy j).1) fun j _ => (hy j).2⟩
      have b1 := b _ f01
      have b2 := b _ p01
      have : |∏ j, freq x₀ (a j) - ∏ j, ps.1 (a j)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 := mul_le_mul_of_nonneg_right this P0
      have h4 : 0 ≤ k * ε * P := by positivity
      linarith
    · push Not at far
      have : |∏ j, freq x₀ (a j) - ∏ j, ps.1 (a j)| ≤ k * ε :=
        (prod_diff univ _ _ f01 p01).trans <|
          (sum_le_card_nsmul univ _ ε fun j _ => (far (a j)).le).trans (by simp)
      have h3 := mul_le_mul_of_nonneg_right this P0
      have h4 := Pr_nonneg nn (k + m) (fun x => ((∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) ∧
        count x = count x₀)
      linarith
  have tri : ∀ A f g : ℝ, |A - g * P| ≤ |A - f * P| + |f - g| * P := fun A f g => by
    calc |A - g * P| = |(A - f * P) + (f - g) * P| := by ring_nf
      _ ≤ _ := by rw [← abs_of_nonneg P0, ← abs_mul, abs_of_nonneg P0]; exact abs_add_le _ _
  linarith [tri (Pr q (k + m) (fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ count x = count x₀))
    (∏ j, freq x₀ (a j)) (∏ j, ps.1 (a j))]

/-- prob.deviations.gibbs.proof. The conditional probabilities are quotients. The first part has the
positivity, (a) and (b) for every `Γ` with the two conditions; the second part is the last sentence
of the claim. -/
theorem gibbs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace S] [MeasurableSingletonClass S] {X : ℕ → Ω → S} {q : S → ℝ}
    (hq : ∀ a, 0 < q a) (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (law : ∀ i a, μ.real (X i ⁻¹' {a}) = q a) :
    (∀ (Γ : Set (stdSimplex ℝ S)) (ps : stdSimplex ℝ S),
      IsNearest (closure Γ) q ps → (∀ r, IsNearest (closure Γ) q r → r = ps) →
      (interior Γ).Nonempty → ⨅ p ∈ interior Γ, D p.1 q = D ps.1 q →
      (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | emp X n ω ∈ Subtype.val '' Γ}) ∧
      (∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
        μ.real ({ω | ∃ a, ε ≤ |emp X n ω a - ps.1 a|} ∩ {ω | emp X n ω ∈ Subtype.val '' Γ}) /
          μ.real {ω | emp X n ω ∈ Subtype.val '' Γ} ≤ exp (-(c * n))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ a : Fin k → S, Tendsto (fun n : ℕ =>
        μ.real ({ω | ∀ j : Fin k, X j ω = a j} ∩ {ω | emp X n ω ∈ Subtype.val '' Γ}) /
          μ.real {ω | emp X n ω ∈ Subtype.val '' Γ}) atTop (𝓝 (∏ j, ps.1 (a j)))) ∧
    ∀ Γ : Set (stdSimplex ℝ S), IsClosed Γ → Convex ℝ (Subtype.val '' Γ) →
      (interior Γ).Nonempty → ∃ ps, IsNearest (closure Γ) q ps ∧
        (∀ r, IsNearest (closure Γ) q r → r = ps) ∧
        ⨅ p ∈ interior Γ, D p.1 q = D ps.1 q := by
  constructor
  swap
  · -- Step 4
    intro Γ closed conv int
    rw [closed.closure_eq]
    obtain ⟨ps, hs, u⟩ := existsUnique_nearest hq (int.mono interior_subset) closed conv
    exact ⟨ps, hs, u, interior_inf hq conv int hs⟩
  intro Γ ps hs uniq _ inf
  have tr (n : ℕ) : μ.real {ω | emp X n ω ∈ Subtype.val '' Γ} = Pr q n (In Γ) := by
    rw [← measure_eq hX ind law]; simp only [emp_eq]
  have tr2 (n : ℕ) (ε : ℝ) :
      μ.real ({ω | ∃ a, ε ≤ |emp X n ω a - ps.1 a|} ∩ {ω | emp X n ω ∈ Subtype.val '' Γ}) =
      Pr q n (fun x => (∃ a, ε ≤ |freq x a - ps.1 a|) ∧ In Γ x) := by
    rw [← measure_eq hX ind law]; simp only [emp_eq]; rfl
  have tr3 (k m : ℕ) (a : Fin k → S) : μ.real ({ω | ∀ j : Fin k, X j ω = a j} ∩
      {ω | emp X (k + m) ω ∈ Subtype.val '' Γ}) =
      Pr q (k + m) (fun x => (∀ j, x (Fin.castAdd m j) = a j) ∧ In Γ x) := by
    rw [← measure_eq hX ind law]; simp only [emp_eq]; rfl
  have pos : ∀ᶠ n : ℕ in atTop, 0 < Pr q n (In Γ) := by
    filter_upwards [lower hq inf one_pos] with n hn
    exact (exp_pos _).trans_le hn
  refine ⟨by simpa only [tr] using pos, fun ε hε => ?_, fun k _ a => ?_⟩
  · obtain ⟨c, hc, h⟩ := frequencies hq hs uniq inf hε
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, pos] with n h1 h2
    rw [tr, tr2, div_le_iff₀ h2]
    exact h1
  -- Step 3
  rw [← tendsto_add_atTop_iff_nat k, Metric.tendsto_atTop']
  intro η hη
  let ε := η / (4 * (k + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨c, hc, h⟩ := frequencies hq hs uniq inf hε
  have l1 : Tendsto (fun m : ℕ => (k : ℝ) ^ 2 / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have l2 : Tendsto (fun n : ℕ => exp (-(c * n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have shift := tendsto_add_atTop_nat k
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((l1.eventually (gt_mem_nhds (show 0 < η / 4 by linarith))).and
    ((shift.eventually (l2.eventually (gt_mem_nhds (show 0 < η / 4 by linarith)))).and
      ((shift.eventually h).and (shift.eventually pos))))
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN m hm.le
  rw [add_comm m k] at h2 h3 h4 ⊢
  have key := first_observations hq Γ ps (k := k) (m := m) (by omega) a hε
  have kε : k * ε ≤ η / 4 := by
    simp only [ε]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [tr, tr3, Real.dist_eq, div_sub' h4.ne', abs_div, abs_of_pos h4, div_lt_iff₀ h4,
    mul_comm (Pr q (k + m) (In Γ))]
  have b1 : (k ^ 2 / m + k * ε) * Pr q (k + m) (In Γ) ≤ (η / 4 + η / 4) * Pr q (k + m) (In Γ) :=
    mul_le_mul_of_nonneg_right (add_le_add h1.le kε) h4.le
  have b2 := mul_lt_mul_of_pos_right h2 h4
  nlinarith

end
end Arche.Lessons.LargeDeviations.Gibbs
