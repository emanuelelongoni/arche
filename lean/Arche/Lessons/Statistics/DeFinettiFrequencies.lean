import Arche.Lessons.Statistics.SharedB
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Statistics.DeFinettiFrequencies
open SharedB

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Fin 2}

/-- The proportion of ones among the first `n` results. -/
def freq (X : ℕ → Ω → Fin 2) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, ((X i ω : ℕ) : ℝ)) / n

/-- Every list of different places has the law of the first places. Extend the list to a
permutation of a long initial piece and sum over the other places. -/
lemma same (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {j : ℕ} (ι : Fin j → ℕ)
    (inj : Function.Injective ι) (g : (Fin j → Fin 2) → ℝ) :
    ∫ ω, g (fun i => X (ι i) ω) ∂P = ∫ ω, g (fun i => X i ω) ∂P := by
  classical
  obtain ⟨N, jN, hN⟩ : ∃ N, j < N ∧ ∀ i, ι i < N :=
    ⟨j + 1 + ∑ i, ι i, by omega, fun i => by
      have := Finset.single_le_sum (f := ι) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  let a (i : Fin j) : Fin N := Fin.castLE jN.le i
  let b (i : Fin j) : Fin N := ⟨ι i, hN i⟩
  have ia : Function.Injective a := Fin.castLE_injective _
  have ib : Function.Injective b := fun x y k => inj (Fin.mk.inj_iff.mp k)
  let e := (Equiv.ofInjective a ia).symm.trans (Equiv.ofInjective b ib)
  let π : Equiv.Perm (Fin N) := e.extendSubtype
  have hπ (i : Fin j) : π (a i) = b i := by
    rw [show π (a i) = e ⟨a i, i, rfl⟩ from e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩]
    simp [e]
  have l := expand (P := P) m (n := N) fun x => g fun i => x (b i)
  have r := expand (P := P) m (n := N) fun x => g fun i => x (a i)
  change (∫ ω, g (fun i => X (ι i) ω) ∂P) = _ at l
  change (∫ ω, g (fun i => X i ω) ∂P) = _ at r
  rw [l, r, ← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2)))
    fun e => P.real (word X e) * g fun i => e (a i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have q : (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) x = x ∘ π := by
    funext i; simp [Equiv.arrowCongr]
  rw [q, ← h N (by omega) x π]
  simp only [Function.comp_apply, hπ]

omit [MeasurableSpace Ω] in
lemma value_mem (i : ℕ) (ω : Ω) : 0 ≤ ((X i ω : ℕ) : ℝ) ∧ ((X i ω : ℕ) : ℝ) ≤ 1 :=
  ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (X i ω).isLt⟩

omit [MeasurableSpace Ω] in
lemma freq_mem (n : ℕ) (ω : Ω) : 0 ≤ freq X n ω ∧ freq X n ω ≤ 1 := by
  constructor
  · unfold freq; positivity
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    calc _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (value_mem i ω).2
      _ = n := by simp

lemma value_measurable (m : ∀ i, Measurable (X i)) (i : ℕ) :
    Measurable fun ω => ((X i ω : ℕ) : ℝ) :=
  (Measurable.of_discrete (f := fun x : Fin 2 => ((x : ℕ) : ℝ))).comp (m i)

lemma freq_measurable (m : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (freq X n) :=
  (Finset.measurable_fun_sum _ fun i _ => value_measurable m i).div_const _

/-- Bounded measurable functions are integrable. -/
lemma bounded_integrable {f : Ω → ℝ} (m : Measurable f) {c : ℝ} (h : ∀ ω, |f ω| ≤ c) :
    Integrable f P :=
  Integrable.of_bound m.aestronglyMeasurable c (Eventually.of_forall h)

/-- Step 1, the mean of a product of two proportions. -/
lemma product (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {k n : ℕ} (hk : 1 ≤ k)
    (kn : k ≤ n) :
    ∫ ω, freq X k ω * freq X n ω ∂P = (∫ ω, ((X 0 ω : ℕ) : ℝ) * ((X 1 ω : ℕ) : ℝ) ∂P) +
      ((∫ ω, ((X 0 ω : ℕ) : ℝ) ∂P) - ∫ ω, ((X 0 ω : ℕ) : ℝ) * ((X 1 ω : ℕ) : ℝ) ∂P) / n := by
  set a := ∫ ω, ((X 0 ω : ℕ) : ℝ) ∂P
  set b := ∫ ω, ((X 0 ω : ℕ) : ℝ) * ((X 1 ω : ℕ) : ℝ) ∂P
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have n0 : (0 : ℝ) < n := by exact_mod_cast hk.trans kn
  have pair (i j : ℕ) : ∫ ω, ((X i ω : ℕ) : ℝ) * ((X j ω : ℕ) : ℝ) ∂P =
      if i = j then a else b := by
    split_ifs with ij
    · subst ij
      have s := same m h (j := 1) (fun _ => i) (fun x y _ => Subsingleton.elim x y)
        fun x => ((x 0 : ℕ) : ℝ) * ((x 0 : ℕ) : ℝ)
      refine s.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
      have : ∀ x : Fin 2, (x : ℕ) * (x : ℕ) = x := by decide
      change ((X 0 ω : ℕ) : ℝ) * ((X 0 ω : ℕ) : ℝ) = ((X 0 ω : ℕ) : ℝ)
      exact_mod_cast this (X 0 ω)
    · have s := same m h (j := 2) ![i, j] (by
        intro x y; fin_cases x <;> fin_cases y <;> simp [ij, Ne.symm ij])
        fun x => ((x 0 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ)
      simpa using s
  have int (i j : ℕ) : Integrable (fun ω => ((X i ω : ℕ) : ℝ) * ((X j ω : ℕ) : ℝ)) P :=
    bounded_integrable ((value_measurable m i).mul (value_measurable m j)) (c := 1) fun ω => by
      have u := value_mem (X := X) i ω
      have v := value_mem (X := X) j ω
      rw [abs_of_nonneg (mul_nonneg u.1 v.1)]
      nlinarith [u.1, u.2, v.1, v.2]
  have e (ω : Ω) : freq X k ω * freq X n ω =
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range n, ((X i ω : ℕ) : ℝ) * ((X j ω : ℕ) : ℝ))
        / (k * n) := by
    rw [freq, freq, div_mul_div_comm, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  have row (i : ℕ) (hi : i ∈ Finset.range k) :
      ∫ ω, ∑ j ∈ Finset.range n, ((X i ω : ℕ) : ℝ) * ((X j ω : ℕ) : ℝ) ∂P = n * b + (a - b) := by
    have mem : i ∈ Finset.range n := Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le kn)
    rw [integral_finsetSum _ fun j _ => int i j]
    simp only [pair]
    rw [Finset.sum_congr rfl fun j _ => show (if i = j then a else b) =
        b + if i = j then a - b else 0 by split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left mem]
    simp
  rw [Finset.sum_congr rfl row, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Step 1, the mean square of the difference of two proportions. -/
lemma difference (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {k n : ℕ} (hk : 1 ≤ k)
    (kn : k ≤ n) :
    ∫ ω, (freq X k ω - freq X n ω) ^ 2 ∂P =
      ((∫ ω, ((X 0 ω : ℕ) : ℝ) ∂P) - ∫ ω, ((X 0 ω : ℕ) : ℝ) * ((X 1 ω : ℕ) : ℝ) ∂P) *
        (1 / k - 1 / n) := by
  have int (i j : ℕ) : Integrable (fun ω => freq X i ω * freq X j ω) P :=
    bounded_integrable ((freq_measurable m i).mul (freq_measurable m j)) (c := 1) fun ω => by
      have u := freq_mem (X := X) i ω
      have v := freq_mem (X := X) j ω
      rw [abs_of_nonneg (mul_nonneg u.1 v.1)]
      nlinarith [u.1, u.2, v.1, v.2]
  have e (ω : Ω) : (freq X k ω - freq X n ω) ^ 2 =
      freq X k ω * freq X k ω - 2 * (freq X k ω * freq X n ω) + freq X n ω * freq X n ω := by ring
  simp only [e]
  rw [integral_add (f := fun ω => freq X k ω * freq X k ω - 2 * (freq X k ω * freq X n ω))
      ((int k k).sub ((int k n).const_mul 2)) (int n n),
    integral_sub (int k k) ((int k n).const_mul 2), integral_const_mul,
    product m h hk le_rfl, product m h hk kn, product m h (hk.trans kn) le_rfl]
  ring

/-- Step 1. The proportions converge in mean square, and a subsequence almost surely. -/
lemma limit (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) :
    ∃ Y : Ω → unitInterval, Measurable Y ∧
      Tendsto (fun n => ∫ ω, (freq X n ω - Y ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂P, Tendsto (fun k => freq X (φ k) ω) atTop (𝓝 (Y ω : ℝ)) := by
  have lp (n : ℕ) : MemLp (freq X n) 2 P :=
    MemLp.of_bound (freq_measurable m n).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (freq_mem n ω).1]; exact (freq_mem n ω).2)
  let s (n : ℕ) : Lp ℝ 2 P := (lp (n + 1)).toLp
  have nrm (f : Lp ℝ 2 P) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [sq])
  set d := (∫ ω, ((X 0 ω : ℕ) : ℝ) ∂P) - ∫ ω, ((X 0 ω : ℕ) : ℝ) * ((X 1 ω : ℕ) : ℝ) ∂P with hd
  have est (k n : ℕ) (kn : k ≤ n) : ‖s k - s n‖ ^ 2 ≤ |d| * (1 / ((k : ℝ) + 1)) := by
    have ae : (s k - s n : Lp ℝ 2 P) =ᵐ[P] fun ω => freq X (k + 1) ω - freq X (n + 1) ω := by
      filter_upwards [Lp.coeFn_sub (s k) (s n), (lp (k + 1)).coeFn_toLp, (lp (n + 1)).coeFn_toLp]
        with ω u v w
      rw [u, Pi.sub_apply, v, w]
    rw [nrm, integral_congr_ae (g := fun ω => (freq X (k + 1) ω - freq X (n + 1) ω) ^ 2)
        (ae.mono fun ω hω => congrArg (· ^ 2) hω),
      difference m h (by omega) (by omega : k + 1 ≤ n + 1), ← hd]
    push_cast
    have p : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast by omega))
    have q : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    calc _ ≤ |d| * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self d) p
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)
  have mono (N k : ℕ) (hk : N ≤ k) : |d| * (1 / ((k : ℝ) + 1)) ≤ |d| * (1 / ((N : ℝ) + 1)) := by
    gcongr
  have cau : CauchySeq s := by
    refine cauchySeq_of_le_tendsto_0 (fun N => √(|d| * (1 / ((N : ℝ) + 1)))) ?_ ?_
    · intro k n N hk hn
      rw [dist_eq_norm]
      apply Real.le_sqrt_of_sq_le
      rcases le_total k n with q | q
      · exact (est k n q).trans (mono N k hk)
      · rw [norm_sub_rev]; exact (est n k q).trans (mono N n hn)
    · have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |d|).sqrt
      simpa using this
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete cau
  obtain ⟨ψ, hψ, ae⟩ := (tendstoInMeasure_of_tendsto_Lp hZ).exists_seq_tendsto_ae
  have conv : ∀ᵐ ω ∂P, Tendsto (fun k => freq X (ψ k + 1) ω) atTop (𝓝 (Z ω)) := by
    have co : ∀ᵐ ω ∂P, ∀ n, s n ω = freq X (n + 1) ω :=
      ae_all_iff.mpr fun n => (lp (n + 1)).coeFn_toLp
    filter_upwards [ae, co] with ω u v
    exact u.congr fun k => v _
  have range : ∀ᵐ ω ∂P, Z ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [conv] with ω u
    exact isClosed_Icc.mem_of_tendsto u (Eventually.of_forall fun k => freq_mem _ ω)
  -- Change the limit on a set of probability zero.
  let Y (ω : Ω) : unitInterval := Set.projIcc 0 1 zero_le_one (Z ω)
  have YZ : ∀ᵐ ω ∂P, (Y ω : ℝ) = Z ω := by
    filter_upwards [range] with ω u
    simp only [Y, Set.projIcc_of_mem zero_le_one u]
  refine ⟨Y, continuous_projIcc.measurable.comp (Lp.stronglyMeasurable Z).measurable, ?_,
    fun k => ψ k + 1, fun x y k => Nat.succ_lt_succ (hψ k), ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    have z := (tendsto_iff_norm_sub_tendsto_zero.mp hZ).pow 2
    rw [zero_pow two_ne_zero] at z
    refine z.congr fun n => ?_
    rw [nrm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (s n) Z, (lp (n + 1)).coeFn_toLp, YZ] with ω u v w
    rw [u, Pi.sub_apply, v, w]
  · filter_upwards [conv, YZ] with ω u v
    rw [v]; exact u

/-- The factor of one place: `x` for a one and `1 - x` for a zero. -/
def side (x : ℝ) (e : Fin 2) : ℝ := if e = 1 then x else 1 - x

lemma side_prod {n : ℕ} (x : ℝ) (e : Fin n → Fin 2) :
    ∏ i, side x (e i) = x ^ ones e * (1 - x) ^ (n - ones e) := by
  simp only [side]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ones_eq_card, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin]

lemma side_mem {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (e : Fin 2) : 0 ≤ side x e ∧ side x e ≤ 1 := by
  unfold side
  split_ifs
  · exact hx
  · constructor <;> linarith [hx.1, hx.2]

lemma side_prod_mem {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (e : Fin n → Fin 2) :
    0 ≤ ∏ i, side (x i) (e i) ∧ ∏ i, side (x i) (e i) ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (side_mem (hx i) _).1,
    Finset.prod_le_one₀ (fun i _ => (side_mem (hx i) _).1) fun i _ => (side_mem (hx i) _).2⟩

/-- Step 2, the terms with pairwise different places. -/
lemma term (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {n : ℕ} (e : Fin n → Fin 2)
    (ι : Fin n → ℕ) (inj : Function.Injective ι) :
    ∫ ω, ∏ i, side ((X (ι i) ω : ℕ) : ℝ) (e i) ∂P = P.real (word X e) := by
  classical
  rw [same m h ι inj fun x => ∏ i, side ((x i : ℕ) : ℝ) (e i)]
  have w (ω : Ω) : ∏ i : Fin n, side ((X i ω : ℕ) : ℝ) (e i) =
      (word X e).indicator (fun _ => (1 : ℝ)) ω := by
    have s : ∀ x y : Fin 2, side ((x : ℕ) : ℝ) y = if x = y then 1 else 0 := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [side]
    simp only [s, Finset.prod_ite_zero, Finset.prod_const_one, Set.indicator_apply, word,
      Set.mem_ofPred_eq, Finset.mem_univ, true_implies]
  simp only [w]
  rw [integral_indicator_const _ (word_measurable m e), smul_eq_mul, mul_one]

open Classical in
/-- Step 2, the lists of places with a repetition, counted by the pairs of equal entries. -/
lemma collisions (n N : ℕ) :
    (Finset.univ.filter fun ι : Fin n → Fin N => ¬ Function.Injective ι).card ≤
      n.choose 2 * N ^ (n - 1) := by
  have one (i j : Fin n) (ij : i ≠ j) :
      (Finset.univ.filter fun ι : Fin n → Fin N => ι i = ι j).card ≤ N ^ (n - 1) := by
    calc _ ≤ (Finset.univ : Finset ({k // k ≠ j} → Fin N)).card := by
          apply Finset.card_le_card_of_injOn (fun ι (k : {k // k ≠ j}) => ι k) fun _ _ => Finset.mem_univ _
          intro x hx y hy q
          have hx : x i = x j := by simpa using hx
          have hy : y i = y j := by simpa using hy
          funext k
          by_cases kj : k = j
          · rw [kj, ← hx, ← hy]; exact congrFun q ⟨i, ij⟩
          · exact congrFun q ⟨k, kj⟩
      _ = N ^ (n - 1) := by simp [Fintype.card_subtype_compl]
  calc _ ≤ (Finset.univ.biUnion fun j : Fin n => (Finset.Iio j).biUnion fun i =>
        Finset.univ.filter fun ι : Fin n → Fin N => ι i = ι j).card := by
        apply Finset.card_le_card
        intro ι hι
        have hι : ¬ Function.Injective ι := by simpa using hι
        rw [Function.not_injective_iff] at hι
        obtain ⟨i, j, q, ij⟩ := hι
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Iio,
          Finset.mem_filter]
        rcases lt_or_gt_of_ne ij with l | l
        · exact ⟨j, i, l, q⟩
        · exact ⟨i, j, l, q.symm⟩
    _ ≤ ∑ j : Fin n, ∑ _i ∈ Finset.Iio j, N ^ (n - 1) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi =>
            one i j (Finset.mem_Iio.mp hi).ne))
    _ = _ := by
        simp only [Finset.sum_const, smul_eq_mul, Fin.card_Iio]
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
          Nat.choose_two_right]

/-- Step 2, the finite estimate. -/
lemma estimate (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {n N : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (e : Fin n → Fin 2) :
    |(∫ ω, ∏ i, side (freq X N ω) (e i) ∂P) - P.real (word X e)| ≤ n.choose 2 * (1 / N) := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  let T (ι : Fin n → Fin N) (ω : Ω) : ℝ := ∏ i, side ((X (ι i) ω : ℕ) : ℝ) (e i)
  have Tm (ι : Fin n → Fin N) (ω : Ω) : 0 ≤ T ι ω ∧ T ι ω ≤ 1 :=
    side_prod_mem (fun i => value_mem _ ω) e
  have Ti (ι : Fin n → Fin N) : Integrable (T ι) P := by
    refine bounded_integrable (Finset.measurable_fun_prod _ fun i _ => ?_) (c := 1) fun ω => ?_
    · exact (Measurable.of_discrete (f := fun x : Fin 2 => side ((x : ℕ) : ℝ) (e i))).comp (m _)
    · rw [abs_of_nonneg (Tm ι ω).1]; exact (Tm ι ω).2
  -- Multiply out.
  have out (ω : Ω) : ∏ i, side (freq X N ω) (e i) = (∑ ι, T ι ω) / N ^ n := by
    have one (c : Fin 2) : side (freq X N ω) c = (∑ l : Fin N, side ((X l ω : ℕ) : ℝ) c) / N := by
      rw [freq, ← Fin.sum_univ_eq_sum_range fun l => ((X l ω : ℕ) : ℝ)]
      unfold side
      split_ifs
      · rfl
      · rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp
    simp only [one]
    rw [Finset.prod_div_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp [T]
  have q : (∫ ω, ∏ i, side (freq X N ω) (e i) ∂P) - P.real (word X e) =
      (∑ ι : Fin n → Fin N, ((∫ ω, T ι ω ∂P) - P.real (word X e))) / N ^ n := by
    simp only [out]
    rw [integral_div, integral_finsetSum _ fun ι _ => Ti ι, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp
  have each (ι : Fin n → Fin N) : |(∫ ω, T ι ω ∂P) - P.real (word X e)| ≤
      if ¬ Function.Injective ι then 1 else 0 := by
    split_ifs with inj
    · rw [term m h e (fun i => (ι i : ℕ)) (Fin.val_injective.comp inj), sub_self,
        abs_zero]
    · have a : 0 ≤ ∫ ω, T ι ω ∂P := integral_nonneg fun ω => (Tm ι ω).1
      have b : ∫ ω, T ι ω ∂P ≤ 1 := by
        simpa using integral_mono (Ti ι) (integrable_const (1 : ℝ)) fun ω => (Tm ι ω).2
      have c := measureReal_nonneg (μ := P) (s := word X e)
      have d := measureReal_le_one (μ := P) (s := word X e)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [q, abs_div, abs_of_pos (pow_pos N0 n), div_le_iff₀ (pow_pos N0 n)]
  calc _ ≤ ∑ ι : Fin n → Fin N, if ¬ Function.Injective ι then (1 : ℝ) else 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ι _ => each ι)
    _ = ((Finset.univ.filter fun ι : Fin n → Fin N => ¬ Function.Injective ι).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ n.choose 2 * (N : ℝ) ^ (n - 1) := by exact_mod_cast collisions n N
    _ = _ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp

/-- Step 2. The law of the limit satisfies the formula. -/
lemma formula (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {Y : Ω → unitInterval}
    (mY : Measurable Y) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (conv : ∀ᵐ ω ∂P, Tendsto (fun k => freq X (φ k) ω) atTop (𝓝 (Y ω : ℝ))) :
    Mixture P X (P.map Y) := by
  intro n hn e
  have c : Continuous fun x : ℝ => ∏ i, side x (e i) := by
    refine continuous_finsetProd _ fun i _ => ?_
    unfold side
    split_ifs <;> fun_prop
  have lim : Tendsto (fun k => ∫ ω, ∏ i, side (freq X (φ k) ω) (e i) ∂P) atTop
      (𝓝 (∫ ω, ∏ i, side (Y ω : ℝ) (e i) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (c.measurable.comp (freq_measurable m _)).aestronglyMeasurable)
      (integrable_const _)
    · refine fun k => Eventually.of_forall fun ω => ?_
      have := side_prod_mem (fun _ : Fin n => freq_mem (X := X) (φ k) ω) e
      change ‖∏ i, side (freq X (φ k) ω) (e i)‖ ≤ 1
      rw [Real.norm_of_nonneg this.1]; exact this.2
    · filter_upwards [conv] with ω u
      exact (c.tendsto _).comp u
  have lim' : Tendsto (fun k => ∫ ω, ∏ i, side (freq X (φ k) ω) (e i) ∂P) atTop
      (𝓝 (P.real (word X e))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have z : Tendsto (fun k => n.choose 2 * (1 / (φ k : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hφ.tendsto_atTop).const_mul (n.choose 2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 1] with k hk
    exact estimate m h hn hk e
  rw [tendsto_nhds_unique lim' lim, integral_map mY.aemeasurable (by fun_prop)]
  simp only [side_prod]

/-- Step 3, Bernstein's polynomials converge at each point, by Chebyshev's estimate for the
proportion of heads of a coin with a fixed chance. -/
lemma bernstein_point (f : C(unitInterval, ℝ)) (p : unitInterval) :
    Tendsto (fun n : ℕ => ∑ k : Fin (n + 1), bernstein n k p * f (bernstein.z k)) atTop
      (𝓝 (f p)) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, |f x| ≤ c := ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, near⟩ := Metric.continuous_iff.mp f.continuous p (ε / 2) (by positivity)
  have c0 : 0 ≤ c := (abs_nonneg _).trans (hc p)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * c / δ ^ 2 / (ε / 2))
  refine ⟨N, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  have pt (k : Fin (n + 1)) : |f (bernstein.z k) - f p| ≤
      ε / 2 + 2 * c / δ ^ 2 * ((p : ℝ) - (bernstein.z k : ℝ)) ^ 2 := by
    by_cases d : dist (bernstein.z k) p < δ
    · have := (near _ d).le
      rw [Real.dist_eq] at this
      have : 0 ≤ 2 * c / δ ^ 2 * ((p : ℝ) - (bernstein.z k : ℝ)) ^ 2 := by positivity
      linarith
    · have sq : δ ^ 2 ≤ ((p : ℝ) - (bernstein.z k : ℝ)) ^ 2 := by
        rw [← sq_abs ((p : ℝ) - _), abs_sub_comm]
        exact pow_le_pow_left₀ hδ.le (not_lt.mp d) 2
      have : 2 * c ≤ 2 * c / δ ^ 2 * ((p : ℝ) - (bernstein.z k : ℝ)) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left sq (by positivity)
      have t := abs_sub (f (bernstein.z k)) (f p)
      linarith [hc p, hc (bernstein.z k)]
  have one := bernstein.probability n p
  have var := bernstein.variance (by exact_mod_cast n0.ne' : n ≠ 0) p
  rw [Real.dist_eq]
  calc _ = |∑ k : Fin (n + 1), bernstein n k p * (f (bernstein.z k) - f p)| := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, one, one_mul]
    _ ≤ ∑ k : Fin (n + 1), bernstein n k p *
          (ε / 2 + 2 * c / δ ^ 2 * ((p : ℝ) - (bernstein.z k : ℝ)) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_left (pt k) bernstein_nonneg
    _ = ε / 2 + 2 * c / δ ^ 2 * ((p : ℝ) * (1 - p) / n) := by
        have split (k : Fin (n + 1)) : bernstein n k p *
            (ε / 2 + 2 * c / δ ^ 2 * ((p : ℝ) - (bernstein.z k : ℝ)) ^ 2) =
            bernstein n k p * (ε / 2) + 2 * c / δ ^ 2 *
              (((p : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein n k p) := by ring
        simp only [split]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, one, var, one_mul]
    _ ≤ ε / 2 + 2 * c / δ ^ 2 * (1 / n) := by
        gcongr
        nlinarith [p.2.1, p.2.2]
    _ < ε := by
        have : 2 * c / δ ^ 2 * (1 / n) < ε / 2 := by
          rw [mul_one_div, div_lt_comm₀ n0 (by positivity)]
          exact hN.trans (by exact_mod_cast hn)
        linarith

/-- Step 3, the mean of a function of the proportion under the formula. -/
lemma bernstein_mean (m : ∀ i, Measurable (X i)) {ν : Measure unitInterval}
    [IsProbabilityMeasure ν] (mix : Mixture P X ν) (f : C(unitInterval, ℝ)) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ω, f ⟨freq X n ω, freq_mem n ω⟩ ∂P =
      ∫ p, ∑ k : Fin (n + 1), bernstein n k p * f (bernstein.z k) ∂ν := by
  let F (x : ℝ) : ℝ := f (Set.projIcc 0 1 zero_le_one x)
  have l (ω : Ω) : f ⟨freq X n ω, freq_mem n ω⟩ =
      (fun e : Fin n → Fin 2 => F (ones e / n)) (fun i => X i ω) := by
    have : ((ones fun i : Fin n => X i ω : ℕ) : ℝ) / n = freq X n ω := by
      rw [freq, ones, Nat.cast_sum, Fin.sum_univ_eq_sum_range fun i => ((X i ω : ℕ) : ℝ)]
    simp only [this, F]
    rw [Set.projIcc_of_mem zero_le_one (freq_mem n ω)]
  simp only [l]
  rw [expand m fun e : Fin n → Fin 2 => F (ones e / n)]
  simp only [mix n hn, ← integral_mul_const]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change ∑ e : Fin n → Fin 2, _ = _
    rw [group n fun k => (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * F (k / n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : F ((k : ℕ) / n) = f (bernstein.z k) := by
      simp only [F]
      exact congrArg f (Set.projIcc_val zero_le_one (bernstein.z k))
    rw [this, bernstein_apply]
    ring
  · intro e _
    refine Integrable.of_bound (by fun_prop) |F (ones e / n)| (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← side_prod]
    have := side_prod_mem (fun _ : Fin n => p.2) e
    rw [abs_of_nonneg this.1]
    exact mul_le_of_le_one_left (abs_nonneg _) this.2

/-- Step 3. A mixing law is the law of the limit. -/
lemma unique (m : ∀ i, Measurable (X i)) {Y : Ω → unitInterval}
    (mY : Measurable Y) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (conv : ∀ᵐ ω ∂P, Tendsto (fun k => freq X (φ k) ω) atTop (𝓝 (Y ω : ℝ)))
    (ν : Measure unitInterval) [IsProbabilityMeasure ν] (mix : Mixture P X ν) :
    ν = P.map Y := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mY.aemeasurable).mpr inferInstance
  apply law_of_tests
  intro f
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, ‖f x‖ ≤ c := ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩
  have a : Tendsto (fun n => ∫ ω, f ⟨freq X n ω, freq_mem n ω⟩ ∂P) atTop
      (𝓝 (∫ p, f p ∂ν)) := by
    have b : Tendsto (fun n : ℕ => ∫ p, ∑ k : Fin (n + 1), bernstein n k p *
        f (bernstein.z k) ∂ν) atTop (𝓝 (∫ p, f p ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => c)
        (fun n => (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun p => ?_)
        (Eventually.of_forall fun p => bernstein_point f p)
      calc _ ≤ ∑ k : Fin (n + 1), bernstein n k p * c := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul, Real.norm_of_nonneg bernstein_nonneg]
            exact mul_le_mul_of_nonneg_left (hc _) bernstein_nonneg
        _ = c := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
    refine b.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (bernstein_mean m mix f hn).symm
  have b : Tendsto (fun k => ∫ ω, f ⟨freq X (φ k) ω, freq_mem _ ω⟩ ∂P) atTop
      (𝓝 (∫ ω, f (Y ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun k => (f.continuous.measurable.comp
        ((freq_measurable m _).subtype_mk)).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun ω => hc _) ?_
    filter_upwards [conv] with ω u
    exact (f.continuous.tendsto _).comp (tendsto_subtype_rng.mpr u)
  rw [integral_map mY.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (a.comp hφ.tendsto_atTop) b

/-- prob.statistics.de-finetti.proof-by-frequencies. The proportions converge in mean square,
and the law of their limit is the only mixing law. The converse is the remark of the statement. -/
theorem deFinetti (m : ∀ i, Measurable (X i)) :
    (Exchangeable P X → ∃! ν : Measure unitInterval, IsProbabilityMeasure ν ∧ Mixture P X ν) ∧
    (∀ ν : Measure unitInterval, Mixture P X ν → Exchangeable P X) := by
  refine ⟨fun h => ?_, fun ν mix => mix.exchangeable⟩
  obtain ⟨Y, mY, _, φ, hφ, conv⟩ := limit m h
  refine ⟨P.map Y, ⟨(Measure.isProbabilityMeasure_map_iff (μ := P) mY.aemeasurable).mpr
    inferInstance, formula m h mY hφ conv⟩, fun ν ⟨p, mix⟩ => unique m mY hφ conv ν mix⟩

end Arche.Lessons.Statistics.DeFinettiFrequencies
