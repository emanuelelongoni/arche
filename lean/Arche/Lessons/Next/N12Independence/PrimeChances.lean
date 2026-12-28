import Arche.Lessons.Next.N12Independence.Zeta
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Which chances can the primes have?

A probability on the positive integers is a `Space ℕ+`. If the events "`p` divides the number" are
independent, the sum of their chances is finite, and the chances are not all `1 / p`. Conversely
every family of chances below one with a finite sum belongs to independent exponents.
-/

set_option autoImplicit false

noncomputable section
open Finset Filter Topology
open scoped ENNReal
namespace Arche.Lessons.Next.N12Independence.PrimeChances
open Shared
open Zeta (v D v_D v_mul v_zero pw)

/-- The event "`p` divides the number". -/
def divs (p : Nat.Primes) : Set ℕ+ := {n | (p : ℕ) ∣ n}

/-- The events "`p` divides the number", for all primes `p`, are independent: any finitely many of
their indicator variables are. -/
def DivIndep (μ : Space ℕ+) : Prop :=
  IndepFamily μ fun p : Nat.Primes => (divs p).indicator fun _ => (1 : ℝ)

/-- The primes `p` with `n < p ≤ x`. -/
def window (n x : ℕ) : Finset Nat.Primes := (Ioc n x).subtype Nat.Prime

/-- The primes `p ≤ x`. -/
def upto (x : ℕ) : Finset Nat.Primes := (Iic x).subtype Nat.Prime

lemma mem_window {n x : ℕ} {p : Nat.Primes} : p ∈ window n x ↔ n < (p : ℕ) ∧ (p : ℕ) ≤ x :=
  mem_subtype.trans mem_Ioc

lemma mem_upto {x : ℕ} {p : Nat.Primes} : p ∈ upto x ↔ (p : ℕ) ≤ x :=
  mem_subtype.trans mem_Iic

lemma prod_upto {n x : ℕ} (h : n ≤ x) (f : Nat.Primes → ℝ≥0∞) :
    (∏ p ∈ upto n, f p) * ∏ p ∈ window n x, f p = ∏ p ∈ upto x, f p := by
  classical
  rw [← prod_union]
  · congr 1; ext p; simp only [mem_union, mem_window, mem_upto]; omega
  · rw [disjoint_left]; intro p; simp only [mem_window, mem_upto]; omega

lemma upto_atTop : Tendsto upto atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (fun _ _ h _ hp => mem_upto.mpr ((mem_upto.mp hp).trans h)) fun p => ⟨p, mem_upto.mpr le_rfl⟩

/-! ## Step 1. The chance of one number -/

section independent
variable {μ : Space ℕ+}

lemma P_not_div (p : Nat.Primes) : P μ (divs p)ᶜ = 1 - P μ (divs p) :=
  ENNReal.eq_sub_of_add_eq (P_ne_top μ _) (by rw [add_comm]; exact P_compl μ _)

/-- The events that `p` does not divide the number are independent too. -/
lemma none_of (h : DivIndep μ) (J : Finset Nat.Primes) :
    P μ {n | ∀ p ∈ J, ¬ (p : ℕ) ∣ n} = ∏ p ∈ J, (1 - P μ (divs p)) := by
  classical
  have zero (p : Nat.Primes) (n : ℕ+) :
      (divs p).indicator (fun _ => (1 : ℝ)) n = 0 ↔ ¬ (p : ℕ) ∣ n := by
    simp [Set.indicator_apply, divs]
  have := h J fun _ => 0
  simp only [zero] at this
  rw [← prod_coe_sort J fun p => 1 - P μ (divs p)]
  convert this using 2 with i
  · ext n; simp
  · exact (P_not_div i.1).symm

lemma one_number (h : DivIndep μ) (n : ℕ+) (x : ℕ) :
    P μ {n} ≤ ∏ p ∈ window n x, (1 - P μ (divs p)) := by
  rw [← none_of h]
  refine P_mono μ ?_
  intro m (hm : m = n) p hp dvd
  rw [hm] at dvd
  exact (Nat.le_of_dvd n.pos dvd).not_gt (mem_window.mp hp).1

/-- Not all chances `P(n)` are zero, because their sum is one. -/
lemma not_all_zero (h : ∀ n, P μ {n} = 0) : False := by
  have := μ.total
  simp [← P_single, h] at this

/-! ## Step 2. Part (a) -/

/-- The chance `c p` as a real number. -/
def chance (μ : Space ℕ+) (p : Nat.Primes) : ℝ := (P μ (divs p)).toReal

lemma exp_bound (h : DivIndep μ) (n : ℕ+) (x : ℕ) :
    (P μ {n}).toReal ≤ Real.exp (-∑ p ∈ window n x, chance μ p) := by
  refine (ENNReal.toReal_mono (ENNReal.prod_ne_top fun p _ => by finiteness)
    (one_number h n x)).trans ?_
  rw [ENNReal.toReal_prod, ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun p _ => ?_
  rw [ENNReal.toReal_sub_of_le (P_le_one μ _) (by simp), ENNReal.toReal_one]
  exact Real.one_sub_le_exp_neg _

/-- If the sum of all chances is infinite, the sums over `n < p ≤ x` are not bounded. -/
lemma window_unbounded (h : ¬ Summable (chance μ)) (n : ℕ) (B : ℝ) :
    ∃ x, B < ∑ p ∈ window n x, chance μ p := by
  classical
  by_contra! le
  refine h (summable_of_sum_le (c := ∑ p ∈ upto n, chance μ p + B)
    (fun _ => ENNReal.toReal_nonneg) fun u => ?_)
  have sub : u ⊆ upto n ∪ window n (u.sup fun p => (p : ℕ)) := fun p hp => by
    have : (p : ℕ) ≤ u.sup fun p => (p : ℕ) := le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp
    simp only [mem_union, mem_window, mem_upto]; omega
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => ENNReal.toReal_nonneg).trans ?_
  rw [sum_union]
  · exact add_le_add le_rfl (le _)
  · rw [disjoint_left]; intro p; simp only [mem_window, mem_upto]; omega

lemma part_a (h : DivIndep μ) : Summable (chance μ) := by
  by_contra inf
  refine not_all_zero (μ := μ) fun n => ?_
  have small (B : ℝ) : (P μ {n}).toReal ≤ Real.exp (-B) := by
    obtain ⟨x, hx⟩ := window_unbounded inf n B
    exact (exp_bound h n x).trans (Real.exp_le_exp.mpr (by linarith))
  have := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero) small
  exact ((ENNReal.toReal_eq_zero_iff _).mp (this.antisymm ENNReal.toReal_nonneg)).resolve_right
    (P_ne_top μ _)

end independent

/-! ## Numbers whose prime factors lie in a finite set -/

/-- The numbers whose prime factors all lie in `J`. -/
def smooth (J : Finset Nat.Primes) : Set ℕ+ := {n | ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J}

/-- They correspond to the lists of exponents. -/
lemma eq_D {J : Finset Nat.Primes} {n : ℕ+} (h : n ∈ smooth J) : D J (fun i => v i n) = n := by
  have : n ∈ {n' : ℕ+ | ∀ i : J, v i n' = v i n} := fun _ => rfl
  rw [Zeta.exponents J fun i => v i n] at this
  obtain ⟨m, hm, e⟩ := this
  have : m = 1 := by
    by_contra ne
    obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd fun e : (m : ℕ) = 1 =>
      ne (PNat.coe_eq_one_iff.mp e)
    refine hm ⟨q, hq⟩ (h ⟨q, hq⟩ ?_) dvd
    rw [e, PNat.mul_coe]
    exact dvd.mul_left _
  rw [this, mul_one] at e
  exact e.symm

lemma range_D (J : Finset Nat.Primes) : Set.range (D J) = smooth J := by
  ext n
  constructor
  · rintro ⟨k, rfl⟩ p hp
    rw [Zeta.D_coe] at hp
    obtain ⟨i, -, hi⟩ := (Nat.Prime.prime p.2).exists_mem_finset_dvd hp
    have : p = i := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 i.1.2).mp (p.2.dvd_of_dvd_pow hi))
    exact this ▸ i.2
  · exact fun h => ⟨_, eq_D h⟩

/-- A sum over these numbers is a product of sums over single exponents. -/
lemma smooth_sum (J : Finset Nat.Primes) (f : Nat.Primes → ℕ → ℝ≥0∞) :
    ∑' n, (smooth J).indicator (fun n => ∏ p ∈ J, f p (v p n)) n = ∏ p ∈ J, ∑' j, f p j := by
  have inj : Function.Injective (D J) := fun k l e => funext fun i => by
    rw [← v_D J k i, e, v_D]
  rw [← prod_coe_sort J fun p => ∑' j, f p j, ← Zeta.expand fun (i : J) j => f i j,
    ← _root_.tsum_subtype, ← range_D, tsum_range (fun n => ∏ p ∈ J, f p (v p n)) inj]
  refine tsum_congr fun k => ?_
  rw [← prod_coe_sort J fun p => f p (v p (D J k))]
  exact prod_congr rfl fun i _ => by rw [v_D]

/-! ## Step 3. Part (b) -/

lemma pw_one_eq (n : ℕ) : pw 1 n = 1 / (n : ℝ≥0∞) := by
  rw [pw, ENNReal.rpow_neg_one, one_div]

/-- The number `1 / n` as a product over the prime factors. -/
lemma reciprocal {J : Finset Nat.Primes} {n : ℕ+} (h : n ∈ smooth J) :
    ∏ p ∈ J, (1 / ((p : ℕ) : ℝ≥0∞)) ^ v p n = 1 / ((n : ℕ) : ℝ≥0∞) := by
  conv_rhs => rw [← eq_D h, ← pw_one_eq, Zeta.D_coe]
  rw [← prod_coe_sort J fun p => (1 / ((p : ℕ) : ℝ≥0∞)) ^ v p n]
  refine Eq.trans (prod_congr rfl fun i _ => ?_)
    (map_prod (⟨⟨pw 1, Zeta.pw_one⟩, Zeta.pw_mul⟩ : ℕ →* ℝ≥0∞) _ _).symm
  calc (1 / ((i : ℕ) : ℝ≥0∞)) ^ v i n = pw 1 (i : ℕ) ^ v i n := by rw [pw_one_eq]
    _ = pw 1 ((i : ℕ) ^ v i n) := (Zeta.pw_pow _ _).symm

/-- The product of the numbers `1 / (1 - 1 / p)` over `p ≤ m` is at least `1 + 1/2 + ⋯ + 1/m`. -/
lemma harmonic_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i + 1 : ℕ) : ℝ≥0∞) ≤
    ∏ p ∈ upto m, (1 - 1 / ((p : ℕ) : ℝ≥0∞))⁻¹ := by
  simp_rw [← ENNReal.tsum_geometric]
  rw [← smooth_sum (upto m) fun p j => (1 / ((p : ℕ) : ℝ≥0∞)) ^ j]
  have inj : Function.Injective Nat.succPNat := Nat.succPNat_injective
  refine le_trans (le_of_eq ?_) (sum_le_tsum ((range m).map ⟨_, inj⟩))
  rw [sum_map]
  refine sum_congr rfl fun i hi => ?_
  have mem : Nat.succPNat i ∈ smooth (upto m) := fun p hp => mem_upto.mpr <|
    (Nat.le_of_dvd (Nat.succPNat i).pos hp).trans (by
      rw [Nat.succPNat_coe]; exact mem_range.mp hi)
  rw [Function.Embedding.coeFn_mk, Set.indicator_of_mem mem, reciprocal mem, Nat.succPNat_coe]

lemma factor_ne_zero (p : Nat.Primes) : 1 - 1 / ((p : ℕ) : ℝ≥0∞) ≠ 0 := by
  rw [← pw_one_eq]
  refine (tsub_pos_of_lt ?_).ne'
  rw [pw_one_eq, one_div, ENNReal.inv_lt_one]
  exact_mod_cast p.2.one_lt

/-- The product of the numbers `1 - 1 / p` over `p ≤ m` tends to zero. -/
lemma product_tendsto :
    Tendsto (fun m => ∏ p ∈ upto m, (1 - 1 / ((p : ℕ) : ℝ≥0∞))) atTop (𝓝 0) := by
  have h : Tendsto (fun m => ∑ i ∈ range m, 1 / ((i + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 ∞) := by
    refine (ENNReal.tendsto_ofReal_atTop.comp
      Real.tendsto_sum_range_one_div_nat_succ_atTop).congr fun m => ?_
    rw [Function.comp_apply, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
    congr 1
    exact_mod_cast ENNReal.ofReal_natCast (i + 1)
  have inv := tendsto_inv_iff.mpr (tendsto_nhds_top_mono' h harmonic_le)
  rw [ENNReal.inv_top] at inv
  refine inv.congr fun m => ?_
  rw [← ENNReal.prod_inv_distrib]
  · simp
  · intro p _ _ _ _
    exact .inl (factor_ne_zero p)

lemma part_b {μ : Space ℕ+} (h : DivIndep μ) :
    ¬ ∀ p : Nat.Primes, P μ (divs p) = 1 / ((p : ℕ) : ℝ≥0∞) := by
  intro e
  refine not_all_zero (μ := μ) fun n => ?_
  -- the factor `A`, which does not depend on `m`
  set A := ∏ p ∈ upto n, (1 - 1 / ((p : ℕ) : ℝ≥0∞))
  have A0 : A ≠ 0 := prod_ne_zero_iff.mpr fun p _ => factor_ne_zero p
  have le : ∀ᶠ m in atTop, A * P μ {n} ≤ ∏ p ∈ upto m, (1 - 1 / ((p : ℕ) : ℝ≥0∞)) := by
    filter_upwards [eventually_ge_atTop (n : ℕ)] with m hm
    rw [← prod_upto hm]
    gcongr
    simpa only [e] using one_number h n m
  have := ge_of_tendsto product_tendsto le
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp this)).resolve_left A0

/-! ## Step 4. The weights for part (c) -/

/-- `(1 - a₁) ⋯ (1 - aⱼ) ≥ 1 - (a₁ + ⋯ + aⱼ)`, by induction. -/
lemma one_le_prod_add (J : Finset Nat.Primes) (a : Nat.Primes → ℝ≥0∞) :
    1 ≤ ∏ p ∈ J, (1 - a p) + ∑ p ∈ J, a p := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert q J hq ih =>
    rw [prod_insert hq, sum_insert hq, ← add_assoc]
    refine ih.trans (add_le_add_left ?_ _)
    have le : ∏ p ∈ J, (1 - a p) ≤ 1 := prod_le_one fun _ _ => tsub_le_self
    calc ∏ p ∈ J, (1 - a p) = 1 * ∏ p ∈ J, (1 - a p) := (one_mul _).symm
      _ ≤ ((1 - a q) + a q) * ∏ p ∈ J, (1 - a p) := by gcongr; exact le_tsub_add
      _ ≤ _ := by rw [add_mul]; gcongr; exact mul_le_of_le_one_right' le

section weights
variable (c : Nat.Primes → ℝ≥0∞)

/-- `R x` is the product of all `1 - c p` with `p > x`, the limit of the decreasing finite
products. -/
def R (x : ℕ) : ℝ≥0∞ := ⨅ y, ∏ p ∈ window x y, (1 - c p)

/-- `C` is the product of all `1 - c p`. -/
def C : ℝ≥0∞ := ⨅ y, ∏ p ∈ upto y, (1 - c p)

lemma prod_anti {J K : Finset Nat.Primes} (h : J ⊆ K) :
    ∏ p ∈ K, (1 - c p) ≤ ∏ p ∈ J, (1 - c p) :=
  prod_le_prod_of_subset_of_le_one h fun _ _ _ => tsub_le_self

lemma R_tendsto (x : ℕ) : Tendsto (fun y => ∏ p ∈ window x y, (1 - c p)) atTop (𝓝 (R c x)) :=
  tendsto_atTop_iInf fun _ _ h => prod_anti c fun _ hp =>
    mem_window.mpr ⟨(mem_window.mp hp).1, (mem_window.mp hp).2.trans h⟩

lemma C_tendsto : Tendsto (fun y => ∏ p ∈ upto y, (1 - c p)) atTop (𝓝 (C c)) :=
  tendsto_atTop_iInf fun _ _ h => prod_anti c fun _ hp => mem_upto.mpr ((mem_upto.mp hp).trans h)

lemma C_eq (x : ℕ) : C c = R c x * ∏ p ∈ upto x, (1 - c p) := by
  refine tendsto_nhds_unique (C_tendsto c) ?_
  rw [mul_comm]
  refine (ENNReal.Tendsto.const_mul (R_tendsto c x)
    (.inr (ENNReal.prod_ne_top fun p _ => by finiteness))).congr' ?_
  filter_upwards [eventually_ge_atTop x] with y hy using prod_upto hy _

lemma R_le_one (x : ℕ) : R c x ≤ 1 := (iInf_le _ 0).trans (prod_le_one fun _ _ => tsub_le_self)

variable {c} (fin : ∑' p, c p ≠ ∞)

include fin in
lemma R_one : Tendsto (R c) atTop (𝓝 1) := by
  have tail := (ENNReal.tendsto_tsum_compl_atTop_zero fin).comp upto_atTop
  have low := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) tail (.inl (by simp))
  rw [tsub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun x => ?_) (R_le_one c)
  refine le_iInf fun y => tsub_le_iff_right.mpr ((one_le_prod_add (window x y) c).trans ?_)
  gcongr
  have disj : ∀ p ∈ window x y, p ∉ upto x := fun p hp => by
    simp only [mem_window, mem_upto] at hp ⊢; omega
  calc ∑ p ∈ window x y, c p
      = ∑ p ∈ (window x y).subtype (· ∉ upto x), c p := (sum_subtype_of_mem c disj).symm
    _ ≤ _ := sum_le_tsum _

include fin in
lemma C_pos (lt : ∀ p, c p < 1) : 0 < C c := by
  obtain ⟨x, hx⟩ := ((R_one fin).eventually (lt_mem_nhds one_pos)).exists
  rw [C_eq c x]
  exact ENNReal.mul_pos hx.ne' (prod_ne_zero_iff.mpr fun p _ => (tsub_pos_of_lt (lt p)).ne')

variable (c) in
/-- The product of the powers `c p ^ v p n` over the primes `p` that divide `n`. -/
def W (n : ℕ+) : ℝ≥0∞ := ∏ p ∈ (n : ℕ).primeFactors.subtype Nat.Prime, c p ^ v p n

lemma W_eq {J : Finset Nat.Primes} {n : ℕ+} (h : n ∈ smooth J) :
    W c n = ∏ p ∈ J, c p ^ v p n := by
  refine prod_subset (fun p hp => h p ?_) fun p _ hp => ?_
  · exact Nat.dvd_of_mem_primeFactors (mem_subtype.mp hp)
  · rw [(v_zero p n).mpr fun dvd => hp (mem_subtype.mpr
      (Nat.mem_primeFactors.mpr ⟨p.2, dvd, n.ne_zero⟩)), pow_zero]

/-- The numbers with the exponents `k p` for `p` in `F`. -/
def fixed (F : Finset Nat.Primes) (k : Nat.Primes → ℕ) : Set ℕ+ := {n | ∀ p ∈ F, v p n = k p}

variable (lt : ∀ p, c p < 1)

include lt in
/-- The weights of the numbers with these exponents whose prime factors are at most `x`. For an
empty `F` this is the sum in Step 4, in general the one in Step 5. -/
lemma partial_sum (F : Finset Nat.Primes) (k : Nat.Primes → ℕ) {x : ℕ} (hx : F ⊆ upto x) :
    ∑' n, (smooth (upto x)).indicator ((fixed F k).indicator fun n => C c * W c n) n =
      R c x * ∏ p ∈ F, (1 - c p) * c p ^ k p := by
  classical
  let f (p : Nat.Primes) (j : ℕ) : ℝ≥0∞ := if p ∈ F → j = k p then c p ^ j else 0
  have terms (n : ℕ+) : (smooth (upto x)).indicator ((fixed F k).indicator fun n => C c * W c n) n
      = C c * (smooth (upto x)).indicator (fun n => ∏ p ∈ upto x, f p (v p n)) n := by
    by_cases hn : n ∈ smooth (upto x)
    swap
    · simp [hn]
    rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn]
    by_cases hf : n ∈ fixed F k
    · rw [Set.indicator_of_mem hf, W_eq hn]
      congr 1
      exact prod_congr rfl fun p _ => (ite_eq_left fun h => hf p h).symm
    · rw [Set.indicator_of_notMem hf]
      simp only [fixed, Set.mem_ofPred_eq, not_forall] at hf
      obtain ⟨p, hp, ne⟩ := hf
      rw [prod_eq_zero (hx hp) (ite_eq_right fun h => ne (h hp)), mul_zero]
  simp_rw [terms]
  rw [ENNReal.tsum_mul_left, smooth_sum, C_eq c x, mul_assoc, ← prod_mul_distrib]
  congr 1
  rw [← prod_subset hx (f := fun p => (1 - c p) * ∑' j, f p j)]
  · refine prod_congr rfl fun p hp => ?_
    rw [tsum_eq_single (k p) fun j hj => ite_eq_right fun h => hj (h hp)]
    simp
  · intro p _ hp
    simp only [f, hp, false_imp_iff, ite_true]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.mul_inv_cancel (tsub_pos_of_lt (lt p)).ne' (by finiteness)

include lt fin in
/-- The limit for `x → ∞`: each positive integer is among the numbers in question if `x` is large. -/
lemma whole_sum (F : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    ∑' n, (fixed F k).indicator (fun n => C c * W c n) n = ∏ p ∈ F, (1 - c p) * c p ^ k p := by
  classical
  set g := (fixed F k).indicator fun n => C c * W c n
  set Q := ∏ p ∈ F, (1 - c p) * c p ^ k p with hQ
  have large : ∀ᶠ x in atTop, F ⊆ upto x := upto_atTop.eventually_ge_atTop F
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    obtain ⟨x, hx, hs⟩ := (large.and (eventually_ge_atTop (s.sup fun n => (n : ℕ)))).exists
    calc ∑ n ∈ s, g n = ∑ n ∈ s, (smooth (upto x)).indicator g n := by
          refine sum_congr rfl fun n hn => (Set.indicator_of_mem (fun p dvd => ?_) _).symm
          exact mem_upto.mpr ((Nat.le_of_dvd n.pos dvd).trans
            ((le_sup (f := fun n : ℕ+ => (n : ℕ)) hn).trans hs))
      _ ≤ ∑' n, (smooth (upto x)).indicator g n := sum_le_tsum _
      _ = R c x * Q := partial_sum lt F k hx
      _ ≤ Q := mul_le_of_le_one_left' (R_le_one c x)
  · have lim := ENNReal.Tendsto.mul_const (b := Q) (R_one fin) (.inl one_ne_zero)
    rw [one_mul] at lim
    refine le_of_tendsto lim ?_
    filter_upwards [large] with x hx
    rw [hQ, ← partial_sum lt F k hx]
    exact tsum_le_tsum fun n => Set.indicator_le_self _ _ n

/-- The weights `P(n) = C ∏ c p ^ v p n` have the sum one. -/
def law (fin : ∑' p, c p ≠ ∞) (lt : ∀ p, c p < 1) : Space ℕ+ where
  w n := C c * W c n
  total := by simpa [fixed] using whole_sum fin lt ∅ 0

/-! ## Step 5. The exponents -/

lemma joint (F : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    P (law fin lt) {n | ∀ p ∈ F, v p n = k p} = ∏ p ∈ F, (1 - c p) * c p ^ k p :=
  whole_sum fin lt F k

lemma single (p : Nat.Primes) (j : ℕ) :
    P (law fin lt) {n | v p n = j} = (1 - c p) * c p ^ j := by
  simpa using joint fin lt {p} fun _ => j

lemma independent : IndepFamily (law fin lt) v := by
  classical
  intro J x
  have := joint fin lt J fun p => if h : p ∈ J then x ⟨p, h⟩ else 0
  rw [← prod_coe_sort J fun p => (1 - c p) * c p ^ (if h : p ∈ J then x ⟨p, h⟩ else 0)] at this
  convert this using 1
  · congr 1; ext n
    exact ⟨fun h p hp => by rw [dite_eq_left hp]; exact h ⟨p, hp⟩,
      fun h i => by have := h i i.2; rwa [dite_eq_left i.2] at this⟩
  · refine prod_congr rfl fun i _ => ?_
    rw [single, dite_eq_left i.2]

lemma divides (p : Nat.Primes) : P (law fin lt) (divs p) = c p := by
  have e : (divs p)ᶜ = {n | v p n = 0} := by ext n; exact (v_zero p n).symm
  have h := P_compl (law fin lt) (divs p)
  rw [e, single, pow_zero, mul_one] at h
  rw [ENNReal.eq_sub_of_add_eq (by finiteness) h]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (lt p).le

end weights

/-- `prob.independence.prime-chances.proof`. A probability on the positive integers is a
`Space ℕ+`, and `divs p` is the event that `p` divides the number.
(a) If these events are independent, the sum of their chances is finite.
(b) If they are independent, their chances are not all `1 / p`.
(c) For real numbers `0 ≤ c p < 1` with a finite sum there is a probability for which the exponents
of all primes are independent, with `P(v p = k) = (1 - c p) * c p ^ k`, and `p` divides the number
with the chance `c p`. -/
theorem prime_chances :
    (∀ μ : Space ℕ+, DivIndep μ → Summable fun p : Nat.Primes => (P μ (divs p)).toReal) ∧
    (∀ μ : Space ℕ+, DivIndep μ →
      ¬ ∀ p : Nat.Primes, P μ (divs p) = 1 / ((p : ℕ) : ℝ≥0∞)) ∧
    ∀ c : Nat.Primes → ℝ, (∀ p, 0 ≤ c p) → (∀ p, c p < 1) → Summable c →
      ∃ μ : Space ℕ+, IndepFamily μ v ∧
        (∀ p k, (P μ {n | v p n = k}).toReal = (1 - c p) * c p ^ k) ∧
        ∀ p, (P μ (divs p)).toReal = c p := by
  refine ⟨fun μ h => part_a h, fun μ h => part_b h, fun c nonneg lt sum => ?_⟩
  have fin : ∑' p, ENNReal.ofReal (c p) ≠ ∞ := sum.tsum_ofReal_ne_top
  have lt' (p : Nat.Primes) : ENNReal.ofReal (c p) < 1 := ENNReal.ofReal_lt_one.mpr (lt p)
  refine ⟨law fin lt', independent fin lt', fun p k => ?_, fun p => ?_⟩
  · rw [single, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le (lt' p).le (by simp), ENNReal.toReal_ofReal (nonneg p),
      ENNReal.toReal_one]
  · rw [divides, ENNReal.toReal_ofReal (nonneg p)]

end Arche.Lessons.Next.N12Independence.PrimeChances
