import Mathlib

noncomputable section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
namespace Arche.Lessons.ArithmeticFunctions.IrreducibleCount

variable (F : Type*) [Field F] [Fintype F]
local notation "q" => Fintype.card F

def M (d : ℕ) : Finset F[X] :=
  let e := (monicEquivDegreeLT (R := F) d).trans (degreeLTEquiv F d).toEquiv
  letI := Fintype.ofEquiv _ e.symm
  univ.map (Function.Embedding.subtype (fun P : F[X] => P.Monic ∧ P.natDegree = d))

@[simp] lemma memM (d : ℕ) (P : F[X]) : P ∈ M F d ↔ P.Monic ∧ P.natDegree = d := by
  simp [M]

lemma cardM (d : ℕ) : (M F d).card = q ^ d := by
  let := Fintype.ofEquiv _ ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv).symm
  unfold M
  rw [card_map, card_univ, Fintype.card_congr
    ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv)]
  simp

def I (d : ℕ) := (M F d).filter Irreducible
def N (d : ℕ) := (I F d).card

@[simp] lemma memI (d : ℕ) (P : F[X]) :
    P ∈ I F d ↔ (P.Monic ∧ P.natDegree = d) ∧ Irreducible P := by simp [I]

lemma finiteI (d : ℕ) :
    {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P}.Finite ∧
    N F d = Set.ncard {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P} := by
  have h : {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P} = ↑(I F d) :=
    Set.ext fun P => (memI F d P).symm
  rw [h, Set.ncard_coe_finset]
  exact ⟨(I F d).finite_toSet, rfl⟩

-- Step 1. Multiplication is a bijection from the complementary degree.
lemma multiples {P : F[X]} (hp : P.Monic) (n j : ℕ) :
    #{f ∈ M F n | P ^ j ∣ f} =
      if j * P.natDegree ≤ n then q ^ (n - j * P.natDegree) else 0 := by
  have hj := hp.pow j
  split_ifs with h
  · rw [← cardM]
    symm
    apply card_bij (fun A _ => P ^ j * A)
    · intro A ha
      obtain ⟨hm, hd⟩ := (memM F _ _).mp ha
      exact mem_filter.mpr ⟨(memM F _ _).mpr ⟨hj.mul hm, by
        rw [natDegree_mul hj.ne_zero hm.ne_zero, hp.natDegree_pow, hd, Nat.add_sub_of_le h]⟩,
        dvd_mul_right _ _⟩
    · exact fun _ _ _ _ e => mul_left_cancel₀ hj.ne_zero e
    · intro f hf
      obtain ⟨hf, A, rfl⟩ := mem_filter.mp hf
      obtain ⟨hm, hd⟩ := (memM F _ _).mp hf
      have ha := hj.of_mul_monic_left hm
      rw [natDegree_mul hj.ne_zero ha.ne_zero, hp.natDegree_pow] at hd
      exact ⟨A, (memM F _ _).mpr ⟨ha, by omega⟩, rfl⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro f hf
    obtain ⟨hf, dv⟩ := mem_filter.mp hf
    obtain ⟨hm, hd⟩ := (memM F _ _).mp hf
    have := natDegree_le_of_dvd dv hm.ne_zero
    rw [hp.natDegree_pow, hd] at this
    exact h this

def v (P f : F[X]) := (normalizedFactors f).count P

omit [Fintype F] in
lemma layers {P f : F[X]} (hp : P.Monic) (hi : Irreducible P) (hf : f.Monic) (j : ℕ) :
    P ^ j ∣ f ↔ j ≤ v F P f := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hf.ne_zero,
    hp.normalize_eq_self, ENat.natCast_le_natCast]
  rfl

-- Step 2a. Sum degrees with multiplicity, grouped by degree.
lemma degreeSum {n : ℕ} {f : F[X]} (hf : f ∈ M F n) :
    n = ∑ d ∈ Icc 1 n, ∑ P ∈ I F d, d * v F P f := by
  obtain ⟨hm, hd⟩ := (memM F _ _).mp hf
  let t := (normalizedFactors f).toFinset
  have mem (P : F[X]) : P ∈ t ↔ Irreducible P ∧ P.Monic ∧ P ∣ f := by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hm.ne_zero]
  have maps (P) (hp : P ∈ t) : P.natDegree ∈ Icc 1 n := by
    obtain ⟨hi, _, dv⟩ := (mem P).mp hp
    exact mem_Icc.mpr ⟨Irreducible.natDegree_pos hi, hd ▸ natDegree_le_of_dvd dv hm.ne_zero⟩
  have nz : 0 ∉ normalizedFactors f := fun h =>
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp h).1.ne_zero rfl
  have e := natDegree_multiset_prod _ nz
  rw [prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self, hd, sum_multiset_map_count,
    ← sum_fiberwise_of_maps_to maps] at e
  refine e.trans ?_
  refine sum_congr rfl fun d _ => ?_
  have sub : t.filter (fun P => P.natDegree = d) ⊆ I F d := by
    intro P h
    obtain ⟨hp, hd'⟩ := mem_filter.mp h
    exact (memI F _ _).mpr ⟨⟨((mem P).mp hp).2.1, hd'⟩, ((mem P).mp hp).1⟩
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_congr rfl fun P h => ?_
    rw [(mem_filter.mp h).2, smul_eq_mul, mul_comm]
    rfl
  · intro P hp h
    have ht : P ∉ t := fun ht => h (mem_filter.mpr ⟨ht, ((memI F _ _).mp hp).1.2⟩)
    simp [v, Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ht)]

-- Step 2b. Replace the exponent by its layers indexed by m = jd.
lemma reindex {n d : ℕ} {P f : F[X]} (hp : P ∈ I F d) (hf : f ∈ M F n) :
    d * v F P f = ∑ m ∈ Icc 1 n,
      if d ∈ m.divisors then (if P ^ (m / d) ∣ f then d else 0) else 0 := by
  obtain ⟨⟨hm, hd⟩, hi⟩ := (memI F _ _).mp hp
  obtain ⟨ha, he⟩ := (memM F _ _).mp hf
  have pos := hd ▸ Irreducible.natDegree_pos hi
  have bound := natDegree_le_of_dvd ((layers F hm hi ha (v F P f)).mpr le_rfl) ha.ne_zero
  rw [hm.natDegree_pow, hd, he] at bound
  simp_rw [← sum_filter]
  have e : d * v F P f = ∑ _j ∈ Icc 1 (v F P f), d := by simp [Nat.card_Icc, mul_comm]
  rw [e]
  apply sum_bij (fun j _ => j * d)
  · intro j hj
    obtain ⟨lo, up⟩ := mem_Icc.mp hj
    have h : 0 < j * d := Nat.mul_pos lo pos
    rw [mem_filter, mem_filter, Nat.mem_divisors, mem_Icc, Nat.mul_div_cancel _ pos,
      layers F hm hi ha]
    exact ⟨⟨⟨h, (Nat.mul_le_mul_right _ up).trans bound⟩, dvd_mul_left _ _, h.ne'⟩, up⟩
  · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_right pos eq
  · intro m h
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, layers F hm hi ha] at h
    exact ⟨m / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1.1.1 h.1.2.1) pos, h.2⟩,
      Nat.div_mul_cancel h.1.2.1⟩
  · intros; rfl

def s (m : ℕ) := ∑ d ∈ m.divisors, d * N F d

lemma total (n : ℕ) :
    n * q ^ n = ∑ m ∈ Icc 1 n, s F m * q ^ (n - m) := by
  have per (f) (hf : f ∈ M F n) :
      n = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, ∑ P ∈ I F d,
        if P ^ (m / d) ∣ f then d else 0 := by
    refine (degreeSum F hf).trans ?_
    have e : (∑ d ∈ Icc 1 n, ∑ P ∈ I F d, d * v F P f) =
        ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 n, ∑ P ∈ I F d,
          if d ∈ m.divisors then (if P ^ (m / d) ∣ f then d else 0) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm (s := Icc 1 n)]
      exact sum_congr rfl fun P hp => reindex F hp hf
    rw [e, sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have eq : (Icc 1 n).filter (fun d => d ∈ m.divisors) = m.divisors := by
      ext d
      rw [mem_filter, and_iff_right_iff_imp]
      intro h
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
        (Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.mem_divisors.mp h).1).trans (mem_Icc.mp hm).2⟩
    conv => rhs; arg 1; rw [← eq]
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ∈ m.divisors <;> simp [h]
  have e : n * q ^ n = ∑ _f ∈ M F n, n := by simp [cardM, mul_comm]
  refine e.trans ((sum_congr rfl per).trans ?_)
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm, s, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  have dv := (Nat.mem_divisors.mp hd).1
  have sm : m ≤ n := (mem_Icc.mp hm).2
  calc
    _ = ∑ _P ∈ I F d, q ^ (n - m) * d := by
      refine sum_congr rfl fun P hp => ?_
      obtain ⟨⟨h, rfl⟩, _⟩ := (memI F _ _).mp hp
      rw [← sum_filter, sum_const, multiples F h, Nat.div_mul_cancel dv, smul_eq_mul]
      simp [sm]
    _ = _ := by simp [N]; ring

-- Step 3. The zero equation makes the same subtraction valid at one.
lemma divisorCount (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * N F d) = q ^ n := by
  obtain _ | k := n
  · omega
  have prev := congrArg (· * q) (total F k)
  simp only [sum_mul, mul_assoc, ← pow_succ] at prev
  have cur := total F (k+1)
  rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one, Nat.succ_mul] at cur
  have cancel : (∑ m ∈ Icc 1 k, s F m * q ^ (k + 1 - m)) = k * q ^ (k+1) := by
    refine Eq.trans ?_ prev.symm
    refine sum_congr rfl fun m hm => ?_
    rw [show k + 1 - m = k - m + 1 by have := mem_Icc.mp hm; omega]
  rw [cancel] at cur
  exact (Nat.add_left_cancel cur).symm

/-- nt.functions.irreducible-count.proof-count-the-factors-of-all-polynomials. Divisor count, integer inversion and rational formula. -/
theorem formula (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * N F d) = q ^ n ∧
    (n : ℤ) * N F n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (q : ℤ) ^ (n / d) ∧
    (N F n : ℚ) = 1 / (n : ℚ) *
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (q : ℚ) ^ (n / d) := by
  have h : ∀ m : ℕ, m > 0 → (m.divisors.sum (fun d : ℕ => (d : ℤ) * N F d)) = (q : ℤ) ^ m := by
    intro m hm
    exact_mod_cast divisorCount F m hm
  have e := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h n hn
  simp only [Int.cast_id] at e
  rw [Nat.sum_divisorsAntidiagonal (fun d j => ArithmeticFunction.moebius d * (q : ℤ) ^ j)] at e
  refine ⟨divisorCount F n hn, e.symm, ?_⟩
  rw [one_div, ← div_eq_inv_mul, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast e.symm

-- Proper divisors contribute at most the initial geometric sum.
lemma upper (n : ℕ) (hn : 0 < n) : n * N F n ≤ q ^ n := by
  rw [← divisorCount F n hn]
  exact single_le_sum (f := fun d => d * N F d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

lemma bounds (n : ℕ) (hn : 0 < n) :
    q ^ n < n * N F n + 2 * q ^ (n / 2) ∧ n * N F n ≤ q ^ n := by
  have geo (k : ℕ) : (∑ d ∈ Icc 1 k, q ^ d) < 2 * q ^ k := by
    have hq : 2 ≤ q := Fintype.one_lt_card
    have identity (j : ℕ) :
        (∑ d ∈ Icc 1 j, q ^ d) * (q - 1) + q = q ^ (j+1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_Icc_succ_top (by omega), add_mul, add_right_comm, ih,
          pow_succ q (j+1), ← mul_one_add, Nat.add_sub_of_le (by omega : 1 ≤ q)]
    apply (Nat.mul_lt_mul_right (show 0 < q - 1 by omega)).mp
    calc
      _ < q ^ (k+1) := by rw [← identity]; omega
      _ ≤ _ := by
        rw [pow_succ', mul_right_comm 2]
        exact Nat.mul_le_mul_right _ (by omega)
  have sub : n.properDivisors ⊆ Icc 1 (n / 2) := by
    intro d hd
    have pos := Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors hd)
    have h := (Nat.le_div_iff_mul_le pos).mp (Nat.one_lt_div_of_mem_properDivisors hd)
    exact mem_Icc.mpr ⟨pos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)⟩
  have small : (∑ d ∈ n.properDivisors, d * N F d) < 2 * q ^ (n / 2) :=
    lt_of_le_of_lt (sum_le_sum fun d hd => upper F d (mem_Icc.mp (sub hd)).1)
      (lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)) (geo _))
  refine ⟨?_, upper F n hn⟩
  rw [← divisorCount F n hn, ← Nat.insert_self_properDivisors hn.ne',
    sum_insert Nat.self_notMem_properDivisors]
  exact Nat.add_lt_add_left small _

lemma existsI (n : ℕ) (hn : 0 < n) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P := by
  have h : 2 * q ^ (n / 2) ≤ q ^ n := by
    calc
      _ ≤ q * q ^ (n / 2) := Nat.mul_le_mul_right _ Fintype.one_lt_card
      _ = q ^ (n / 2 + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have pos : 0 < N F n := by
    have := (bounds F n hn).1
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at this
    omega
  obtain ⟨P, hp⟩ := card_pos.mp pos
  obtain ⟨⟨hm, hd⟩, hi⟩ := (memI F n P).mp hp
  exact ⟨P, hm, hd, hi⟩

open Filter Topology
lemma ratio (n : ℕ) (hn : 0 < n) :
    1 - 2 * ((q : ℝ) ^ (-1 / 2 : ℝ)) ^ n ≤ (n : ℝ) * N F n / (q : ℝ) ^ n ∧
    (n : ℝ) * N F n / (q : ℝ) ^ n ≤ 1 := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have pos : 0 < (q : ℝ) ^ n := by positivity
  obtain ⟨lo, hi⟩ := bounds F n hn
  rw [le_div_iff₀ pos, div_le_iff₀ pos, one_mul]
  refine ⟨?_, by exact_mod_cast hi⟩
  have l : (q : ℝ) ^ n < (n : ℝ) * N F n + 2 * (q : ℝ) ^ (n / 2) := by exact_mod_cast lo
  have err : (q : ℝ) ^ (n / 2) ≤ ((q : ℝ) ^ (-1 / 2 : ℝ)) ^ n * (q : ℝ) ^ n := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_add (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have a : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    linarith
  linarith

/-- x.nt.functions.irreducible-in-every-degree.solution. Bounds, existence and asymptotic. -/
theorem solution :
    (∀ n : ℕ, 0 < n →
      ((q : ℤ) ^ n - 2 * (q : ℤ) ^ (n / 2) < (n : ℤ) * N F n ∧ n * N F n ≤ q ^ n) ∧
      ∃ P : F[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * N F n / (q : ℝ) ^ n) atTop (𝓝 1) := by
  constructor
  · intro n hn
    refine ⟨⟨?_, upper F n hn⟩, existsI F n hn⟩
    rw [sub_lt_iff_lt_add]
    exact_mod_cast (bounds F n hn).1
  · have hq : (1 : ℝ) < q := by exact_mod_cast (Fintype.one_lt_card (α := F))
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num : (-1 / 2 : ℝ) < 0))
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 2)
    rw [mul_zero, sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (eventually_atTop.2 ⟨1, fun n hn => (ratio F n hn).1⟩)
      (eventually_atTop.2 ⟨1, fun n hn => (ratio F n hn).2⟩)

end Arche.Lessons.ArithmeticFunctions.IrreducibleCount



