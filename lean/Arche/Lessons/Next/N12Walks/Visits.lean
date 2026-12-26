import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# The number of visits of a walk on a countable group

`s 0, s 1, …` are independent random elements of a countable group `G` with the same law, on any
probability space. The walk is at `pos x n = x 0 * x 1 * ⋯ * x (n - 1)` after `n` steps, where
`x i = s i ω`. All chances and means are numbers of `[0, ∞]`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Visits
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G]

/-! ## Walks and returns -/

/-- The place after `n` steps, if the steps are `x 0, x 1, …`. -/
def pos (x : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => pos x n * x n

/-- The time `n` is a return. -/
def IsReturn (x : ℕ → G) (n : ℕ) : Prop := 1 ≤ n ∧ pos x n = 1

/-- The time `n` is the first return. -/
def IsFirst (x : ℕ → G) (n : ℕ) : Prop := IsReturn x n ∧ ∀ m < n, ¬ IsReturn x m

/-- The time `n` is the `k`-th return: there are `k - 1` returns before it. -/
def IsKth (k : ℕ) (x : ℕ → G) (n : ℕ) : Prop :=
  IsReturn x n ∧ Nat.count (IsReturn x) n + 1 = k

/-- The later places come from the later steps in the same way. -/
lemma pos_add (x : ℕ → G) (j i : ℕ) : pos x (j + i) = pos x j * pos (fun i => x (j + i)) i := by
  induction i with
  | zero => simp [pos]
  | succ i ih => rw [← add_assoc, pos, ih, pos, mul_assoc]

lemma pos_congr {x y : ℕ → G} {n : ℕ} (h : ∀ i < n, x i = y i) : pos x n = pos y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pos, pos, ih fun i hi => h i (by omega), h n (by omega)]

lemma isReturn_congr {x y : ℕ → G} {n m : ℕ} (h : ∀ i < n, x i = y i) (hm : m ≤ n) :
    IsReturn x m ↔ IsReturn y m := by
  rw [IsReturn, IsReturn, pos_congr fun i hi => h i (by omega)]

lemma isKth_congr (k : ℕ) {x y : ℕ → G} {n : ℕ} (h : ∀ i < n, x i = y i) :
    IsKth k x n ↔ IsKth k y n := by
  have : Nat.count (IsReturn x) n = Nat.count (IsReturn y) n := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr fun m hm => isReturn_congr h (Finset.mem_range.1 hm).le
  rw [IsKth, IsKth, this, isReturn_congr h le_rfl]

lemma isKth_one (x : ℕ → G) (n : ℕ) : IsKth 1 x n ↔ IsFirst x n := by
  simp only [IsKth, IsFirst, Nat.count_eq_card_filter_range, Nat.add_eq_right,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]

/-- The `k`-th return happens at one time at most. -/
lemma isKth_unique {k : ℕ} {x : ℕ → G} {m n : ℕ} (hm : IsKth k x m) (hn : IsKth k x n) : m = n :=
  Nat.count_injective hm.1 hn.1 (by have := hm.2; have := hn.2; omega)

/-- There are at least `k ≥ 1` returns if and only if there is a `k`-th one. -/
lemma le_returns_iff {k : ℕ} (hk : 1 ≤ k) (x : ℕ → G) :
    (k : ℕ∞) ≤ {n | IsReturn x n}.encard ↔ ∃ n, IsKth k x n := by
  constructor
  · intro h
    have key : ∀ hf : {n | IsReturn x n}.Finite, k - 1 < hf.toFinset.card := by
      intro hf
      rw [hf.encard_eq_coe_toFinset_card] at h
      have : k ≤ hf.toFinset.card := by exact_mod_cast h
      omega
    exact ⟨Nat.nth (IsReturn x) (k - 1), Nat.nth_mem _ key, by rw [Nat.count_nth key]; omega⟩
  · rintro ⟨n, hn, c⟩
    have sub : (((Finset.range (n + 1)).filter (IsReturn x) : Finset ℕ) : Set ℕ) ⊆
        {n | IsReturn x n} := fun m hm => (Finset.mem_filter.1 hm).2
    refine le_trans (le_of_eq ?_) (encard_le_encard sub)
    rw [encard_coe_eq_coe_finsetCard, ← Nat.count_eq_card_filter_range, Nat.count_succ,
      ite_eq_left hn, c]

/-- The return number `k + 1` happens at the time `n` if and only if the `k`-th happens at some
time `j < n`, and the walk from there on has its first return after `n - j` steps. -/
lemma isKth_succ {k : ℕ} (hk : 1 ≤ k) (x : ℕ → G) (n : ℕ) :
    IsKth (k + 1) x n ↔
      ∃ j < n, IsKth k x j ∧ IsFirst (fun i => x (j + i)) (n - j) := by
  have shift {j : ℕ} (hj : pos x j = 1) (i : ℕ) (hi : 1 ≤ i) :
      IsReturn (fun i => x (j + i)) i ↔ IsReturn x (j + i) := by
    rw [IsReturn, IsReturn, pos_add, hj, one_mul]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨hi, h.2⟩⟩
  constructor
  · rintro ⟨hn, c⟩
    obtain ⟨j, hj⟩ := (le_returns_iff hk x).1 (le_trans (by exact_mod_cast Nat.le_succ k)
      ((le_returns_iff (by omega) x).2 ⟨n, hn, c⟩))
    have jn : j < n := by
      by_contra h
      have := Nat.count_monotone (IsReturn x) (not_lt.1 h)
      have := hj.2; omega
    refine ⟨j, jn, hj, (shift hj.1.2 _ (by omega)).2 (by rwa [Nat.add_sub_cancel' jn.le]), ?_⟩
    intro m hm r
    have r' := (shift hj.1.2 m r.1).1 r
    have a := Nat.count_strict_mono (p := IsReturn x) hj.1 (show j < j + m by have := r.1; omega)
    have b := Nat.count_strict_mono (p := IsReturn x) r' (show j + m < n by omega)
    have := hj.2; omega
  · rintro ⟨j, jn, hj, r, none⟩
    have r' := (shift hj.1.2 _ (by omega)).1 r
    rw [Nat.add_sub_cancel' jn.le] at r'
    refine ⟨r', ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - j - 1, by omega⟩
    have z : Nat.count (fun i => IsReturn x (j + 1 + i)) d = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi q
      have := Finset.mem_range.1 hi
      refine none (1 + i) (by omega) ((shift hj.1.2 _ (by omega)).2 (by rwa [← add_assoc]))
    rw [Nat.count_add, z, Nat.count_succ, ite_eq_left hj.1]
    have := hj.2; omega

/-- If the walk is at home at the time `n ≥ 1`, there is a first return `j ≤ n`. -/
lemma home_iff {n : ℕ} (hn : 1 ≤ n) (x : ℕ → G) :
    pos x n = 1 ↔ ∃ j ∈ Finset.Icc 1 n, IsFirst x j ∧ pos x (j + (n - j)) = 1 := by
  constructor
  · intro h
    have e : ∃ j, IsReturn x j := ⟨n, hn, h⟩
    refine ⟨Nat.find e, Finset.mem_Icc.2 ⟨(Nat.find_spec e).1, Nat.find_min' e ⟨hn, h⟩⟩,
      ⟨Nat.find_spec e, fun m hm => Nat.find_min e hm⟩, ?_⟩
    rwa [Nat.add_sub_cancel' (Nat.find_min' e ⟨hn, h⟩)]
  · rintro ⟨j, hj, -, h⟩
    rwa [Nat.add_sub_cancel' (Finset.mem_Icc.1 hj).2] at h

/-! ## Step 1: cut at a return -/

variable [MeasurableSpace Ω]

/-- The steps are independent and have the same law. -/
structure Steps [MeasurableSpace G] (P : Measure Ω) (s : ℕ → Ω → G) : Prop where
  meas : ∀ i, Measurable (s i)
  indep : iIndepFun s P
  law : ∀ i, IdentDistrib (s i) (s 0) P P

/-- A property of the sequence that depends on the first `n` entries only. -/
lemma exists_finite {n : ℕ} {A : (ℕ → G) → Prop} (hA : DependsOn A (Iio n)) :
    ∃ A' : Set (Fin n → G), ∀ x, A x ↔ (fun i : Fin n => x i) ∈ A' := by
  refine ⟨{y | A fun i => if h : i < n then y ⟨i, h⟩ else 1}, fun x => ?_⟩
  exact iff_of_eq (hA fun i hi => by simp [mem_Iio.1 hi])

variable [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  {P : Measure Ω} {s : ℕ → Ω → G}

lemma measurable_event (h : ∀ i, Measurable (s i)) {n : ℕ} {A : (ℕ → G) → Prop}
    (hA : DependsOn A (Iio n)) : MeasurableSet {ω | A fun i => s i ω} := by
  obtain ⟨A', e⟩ := exists_finite hA
  simp_rw [e]
  have m : Measurable fun ω (i : Fin n) => s i ω := .of_eval fun i => h i
  exact m A'.to_countable.measurableSet

omit [Group G] [Countable G] [MeasurableSingletonClass G] in
/-- What the `m` steps after the first `j` do is independent of the first `j`. -/
lemma later_indep (h : Steps P s) (j m : ℕ) :
    IndepFun (fun ω (i : Fin j) => s i ω) (fun ω (i : Fin m) => s (j + i) ω) P := by
  have k := h.indep.indepFun_finset (Finset.range j) (Finset.Ico j (j + m))
    (by rw [Finset.disjoint_left]; intro a; simp; omega) h.meas
  exact k.comp (φ := fun (y : Finset.range j → G) (i : Fin j) => y ⟨i, by simp⟩)
    (ψ := fun (y : Finset.Ico j (j + m) → G) (i : Fin m) => y ⟨j + i, by simp⟩)
    (.of_eval fun i => measurable_pi_apply _) (.of_eval fun i => measurable_pi_apply _)

omit [Group G] [Countable G] [MeasurableSingletonClass G] in
/-- The `m` steps after the first `j` have the same law as the first `m` steps. -/
lemma later_law (h : Steps P s) (j m : ℕ) :
    IdentDistrib (fun ω (i : Fin m) => s (j + i) ω) (fun ω (i : Fin m) => s i ω) P P :=
  IdentDistrib.pi (fun i => (h.law _).trans (h.law _).symm)
    (h.indep.precomp (g := fun i : Fin m => j + (i : ℕ)) fun a b e => Fin.ext (by simpa using e))
    (h.indep.precomp (g := fun i : Fin m => (i : ℕ)) Fin.val_injective)

/-- Step 1. The event `A` is determined by the first `j` steps and implies that the walk is at home
after them, and `B` is a property of the places at the times `1, …, m`. -/
theorem cut (h : Steps P s) (j m : ℕ) {A B : (ℕ → G) → Prop} (hA : DependsOn A (Iio j))
    (home : ∀ x, A x → pos x j = 1) (hB : DependsOn B (Icc 1 m)) :
    P {ω | A (fun i => s i ω) ∧ B fun i => pos (fun i => s i ω) (j + i)} =
      P {ω | A fun i => s i ω} * P {ω | B fun i => pos (fun i => s i ω) i} := by
  -- the places at the times `1, …, m` are made from the first `m` steps
  have hC : DependsOn (fun x : ℕ → G => B fun i => pos x i) (Iio m) := fun x y e =>
    hB fun i hi => pos_congr fun a ha => e a (lt_of_lt_of_le ha hi.2)
  obtain ⟨A', eA⟩ := exists_finite hA
  obtain ⟨C', eC⟩ := exists_finite hC
  have one : {ω | A (fun i => s i ω) ∧ B fun i => pos (fun i => s i ω) (j + i)} =
      (fun ω (i : Fin j) => s i ω) ⁻¹' A' ∩ (fun ω (i : Fin m) => s (j + i) ω) ⁻¹' C' := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine Iff.trans (and_congr_right fun a => ?_)
      (and_congr (eA fun i => s i ω) (eC fun i => s (j + i) ω))
    simp only [pos_add, home _ a, one_mul]
  have mC : MeasurableSet C' := C'.to_countable.measurableSet
  rw [one, (later_indep h j m).measure_inter_preimage_eq_mul _ _ A'.to_countable.measurableSet mC,
    (later_law h j m).measure_mem_eq mC]
  congr 2
  · ext ω; exact (eA fun i => s i ω).symm
  · ext ω; exact (eC fun i => s i ω).symm

/-! ## The chances of the atom -/

/-- `u_n`, the chance to be at home after `n` steps. -/
def u (P : Measure Ω) (s : ℕ → Ω → G) (n : ℕ) : ℝ≥0∞ := P {ω | pos (fun i => s i ω) n = 1}

/-- `f_n`, the chance that `n` is the first return. -/
def f (P : Measure Ω) (s : ℕ → Ω → G) (n : ℕ) : ℝ≥0∞ := P {ω | IsFirst (fun i => s i ω) n}

/-- `F`, the chance that there is a return. -/
def F (P : Measure Ω) (s : ℕ → Ω → G) : ℝ≥0∞ := P {ω | ∃ n, IsReturn (fun i => s i ω) n}

/-- The chance that the `k`-th return happens at the time `n`. -/
def fk (P : Measure Ω) (s : ℕ → Ω → G) (k n : ℕ) : ℝ≥0∞ := P {ω | IsKth k (fun i => s i ω) n}

/-- `r_k`, the chance of at least `k` returns. -/
def r (P : Measure Ω) (s : ℕ → Ω → G) (k : ℕ) : ℝ≥0∞ :=
  P {ω | (k : ℕ∞) ≤ {n | IsReturn (fun i => s i ω) n}.encard}

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
lemma dep_kth (k n : ℕ) : DependsOn (fun x : ℕ → G => IsKth k x n) (Iio n) :=
  fun _ _ e => propext (isKth_congr k e)

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
lemma dep_first (n : ℕ) : DependsOn (fun x : ℕ → G => IsFirst x n) (Iio n) := by
  simpa only [isKth_one] using dep_kth (G := G) 1 n

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
lemma dep_home (n : ℕ) : DependsOn (fun x : ℕ → G => pos x n = 1) (Iio n) :=
  fun x y e => by simp only [pos_congr e]

/-- Part (a): add over the time `j` of the first return. -/
theorem renewal (h : Steps P s) {n : ℕ} (hn : 1 ≤ n) :
    u P s n = ∑ j ∈ Finset.Icc 1 n, f P s j * u P s (n - j) := by
  have e : {ω | pos (fun i => s i ω) n = 1} = ⋃ j ∈ Finset.Icc 1 n,
      {ω | IsFirst (fun i => s i ω) j ∧ pos (fun i => s i ω) (j + (n - j)) = 1} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact home_iff hn _
  rw [u, e, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have jn := Finset.mem_Icc.1 hj
    rcases eq_or_lt_of_le jn.2 with rfl | lt
    · -- the walk is at home after no further steps
      simp only [Nat.sub_self, add_zero, u, pos, f]
      have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
      rw [show {ω | IsFirst (fun i => s i ω) j ∧ pos (fun i => s i ω) j = 1} =
        {ω | IsFirst (fun i => s i ω) j} from ext fun ω => ⟨fun a => a.1, fun a => ⟨a, a.1.2⟩⟩]
      simp
    · exact cut h j (n - j) (dep_first j) (fun x a => a.1.2) (B := fun y => y (n - j) = 1)
        fun x y e => by simp only [e (n - j) ⟨by omega, le_rfl⟩]
  · intro i _ j _ ij
    refine disjoint_left.2 fun ω a b => ij ?_
    exact isKth_unique ((isKth_one _ _).2 a.1) ((isKth_one _ _).2 b.1)
  · intro j hj
    rw [Nat.add_sub_cancel' (Finset.mem_Icc.1 hj).2]
    exact (measurable_event h.meas (dep_first j)).inter (measurable_event h.meas (dep_home n))

/-! ## Step 2: the chance of many returns -/

/-- `f_n^{(k+1)} = ∑_{j<n} f_j^{(k)} f_{n-j}`. -/
lemma fk_succ (h : Steps P s) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    fk P s (k + 1) n = ∑ j ∈ Finset.range n, fk P s k j * f P s (n - j) := by
  -- the first return after `m` steps, read from the places
  let B (m : ℕ) (y : ℕ → G) : Prop := (1 ≤ m ∧ y m = 1) ∧ ∀ i < m, ¬ (1 ≤ i ∧ y i = 1)
  have hB (m : ℕ) : DependsOn (B m) (Icc 1 m) := fun x y e => propext <| by
    refine and_congr (and_congr_right fun a => by rw [e m ⟨a, le_rfl⟩]) ?_
    exact forall₂_congr fun i hi => not_congr (and_congr_right fun a => by rw [e i ⟨a, hi.le⟩])
  have e : {ω | IsKth (k + 1) (fun i => s i ω) n} = ⋃ j ∈ Finset.range n,
      {ω | IsKth k (fun i => s i ω) j ∧ B (n - j) fun i => pos (fun i => s i ω) (j + i)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_range]
    rw [isKth_succ hk]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun a => ?_
    simp only [B, pos_add, a.1.2, one_mul]
    rfl
  rw [fk, e, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun j _ => cut h j (n - j) (dep_kth k j) (fun x a => a.1.2) (hB _)
  · intro i _ j _ ij
    exact disjoint_left.2 fun ω a b => ij (isKth_unique a.1 b.1)
  · intro j hj
    refine (measurable_event h.meas (dep_kth k j)).inter
      (measurable_event h.meas (n := n) (A := fun x => B (n - j) fun i => pos x (j + i)) ?_)
    refine fun x y e => hB _ fun i hi => pos_congr fun a ha => e a ?_
    have := hi.2; have := Finset.mem_range.1 hj
    simp only [mem_Iio]; omega

/-- `r_k` is the sum over the time of the `k`-th return. -/
lemma r_eq (h : Steps P s) {k : ℕ} (hk : 1 ≤ k) : r P s k = ∑' n, fk P s k n := by
  have e : {ω | (k : ℕ∞) ≤ {n | IsReturn (fun i => s i ω) n}.encard} =
      ⋃ n, {ω | IsKth k (fun i => s i ω) n} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]; exact le_returns_iff hk _
  rw [r, e, measure_iUnion]
  · rfl
  · exact fun i j ij => disjoint_left.2 fun ω a b => ij (isKth_unique a b)
  · exact fun n => measurable_event h.meas (dep_kth k n)

lemma r_one (h : Steps P s) : r P s 1 = ∑' n, f P s n := by
  rw [r_eq h le_rfl]; simp only [fk, f, isKth_one]

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
lemma r_one_eq_F : r P s 1 = F P s := by
  simp only [r, F, Nat.cast_one, one_le_encard_iff_nonempty]; rfl

/-- `F = f_1 + f_2 + ⋯`. Here `f_0 = 0`. -/
lemma F_eq (h : Steps P s) : F P s = ∑' n, f P s n := by rw [← r_one_eq_F, r_one h]

/-- Add over all `n`; the order does not matter: `r_{k+1} = r_k F`. -/
lemma r_succ (h : Steps P s) {k : ℕ} (hk : 1 ≤ k) : r P s (k + 1) = r P s k * F P s := by
  have zero : f P s 0 = 0 := by simp [f, IsFirst, IsReturn]
  have inner (j : ℕ) : ∑' n, (if j < n then fk P s k j * f P s (n - j) else 0) =
      fk P s k j * F P s := by
    rw [F_eq h, ← ENNReal.tsum_mul_left, ← (add_right_injective j).tsum_eq]
    · refine tsum_congr fun i => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [zero]
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · intro n hn
      have : j < n := by by_contra c; exact hn (ite_eq_right c)
      exact ⟨n - j, Nat.add_sub_cancel' this.le⟩
  rw [r_eq h (by omega), r_eq h hk, ← ENNReal.tsum_mul_right]
  simp_rw [← inner]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [fk_succ h hk, tsum_eq_sum (s := Finset.range n) fun j hj => ite_eq_right (by simpa using hj)]
  exact Finset.sum_congr rfl fun j hj => (ite_eq_left (Finset.mem_range.1 hj)).symm

/-- The chance of at least `k` returns is `F ^ k`. -/
theorem r_pow (h : Steps P s) (k : ℕ) : r P s k = F P s ^ k := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [r]
  induction k, hk using Nat.le_induction with
  | base => rw [r_one_eq_F, pow_one]
  | succ k hk ih => rw [r_succ h hk, ih, pow_succ]

lemma measurable_returns (h : Steps P s) (k : ℕ) :
    MeasurableSet {ω | (k : ℕ∞) ≤ {n | IsReturn (fun i => s i ω) n}.encard} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [le_returns_iff hk, ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurable_event h.meas (dep_kth k n)

/-- The chance of infinitely many returns is the limit of `r_k`. -/
lemma tendsto_infinite (h : Steps P s) : Tendsto (fun k => F P s ^ k) atTop
    (𝓝 (P {ω | {n | IsReturn (fun i => s i ω) n}.Infinite})) := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have e : {ω | {n | IsReturn (fun i => s i ω) n}.Infinite} =
      ⋂ k : ℕ, {ω | (k : ℕ∞) ≤ {n | IsReturn (fun i => s i ω) n}.encard} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    rw [← encard_eq_top_iff, ENat.eq_top_iff_forall_ge]
  rw [e]
  simp_rw [← r_pow h]
  refine tendsto_measure_iInter_atTop (fun k => (measurable_returns h k).nullMeasurableSet) ?_
    ⟨0, measure_ne_top _ _⟩
  intro a b ab ω hω
  have ab' : (a : ℕ∞) ≤ b := by exact_mod_cast ab
  exact ab'.trans hω

theorem infinitely_often (h : Steps P s) (hF : F P s = 1) :
    ∀ᵐ ω ∂P, {n | IsReturn (fun i => s i ω) n}.Infinite := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have l := tendsto_infinite h
  simp only [hF, one_pow] at l
  have m : MeasurableSet {ω | {n | IsReturn (fun i => s i ω) n}.Infinite} := by
    simp_rw [← encard_eq_top_iff, ENat.eq_top_iff_forall_ge, ofPred_forall]
    exact MeasurableSet.iInter (measurable_returns h)
  exact (prob_compl_eq_zero_iff m).2 (tendsto_nhds_unique l tendsto_const_nhds)

theorem finitely_often (h : Steps P s) (hF : F P s < 1) :
    ∀ᵐ ω ∂P, {n | IsReturn (fun i => s i ω) n}.Finite := by
  have z := tendsto_nhds_unique (tendsto_infinite h) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hF)
  rw [ae_iff]; exact z

/-! ## Step 3: two ways to count -/

/-- `V`, the number of visits to the neutral element, the start included. -/
def V (s : ℕ → Ω → G) (ω : Ω) : ℕ∞ := {n | pos (fun i => s i ω) n = 1}.encard

omit [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
/-- `V` is a sum over the times. -/
lemma V_times (ω : Ω) :
    (V s ω : ℝ≥0∞) = ∑' n, {ω | pos (fun i => s i ω) n = 1}.indicator 1 ω := by
  rw [V, ← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  rfl

omit [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
/-- `V` is the start and the returns, and so a sum over `k ≥ 0`. -/
lemma V_returns (ω : Ω) : (V s ω : ℝ≥0∞) =
    ∑' k : ℕ, {ω | (k : ℕ∞) ≤ {n | IsReturn (fun i => s i ω) n}.encard}.indicator 1 ω := by
  have split : {n | pos (fun i => s i ω) n = 1} = insert 0 {n | IsReturn (fun i => s i ω) n} := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pos]
    · simp only [mem_ofPred_eq, mem_insert_iff, IsReturn]
      exact ⟨fun a => Or.inr ⟨hn, a⟩, fun a => (a.resolve_left (by omega)).2⟩
  have count (N : ℕ∞) : {k : ℕ | (k : ℕ∞) ≤ N}.encard = N + 1 := by
    induction N using ENat.recTopCoe with
    | top => simp
    | coe N =>
      have : {k : ℕ | (k : ℕ∞) ≤ N} = (Finset.range (N + 1) : Set ℕ) := by
        ext k; simp
      rw [this, encard_coe_eq_coe_finsetCard]; simp
  rw [V, split, encard_insert_of_notMem (by simp [IsReturn]), ← count, ← ENNReal.tsum_set_one,
    tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  rfl

/-- The mean of a sum of nonnegative variables is the sum of their means. This is what the prose
takes from `ana.measure.monotone`, here in Mathlib's form for sums. -/
lemma mean_sum {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    ∫⁻ ω, ∑' n, (A n).indicator 1 ω ∂P = ∑' n, P (A n) := by
  rw [lintegral_tsum fun n => (measurable_one.indicator (hA n)).aemeasurable]
  exact tsum_congr fun n => lintegral_indicator_one (hA n)

/-- `prob.walks.visits.proof`. -/
theorem visits (h : Steps P s) :
    (∀ n, 1 ≤ n → u P s n = ∑ j ∈ Finset.Icc 1 n, f P s j * u P s (n - j)) ∧
    (F P s = ∑' n, f P s (n + 1) ∧
      (∀ k : ℕ, P {ω | (k : ℕ∞) ≤ {n | IsReturn (fun i => s i ω) n}.encard} = F P s ^ k) ∧
      (F P s = 1 → ∀ᵐ ω ∂P, {n | IsReturn (fun i => s i ω) n}.Infinite) ∧
      (F P s < 1 → ∀ᵐ ω ∂P, {n | IsReturn (fun i => s i ω) n}.Finite)) ∧
    ∫⁻ ω, (V s ω : ℝ≥0∞) ∂P = ∑' n, u P s n ∧
      ∑' n, u P s n = ∑' k : ℕ, F P s ^ k ∧
      ∑' k : ℕ, F P s ^ k = (1 - F P s)⁻¹ := by
  have times : ∫⁻ ω, (V s ω : ℝ≥0∞) ∂P = ∑' n, u P s n := by
    simp_rw [V_times]
    exact mean_sum fun n => measurable_event h.meas (dep_home n)
  have returns : ∫⁻ ω, (V s ω : ℝ≥0∞) ∂P = ∑' k : ℕ, F P s ^ k := by
    simp_rw [V_returns, ← r_pow h]
    exact mean_sum (measurable_returns h)
  refine ⟨fun n hn => renewal h hn, ⟨?_, r_pow h, infinitely_often h, finitely_often h⟩,
    times, times ▸ returns, ENNReal.tsum_geometric _⟩
  rw [F_eq h, ← (add_left_injective 1).tsum_eq]
  intro n hn
  have : n ≠ 0 := by rintro rfl; exact hn (by simp [f, IsFirst, IsReturn])
  exact ⟨n - 1, by simp only; omega⟩

end Arche.Lessons.Next.N12Walks.Visits
