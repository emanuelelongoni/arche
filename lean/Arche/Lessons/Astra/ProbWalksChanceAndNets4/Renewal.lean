import Arche.Lessons.Next.N12Walks.GraphWalk
import Arche.Lessons.Next.N12Walks.OneVisit

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets4.Renewal

open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

noncomputable section

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {G : SimpleGraph V} [LF G] {a : V} {X : ℕ → Ω → V}

def nextChance (G : SimpleGraph V) [LF G] (A : Set V) (x : V) : ℝ :=
  (∑ y ∈ nb G x, W G A ∅ y) / deg G x

theorem nextChance_nonneg (A : Set V) (x : V) : 0 ≤ nextChance G A x :=
  div_nonneg (Finset.sum_nonneg fun y _ => (W_mem (G := G) (A := A) (B := ∅) y).1) (by positivity)

theorem nextChance_le_one (A : Set V) (x : V) : nextChance G A x ≤ 1 := by
  by_cases hd : deg G x = 0
  · simp [nextChance, hd]
  · have sum := Finset.sum_le_sum (s := nb G x)
      (fun y _ => (W_mem (G := G) (A := A) (B := ∅) y).2)
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd : (0 : ℝ) < deg G x)).2
    simpa [deg] using sum

def Next (X : ℕ → Ω → V) (A : Set V) (n : ℕ) : Set Ω := Reach X A ∅ (n + 1)

omit [MeasurableSpace Ω] in
theorem next_iff {A : Set V} {n : ℕ} {ω : Ω} :
    ω ∈ Next X A n ↔ ∃ m > n, X m ω ∈ A := by
  constructor
  · rintro ⟨j, h, _⟩
    exact ⟨n + 1 + j, by omega, h⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact ⟨j, h, by simp⟩

private theorem next_on_prefix [Countable V] (walk : IsWalk G a μ X)
    (positive : ∀ x, 0 < deg G x) (A : Set V) (x : ℕ → V) (n : ℕ) :
    μ (Pre X x n ∩ Next X A n) = μ (Pre X x n) * ENNReal.ofReal (nextChance G A (x n)) := by
  have := walk.prob
  have finite : μ (Pre X x n) * ENNReal.ofReal (nextChance G A (x n)) ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) finite).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nextChance_nonneg A (x n))]
  change μ.real (Pre X x n ∩ Reach X A ∅ (n + 1)) = μ.real (Pre X x n) * nextChance G A (x n)
  rw [walk.split positive x n (walk.meas_reach A ∅ (n + 1)), nextChance,
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [walk.pre_reach positive, pre_update, Function.update_self]
  have h := walk.step n x y (mem_nb.mp hy)
  change μ.real (Pre X x n ∩ {ω | X (n + 1) ω = y}) = μ.real (Pre X x n) / deg G (x n) at h
  rw [h]
  ring

def hit (X : ℕ → Ω → V) (A : Set V) (ω : Ω) (n : ℕ) : Prop := 0 < n ∧ X n ω ∈ A

def Many (X : ℕ → Ω → V) (A : Set V) (k : ℕ) : Set Ω :=
  {ω | (k : ℕ∞) ≤ {n | hit X A ω n}.encard}

def kth (p : ℕ → Prop) (k n : ℕ) : Prop := p n ∧ Nat.count p n + 1 = k

private theorem kth_iff {p : ℕ → Prop} {k : ℕ} (hk : 0 < k) :
    (k : ℕ∞) ≤ {n | p n}.encard ↔ ∃ n, kth p k n := by
  constructor
  · intro h
    have key : ∀ hf : {n | p n}.Finite, k - 1 < hf.toFinset.card := by
      intro hf
      rw [hf.encard_eq_coe_toFinset_card] at h
      have hh : k ≤ hf.toFinset.card := by exact_mod_cast h
      omega
    exact ⟨Nat.nth p (k - 1), Nat.nth_mem _ key, by rw [Nat.count_nth key]; omega⟩
  · rintro ⟨n, hn, eq⟩
    have sub : (↑((Finset.range (n + 1)).filter p) : Set ℕ) ⊆ {n | p n} :=
      fun m hm => (Finset.mem_filter.mp hm).2
    apply le_trans _ (Set.encard_le_encard sub)
    rw [Set.encard_coe_eq_coe_finsetCard, ← Nat.count_eq_card_filter_range,
      Nat.count_succ, ite_eq_left hn, eq]

private theorem kth_unique {p : ℕ → Prop} {k m n : ℕ} (hm : kth p k m) (hn : kth p k n) : m = n :=
  Nat.count_injective hm.1 hn.1 (by have := hm.2; have := hn.2; omega)

private theorem kth_congr {p q : ℕ → Prop} {k n : ℕ}
    (eq : ∀ i ≤ n, p i ↔ q i) : kth p k n ↔ kth q k n := by
  have counts : Nat.count p n = Nat.count q n := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right (fun hi => eq i hi.le)
  unfold kth
  rw [counts, eq n le_rfl]

def Event (X : ℕ → Ω → V) (A : Set V) (k n : ℕ) : Set Ω :=
  {ω | kth (hit X A ω) k n}

omit [MeasurableSpace Ω] in
private theorem many_succ {A : Set V} {k : ℕ} (hk : 0 < k) :
    Many X A (k + 1) = ⋃ n, Event X A k n ∩ Next X A n := by
  ext ω
  simp only [Many, Event, mem_ofPred_eq, mem_iUnion, mem_inter_iff, next_iff]
  let H := hit X A ω
  change ((k + 1 : ℕ) : ℕ∞) ≤ {n | H n}.encard ↔ _
  constructor
  · intro many
    have fewer : (k : ℕ∞) ≤ {n | H n}.encard := le_trans (by exact_mod_cast Nat.le_succ k) many
    obtain ⟨n, hn⟩ := (kth_iff hk).mp fewer
    obtain ⟨m, hm⟩ := (kth_iff (by omega : 0 < k + 1)).mp many
    have lt : n < m := by
      by_contra! h
      have mono := Nat.count_monotone H h
      have := hn.2
      have := hm.2
      omega
    exact ⟨n, hn, m, lt, hm.1.2⟩
  · rintro ⟨n, hn, m, hm, hAm⟩
    have hHit : H m := ⟨by omega, hAm⟩
    have more := Nat.count_strict_mono (p := H) hn.1 hm
    have sub : (↑((Finset.range (m + 1)).filter H) : Set ℕ) ⊆ {j | H j} :=
      fun _ h => (Finset.mem_filter.mp h).2
    apply le_trans _ (Set.encard_le_encard sub)
    rw [Set.encard_coe_eq_coe_finsetCard, ← Nat.count_eq_card_filter_range, Nat.count_succ, ite_eq_left hHit]
    have hnCount : Nat.count H n + 1 = k := hn.2
    exact_mod_cast (show k + 1 ≤ Nat.count H m + 1 by omega)

private def extend (a : V) {n : ℕ} (r : Fin (n + 1) → V) (i : ℕ) : V :=
  if hi : i < n + 1 then r ⟨i, hi⟩ else a

omit [MeasurableSpace Ω] in
private theorem prefix_agrees {n : ℕ} {ω : Ω} :
    ω ∈ Pre X (extend a (fun i : Fin (n + 1) => X i ω)) n := by
  intro i hi
  simp [extend, Nat.lt_succ_of_le hi]

omit [MeasurableSpace Ω] in
private theorem prefix_index_injective {n : ℕ} {r s : Fin (n + 1) → V} {ω : Ω}
    (hr : ω ∈ Pre X (extend a r) n) (hs : ω ∈ Pre X (extend a s) n) : r = s := by
  funext i
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hr' := hr i hi
  have hs' := hs i hi
  simpa [extend, i.isLt] using hr'.symm.trans hs'

private abbrev Valid (a : V) (A : Set V) (k n : ℕ) :=
  {r : Fin (n + 1) → V // kth (fun i => 0 < i ∧ extend a r i ∈ A) k n}

omit [MeasurableSpace Ω] in
private theorem prefix_event {A : Set V} {k n : ℕ} :
    Event X A k n = ⋃ r : Valid a A k n, Pre X (extend a r.val) n := by
  ext ω
  simp only [Event, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    have agreed := prefix_agrees (a := a) (X := X) (n := n) (ω := ω)
    have e : ∀ i ≤ n, hit X A ω i ↔ 0 < i ∧ extend a (fun j : Fin (n + 1) => X j ω) i ∈ A :=
      fun i hi => by rw [hit, agreed i hi]
    exact ⟨⟨fun i => X i ω, (kth_congr e).mp h⟩, agreed⟩
  · rintro ⟨r, hr⟩
    have e : ∀ i ≤ n, hit X A ω i ↔ 0 < i ∧ extend a r.val i ∈ A :=
      fun i hi => by rw [hit, hr i hi]
    exact (kth_congr e).mpr r.property

theorem measurable_event [Countable V] (walk : IsWalk G a μ X) (A : Set V) (k n : ℕ) :
    MeasurableSet (Event X A k n) := by
  rw [prefix_event (a := a)]
  exact .iUnion fun _ => walk.meas_pre _ _

private theorem event_cut [Countable V] (walk : IsWalk G a μ X)
    (positive : ∀ x, 0 < deg G x) {A : Set V} {q : ℝ}
    (constant : ∀ x ∈ A, nextChance G A x = q) (k n : ℕ) :
    μ (Event X A k n ∩ Next X A n) = μ (Event X A k n) * ENNReal.ofReal q := by
  rw [prefix_event (a := a), iUnion_inter, measure_iUnion, measure_iUnion]
  · rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro r
    rw [next_on_prefix walk positive, constant _ r.property.1.2]
  · intro r s ne
    exact disjoint_left.mpr fun ω hr hs => ne (Subtype.ext (prefix_index_injective hr hs))
  · exact fun _ => walk.meas_pre _ _
  · intro r s ne
    exact disjoint_left.mpr fun ω hr hs => ne (Subtype.ext (prefix_index_injective hr.1 hs.1))
  · exact fun _ => (walk.meas_pre _ _).inter (walk.meas_reach _ _ _)

omit [MeasurableSpace Ω] in
private theorem many_eq_union {A : Set V} {k : ℕ} (hk : 0 < k) :
    Many X A k = ⋃ n, Event X A k n := by
  ext ω
  simpa only [Many, Event, mem_ofPred_eq, mem_iUnion] using (kth_iff (p := hit X A ω) hk)

theorem many_measurable [Countable V] (walk : IsWalk G a μ X) (A : Set V) (k : ℕ) :
    MeasurableSet (Many X A k) := by
  by_cases hk : 0 < k
  · rw [many_eq_union hk]; exact .iUnion fun _ => measurable_event walk _ _ _
  · have : k = 0 := by omega
    subst k
    simp [Many]

theorem many_pow [Countable V] (walk : IsWalk G a μ X) (positive : ∀ x, 0 < deg G x)
    {A : Set V} (ha : a ∈ A) {q : ℝ} (constant : ∀ x ∈ A, nextChance G A x = q) (k : ℕ) :
    μ (Many X A k) = ENNReal.ofReal q ^ k := by
  have := walk.prob
  have disjoints : ∀ k, Pairwise (Function.onFun Disjoint (Event X A k)) :=
    fun k _ _ ne => disjoint_left.mpr fun _ hp hq => ne (kth_unique hp hq)
  induction k with
  | zero => simp [Many]
  | succ k ih =>
    cases k with
    | zero =>
      have one : Many X A 1 = Next X A 0 := by
        ext ω
        rw [next_iff]
        change (1 : ℕ∞) ≤ {n | hit X A ω n}.encard ↔ _
        rw [Set.one_le_encard_iff_nonempty]
        rfl
      rw [one, pow_one]
      have h := next_on_prefix walk positive A (fun _ => a) 0
      have hp : μ (Pre X (fun _ => a) 0) = 1 := by
        have h0 := walk.pre_zero univ
        rw [inter_univ, probReal_univ] at h0
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.one_ne_top).mp h0
      have dropPrefix : μ (Pre X (fun _ => a) 0 ∩ Next X A 0) = μ (Next X A 0) := by
        apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
        exact walk.pre_zero (Next X A 0)
      rw [dropPrefix, hp, one_mul, constant a ha] at h
      exact h
    | succ k =>
      have hk : 0 < k + 1 := by omega
      rw [many_succ hk, measure_iUnion]
      · simp_rw [event_cut walk positive constant, ENNReal.tsum_mul_right]
        rw [← measure_iUnion (disjoints (k + 1)) (measurable_event walk A (k + 1)),
          ← many_eq_union hk, ih]
        exact (pow_succ _ (k + 1)).symm
      · intro i j ne
        exact (disjoints (k + 1) ne).mono inter_subset_left inter_subset_left
      · exact fun _ => (measurable_event walk _ _ _).inter (walk.meas_reach _ _ _)

end

end Arche.Lessons.Astra.ProbWalksChanceAndNets4.Renewal
