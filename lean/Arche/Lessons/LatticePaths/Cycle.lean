import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace Arche.Lessons.LatticePaths.Cycle
open Finset

/-- All partial sums of the sequence are positive. -/
def Positive (l : List ℤ) : Prop := ∀ k, 0 < k → k ≤ l.length → 0 < (l.take k).sum

/-- `j` is good: all partial sums of the rotation `x_{j+1},…,x_m,x_1,…,x_j` are positive. -/
def Good (l : List ℤ) (j : ℕ) : Prop := Positive (l.rotate j)

/-- The sequence, continued with the period `m`. -/
def ext (l : List ℤ) (i : ℕ) : ℤ := l.getD (i % l.length) 0

/-- The sums `S_j`. -/
def S (l : List ℤ) (j : ℕ) : ℤ := ∑ i ∈ range j, ext l i

lemma S_zero (l : List ℤ) : S l 0 = 0 := by simp [S]

lemma S_succ (l : List ℤ) (j : ℕ) : S l (j+1) = S l j + ext l j := sum_range_succ _ _

/-- The partial sums of a rotation are differences of the numbers `S_j`. -/
lemma rotation_sum (l : List ℤ) (j k : ℕ) (hk : k ≤ l.length) :
    ((l.rotate j).take k).sum = S l (j+k) - S l j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k < (l.rotate j).length := by rw [List.length_rotate]; omega
    rw [List.sum_take_succ _ _ h, ih (by omega), ← add_assoc, S_succ, List.getElem_rotate, ext,
      List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega)), add_comm k j]
    ring

variable {l : List ℤ} {s : ℤ}

lemma S_period (hs : l.sum = s) (j : ℕ) : S l (j+l.length) = S l j + s := by
  induction j with
  | zero =>
    have := rotation_sum l 0 l.length le_rfl
    rw [List.rotate_zero, List.take_length, hs] at this
    linarith
  | succ j ih =>
    rw [show j+1+l.length = j+l.length+1 by ring, S_succ, ih, S_succ, ext, Nat.add_mod_right, ← ext]
    ring

lemma S_periods (hs : l.sum = s) (j q : ℕ) : S l (j+q*l.length) = S l j + q*s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show j+(q+1)*l.length = j+q*l.length+l.length by ring, S_period hs, ih]
    push_cast; ring

lemma length_pos (hs : l.sum = s) (pos : 0 < s) : 0 < l.length := by
  rcases l with _ | _
  · simp at hs; omega
  · simp

/-! ### Step 1 -/

/-- `j` is good if and only if `S_i > S_j` for all `i > j`. -/
lemma good_iff (hs : l.sum = s) (pos : 0 < s) (j : ℕ) : Good l j ↔ ∀ i, j < i → S l j < S l i := by
  have hm := length_pos hs pos
  constructor
  · intro g i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases h : i ≤ j + l.length
      · have a := g (i-j) (by omega) (by rw [List.length_rotate]; omega)
        rw [rotation_sum _ _ _ (by omega), show j+(i-j) = i by omega] at a
        omega
      · have a := ih (i-l.length) (by omega) (by omega)
        have b := S_period hs (i-l.length)
        rw [Nat.sub_add_cancel (by omega)] at b
        omega
  · intro h k hk hk'
    rw [List.length_rotate] at hk'
    rw [rotation_sum _ _ _ hk']
    have := h (j+k) (by omega)
    omega

/-! ### Step 2 -/

/-- The path tends to infinity. -/
lemma tends (hs : l.sum = s) (pos : 0 < s) (c : ℤ) : ∃ B, ∀ i, B ≤ i → c < S l i := by
  have hm := length_pos hs pos
  obtain ⟨a, -, ha⟩ := exists_min_image (range l.length) (S l) ⟨0, by simpa using hm⟩
  refine ⟨((c-S l a).toNat+1)*l.length, fun i hi => ?_⟩
  have q := (Nat.le_div_iff_mul_le hm).mpr hi
  have r := ha (i % l.length) (mem_range.mpr (Nat.mod_lt _ hm))
  have e := S_periods hs (i % l.length) (i / l.length)
  rw [mul_comm, Nat.mod_add_div] at e
  have : (i / l.length : ℕ) * (1:ℤ) ≤ (i / l.length : ℕ) * s :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

/-- Each level `c ≥ 0` has a last visit, and it is good. -/
lemma last_visit (hs : l.sum = s) (pos : 0 < s) (step : ∀ x ∈ l, x ≤ 1) {c : ℤ} (hc : 0 ≤ c) :
    ∃ j, S l j = c ∧ Good l j := by
  obtain ⟨B, hB⟩ := tends hs pos c
  let j := Nat.findGreatest (fun i => S l i ≤ c) B
  have hj : S l j ≤ c :=
    Nat.findGreatest_spec (P := fun i => S l i ≤ c) (Nat.zero_le B) (by simpa [S_zero] using hc)
  have after (i : ℕ) (hi : j < i) : c < S l i := by
    by_cases h : i ≤ B
    · exact not_le.mp (Nat.findGreatest_is_greatest (P := fun i => S l i ≤ c) hi h)
    · exact hB i (by omega)
  have up : ext l j ≤ 1 := by
    have h := Nat.mod_lt j (length_pos hs pos)
    rw [ext, List.getD_eq_getElem _ _ h]
    exact step _ (List.getElem_mem h)
  have e : S l j = c := by
    have a := after (j+1) (by omega)
    rw [S_succ] at a
    omega
  exact ⟨j, e, (good_iff hs pos j).mpr fun i hi => by rw [e]; exact after i hi⟩

open scoped Classical in
/-- Part (a). -/
theorem unitSteps (hs : l.sum = s) (pos : 0 < s) (step : ∀ x ∈ l, x ≤ 1) :
    (#{j ∈ range l.length | Good l j} : ℤ) = s := by
  have mono {i j : ℕ} (hi : Good l i) (h : i < j) : S l i < S l j := (good_iff hs pos i).mp hi j h
  have per : Function.Periodic (Good l) l.length := fun j => by
    unfold Good
    rw [← List.rotate_rotate, ← List.length_rotate l j, List.rotate_length]
  obtain ⟨a, ea, ga⟩ := last_visit hs pos step le_rfl
  have ga' : Good l (a+l.length) := by rwa [per a]
  have ea' := S_period hs a
  -- The good places among `m` consecutive indices correspond to `s` consecutive levels.
  have window : #{j ∈ Ico a (a+l.length) | Good l j} = #(Ico 0 s) := by
    refine card_bij (fun j _ => S l j) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_Ico] at hj ⊢
      have low : S l a ≤ S l j := by
        rcases hj.1.1.eq_or_lt with rfl | h
        · exact le_rfl
        · exact (mono ga h).le
      have := mono hj.2 hj.1.2
      omega
    · intro i hi j hj e
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (mono (mem_filter.mp hi).2 h).ne
      · exact h
      · exact absurd e (mono (mem_filter.mp hj).2 h).ne'
    · intro c hc
      rw [mem_Ico] at hc
      obtain ⟨j, e, g⟩ := last_visit hs pos step hc.1
      refine ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, g⟩, e⟩
      · by_contra! h
        have := mono g h
        omega
      · by_contra! h
        rcases h.eq_or_lt with h | h
        · rw [← h] at e; omega
        · have := mono ga' h
          omega
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ per, Nat.count_eq_card_filter_range] at window
  rw [window, Int.card_Ico]
  omega

/-! ### Step 3 -/

/-- Part (b), Raney's lemma. -/
theorem sumOne (hs : l.sum = 1) : ∃! j, j < l.length ∧ Good l j := by
  have hm := length_pos hs one_pos
  -- The least value, and the last index below `m` where it is attained.
  obtain ⟨a, ha, least⟩ := exists_min_image (range l.length) (S l) ⟨0, by simpa using hm⟩
  obtain ⟨j, hj, last⟩ := exists_max_image ({i ∈ range l.length | S l i = S l a}) id
    ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  rw [mem_filter, mem_range] at hj
  have gj : Good l j := by
    refine (good_iff hs one_pos j).mpr fun i hi => ?_
    by_cases h : i < l.length
    · have := least i (mem_range.mpr h)
      have : S l i ≠ S l a := fun e =>
        absurd (last i (mem_filter.mpr ⟨mem_range.mpr h, e⟩)) (by simpa using hi)
      omega
    · have r := least (i % l.length) (mem_range.mpr (Nat.mod_lt _ hm))
      have e := S_periods hs (i % l.length) (i / l.length)
      rw [mul_comm, Nat.mod_add_div] at e
      have := Nat.div_pos (not_lt.mp h) hm
      omega
  -- Two good places would raise the level by two in one period.
  have two {i j : ℕ} (hij : i < j) (hj : j < l.length) (gi : Good l i) (gj : Good l j) :
      False := by
    have a := (good_iff hs one_pos i).mp gi j hij
    have b := (good_iff hs one_pos j).mp gj (i+l.length) (by omega)
    rw [S_period hs] at b
    omega
  refine ⟨j, ⟨hj.1, gj⟩, ?_⟩
  rintro i ⟨hi, gi⟩
  rcases lt_trichotomy i j with h | h | h
  · exact (two h hj.1 gi gj).elim
  · exact h
  · exact (two h hi gj gi).elim

/-! ### Step 4 -/

open scoped Classical in
/-- Count the pairs of a sequence and a good place in two ways. The sequences may carry labels:
`f` gives the integer that belongs to an entry. -/
theorem pairs {α : Type*} (A : Finset (List α)) (f : α → ℤ) (m t : ℕ)
    (len : ∀ l ∈ A, l.length = m) (rot : ∀ l ∈ A, ∀ j, l.rotate j ∈ A)
    (good : ∀ l ∈ A, #{j ∈ range m | Good (l.map f) j} = t) :
    m * #{l ∈ A | Positive (l.map f)} = t * #A := by
  have column (j : ℕ) (hj : j ∈ range m) :
      #{l ∈ A | Good (l.map f) j} = #{l ∈ A | Positive (l.map f)} := by
    rw [mem_range] at hj
    refine card_bij' (fun l _ => l.rotate j) (fun l _ => l.rotate (m-j)) ?_ ?_ ?_ ?_
    · intro l hl
      rw [mem_filter] at hl ⊢
      exact ⟨rot l hl.1 j, by rw [List.map_rotate]; exact hl.2⟩
    · intro l hl
      rw [mem_filter] at hl ⊢
      refine ⟨rot l hl.1 _, ?_⟩
      have e : (l.rotate (m-j)).rotate j = l := by
        rw [List.rotate_rotate, Nat.sub_add_cancel hj.le, ← len l hl.1, List.rotate_length]
      rw [Good, ← List.map_rotate, e]
      exact hl.2
    · intro l hl
      rw [List.rotate_rotate, Nat.add_sub_cancel' hj.le, ← len l (mem_filter.mp hl).1,
        List.rotate_length]
    · intro l hl
      rw [List.rotate_rotate, Nat.sub_add_cancel hj.le, ← len l (mem_filter.mp hl).1,
        List.rotate_length]
  have E := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range m) (t := A)
    (fun j l => Good (l.map f) j)
  simp only [bipartiteAbove, bipartiteBelow] at E
  rw [sum_congr rfl column, sum_congr rfl good, sum_const, sum_const, card_range,
    smul_eq_mul, smul_eq_mul, mul_comm #A] at E
  exact E

lemma mem_arrangements {α : Type*} [DecidableEq α] (M : Multiset α) (l : List α) :
    l ∈ M.lists.toFinset ↔ (l : Multiset α) = M := by
  rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, eq_comm]; rfl

/-- The number of arrangements of a multiset, by the first entry. -/
lemma arrangements {α : Type*} [DecidableEq α] (T : Finset α) (n : ℕ) (M : Multiset α)
    (hM : M.card = n) (hT : ∀ x ∈ M, x ∈ T) :
    #M.lists.toFinset * ∏ x ∈ T, (M.count x).factorial = n.factorial := by
  induction n generalizing M with
  | zero =>
    obtain rfl := Multiset.card_eq_zero.mp hM
    have : (Multiset.lists (0 : Multiset α)).toFinset = {[]} := by
      ext l; rw [mem_arrangements]; simp
    simp [this]
  | succ n ih =>
    have split : #M.lists.toFinset = ∑ x ∈ M.toFinset, #(M.erase x).lists.toFinset := by
      rw [← card_sigma]
      symm
      refine card_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_
      · rintro ⟨x, l⟩ h
        rw [mem_sigma, mem_arrangements, Multiset.mem_toFinset] at h
        rw [mem_arrangements, ← Multiset.cons_erase h.1, ← h.2]; rfl
      · rintro ⟨x, l⟩ _ ⟨x', l'⟩ _ e
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rfl
      · intro l hl
        rw [mem_arrangements] at hl
        subst hl
        rcases l with _ | ⟨x, l⟩
        · simp at hM
        · exact ⟨⟨x, l⟩, by rw [mem_sigma, mem_arrangements]; simp, rfl⟩
    rw [split, sum_mul, Nat.factorial_succ, ← hM, ← Multiset.toFinset_sum_count_eq, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [Multiset.mem_toFinset] at hx
    have c : (M.erase x).card = n := by rw [Multiset.card_erase_of_mem hx, hM]; rfl
    rw [← ih _ c fun y hy => hT y (Multiset.mem_of_mem_erase hy),
      ← mul_prod_erase T _ (hT x hx), ← mul_prod_erase T _ (hT x hx)]
    have one : (M.count x).factorial = M.count x * ((M.erase x).count x).factorial := by
      rw [Multiset.count_erase_self, Nat.mul_factorial_pred (Multiset.count_pos.mpr hx).ne']
    have rest : ∏ y ∈ T.erase x, (M.count y).factorial =
        ∏ y ∈ T.erase x, ((M.erase x).count y).factorial :=
      prod_congr rfl fun y hy => by rw [Multiset.count_erase_of_ne (ne_of_mem_erase hy)]
    rw [one, rest]
    ring

/-- The sequences of length `m` that contain `1-d` exactly `μ d` times for every `d ≥ 0`. -/
def Prescribed (m : ℕ) (μ : ℕ →₀ ℕ) (l : List ℤ) : Prop :=
  l.length = m ∧ ∀ d : ℕ, l.count (1-(d:ℤ)) = μ d

/-- The multiset of the entries. -/
noncomputable def entries (μ : ℕ →₀ ℕ) : Multiset ℤ :=
  (Finsupp.toMultiset μ).map fun d : ℕ => 1-(d:ℤ)

lemma entry_injective : Function.Injective fun d : ℕ => 1-(d:ℤ) := fun a b h => by
  simp only at h; omega

lemma count_entries (μ : ℕ →₀ ℕ) (d : ℕ) : (entries μ).count (1-(d:ℤ)) = μ d := by
  rw [entries, Multiset.count_map_eq_count' _ _ entry_injective, Finsupp.count_toMultiset]

lemma prescribed_iff {m : ℕ} {μ : ℕ →₀ ℕ} (hm : (μ.sum fun _ k => k) = m) (l : List ℤ) :
    Prescribed m μ l ↔ l ∈ (entries μ).lists.toFinset := by
  rw [mem_arrangements]
  have card : (entries μ).card = m := by
    rw [entries, Multiset.card_map, Finsupp.card_toMultiset]; exact hm
  constructor
  · rintro ⟨h, c⟩
    symm
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun x => ?_)
      (by rw [card]; simp [h])
    by_cases hx : x ∈ entries μ
    · obtain ⟨d, -, rfl⟩ := Multiset.mem_map.mp hx
      rw [count_entries, ← c d, Multiset.coe_count]
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  · intro h
    refine ⟨by rw [← card, ← h]; rfl, fun d => ?_⟩
    rw [← count_entries, ← h, Multiset.coe_count]

/-- Part (c). -/
theorem prescribed {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (μ : ℕ →₀ ℕ)
    (total : (μ.sum fun _ k => k) = m) (weight : ((μ.sum fun d k => d*k : ℕ) : ℤ) = m-s) :
    {l : List ℤ | Prescribed m μ l ∧ Positive l}.Finite ∧
    ({l : List ℤ | Prescribed m μ l ∧ Positive l}.ncard : ℚ) =
      s/m * (m.factorial / μ.prod fun _ k => (k.factorial : ℚ)) := by
  classical
  let A := (entries μ).lists.toFinset
  have hA (l : List ℤ) : l ∈ A ↔ Prescribed m μ l := (prescribed_iff total l).symm
  have set : {l : List ℤ | Prescribed m μ l ∧ Positive l} =
      ↑({l ∈ A | Positive (l.map id)} : Finset (List ℤ)) := by
    ext l; simp [hA]
  have sum : (entries μ).sum = s := by
    have a : (entries μ).sum = μ.sum fun d k => (k:ℤ)*(1-d) := by
      rw [entries, Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
        Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_nsmul])]
      simp
    have b : (μ.sum fun d k => (k:ℤ)*(1-d)) =
        ((μ.sum fun _ k => k : ℕ) : ℤ) - ((μ.sum fun d k => d*k : ℕ) : ℤ) := by
      simp only [Finsupp.sum]
      push_cast
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [a, b, total, weight]
    ring
  have double := pairs A id m s (fun l hl => ((hA l).mp hl).1)
    (fun l hl j => by
      rw [mem_arrangements] at hl ⊢
      rw [← hl]
      exact Multiset.coe_eq_coe.mpr (List.rotate_perm l j))
    (fun l hl => by
      have len : l.length = m := ((hA l).mp hl).1
      rw [mem_arrangements] at hl
      have ls : l.sum = s := by rw [← sum, ← hl]; rfl
      have := unitSteps ls (by omega) fun x hx => by
        have : x ∈ entries μ := by rw [← hl]; exact hx
        obtain ⟨d, -, rfl⟩ := Multiset.mem_map.mp this
        omega
      rw [List.map_id, ← len]
      exact_mod_cast this)
  have number := arrangements (μ.support.image fun d : ℕ => 1-(d:ℤ)) m (entries μ)
    (by rw [entries, Multiset.card_map, Finsupp.card_toMultiset]; exact total)
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hx
      exact mem_image_of_mem _ (by simpa using hd))
  rw [prod_image entry_injective.injOn] at number
  simp only [count_entries] at number
  refine ⟨set ▸ finite_toSet _, ?_⟩
  rw [set, Set.ncard_coe_finset]
  have number' : (#A : ℚ) * (μ.prod fun _ k => (k.factorial : ℚ)) = m.factorial := by
    rw [Finsupp.prod]; exact_mod_cast number
  have double' : (m:ℚ) * #{l ∈ A | Positive (l.map id)} = s * #A := by exact_mod_cast double
  have nz : (μ.prod fun _ k => (k.factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun d _ => by positivity
  have mz : (m:ℚ) ≠ 0 := by positivity
  rw [← number', mul_div_assoc, div_self nz, mul_one]
  field_simp
  linarith

open scoped Classical in
/-- comb.paths.cycle.proof. Parts (a), (b) and (c). The sequence `x_1,…,x_m` is the list `l`. -/
theorem cycle :
    (∀ (l : List ℤ) (s : ℤ), l.sum = s → 0 < s → (∀ x ∈ l, x ≤ 1) →
      (#{j ∈ range l.length | Good l j} : ℤ) = s) ∧
    (∀ l : List ℤ, l.sum = 1 → ∃! j, j < l.length ∧ Good l j) ∧
    (∀ (m s : ℕ) (μ : ℕ →₀ ℕ), 1 ≤ m → 1 ≤ s → (μ.sum fun _ k => k) = m →
      ((μ.sum fun d k => d*k : ℕ) : ℤ) = m-s →
      {l : List ℤ | Prescribed m μ l ∧ Positive l}.Finite ∧
      ({l : List ℤ | Prescribed m μ l ∧ Positive l}.ncard : ℚ) =
        s/m * (m.factorial / μ.prod fun _ k => (k.factorial : ℚ))) :=
  ⟨fun _ _ hs pos step => unitSteps hs pos step, fun _ hs => sumOne hs,
    fun _ _ μ hm hs t w => prescribed hm hs μ t w⟩

end Arche.Lessons.LatticePaths.Cycle
