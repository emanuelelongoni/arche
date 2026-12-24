import Arche.Lessons.Symmetric.MurnaghanNakayama

/-!
# The characters at a long cycle

Certificate of `x.grp.symmetric.long-cycle.solution`.
-/
namespace Arche.Lessons.Symmetric.LongCycle
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.RimHooks Arche.Lessons.Symmetric.MurnaghanNakayama
open Finset Equiv
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape sz f byRows)
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n : ℕ}

/-! ### The hooks -/

/-- The rows of the partition `(n-k, 1, …, 1)` with `k` ones. -/
def hookRow (n k j : ℕ) : ℕ := if j = 0 then n - k else if j ≤ k then 1 else 0

lemma row_first (n k : ℕ) : hookRow n k 0 = n - k := ite_eq_left rfl

lemma row_one {n k j : ℕ} (h : 1 ≤ j) (hk : j ≤ k) : hookRow n k j = 1 := by
  rw [hookRow, ite_eq_right (by omega), ite_eq_left hk]

lemma row_none {n k j : ℕ} (h : k < j) : hookRow n k j = 0 := by
  rw [hookRow, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma hookRow_anti {k : ℕ} (h : k < n) : Antitone (hookRow n k) := by
  refine antitone_nat_of_succ_le fun j => ?_
  by_cases h1 : j + 1 ≤ k
  · rw [row_one (Nat.le_add_left 1 j) h1]
    rcases Nat.eq_zero_or_pos j with rfl | h2
    · rw [row_first]; omega
    · rw [row_one h2 (by omega)]
  · rw [row_none (by omega)]
    exact Nat.zero_le _

lemma hookRow_zero {k : ℕ} (h : k < n) (j : ℕ) (hj : n ≤ j) : hookRow n k j = 0 :=
  row_none (h.trans_le hj)

lemma size_sum (a : Y) (m : ℕ) (h : ∀ i, m ≤ i → a.rowLen i = 0) :
    sz a = ∑ j ∈ range m, a.rowLen j := by
  have s := level_sum (⟨a, rfl⟩ : Shape (sz a)) h
  unfold level at s
  rw [sum_add_distrib] at s
  rw [← Fin.sum_univ_eq_sum_range (fun j => a.rowLen j)]
  exact (Nat.add_right_cancel s).symm

/-- The partition `(n-k, 1, …, 1)` with `k` ones. -/
def hook (k : Fin n) : Shape n := by
  refine ⟨ofRows (hookRow n k) (hookRow_anti k.isLt) n, ?_⟩
  have len := ofRows_len (hookRow_anti k.isLt) (hookRow_zero k.isLt)
  rw [size_sum _ n fun i hi => by rw [len, hookRow_zero k.isLt i hi]]
  simp only [len]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.isLt; omega⟩
  rw [sum_range_succ']
  have e : ∑ j ∈ range n, hookRow (n + 1) k (j + 1) = k := by
    have : ∀ j ∈ range n, hookRow (n + 1) k (j + 1) = if j < k then 1 else 0 := by
      intro j _
      by_cases h : j < k
      · rw [ite_eq_left h, row_one (Nat.le_add_left 1 j) h]
      · rw [ite_eq_right h, row_none (by omega)]
    rw [sum_congr rfl this, sum_boole]
    have s : (range n).filter (fun j => j < k.val) = range k := by
      ext j
      have := k.isLt
      simp only [mem_filter, mem_range]
      omega
    rw [s, card_range]
    rfl
  rw [e, row_first]
  have := k.isLt
  omega

lemma hook_len (k : Fin n) (j : ℕ) : (hook k).val.rowLen j = hookRow n k j :=
  ofRows_len (hookRow_anti k.isLt) (hookRow_zero k.isLt) j

lemma hook_inj : Function.Injective (hook (n := n)) := by
  intro k l e
  have := congrArg (fun a : Shape n => a.val.rowLen 0) e
  simp only [hook_len, row_first] at this
  apply Fin.ext
  have := k.isLt
  have := l.isLt
  omega

lemma empty_len (b : Shape 0) (j : ℕ) : b.val.rowLen j = 0 := by
  by_contra g
  have h := (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero g))
  have := card_pos.mpr ⟨_, h⟩
  have : #b.val.cells = 0 := b.property
  omega

/-- The hook is a strip from the first row to the last one. -/
lemma hook_strip (k : Fin n) (b : Shape 0) : Strip 0 k b.val.rowLen (hook k).val.rowLen := by
  have := k.isLt
  refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => ?_, ?_, fun j hj => ?_⟩
  · rw [empty_len, hook_len, row_one (Nat.le_add_left 1 j) (by omega)]
  · rw [empty_len, hook_len, Nat.zero_add]
    rcases Nat.eq_zero_or_pos k.val with h | h
    · rw [h, row_first]; omega
    · rw [row_one h le_rfl]; exact Nat.one_pos
  · rw [empty_len, hook_len, row_none (by omega)]

/-- A diagram that is one rim hook is a hook. -/
lemma hook_ex (a : Shape n) (b : Shape 0) (s : RimHook b.val a.val) : ∃ k, hook k = a := by
  obtain ⟨i, h, s⟩ := strip_of_hook s
  have last := s.last
  rw [empty_len] at last
  have i0 : i = 0 := by
    by_contra g
    have h1 := s.before 0 (Nat.pos_of_ne_zero g)
    have h2 := a.val.rowLen_anti 0 (i + h) (Nat.zero_le _)
    rw [empty_len] at h1
    omega
  subst i0
  have inside (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ h) : a.val.rowLen j = 1 := by
    have := s.inside (j - 1) (Nat.zero_le _) (by omega)
    rw [empty_len, Nat.sub_add_cancel h1] at this
    omega
  have after (j : ℕ) (hj : h < j) : a.val.rowLen j = 0 := by
    rw [← s.after j (by omega), empty_len]
  have total := size_sum a.val (h + 1) fun i hi => after i hi
  rw [a.property, sum_range_succ', sum_congr rfl fun j hj => inside (j + 1) (by omega)
    (by have := mem_range.mp hj; omega), sum_const, card_range, smul_eq_mul, mul_one] at total
  have first : 0 < a.val.rowLen 0 :=
    last.trans_le (a.val.rowLen_anti 0 (0 + h) (Nat.zero_le _))
  refine ⟨⟨h, by omega⟩, Subtype.ext (byRows fun j => ?_)⟩
  rw [hook_len, hookRow]
  by_cases h0 : j = 0
  · rw [ite_eq_left h0, h0]
    change n - h = _
    omega
  · rw [ite_eq_right h0]
    by_cases h1 : j ≤ h
    · rw [ite_eq_left h1, inside j (by omega) h1]
    · rw [ite_eq_right h1, after j (by omega)]

/-! ### Step 1 -/

/-- A cycle through all labels has one cycle length. -/
lemma parts_long {p : G n} (pos : 0 < n) (hp : p.IsCycleOn Set.univ) :
    p.partition.parts = {n} := by
  rw [Perm.parts_partition]
  by_cases one : n = 1
  · subst one
    rw [Subsingleton.elim p 1]
    simp
  have moved (x : Fin n) : p x ≠ x := by
    intro hx
    have all (y : Fin n) : x = y := (hp.2 (Set.mem_univ x) (Set.mem_univ y)).eq_of_left hx
    have h0 := all ⟨0, pos⟩
    have h1 := all ⟨1, by omega⟩
    have := congrArg Fin.val (h0.symm.trans h1)
    simp at this
  have full : p.supportFinset = univ := eq_univ_iff_forall.mpr fun x =>
    Perm.mem_supportFinset_iff.mpr (moved x)
  have cyc : p.IsCycle := ⟨⟨0, pos⟩, moved _, fun y _ => hp.2 (Set.mem_univ _) (Set.mem_univ y)⟩
  rw [cyc.cycleType, full]
  simp

variable (K : Type) [Field K] [CharZero K]

/-- By the rule the whole diagram must be one rim hook. -/
lemma value (a : Shape n) {p : G n} (pos : 0 < n) (hp : p.IsCycleOn Set.univ) (b : Shape 0) :
    (srep K a).character p = if RimHook b.val a.val then (-1) ^ height b.val a.val else 0 := by
  have none : (1 : G 0).partition.parts = 0 := by
    rw [Perm.parts_partition]
    simp
  rw [rule K (Nat.zero_add n).symm a p 1 (by rw [parts_long pos hp, none]; rfl),
    sum_filter, Fintype.sum_unique, Subsingleton.elim default b, empty_char, mul_one]

lemma value_hook (k : Fin n) {p : G n} (hp : p.IsCycleOn Set.univ) :
    (srep K (hook k)).character p = (-1) ^ k.val := by
  have s := hook_strip k default
  rw [value K _ (by have := k.isLt; omega) hp default, ite_eq_left (hook_of_strip s),
    height_strip s]

lemma value_other (a : Shape n) {p : G n} (pos : 0 < n) (hp : p.IsCycleOn Set.univ)
    (no : ∀ k, hook k ≠ a) : (srep K a).character p = 0 := by
  rw [value K a pos hp default, ite_eq_right]
  intro s
  obtain ⟨k, e⟩ := hook_ex a default s
  exact no k e

/-! ### Step 2 -/

/-- A permutation that commutes with a long cycle is determined by the image of one label, and it
is a power of the cycle. -/
lemma centralizer {p : G n} (pos : 0 < n) (hp : p.IsCycleOn Set.univ) :
    (∀ q : G n, q * p = p * q ↔ ∃ i : ℕ, q = p ^ i) ∧ Nat.card {q : G n // q * p = p * q} = n := by
  let x : Fin n := ⟨0, pos⟩
  have orbit (y : Fin n) : ∃ i : ℕ, (p ^ i) x = y := by
    obtain ⟨i, _, h⟩ := (hp.2 (Set.mem_univ x) (Set.mem_univ y)).exists_pow_eq'
    exact ⟨i, h⟩
  have determined (q : G n) (hq : Commute q p) (i : ℕ) (hi : (p ^ i) x = q x) : q = p ^ i := by
    apply Equiv.ext
    intro y
    obtain ⟨j, rfl⟩ := orbit y
    change (q * p ^ j) x = (p ^ i * p ^ j) x
    rw [(hq.pow_right j).eq, (Commute.pow_pow_self p i j).eq]
    simp [hi]
  refine ⟨fun q => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := orbit (q x)
    exact ⟨i, determined q h i hi⟩
  · rintro ⟨i, rfl⟩
    exact (Commute.refl p).pow_left i
  · have bij : Function.Bijective fun q : {q : G n // q * p = p * q} => q.val x := by
      constructor
      · intro q r e
        obtain ⟨i, hi⟩ := orbit (q.val x)
        exact Subtype.ext ((determined q.val q.property i hi).trans
          (determined r.val r.property i (hi.trans e)).symm)
      · intro y
        obtain ⟨i, hi⟩ := orbit y
        exact ⟨⟨p ^ i, (Commute.refl p).pow_left i⟩, hi⟩
    simpa using Nat.card_congr (Equiv.ofBijective _ bij)

/-- **`x.grp.symmetric.long-cycle.solution`.** Let `p` be a cycle through all `n ≥ 1` labels and `K`
a field of characteristic `0`. The character of the hook `(n-k, 1, …, 1)` with `k` ones has the
value `(-1)^k` at `p`, for `0 ≤ k < n`, and the characters of all other partitions have the value
`0`. The sum of the squares is the number `n` of the permutations that commute with `p`. -/
theorem long_cycle (pos : 0 < n) (p : G n) (hp : p.IsCycleOn Set.univ) :
    Function.Injective (hook (n := n)) ∧
    (∀ k : Fin n, (srep K (hook k)).character p = (-1) ^ k.val) ∧
    (∀ a : Shape n, (∀ k, hook k ≠ a) → (srep K a).character p = 0) ∧
    ∑ a : Shape n, (srep K a).character p ^ 2 = Nat.card {q : G n // q * p = p * q} ∧
    Nat.card {q : G n // q * p = p * q} = n := by
  have card := (centralizer pos hp).2
  refine ⟨hook_inj, fun k => value_hook K k hp, fun a no => value_other K a pos hp no, ?_, card⟩
  rw [card, ← sum_subset (subset_univ (univ.image (hook (n := n))))]
  · rw [sum_image hook_inj.injOn, sum_congr rfl fun k _ => by
      rw [value_hook K k hp, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]]
    simp
  · intro a _ ha
    rw [value_other K a pos hp fun k e => ha (mem_image.mpr ⟨k, mem_univ _, e⟩), zero_pow two_ne_zero]

end
end Arche.Lessons.Symmetric.LongCycle
