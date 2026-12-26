import Arche.Lessons.Next.N8Ordinals.Rounds
open Ordinal Order Filter Topology
noncomputable section
namespace Arche.Lessons.Next.N8Ordinals.EveryNumberCopies
open Rounds

/-- The small copy `T_n` of the set `G_n`: its image under `x ↦ 2^(-n) (1 + x/2)`. -/
def T (G : ℕ → Set ℝ) (n : ℕ) : Set ℝ := (fun x : ℝ => (1 / 2) ^ n * (1 + x / 2)) '' G n

/-- `0` and all copies `T_n` with `n ≥ 1`. -/
def Copies (G : ℕ → Set ℝ) : Set ℝ := {0} ∪ ⋃ n ≥ 1, T G n

/-- The interval in which nothing but `T_n` lies. -/
abbrev Part (n : ℕ) : Set ℝ := Set.Ioo (4 / 5 * (1 / 2) ^ n) (8 / 5 * (1 / 2) ^ n)

lemma pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity

variable {G : ℕ → Set ℝ}

lemma mem_copies {x : ℝ} : x ∈ Copies G ↔ x = 0 ∨ ∃ n ≥ 1, x ∈ T G n := by
  simp only [Copies, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]

/-! ### Step 2 -/

lemma T_bounds (hG : ∀ n, G n ⊆ Set.Icc 0 1) {n : ℕ} {x : ℝ} (hx : x ∈ T G n) :
    (1 / 2) ^ n ≤ x ∧ x ≤ 3 / 2 * (1 / 2) ^ n := by
  obtain ⟨s, hs, rfl⟩ := hx
  have b := hG n hs
  have p := pos n
  constructor <;> simp only <;> nlinarith [b.1, b.2]

lemma drop {i j : ℕ} (h : i < j) : (1 / 2 : ℝ) ^ j ≤ 1 / 2 * (1 / 2) ^ i := by
  rw [← pow_succ']
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma T_sub_part (hG : ∀ n, G n ⊆ Set.Icc 0 1) {n : ℕ} : T G n ⊆ Part n := fun x hx => by
  have b := T_bounds hG hx
  have p := pos n
  constructor <;> linarith

/-- There are gaps between different copies. -/
lemma part_eq (hG : ∀ n, G n ⊆ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    Copies G ∩ Part n = T G n := by
  ext x
  constructor
  · rintro ⟨h, h1, h2⟩
    have p := pos n
    rcases mem_copies.mp h with rfl | ⟨i, _, hx⟩
    · linarith
    · have b := T_bounds hG hx
      rcases lt_trichotomy i n with h | rfl | h
      · linarith [drop h]
      · exact hx
      · linarith [drop h]
  · exact fun hx => ⟨mem_copies.mpr (Or.inr ⟨n, hn, hx⟩), T_sub_part hG hx⟩

/-- The rounds take their course in `T_n` as in `G_n`. -/
lemma part_rounds (hG : ∀ n, G n ⊆ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n) (b : Ordinal.{0}) :
    rounds (Copies G) b ∩ Part n =
      (fun x : ℝ => (1 / 2) ^ n + (1 / 2) ^ n / 2 * x) '' rounds (G n) b := by
  refine rounds_copy (by positivity) ((part_eq hG hn).trans ?_) b
  exact Set.image_congr fun x _ => by ring

lemma copies_sub (hG : ∀ n, G n ⊆ Set.Icc 0 1) : Copies G ⊆ Set.Icc 0 1 := by
  intro x hx
  rcases mem_copies.mp hx with rfl | ⟨n, hn, hx⟩
  · simp
  · have b := T_bounds hG hx
    have d := drop (show 0 < n from hn)
    rw [pow_zero] at d
    have p := pos n
    constructor <;> linarith

lemma copies_countable (hc : ∀ n, (G n).Countable) : (Copies G).Countable :=
  (Set.countable_singleton _).union
    (Set.countable_iUnion fun n => Set.countable_iUnion fun _ => (hc n).image _)

lemma T_closed (hG : ∀ n, G n ⊆ Set.Icc 0 1) (cl : ∀ n, IsClosed (G n)) (n : ℕ) :
    IsClosed (T G n) :=
  ((isCompact_Icc.of_isClosed_subset (cl n) (hG n)).image (by fun_prop)).isClosed

/-- Only finitely many copies contain numbers above a positive bound, so `F(α)` is closed. -/
lemma copies_closed (hG : ∀ n, G n ⊆ Set.Icc 0 1) (cl : ∀ n, IsClosed (G n)) :
    IsClosed (Copies G) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have x0 : 0 ≤ x := closure_minimal (fun y hy => (copies_sub hG hy).1) isClosed_Ici hx
  rcases x0.eq_or_lt with rfl | x0
  · exact mem_copies.mpr (Or.inl rfl)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < x / 3 by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have few : Copies G ⊆ Set.Iic (x / 2) ∪ ⋃ n ∈ Finset.Icc 1 N, T G n := by
    intro y hy
    rcases mem_copies.mp hy with rfl | ⟨n, hn, hy⟩
    · exact Or.inl (show (0 : ℝ) ≤ x / 2 by linarith)
    · rcases le_or_gt n N with h | h
      · exact Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hn, h⟩) hy)
      · refine Or.inl (show y ≤ x / 2 from ?_)
        have b := T_bounds hG hy
        linarith [drop h, pos N]
  have closed : IsClosed (Set.Iic (x / 2) ∪ ⋃ n ∈ Finset.Icc 1 N, T G n) :=
    isClosed_Iic.union (isClosed_biUnion_finset fun n _ => T_closed hG cl n)
  rcases closure_minimal few closed hx with h | h
  · exact (not_le_of_gt (show x / 2 < x by linarith) h).elim
  · obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp h
    exact mem_copies.mpr (Or.inr ⟨n, (Finset.mem_Icc.mp hn).1, hx⟩)

/-- A sequence in which every ordinal smaller than `a` occurs infinitely often, and no other. -/
lemma sequence {a : Ordinal.{0}} (ha : (Set.Iio a).Countable) (a0 : 0 < a) :
    ∃ s : ℕ → Ordinal.{0}, (∀ n, s n < a) ∧ ∀ b < a, ∀ N, ∃ n ≥ N, s n = b := by
  obtain ⟨e, he⟩ := ha.exists_eq_range ⟨0, a0⟩
  refine ⟨fun n => e n.unpair.1, fun n => he.superset ⟨_, rfl⟩, fun b hb N => ?_⟩
  obtain ⟨i, rfl⟩ := he.subset hb
  exact ⟨Nat.pair i N, Nat.right_le_pair i N, by simp⟩

/-! ### Steps 3 and 4 -/

section rounds
variable {a : Ordinal.{0}} {s : ℕ → Ordinal.{0}}

/-- Step 3: the point `0` is still there after `b ≤ a` rounds. -/
lemma zero_left (hG : ∀ n, G n ⊆ Set.Icc 0 1) (often : ∀ b < a, ∀ N, ∃ n ≥ N, s n = b)
    (one : ∀ n, ∃ x, rounds (G n) (s n) = {x}) (b : Ordinal.{0}) (hb : b ≤ a) :
    (0 : ℝ) ∈ rounds (Copies G) b := by
  induction b using limitRecOn with
  | zero =>
    simp only [rounds, erase_zero]
    exact mem_copies.mpr (Or.inl rfl)
  | add_one b ih =>
    have lt : b < a := add_one_le_iff.mp hb
    have h0 := ih lt.le
    simp only [rounds] at h0 ⊢
    rw [erase_add_one]
    refine ⟨h0, ?_⟩
    rintro ⟨_, p, q, hp, hq, only⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < q / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨n, hn, rfl⟩ := often b lt (N + 1)
    obtain ⟨x, hx⟩ := one n
    -- the point of `T_n` that is left after `b` rounds
    have left := (part_rounds hG (by omega) (s n)).superset ⟨x, hx.superset rfl, rfl⟩
    have small := drop (show N < n by omega)
    have h1 := left.2.1
    have h2 := left.2.2
    have pn := pos n
    have := only _ left.1 (by linarith) (by linarith)
    linarith
  | limit l hl ih => exact (mem_limit hl).mpr fun b hbl => ih b hbl (hbl.le.trans hb)

/-- Step 4: after `a` rounds only `0` is left. -/
lemma only_zero (hG : ∀ n, G n ⊆ Set.Icc 0 1) (lt : ∀ n, s n < a)
    (often : ∀ b < a, ∀ N, ∃ n ≥ N, s n = b) (one : ∀ n, ∃ x, rounds (G n) (s n) = {x}) :
    rounds (Copies G) a = {0} := by
  ext x
  constructor
  · intro hx
    rcases mem_copies.mp (erase_sub _ hx) with h | ⟨n, hn, hT⟩
    · exact h
    · have hx' : x ∈ rounds (Copies G) (s n + 1) := erase_anti (add_one_le_iff.mpr (lt n)) hx
      have := (part_rounds hG hn _).subset ⟨hx', T_sub_part hG hT⟩
      obtain ⟨y, hy⟩ := one n
      simp only [rounds] at hy this
      rw [erase_add_one, hy, single_round, Set.image_empty] at this
      exact this.elim
  · rintro rfl
    exact zero_left hG often one a le_rfl

end rounds

/-- The sets `F(a)`, by recursion on `a`. -/
lemma construct (a : Ordinal.{0}) (ha : (Set.Iio a).Countable) :
    ∃ F : Set ℝ, IsClosed F ∧ F ⊆ Set.Icc 0 1 ∧ F.Countable ∧ ∃ x, rounds F a = {x} := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | a0
    · -- Step 1
      refine ⟨{0}, isClosed_singleton, by simp, Set.countable_singleton _, 0, ?_⟩
      simp only [rounds, erase_zero]
    · obtain ⟨s, lt, often⟩ := sequence ha (pos_iff_ne_zero.mpr a0)
      choose G cl hG co one using fun n =>
        ih (s n) (lt n) (ha.mono (Set.Iio_subset_Iio (lt n).le))
      exact ⟨Copies G, copies_closed hG cl, copies_sub hG, copies_countable co, 0,
        only_zero hG lt often one⟩

/-- logic.ordinals.every-number.proof-by-copies. For every finite or countable `a` there is a closed
and bounded set, finite or countable, even inside `[0, 1]`, of which exactly one point is left after
`a` rounds and nothing after `a + 1` rounds. -/
theorem every_number_by_copies (a : Ordinal.{0}) (ha : (Set.Iio a).Countable) :
    ∃ F : Set ℝ, IsClosed F ∧ Bornology.IsBounded F ∧ F.Countable ∧
      rounds F a ≠ ∅ ∧ rounds F (a + 1) = ∅ ∧
      F ⊆ Set.Icc 0 1 ∧ ∃ x, rounds F a = {x} := by
  obtain ⟨F, cl, sub, co, x, hx⟩ := construct a ha
  refine ⟨F, cl, (Metric.isBounded_Icc 0 1).subset sub, co, ?_, ?_, sub, x, hx⟩
  · rw [hx]
    exact (Set.singleton_nonempty x).ne_empty
  · simp only [rounds] at hx ⊢
    rw [erase_add_one, hx, single_round]

end Arche.Lessons.Next.N8Ordinals.EveryNumberCopies
