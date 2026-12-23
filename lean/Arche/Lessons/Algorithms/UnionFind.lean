import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

namespace Arche.Lessons.Algorithms.UnionFind

open Finset

/-! ### The forest `comb.algorithms.forest` and its operations -/

/-- Every element has a parent and a rank. -/
structure Forest (n : ℕ) where
  parent : Fin n → Fin n
  rank : Fin n → ℕ

variable {n : ℕ}

namespace Forest

/-- In the beginning every element is its own parent and has rank `0`. -/
def start (n : ℕ) : Forest n := ⟨id, fun _ => 0⟩

def IsRoot (s : Forest n) (x : Fin n) : Prop := s.parent x = x

/-- The cost of a find: the number of steps from an element to its parent that lead from `x` to
the first root. -/
noncomputable def cost (s : Forest n) (x : Fin n) : ℕ := sInf {k | s.IsRoot (s.parent^[k] x)}

/-- The root of `x`. -/
noncomputable def root (s : Forest n) (x : Fin n) : Fin n := s.parent^[s.cost x] x

open Classical in
/-- Find `x`, with path compression: every element on the way gets the root as its parent. -/
noncomputable def find (s : Forest n) (x : Fin n) : Forest n where
  parent y := if ∃ i ≤ s.cost x, y = s.parent^[i] x then s.root x else s.parent y
  rank := s.rank

/-- Link the root `u` under the root `v`, union by rank. -/
def link (s : Forest n) (u v : Fin n) : Forest n where
  parent := Function.update s.parent u v
  rank := if s.rank u = s.rank v then Function.update s.rank v (s.rank v + 1) else s.rank

/-- A link is applied to two different roots `u`, `v` with `r(u) ≤ r(v)`. -/
def CanLink (s : Forest n) (u v : Fin n) : Prop :=
  u ≠ v ∧ s.IsRoot u ∧ s.IsRoot v ∧ s.rank u ≤ s.rank v

end Forest

/-- An operation. -/
inductive Op (n : ℕ) where
  | find (x : Fin n)
  | link (u v : Fin n)

/-- All links of the sequence are allowed at the moment when they are carried out. -/
def Allowed : Forest n → List (Op n) → Prop
  | _, [] => True
  | s, .find x :: l => Allowed (s.find x) l
  | s, .link u v :: l => s.CanLink u v ∧ Allowed (s.link u v) l

/-- The forest after the operations. -/
noncomputable def after : Forest n → List (Op n) → Forest n
  | s, [] => s
  | s, .find x :: l => after (s.find x) l
  | s, .link u v :: l => after (s.link u v) l

/-- The costs of the finds, in their order. -/
noncomputable def costs : Forest n → List (Op n) → List ℕ
  | _, [] => []
  | s, .find x :: l => s.cost x :: costs (s.find x) l
  | s, .link u v :: l => costs (s.link u v) l

/-! ### The tower and `log*` -/

/-- `t 0 = 1` and `t (j + 1) = 2 ^ t j`. -/
def t : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ t j

/-- The smallest `j` with `n ≤ t j`. -/
noncomputable def logStar (n : ℕ) : ℕ := sInf {j | n ≤ t j}

theorem lt_t (j : ℕ) : j < t j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih => exact lt_of_le_of_lt ih Nat.lt_two_pow_self

theorem t_mono : Monotone t := monotone_nat_of_le_succ fun _ => Nat.lt_two_pow_self.le

theorem le_t_logStar (n : ℕ) : n ≤ t (logStar n) :=
  Nat.sInf_mem (s := {j | n ≤ t j}) ⟨n, (lt_t n).le⟩

theorem logStar_le {n j : ℕ} : logStar n ≤ j ↔ n ≤ t j :=
  ⟨fun h => (le_t_logStar n).trans (t_mono h), fun h => Nat.sInf_le h⟩

theorem logStar_mono : Monotone logStar := fun _ n h => logStar_le.mpr (h.trans (le_t_logStar n))

theorem one_le_logStar (hn : 2 ≤ n) : 1 ≤ logStar n := by
  by_contra h
  have := logStar_le.mp (show logStar n ≤ 0 by omega)
  change n ≤ 1 at this
  omega

theorem logStar_le_five (h : n ≤ 2 ^ 65536) : logStar n ≤ 5 := by
  have e : t 4 = 65536 := by simp [t]
  refine logStar_le.mpr ?_
  exact h.trans_eq (congrArg (2 ^ ·) e.symm)

/-- Step 4. A rank that occurs lies in one of the groups `0, …, L - 1`. The group of the rank `r`
is `logStar r`: this is `0` for `r ≤ 1` and `j` for `t (j - 1) < r ≤ t j`. -/
theorem group_lt (hn : 2 ≤ n) {r : ℕ} (h : 2 ^ r ≤ n) : logStar r + 1 ≤ logStar n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (one_le_logStar hn)
  have h1 := le_t_logStar n
  rw [hk] at h1 ⊢
  have : r ≤ t k := (Nat.pow_le_pow_iff_right (by norm_num)).mp (h.trans h1)
  exact Nat.succ_le_succ (logStar_le.mpr this)

/-! ### Step 1: paths and ranks -/
namespace Forest
variable (s : Forest n)

/-- The rank of an element that is not a root is smaller than that of its parent. -/
def Rising : Prop := ∀ x, ¬ s.IsRoot x → s.rank x < s.rank (s.parent x)

variable {s}

theorem exists_root (h : s.Rising) (x : Fin n) : ∃ k, s.IsRoot (s.parent^[k] x) := by
  obtain ⟨M, hM⟩ := (Set.finite_range s.rank).bddAbove
  have hM : ∀ x, s.rank x ≤ M := fun x => hM ⟨x, rfl⟩
  by_contra c
  have c := not_exists.mp c
  have grow : ∀ k, k ≤ s.rank (s.parent^[k] x) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_of_lt (ih.trans_lt (h _ (c k)))
  have := grow (M + 1)
  have := hM (s.parent^[M + 1] x)
  omega

theorem root_isRoot (h : s.Rising) (x : Fin n) : s.IsRoot (s.root x) :=
  Nat.sInf_mem (s := {k | s.IsRoot (s.parent^[k] x)}) (exists_root h x)

theorem not_root {x : Fin n} {i : ℕ} (hi : i < s.cost x) : ¬ s.IsRoot (s.parent^[i] x) :=
  Nat.notMem_of_lt_sInf hi

/-- Along a path the ranks increase at every step. -/
theorem rank_path (h : s.Rising) (x : Fin n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.cost x) :
    s.rank (s.parent^[i] x) + (j - i) ≤ s.rank (s.parent^[j] x) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := h _ (not_root (x := x) (i := j) (by omega))
    rw [Function.iterate_succ_apply']
    omega

theorem path_inj (h : s.Rising) (x : Fin n) {i j : ℕ} (hi : i ≤ s.cost x) (hj : j ≤ s.cost x)
    (e : s.parent^[i] x = s.parent^[j] x) : i = j := by
  rcases le_total i j with l | l
  · have := rank_path h x l hj; rw [e] at this; omega
  · have := rank_path h x l hi; rw [e] at this; omega

/-- The root is the only function that is constant along paths and fixes the roots. -/
theorem root_unique (h : s.Rising) (R : Fin n → Fin n) (h1 : ∀ x, R (s.parent x) = R x)
    (h2 : ∀ x, s.IsRoot x → R x = x) (x : Fin n) : s.root x = R x := by
  have it : ∀ k, R (s.parent^[k] x) = R x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', h1, ih]
  rw [← h2 _ (root_isRoot h x)]
  exact it _

theorem root_of_isRoot {x : Fin n} (hx : s.IsRoot x) : s.root x = x := by
  have : s.cost x = 0 := Nat.le_zero.mp (Nat.sInf_le (show s.IsRoot (s.parent^[0] x) from hx))
  rw [root, this]; rfl

theorem root_parent (h : s.Rising) (x : Fin n) : s.root (s.parent x) = s.root x := by
  by_cases hx : s.IsRoot x
  · rw [show s.parent x = x from hx]
  · have pos : s.cost x ≠ 0 := fun e => hx (by
      have := root_isRoot h x
      rwa [root, e] at this)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have : s.cost (s.parent x) = k := by
      refine le_antisymm (Nat.sInf_le ?_) ?_
      · have := root_isRoot h x
        rwa [root, hk, Nat.succ_eq_add_one, Function.iterate_succ_apply] at this
      · by_contra c
        have := root_isRoot h (s.parent x)
        rw [root, ← Function.iterate_succ_apply] at this
        exact not_root (x := x) (by omega) this
    rw [root, root, this, hk, Nat.succ_eq_add_one, Function.iterate_succ_apply]

/-! ### What the operations do -/

/-- An element on the way that is not the root has a smaller rank than the root. -/
theorem on_path (h : s.Rising) (x : Fin n) {i : ℕ} (hi : i ≤ s.cost x) :
    s.root (s.parent^[i] x) = s.root x ∧
      (s.parent^[i] x = s.root x ∨ i < s.cost x ∧
        s.rank (s.parent (s.parent^[i] x)) ≤ s.rank (s.root x)) := by
  constructor
  · clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', root_parent h, ih]
  · rcases hi.eq_or_lt with e | l
    · left; rw [e]; rfl
    · right
      refine ⟨l, ?_⟩
      have := rank_path h x (show i + 1 ≤ s.cost x from l) le_rfl
      rw [Function.iterate_succ_apply'] at this
      exact (Nat.le_add_right _ _).trans this

theorem find_rising (h : s.Rising) (x : Fin n) : (s.find x).Rising := by
  intro y hy
  unfold IsRoot at hy
  simp only [find] at hy ⊢
  split_ifs at hy ⊢ with p
  · obtain ⟨i, hi, rfl⟩ := p
    rcases (on_path h x hi).2 with e | ⟨l, r⟩
    · exact absurd e.symm hy
    · exact (h _ (not_root l)).trans_le r
  · exact h y hy

/-- A find changes no class: every element keeps its root. -/
theorem find_root (h : s.Rising) (x y : Fin n) : (s.find x).root y = s.root y := by
  refine root_unique (find_rising h x) s.root (fun y => ?_) (fun y hy => ?_) y
  · simp only [find]
    split_ifs with p
    · obtain ⟨i, hi, rfl⟩ := p
      rw [(on_path h x hi).1, root_of_isRoot (root_isRoot h x)]
    · exact root_parent h y
  · unfold IsRoot at hy
    simp only [find] at hy
    split_ifs at hy with p
    · rw [← hy, root_of_isRoot (root_isRoot h x)]
    · exact root_of_isRoot hy

theorem link_rank_le (u v y : Fin n) : s.rank y ≤ (s.link u v).rank y := by
  simp only [link]
  split_ifs
  · by_cases e : y = v
    · subst e; simp
    · rw [Function.update_of_ne e]
  · rfl

theorem link_rank_ne (u v y : Fin n) (hy : y ≠ v) : (s.link u v).rank y = s.rank y := by
  simp only [link]
  split_ifs
  · rw [Function.update_of_ne hy]
  · rfl

/-- When `u` is linked under `v`, the rank of `v` is afterwards larger than that of `u`. -/
theorem link_rank_lt {u v : Fin n} (c : s.CanLink u v) : s.rank u < (s.link u v).rank v := by
  simp only [link]
  split_ifs with e
  · rw [Function.update_self, e]; exact Nat.lt_succ_self _
  · exact lt_of_le_of_ne c.2.2.2 e

theorem link_rising (h : s.Rising) {u v : Fin n} (c : s.CanLink u v) : (s.link u v).Rising := by
  intro y hy
  by_cases e : y = u
  · subst e
    rw [link_rank_ne _ _ _ c.1]
    simpa [link] using link_rank_lt c
  · have p : (s.link u v).parent y = s.parent y := Function.update_of_ne e ..
    unfold IsRoot at hy
    rw [p] at hy ⊢
    have ne : y ≠ v := by rintro rfl; exact hy c.2.2.1
    rw [link_rank_ne _ _ _ ne]
    exact (h y hy).trans_le (link_rank_le ..)

/-- A link unites the class of `u` with that of `v` and changes no other class. -/
theorem link_root (h : s.Rising) {u v : Fin n} (c : s.CanLink u v) (y : Fin n) :
    (s.link u v).root y = if s.root y = u then v else s.root y := by
  refine root_unique (link_rising h c) (fun y => if s.root y = u then v else s.root y)
    (fun y => ?_) (fun y hy => ?_) y
  · by_cases e : y = u
    · subst e
      have : (s.link y v).parent y = v := Function.update_self ..
      simp [this, root_of_isRoot c.2.1, root_of_isRoot c.2.2.1, c.1.symm]
    · have : (s.link u v).parent y = s.parent y := Function.update_of_ne e ..
      simp only [this, root_parent h]
  · by_cases e : y = u
    · subst e
      have : (s.link y v).parent y = v := Function.update_self ..
      exact absurd (this.symm.trans hy) c.1.symm
    · have : (s.link u v).parent y = s.parent y := Function.update_of_ne e ..
      have hy : s.IsRoot y := this.symm.trans hy
      simp [root_of_isRoot hy, e]

/-! ### Step 2: few elements have a high rank -/

/-- For every `r` there are sets `K y`, for the elements `y` that have reached the rank `r`: the
class of `y` at that moment. Each has at least `2 ^ r` elements; the root of an element of `K y`
is still `y`, or it has a rank larger than `r`; and the sets are disjoint. -/
def Witnessed (s : Forest n) : Prop := ∀ r, ∃ K : Fin n → Finset (Fin n),
  (∀ y, r ≤ s.rank y → 2 ^ r ≤ (K y).card ∧ ∀ z ∈ K y, s.root z = y ∨ r < s.rank (s.root z)) ∧
  ∀ y y', r ≤ s.rank y → r ≤ s.rank y' → y ≠ y' → Disjoint (K y) (K y')

/-- A class whose root has rank `r` has at least `2 ^ r` elements. -/
def Large (s : Forest n) : Prop :=
  ∀ y, s.IsRoot y → 2 ^ s.rank y ≤ (univ.filter fun z => s.root z = y).card

theorem link_large (h : s.Rising) (hl : s.Large) {u v : Fin n} (c : s.CanLink u v) :
    (s.link u v).Large ∧ 2 ^ s.rank u + 2 ^ s.rank v ≤
      (univ.filter fun z => (s.link u v).root z = v).card := by
  have two : 2 ^ s.rank u + 2 ^ s.rank v ≤
      (univ.filter fun z => (s.link u v).root z = v).card := by
    refine (Nat.add_le_add (hl u c.2.1) (hl v c.2.2.1)).trans ?_
    rw [← card_union_of_disjoint]
    · refine card_le_card fun z hz => ?_
      rw [mem_filter, link_root h c]
      rcases mem_union.mp hz with m | m
      · simp [(mem_filter.mp m).2]
      · simp [(mem_filter.mp m).2]
    · exact disjoint_filter.mpr fun z _ h1 h2 => c.1 (h1.symm.trans h2)
  refine ⟨fun y hy => ?_, two⟩
  by_cases e : y = v
  · subst e
    refine le_trans ?_ two
    simp only [link]
    split_ifs with q
    · rw [Function.update_self, q, pow_succ]; omega
    · exact Nat.le_add_left _ _
  · rw [link_rank_ne _ _ _ e]
    have yu : y ≠ u := by
      rintro rfl
      have : (s.link y v).parent y = v := Function.update_self ..
      exact c.1.symm (this.symm.trans hy)
    have p : (s.link u v).parent y = s.parent y := Function.update_of_ne yu ..
    have hy' : s.IsRoot y := p.symm.trans hy
    refine (hl y hy').trans (card_le_card fun z hz => ?_)
    rw [mem_filter, link_root h c]
    simp [(mem_filter.mp hz).2, yu]

theorem link_witnessed (h : s.Rising) (hl : s.Large) (hw : s.Witnessed) {u v : Fin n}
    (c : s.CanLink u v) : (s.link u v).Witnessed := by
  intro r
  obtain ⟨K, k1, k2⟩ := hw r
  have lt := link_rank_lt c
  -- an old set keeps its property
  have keep : ∀ y, r ≤ s.rank y → ∀ z ∈ K y,
      (s.link u v).root z = y ∨ r < (s.link u v).rank ((s.link u v).root z) := by
    intro y hy z hz
    rw [link_root h c]
    by_cases e : s.root z = u
    · right
      rw [ite_eq_left e]
      rcases (k1 y hy).2 z hz with m | m
      · rw [← m, e] at hy; exact hy.trans_lt lt
      · rw [e] at m; exact m.trans lt
    · rw [ite_eq_right e]
      exact ((k1 y hy).2 z hz).imp_right fun m => m.trans_le (link_rank_le ..)
  by_cases new : s.rank u = s.rank v ∧ r = s.rank v + 1
  -- `v` reaches the rank `r`
  · obtain ⟨eq, hr⟩ := new
    have old : ∀ y, y ≠ v → r ≤ (s.link u v).rank y → r ≤ s.rank y := fun y hy h => by
      rwa [link_rank_ne _ _ _ hy] at h
    have dis : ∀ y, r ≤ s.rank y →
        Disjoint (K y) (univ.filter fun z => (s.link u v).root z = v) := by
      intro y hy
      refine disjoint_left.mpr fun z hz hv => ?_
      have hv := (mem_filter.mp hv).2
      have small : s.rank (s.root z) = s.rank v := by
        rw [link_root h c] at hv
        split_ifs at hv with e
        · rw [e, eq]
        · rw [hv]
      rcases (k1 y hy).2 z hz with m | m
      · rw [m] at small; omega
      · omega
    refine ⟨Function.update K v (univ.filter fun z => (s.link u v).root z = v), ?_, ?_⟩
    · intro y hy
      by_cases e : y = v
      · subst e
        rw [Function.update_self]
        refine ⟨?_, fun z hz => .inl (mem_filter.mp hz).2⟩
        have := (link_large h hl c).2
        rw [hr, pow_succ]; rw [eq] at this; omega
      · rw [Function.update_of_ne e]
        exact ⟨(k1 y (old y e hy)).1, keep y (old y e hy)⟩
    · intro y y' hy hy' ne
      by_cases e : y = v
      · subst e
        rw [Function.update_self, Function.update_of_ne ne.symm]
        exact (dis y' (old y' ne.symm hy')).symm
      · by_cases e' : y' = v
        · subst e'
          rw [Function.update_self, Function.update_of_ne e]
          exact dis y (old y e hy)
        · rw [Function.update_of_ne e, Function.update_of_ne e']
          exact k2 y y' (old y e hy) (old y' e' hy') ne
  -- no element reaches the rank `r`
  · have old : ∀ y, r ≤ (s.link u v).rank y → r ≤ s.rank y := by
      intro y hy
      by_cases e : y = v
      · subst e
        simp only [link] at hy
        split_ifs at hy with q
        · rw [Function.update_self] at hy
          have : r ≠ s.rank y + 1 := fun e => new ⟨q, e⟩
          omega
        · exact hy
      · rwa [link_rank_ne _ _ _ e] at hy
    exact ⟨K, fun y hy => ⟨(k1 y (old y hy)).1, keep y (old y hy)⟩,
      fun y y' hy hy' => k2 y y' (old y hy) (old y' hy')⟩

/-- Step 2. At most `n / 2 ^ r` elements have reached the rank `r`. -/
theorem few (hw : s.Witnessed) (r : ℕ) :
    (univ.filter fun y => r ≤ s.rank y).card * 2 ^ r ≤ n := by
  obtain ⟨K, k1, k2⟩ := hw r
  calc (univ.filter fun y => r ≤ s.rank y).card * 2 ^ r
      = ∑ y ∈ univ.filter fun y => r ≤ s.rank y, 2 ^ r := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ univ.filter fun y => r ≤ s.rank y, (K y).card :=
        sum_le_sum fun y hy => (k1 y (mem_filter.mp hy).2).1
    _ = ((univ.filter fun y => r ≤ s.rank y).biUnion K).card := (card_biUnion fun y hy y' hy' ne =>
        k2 y y' (mem_filter.mp hy).2 (mem_filter.mp hy').2 ne).symm
    _ ≤ n := by simpa using card_le_univ ((univ.filter fun y => r ≤ s.rank y).biUnion K)

/-- An element of rank `r` exists only if `2 ^ r ≤ n`. -/
theorem rank_le (hw : s.Witnessed) (y : Fin n) : 2 ^ s.rank y ≤ n := by
  have := few hw (s.rank y)
  have : 1 ≤ (univ.filter fun z => s.rank y ≤ s.rank z).card :=
    card_pos.mpr ⟨y, by simp⟩
  nlinarith [Nat.zero_le (2 ^ s.rank y)]

/-- Step 3. A find costs at most `log₂ n`. -/
theorem cost_le (h : s.Rising) (hw : s.Witnessed) (x : Fin n) :
    (s.cost x : ℝ) ≤ Real.logb 2 n := by
  have h1 := rank_path h x (Nat.zero_le _) le_rfl
  have h2 := rank_le hw (s.parent^[s.cost x] x)
  have h3 : 2 ^ s.cost x ≤ n := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2
  have np : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by rintro rfl; exact x.elim0))
  rw [Real.le_logb_iff_rpow_le (by norm_num) np, Real.rpow_natCast]
  exact_mod_cast h3

end Forest

/-! ### Steps 5 and 6: charging the steps -/
open Forest

/-- `c x` is the number of steps charged to `x` so far. After `c x` such steps the rank of the
parent of `x` exceeds that of `x` by more than `c x`, and all these ranks lay in the group of
`x`. A root has no charges. -/
structure Charged (s : Forest n) (c : Fin n → ℕ) : Prop where
  root : ∀ x, s.IsRoot x → c x = 0
  parent : ∀ x, ¬ s.IsRoot x → c x + s.rank x + 1 ≤ s.rank (s.parent x)
  group : ∀ x, c x + s.rank x ≤ t (logStar (s.rank x))

theorem Charged.rising {s : Forest n} {c : Fin n → ℕ} (h : Charged s c) : s.Rising :=
  fun x hx => by have := h.parent x hx; omega

/-- All that is known about the forest at any moment. -/
structure Inv (s : Forest n) (c : Fin n → ℕ) : Prop where
  charged : Charged s c
  large : s.Large
  witnessed : s.Witnessed

theorem inv_start (n : ℕ) : Inv (start n) fun _ => 0 := by
  have r : ∀ x, (start n).root x = x := fun x => root_of_isRoot rfl
  refine ⟨⟨fun _ _ => rfl, fun x hx => absurd rfl hx, fun x => ?_⟩, fun y _ => ?_, fun r' => ?_⟩
  · simpa using le_t_logStar _
  · simp only [r]
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · refine ⟨fun y => {y}, fun y hy => ?_, fun y y' _ _ ne => by simpa using ne⟩
    have : r' = 0 := Nat.le_zero.mp hy
    subst this
    exact ⟨by simp, fun z hz => .inl (by rw [r]; simpa using hz)⟩

theorem inv_link {s : Forest n} {c : Fin n → ℕ} (h : Inv s c) {u v : Fin n} (l : s.CanLink u v) :
    Inv (s.link u v) c := by
  have ri := h.charged.rising
  have cu := h.charged.root u l.2.1
  have cv := h.charged.root v l.2.2.1
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩, (link_large ri h.large l).1,
    link_witnessed ri h.large h.witnessed l⟩
  · by_cases e : x = u
    · rw [e, cu]
    · have p : (s.link u v).parent x = s.parent x := Function.update_of_ne e ..
      exact h.charged.root x (p.symm.trans hx)
  · by_cases e : x = u
    · subst e
      have p : (s.link x v).parent x = v := Function.update_self ..
      rw [p, cu, link_rank_ne _ _ _ l.1]
      have := link_rank_lt l
      omega
    · have p : (s.link u v).parent x = s.parent x := Function.update_of_ne e ..
      have hx' : ¬ s.IsRoot x := fun r => hx (p.trans r)
      have ne : x ≠ v := by rintro rfl; exact hx' l.2.2.1
      rw [p, link_rank_ne _ _ _ ne]
      exact (h.charged.parent x hx').trans (link_rank_le ..)
  · by_cases e : x = v
    · subst e; rw [cv, Nat.zero_add]; exact le_t_logStar _
    · rw [link_rank_ne _ _ _ e]; exact h.charged.group x

/-- A step at `y` on the way from `x` is charged to `y` if it does not lead to a root and leads to
a rank of the same group. -/
def ChargedStep (s : Forest n) (x y : Fin n) : Prop :=
  ∃ i, i + 1 < s.cost x ∧ y = s.parent^[i] x ∧
    logStar (s.rank y) = logStar (s.rank (s.parent y))

/-- A sequence that does not decrease changes at most `f k` times in `k` steps. -/
theorem changes (f : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, f i ≤ f (i + 1)) :
    ((range k).filter fun i => f i ≠ f (i + 1)).card ≤ f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih fun i hi => h i (by omega)
    have := h k (by omega)
    rw [range_add_one, filter_insert]
    split_ifs with e
    · rw [card_insert_of_notMem (by simp)]; omega
    · omega

open Classical in
/-- Steps 5 and 6 for one find: at most `log* n` steps are not charged to elements, and the
charges of the elements obey their bounds again. -/
theorem inv_find (hn : 2 ≤ n) {s : Forest n} {c : Fin n → ℕ} (h : Inv s c) (x : Fin n) :
    ∃ c' : Fin n → ℕ, Inv (s.find x) c' ∧ s.cost x + ∑ y, c y ≤ logStar n + ∑ y, c' y := by
  have ri := h.charged.rising
  refine ⟨fun y => c y + if ChargedStep s x y then 1 else 0,
    ⟨⟨fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩, ?_, ?_⟩, ?_⟩
  -- a root of the new forest was a root and is not charged
  · have hy : s.IsRoot y := by
      have := find_root ri x y
      rw [root_of_isRoot hy] at this
      rw [this]; exact root_isRoot ri y
    have : ¬ ChargedStep s x y := by
      rintro ⟨i, hi, rfl, -⟩; exact not_root (by omega) hy
    simp [this, h.charged.root y hy]
  · have rk : (s.find x).rank = s.rank := rfl
    unfold IsRoot at hy
    rw [rk]
    by_cases p : ∃ i ≤ s.cost x, y = s.parent^[i] x
    · have pa : (s.find x).parent y = s.root x := ite_eq_left p
      rw [pa] at hy ⊢
      obtain ⟨i, hi, hyi⟩ := p
      rcases (on_path ri x hi).2 with e | ⟨l, r⟩
      · exact absurd (hyi.trans e).symm hy
      · rw [← hyi] at r
        have q := h.charged.parent y (hyi ▸ not_root l)
        split_ifs with ch
        -- a charged step: the new parent has a larger rank than the old one
        · obtain ⟨j, hj, hyj, -⟩ := ch
          have g := rank_path ri x (show j + 1 ≤ s.cost x by omega) le_rfl
          rw [Function.iterate_succ_apply', ← hyj] at g
          change _ ≤ s.rank (s.root x) at g
          omega
        · omega
    · have pa : (s.find x).parent y = s.parent y := ite_eq_right p
      rw [pa] at hy ⊢
      have : ¬ ChargedStep s x y := fun ⟨i, hi, e, _⟩ => p ⟨i, by omega, e⟩
      simpa [this] using h.charged.parent y hy
  · change _ + s.rank y ≤ t (logStar (s.rank y))
    split_ifs with ch
    -- the rank of the old parent lies in the group of `y`
    · obtain ⟨j, hj, hyj, g⟩ := ch
      have q := h.charged.parent y (hyj ▸ not_root (by omega))
      have := le_t_logStar (s.rank (s.parent y))
      rw [← g] at this
      omega
    · exact h.charged.group y
  · intro y hy
    have hy : s.IsRoot y := by
      have := find_root ri x y
      rw [root_of_isRoot hy] at this
      rw [this]; exact root_isRoot ri y
    simp only [find_root ri]
    exact h.large y hy
  · intro r
    obtain ⟨K, k1, k2⟩ := h.witnessed r
    exact ⟨K, fun y hy => ⟨(k1 y hy).1, fun z hz => by
      rw [find_root ri]; exact (k1 y hy).2 z hz⟩, k2⟩
  -- the count
  · rw [sum_add_distrib, sum_boole, Nat.cast_id]
    have L1 := one_le_logStar hn
    rcases Nat.eq_zero_or_pos (s.cost x) with e | pos
    · rw [e]; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' pos
    let f : ℕ → ℕ := fun i => logStar (s.rank (s.parent^[i] x))
    have ch := changes f d fun i hi => logStar_mono (by
      have := rank_path ri x (Nat.le_succ i) (show i + 1 ≤ s.cost x by omega)
      exact (Nat.le_add_right _ _).trans this)
    have fd : f d + 1 ≤ logStar n := group_lt hn (rank_le h.witnessed _)
    have same : ((range d).filter fun i => f i = f (i + 1)).card ≤
        (univ.filter fun y => ChargedStep s x y).card := by
      refine card_le_card_of_injOn (fun i => s.parent^[i] x) ?_ ?_
      · intro i hi
        obtain ⟨m, g⟩ := mem_filter.mp (mem_coe.mp hi)
        have m := mem_range.mp m
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, i, by omega, rfl, ?_⟩)
        have g : logStar _ = logStar (s.rank (s.parent^[i + 1] x)) := g
        rwa [Function.iterate_succ_apply'] at g
      · intro i hi j hj e
        have m := mem_range.mp (mem_filter.mp (mem_coe.mp hi)).1
        have m' := mem_range.mp (mem_filter.mp (mem_coe.mp hj)).1
        exact path_inj ri x (by omega) (by omega) e
    have total := card_filter_add_card_filter_not (s := range d) (fun i => f i = f (i + 1))
    rw [card_range] at total
    change _ + ((range d).filter fun i => f i ≠ f (i + 1)).card = d at total
    omega

/-- Step 6. All charges together are at most `n + (L - 1) n / 2`. -/
theorem charges (hn : 2 ≤ n) {s : Forest n} {c : Fin n → ℕ} (h : Inv s c) :
    2 * ∑ x, c x ≤ 2 * n + (logStar n - 1) * n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (one_le_logStar hn)
  have maps : ∀ x ∈ (univ : Finset (Fin n)), logStar (s.rank x) ∈ range (k + 1) := fun x _ => by
    have := group_lt hn (rank_le h.witnessed x)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to maps, sum_range_succ', hk, Nat.add_sub_cancel]
  -- the group `0`
  have g0 : ∑ x ∈ univ.filter (fun x => logStar (s.rank x) = 0), c x ≤ n := by
    calc _ ≤ ∑ x ∈ univ.filter (fun x => logStar (s.rank x) = 0), 1 := by
          refine sum_le_sum fun x hx => ?_
          have := h.charged.group x
          rw [(mem_filter.mp hx).2] at this
          change _ ≤ 1 at this
          omega
      _ ≤ n := by
          rw [← card_eq_sum_ones]
          simpa using card_le_univ (univ.filter fun x => logStar (s.rank x) = 0)
  -- the group `j + 1`
  have g1 : ∀ j ∈ range k,
      2 * ∑ x ∈ univ.filter (fun x => logStar (s.rank x) = j + 1), c x ≤ n := by
    intro j _
    have few := few h.witnessed (t j + 1)
    have sub : (univ.filter fun x => logStar (s.rank x) = j + 1).card ≤
        (univ.filter fun x => t j + 1 ≤ s.rank x).card := by
      refine card_le_card fun x hx => ?_
      have e := (mem_filter.mp hx).2
      have : ¬ s.rank x ≤ t j := fun l => by have := logStar_le.mpr l; omega
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have bound : ∑ x ∈ univ.filter (fun x => logStar (s.rank x) = j + 1), c x ≤
        (univ.filter fun x => logStar (s.rank x) = j + 1).card * t (j + 1) := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      have := h.charged.group x
      rw [(mem_filter.mp hx).2] at this
      omega
    have e : 2 ^ (t j + 1) = 2 * t (j + 1) := by rw [pow_succ, Nat.mul_comm]; rfl
    rw [e] at few
    calc _ ≤ 2 * ((univ.filter fun x => logStar (s.rank x) = j + 1).card * t (j + 1)) :=
          Nat.mul_le_mul_left _ bound
      _ = (univ.filter fun x => logStar (s.rank x) = j + 1).card * (2 * t (j + 1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ sub).trans few
  have g := sum_le_sum g1
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at g
  omega

/-- The invariants hold after any allowed sequence, every find in it costs at most `log₂ n`, and
at most `log* n` steps of each find are not charged to elements. -/
theorem inv_after (hn : 2 ≤ n) (l : List (Op n)) (s : Forest n) (c : Fin n → ℕ) (h : Inv s c)
    (a : Allowed s l) : (∀ k ∈ costs s l, (k : ℝ) ≤ Real.logb 2 n) ∧
      ∃ c' : Fin n → ℕ, Inv (after s l) c' ∧
        (costs s l).sum + ∑ y, c y ≤ (costs s l).length * logStar n + ∑ y, c' y := by
  induction l generalizing s c with
  | nil => exact ⟨by simp [costs], c, h, by simp [costs]⟩
  | cons o l ih =>
    cases o with
    | find x =>
      obtain ⟨c1, h1, b1⟩ := inv_find hn h x
      obtain ⟨i1, c2, h2, b2⟩ := ih (s.find x) c1 h1 a
      refine ⟨fun k hk => ?_, c2, h2, ?_⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact cost_le h.charged.rising h.witnessed x
        · exact i1 k hk
      · simp only [costs, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    | link u v => exact ih (s.link u v) c (inv_link h a.1) a.2

/-- comb.algorithms.union-find.proof. Begin with `n ≥ 2` classes of one element each and carry
out any allowed sequence of finds and links; the list `costs` has one entry for each of the `m`
finds. Every find costs at most `log₂ n` (a), all together at most `(m + n) log* n` (b);
`log* n ≤ 5` for `n ≤ 2 ^ 65536`, so that for `m ≥ n` the average is then at most `10`. At any
moment going to parents leads from every element to its root, a find changes no root and no
rank, and a link of `u` under `v` gives the class of `u` the root `v` and changes no other
class. -/
theorem union_find (n : ℕ) (hn : 2 ≤ n) (l : List (Op n)) (hl : Allowed (start n) l) :
    (∀ k ∈ costs (start n) l, (k : ℝ) ≤ Real.logb 2 n) ∧
    (costs (start n) l).sum ≤ ((costs (start n) l).length + n) * logStar n ∧
    (n ≤ 2 ^ 65536 → logStar n ≤ 5 ∧ (n ≤ (costs (start n) l).length →
      (costs (start n) l).sum ≤ 10 * (costs (start n) l).length)) ∧
    (∀ x, (after (start n) l).IsRoot ((after (start n) l).root x)) ∧
    (∀ x y, ((after (start n) l).find x).root y = (after (start n) l).root y ∧
      ((after (start n) l).find x).rank y = (after (start n) l).rank y) ∧
    ∀ u v, (after (start n) l).CanLink u v → ∀ y, ((after (start n) l).link u v).root y =
      if (after (start n) l).root y = u then v else (after (start n) l).root y := by
  obtain ⟨a, c, h, b⟩ := inv_after hn l (start n) _ (inv_start n) hl
  have ri := h.charged.rising
  -- Step 7
  have b : (costs (start n) l).sum ≤ ((costs (start n) l).length + n) * logStar n := by
    have q := charges hn h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (one_le_logStar hn)
    rw [hk] at q b ⊢
    rw [Nat.add_sub_cancel] at q
    rw [sum_const_zero] at b
    nlinarith [Nat.zero_le (k * n)]
  refine ⟨a, b, fun big => ⟨logStar_le_five big, fun m => ?_⟩, root_isRoot ri,
    fun x y => ⟨find_root ri x y, rfl⟩, fun u v c y => link_root ri c y⟩
  have five := logStar_le_five big
  calc _ ≤ _ := b
    _ ≤ ((costs (start n) l).length + (costs (start n) l).length) * 5 :=
        Nat.mul_le_mul (by omega) five
    _ = _ := by ring

end Arche.Lessons.Algorithms.UnionFind
