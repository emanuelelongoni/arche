import Arche.Lessons.Next.N9Points.Stone
import Arche.Lessons.Recognition.Cantor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic

/-!
# Points found again in an algebra of intervals

The finite unions of intervals `[a,b)` with rational ends in the real interval `[0,1)`, their
ultrafilters, and the space of the ultrafilters.
-/

namespace Arche.Lessons.Next.N9Points.HalfOpen

open Arche.Lessons.TruthInStructures.Stone Arche.Lessons.Next.N9Points.Stone

/-- The real interval `[0,1)`. -/
abbrev I := Set.Ico (0 : ℝ) 1

/-- The interval `[a,b)` in `[0,1)`. -/
def cell (a b : ℚ) : Set I := {x | (a : ℝ) ≤ x ∧ (x : ℝ) < b}

lemma mem_cell {a b : ℚ} {x : I} : x ∈ cell a b ↔ (a : ℝ) ≤ x ∧ (x : ℝ) < b := Iff.rfl

/-- A finite union of intervals `[a,b)` with rational `0 ≤ a < b ≤ 1`; the empty union is `∅`. -/
def IsUnion (U : Set I) : Prop :=
  ∃ t : Finset (ℚ × ℚ), (∀ q ∈ t, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1) ∧ U = ⋃ q ∈ t, cell q.1 q.2

/-! ### The algebra -/

lemma isUnion_empty : IsUnion ∅ := ⟨∅, by simp, by simp⟩

lemma isUnion_cell (a b : ℚ) : IsUnion (cell a b) := by
  by_cases h : max a 0 < min b 1
  · refine ⟨{(max a 0, min b 1)}, by simpa using h, ?_⟩
    ext x
    have h0 := x.2.1
    have h1 := x.2.2
    simp [mem_cell, h0, h1]
  · convert isUnion_empty
    refine Set.eq_empty_of_forall_notMem fun x hx => h ?_
    have h0 := x.2.1
    have h1 := x.2.2
    have : ((max a 0 : ℚ) : ℝ) < (min b 1 : ℚ) := by
      push_cast
      exact (max_le hx.1 h0).trans_lt (lt_min hx.2 h1)
    exact_mod_cast this

lemma IsUnion.union {U V : Set I} (hU : IsUnion U) (hV : IsUnion V) : IsUnion (U ∪ V) := by
  classical
  obtain ⟨t, ht, rfl⟩ := hU
  obtain ⟨t', ht', rfl⟩ := hV
  refine ⟨t ∪ t', fun q hq => (Finset.mem_union.mp hq).elim (ht q) (ht' q), ?_⟩
  rw [Finset.set_biUnion_union]

/-- What holds for `∅` and is kept when one interval is added holds for all members. -/
lemma IsUnion.induct {C : Set I → Prop} (h0 : C ∅)
    (h1 : ∀ (a b : ℚ) (U : Set I), 0 ≤ a → a < b → b ≤ 1 → C U → C (cell a b ∪ U)) {U : Set I}
    (hU : IsUnion U) : C U := by
  classical
  obtain ⟨t, ht, rfl⟩ := hU
  induction t using Finset.induction_on with
  | empty => simpa using h0
  | insert q t _ ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨x, y, z⟩ := ht q (Finset.mem_insert_self _ _)
    exact h1 _ _ _ x y z (ih fun r hr => ht r (Finset.mem_insert_of_mem hr))

lemma cell_inter (a b c d : ℚ) : cell a b ∩ cell c d = cell (max a c) (min b d) := by
  ext x
  simp only [Set.mem_inter_iff, mem_cell, Rat.cast_max, Rat.cast_min, max_le_iff, lt_min_iff]
  tauto

lemma IsUnion.inter {U V : Set I} (hU : IsUnion U) (hV : IsUnion V) : IsUnion (U ∩ V) := by
  refine hU.induct (C := fun U => IsUnion (U ∩ V)) (by simpa using isUnion_empty) ?_
  intro a b U _ _ _ ih
  rw [Set.union_inter_distrib_right]
  refine IsUnion.union ?_ ih
  refine hV.induct (C := fun V => IsUnion (cell a b ∩ V)) (by simpa using isUnion_empty) ?_
  intro c d V _ _ _ ih'
  rw [Set.inter_union_distrib_left, cell_inter]
  exact (isUnion_cell _ _).union ih'

lemma cell_compl (a b : ℚ) : (cell a b)ᶜ = cell 0 a ∪ cell b 1 := by
  ext x
  have h0 := x.2.1
  have h1 := x.2.2
  simp only [Set.mem_compl_iff, Set.mem_union, mem_cell, Rat.cast_zero, Rat.cast_one, h0, h1,
    true_and, and_true, not_and_or, not_le, not_lt]

lemma IsUnion.compl {U : Set I} (hU : IsUnion U) : IsUnion Uᶜ := by
  refine hU.induct (C := fun U => IsUnion Uᶜ) ?_ ?_
  · convert isUnion_cell 0 1
    ext x
    have h0 := x.2.1
    have h1 := x.2.2
    simp [mem_cell, h0, h1]
  · intro a b U _ _ _ ih
    rw [Set.compl_union, cell_compl]
    exact ((isUnion_cell _ _).union (isUnion_cell _ _)).inter ih

/-- The Boolean algebra `B` of these sets. -/
def HO : BooleanSubalgebra (Set I) where
  carrier := {U | IsUnion U}
  supClosed' _ hU _ hV := IsUnion.union hU hV
  infClosed' _ hU _ hV := IsUnion.inter hU hV
  compl_mem' hU := IsUnion.compl hU
  bot_mem' := isUnion_empty

/-- `[a,b)` as a member of `B`. -/
def ivl (a b : ℚ) : HO := ⟨cell a b, isUnion_cell a b⟩

lemma ivl_top : ivl 0 1 = ⊤ := by
  refine Subtype.ext (Set.eq_univ_of_forall fun x => ?_)
  have h0 := x.2.1
  have h1 := x.2.2
  exact ⟨by simpa using h0, by simpa using h1⟩

lemma ivl_compl (q : ℚ) : (ivl q 1)ᶜ = ivl 0 q := by
  refine Subtype.ext (Set.ext fun x => ?_)
  have h0 := x.2.1
  have h1 := x.2.2
  change ¬ (_ ∧ _) ↔ _ ∧ _
  simp [h0, h1]

/-- A rational number in `[0,1)`. -/
def pt (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1) : I := ⟨q, by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- Each interval can be halved, so no member other than `∅` is smallest. -/
lemma halve {U : HO} (hU : U ≠ ⊥) : ∃ V : HO, ⊥ < V ∧ V < U := by
  have : ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cell a b ⊆ U.val := by
    have key : U.val = ∅ ∨ ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cell a b ⊆ U.val :=
      IsUnion.induct (C := fun U => U = ∅ ∨ ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cell a b ⊆ U)
        (Or.inl rfl) (fun a b U h0 h h1 _ => Or.inr ⟨a, b, h0, h, h1, Set.subset_union_left⟩)
        U.property
    exact key.resolve_left fun e => hU (Subtype.ext e)
  obtain ⟨a, b, h0, h, h1, i⟩ := this
  have m1 : a < (a + b) / 2 := by linarith
  have m2 : (a + b) / 2 < b := by linarith
  refine ⟨ivl a ((a + b) / 2), bot_lt_iff_ne_bot.mpr fun e => ?_, lt_of_le_of_ne ?_ fun e => ?_⟩
  · have : pt a h0 (by linarith) ∈ (ivl a ((a + b) / 2)).val :=
      ⟨le_rfl, by change (a : ℝ) < _; exact_mod_cast m1⟩
    rw [e] at this
    exact this
  · exact fun x hx => i ⟨hx.1, hx.2.trans (by exact_mod_cast m2)⟩
  · have : pt ((a + b) / 2) (by linarith) (by linarith) ∈ U.val :=
      i ⟨by change _ ≤ (((a + b) / 2 : ℚ) : ℝ); exact_mod_cast m1.le,
        by change (((a + b) / 2 : ℚ) : ℝ) < _; exact_mod_cast m2⟩
    rw [← e] at this
    exact lt_irrefl _ this.2

/-! ### The place of an ultrafilter -/

/-- The supremum of the rational `a ∈ [0,1)` with `[a,1) ∈ F`. -/
noncomputable def place (s : Set HO) : ℝ :=
  sSup {r | ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ ivl a 1 ∈ s ∧ r = a}

section Place

variable {s : Set HO} (hs : Ultra s)

lemma bounded (s : Set HO) : BddAbove {r : ℝ | ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ ivl a 1 ∈ s ∧ r = a} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, -, h, -, rfl⟩
  exact_mod_cast h.le

lemma le_place {a : ℚ} (h0 : 0 ≤ a) (h1 : a < 1) (h : ivl a 1 ∈ s) : (a : ℝ) ≤ place s :=
  le_csSup (bounded s) ⟨a, h0, h1, h, rfl⟩

include hs

lemma whole : ivl 0 1 ∈ s := by rw [ivl_top]; exact hs.one

lemma named : {r : ℝ | ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ ivl a 1 ∈ s ∧ r = a}.Nonempty :=
  Set.nonempty_of_mem (x := 0)
    (show ∃ a : ℚ, _ from ⟨0, le_rfl, zero_lt_one, whole hs, by simp⟩)

lemma place_nonneg : 0 ≤ place s := by
  simpa using le_place le_rfl zero_lt_one (whole hs)

lemma place_le_one : place s ≤ 1 := by
  refine csSup_le (named hs) ?_
  rintro _ ⟨a, -, h, -, rfl⟩
  exact_mod_cast h.le

lemma above {a : ℚ} (h : (a : ℝ) < place s) : ivl a 1 ∈ s := by
  obtain ⟨_, ⟨b, -, -, hb, rfl⟩, l⟩ :=
    exists_lt_of_lt_csSup (named hs) h
  exact hs.up hb fun x hx => ⟨l.le.trans hx.1, hx.2⟩

lemma below {b : ℚ} (h : place s < b) : ivl 0 b ∈ s := by
  have h0 : 0 ≤ b := by exact_mod_cast (place_nonneg hs).trans h.le
  by_cases h1 : b < 1
  · rw [← ivl_compl]
    exact (hs.either _).resolve_left fun m => (le_place h0 h1 m).not_gt h
  · refine hs.up (whole hs) fun x hx => ⟨hx.1, hx.2.trans_le ?_⟩
    exact_mod_cast not_lt.mp h1

lemma cut_mem {a b : ℚ} (ha : ivl a 1 ∈ s) (hb : ivl 0 b ∈ s) : ivl a b ∈ s :=
  hs.up (hs.meet ha hb) fun _ hx => ⟨hx.1.1, hx.2.2⟩

/-- `F` contains `[a,b)` if `a < c < b`, where `a = 0` is allowed if `c = 0`, and `b = 1` if
`c = 1`. -/
lemma around {a b : ℚ} (ha : (a : ℝ) < place s ∨ a = 0 ∧ place s = 0)
    (hb : place s < b ∨ b = 1 ∧ place s = 1) : ivl a b ∈ s := by
  refine cut_mem hs ?_ ?_
  · rcases ha with h | ⟨rfl, -⟩
    exacts [above hs h, whole hs]
  · rcases hb with h | ⟨rfl, -⟩
    exacts [below hs h, whole hs]

end Place

/-! ### The ultrafilters -/

/-- The members that contain the number `c`. -/
def has (c : ℝ) : Set HO := {U | ∃ x ∈ U.val, (x : ℝ) = c}

/-- "`c`": the members that contain some `[c,b)` with `b > c`. -/
def after (c : ℚ) : Set HO := {U | ∃ b : ℚ, c < b ∧ b ≤ 1 ∧ cell c b ⊆ U.val}

/-- "Just before `c`": the members that contain some `[a,c)` with `a < c`. -/
def before (c : ℚ) : Set HO := {U | ∃ a : ℚ, 0 ≤ a ∧ a < c ∧ cell a c ⊆ U.val}

lemma has_ultra {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : Ultra (has c) := by
  have e (U : HO) : U ∈ has c ↔ (⟨c, h0, h1⟩ : I) ∈ U.val :=
    ⟨fun ⟨x, hx, h⟩ => (show x = ⟨c, h0, h1⟩ from Subtype.ext h) ▸ hx, fun h => ⟨_, h, rfl⟩⟩
  refine ⟨⟨(e _).mpr trivial, fun h => (e _).mp h, fun ha hb => (e _).mpr ⟨(e _).mp ha, (e _).mp hb⟩,
    fun ha l => (e _).mpr (l ((e _).mp ha))⟩, fun U => ?_⟩
  rw [e, e]
  exact Classical.em _

/-- A member that contains `x` contains an interval of the union around `x`. -/
lemma piece {U : HO} {x : I} (hx : x ∈ U.val) :
    ∃ a b : ℚ, b ≤ 1 ∧ (a : ℝ) ≤ x ∧ (x : ℝ) < b ∧ cell a b ⊆ U.val := by
  obtain ⟨V, t, ht, rfl⟩ := U
  obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨q.1, q.2, (ht q hq).2.2, h.1, h.2, Set.subset_biUnion_of_mem (u := fun q : ℚ × ℚ => cell q.1 q.2) hq⟩

lemma after_eq {c : ℚ} (h0 : 0 ≤ c) (h1 : c < 1) : after c = has c := by
  ext U
  constructor
  · rintro ⟨b, h, -, i⟩
    exact ⟨pt c h0 h1, i ⟨le_rfl, by change (c : ℝ) < b; exact_mod_cast h⟩, rfl⟩
  · rintro ⟨x, hx, e⟩
    obtain ⟨a, b, hb, l, r, i⟩ := piece hx
    rw [e] at l r
    exact ⟨b, by exact_mod_cast r, hb, fun y hy => i ⟨l.trans hy.1, hy.2⟩⟩

lemma after_ultra {c : ℚ} (h0 : 0 ≤ c) (h1 : c < 1) : Ultra (after c) := by
  rw [after_eq h0 h1]
  exact has_ultra (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- Each member contains some `[a,c)` or is disjoint from one. -/
lemma before_either {c : ℚ} (h0 : 0 < c) {U : Set I} (hU : IsUnion U) :
    (∃ a : ℚ, 0 ≤ a ∧ a < c ∧ cell a c ⊆ U) ∨ ∃ a : ℚ, 0 ≤ a ∧ a < c ∧ cell a c ⊆ Uᶜ := by
  refine hU.induct (C := fun U => (∃ a : ℚ, 0 ≤ a ∧ a < c ∧ cell a c ⊆ U) ∨
    ∃ a : ℚ, 0 ≤ a ∧ a < c ∧ cell a c ⊆ Uᶜ) (Or.inr ⟨0, le_rfl, h0, by simp⟩) ?_
  rintro a b U ha hab - (⟨d, hd, hdc, i⟩ | ⟨d, hd, hdc, i⟩)
  · exact Or.inl ⟨d, hd, hdc, i.trans Set.subset_union_right⟩
  · by_cases hbc : b < c
    · refine Or.inr ⟨max b d, le_max_of_le_right hd, max_lt hbc hdc, fun x hx => ?_⟩
      have h : max (b : ℝ) d ≤ x := by simpa using hx.1
      rintro (h' | h')
      · exact ((le_max_left _ _).trans h).not_gt h'.2
      · exact i ⟨(le_max_right _ _).trans h, hx.2⟩ h'
    by_cases hac : a < c
    · refine Or.inl ⟨a, ha, hac, fun x hx => Or.inl ⟨hx.1, hx.2.trans_le ?_⟩⟩
      exact_mod_cast not_lt.mp hbc
    · refine Or.inr ⟨d, hd, hdc, fun x hx => ?_⟩
      rintro (h' | h')
      · have : (c : ℝ) ≤ a := by exact_mod_cast not_lt.mp hac
        exact (this.trans h'.1).not_gt hx.2
      · exact i hx h'

lemma before_ultra {c : ℚ} (h0 : 0 < c) (h1 : c ≤ 1) : Ultra (before c) := by
  refine ⟨⟨⟨0, le_rfl, h0, fun _ _ => trivial⟩, ?_, ?_, ?_⟩, fun U => before_either h0 U.property⟩
  · rintro ⟨a, ha, hac, i⟩
    exact i (a := pt a ha (hac.trans_le h1)) ⟨le_rfl, by change (a : ℝ) < c; exact_mod_cast hac⟩
  · rintro U V ⟨a, ha, hac, i⟩ ⟨b, hb, hbc, j⟩
    refine ⟨max a b, le_max_of_le_left ha, max_lt hac hbc, fun x hx => ?_⟩
    have h : max (a : ℝ) b ≤ x := by simpa using hx.1
    exact ⟨i ⟨(le_max_left _ _).trans h, hx.2⟩, j ⟨(le_max_right _ _).trans h, hx.2⟩⟩
  · rintro U V ⟨a, ha, hac, i⟩ l
    exact ⟨a, ha, hac, i.trans l⟩

lemma after_ne_before {c : ℚ} (h1 : c < 1) : after c ≠ before c := by
  intro e
  have : ivl c 1 ∈ before c := e ▸ ⟨1, h1, le_rfl, Set.Subset.rfl⟩
  obtain ⟨a, ha, hac, i⟩ := this
  have : (c : ℝ) ≤ a := (i (a := pt a ha (hac.trans h1))
    ⟨le_rfl, by change (a : ℝ) < c; exact_mod_cast hac⟩).1
  exact hac.not_ge (by exact_mod_cast this)

/-- Which number is the place. -/
lemma place_eq {s : Set HO} (hs : Ultra s) {c : ℝ} (h1 : c ≤ 1)
    (lo : ∀ a : ℚ, 0 ≤ a → (a : ℝ) < c → ivl a 1 ∈ s)
    (hi : ∀ b : ℚ, c < b → b < 1 → ivl b 1 ∉ s) : place s = c := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨b, l, r⟩ := exists_rat_btwn h
    exact hi b l (by exact_mod_cast r.trans_le (place_le_one hs)) (above hs r)
  · obtain ⟨a, l, r⟩ := exists_rat_btwn h
    have ha : 0 ≤ a := by exact_mod_cast (place_nonneg hs).trans l.le
    exact l.not_ge (le_place ha (by exact_mod_cast r.trans_le h1) (lo a ha r))

lemma place_has {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : place (has c) = c :=
  place_eq (has_ultra h0 h1) h1.le
    (fun a _ l => ⟨⟨c, h0, h1⟩, ⟨l.le, by simpa using h1⟩, rfl⟩)
    (fun b l _ ⟨x, hx, e⟩ => (hx.1.trans_eq e).not_gt l)

lemma place_before {c : ℚ} (h0 : 0 < c) (h1 : c ≤ 1) : place (before c) = c := by
  refine place_eq (before_ultra h0 h1) (by exact_mod_cast h1)
    (fun a ha l => ⟨a, ha, by exact_mod_cast l, fun x hx => ⟨hx.1, by simpa using x.2.2⟩⟩) ?_
  rintro b l - ⟨a, ha, hac, i⟩
  have := (i (a := pt a ha (hac.trans_le h1))
    ⟨le_rfl, by change (a : ℝ) < c; exact_mod_cast hac⟩).1
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  exact (hac'.trans l).not_ge this

section Classify

variable {s : Set HO} (hs : Ultra s)
include hs

/-- Irrational `c`: a member that contains `c` contains some `[a,b)` with `a < c < b`. -/
lemma of_irrational (hc : Irrational (place s)) : s = has (place s) := by
  have h1 : place s < 1 := lt_of_le_of_ne (place_le_one hs) hc.ne_one
  refine (ultra_eq (has_ultra (place_nonneg hs) h1) hs ?_).symm
  rintro U ⟨x, hx, e⟩
  obtain ⟨a, b, -, l, r, i⟩ := piece hx
  rw [e] at l r
  exact hs.up (around hs (Or.inl (lt_of_le_of_ne l (hc.ne_rat a).symm)) (Or.inl r)) i

/-- The first kind: `[c,1) ∈ F`. -/
lemma first_kind {c : ℚ} (hc : place s = c) (h0 : 0 ≤ c) (h1 : c < 1) (m : ivl c 1 ∈ s) :
    s = after c := by
  refine (ultra_eq (after_ultra h0 h1) hs ?_).symm
  rintro U ⟨b, h, -, i⟩
  exact hs.up (cut_mem hs m (below hs (by rw [hc]; exact_mod_cast h))) i

/-- The second kind: `[0,c) ∈ F`. -/
lemma second_kind {c : ℚ} (hc : place s = c) (h0 : 0 < c) (h1 : c ≤ 1) (m : ivl 0 c ∈ s) :
    s = before c := by
  refine (ultra_eq (before_ultra h0 h1) hs ?_).symm
  rintro U ⟨a, -, h, i⟩
  exact hs.up (cut_mem hs (above hs (by rw [hc]; exact_mod_cast h)) m) i

end Classify

/-! ### The space -/

lemma basic_basis (B : Type*) [BooleanAlgebra B] :
    TopologicalSpace.IsTopologicalBasis (Set.range (basic (B := B))) :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨a, rfl⟩; exact opened a)
    fun x U hx hU => by
      obtain ⟨a, m, i⟩ := hU x hx
      exact ⟨_, ⟨a, rfl⟩, m, i⟩

lemma countable_HO : Countable HO := by
  refine Set.Countable.to_subtype ((Set.countable_range
    fun t : Finset (ℚ × ℚ) => ⋃ q ∈ t, cell q.1 q.2).mono (?_ : {U | IsUnion U} ⊆ _))
  rintro U ⟨t, -, rfl⟩
  exact ⟨t, rfl⟩

lemma totally_disconnected (B : Type*) [BooleanAlgebra B] : TotallyDisconnectedSpace (Point B) := by
  suffices TotallySeparatedSpace (Point B) from inferInstance
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun G H ne => ?_
  by_contra! h
  refine ne (Subtype.ext (ultra_eq G.property H.property fun a ha => ?_))
  exact not_not.mp (h (basic a) ((clopens _).mpr ⟨a, rfl⟩) ha)

/-- No point is isolated: `S_u` has a point in each of two parts of `u`. -/
lemma not_isolated (G : Point HO) : ¬ IsOpen ({G} : Set (Point HO)) := by
  intro h
  obtain ⟨u, m, i⟩ := h G rfl
  have hu : u ≠ ⊥ := fun e => G.property.zero (e ▸ m)
  obtain ⟨V, h0, h1⟩ := halve hu
  obtain ⟨t, ht, hV, -⟩ := separate (a := V) (b := ⊥) h0.not_ge
  obtain ⟨t', ht', hu', hV'⟩ := separate (a := u) (b := V) h1.not_ge
  have e1 : (⟨t, ht⟩ : Point HO) = G := i (ht.up hV h1.le)
  have e2 : (⟨t', ht'⟩ : Point HO) = G := i hu'
  have e : t' = t := congrArg Subtype.val (e2.trans e1.symm)
  exact hV' (e ▸ hV)

/-- `alg.points.eg-half-open`. `B` is `HO`, a Boolean algebra of subsets of the real interval `[0,1)`,
and `c = place F`. The parts are, in this order: the members of `B`; no member other than `∅` is
smallest; the place of an ultrafilter and the intervals in it; irrational `c`; rational `c` with
`0 < c < 1`; the ends; all the named sets are ultrafilters with the place `c`, and "`c`" and "just
before `c`" are different; the space of the ultrafilters. -/
theorem half_open :
    (∀ U : Set I, U ∈ HO ↔ IsUnion U) ∧
    (∀ U : HO, U ≠ ⊥ → ∃ V : HO, ⊥ < V ∧ V < U) ∧
    (∀ s : Set HO, Ultra s →
      (0 ≤ place s ∧ place s ≤ 1) ∧
      (∀ a : ℚ, (a : ℝ) < place s → ivl a 1 ∈ s) ∧
      (∀ b : ℚ, place s < b → b < 1 → ivl b 1 ∉ s ∧ ivl 0 b ∈ s) ∧
      (∀ a b : ℚ, ((a : ℝ) < place s ∨ a = 0 ∧ place s = 0) →
        (place s < b ∨ b = 1 ∧ place s = 1) → ivl a b ∈ s) ∧
      (Irrational (place s) → s = has (place s)) ∧
      (∀ c : ℚ, place s = c → 0 < c → c < 1 →
        ivl c 1 ∈ s ∧ s = after c ∨ ivl 0 c ∈ s ∧ s = before c) ∧
      (place s = 0 → s = after 0) ∧ (place s = 1 → s = before 1)) ∧
    ((∀ c : ℝ, Irrational c → 0 < c → c < 1 → Ultra (has c) ∧ place (has c) = c) ∧
      (∀ c : ℚ, 0 ≤ c → c < 1 → Ultra (after c) ∧ place (after c) = c) ∧
      (∀ c : ℚ, 0 < c → c ≤ 1 → Ultra (before c) ∧ place (before c) = c) ∧
      ∀ c : ℚ, 0 < c → c < 1 → after c ≠ before c) ∧
    (CompactSpace (Point HO) ∧ T2Space (Point HO) ∧ (∀ u : HO, IsClopen (basic u)) ∧
      TopologicalSpace.IsTopologicalBasis (Set.range (basic (B := HO))) ∧
      (Set.range (basic (B := HO))).Countable ∧ TopologicalSpace.MetrizableSpace (Point HO) ∧
      TotallyDisconnectedSpace (Point HO) ∧ (∀ G : Point HO, ¬ IsOpen ({G} : Set (Point HO))) ∧
      Nonempty (Point HO ≃ₜ (ℕ → Bool))) := by
  refine ⟨fun U => Iff.rfl, fun U => halve, fun s hs => ⟨⟨place_nonneg hs, place_le_one hs⟩,
    fun a => above hs, fun b h h1 => ⟨fun m => ?_, below hs h⟩, fun a b => around hs,
    of_irrational hs, fun c hc h0 h1 => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨fun c _ h0 h1 => ⟨has_ultra h0.le h1, place_has h0.le h1⟩, fun c h0 h1 => ⟨after_ultra h0 h1, ?_⟩,
      fun c h0 h1 => ⟨before_ultra h0 h1, place_before h0 h1⟩, fun c _ => after_ne_before⟩, ?_⟩
  · have h0 : 0 ≤ b := by exact_mod_cast (place_nonneg hs).trans h.le
    exact (le_place h0 h1 m).not_gt h
  · rcases hs.either (ivl c 1) with m | m
    · exact Or.inl ⟨m, first_kind hs hc h0.le h1 m⟩
    · rw [ivl_compl] at m
      exact Or.inr ⟨m, second_kind hs hc h0 h1.le m⟩
  · exact first_kind hs (by simpa using h) le_rfl zero_lt_one (whole hs)
  · exact second_kind hs (by simpa using h) zero_lt_one le_rfl (whole hs)
  · rw [after_eq h0 h1]
    exact place_has (by exact_mod_cast h0) (by exact_mod_cast h1)
  · have c1 : CompactSpace (Point HO) := compact
    have c2 : T2Space (Point HO) := haus
    have c3 := countable_HO
    have c4 := basic_basis HO
    have c5 : (Set.range (basic (B := HO))).Countable := Set.countable_range _
    have c6 : SecondCountableTopology (Point HO) := c4.secondCountableTopology c5
    have c7 : TopologicalSpace.MetrizableSpace (Point HO) :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable _
    have c8 := totally_disconnected HO
    have c9 : Nonempty (Point HO) := ⟨⟨_, after_ultra le_rfl zero_lt_one⟩⟩
    exact ⟨c1, c2, fun u => (clopens _).mpr ⟨u, rfl⟩, c4, c5, c7, c8, not_isolated,
      Recognition.Cantor.cantor.1 (Point HO) not_isolated⟩

end Arche.Lessons.Next.N9Points.HalfOpen
