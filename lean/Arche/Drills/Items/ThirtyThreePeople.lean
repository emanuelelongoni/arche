import Arche.Lessons.Descriptions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Drills.Items.ThirtyThreePeople

/-!
Certificates for the drills of `library/drills/dev.phil.absent.gap.thirty-three-people.yaml`.

A sentence with gaps is a map to `Option Bool`: `some true` is `1`, `some false` is `0` and `none` is `*`.
`Gapped`, `deny` and `Presupposes` are defined in `Arche.Lessons.Descriptions`.
-/

open Arche.Lessons.Descriptions

/-! ### Which sets? -/

/-- The sentence of the drill. The situations `w₁, w₂, w₃, w₄` are `0, 1, 2, 3`. -/
def four : Gapped (Fin 4) := ![some true, some false, none, none]

/-- Drill `dev.phil.absent.gap.thirty-three-people/which-sets`. The sentence presupposes the first, the
second and the fourth set and not the third. It presupposes exactly the sets that contain `w₁` and `w₂`.
Every sentence presupposes the set of all situations. -/
theorem which_sets :
    (Presupposes four {0, 1} ∧ Presupposes four {0, 1, 2} ∧ ¬ Presupposes four {0} ∧
      Presupposes four {0, 1, 2, 3}) ∧
    (∀ P : Set (Fin 4), Presupposes four P ↔ {0, 1} ⊆ P) ∧
    ({0, 1, 2, 3} : Set (Fin 4)) = Set.univ ∧
    ∀ (Ω : Type*) (S : Gapped Ω), Presupposes S Set.univ := by
  have key : ∀ P : Set (Fin 4), Presupposes four P ↔ {0, 1} ⊆ P := by
    intro P
    simp [Presupposes, four, Fin.forall_fin_succ, Set.insert_subset_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, key, ?_, fun _ _ w _ => Set.mem_univ w⟩
  · exact (key _).2 subset_rfl
  · exact (key _).2 (by simp [Set.insert_subset_iff])
  · rw [key]
    simp
  · exact (key _).2 (by simp [Set.insert_subset_iff])
  · ext w
    fin_cases w <;> simp

/-! ### How many? -/

section Count

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- To choose for each situation in `P` one of the values in `V`, and `*` outside `P`, there are
`|V| ^ |P|` ways. -/
theorem card_choices (P : Finset Ω) (V : Finset (Option Bool)) :
    (Fintype.piFinset fun w => if w ∈ P then V else {none}).card = V.card ^ P.card := by
  have h : ∀ w, (if w ∈ P then V else {none}).card = if w ∈ P then V.card else 1 := by
    intro w; split_ifs <;> simp
  simp [Fintype.card_piFinset, h, Finset.prod_ite_mem]

open Classical in
/-- The number of sentences that presuppose `P` is `3 ^ |P|`. -/
theorem card_presupposes (P : Finset Ω) :
    (Finset.univ.filter fun S : Gapped Ω => Presupposes S (P : Set Ω)).card = 3 ^ P.card := by
  rw [show 3 = (Finset.univ : Finset (Option Bool)).card from rfl, ← card_choices]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Presupposes,
    Finset.mem_coe]
  refine forall_congr' fun w => ?_
  by_cases h : w ∈ P <;> simp [h]

open Classical in
/-- The number of sentences that presuppose `P` and have no gap in `P` is `2 ^ |P|`. -/
theorem card_full (P : Finset Ω) :
    (Finset.univ.filter fun S : Gapped Ω =>
      Presupposes S (P : Set Ω) ∧ ∀ w ∈ P, S w = some true ∨ S w = some false).card
      = 2 ^ P.card := by
  rw [show 2 = ({some true, some false} : Finset (Option Bool)).card from rfl, ← card_choices]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Presupposes,
    Finset.mem_coe, ← forall_and]
  refine forall_congr' fun w => ?_
  by_cases h : w ∈ P <;> simp [h]

end Count

open Classical in
/-- Drill `dev.phil.absent.gap.thirty-three-people/how-many`. For any five situations and any three of
them as `P` there are `3 ^ 5 = 243` sentences, `3 ^ 3 = 27` of them presuppose `P`, and `2 ^ 3 = 8` of
these have a value `1` or `0` everywhere in `P`. To presuppose `P` is what the question says: the value
`*` in every situation outside `P`. -/
theorem how_many (Ω : Type*) [Fintype Ω] (P : Finset Ω) (h5 : Fintype.card Ω = 5)
    (h3 : P.card = 3) :
    (∀ S : Gapped Ω, Presupposes S (P : Set Ω) ↔ ∀ w, w ∉ P → S w = none) ∧
    (Fintype.card (Gapped Ω) = 243 ∧ 3 ^ 5 = 243) ∧
    ((Finset.univ.filter fun S : Gapped Ω => Presupposes S (P : Set Ω)).card = 27 ∧ 3 ^ 3 = 27) ∧
    ((Finset.univ.filter fun S : Gapped Ω =>
      Presupposes S (P : Set Ω) ∧ ∀ w ∈ P, S w = some true ∨ S w = some false).card = 8 ∧
      2 ^ 3 = 8) := by
  refine ⟨fun S => forall_congr' fun w => ?_, ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩,
    ⟨?_, by norm_num⟩⟩
  · rw [Finset.mem_coe, not_imp_comm]
  · rw [Fintype.card_fun, h5]
    rfl
  · rw [card_presupposes, h3]
    norm_num
  · rw [card_full, h3]
    norm_num

/-! ### No gap -/

/-- What the drill `no-gap` says of a sentence `S` and the set `Rain` of the situations in which it
rains: in every situation `S` is true or its denial is, and it rains whenever `S` is true and whenever its
denial is true. -/
def Said {Ω : Type*} (S : Gapped Ω) (Rain : Set Ω) : Prop :=
  (∀ w, S w = some true ∨ deny S w = some true) ∧ (∀ w, S w = some true → w ∈ Rain) ∧
    ∀ w, deny S w = some true → w ∈ Rain

/-- Drill `dev.phil.absent.gap.thirty-three-people/no-gap`. It rains in every situation (the key). The
first option does not follow, and the fourth is impossible. Whether `S` is true in all situations, in some
or in none is open. If it does not rain somewhere, one of the three things said is false.
The third option, "whenever `S` is false, it does not rain", does not follow either (the last
conjunct). The conjunct before it says that the converse holds, only because it never fails to rain. -/
theorem no_gap.{u} :
    (∀ (Ω : Type u) (S : Gapped Ω) (Rain : Set Ω), Said S Rain → ∀ w, w ∈ Rain) ∧
    (∃ (S : Gapped Bool) (Rain : Set Bool), Said S Rain ∧ ¬ ∀ w, S w = some true) ∧
    (∀ (Ω : Type u) (S : Gapped Ω) (Rain : Set Ω), Said S Rain →
      ¬ ((∃ w, w ∈ Rain) ∧ ∃ w, w ∉ Rain)) ∧
    ((∃ (S : Gapped Bool) (Rain : Set Bool), Said S Rain ∧ ∀ w, S w = some true) ∧
      (∃ (S : Gapped Bool) (Rain : Set Bool), Said S Rain ∧ (∃ w, S w = some true) ∧
        ∃ w, S w ≠ some true) ∧
      ∃ (S : Gapped Bool) (Rain : Set Bool), Said S Rain ∧ ∀ w, S w ≠ some true) ∧
    (∀ (Ω : Type u) (S : Gapped Ω) (Rain : Set Ω), (∃ w, w ∉ Rain) → ¬ Said S Rain) ∧
    (∀ (Ω : Type u) (S : Gapped Ω) (Rain : Set Ω), Said S Rain → ∀ w, w ∉ Rain → S w = some false) ∧
    ∃ (S : Gapped Bool) (Rain : Set Bool), Said S Rain ∧ ¬ ∀ w, S w = some false → w ∉ Rain := by
  have key : ∀ (Ω : Type u) (S : Gapped Ω) (Rain : Set Ω), Said S Rain → ∀ w, w ∈ Rain :=
    fun Ω S Rain h w => (h.1 w).elim (h.2.1 w) (h.2.2 w)
  -- a sentence without a gap, and rain everywhere
  have ex : ∀ v : Bool → Bool, Said (fun w => some (v w)) Set.univ := by
    intro v
    refine ⟨fun w => ?_, fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩
    rw [deny_true]
    rcases h : v w <;> simp [h]
  refine ⟨key, ⟨_, _, ex fun _ => false, by simp⟩, fun Ω S Rain h h' => ?_,
    ⟨⟨_, _, ex fun _ => true, by simp⟩, ⟨_, _, ex id, by simp⟩, ⟨_, _, ex fun _ => false, by simp⟩⟩,
    fun Ω S Rain ⟨w, hw⟩ h => hw (key Ω S Rain h w),
    fun Ω S Rain h w hw => absurd (key Ω S Rain h w) hw, ⟨_, _, ex fun _ => false, by simp⟩⟩
  obtain ⟨-, w, hw⟩ := h'
  exact hw (key Ω S Rain h w)

/-! ### Theory and more -/

/-- Drill `dev.phil.absent.gap.thirty-three-people/theory-and-more`. `T`, `A` and `E` may hold in some
situations and not in others, and `E` follows from `T` and `A`: it holds wherever both do. Then where `E`
does not hold, at least one of `T` and `A` is false (the key). In one and the same example all three
cases occur in which `E` does not hold: only `A` is false, only `T` is false, both are false. So neither
"`T` is false" nor "`A` is false" nor "both are false" follows. -/
theorem theory_and_more :
    (∀ (Ω : Type*) (T A E : Ω → Prop), (∀ w, T w ∧ A w → E w) → ∀ w, ¬ E w → ¬ T w ∨ ¬ A w) ∧
    ∃ T A E : Bool × Bool → Prop, (∀ w, T w ∧ A w → E w) ∧
      (∃ w, ¬ E w ∧ T w ∧ ¬ A w) ∧ (∃ w, ¬ E w ∧ ¬ T w ∧ A w) ∧ ∃ w, ¬ E w ∧ ¬ T w ∧ ¬ A w := by
  refine ⟨fun Ω T A E h w hE => not_and_or.1 fun h' => hE (h w h'),
    fun w => w.1 = true, fun w => w.2 = true, fun w => w.1 = true ∧ w.2 = true, fun _ => id,
    ⟨(true, false), by simp⟩, ⟨(false, true), by simp⟩, ⟨(false, false), by simp⟩⟩

/-! ### The same total -/

/-- The people who say yes, if `a` gives the answer of each of the twenty. -/
def yes (a : Fin 20 → Bool) : Finset (Fin 20) := Finset.univ.filter fun p => a p = true

/-- The people whose answers in `a` and in `b` are different. -/
def changed (a b : Fin 20 → Bool) : Finset (Fin 20) := Finset.univ.filter fun p => a p ≠ b p

/-- The people who go from no in `a` to yes in `b`. -/
def toYes (a b : Fin 20 → Bool) : Finset (Fin 20) :=
  Finset.univ.filter fun p => a p = false ∧ b p = true

/-- The numbers of people who can have changed their answer, with `12` times yes and `8` times no on
both days. -/
def possible : Set ℕ :=
  {n | ∃ a b : Fin 20 → Bool, ((yes a).card = 12 ∧ (yes a)ᶜ.card = 8) ∧
    ((yes b).card = 12 ∧ (yes b)ᶜ.card = 8) ∧ (changed a b).card = n}

/-- If both days have `12` times yes, then as many go from no to yes as from yes to no, at most `8` do,
and those who changed are these two groups together. -/
theorem change_count (a b : Fin 20 → Bool) (ha : (yes a).card = 12) (hb : (yes b).card = 12) :
    (toYes a b).card = (toYes b a).card ∧ (toYes a b).card ≤ 8 ∧
      (changed a b).card = (toYes a b).card + (toYes b a).card := by
  have e1 : toYes a b = yes b \ yes a := by
    ext p; simp [toYes, yes, and_comm]
  have e2 : toYes b a = yes a \ yes b := by
    ext p; simp [toYes, yes, and_comm]
  have e3 : changed a b = toYes a b ∪ toYes b a := by
    ext p; simp only [changed, toYes, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    cases a p <;> cases b p <;> simp
  have d : Disjoint (toYes a b) (toYes b a) := by
    rw [e1, e2]
    exact disjoint_sdiff_sdiff
  have h1 := Finset.card_sdiff_add_card_inter (yes b) (yes a)
  have h2 := Finset.card_sdiff_add_card_inter (yes a) (yes b)
  rw [Finset.inter_comm] at h2
  have h3 : (toYes a b).card ≤ (yes a)ᶜ.card :=
    Finset.card_le_card fun p hp => by
      rw [e1, Finset.mem_sdiff] at hp
      exact Finset.mem_compl.2 hp.2
  rw [Finset.card_compl, Fintype.card_fin, ha] at h3
  refine ⟨?_, h3, by rw [e3, Finset.card_union_of_disjoint d]⟩
  rw [e1, e2]
  omega

/-- Drill `dev.phil.absent.gap.thirty-three-people/same-total`. The smallest possible number of people
who changed is `0` and the largest is `16`. Always as many go from no to yes as from yes to no, and at
most `8` do. If `16` changed, then `8` went each way and `4` said yes on both days. -/
theorem same_total :
    (IsLeast possible 0 ∧ IsGreatest possible 16) ∧
    ∀ a b : Fin 20 → Bool, (yes a).card = 12 → (yes b).card = 12 →
      ((toYes a b).card = (toYes b a).card ∧ (toYes a b).card ≤ 8) ∧
      ((changed a b).card = 16 →
        (toYes a b).card = 8 ∧ (toYes b a).card = 8 ∧ (yes a ∩ yes b).card = 4) := by
  refine ⟨⟨⟨⟨fun p => decide (p.val < 12), fun p => decide (p.val < 12), by decide, by decide,
    by decide⟩, fun n _ => Nat.zero_le n⟩, ⟨⟨fun p => decide (p.val < 12),
    fun p => decide (8 ≤ p.val), by decide, by decide, by decide⟩, ?_⟩⟩, fun a b ha hb => ?_⟩
  · rintro n ⟨a, b, ⟨ha, -⟩, ⟨hb, -⟩, rfl⟩
    have := change_count a b ha hb
    omega
  · obtain ⟨h1, h2, h3⟩ := change_count a b ha hb
    have h4 := Finset.card_sdiff_add_card_inter (yes a) (yes b)
    have e : toYes b a = yes a \ yes b := by
      ext p; simp [toYes, yes, and_comm]
    rw [← e] at h4
    exact ⟨⟨h1, h2⟩, fun h => by omega⟩

end Arche.Drills.Items.ThirtyThreePeople
