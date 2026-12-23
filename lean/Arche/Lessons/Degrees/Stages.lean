import Arche.Lessons.Degrees.Shared2

/-! # The construction of Friedberg and Muchnik (step 1 of logic.degrees.friedberg-muchnik.proof) -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Stages
open Shared Shared2 Oracle

/-! ### Step 1: the construction

The two sets are `A = put true` and `B = put false`. The requirement `R_i` with `i = 2e` is
`χ_A ≠ φ_e^B`, and with `i = 2e + 1` it is `χ_B ≠ φ_e^A`. -/

/-- The set into which `R_i` puts numbers: `true` stands for `A` and `false` for `B`. -/
def side (i : ℕ) : Bool := decide (i % 2 = 0)

/-- The numbers listed so far, each with its set, and the candidates and marks of the first
requirements. -/
abbrev State := List (Bool × ℕ) × List (ℕ × Bool)

/-- The new candidate that `R_i` gets in the stage `s`. -/
def fresh (s i : ℕ) : ℕ := (s + 1) * (s + 1) + i

/-- The candidate of `R_i` and its mark in the stage `s`, after each `R_i` without a candidate has got a
new one. The mark `true` means *done*. -/
def item (s : ℕ) (st : State) (i : ℕ) : ℕ × Bool := (st.2[i]?).getD (fresh s i, false)

/-- The answers of the finite set listed so far. -/
def answer (L : List (Bool × ℕ)) (b : Bool) (z : ℕ) : Option ℕ := some (if (b, z) ∈ L then 1 else 0)

/-- `φ_e^{B_s}(x)` for `s` steps if `i = 2e`, and `φ_e^{A_s}(x)` if `i = 2e + 1`. -/
def run (L : List (Bool × ℕ)) (s i x : ℕ) : Option ℕ :=
  (Code.evaln (answer L (!side i)) s (ofNat Code (i / 2)) x).map Code.Halt.output

/-- `R_i` is not done and its computation stops within `s` steps with the value `0`. -/
def Wants (s : ℕ) (st : State) (i : ℕ) : Prop :=
  (item s st i).2 = false ∧ run st.1 s i (item s st i).1 = some 0

/-- The smallest `i ≤ s` with this property; it is `s + 1` if there is none. -/
def least (s : ℕ) (st : State) : ℕ := (List.range (s + 1)).findIdx fun i => decide (Wants s st i)

/-- The stage `s`. If there is such an `i`, its candidate is listed, `R_i` is done, and all `R_j` with
`j > i` lose their candidates and marks. -/
def next (s : ℕ) (st : State) : State :=
  if least s st ≤ s then
    ((side (least s st), (item s st (least s st)).1) :: st.1,
      (List.range (least s st)).map (item s st) ++ [((item s st (least s st)).1, true)])
  else (st.1, (List.range (s + 1)).map (item s st))

/-- What has been listed before the stage `s`. -/
def stage (s : ℕ) : State := s.rec ([], []) next

/-- The candidate and the mark of `R_i` in the stage `s`. -/
def entry (s i : ℕ) : ℕ × Bool := item s (stage s) i

/-- `R_i` acts in the stage `s`. -/
def Acts (s i : ℕ) : Prop := least s (stage s) = i ∧ i ≤ s

/-- The two sets. -/
def put (b : Bool) : Set ℕ := {x | ∃ s, (b, x) ∈ (stage s).1}

section computable

lemma primrec_side : Primrec side :=
  Primrec.eq.decide.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0)

lemma primrec_item : Primrec fun q : (ℕ × State) × ℕ => item q.1.1 q.1.2 q.2 := by
  have hs : Primrec fun q : (ℕ × State) × ℕ => q.1.1 + 1 := Primrec.succ.comp (Primrec.fst.comp .fst)
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd)
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp hs hs) .snd).pair (.const false))

lemma primrec_mem : PrimrecRel fun (L : List (Bool × ℕ)) (a : Bool × ℕ) => a ∈ L :=
  (PrimrecRel.exists_mem_list (R := fun a b : Bool × ℕ => a = b) Primrec.eq).of_eq fun L a => by simp

lemma primrec_run : Primrec fun q : List (Bool × ℕ) × ℕ × ℕ × ℕ => run q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have ha : Primrec₂ fun (p : List (Bool × ℕ) × Bool) (z : ℕ) => answer p.1 p.2 z :=
    Primrec.option_some.comp (Primrec.ite (primrec_mem.comp (Primrec.fst.comp .fst)
      ((Primrec.snd.comp .fst).pair .snd)) (.const 1) (.const 0))
  have hi : Primrec fun q : List (Bool × ℕ) × ℕ × ℕ × ℕ => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have h := (Code.primrec_evaln ha).comp
    ((Primrec.fst.pair (Primrec.not.comp (primrec_side.comp hi))).pair
      ((Primrec.fst.comp .snd).pair (((Primrec.ofNat Code).comp
        (Primrec.nat_div.comp hi (.const 2))).pair (Primrec.snd.comp (Primrec.snd.comp .snd)))))
  exact Primrec.option_map h (Code.Halt.primrec_output.comp Primrec.snd).to₂

lemma primrec_wants : PrimrecRel fun (p : ℕ × State) (i : ℕ) => Wants p.1 p.2 i := by
  have h : Primrec fun q : (ℕ × State) × ℕ => run q.1.2.1 q.1.1 q.2 (item q.1.1 q.1.2 q.2).1 :=
    primrec_run.comp ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair ((Primrec.fst.comp .fst).pair
      (Primrec.snd.pair (Primrec.fst.comp primrec_item))))
  exact (Primrec.eq.comp (Primrec.snd.comp primrec_item) (.const false)).and
    (Primrec.eq.comp h (.const (some 0)))

lemma primrec_least : Primrec fun p : ℕ × State => least p.1 p.2 :=
  Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp .fst)) primrec_wants.decide

/-- This is a computable procedure. -/
lemma primrec_next : Primrec fun p : ℕ × State => next p.1 p.2 := by
  have hl := primrec_least
  have hx : Primrec fun p : ℕ × State => (item p.1 p.2 (least p.1 p.2)).1 :=
    Primrec.fst.comp (primrec_item.comp (Primrec.id.pair hl))
  have hL : Primrec fun p : ℕ × State => p.2.1 := Primrec.fst.comp .snd
  have h1 : Primrec fun p : ℕ × State => (List.range (least p.1 p.2)).map (item p.1 p.2) :=
    Primrec.list_map (Primrec.list_range.comp hl) primrec_item.to₂
  have h2 : Primrec fun p : ℕ × State => (List.range (p.1 + 1)).map (item p.1 p.2) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp .fst)) primrec_item.to₂
  exact Primrec.ite (Primrec.nat_le.comp hl .fst)
    ((Primrec.list_cons.comp ((primrec_side.comp hl).pair hx) hL).pair
      (Primrec.list_concat.comp h1 (hx.pair (.const true)))) (hL.pair h2)

lemma primrec_stage : Primrec stage := Primrec.nat_rec₁ ([], []) primrec_next.to₂

/-- So `A` and `B` are listable. -/
theorem listable_put (b : Bool) : Listable (put b) ∅ := by
  have h : ComputablePred fun q : ℕ × ℕ => (b, q.1) ∈ (stage q.2).1 :=
    (primrec_mem.comp (Primrec.fst.comp (primrec_stage.comp .snd))
      ((Primrec.const b).pair .fst)).computablePred
  exact listable_exists h.decide.computableIn

end computable

/-! ### What one stage does -/

lemma stage_succ (s : ℕ) : stage (s + 1) = next s (stage s) := rfl

lemma Acts.wants {s i : ℕ} (h : Acts s i) : Wants s (stage s) i := by
  obtain ⟨rfl, h⟩ := h
  have := List.findIdx_getElem (p := fun i => decide (Wants s (stage s) i))
    (xs := List.range (s + 1)) (w := by simpa [least] using Nat.lt_succ_of_le h)
  simpa [least] using this

lemma exists_acts {s i : ℕ} (hi : i ≤ s) (h : Wants s (stage s) i) : ∃ j ≤ i, Acts s j := by
  have hle : least s (stage s) ≤ i := by
    by_contra! hlt
    have := List.not_of_lt_findIdx (p := fun i => decide (Wants s (stage s) i)) hlt
    simp [h] at this
  exact ⟨_, hle, rfl, hle.trans hi⟩

lemma mem_succ {s x : ℕ} {b : Bool} : (b, x) ∈ (stage (s + 1)).1 ↔
    (b, x) ∈ (stage s).1 ∨ ∃ j, Acts s j ∧ b = side j ∧ x = (entry s j).1 := by
  rw [stage_succ, next]
  split_ifs with h
  · rw [List.mem_cons, or_comm, Prod.mk_inj]
    refine or_congr_right ⟨fun h' => ⟨_, ⟨rfl, h⟩, h'⟩, ?_⟩
    rintro ⟨j, ⟨rfl, -⟩, h'⟩
    exact h'
  · refine ⟨.inl, fun h' => h'.resolve_right ?_⟩
    rintro ⟨j, ⟨rfl, hj⟩, -⟩
    exact h hj

/-- `R_i` keeps its candidate and its mark if no `R_j` with `j ≤ i` acts. -/
lemma entry_keep {s i : ℕ} (hi : i ≤ s) (h : ∀ j ≤ i, ¬ Acts s j) : entry (s + 1) i = entry s i := by
  rw [entry, item, stage_succ, next]
  split_ifs with hl
  · have : i < least s (stage s) := by
      by_contra! hle
      exact h _ hle ⟨rfl, hl⟩
    rw [List.getElem?_append_left (by simpa using this)]
    simp [this, entry]
  · simp [Nat.lt_succ_of_le hi, entry]

lemma entry_act {s i : ℕ} (h : Acts s i) : entry (s + 1) i = ((entry s i).1, true) := by
  obtain ⟨rfl, h⟩ := h
  rw [entry, item, stage_succ, next, ite_eq_left h]
  simp [entry]

/-- `R_i` gets a new candidate if it has none or if some `R_j` with `j < i` has acted. -/
lemma entry_new {s i : ℕ} (h : s < i ∨ ∃ j < i, Acts s j) :
    entry (s + 1) i = (fresh (s + 1) i, false) := by
  rw [entry, item, stage_succ, next]
  split_ifs with hl
  · have : least s (stage s) < i := by
      rcases h with h | ⟨j, hj, rfl, -⟩
      exacts [hl.trans_lt h, hj]
    rw [List.getElem?_eq_none (by simpa using this)]; rfl
  · have : s < i := h.resolve_right fun ⟨j, _, hj⟩ => hl (hj.1 ▸ hj.2)
    rw [List.getElem?_eq_none (by simpa using this)]; rfl

lemma entry_cases (s i : ℕ) : (i ≤ s ∧ (∀ j ≤ i, ¬ Acts s j) ∧ entry (s + 1) i = entry s i) ∨
    (Acts s i ∧ entry (s + 1) i = ((entry s i).1, true)) ∨
    entry (s + 1) i = (fresh (s + 1) i, false) := by
  by_cases hi : i ≤ s
  · by_cases h : ∃ j ≤ i, Acts s j
    · obtain ⟨j, hj, h⟩ := h
      rcases hj.eq_or_lt with rfl | hj
      · exact .inr (.inl ⟨h, entry_act h⟩)
      · exact .inr (.inr (entry_new (.inr ⟨j, hj, h⟩)))
    · push Not at h
      exact .inl ⟨hi, h, entry_keep hi h⟩
  · exact .inr (.inr (entry_new (.inl (not_le.1 hi))))

lemma entry_zero (i : ℕ) : entry 0 i = (fresh 0 i, false) := by simp [entry, item, stage]

/-- New candidates are larger than all numbers used before, and different for different
requirements. -/
lemma fresh_inj {s t i j : ℕ} (hi : i ≤ s) (hj : j ≤ t) (h : fresh s i = fresh t j) :
    s = t ∧ i = j := by
  unfold fresh at h
  rcases lt_trichotomy s t with hst | rfl | hst
  · nlinarith [Nat.mul_le_mul (show s + 2 ≤ t + 1 by omega) (show s + 2 ≤ t + 1 by omega)]
  · exact ⟨rfl, by omega⟩
  · nlinarith [Nat.mul_le_mul (show t + 2 ≤ s + 1 by omega) (show t + 2 ≤ s + 1 by omega)]

lemma lt_fresh (s i : ℕ) : s < fresh s i := by unfold fresh; nlinarith

lemma exists_fresh {s i : ℕ} (hi : i ≤ s) : ∃ t, i ≤ t ∧ t ≤ s ∧ (entry s i).1 = fresh t i := by
  induction s with
  | zero => exact ⟨0, hi, le_rfl, by rw [entry_zero]⟩
  | succ s ih =>
    rcases entry_cases s i with ⟨h, -, he⟩ | ⟨h, he⟩ | he
    · obtain ⟨t, h1, h2, h3⟩ := ih h
      exact ⟨t, h1, h2.trans (Nat.le_succ s), by rw [he, h3]⟩
    · obtain ⟨t, h1, h2, h3⟩ := ih h.2
      exact ⟨t, h1, h2.trans (Nat.le_succ s), by rw [he, h3]⟩
    · exact ⟨s + 1, hi, le_rfl, by rw [he]⟩

lemma stage_mono {s t : ℕ} (h : s ≤ t) {a : Bool × ℕ} (ha : a ∈ (stage s).1) : a ∈ (stage t).1 := by
  induction h with
  | refl => exact ha
  | step _ ih => exact mem_succ.2 (.inl ih)

end Arche.Lessons.Degrees.Stages
