import Arche.Lessons.Degrees.Incomparable
import TauCeti.Computability.RE

/-! # Alternating quantifiers, runs without an oracle, and words

Lemmas for the certificates of logic.degrees.hierarchy.proof and of the atoms after it. -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Shared2
open Shared Oracle Jump
open Incomparable (word primrec_word word_encode)

/-- `Q y₁ Q' y₂ Q y₃ ⋯ R(y₁, …, y_n)` with `n` alternating quantifiers over `ℕ`. The first one is `∃` for
`b = true` and `∀` for `b = false`. -/
def Alt : Bool → ℕ → (List ℕ → Prop) → Prop
  | _, 0, R => R []
  | true, n + 1, R => ∃ y, Alt false n fun l => R (y :: l)
  | false, n + 1, R => ∀ y, Alt true n fun l => R (y :: l)

/-- A condition on `a` that can be written with `n` alternating quantifiers and a decidable relation. -/
def Form {α : Type} [Primcodable α] (b : Bool) (n : ℕ) (P : α → Prop) : Prop :=
  ∃ R : α × List ℕ → Prop, ComputablePred R ∧ ∀ a, P a ↔ Alt b n fun l => R (a, l)

/-! ### Rules for the quantifiers -/

section rules
variable {α β : Type} [Primcodable α] [Primcodable β] {b : Bool} {n : ℕ}

lemma alt_not (b : Bool) (n : ℕ) (R : List ℕ → Prop) : (Alt b n fun l => ¬ R l) ↔ ¬ Alt (!b) n R := by
  induction n generalizing b R with
  | zero => cases b <;> exact Iff.rfl
  | succ n ih =>
    cases b
    · exact (forall_congr' fun y => ih true _).trans not_exists.symm
    · exact (exists_congr fun y => ih false _).trans not_forall.symm

lemma Form.not {P : α → Prop} (h : Form b n P) : Form (!b) n fun a => ¬ P a := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨_, hR.not, fun a => by beta_reduce; rw [h, alt_not, Bool.not_not]⟩

lemma Form.of_iff {P Q : α → Prop} (h : Form b n P) (H : ∀ a, Q a ↔ P a) : Form b n Q :=
  let ⟨R, hR, h⟩ := h; ⟨R, hR, fun a => (H a).trans (h a)⟩

lemma decidable_comp {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a => p (f a) :=
  Computable.computablePred (hp.decide.comp hf)

lemma Form.comp {P : β → Prop} (h : Form b n P) {f : α → β} (hf : Computable f) :
    Form b n fun a => P (f a) :=
  let ⟨_, hR, h⟩ := h
  ⟨_, decidable_comp hR ((hf.comp .fst).pair .snd), fun a => h (f a)⟩

/-- Split off the first quantifier. -/
lemma form_exists {P : α → Prop} :
    Form true (n + 1) P ↔ ∃ Q : α × ℕ → Prop, Form false n Q ∧ ∀ a, P a ↔ ∃ y, Q (a, y) := by
  constructor
  · rintro ⟨R, hR, h⟩
    have hc : Computable fun q : (α × ℕ) × List ℕ => (q.1.1, q.1.2 :: q.2) :=
      ((Primrec.fst.comp .fst).pair (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd)).to_comp
    exact ⟨_, ⟨_, decidable_comp hR hc, fun q => Iff.rfl⟩, h⟩
  · rintro ⟨Q, ⟨R, hR, hQ⟩, h⟩
    have hc : Computable fun q : α × List ℕ => ((q.1, q.2.headI), q.2.tail) :=
      ((Primrec.fst.pair (Primrec.list_headI.comp .snd)).pair (Primrec.list_tail.comp .snd)).to_comp
    exact ⟨_, decidable_comp hR hc, fun a => (h a).trans (exists_congr fun y => hQ (a, y))⟩

lemma form_forall {P : α → Prop} :
    Form false (n + 1) P ↔ ∃ Q : α × ℕ → Prop, Form true n Q ∧ ∀ a, P a ↔ ∀ y, Q (a, y) := by
  constructor
  · intro h
    obtain ⟨Q, hQ, h⟩ := form_exists.1 h.not
    exact ⟨_, hQ.not, fun a => by rw [← not_iff_not, h, not_forall_not]⟩
  · rintro ⟨Q, hQ, h⟩
    refine (form_exists.2 ⟨_, hQ.not, fun a => Iff.rfl⟩).not.of_iff fun a => ?_
    rw [h, not_exists_not]

/-- If a decidable condition chooses between two conditions, no new quantifier is needed. -/
lemma Form.ite {P Q D : α → Prop} (hP : Form b n P) (hQ : Form b n Q) (hD : ComputablePred D) :
    Form b n fun a => if D a then P a else Q a := by
  obtain ⟨R, hR, hP⟩ := hP
  obtain ⟨S, hS, hQ⟩ := hQ
  refine ⟨fun q => if D q.1 then R q else S q, Computable.computablePred
    ((Computable.cond (hD.decide.comp .fst) hR.decide hS.decide).of_eq fun q => ?_), fun a => ?_⟩
  · by_cases h : D q.1 <;> simp [h]
  · by_cases h : D a <;> simp [h, hP, hQ]

/-- An unused variable after the others. -/
lemma alt_take (b : Bool) (n : ℕ) (R : List ℕ → Prop) :
    (Alt b (n + 1) fun l => R (l.take n)) ↔ Alt b n R := by
  induction n generalizing b R with
  | zero => cases b <;> simp [Alt]
  | succ n ih =>
    cases b
    · exact forall_congr' fun y => ih true fun l => R (y :: l)
    · exact exists_congr fun y => ih false fun l => R (y :: l)

lemma Form.succ {P : α → Prop} (h : Form b n P) : Form b (n + 1) P := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨fun q => R (q.1, q.2.take n), decidable_comp hR
    (Primrec.fst.pair (Primrec.list_take.comp (.const n) .snd)).to_comp,
    fun a => by rw [h, alt_take b n fun l => R (a, l)]⟩

/-- An unused variable before the others. -/
lemma Form.succ' {P : α → Prop} (h : Form false n P) : Form true (n + 1) P :=
  form_exists.2 ⟨_, h.comp .fst, fun _ => (exists_const ℕ).symm⟩

lemma form_of_computable {P : α → Prop} (h : ComputablePred P) : ∀ n, Form b n P
  | 0 => ⟨_, decidable_comp h .fst, fun _ => by cases b <;> rfl⟩
  | n + 1 => (form_of_computable h n).succ

lemma form_zero {P : α → Prop} (h : Form b 0 P) : ComputablePred P := by
  obtain ⟨R, hR, h⟩ := h
  exact (decidable_comp hR (f := fun a => (a, [])) (.pair .id (.const []))).of_eq
    fun a => by rw [h]; cases b <;> exact Iff.rfl

/-- The `i`-th member of the finite sequence with the number `c`. -/
def entry (c i : ℕ) : ℕ := (ofNat (List ℕ) c).getD i 0

lemma primrec_entry : Primrec₂ entry :=
  (Primrec.list_getD 0).comp ((Primrec.ofNat _).comp .fst) .snd

lemma exists_entry (k : ℕ) (f : ℕ → ℕ) : ∃ c, ∀ i < k, entry c i = f i :=
  ⟨encode ((List.range k).map f), fun i hi => by simp [entry, List.getD, hi]⟩

/-- A finite conjunction of `Σ_n` conditions is `Σ_n`, and the same holds for `Π_n`. -/
lemma Form.bounded {b : Bool} {n : ℕ} {Q : α × ℕ → Prop} (h : Form b n Q) :
    Form b n fun p : α × ℕ => ∀ i < p.2, Q (p.1, i) := by
  induction n generalizing α b with
  | zero =>
    refine form_of_computable (((ComputablePred.exists_lt
      (p := fun a i => ¬ Q (a, i)) (form_zero h).not).not).of_eq fun p => ?_) 0
    simp
  | succ n ih =>
    have h1 : Computable fun q : (α × ℕ) × ℕ => ((q.1.1, q.2), q.1.2) :=
      ((Primrec.fst.comp Primrec.fst).pair .snd |>.pair (Primrec.snd.comp .fst)).to_comp
    cases b
    · -- the quantifier "for all `i < k`" changes places with the quantifier `∀ y`
      obtain ⟨S, hS, h⟩ := form_forall.1 h
      refine form_forall.2 ⟨_, (ih (hS.comp h1)).comp h1, fun p => ?_⟩
      exact ⟨fun H y i hi => (h _).1 (H i hi) y, fun H i hi => (h _).2 fun y => H y i hi⟩
    · -- one number `c` codes a sequence of `y`, one for each `i`
      obtain ⟨S, hS, h⟩ := form_exists.1 h
      have h2 : Computable fun q : (α × ℕ) × ℕ => ((q.1.1, q.2), entry q.1.2 q.2) :=
        ((Primrec.fst.comp Primrec.fst).pair .snd |>.pair
          (primrec_entry.comp (Primrec.snd.comp .fst) .snd)).to_comp
      refine form_exists.2 ⟨_, (ih (hS.comp h2)).comp h1, fun p => ⟨fun H => ?_, ?_⟩⟩
      · choose! f hf using fun i hi => (h _).1 (H i hi)
        obtain ⟨c, hc⟩ := exists_entry p.2 f
        exact ⟨c, fun i hi => by simpa only [hc i hi] using hf i hi⟩
      · rintro ⟨c, hc⟩ i hi
        exact (h _).2 ⟨_, hc i hi⟩

lemma Form.and {P Q : α → Prop} (hP : Form b n P) (hQ : Form b n Q) :
    Form b n fun a => P a ∧ Q a := by
  have h0 : ComputablePred fun q : α × ℕ => q.2 = 0 :=
    (Primrec.eq.comp .snd (.const 0)).computablePred
  refine (((hP.comp .fst).ite (hQ.comp .fst) h0).bounded.comp
    (f := fun a => (a, 2)) (.pair .id (.const 2))).of_iff fun a => ?_
  refine ⟨fun h i _ => ?_, fun h => ⟨by simpa using h 0, by simpa using h 1⟩⟩
  by_cases hi : i = 0 <;> simp [hi, h.1, h.2]

/-- A quantifier `∃` over finite sequences joins a first quantifier `∃` over `ℕ`. -/
lemma Form.exists_word {P : α × List Bool → Prop} (h : Form true (n + 1) P) :
    Form true (n + 1) fun a => ∃ σ, P (a, σ) := by
  obtain ⟨Q, hQ, h⟩ := form_exists.1 h
  have hz : Primrec fun q : α × ℕ => q.2.unpair := Primrec.unpair.comp .snd
  have hc : Computable fun q : α × ℕ => ((q.1, word q.2.unpair.1), q.2.unpair.2) :=
    ((Primrec.fst.pair (primrec_word.comp (Primrec.fst.comp hz))).pair
      (Primrec.snd.comp hz)).to_comp
  refine form_exists.2 ⟨_, hQ.comp hc, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨y, hy⟩ := (h _).1 hσ
    exact ⟨Nat.pair (encode σ) y, by simpa only [Nat.unpair_pair, word_encode] using hy⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, (h _).2 ⟨_, hz⟩⟩

end rules

/-! ### Runs without an oracle -/

lemma primrec_start_empty : Primrec (start ∅) :=
  (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq
    fun _ => List.map_congr_left fun z _ => by simp [chi]

/-- The run of the program `e` on `x` for `y` steps, for programs without an oracle. -/
lemma primrec_stops : Primrec fun p : (ℕ × ℕ) × ℕ => (phiFin p.1.1 (start ∅ p.2) p.1.2).isSome := by
  have h1 : Primrec fun p : (ℕ × ℕ) × ℕ => (p.1.1, start ∅ p.2, p.1.2) :=
    (Primrec.fst.comp .fst).pair ((primrec_start_empty.comp .snd).pair (Primrec.snd.comp .fst))
  exact Primrec.option_isSome.comp (primrec_phiFin.comp h1)

/-- The relation "the program `e` stops on `x` within `y` steps" is decidable. -/
lemma decidable_stops : ComputablePred fun p : (ℕ × ℕ) × ℕ =>
    (phiFin p.1.1 (start ∅ p.2) p.1.2).isSome = true :=
  (Primrec.eq.comp primrec_stops (.const true)).computablePred

/-- Search for `y` with the oracle `A`. -/
lemma listable_exists {A : Set ℕ} {Q : ℕ × ℕ → Prop} [DecidablePred Q]
    (hQ : ComputableIn {A.oracle} fun q => decide (Q q)) : Listable {x | ∃ y, Q (x, y)} A := by
  have hp : Primrec fun c : Bool => if c = true then some () else none :=
    Primrec.ite (Primrec.eq.comp .id (.const true)) (.const _) (.const _)
  obtain ⟨e, he⟩ := listable_search (A := A)
    (f := fun x y => if decide (Q (x, y)) = true then some () else none) (hp.computableIn.comp hQ)
  refine ⟨e, fun x => ?_⟩
  rw [← he]
  exact exists_congr fun y => by by_cases h : Q (x, y) <;> simp [h]

/-! ### The sequences of one length -/

/-- The sequences of length `n`. -/
def words (n : ℕ) : List (List Bool) :=
  n.rec [[]] fun _ L => L.map (List.cons false) ++ L.map (List.cons true)

lemma mem_words {n : ℕ} {σ : List Bool} : σ ∈ words n ↔ σ.length = n := by
  induction n generalizing σ with
  | zero => simp [words]
  | succ n ih =>
    change σ ∈ (words n).map _ ++ (words n).map _ ↔ _
    cases σ with
    | nil => simp
    | cons b σ => cases b <;> simp [ih]

lemma primrec_words : Primrec words := by
  have h (b : Bool) : Primrec fun q : ℕ × List (List Bool) => q.2.map (List.cons b) :=
    Primrec.list_map .snd (Primrec.list_cons.comp (.const b) .snd).to₂
  exact Primrec.nat_rec₁ [[]] (Primrec.list_append.comp (h false) (h true)).to₂

end Arche.Lessons.Degrees.Shared2
