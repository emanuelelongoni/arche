import Mathlib.Tactic.Choose
import Arche.Lessons.Sierpinski

/-! M022. In Set the two verticals are injections. The top arrow is to
be supplied. S and X live in one fixed universe, the dictionary may
live in a different one (in particular we can use Bool). -/

namespace Arche.Cues
open Function Set
universe u v
variable {S R X D : Type u} {Y B : Type v}

def Pulls (s : S → X) (j : B → Y) (f : X → Y) : Prop :=
  ∃ q : S → B, f ∘ s = j ∘ q ∧
    ∀ (T : Type u) (a : T → X) (b : T → B), f ∘ a = j ∘ b →
      ∃! w : T → S, s ∘ w = a ∧ q ∘ w = b

/-- A singleton detects an extra mark. Construct the lift on every request. -/
theorem square {s : S → X} {j : B → Y} (hs : Injective s) (hj : Injective j)
    (f : X → Y) : Pulls s j f ↔ ∀ x, x ∈ range s ↔ f x ∈ range j := by
  constructor
  · rintro ⟨q, comm, lift⟩ x
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨q d, (congrFun comm d).symm⟩
    · rintro ⟨c, hc⟩
      obtain ⟨w, ⟨wa, _⟩, _⟩ :=
        lift PUnit (fun _ => x) (fun _ => c) (funext fun _ => hc.symm)
      exact ⟨w PUnit.unit, congrFun wa PUnit.unit⟩
  · intro test
    have entry (d : S) : ∃ c, j c = f (s d) := (test _).mp ⟨d, rfl⟩
    choose q hq using entry
    refine ⟨q, funext (fun d => (hq d).symm), ?_⟩
    intro T a b agree
    have request (t : T) : ∃ d, s d = a t :=
      (test _).mpr ⟨b t, (congrFun agree t).symm⟩
    choose w hw using request
    have second : q ∘ w = b := by
      funext t
      apply hj
      exact (hq (w t)).trans ((congrArg f (hw t)).trans (congrFun agree t))
    refine ⟨w, ⟨funext hw, second⟩, ?_⟩
    rintro z ⟨ha, _⟩
    exact funext fun t => hs ((congrFun ha t).trans (hw t).symm)

def yes (_ : Unit) : Bool := true
noncomputable def row (s : S → X) := Sierpinski.write true (range s)

theorem marked (s : S → X) (x : X) : row s x = true ↔ x ∈ range s := by
  change x ∈ Sierpinski.write true (range s) ⁻¹' {true} ↔ _
  rw [Sierpinski.readWrite]

theorem sameBits {f g : X → Bool} (h : ∀ x, f x = true ↔ g x = true) : f = g := by
  funext x
  have hx := h x
  cases hf : f x <;> cases hg : g x <;> simp [hf, hg] at hx ⊢

theorem classifier {s : S → X} (hs : Injective s) :
    Pulls s yes (row s) ∧ ∀ f, Pulls s yes f → f = row s := by
  have hj : Injective yes := fun a b _ => Subsingleton.elim a b
  have accepted (y) : y ∈ range yes ↔ y = true :=
    ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩
  refine ⟨(square hs hj _).mpr (fun x => (marked s x).symm.trans (accepted _).symm), ?_⟩
  intro f pb
  have test := (square hs hj f).mp pb
  exact sameBits fun x => (accepted _).symm.trans ((test x).symm.trans (marked s x).symm)

def Equivalent (r : R → X) (s : S → X) :=
  ∃ (h : R → S) (k : S → R), s ∘ h = r ∧ r ∘ k = s

theorem sameRow {r : R → X} {s : S → X} (_hr : Injective r) (_hs : Injective s) :
    row r = row s ↔ Equivalent r s := by
  constructor
  · intro rows
    have same (x) : x ∈ range r ↔ x ∈ range s := by
      rw [← marked, ← marked, rows]
    have right (d) : ∃ e, s e = r d := (same _).mp ⟨d, rfl⟩
    have left (e) : ∃ d, r d = s e := (same _).mpr ⟨e, rfl⟩
    choose h hh using right
    choose k hk using left
    exact ⟨h, k, funext hh, funext hk⟩
  · rintro ⟨h, k, sh, rk⟩
    apply sameBits
    intro x
    rw [marked, marked]
    exact ⟨fun ⟨d, hd⟩ => ⟨h d, (congrFun sh d).trans hd⟩,
           fun ⟨e, he⟩ => ⟨k e, (congrFun rk e).trans he⟩⟩

theorem inverses {r : R → X} {s : S → X} (hr : Injective r) (hs : Injective s)
    {h : R → S} {k : S → R} (sh : s ∘ h = r) (rk : r ∘ k = s) :
    LeftInverse k h ∧ RightInverse k h ∧ Bijective h := by
  have left : LeftInverse k h := fun d =>
    hr ((congrFun rk (h d)).trans (congrFun sh d))
  have right : RightInverse k h := fun e =>
    hs ((congrFun sh (k e)).trans (congrFun rk e))
  exact ⟨left, right, left.injective, right.surjective⟩

abbrev Entries (X : Type u) := {p : Set X × X // p.2 ∈ p.1}
def includeEntry : Entries X → Set X × X := Subtype.val
def relabel (F : D → Set X) (p : D × X) := (F p.1, p.2)
def programme (r : R → D × X) (d : D) : Set X := {x | (d, x) ∈ range r}

theorem dictionary (X : Type u) :
    Injective (includeEntry (X := X)) ∧ ∀ (U : Set X) x,
      (U, x) ∈ range includeEntry ↔ x ∈ U := by
  refine ⟨fun _ _ h => Subtype.ext h, fun U x => ⟨?_, fun hx => ⟨⟨(U, x), hx⟩, rfl⟩⟩⟩
  rintro ⟨p, hp⟩
  change p.val = (U, x) at hp
  have hm := p.property
  rw [hp] at hm
  exact hm

theorem power {r : R → D × X} (hr : Injective r) :
    Pulls r includeEntry (relabel (programme r)) ∧
    ∀ F, Pulls r includeEntry (relabel F) → F = programme r := by
  obtain ⟨inj, entry⟩ := dictionary X
  refine ⟨(square hr inj _).mpr ?_, ?_⟩
  · rintro ⟨d, x⟩
    exact (entry (programme r d) x).symm
  · intro F pb
    have test := (square hr inj _).mp pb
    exact funext fun d => Set.ext fun x => ((test (d, x)).trans (entry (F d) x)).symm


theorem squareAnswer {r : R → X} {s : S → X} {j : B → Y}
    (hr : Injective r) (hs : Injective s) (hj : Injective j) (f : X → Y) :
    (Pulls s j f ↔ ∀ x, x ∈ range s ↔ f x ∈ range j) ∧
    (Pulls s yes (row s) ∧ ∀ g, Pulls s yes g → g = row s) ∧
    (row r = row s ↔ Equivalent r s) ∧
    ∀ (h : R → S) (k : S → R), s ∘ h = r → r ∘ k = s →
      LeftInverse k h ∧ RightInverse k h ∧ Bijective h :=
  ⟨square hs hj f, classifier hs, sameRow hr hs, fun _ _ => inverses hr hs⟩

inductive Lamp | west | east | centre deriving DecidableEq
inductive Symbol | moon | sun deriving DecidableEq
open Lamp Symbol
-- false = button 1, true = button 2.
def old : Bool → Lamp | false => west | true => east
def fresh : Symbol → Lamp | moon => east | sun => west
def swapped : Bool → Lamp := old ∘ Bool.not
def forward : Bool → Symbol | false => sun | true => moon
def back : Symbol → Bool | sun => false | moon => true
def lit : Set Lamp := {west, east}

theorem wiring :
    Injective old ∧ Injective fresh ∧ Injective swapped ∧
    fresh ∘ forward = old ∧ old ∘ back = fresh ∧
    LeftInverse back forward ∧ RightInverse back forward ∧
    swapped false = east ∧ old false = west ∧ swapped ≠ old ∧
    swapped ∘ Bool.not = old ∧ old ∘ Bool.not = swapped ∧
    range old = lit ∧ range fresh = lit ∧ range swapped = lit := by
  have ho : Injective old := by intro x y; cases x <;> cases y <;> decide
  have hf : Injective fresh := by intro x y; cases x <;> cases y <;> decide
  have hs : Injective swapped := by intro x y; cases x <;> cases y <;> decide
  have a : fresh ∘ forward = old := by funext x; cases x <;> rfl
  have b : old ∘ back = fresh := by funext x; cases x <;> rfl
  have inv := inverses ho hf a b
  have changeAtOne : swapped ≠ old := fun eq =>
    (by decide : east ≠ west) (congrFun eq false)
  have sw : swapped ∘ Bool.not = old := by funext x; cases x <;> rfl
  refine ⟨ho, hf, hs, a, b, inv.1, inv.2.1, rfl, rfl, changeAtOne, sw, rfl, ?_, ?_, ?_⟩
  · ext l
    cases l <;> simp [lit, old]
  · have cases2 (p : Symbol → Prop) : (∃ i, p i) ↔ p moon ∨ p sun := by
      constructor
      · rintro ⟨i, hi⟩; cases i
        · exact .inl hi
        · exact .inr hi
      · rintro (h|h)
        · exact ⟨moon, h⟩
        · exact ⟨sun, h⟩
    ext l
    cases l <;> simp [mem_range, lit, cases2, fresh]
  · ext l
    cases l <;> simp [lit, swapped, old]

abbrev Only (x : Lamp) := {l : Lamp // l = x}
def single (x : Lamp) : Only x → Lamp := Subtype.val
def stamp (_ : Lamp) : Unit := ()
def eastPick (_ : Unit) : Lamp := east

theorem collapse :
    Injective (single west) ∧ Injective (single east) ∧
    ¬ Equivalent (single west) (single east) ∧
    (∀ f : Lamp → Unit, f = stamp) ∧
    stamp ∘ single west = id ∘ (fun _ => ()) ∧
    stamp ∘ single east = id ∘ (fun _ => ()) ∧
    stamp ∘ eastPick = id ∘ id ∧
    (¬ ∃ w : Unit → Only west, single west ∘ w = eastPick) ∧
    ¬ ∃ f : Lamp → Unit, Pulls (single west) id f := by
  have miss : east ∉ range (single west) := by
    rintro ⟨p, hp⟩
    exact (by decide : east ≠ west) (hp.symm.trans p.property)
  have different : ¬ Equivalent (single west) (single east) := by
    rintro ⟨_, k, _, hk⟩
    exact miss ⟨k ⟨east, rfl⟩, congrFun hk ⟨east, rfl⟩⟩
  have forced (f : Lamp → Unit) : f = stamp := Subsingleton.elim _ _
  have stuck : ¬ ∃ w : Unit → Only west, single west ∘ w = eastPick := by
    rintro ⟨w, hw⟩
    exact miss ⟨w (), congrFun hw ()⟩
  refine ⟨Subtype.val_injective, Subtype.val_injective, different, forced, rfl, rfl,
    funext (fun _ => rfl), stuck, ?_⟩
  rintro ⟨f, pb⟩
  rw [forced f] at pb
  obtain ⟨_, _, lifts⟩ := pb
  obtain ⟨w, ⟨hw, _⟩, _⟩ := lifts Unit eastPick id (funext fun _ => rfl)
  exact stuck ⟨w, hw⟩

inductive Cue | dawn | noon | blackout deriving DecidableEq
open Cue
def logPairs : Set (Cue × Lamp) := {(dawn, west), (noon, west), (noon, east)}
def logEntry : logPairs → Cue × Lamp := Subtype.val
def sheet : Cue → Set Lamp | dawn => {west} | noon => lit | blackout => ∅
def printout (f : Lamp → Bool) := (f west, f east, f centre)

theorem showAnswer :
    Injective logEntry ∧ programme logEntry = sheet ∧
    Pulls logEntry includeEntry (relabel sheet) ∧
    (∀ F, Pulls logEntry includeEntry (relabel F) → F = sheet) ∧
    (∀ d, sheet d = lit ↔ d = noon) ∧
    printout (row old) = (true, true, false) ∧
    printout (row fresh) = (true, true, false) ∧
    printout (row swapped) = (true, true, false) := by
  have scan : programme logEntry = sheet := by
    have image : range logEntry = logPairs := Subtype.range_val
    funext d
    ext x
    change (d,x) ∈ range logEntry ↔ _
    rw [image]
    cases d <;> cases x <;> simp [logPairs, sheet, lit]
  have inj : Injective logEntry := Subtype.val_injective
  have universal := power inj
  rw [scan] at universal
  have justNoon (d) : sheet d = lit ↔ d = noon := by
    cases d
    · exact iff_of_false (fun h => (by decide : east ∉ ({west} : Set Lamp))
        (h.symm ▸ (by simp [lit] : east ∈ lit) : east ∈ sheet dawn)) (by decide)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (fun h => (by decide : east ∉ (∅ : Set Lamp))
        (h.symm ▸ (by simp [lit] : east ∈ lit) : east ∈ sheet blackout)) (by decide)
  have bits {A : Type} (s : A → Lamp) (hs : range s = lit) :
      printout (row s) = (true, true, false) := by
    have w : row s west = true := (marked _ _).mpr (hs.symm ▸ (by simp [lit] : west ∈ lit))
    have e : row s east = true := (marked _ _).mpr (hs.symm ▸ (by simp [lit] : east ∈ lit))
    have c : row s centre = false := Bool.eq_false_of_not_eq_true (by
      rw [marked, hs]
      simp [lit])
    exact Prod.ext w (Prod.ext e c)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, oldHit, freshHit, swappedHit⟩ := wiring
  exact ⟨inj, scan, universal.1, universal.2, justNoon, bits old oldHit, bits fresh freshHit,
    bits swapped swappedHit⟩

end Arche.Cues
