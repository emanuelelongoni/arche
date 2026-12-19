import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Set.Function

/-! Aluffi I.2.7 and I.5.3. Literal sets of classes and image values. -/

open CategoryTheory Function

namespace Arche.SetQuotients

universe u v

section
variable {C : Type u} [Category.{v} C] {P Q : C}

def Initial (P : C) := ∀ T : C, ∃! _ : P ⟶ T, True

theorem selfMap (i : Initial P) (t : P ⟶ P) : t = 𝟙 P :=
  (i P).unique trivial trivial

/-- Proposition 5.4, initial half. -/
theorem initialIso (i : Initial P) (j : Initial Q) : ∃! _ : P ≅ Q, True := by
  obtain ⟨u, _, only⟩ := i Q
  obtain ⟨v, _, _⟩ := j P
  have homeP := selfMap i (u ≫ v)
  have homeQ := selfMap j (v ≫ u)
  exact ⟨⟨u, v, homeP, homeQ⟩, trivial, fun t _ => Iso.ext (only t.hom trivial)⟩

end

variable {A B Z : Type u} (R : Setoid A) (f : A → B)

/-- A class is a subset, with Aluffi's order of arguments. -/
def block (a : A) : Set A := {b | R.r b a}

abbrev Classes := ↥(Set.range (block R))

def project (a : A) : Classes R := ⟨block R a, a, rfl⟩

def same : Setoid A where
  r a b := f a = f b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def recordValue (a : A) : Set.range f := ⟨f a, a, rfl⟩

theorem classTest (a b : A) : project R a = project R b ↔ R.r a b := by
  constructor
  · intro h
    have mem : a ∈ (project R a).val := R.refl a
    rw [h] at mem
    exact mem
  · intro h
    apply Subtype.ext
    apply Set.ext
    intro x
    exact ⟨fun ha => R.trans ha h, fun hb => R.trans hb (R.symm h)⟩

theorem classOnto : Surjective (project R) := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

theorem imageOnto : Surjective (recordValue f) := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

/-- Every input has a name. The triangle fixes the answer on every name. -/
theorem forced {Z : Type v} {X : Type*} {p : A → X} (onto : Surjective p)
    {h k : X → Z} {φ : A → Z} (hh : h ∘ p = φ) (hk : k ∘ p = φ) : h = k := by
  funext x
  obtain ⟨a, rfl⟩ := onto x
  exact (congrFun hh a).trans (congrFun hk a).symm

/-- Package a representative formula after checking independence. The graph
has exactly one output per input. Choose that output, never a transversal. -/
theorem formula {Z : Type v} {X : Type*} {p : A → X} (onto : Surjective p)
    (φ : A → Z) (well : ∀ a b, p a = p b → φ a = φ b) :
    ∃ h : X → Z, h ∘ p = φ := by
  have graph (x : X) : ∃! z, ∃ a, p a = x ∧ φ a = z := by
    obtain ⟨a, rfl⟩ := onto x
    refine ⟨φ a, ⟨a, rfl, rfl⟩, ?_⟩
    rintro z ⟨b, hb, rfl⟩
    exact well b a hb
  refine ⟨fun x => (graph x).exists.choose, ?_⟩
  funext a
  exact (graph (p a)).unique (graph (p a)).exists.choose_spec ⟨a, rfl, rfl⟩

/-- Claim 5.5, uniqueness first. -/
theorem classLaw {Z : Type v} (φ : A → Z) (ok : ∀ a b, R.r a b → φ a = φ b) :
    ∃! h : Classes R → Z, h ∘ project R = φ := by
  have only {h k : Classes R → Z} (hh : h ∘ project R = φ) (hk : k ∘ project R = φ) :=
    forced (classOnto R) hh hk
  obtain ⟨h, hh⟩ := formula (classOnto R) φ fun a b e => ok a b ((classTest R a b).mp e)
  exact ⟨h, hh, fun _ hk => only hk hh⟩

/-- Supply the second promise left implicit at the end of I.5.3. -/
theorem imageLaw (φ : A → Z) (ok : ∀ a b, f a = f b → φ a = φ b) :
    ∃! k : Set.range f → Z, k ∘ recordValue f = φ := by
  have only {h k : Set.range f → Z} (hh : h ∘ recordValue f = φ) (hk : k ∘ recordValue f = φ) :=
    forced (imageOnto f) hh hk
  obtain ⟨k, hk⟩ := formula (imageOnto f) φ fun a b e => ok a b (congrArg Subtype.val e)
  exact ⟨k, hk, fun _ hh => only hh hk⟩

structure Candidate where
  target : Type u
  map : A → target
  respects : ∀ a b, R.r a b → map a = map b

instance : Category (Candidate R) where
  Hom P Q := {t : P.target → Q.target // t ∘ P.map = Q.map}
  id P := ⟨id, rfl⟩
  comp t s := ⟨s.val ∘ t.val, by rw [comp_assoc, t.property, s.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem initialTest (P : Candidate R) : Initial P ↔
    ∀ Q : Candidate R, ∃! t : P.target → Q.target, t ∘ P.map = Q.map := by
  constructor
  · intro i Q
    obtain ⟨t, _, only⟩ := i Q
    exact ⟨t.val, t.property, fun s hs => congrArg Subtype.val (only ⟨s, hs⟩ trivial)⟩
  · intro law Q
    obtain ⟨t, ht, only⟩ := law Q
    exact ⟨⟨t, ht⟩, trivial, fun s _ => Subtype.ext (only s.val s.property)⟩

def piles : Candidate R :=
  ⟨Classes R, project R, fun a b => (classTest R a b).mpr⟩

def values : Candidate (same f) :=
  ⟨Set.range f, recordValue f, fun _ _ e => Subtype.ext e⟩

theorem pilesInitial : Initial (piles R) :=
  (initialTest R _).mpr fun Q => classLaw R Q.map Q.respects

theorem valuesInitial : Initial (values f) :=
  (initialTest (same f) _).mpr fun Q => imageLaw f Q.map Q.respects

theorem compareInitial {R : Setoid A} {P Q : Candidate R} (i : Initial P) (j : Initial Q) :
    ∃! u : P.target → Q.target, u ∘ P.map = Q.map ∧ Bijective u := by
  obtain ⟨e, _, _⟩ := initialIso i j
  have left : LeftInverse e.inv.val e.hom.val :=
    fun x => congrFun (congrArg Subtype.val e.hom_inv_id) x
  have right : RightInverse e.inv.val e.hom.val :=
    fun y => congrFun (congrArg Subtype.val e.inv_hom_id) y
  exact ⟨e.hom.val, ⟨e.hom.property, bijective_iff_has_inverse.mpr ⟨_, left, right⟩⟩,
    fun _ h => ((initialTest R P).mp i Q).unique h.1 e.hom.property⟩

def Comparison (u : Classes (same f) → Set.range f) : Prop :=
  u ∘ project (same f) = recordValue f ∧ Bijective u ∧
  (∀ t, t ∘ project (same f) = recordValue f → t = u) ∧
  Surjective (project (same f)) ∧ Injective (fun y : Set.range f => y.val) ∧
  (fun y : Set.range f => y.val) ∘ u ∘ project (same f) = f

theorem recover (u : Classes (same f) → Set.range f)
    (triangle : u ∘ project (same f) = recordValue f) (bij : Bijective u)
    (only : ∀ t, t ∘ project (same f) = recordValue f → t = u) :
    ∃! t, Comparison f t := by
  have full : (fun y : Set.range f => y.val) ∘ u ∘ project (same f) = f := by
    rw [triangle]
    rfl
  exact ⟨u, ⟨triangle, bij, only, classOnto _, fun _ _ e => Subtype.ext e, full⟩,
    fun t ht => only t ht.1⟩

theorem byArrows : ∃! u, Comparison f u := by
  have i := pilesInitial (same f)
  have j := valuesInitial f
  obtain ⟨u, ⟨triangle, bij⟩, _⟩ := compareInitial i j
  exact recover f u triangle bij fun _ ht =>
    ((initialTest _ _).mp i (values f)).unique ht triangle


/-- Theorem 2.7. No use of an initial object or its universal property. -/
theorem byElements : ∃! u, Comparison f u := by
  have well (a b : A) (e : project (same f) a = project (same f) b) :
      recordValue f a = recordValue f b :=
    Subtype.ext ((classTest (same f) a b).mp e)
  obtain ⟨u, h⟩ := formula (classOnto (same f)) (recordValue f) well
  have only (t) (ht : t ∘ project (same f) = recordValue f) := forced (classOnto _) ht h
  have inj : Injective u := by
    intro x y he
    obtain ⟨a, rfl⟩ := classOnto _ x
    obtain ⟨b, rfl⟩ := classOnto _ y
    have hab := (congrFun h a).symm.trans (he.trans (congrFun h b))
    exact (classTest _ a b).mpr (congrArg Subtype.val hab)
  have surj : Surjective u := by
    intro y
    obtain ⟨a, rfl⟩ := imageOnto f y
    exact ⟨project (same f) a, congrFun h a⟩
  exact recover f u h ⟨inj, surj⟩ only

theorem agree {u v : Classes (same f) → Set.range f}
    (hu : Comparison f u) (hv : Comparison f v) : u = v :=
  forced (classOnto _) hu.1 hv.1

/-- Exercise I.5.5, with the original arrow directions. -/
def Final {R : Setoid A} (P : Candidate R) :=
  ∀ Q : Candidate R, ∃! _ : Q ⟶ P, True

theorem onePoint (P : Candidate R) (w : P.target) (alone : ∀ x, x = w) :
    Final P := by
  intro Q
  have triangle : (fun _ : Q.target => w) ∘ Q.map = P.map := funext fun a => (alone _).symm
  exact ⟨⟨_, triangle⟩, trivial, fun t _ => Subtype.ext (funext fun x => alone (t.val x))⟩

theorem returnPoint (P : Candidate R) (finalP : Final P) :
    ∃ w : P.target, (∀ a, P.map a = w) ∧ ∀ x, x = w := by
  let S : Candidate R := ⟨PUnit, fun _ => PUnit.unit, fun _ _ _ => rfl⟩
  obtain ⟨back, _, _⟩ := finalP S
  let w := back.val PUnit.unit
  have constant (a : A) : P.map a = w := (congrFun back.property a).symm
  let out : P ⟶ S := ⟨fun _ => PUnit.unit, rfl⟩
  have home : out ≫ back = 𝟙 P := (finalP P).unique trivial trivial
  exact ⟨w, constant, fun x => (congrFun (congrArg Subtype.val home) x).symm⟩

theorem finalObjects (P : Candidate R) :
    Final P ↔ ∃ w : P.target, ∀ x, x = w := by
  constructor
  · intro finalP
    obtain ⟨w, _, hw⟩ := returnPoint R P finalP
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact onePoint R P w hw

inductive Ticket | a | b | c
inductive Stop | north | south

open Ticket Stop

def printed : Ticket → Stop
  | a | b => north
  | c => south

abbrev Pile := Classes (same printed)
abbrev pile := project (same printed)

theorem ticketData :
    (pile a).val = {a, b} ∧ pile b = pile a ∧ (pile c).val = {c} ∧
    (∀ p : Pile, p = pile a ∨ p = pile c) ∧ Surjective printed := by
  have ab : pile b = pile a := (classTest _ _ _).mpr rfl
  refine ⟨?_, ab, ?_, ?_, ?_⟩
  · ext x
    change printed x = printed a ↔ x ∈ ({a, b} : Set Ticket)
    cases x <;> simp [printed]
  · ext x
    change printed x = printed c ↔ x ∈ ({c} : Set Ticket)
    cases x <;> simp [printed]
  · intro p
    obtain ⟨x, rfl⟩ := classOnto _ p
    cases x
    · exact Or.inl rfl
    · exact Or.inl ab
    · exact Or.inr rfl
  · rintro (_ | _)
    · exact ⟨a, rfl⟩
    · exact ⟨c, rfl⟩

def destinations : Candidate (same printed) := ⟨Stop, printed, fun _ _ e => e⟩

/-- All stops are actually reached, so we may use the full two-stop target. -/
theorem bothInitial : Initial (piles (same printed)) ∧ Initial destinations := by
  refine ⟨pilesInitial _, (initialTest _ _).mpr ?_⟩
  intro Q
  have onto := ticketData.2.2.2.2
  obtain ⟨k, hk⟩ := formula onto Q.map Q.respects
  exact ⟨k, hk, fun _ h => forced onto h hk⟩

open scoped Classical in
noncomputable def wrong (p : Pile) := if p = pile a then south else north

open scoped Classical in
noncomputable def correct (p : Pile) := if p = pile a then north else south

theorem different : pile c ≠ pile a := by
  intro h
  have impossible : printed c = printed a := (classTest _ _ _).mp h
  cases impossible

/-- Count by checking that each stamp has exactly one pile. -/
theorem countStamps (w : Pile → Stop) (h : w (pile a) ≠ w (pile c)) :
    Injective w := by
  intro x y he
  have all := ticketData.2.2.2.1
  rcases all x with rfl | rfl <;> rcases all y with rfl | rfl
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

theorem failedTriangle : Bijective wrong ∧ wrong (pile a) = south ∧
    wrong (pile c) = north ∧ printed a = north ∧ wrong ∘ pile ≠ printed := by
  have ha : wrong (pile a) = south := by simp [wrong]
  have hc : wrong (pile c) = north := ite_eq_right different
  have bij : Bijective wrong := by
    refine ⟨countStamps _ (by rw [ha, hc]; intro h; cases h), ?_⟩
    rintro (_ | _)
    · exact ⟨pile c, hc⟩
    · exact ⟨pile a, ha⟩
  refine ⟨bij, ha, hc, rfl, ?_⟩
  intro e
  have bad : south = north := ha.symm.trans (congrFun e a)
  cases bad

theorem repair : Bijective correct ∧ correct ∘ pile = printed ∧
    (∀ t, t ∘ pile = printed → t = correct) := by
  have ha : correct (pile a) = north := by simp [correct]
  have hc : correct (pile c) = south := ite_eq_right different
  have h : correct ∘ pile = printed := by
    funext x
    cases x
    · exact ha
    · exact (congrArg correct ticketData.2.1).trans ha
    · exact hc
  refine ⟨⟨countStamps _ (by rw [ha, hc]; intro e; cases e), ?_⟩, h, ?_⟩
  · rintro (_ | _)
    · exact ⟨pile a, ha⟩
    · exact ⟨pile c, hc⟩
  · intro t ht
    funext x
    rcases ticketData.2.2.2.1 x with rfl | rfl
    · exact (congrFun ht a).trans ha.symm
    · exact (congrFun ht c).trans hc.symm

/-- Both constructions and the pointwise comparison of their outputs. -/
theorem twoRoutes : ∃ u v, Comparison f u ∧ Comparison f v ∧ u = v := by
  obtain ⟨u, hu, _⟩ := byElements f
  obtain ⟨v, hv, _⟩ := byArrows f
  exact ⟨u, v, hu, hv, agree f hu hv⟩

/-- Include the two initiality hypotheses of the proposed rule. -/
theorem ticketWitness : Initial (piles (same printed)) ∧ Initial destinations ∧
    Bijective wrong ∧ wrong (pile a) = south ∧ wrong (pile c) = north ∧
    printed a = north ∧ wrong ∘ pile ≠ printed :=
  ⟨bothInitial.1, bothInitial.2, failedTriangle⟩

theorem ticketSolution : Bijective wrong ∧ wrong ∘ pile ≠ printed ∧ Bijective correct ∧
    correct ∘ pile = printed ∧ ∀ t, t ∘ pile = printed → t = correct :=
  ⟨failedTriangle.1, failedTriangle.2.2.2.2, repair⟩

end Arche.SetQuotients
