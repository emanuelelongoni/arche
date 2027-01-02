import Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared
import Arche.Lessons.Complexity.GraphsTools

namespace Arche.Lessons.Astra.LogicComplexityHardQuestions1.Cover
noncomputable section
open Function
open Arche.Lessons.Complexity
open TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared


/-- A three-element subset is written by listing its three distinct names.
    The order is immaterial in the covering test. -/
abbrev Trio := Word × Word × Word
abbrev Data := List Word × List Trio

def points (t : Trio) : List Word := [t.1,t.2.1,t.2.2]
def valid (D : Data) : Prop :=
  ∀ t ∈ D.2, (points t).Nodup ∧ ∀ x ∈ points t, x ∈ D.1

def Solves (D : Data) (M : Set Trio) : Prop :=
  (∀ t ∈ M, t ∈ D.2) ∧ ∀ x ∈ D.1, ∃! t, t ∈ M ∧ x ∈ points t

def HasCover (D : Data) : Prop := ∃ M, Solves D M

/-- Equivalence with disjoint union of a subfamily of unordered three-sets,
    including for repeated or differently ordered presentations of the same set. -/
lemma unordered (D : Data) (hv : valid D) :
    HasCover D ↔ ∃ U : Set (Finset Word),
      (∀ s ∈ U, s.card = 3 ∧ ∃ t ∈ D.2, (points t).toFinset = s) ∧
      (∀ x, x ∈ D.1 ↔ ∃ s ∈ U, x ∈ s) ∧
      (∀ s ∈ U, ∀ t ∈ U, s ≠ t → Disjoint s t) := by
  constructor
  · rintro ⟨M, hm, he⟩
    refine ⟨(fun t => (points t).toFinset) '' M, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(List.toFinset_card_of_nodup (hv t (hm t ht)).1).trans rfl, t, hm t ht, rfl⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨t, ⟨ht, ht'⟩, _⟩ := he x hx
        exact ⟨_, ⟨t, ht, rfl⟩, List.mem_toFinset.mpr ht'⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
        exact (hv t (hm t ht)).2 x (List.mem_toFinset.mp hx)
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hh := he x ((hv s (hm s hs)).2 x (List.mem_toFinset.mp hx))
      have e := hh.unique (show s ∈ M ∧ x ∈ points s from ⟨hs, List.mem_toFinset.mp hx⟩)
        (show t ∈ M ∧ x ∈ points t from ⟨ht, List.mem_toFinset.mp hy⟩)
      exact hst (congrArg (fun r => (points r).toFinset) e)
  · rintro ⟨U,hu,he,hd⟩
    choose f hf using fun s : U => (hu _ s.property).2
    refine ⟨Set.range f, ?_, ?_⟩
    · rintro _ ⟨s,rfl⟩
      exact (hf s).1
    intro x hx
    obtain ⟨s,hs,hx⟩ := (he x).mp hx
    let a : U := ⟨s,hs⟩
    refine ⟨f a, ⟨⟨a,rfl⟩, List.mem_toFinset.mp (by rw [(hf a).2]; exact hx)⟩, ?_⟩
    rintro _ ⟨⟨b,rfl⟩,hb⟩
    have hb' := List.mem_toFinset.mpr hb
    rw [(hf b).2] at hb'
    have hba : b.val = a.val := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd _ b.property _ a.property hn) hb' hx
    exact congrArg f (Subtype.ext hba)

def row (t : Trio) := pair t.1 (pair t.2.1 t.2.2)
def unrow (w : Word) : Trio := ((cut w).1, cut (cut w).2)
def write (D : Data) := pair (listWord D.1) (listWord (D.2.map row))
def read (w : Word) : Data := (readList (cut w).1, (readList (cut w).2).map unrow)

@[simp] lemma unrow_row (t : Trio) : unrow (row t) = t := by simp [unrow, row, cut_pair]
@[simp] lemma roundtrip (D : Data) : read (write D) = D := by
  simp [write, read, cut_pair, List.map_map, Function.comp_def]

def X3C : Language Bool := {w | ∃ D : Data, w = write D ∧ valid D ∧ HasCover D}

lemma encode_iff (D : Data) : write D ∈ X3C ↔ valid D ∧ HasCover D := by
  constructor
  · rintro ⟨D',he,h⟩
    have e : D = D' := by simpa only [roundtrip] using congrArg read he
    exact e.symm ▸ h
  · exact fun h => ⟨D,rfl,h⟩

lemma invalid : [] ∉ X3C := by
  rintro ⟨D,h,_⟩
  have he := congrArg List.length h
  simp [write, pair_def, listWord, length_encodeList, length_delim] at he
  omega

/-- The mask has one position for each listed row. -/
def mark (ts : List Trio) (w : Word) :=
  ((places ts).filter fun z => w[z.1.length]? == some true).map Prod.snd

lemma mark_sub (ts : List Trio) (w : Word) : ∀ t ∈ mark ts w, t ∈ ts := by
  intro t ht
  obtain ⟨⟨i,s⟩,h,rfl⟩ := List.mem_map.mp ht
  obtain ⟨j,_,hj⟩ := mem_places.mp (List.mem_filter.mp h).1
  exact List.mem_of_getElem? hj

lemma mask (ts : List Trio) (M : Set Trio) (hm : ∀ t ∈ M, t ∈ ts) :
    ∃ w : Word, w.length = ts.length ∧ ∀ t, t ∈ mark ts w ↔ t ∈ M := by
  classical
  let w := ts.map (fun t => decide (t ∈ M))
  have e (i : ℕ) {t : Trio} (ht : ts[i]? = some t) :
      (w[(ones i).length]? == some true) = true ↔ t ∈ M := by
    simp [w, List.getElem?_map, ht]
  refine ⟨w, by simp [w], fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨⟨i,s⟩,h,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
    obtain ⟨j,rfl,hj⟩ := mem_places.mp h₁
    exact (e _ hj).mp h₂
  · intro ht
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hm t ht)
    exact List.mem_map.mpr ⟨(ones j,t),List.mem_filter.mpr
      ⟨mem_places.mpr ⟨j,rfl,hj⟩,(e _ hj).mpr ht⟩,rfl⟩
def legal (D : Data) := D.2.all fun t =>
  (!decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)) &&
    (points t).all fun x => decide (x ∈ D.1)

lemma legal_iff (D : Data) : legal D = true ↔ valid D := by
  simp [legal, valid, points, and_assoc, not_or]

def once (S : List Trio) (x : Word) : Bool :=
  S.any fun t => decide (x ∈ points t) &&
    S.all fun u => !decide (x ∈ points u) || decide (u = t)

lemma once_iff (S : List Trio) (x : Word) :
    once S x = true ↔ ∃! t, t ∈ S ∧ x ∈ points t := by
  simp only [once, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨t,ht,hx,hu⟩
    exact ⟨t,⟨ht,hx⟩,fun u h => (hu u h.1).resolve_left (not_not.mpr h.2)⟩
  · rintro ⟨t,⟨ht,hx⟩,hu⟩
    exact ⟨t,ht,hx,fun u h => or_iff_not_imp_left.mpr fun k => hu u ⟨h,not_not.mp k⟩⟩

def verify (z : Word × Word) :=
  let D := read z.1
  decide (write D = z.1) && legal D && D.1.all (once (mark D.2 z.2))

section
variable {α : Type} [Coded α]
lemma poly_word_mem {l : α → List Word} {b : α → Word} (hl : Poly l) (hb : Poly b) :
    Poly fun a => decide (b a ∈ l a) := by
  have h := Poly.any hl (f := fun a t => decide (b a = t))
    (Poly.eq (hb.comp .fst) .snd)
  convert h using 2 with a
  rw [Bool.eq_iff_iff]
  simp

lemma poly_write {d : α → Data} (h : Poly d) : Poly fun a => write (d a) :=
  h.fst'.listWord.pair (Poly.listWord
    (Poly.map h.snd' (f := fun _ => row) (by unfold row; fun_prop)))

lemma poly_read {w : α → Word} (h : Poly w) : Poly fun a => read (w a) :=
  h.cut.fst'.readList.prodMk (Poly.map h.cut.snd'.readList
    (f := fun _ => unrow) (by unfold unrow; fun_prop))

lemma poly_mark {ts : α → List Trio} {w : α → Word} (h : Poly ts) (k : Poly w) :
    Poly fun a => mark (ts a) (w a) := by
  refine Poly.map (Poly.filter h.places
    (f := fun a t => (w a)[t.1.length]? == some true) ?_) (f := fun _ t => t.2) (by fun_prop)
  exact (Poly.ofFin (· == some true)).comp (Poly.getBit (by fun_prop) (by fun_prop))

lemma poly_legal {d : α → Data} (h : Poly d) : Poly fun a => legal (d a) := by
  refine Poly.all h.snd' (f := fun a t =>
    (!decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)) &&
      (points t).all fun x => decide (x ∈ (d a).1)) ?_
  refine Poly.and (by fun_prop) ?_
  refine Poly.all (l := fun z : α × Trio => points z.2) (by unfold points; fun_prop)
    (f := fun a x => decide (x ∈ (d a.1).1)) ?_
  exact poly_word_mem (l := fun z : (α × Trio) × Word => (d z.1.1).1) (b := Prod.snd)
    (by fun_prop) (by fun_prop)

lemma poly_once {ts : α → List Trio} {x : α → Word} (h : Poly ts) (k : Poly x) :
    Poly fun a => once (ts a) (x a) := by
  refine Poly.any h (f := fun a t => decide (x a ∈ points t) &&
    (ts a).all fun u => !decide (x a ∈ points u) || decide (u = t)) ?_
  refine Poly.and ?_ ?_
  · exact poly_word_mem (l := fun z : α × Trio => points z.2) (b := fun z => x z.1)
      (by unfold points; fun_prop) (by fun_prop)
  refine Poly.all (l := fun z : α × Trio => ts z.1) (by fun_prop)
    (f := fun a u => !decide (x a.1 ∈ points u) || decide (u = a.2)) ?_
  refine Poly.or (Poly.not ?_) (by fun_prop)
  exact poly_word_mem (l := fun z : (α × Trio) × Trio => points z.2) (b := fun z => x z.1.1)
    (by unfold points; fun_prop) (by fun_prop)

end

lemma poly_verify : Poly verify := by
  have hd : Poly fun z : Word × Word => read z.1 := poly_read .fst
  have hm := poly_mark hd.snd' (Poly.snd (α := Word) (β := Word))
  exact ((poly_write hd).eq .fst |>.and (poly_legal hd)).and
    (Poly.all hd.fst' (f := fun z => once (mark (read z.1).2 z.2))
      (poly_once (hm.comp .fst) .snd))

theorem inNP : InNP X3C := by
  refine inNP_iff_poly.mpr ⟨verify,poly_verify,Polynomial.X,fun x => ?_⟩
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, legal_iff, List.all_eq_true,
    once_iff, Polynomial.eval_X]
  constructor
  · rintro ⟨D,rfl,hv,M,hm,hu⟩
    obtain ⟨w,hw,he⟩ := mask D.2 M hm
    have hl := length_le_listWord (D.2.map row)
    rw [List.length_map] at hl
    refine ⟨w, by simp only [write, pair_def, List.length_append]; omega, ?_⟩
    rw [roundtrip]
    exact ⟨⟨rfl,hv⟩,by simpa only [he] using hu⟩
  · rintro ⟨w,_,⟨he,hv⟩,hu⟩
    exact ⟨read x, he.symm, hv, {t | t ∈ mark (read x).2 w}, mark_sub _ _, hu⟩

end
end Arche.Lessons.Astra.LogicComplexityHardQuestions1.Cover
