import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Times
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}


theorem inside [Finite I] (e : Exact K) (inj : Injective K.pin) (t : Trio p q r) :
    ∃ L n, Local K.net (e.cross p q t.1) L (e.cross p r t.2.1) n := by
  let := multi inj
  have n : e.cross p q t.1 ≠ e.cross p r t.2.1 := by
    intro eq
    exact leaf_ne e inj t (by unfold leaf; rw [eq])
  apply corridor (e.valid p q t.1).1 n
  intro L h
  have ne := long (size h.1)
  let y := L.getLast ne
  have hy : L.getLast? = some y := List.getLast?_eq_some_getLast ne
  have ny := ends_ne h.1.simple (size h.1) h.2 hy
  rw [Choices.count h.1 hy,degrees e inj]
  by_cases z : y ∈ Set.range K.pin
  · rw [ite_eq_left z]
    obtain ⟨j,eq⟩ := z
    rw [← eq] at hy ny
    rcases other t j with rfl|rfl|rfl
    · exact (ny rfl).elim
    · exact iff_of_true (by decide) (.inl (e.unique t.1 ⟨h,hy⟩))
    · exact iff_of_true (by decide) (.inr (e.unique t.2.1 ⟨h,hy⟩))
  · rw [ite_eq_right z]
    refine iff_of_false (by decide) ?_
    rintro (eq|eq)
    · rw [eq,(e.valid _ _ _).2] at hy
      exact z ⟨q,Option.some.inj hy⟩
    · rw [eq,(e.valid _ _ _).2] at hy
      exact z ⟨r,Option.some.inj hy⟩

theorem through [Finite I] (e : Exact K) (inj : Injective K.pin) (t : Trio p q r) :
    ∃ L n, Local (aux K p) (leaf e p q t.1) L (leaf e p r t.2.1) n := by
  let := multi inj
  apply corridor (leaf_root e t.1) (leaf_ne e inj t)
  intro L h
  obtain ⟨z,hz⟩ : ∃ z, L.getLast? = some z :=
    ⟨_,List.getLast?_eq_some_getLast (first_ne h.2)⟩
  rw [Choices.count h.1 hz]
  cases z with
  | inl u =>
    rw [two t inj]
    exact iff_of_true (by decide) (leaf_end e t h hz)
  | inr i =>
    have n : i ≠ K.pin p := by
      intro hi
      exact ends_ne h.1.simple (size h.1) h.2 hz (congrArg Sum.inr hi.symm)
    rw [three e inj n]
    refine iff_of_false (by decide) ?_
    rintro (rfl|rfl) <;> simp [leaf,marker] at hz

def Duration (e : Exact K) (p : Port) (t s : ℕ) := 1 ≤ t ∧ ∀ q r (tr : Trio p q r),
    (∃ L, Local (aux K p) (leaf e p q tr.1) L (leaf e p r tr.2.1) t) ∧
    (∃ L, Local K.net (e.cross p q tr.1) L (e.cross p r tr.2.1) s)

/-- Neither length depends on an ordering of the other two ports.
This lemma is for the case of distinct ports. -/
theorem times [Finite I] (e : Exact K) (inj : Injective K.pin) (p : Port) :
    ∃ t s, Duration e p t s := by
  obtain ⟨q,n⟩ := exists_ne p
  obtain ⟨r,tr⟩ := third n.symm
  obtain ⟨L,t,ht⟩ := through e inj tr
  obtain ⟨M,s,hs⟩ := inside e inj tr
  have pos : 1 ≤ t := by
    by_contra! h
    have nl : L = [] := List.length_eq_zero_iff.mp (by have := ht.length;omega)
    subst L
    have heq : ∀ {A B : List (Unit ⊕ I)} {m}, Local (aux K p) A [] B m → A=B :=
      fun w => by cases w; rfl
    exact leaf_ne e inj tr (heq ht)
  refine ⟨t,s,pos,?_⟩
  intro i j ij
  rcases (other tr i).resolve_left ij.1.symm with rfl|rfl
  · have eq := ((other tr j).resolve_left ij.2.1.symm).resolve_left ij.2.2.symm
    subst j
    exact ⟨⟨L,ht⟩,⟨M,hs⟩⟩
  · have eq := ((other tr j).resolve_left ij.2.1.symm).resolve_right ij.2.2.symm
    subst j
    exact ⟨⟨_,back (leaf_root e tr.1).1 ht⟩,⟨_,back (e.valid _ _ tr.1).1.1 hs⟩⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Times

