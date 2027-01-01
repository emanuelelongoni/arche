import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

theorem other (t : Trio p q r) (s : Port) : s = p ∨ s = q ∨ s = r := by
  revert p q r s
  unfold Trio
  decide

theorem third (n : p ≠ q) : ∃ r, Trio p q r := by
  revert p q
  unfold Trio
  decide

theorem exchange (t : Trio p q r) : Trio p r q := ⟨t.2.1,t.1,t.2.2.symm⟩

theorem perm (t : Trio p q r) : Trio q p r := ⟨t.1.symm,t.2.2,t.2.1⟩

theorem cross_rev (e : Exact K) (n : p ≠ q) :
    (e.cross p q n).reverse = e.cross q p n.symm := by
  obtain ⟨⟨t,f⟩,l⟩ := e.valid p q n
  exact e.unique n.symm ⟨⟨revTour t,by rw [List.head?_reverse,l]⟩,
    by rw [List.getLast?_reverse,f]⟩

theorem injective_or_point (e : Exact K) (n : ¬ Subsingleton I) : Injective K.pin :=
  (e.shape.resolve_left n).1

theorem multi (h : Injective K.pin) : Nontrivial I :=
  ⟨K.pin 0,K.pin 1, h.ne (by decide)⟩

theorem degrees (e : Exact K) (inj : Injective K.pin) (i : I) :
    (K.net.neighborSet i).ncard = if i ∈ Set.range K.pin then 2 else 3 := by
  have := multi inj
  exact (e.shape.resolve_left (not_subsingleton I)).2 i

/-- The extra vertex represents the whole outside segment between
the two ports other than p. -/
abbrev marker (I : Type) : Unit ⊕ I := .inl ()

def wire (K : Block I) (p : Port) : Unit ⊕ I → Unit ⊕ I → Prop
  | .inl _,.inl _ => False
  | .inr x,.inr y => K.net.Adj x y
  | .inl _,.inr x | .inr x,.inl _ => ∃ j, j ≠ p ∧ x = K.pin j

def aux (K : Block I) (p : Port) : SimpleGraph (Unit ⊕ I) where
  Adj := wire K p
  symm := by
    constructor
    rintro (a|a) (b|b) h
    · exact h
    · exact h
    · exact h
    · exact (show K.net.Adj a b from h).symm
  loopless := by
    constructor
    rintro (u|x) h
    · exact h
    · exact K.net.loopless.irrefl x h

theorem pair_adj (t : Trio p q r) (x : Unit ⊕ I) :
    (aux K p).Adj (marker I) x ↔ x = .inr (K.pin q) ∨ x = .inr (K.pin r) := by
  cases x with
  | inl => simp [aux,marker]
  | inr i =>
    change (∃ j, j ≠ p ∧ i = K.pin j) ↔ _
    constructor
    · rintro ⟨j,n,rfl⟩
      rcases (other t j).resolve_left n with rfl|rfl <;> simp
    · rintro (h|h)
      · exact ⟨q,t.1.symm,Sum.inr.inj h⟩
      · exact ⟨r,t.2.1.symm,Sum.inr.inj h⟩

theorem two (t : Trio p q r) (inj : Injective K.pin) :
    ((aux K p).neighborSet (marker I)).ncard = 2 := by
  refine Set.ncard_eq_two.mpr ⟨_,_,fun h => t.2.2 (inj (Sum.inr.inj h)),?_⟩
  ext x
  exact pair_adj t x

theorem three [Finite I] (e : Exact K) (inj : Injective K.pin) {i : I} (n : i ≠ K.pin p) :
    ((aux K p).neighborSet (.inr i)).ncard = 3 := by
  let f : I → Unit ⊕ I := Sum.inr
  have fi : Injective f := Sum.inr_injective
  by_cases h : i ∈ Set.range K.pin
  · have eq : (aux K p).neighborSet (.inr i) =
        insert (marker I) (f '' K.net.neighborSet i) := by
      ext z
      cases z with
      | inl u =>
        obtain ⟨j,eq⟩ := h
        exact iff_of_true ⟨j,fun v => n (by rw [← eq,v]),eq.symm⟩ (Set.mem_insert _ _)
      | inr a =>
        change K.net.Adj i a ↔ _
        simp [marker,f,SimpleGraph.mem_neighborSet]
    rw [eq,Set.ncard_insert_of_notMem (by simp [marker,f]),Set.ncard_image_of_injective _ fi,
      degrees e inj i,ite_eq_left h]
  · have eq : (aux K p).neighborSet (.inr i) = f '' K.net.neighborSet i := by
      ext z
      cases z with
      | inl u =>
        change (∃ j, j ≠ p ∧ i = K.pin j) ↔ _
        exact iff_of_false (fun ⟨j,_,hj⟩ => h ⟨j,hj.symm⟩) (by simp [f])
      | inr a =>
        change K.net.Adj i a ↔ _
        simp [f,SimpleGraph.mem_neighborSet]
    rw [eq,Set.ncard_image_of_injective _ fi,degrees e inj i,ite_eq_right h]
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports

