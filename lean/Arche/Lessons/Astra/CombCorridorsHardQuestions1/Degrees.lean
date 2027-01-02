import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Degrees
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
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

theorem unique_adj {a b : O ⊕ I} (d : (plug H K).Adj (.inl x) a)
    (e : (plug H K).Adj (.inl x) b) (v : proj a = proj b) : a=b := by
  cases a <;> cases b
  · exact congrArg Sum.inl (Sum.inl.inj v)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (same_port d e)

theorem deg_out (c : Cubic (old H)) (K : Block I) (x : O) :
    ((plug H K).neighborSet (.inl x)).ncard = 3 := by
  have eq : proj '' (plug H K).neighborSet (.inl x) = (old H).neighborSet (.inl x) := by
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      cases z with
      | inl a => exact h
      | inr i => obtain ⟨p,hp,_⟩ := h; exact ⟨p,hp,rfl⟩
    · intro h
      cases y with
      | inl a => exact ⟨.inl a,h,rfl⟩
      | inr i => obtain ⟨p,hp,_⟩ := h;exact ⟨.inr (K.pin p),⟨p,hp,rfl⟩,rfl⟩
  have fi : Set.InjOn proj ((plug H K).neighborSet (.inl x)) :=
    fun _ d _ e => unique_adj d e
  rw [← fi.ncard_image,eq,c _]

theorem deg_in [Finite I] (e : Exact K) (H : Host O) (i : I) :
    ((plug H K).neighborSet (.inr i)).ncard = 3 := by
  by_cases a : Subsingleton I
  · let f : Port → O ⊕ I := fun p => Sum.inl (H.link p)
    have fi : Injective f := fun _ _ h => H.link.injective (Sum.inl.inj h)
    have eq : (plug H K).neighborSet (.inr i) = f '' Set.univ := by
      ext z
      constructor
      · intro d
        cases z with
        | inl x => obtain ⟨p,rfl,_⟩ := d;exact ⟨p,Set.mem_univ _,rfl⟩
        | inr y => exact ((show K.net.Adj i y from d).ne (Subsingleton.elim _ _)).elim
      · rintro ⟨p,_,rfl⟩;exact ⟨p,rfl,Subsingleton.elim _ _⟩
    rw [eq,Set.ncard_image_of_injective _ fi,Set.ncard_univ]
    simp [Port]
  have inj := injective_or_point e a
  let f : I → O ⊕ I := Sum.inr
  have fi : Injective f := Sum.inr_injective
  by_cases pin : i ∈ Set.range K.pin
  · obtain ⟨p,rfl⟩ := pin
    have eq : (plug H K).neighborSet (.inr (K.pin p)) =
        insert (Sum.inl (H.link p)) (f '' K.net.neighborSet (K.pin p)) := by
      ext z
      cases z with
      | inl x =>
        constructor
        · rintro ⟨q,h,b⟩
          rw [inj b,h];exact Set.mem_insert _ _
        · intro h
          have eq : x=H.link p := by simpa [f] using h
          exact ⟨p,eq,rfl⟩
      | inr y =>
        change K.net.Adj _ _ ↔ _
        simp [f]
    rw [eq,Set.ncard_insert_of_notMem (by simp [f]),Set.ncard_image_of_injective _ fi,
      degrees e inj,ite_eq_left (Set.mem_range_self _)]
  · have eq : (plug H K).neighborSet (.inr i) = f '' K.net.neighborSet i := by
      ext z
      cases z with
      | inl x =>
        refine iff_of_false ?_ (by simp [f])
        rintro ⟨j,_,z⟩
        exact pin ⟨j,z.symm⟩
      | inr y =>
        change K.net.Adj _ _ ↔ _
        simp [f]
    rw [eq,Set.ncard_image_of_injective _ fi,degrees e inj,ite_eq_right pin]

theorem cubic [Finite I] (e : Exact K) (c : Cubic (old H)) : Cubic (plug H K) := by
  rintro (x|i)
  · exact deg_out c _ _
  · exact deg_in e _ _
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Degrees

