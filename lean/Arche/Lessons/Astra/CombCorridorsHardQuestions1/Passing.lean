import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Segment
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Marker

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Passing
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
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Enter Arche.Lessons.Astra.CombCorridorsHardQuestions1.Times
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Marker Arche.Lessons.Astra.CombCorridorsHardQuestions1.Segment


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}

variable {P Q R : List (O ⊕ Unit)} {A C : List O} {B : List I} {Z Y W : List (O ⊕ I)}
  {u x y : O} {v : O ⊕ Unit} {t s : Port → ℕ}

variable {N : List O} {L M T : List (Unit ⊕ I)} {n : ℕ} {a : Unit ⊕ I}

theorem internal [Finite I] (inj : Injective K.pin) (tr : Trio p q r)
    (z : Root (aux K p) (.inr (K.pin p)) L)
    (d : Jump (aux K p) L a M) : ∃ i, a = Sum.inr i := by
  cases a with
  | inr i => exact ⟨i,rfl⟩
  | inl v =>
    have h := pivot_deg z.1 d (by simp [z.2])
    rw [two tr inj] at h
    contradiction

theorem no_return [Finite I] (inj : Injective K.pin) (tr : Trio p q r)
    (z : Root (aux K p) (.inr (K.pin p)) L)
    (w : Local (aux K p) L M T n) {i : I} (avoid : Sum.inr i ∉ M.head?) :
    (Sum.inr i : O ⊕ I) ∉ (M.map (into K)).head? := by
  cases w with
  | nil => simp
  | @cons _ _ _ a _ _ d _ _ =>
    obtain ⟨j,eq⟩ := internal inj tr z d
    subst a
    exact fun m => avoid (congrArg some (congrArg Sum.inr (Sum.inr.inj (Option.some.inj m))))

/-- Expand the marker at each stage. The walk inside the auxiliary
graph never pivots at the marker, since its degree is two. -/
theorem follow [Finite I] (e : Exact K) (inj : Injective K.pin) (tr : Trio p q r)
    (begC : C.head? = some (H.link q)) (endC : C.getLast? = some (H.link r))
    (cn : face C N) (h : Tour (plug H K) (expand K A N L))
    (z : Root (aux K p) (.inr (K.pin p)) L)
    (w : Local (aux K p) L M T n) :
    ∃ E, face C E ∧ Tour (plug H K) (expand K A E T) ∧
      Walk H K u (expand K A N L) (M.map (into K)) (expand K A E T) n := by
  induction w generalizing N with
  | nil => exact ⟨N,cn,h,.nil _⟩
  | @cons L X T a xs n d w avoid ih =>
    obtain ⟨i,eq⟩ := internal inj tr z d
    subst a
    obtain ⟨y,ty,ed⟩ := lifted_edge e inj tr begC endC cn h z d
    have nd : N.map (@Sum.inl O I) ≠ [] := by simpa using nonempty_face cn (first_ne begC)
    obtain ⟨D,s,b⟩ := lift_jump (T := plug H K) (by simp [marker] : Sum.inr i ≠ marker I)
      nd z.1.simple d ty ed (A.map Sum.inl)
    obtain ⟨F,aF,rfl⟩ : ∃ F, face C F ∧ D = F.map Sum.inl := by
      rcases s with rfl|rfl
      · exact ⟨N,cn,rfl⟩
      · exact ⟨N.reverse,next_face cn,by simp⟩
    have zx : Root (aux K p) (.inr (K.pin p)) X :=
      ⟨jump_tour z.1 d,(jump_head d).trans z.2⟩
    obtain ⟨E,aE,tE,wE⟩ := ih aF (jump_tour h b) zx
    exact ⟨E,aE,tE,.cons ⟨b,by simp [into]⟩ wE (no_return inj tr zx w avoid)⟩

theorem inside_head (K : Block I) (O : Type) (m : M ≠ []) :
    ((M.map (into (O := O) K)).head?).map proj = some (k O) := by
  obtain ⟨x,hx⟩ := some_head m
  rw [List.head?_map,hx]
  cases x <;> rfl

theorem inside_last (K : Block I) (O : Type) (m : M ≠ []) :
    ((M.map (into (O := O) K)).getLast?).map proj = some (k O) := by
  obtain ⟨x,hx⟩ := some_last m
  rw [List.getLast?_map,hx]
  cases x <;> rfl

theorem passing [Finite I] (e : Exact K) (inj : Injective K.pin) (tr : Trio p q r)
    (dt : Duration e p (t p) (s p)) (f : Frame H A C p q)
    (endC : C.getLast? = some (H.link r)) :
    Stretch H K u (patch A (e.cross p q tr.1) C)
      (patch A (e.cross p r tr.2.1) C.reverse) (k O) (k O) (t p) := by
  obtain ⟨M,hm⟩ := ((dt.2 q r tr).1)
  have st : Tour (plug H K) (expand K A C (leaf e p q tr.1)) := by
    rw [unpack];exact fill f (e.valid _ _ _)
  obtain ⟨E,cn,hE,wE⟩ := follow (u := u) e inj tr f.exitAt endC (.inl rfl) st
    (leaf_root e tr.1) hm
  have last : C.reverse.getLast? = some (H.link q) := by rw [List.getLast?_reverse,f.exitAt]
  have eq := orientation e inj (exchange tr) last (flip cn) hE
  have ne : M ≠ [] := List.length_pos_iff.mp (by rw [hm.length]; exact dt.1)
  rw [eq,unpack,unpack] at wE
  exact ⟨_,wE,inside_head _ _ ne,inside_last _ _ ne⟩
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Passing

