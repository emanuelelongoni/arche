import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips
import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Routes Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Ports Arche.Lessons.Astra.CombCorridorsHardQuestions1.Tips Arche.Lessons.Astra.CombCorridorsHardQuestions1.Corridor


variable {O I : Type} {H : Host O} {K : Block I} {p q r : Port}


def leaf (e : Exact K) (p q : Port) (n : p ≠ q) : List (Unit ⊕ I) :=
  (e.cross p q n).map Sum.inr ++ [marker I]

theorem leaf_root (e : Exact K) (n : p ≠ q) :
    Root (aux K p) (.inr (K.pin p)) (leaf e p q n) := by
  obtain ⟨⟨a,h⟩,l⟩ := e.valid p q n
  let f : I → Unit ⊕ I := Sum.inr
  have head : ((e.cross p q n).map f).head? = some (f (K.pin p)) := by rw [List.head?_map,h]; rfl
  have tail : ((e.cross p q n).map f).getLast? = some (f (K.pin q)) := by rw [List.getLast?_map,l];rfl
  have chain : ((e.cross p q n).map f).IsChain (aux K p).Adj :=
    (List.isChain_map _).mpr a.path
  have adj : (aux K p).Adj (f (K.pin q)) (marker I) := ⟨q,n.symm,rfl⟩
  refine ⟨⟨?_,?_,join chain (List.isChain_singleton _) tail rfl adj⟩,
    (head_join _ (first_ne head)).trans head⟩
  · rw [leaf,List.nodup_append]
    refine ⟨a.simple.map Sum.inr_injective,by simp,?_⟩
    simp [marker]
  · rintro (_|i)
    · simp [leaf,marker]
    · exact List.mem_append_left _ (List.mem_map_of_mem (a.all _))

theorem leaf_ne (e : Exact K) (inj : Injective K.pin) (t : Trio p q r) :
    leaf e p q t.1 ≠ leaf e p r t.2.1 := by
  intro eq
  have h := List.append_left_injective [marker I] eq
  have he := List.map_injective_iff.mpr Sum.inr_injective h
  have z := congrArg List.getLast? he
  rw [(e.valid p q t.1).2,(e.valid p r t.2.1).2] at z
  exact t.2.2 (inj (Option.some.inj z))

theorem only_right {L : List (O ⊕ I)} (h : ∀ a, Sum.inl a ∉ L) :
    ∃ B : List I, L = B.map Sum.inr := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons x L ih =>
    cases x with
    | inl a => exact (h a (by simp)).elim
    | inr i =>
      obtain ⟨B,hB⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      exact ⟨i::B,by simp [hB]⟩

theorem leaf_end (e : Exact K) (t : Trio p q r) {L : List (Unit ⊕ I)}
    (z : Root (aux K p) (.inr (K.pin p)) L) (endL : L.getLast? = some (marker I)) :
    L = leaf e p q t.1 ∨ L = leaf e p r t.2.1 := by
  obtain ⟨A,rfl⟩ := List.getLast?_eq_some_iff.mp endL
  have dis := (List.nodup_append.mp z.1.simple).2.2
  obtain ⟨B,rfl⟩ := only_right (L := A)
    (fun _ hx => dis _ hx (marker I) (by simp) rfl)
  have y (i) : i ∈ B := by simpa [marker] using z.1.all (.inr i)
  have ne : B ≠ [] := by intro nil;simpa [nil] using y (K.pin p)
  have rt : Root K.net (K.pin p) B := by
    refine ⟨⟨(z.1.simple.of_append_left.of_map _),y,
      (List.isChain_map (R := (aux K p).Adj) (@Sum.inr Unit I)).mp z.1.path.left_of_append⟩,?_⟩
    have h := z.2
    rw [head_join _ (by simpa using ne : (B.map (@Sum.inr Unit I)) ≠ []),List.head?_map] at h
    simpa using h
  have b := List.getLast?_eq_some_getLast ne
  have adj := across z.1.path
    (show (B.map (@Sum.inr Unit I)).getLast? = some (.inr (B.getLast ne)) by
      rw [List.getLast?_map,b];rfl) rfl
  rcases (pair_adj t _).mp adj.symm with h|h
  · have eq := e.unique t.1 (L := B) ⟨rt,b.trans (congrArg some (Sum.inr.inj h))⟩
    exact .inl (by rw [eq];rfl)
  · have eq := e.unique t.2.1 (L := B) ⟨rt,b.trans (congrArg some (Sum.inr.inj h))⟩
    exact .inr (by rw [eq];rfl)
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Leaves

