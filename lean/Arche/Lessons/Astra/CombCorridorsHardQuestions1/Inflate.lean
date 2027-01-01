import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open scoped Classical
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors


variable {V : Type} {G : SimpleGraph V} {P Q R A B : List V} {x y u : V}

variable {W : Type} {T : SimpleGraph W} {U D : List W} {f : V → W} {j : V}

/-- Replace one symbol by an entire segment. The other symbols just
change their names. -/
def inflate (j : V) (f : V → W) (D : List W) (L : List V) :=
  L.flatMap (fun x => if x = j then D else [f x])

theorem plus (j : V) (f : V → W) (D : List W) (A B : List V) :
    inflate j f D (A++B) = inflate j f D A ++ inflate j f D B :=
  List.flatMap_append

theorem plain (n : j ∉ A) (f : V → W) (D : List W) :
    inflate j f D A = A.map f := by
  induction A with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨d,a⟩ : j ≠ x ∧ j ∉ L := by simpa using n
    change (if x=j then D else [f x]) ++ inflate j f D L = _
    rw [ite_eq_right (Ne.symm d),ih a]
    rfl

theorem backwards (j : V) (f : V → W) (D : List W) (A : List V) :
    (inflate j f D A).reverse = inflate j f D.reverse A.reverse := by
  unfold inflate
  rw [List.reverse_flatMap]
  congr 1
  funext x
  simp [apply_ite List.reverse]

theorem grows (h : D ≠ []) (j : V) (f : V → W) (A : List V) :
    A.length ≤ (inflate j f D A).length := by
  induction A with
  | nil => simp
  | cons x L ih =>
    change (x::L).length ≤ ((if x=j then D else [f x]) ++ inflate j f D L).length
    have := List.length_pos_iff.mpr h
    rw [List.length_cons,List.length_append]
    split
    · omega
    · simp only [List.length_cons,List.length_nil]; omega

theorem tip (t : A.getLast? = some x) (n : x ≠ j) (f : V → W) (D : List W) :
    (inflate j f D A).getLast? = some (f x) := by
  obtain ⟨L,rfl⟩ := List.getLast?_eq_some_iff.mp t
  rw [plus,plain (show j ∉ [x] by simp [Ne.symm n])]
  exact List.getLast?_concat

theorem lift_jump (h : x ≠ j) (j' : D ≠ []) (a : P.Nodup) (d : Jump G P x Q)
    {w} (t : (inflate j f D P).getLast? = some w) (adj : T.Adj (f x) w)
    (U : List W) :
    ∃ D', (D'=D ∨ D'=D.reverse) ∧
      Jump T (U++inflate j f D P) (f x) (U++inflate j f D' Q) := by
  obtain ⟨A,B,rfl,rfl,n,_⟩ := d
  have split (L : List V) (E : List W) :
      inflate j f E (A++x::L) = inflate j f E A ++ f x :: inflate j f E L := by
    rw [plus]
    change _ ++ ((if x=j then E else [f x]) ++ _) = _
    rw [ite_eq_right h]
    rfl
  have b := n.trans (grows j' j f B)
  rw [split,last_join _ (by simp),List.getLast?_cons_of_ne_nil (long b)] at t
  have alt : ∃ E, (E=D ∨ E=D.reverse) ∧ inflate j f E A = inflate j f D A ∧
      inflate j f E B.reverse = (inflate j f D B).reverse := by
    by_cases m : j ∈ A
    · have nb : j ∉ B := fun z => (List.nodup_append.mp a).2.2 _ m _
        (List.mem_cons_of_mem _ z) rfl
      refine ⟨D,.inl rfl,rfl,?_⟩
      rw [plain (by simpa using nb : j ∉ B.reverse),plain nb,List.map_reverse]
    · exact ⟨D.reverse,.inr rfl,by rw [plain m,plain m],(backwards _ _ _ _).symm⟩
  obtain ⟨E,z,e,r⟩ := alt
  refine ⟨E,z,U++inflate j f D A,inflate j f D B,?_,?_,b,w,t,adj⟩
  · rw [split,List.append_assoc]
  · rw [split,e,r,List.append_assoc]

theorem rename (U : List W) (inc : ∀ x y, G.Adj x y → T.Adj (f x) (f y))
    (d : Jump G P x Q) : Jump T (U ++ P.map f) (f x) (U ++ Q.map f) := by
  obtain ⟨A,B,rfl,rfl,n,w,t,ed⟩ := d
  exact ⟨U++A.map f,B.map f,by simp [List.append_assoc],by simp [List.append_assoc],
    by simpa using n, f w, by rw [List.getLast?_map,t]; rfl,inc x w ed⟩

theorem not_first (fi : Injective f) (n : x ∉ P.head?) : f x ∉ (P.map f).head? := by
  cases P with
  | nil => simp
  | cons y L => exact fun m => n (congrArg some (fi (Option.some.inj m)))
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Inflate

