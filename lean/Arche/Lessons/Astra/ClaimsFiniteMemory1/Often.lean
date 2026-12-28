import Mathlib

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Often

/-- Count a specified ordered pair at all adjacent positions, advancing
by one letter also when there was a match. -/
def pairs (a b : Bool) : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: w => (if x = a ∧ y = b then 1 else 0) + pairs a b (y :: w)

def balanced : Language Bool := {w | pairs false true w = pairs true false w}
def equalDigits : Language Bool := {w | w.count false = w.count true}

abbrev State := Option (Bool × Bool)

def ends : DFA Bool State where
  start := none
  step q y := match q with
    | none => some (y,y)
    | some (x,_) => some (x,y)
  accept := {q | match q with
    | none => True
    | some (x,y) => x = y}

/-- At each border the change in the digit equals the signed contribution
to the two counts. Summing leaves only the first and last digits. -/
private lemma borders (a x : Bool) (w : List Bool) :
    ∃ z, ends.evalFrom (some (a,x)) w = some (a,z) ∧
      pairs false true (x :: w) + x.toNat = pairs true false (x :: w) + z.toNat := by
  induction w generalizing x with
  | nil => exact ⟨x,rfl,rfl⟩
  | cons y w ih =>
    obtain ⟨z,h,e⟩ := ih y
    refine ⟨z,h,?_⟩
    rw [pairs,pairs]
    cases x <;> cases y <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;>
      simp <;> omega

private lemma accepts : ends.accepts = balanced := by
  ext w
  cases w with
  | nil => exact iff_of_true trivial rfl
  | cons x w =>
    obtain ⟨z,h,e⟩ := borders x x w
    rw [DFA.mem_accepts]
    change ends.evalFrom (some (x,x)) w ∈ ends.accept ↔
      pairs false true (x :: w) = pairs true false (x :: w)
    rw [h]
    change x = z ↔ _
    cases x <;> cases z <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;>
      simp <;> omega

private def tests : Fin 5 → List Bool :=
  ![[],[false],[true],[false,true],[true,false]]

private lemma separate : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 3,
    ¬ ((pairs false true (tests i ++ tests k.castSucc.castSucc) =
        pairs true false (tests i ++ tests k.castSucc.castSucc)) ↔
       (pairs false true (tests j ++ tests k.castSucc.castSucc) =
        pairs true false (tests j ++ tests k.castSucc.castSucc))) := by
  decide

private lemma future {Q : Type} (D : DFA Bool Q) (u v w : List Bool)
    (e : D.eval u = D.eval v) : u ++ w ∈ D.accepts ↔ v ++ w ∈ D.accepts := by
  unfold DFA.eval at e
  simp only [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append,e]

private lemma minimal {Q : Type} [Fintype Q] (D : DFA Bool Q) (h : D.accepts = balanced) :
    5 ≤ Fintype.card Q := by
  have inj : Function.Injective (fun i => D.eval (tests i)) := by
    intro i j e
    by_contra ne
    obtain ⟨k,diff⟩ := separate i j ne
    have same := future D _ _ (tests k.castSucc.castSucc) e
    rw [h] at same
    exact diff same
  simpa using Fintype.card_le_of_injective _ inj

private lemma nonregular : ¬ equalDigits.IsRegular := by
  rintro ⟨Q,hQ,D,h⟩
  have test (m n : ℕ) :
      List.replicate m false ++ List.replicate n true ∈ D.accepts ↔ m = n := by
    rw [h]
    change (List.replicate m false ++ List.replicate n true).count false =
      (List.replicate m false ++ List.replicate n true).count true ↔ m = n
    simp [List.count_replicate]
  have inj : Function.Injective (fun n => D.eval (List.replicate n false)) := by
    intro m n e
    exact (test m n).mp ((future D _ _ (List.replicate n true) e).mpr ((test n n).mpr rfl))
  have : Finite ℕ := Finite.of_injective _ inj
  exact not_finite ℕ

/-- Five notes are necessary and sufficient for equal numbers of 01 and 10
borders. No finite number suffices for equal numbers of 0 and 1. -/
theorem certificate : balanced.IsRegular ∧ ends.accepts = balanced ∧ Fintype.card State = 5 ∧
    (∀ {Q : Type} [Fintype Q] (D : DFA Bool Q), D.accepts = balanced → 5 ≤ Fintype.card Q) ∧
    ¬ equalDigits.IsRegular :=
  ⟨⟨State,inferInstance,ends,accepts⟩,accepts,by decide,fun D h => minimal D h,nonregular⟩

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Often
