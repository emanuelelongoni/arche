import Arche.Lessons.Solvable.DerivedSeries

namespace Arche.Lessons.Astra.SolvableClosureProperties1.Extensions

open Arche.Lessons.Solvable.DerivedSeries

private lemma transportIso {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (Group.IsSolvable A ↔ Group.IsSolvable B) ∧ derivedLength A = derivedLength B := by
  have same (i : ℕ) : Subgroup.derivedSeries A i = ⊥ ↔ Subgroup.derivedSeries B i = ⊥ := by
    rw [← Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective,
      (Subgroup.derivedSeries A i).map_eq_bot_iff_of_injective (f := e.toMonoidHom) e.injective]
  constructor
  · rw [Group.isSolvable_def, Group.isSolvable_def]
    exact exists_congr same
  · unfold derivedLength
    exact congrArg sInf (Set.ext same)

variable {n : ℕ}

/-- Forget the last entry of a tuple whose last coordinate is one.
The inverse appends one. -/
private def kernelIso (G : Fin (n+1) → Type*) [∀ i, Group (G i)] :
    (Pi.evalMonoidHom G (Fin.last n)).ker ≃* (∀ i : Fin n, G i.castSucc) where
  toFun x i := x.val i.castSucc
  invFun y := ⟨Fin.snoc (α := G) y 1, Fin.snoc_last _ _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i using Fin.lastCases with
    | last =>
      have h : x.val (Fin.last n) = 1 := x.property
      exact (Fin.snoc_last (α := G) 1 (fun i => x.val i.castSucc)).trans h.symm
    | cast i => exact Fin.snoc_castSucc (α := G) 1 (fun j => x.val j.castSucc) i
  right_inv y := funext fun i => Fin.snoc_castSucc (α := G) 1 y i
  map_mul' _ _ := rfl

private lemma upper (G : Fin n → Type*) [∀ i, Group (G i)]
    (h : ∀ i, Group.IsSolvable (G i)) :
    Group.IsSolvable (∀ i, G i) ∧ derivedLength (∀ i, G i) ≤ ∑ i, derivedLength (G i) := by
  induction n with
  | zero =>
    have eq : Subgroup.derivedSeries (∀ i, G i) 0 = ⊥ := Subsingleton.elim _ _
    refine ⟨⟨0,eq⟩, le_trans ?_ (Nat.zero_le _)⟩
    exact Nat.sInf_le (s := {j | Subgroup.derivedSeries (∀ i, G i) j = ⊥}) eq
  | succ n ih =>
    let π := Pi.evalMonoidHom G (Fin.last n)
    have onto : Function.Surjective π := fun x =>
      ⟨Fin.snoc (α := G) (fun _ => 1) x, Fin.snoc_last (α := G) x (fun _ => 1)⟩
    obtain ⟨sol, bound⟩ := ih (fun i => G i.castSucc) (fun i => h i.castSucc)
    obtain ⟨sN,lN⟩ := transportIso (kernelIso G)
    obtain ⟨sQ,lQ⟩ := transportIso (QuotientGroup.quotientKerEquivOfSurjective π onto)
    obtain ⟨sP,lP⟩ := (closure_properties.{_,0} (∀ i, G i)).2.2.1 π.ker
      (sN.mpr sol).solvable (sQ.mpr (h _)).solvable
    refine ⟨⟨sP⟩,lP.trans ?_⟩
    rw [lQ, Fin.sum_univ_castSucc]
    exact Nat.add_le_add_right (lN.le.trans bound) _

/-- Projection extensions give the upper sum. Embedding each factor as
a subgroup gives the lower maximum. -/
theorem certificate (G : Fin n → Type*) [∀ i, Group (G i)]
    (h : ∀ i, Group.IsSolvable (G i)) :
    Group.IsSolvable (∀ i, G i) ∧
    Finset.univ.sup (fun i => derivedLength (G i)) ≤ derivedLength (∀ i, G i) ∧
    derivedLength (∀ i, G i) ≤ ∑ i, derivedLength (G i) := by
  obtain ⟨sol,b⟩ := upper G h
  refine ⟨sol, Finset.sup_le_iff.mpr fun i _ => ?_, b⟩
  let f := MonoidHom.mulSingle G i
  have inj : Function.Injective f := by
    intro a b e
    simpa [f] using congrFun e i
  have len := (transportIso (MonoidHom.ofInjective inj)).2
  exact len.le.trans ((closure_properties.{_,0} (∀ i, G i)).1 f.range sol.solvable).2

end Arche.Lessons.Astra.SolvableClosureProperties1.Extensions
