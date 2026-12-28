import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Graph
abbrev V := Fin 3 × Bool
def far (i j : V) := i.1 ≠ j.1 ∧ i.2 ≠ j.2
instance (i j : V) : Decidable (far i j) := by unfold far; infer_instance

lemma classify (f : Equiv.Perm V) (h : ∀ i j, far (f i) (f j) ↔ far i j) :
    ∃ (p : Equiv.Perm (Fin 3)) (s : Bool), ∀ i, f i = (p i.1, xor s i.2) := by
  have same : ∀ i j : V, i.2 = j.2 ↔ ∃ k, far i k ∧ far j k := by decide
  have layer (i j : V) (e : i.2 = j.2) : (f i).2 = (f j).2 := by
    obtain ⟨k,a,b⟩ := (same i j).mp e
    exact (same _ _).mpr ⟨f k,(h _ _).mpr a,(h _ _).mpr b⟩
  let s := (f (0,false)).2
  have upper (i) : (f (i,false)).2 = s := layer _ _ rfl
  have lower (i) : (f (i,true)).2 = !s := by
    have ne := ((h (0,false) (1,true)).mpr (by decide)).2
    rw [layer (i,true) (1,true) rfl]
    change (f (1,true)).2 = !(f (0,false)).2
    revert ne
    exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _
  let p (i : Fin 3) := (f (i,false)).1
  have inj : Function.Injective p := by
    intro i j e
    exact congrArg Prod.fst (f.injective (show f (i,false) = f (j,false) from
      Prod.ext e ((upper i).trans (upper j).symm)))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),s,?_⟩
  rintro ⟨i,b⟩
  cases b
  · exact Prod.ext rfl (by simp [upper])
  · apply Prod.ext
    · change (f (i,true)).1 = (f (i,false)).1
      by_contra bad
      have e : far (i,true) (i,false) := (h _ _).mp ⟨bad,by simp [lower,upper]⟩
      exact e.1 rfl
    · simp [lower]
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Graph
