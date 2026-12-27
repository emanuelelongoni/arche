import Arche.Lessons.Morse.Space
import Arche.Lessons.Simplicial.Components
import Arche.Lessons.Simplicial.Cone

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Pieces
open Arche.Lessons.Simplicial Chains Components
open Arche.Lessons.Morse.Space
noncomputable section
variable {V W : Type} [Finite V] [DecidableEq V] [Finite W] [DecidableEq W]

def Same (K : Complex V) (L : Complex W) :=
  ∀ n : ℕ, Nonempty (H ℤ K false (n+1) ≃+ H ℤ L false (n+1))

lemma pieces_rank (K : Complex V) :
    Module.finrank ℤ (H ℤ K false 1) = Nat.card (Parts (edge K)) := by
  obtain ⟨o, ho⟩ : ∃ o : LinearOrder V, o.toDecidableEq = ‹DecidableEq V› := by
    obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    exact ⟨LinearOrder.lift' e e.injective, Subsingleton.elim _ _⟩
  subst ho
  exact (Components.certificate ℤ K).2 inferInstance

abbrev full (n : ℕ) := simplex (Finset.univ : Finset (Fin n))

lemma apex (n : ℕ) [NeZero n] : Cone.Apex (full n) 0 :=
  fun _ _ => Finset.subset_univ _

lemma simplexes : Same (full 1) (full 3) := by
  intro n
  cases n with
  | zero =>
    exact ⟨((Cone.ordinary ℤ (apex 1)).symm.trans (Cone.ordinary ℤ (apex 3))).toAddEquiv⟩
  | succ n =>
    have := (Cone.contraction ℤ (apex 1) n).2
    have := (Cone.contraction ℤ (apex 3) n).2
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
             left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _,
             map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

lemma counts (n k : ℕ) : Nat.card (Face (full n) k) = n.choose k := by
  let e : Face (full n) k ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    { toFun a := ⟨a.val, Finset.mem_powersetCard.mpr a.property⟩
      invFun a := ⟨a.val, Finset.mem_powersetCard.mp a.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]
  simp

lemma different : IsEmpty (space (full 1) ≃ₜ space (full 3)) := by
  constructor
  intro e
  have one (x : space (full 1)) : x.val 0 = 1 := by
    simpa using x.property.2.1
  have eq (x y : space (full 1)) : x = y := by
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0,one,one]
  let z (a : Fin 3) : space (full 3) :=
    ⟨Pi.single a 1,memSpace.mpr ⟨fun i => by simp [Pi.single_apply]; split <;> norm_num,
      by simp [Pi.single_apply],Finset.univ,Finset.subset_univ _,by simp⟩⟩
  have h := e.symm.injective (eq (e.symm (z 0)) (e.symm (z 1)))
  have bad := congrArg (fun x : space (full 3) => x.val 0) h
  norm_num [z,Pi.single_apply] at bad

theorem same_groups :
    (∀ (K : Complex V) (L : Complex W), Same K L →
      Nat.card (Parts (edge K)) = Nat.card (Parts (edge L))) ∧
    Same (full 1) (full 3) ∧ Nat.card (Face (full 1) 1) = 1 ∧
    Nat.card (Face (full 3) 1) = 3 ∧ IsEmpty (space (full 1) ≃ₜ space (full 3)) ∧
    Nat.card (Face (full 1) 3) = 0 ∧ Nat.card (Face (full 3) 3) = 1 := by
  refine ⟨?_,simplexes,counts 1 1,counts 3 1,different,counts 1 3,counts 3 3⟩
  intro K L h
  rw [← pieces_rank,← pieces_rank]
  exact (h 0).some.toIntLinearEquiv.finrank_eq
end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Pieces
