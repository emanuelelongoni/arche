import Arche.Lessons.InverseGalois.Resolvent

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsValues
open Equiv MulAction Arche.Lessons.InverseGalois.Resolvent
noncomputable section

/-- Count expressions as functions of the letters. -/
theorem divides {R S : Type*} (n : ℕ) (f : (Fin n → R) → S) :
    Nat.card (Set.range (fun g : Perm (Fin n) => fun x : Fin n → R => f (x ∘ g))) ∣
      Nat.factorial n := by
  let : MulAction (Perm (Fin n)) ((Fin n → R) → S) :=
    { smul := fun g F x => F (x ∘ g)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  change Nat.card (orbit (Perm (Fin n)) f) ∣ _
  refine ⟨Nat.card (stabilizer (Perm (Fin n)) f), ?_⟩
  rw [← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup (Perm (Fin n)) f)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

abbrev G := Perm (Fin 4)

def value (i : Fin 3) (x : Fin 4 → ℚ) := beta x i

theorem distinct : Function.Injective value := by
  intro i j h
  exact beta_injective (α := fun k : Fin 4 => (k.val : ℚ))
    (fun a b e => Fin.ext (by dsimp at e; exact_mod_cast e)) (congrFun h _)

theorem moves (g : G) (i : Fin 3) :
    (fun x => value i (x ∘ g)) = value (toThree g i) := by
  funext x
  change beta (x ∘ g) i = beta x (place g i)
  rw [beta_eq_sum, beta_eq_sum, place_spec,
    Finset.sum_image (fun _ _ _ _ e => Finset.image_injective g.injective e)]
  exact Finset.sum_congr rfl fun s _ => (Finset.prod_image (fun _ _ _ _ e => g.injective e)).symm

theorem blocks :
    Function.Injective pairing ∧
    (∀ g : G, ∀ i, pairing (toThree g i) = (pairing i).image (·.image g)) ∧
    toThree.ker = V ∧ Nat.card toThree.ker = 4 :=
  ⟨pairing_injective, place_spec, ker_eq, ker_eq.symm ▸ card_V⟩

set_option maxRecDepth 100000 in
private lemma fibers : ∀ i j : Fin 3, Fintype.card {g : G // toThree g i = j} = 8 := by
  decide +kernel

theorem eight (i j : Fin 3) :
    Nat.card {g : G // (fun x => value i (x ∘ g)) = value j} = 8 := by
  simp_rw [moves, distinct.eq_iff]
  exact (Nat.card_eq_fintype_card).trans (fibers i j)

theorem three :
    Nat.card (Set.range (fun g : G => fun x : Fin 4 → ℚ =>
      x (g 0) * x (g 1) + x (g 2) * x (g 3))) = 3 := by
  change Nat.card (Set.range (fun g : G => fun x => value 0 (x ∘ g))) = 3
  rw [show (fun g : G => fun x => value 0 (x ∘ g)) = (fun g => value (toThree g 0)) from funext (fun g => moves g 0)]
  have e : Set.range (fun g : G => value (toThree g 0)) = Set.range value := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := toThree_onto (swap 0 i)
      exact ⟨g, by dsimp; rw [hg, swap_apply_left]⟩
  rw [e, Nat.card_congr (Equiv.ofInjective value distinct).symm, Nat.card_fin]

end
end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsValues
