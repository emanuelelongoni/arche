import Arche.Lessons.First.W2Laws.Boolean

set_option autoImplicit false

namespace Arche.Developments.BoxOfGates.Claim2
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean

/-!
Certificate for the claim `m2` of `dev.alg.laws.boolean-operations.box-of-gates`, stated in the section
"One gate is enough".

`{0,1}` is `Fin 2`; `1 - x` and `1 - xy` have there the same values as for whole numbers. Mathlib writes
`s.inf' h g` for the minimum and `s.sup' h g` for the maximum of the `g i` with `i` in the finite set `s`,
where `h` says that `s` is not empty.
-/

/-- `x ∣ y = 1 - xy`. -/
def bar (x y : Fin 2) : Fin 2 := 1 - x * y

/-- The machine for the position `u`, at the position `x`: the "and" of all `xᵢ` with `uᵢ = 1` and all
`1 - xᵢ` with `uᵢ = 0`. -/
def machine {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty) (u x : Fin n → Fin 2) : Fin 2 :=
  Finset.univ.inf' hn fun i => if u i = 1 then x i else 1 - x i

theorem machine_eq_one {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty) (u x : Fin n → Fin 2) :
    machine hn u x = 1 ↔ x = u := by
  unfold machine
  rw [← one_le_iff, Finset.le_inf'_iff, funext_iff]
  simp only [one_le_iff, Finset.mem_univ, true_imp_iff]
  exact forall_congr' fun i =>
    (show ∀ a b : Fin 2, (if a = 1 then b else 1 - b) = 1 ↔ b = a by decide) _ _

/-- The claim `m2`. -/
theorem certificate :
    -- `1 - xy` in whole numbers
    (∀ x y : Fin 2, ((bar x y : ℕ) : ℤ) = 1 - (x : ℕ) * (y : ℕ)) ∧
    -- "not", "and" and "or"
    (∀ x, bar x x = 1 - x) ∧ (∀ x y, 1 - bar x y = min x y) ∧
    (∀ x y, bar (1 - x) (1 - y) = max x y) ∧
    ∀ n, 1 ≤ n → ∃ hn : (Finset.univ : Finset (Fin n)).Nonempty,
      -- the machine for `u` is `1` exactly at `u`
      (∀ u x : Fin n → Fin 2, machine hn u x = 1 ↔ x = u) ∧
      -- a map with the value `1` somewhere is the maximum of the machines for its positions
      ∀ f : (Fin n → Fin 2) → Fin 2, (∃ u, f u = 1) →
        ∃ hf : (Finset.univ.filter fun u => f u = 1).Nonempty,
          ∀ x, f x = (Finset.univ.filter fun u => f u = 1).sup' hf fun u => machine hn u x := by
  refine ⟨by decide, by decide, by decide, by decide, fun n h => ⟨⟨⟨0, h⟩, Finset.mem_univ _⟩, ?_⟩⟩
  refine ⟨machine_eq_one _, fun f ⟨u, hu⟩ =>
    ⟨⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩, congrFun (ext_one fun x => ?_)⟩⟩
  refine Iff.trans ?_ ((one_le_iff _).symm.trans (Finset.le_sup'_iff _)).symm
  constructor
  · exact fun hx => ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
      (one_le_iff _).2 ((machine_eq_one _ x x).2 rfl)⟩
  · rintro ⟨v, hv, h1⟩
    rw [(machine_eq_one _ v x).1 ((one_le_iff _).1 h1)]
    exact (Finset.mem_filter.1 hv).2

end Arche.Developments.BoxOfGates.Claim2
