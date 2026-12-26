import Mathlib.Computability.Partrec
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Arche.Lessons.Undecidable.Universal

/-! The recursion theorem has infinitely many solutions, for every admissible numbering. -/

namespace Arche.Lessons.Next.N8Self.Neighbours

open Computable

/-- A list of all computable partial functions with a computable common evaluation and with a
computable building in of inputs: the properties of logic.diagonal.universal. The clock in (a) is
not asked for, because it is not needed. -/
structure Admissible (ψ : ℕ → ℕ →. ℕ) : Prop where
  /-- The list contains exactly the computable partial functions. -/
  all : ∀ f : ℕ →. ℕ, Partrec f ↔ ∃ e, ψ e = f
  /-- Property (a): the common evaluation is computable. -/
  eval : Partrec₂ ψ
  /-- Property (b): inputs can be built in. -/
  build : ∀ g : ℕ → ℕ →. ℕ, Partrec₂ g →
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ x y, ψ (s x) y = g x y

/-- The list used in the other certificates is one of them. -/
theorem standard : Admissible Arche.Lessons.Undecidable.Universal.φ := by
  obtain ⟨a, -, -, -, -, b, c⟩ := Arche.Lessons.Undecidable.Universal.numbering
  exact ⟨a, b, c⟩

variable {ψ : ℕ → ℕ →. ℕ}

/-- The theorem that Step 1 cites, logic.diagonal.recursion-theorem (a), for an arbitrary list with
these properties. (The certificate of that atom treats one list only.) -/
theorem fixed_point (H : Admissible ψ) {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e, ψ (f e) = ψ e := by
  obtain ⟨d, hd, h⟩ := H.build (fun x y => (ψ x x).bind fun z => ψ z y)
    ((H.eval.comp fst fst).bind (H.eval.comp snd (snd.comp fst)).to₂)
  obtain ⟨v, hv⟩ := (H.all _).mp (hf.comp hd).partrec
  refine ⟨d v, funext fun y => ?_⟩
  rw [h, hv]
  simp

/-- Step 1. The function that is changed to the value `c` at finitely many places is computable. -/
theorem spoil_computable {f : ℕ → ℕ} (hf : Computable f) (c : ℕ) (E : Finset ℕ) :
    Computable fun e => if e ∈ E then c else f e := by
  induction E using Finset.induction_on with
  | empty => simpa using hf
  | @insert a s _ ih =>
    refine (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const a))
      (Computable.const c) ih).of_eq fun e => ?_
    by_cases h : e = a <;> simp [h]

/-- Step 1. There are infinitely many constant functions, so one of them is not among finitely many
given functions. -/
theorem exists_other (H : Admissible ψ) (E : Finset ℕ) : ∃ c, ∀ e ∈ E, ψ c ≠ ψ e := by
  have inj : Function.Injective fun (n : ℕ) (_ : ℕ) => Part.some n := by
    intro m n h
    exact Part.some_injective (congrFun h 0)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (Set.infinite_range_of_injective inj).exists_notMem_finite (E.finite_toSet.image ψ)
  obtain ⟨c, hc⟩ := (H.all _).mp (Computable.const n).partrec
  exact ⟨c, fun e he h => hn ⟨e, he, h.symm.trans hc⟩⟩

/-- Step 1, part (a). -/
theorem infinitely_many (H : Admissible ψ) {f : ℕ → ℕ} (hf : Computable f) :
    {e | ψ (f e) = ψ e}.Infinite := by
  intro fin
  -- `e₁, …, e_k` are all solutions; `c` is a program for another function.
  let E := fin.toFinset
  have hE : ∀ e, e ∈ E ↔ ψ (f e) = ψ e := fun e => fin.mem_toFinset
  obtain ⟨c, hc⟩ := exists_other H E
  obtain ⟨e, he⟩ := fixed_point H (spoil_computable hf c E)
  -- The new solution is none of the `e_i`.
  have new : e ∉ E := by
    intro h
    rw [ite_eq_left h] at he
    exact hc e h he
  -- So it is a solution for `f`, and one of the `e_i` after all.
  rw [ite_eq_right new] at he
  exact new ((hE e).mpr he)

/-- logic.self.neighbours.proof. Both parts, for every list `ψ` with the properties of
logic.diagonal.universal. -/
theorem neighbours (ψ : ℕ → ℕ →. ℕ) (H : Admissible ψ) :
    (∀ f : ℕ → ℕ, Computable f → {e | ψ (f e) = ψ e}.Infinite) ∧
    {e | ψ (e + 1) = ψ e}.Infinite :=
  ⟨fun _ hf => infinitely_many H hf, infinitely_many H Computable.succ⟩

/-- The end of the remark: a list in which no two neighbours are equal does not have all these
properties. -/
theorem no_repetition (ψ : ℕ → ℕ →. ℕ) (h : ∀ e, ψ (e + 1) ≠ ψ e) : ¬ Admissible ψ := by
  intro H
  obtain ⟨e, he⟩ := (neighbours ψ H).2.nonempty
  exact h e he

end Arche.Lessons.Next.N8Self.Neighbours
