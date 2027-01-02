import Arche.Lessons.Next.N13Procedures.Exceptions

namespace Arche.Lessons.Next.N13Procedures.OneByOne
open Arche.Lessons.Undecidable.Universal Arche.Lessons.Undecidable.Halting
open Reducible Exceptions

/-- Step 1: the row `n` is everything if `n ∈ K`, and empty otherwise. -/
def fullRow (n : ℕ) : Set ℕ := {_x | K n}

theorem fullRow_dec (n : ℕ) : DecSet (fullRow n) := by
  by_cases h : K n
  · rw [show fullRow n = Set.univ by ext; simp [fullRow, h]]; exact decSet_univ
  · rw [show fullRow n = ∅ by ext; simp [fullRow, h]]; exact decSet_empty

/-- Asking for the pair `(n,0)` would decide `K`. -/
theorem table : ¬ ComputablePred fun p : ℕ × ℕ => p.2 ∈ fullRow p.1 := by
  rintro ⟨d, h⟩
  exact diagonal ⟨fun n => d (n, 0), h.comp (Computable.id.pair (Computable.const 0))⟩

/-- Step 2: the row `n` is `{n}` if `n ∈ K`, and empty otherwise. -/
def pointRow (n : ℕ) : Set ℕ := {x | x = n ∧ K n}

theorem pointRow_dec (n : ℕ) : DecSet (pointRow n) :=
  finite_set ((Set.finite_singleton n).subset fun _ hx => hx.1)

theorem pointRow_union : ⋃ n, pointRow n = {e | K e} := by
  ext e
  simp only [Set.mem_iUnion, pointRow, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h, k⟩ => h ▸ k, fun k => ⟨e, rfl, k⟩⟩

open Classical in
/-- Step 3: the function that is `1` on `K` and `0` outside. -/
noncomputable def ind (e : ℕ) : ℕ := if K e then 1 else 0

/-- The function that agrees with `ind` on `0,…,N` and is `0` afterwards differs from `0` only at
finitely many places. -/
theorem ind_beginning (N : ℕ) : Computable fun e => if e ≤ N then ind e else 0 := by
  classical
  have hd : DecSet {e | e ≤ N ∧ K e} := finite_set ((Set.finite_Iic N).subset fun _ h => h.1)
  refine (ComputablePred.ite (Computable.const 1) (Computable.const 0)
    (c := fun e => e ≤ N ∧ K e) hd).of_eq fun e => ?_
  by_cases h : e ≤ N <;> simp [h, ind]

theorem ind_not_computable : ¬ Computable ind := fun h =>
  diagonal (decSet_iff_indicator (S := {e | K e}) |>.mpr
    ⟨ind, h, fun _ he => ite_eq_left he, fun _ he => ite_eq_right he⟩)

/-- x.logic.procedures.one-by-one.solution. The answer to each of the three questions is no. -/
theorem one_by_one :
    (∃ S : ℕ → Set ℕ, (∀ n, DecSet (S n)) ∧ ¬ ComputablePred fun p : ℕ × ℕ => p.2 ∈ S p.1) ∧
    (∃ S : ℕ → Set ℕ, (∀ n, DecSet (S n)) ∧ ¬ DecSet (⋃ n, S n)) ∧
    (∃ f : ℕ → ℕ, (∀ N, ∃ g : ℕ → ℕ, Computable g ∧ ∀ e ≤ N, g e = f e) ∧ ¬ Computable f) :=
  ⟨⟨fullRow, fullRow_dec, table⟩,
    ⟨pointRow, pointRow_dec, by rw [pointRow_union]; exact diagonal⟩,
    ⟨ind, fun N => ⟨_, ind_beginning N, fun _ he => ite_eq_left he⟩, ind_not_computable⟩⟩

end Arche.Lessons.Next.N13Procedures.OneByOne
