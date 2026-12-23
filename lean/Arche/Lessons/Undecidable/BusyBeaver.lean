import Mathlib
import Arche.Lessons.Undecidable.Recursion

namespace Arche.Lessons.Undecidable.BusyBeaver

open Universal

noncomputable def output (e : ℕ) : ℕ := by
  classical
  exact if h : (φ e 0).Dom then (φ e 0).get h else 0

noncomputable def B (n : ℕ) := (Finset.range (n+1)).sup output

lemma beats (f : ℕ → ℕ) (hf : Computable f) : ∃ e, f e < B e := by
  obtain ⟨e,he⟩ := Recursion.self (g := fun e _ => Part.some (f e + 1))
    (Computable.succ.comp (hf.comp Computable.fst)).partrec
  have eq : output e = f e + 1 := by simp [output,he]
  refine ⟨e, Nat.succ_le_iff.mp ?_⟩
  rw [Nat.succ_eq_add_one, ← eq]
  exact Finset.le_sup (f := output) (Finset.mem_range.mpr (Nat.lt_succ_self e))

/-- logic.diagonal.busy-beaver.proof. Cap finitely many exceptions by their maximum. -/
theorem certificate :
    (∀ f : ℕ → ℕ, Computable f → Set.Infinite {n | f n < B n}) ∧ ¬ Computable B := by
  have many (f : ℕ → ℕ) (hf : Computable f) : Set.Infinite {n | f n < B n} := by
    intro fin
    let c := fin.toFinset.sup B
    obtain ⟨n,hn⟩ := beats (fun n => max (f n) c)
      (Primrec.nat_max.to_comp.comp hf (Computable.const c))
    have mem : n ∈ fin.toFinset := fin.mem_toFinset.mpr ((max_lt_iff.mp hn).1)
    exact (max_lt_iff.mp hn).2.not_ge (Finset.le_sup (f := B) mem)
  exact ⟨many,fun h => by obtain ⟨n,hn⟩ := beats B h; exact lt_irrefl _ hn⟩
end Arche.Lessons.Undecidable.BusyBeaver
