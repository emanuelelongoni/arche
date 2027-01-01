import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Decision

open Filter Topology Set

def residue (m : ℕ) (r : Fin m) : Set ℕ+ := {n | n.val % m = r.val}

lemma unique (U : Ultrafilter ℕ+) (m : ℕ) (hm : 0 < m) :
    ∃! r : Fin m, residue m r ∈ U := by
  have full : (⋃ r : Fin m, residue m r) ∈ U := by
    refine mem_of_superset (univ_mem (f := (U : Filter ℕ+))) ?_
    intro n _
    exact mem_iUnion.mpr ⟨⟨n.val % m, Nat.mod_lt _ hm⟩, rfl⟩
  obtain ⟨r, _, hr⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := U) (s := residue m) finite_univ).mp (by simpa using full)
  refine ⟨r, hr, fun s hs => ?_⟩
  obtain ⟨n, hn, hn'⟩ := Filter.nonempty_of_mem
    (inter_mem (f := (U : Filter ℕ+)) hr hs)
  exact Fin.ext ((show n.val % m = s.val from hn').symm.trans hn)

variable {A : Type*}

lemma periodic (x : ℕ+ → A) (h : ∀ n : ℕ+, x (n + 6) = x n)
    (n : ℕ+) : x n = x ⟨(n.val - 1) % 6 + 1, by omega⟩ := by
  induction n using WellFounded.induction (measure (fun k : ℕ+ => k.val)).wf with
  | h n ih =>
    by_cases small : n.val ≤ 6
    · congr 1
      apply Subtype.ext
      change n.val = (n.val - 1) % 6 + 1
      rw [Nat.mod_eq_of_lt (by omega)]
      exact (Nat.sub_add_cancel n.property).symm
    let k : ℕ+ := ⟨n.val - 6, by omega⟩
    have eq : k + 6 = n := by
      apply Subtype.ext
      change n.val - 6 + 6 = n.val
      omega
    have prev := ih k (show n.val - 6 < n.val by omega)
    have step := h k
    rw [eq] at step
    refine step.trans (prev.trans ?_)
    congr 1
    apply Subtype.ext
    change (n.val - 6 - 1) % 6 + 1 = (n.val - 1) % 6 + 1
    have shift : n.val - 1 = n.val - 6 - 1 + 6 := by omega
    conv => rhs; rw [shift, Nat.add_mod_right]

lemma along [TopologicalSpace A] (U : Ultrafilter ℕ+) (x : ℕ+ → A) (c : A)
    (h : ∃ S ∈ U, ∀ n ∈ S, x n = c) : Tendsto x (U : Filter ℕ+) (𝓝 c) := by
  obtain ⟨S,hS,h⟩ := h
  exact tendsto_const_nhds.congr' (eventually_of_mem hS fun n hn => (h n hn).symm)

lemma same (x : ℕ+ → A) (h : ∀ n : ℕ+, x (n + 6) = x n)
    (n j : ℕ+) (e : n.val % 6 = j.val % 6) : x n = x j := by
  rw [periodic x h n, periodic x h j]
  congr 1
  apply Subtype.ext
  change (n.val - 1) % 6 + 1 = (j.val - 1) % 6 + 1
  have shift (a : ℕ) (ha : 0 < a) : (a-1)%6 = (a%6 + 5)%6 := by
    rw [Nat.mod_add_mod, show a + 5 = a - 1 + 6 by omega, Nat.add_mod_right]
  exact congrArg Nat.succ ((shift n.val n.property).trans ((congrArg (fun r : ℕ => (r+5)%6) e).trans (shift j.val j.property).symm))

end Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Decision
