import Mathlib
import Arche.Lessons.CertFour.PermCycles.MergeSplit
import Arche.Lessons.CertFour.PermCycles.Transpositions

namespace Arche.Lessons.CertFour.PermCycles.Minimal

open Equiv Equiv.Perm Shared
open Transpositions (exists_factorisation)
open MergeSplit (cutOrJoinTheCycles)

variable {n : ℕ}

/-- `σ` is a product of `m` transpositions. -/
def ProductOf (σ : Perm (Fin n)) (m : ℕ) : Prop :=
  ∃ L : List (Perm (Fin n)), (∀ τ ∈ L, τ.IsSwap) ∧ L.prod = σ ∧ L.length = m

/-- `σ` is a single cycle through all `n` points. -/
def IsNCycle (σ : Perm (Fin n)) : Prop :=
  ∃ a : ℕ → Fin n, Set.InjOn a (Set.Iio n) ∧ Spells n a σ

theorem numCycles_one : numCycles (1 : Perm (Fin n)) = n := by
  have h := numCycles_add_weight (1 : Perm (Fin n))
  rwa [weight_one, Fintype.card_fin] at h

/-- After `m` steps from the identity, at least `n - m` cycles are left. -/
theorem no_fewer (L : List (Perm (Fin n))) (hL : ∀ τ ∈ L, τ.IsSwap) :
    n ≤ numCycles L.prod + L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [numCycles_one]
  | append_singleton L τ ih =>
    have before := ih fun ρ hρ => hL ρ (List.mem_append_left _ hρ)
    obtain ⟨a, b, ab, rfl⟩ := hL τ (by simp)
    obtain ⟨split, merge, _⟩ := cutOrJoinTheCycles L.prod a b ab
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    by_cases h : L.prod.SameCycle a b
    · have := (split h).1; omega
    · have := (merge h).1; omega

theorem numCycles_eq_one_iff (hn : 1 ≤ n) (σ : Perm (Fin n)) : numCycles σ = 1 ↔ IsNCycle σ := by
  constructor
  · intro h
    let x : Fin n := ⟨0, hn⟩
    have sub : Subsingleton (Quotient (SameCycle.setoid σ)) :=
      (Nat.card_eq_one_iff_unique.mp h).1
    have all (y : Fin n) : σ.SameCycle x y :=
      Quotient.exact (Subsingleton.elim (Quotient.mk (SameCycle.setoid σ) x) (Quotient.mk _ y))
    obtain ⟨t, nd, word, mem⟩ := exists_word σ x
    have whole : σ.cycleOf x = σ := by
      ext y
      rw [(all y).cycleOf_apply]
    set l := x :: t with hl
    have len : l.length = n := by
      rw [← List.toFinset_card_of_nodup nd]
      have : l.toFinset = Finset.univ := by
        ext y
        simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
        exact (mem y).mpr (all y)
      rw [this, Finset.card_univ, Fintype.card_fin]
    let a : ℕ → Fin n := fun i => l.getD i x
    have ha : Set.InjOn a (Set.Iio n) := by
      intro i hi j hj e
      have hi : i < l.length := len.symm ▸ hi
      have hj : j < l.length := len.symm ▸ hj
      simp only [a, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
      exact (nd.getElem_inj_iff).mp e
    have entries : (List.range n).map a = l := by
      apply List.ext_getElem (by simp [len])
      intro i h1 h2
      simp [a, h2]
    refine ⟨a, ha, ?_⟩
    have := spells_formPerm ha
    rwa [entries, word, whole] at this
  · rintro ⟨a, ha, sp⟩
    have e := sp.unique (spells_formPerm ha)
    have w : weight σ = n - 1 := by
      rw [e, weight_formPerm (nodup_word ha)]
      simp
    have := numCycles_add_weight σ
    rw [w, Fintype.card_fin] at this
    omega

/-- Source: grp.permutations.minimal-transposition-length.proof-count-cycles-step-by-step. -/
theorem countCyclesStepByStep (hn : 1 ≤ n) :
    (∀ σ : Perm (Fin n), numCycles σ ≤ n ∧ IsLeast {m | ProductOf σ m} (n - numCycles σ)) ∧
    ProductOf (1 : Perm (Fin n)) 0 ∧
    (∀ (σ : Perm (Fin n)) (m : ℕ), IsLeast {m | ProductOf σ m} m → m ≤ n - 1) ∧
    ∀ σ : Perm (Fin n), IsLeast {m | ProductOf σ m} (n - 1) ↔ IsNCycle σ := by
  have least (σ : Perm (Fin n)) :
      numCycles σ ≤ n ∧ IsLeast {m | ProductOf σ m} (n - numCycles σ) := by
    have total := numCycles_add_weight σ
    rw [Fintype.card_fin] at total
    refine ⟨by omega, ?_, ?_⟩
    · obtain ⟨L, sw, pr, len⟩ := exists_factorisation σ
      exact ⟨L, sw, pr, by omega⟩
    · rintro m ⟨L, sw, rfl, rfl⟩
      have := no_fewer L sw
      omega
  have pos (σ : Perm (Fin n)) : 1 ≤ numCycles σ := by
    have : Nonempty (Quotient (SameCycle.setoid σ)) := ⟨Quotient.mk _ ⟨0, hn⟩⟩
    exact Nat.card_pos
  refine ⟨least, ⟨[], by simp, rfl, rfl⟩, fun σ m hm => ?_, fun σ => ?_⟩
  · have := (hm.unique (least σ).2)
    have := pos σ
    omega
  · rw [← numCycles_eq_one_iff hn]
    have := pos σ
    have := (least σ).1
    constructor
    · intro h
      have := h.unique (least σ).2
      omega
    · intro h
      have := (least σ).2
      rwa [h] at this

end Arche.Lessons.CertFour.PermCycles.Minimal
