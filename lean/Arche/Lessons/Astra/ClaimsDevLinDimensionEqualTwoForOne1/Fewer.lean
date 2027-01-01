import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionEqualTwoForOne1.Fewer
open Polynomial Lagrange

def solutions {k : ℕ} (y : Fin k → ℚ) : Set ℚ[X] :=
  {p | p.natDegree ≤ 4 ∧ ∀ i : Fin k, p.eval (i.val : ℚ) = y i}

noncomputable def factor (k : ℕ) : ℚ[X] := ∏ i : Fin k, (X - C (i.val : ℚ))

theorem many (k : ℕ) (_hk : 1 ≤ k) (hu : k ≤ 4) (y : Fin k → ℚ) :
    (solutions y).Infinite ∧ ∀ p ∈ solutions y, ∀ c : ℚ, c ≠ 0 →
      p + C c * factor k ∈ solutions y ∧ p + C c * factor k ≠ p := by
  let v : Fin k → ℚ := fun i => i.val
  have hv : Set.InjOn v (Finset.univ : Finset (Fin k)) :=
    fun _ _ _ _ h => Fin.ext (Nat.cast_injective h)
  have hfac : factor k = nodal Finset.univ v := rfl
  have hdeg : (factor k).natDegree ≤ 4 := by
    rw [hfac,natDegree_nodal, Finset.card_univ, Fintype.card_fin]
    exact hu
  have hn : factor k ≠ 0 := hfac.symm ▸ nodal_ne_zero
  have shift (p : ℚ[X]) (hp : p ∈ solutions y) (c : ℚ) :
      p + C c * factor k ∈ solutions y := by
    refine ⟨natDegree_add_le _ _ |>.trans
      (max_le hp.1 ((natDegree_C_mul_le _ _).trans hdeg)), fun i => ?_⟩
    rw [eval_add, hp.2, eval_mul, hfac]
    rw [show eval (i.val : ℚ) (nodal Finset.univ v) = 0 from
      eval_nodal_at_node (v := v) (Finset.mem_univ i), mul_zero, add_zero]
  constructor
  · let p := interpolate Finset.univ v y
    have hp : p ∈ solutions y := by
      refine ⟨natDegree_le_of_degree_le ?_, fun i =>
        eval_interpolate_at_node y hv (Finset.mem_univ i)⟩
      have hh := degree_interpolate_lt (r := y) hv
      rw [Finset.card_univ, Fintype.card_fin] at hh
      exact hh.le.trans (by exact_mod_cast hu)
    have hi : Function.Injective (fun c : ℚ => p + C c * factor k) := by
      intro c d he
      exact C_injective (mul_right_cancel₀ hn (add_left_cancel he))
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨c,rfl⟩
    exact shift p hp c
  · intro p hp c hc
    exact ⟨shift p hp c, by simpa using mul_ne_zero (C_ne_zero.mpr hc) hn⟩

private lemma first_five (p q : Polynomial ℚ) (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4)
    (e : ∀ i : Fin 5, p.eval (i.val : ℚ) = q.eval (i.val : ℚ)) : p = q :=
  eq_of_natDegree_lt_card_of_eval_eq p q (f := fun i : Fin 5 => (i.val : ℚ))
    (fun _ _ h => Fin.ext (Nat.cast_injective h)) e (by rw [Fintype.card_fin]; omega)

theorem six :
    (∀ y : Fin 6 → ℚ, ∀ p q : Polynomial ℚ,
      (p.natDegree ≤ 4 ∧ ∀ i : Fin 6, p.eval (i.val : ℚ) = y i) →
      (q.natDegree ≤ 4 ∧ ∀ i : Fin 6, q.eval (i.val : ℚ) = y i) → p = q) ∧
    (∃ y : Fin 6 → ℚ, ¬ ∃ p : Polynomial ℚ,
      p.natDegree ≤ 4 ∧ ∀ i : Fin 6, p.eval (i.val : ℚ) = y i) := by
  constructor
  · rintro y p q ⟨hp,ep⟩ ⟨hq,eq⟩
    exact first_five p q hp hq fun i => (ep i.castSucc).trans (eq i.castSucc).symm
  · refine ⟨fun i => if i.val = 5 then 1 else 0, ?_⟩
    rintro ⟨p,hp,ep⟩
    have e : p = 0 := by
      apply first_five p 0 hp (by simp)
      intro i
      simpa [i.isLt.ne] using ep i.castSucc
    simpa [e] using ep 5


theorem certificate :
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ y : Fin k → ℚ,
      (solutions y).Infinite ∧ ∀ p ∈ solutions y, ∀ c : ℚ, c ≠ 0 →
      p + C c * factor k ∈ solutions y ∧ p + C c * factor k ≠ p) ∧
    (∀ y : Fin 6 → ℚ, (solutions y).Subsingleton) ∧
    (∃ y : Fin 6 → ℚ, ¬ ∃ p, p ∈ solutions y) :=
  ⟨many, fun y _ hp _ hq => six.1 y _ _ hp hq, six.2⟩

end Arche.Lessons.Astra.ClaimsDevLinDimensionEqualTwoForOne1.Fewer
