import Arche.Lessons.Forms.Inertia

namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Possible
open Arche.Lessons.Forms.Inertia Module Finset
noncomputable section

abbrev V := Fin 5 → ℝ

def positiveOn (q : V → ℝ) (k : ℕ) : Prop :=
  ∃ U : Submodule ℝ V, finrank ℝ U = k ∧ ∀ x ∈ U, x ≠ 0 → 0 < q x

def possible (k : ℕ) : Prop :=
  ∃ (q : V → ℝ) (a : Basis (Fin 5) ℝ V) (d : Fin 5 → ℝ),
    (∀ x, q x = ∑ i, d i * (a.repr x i)^2) ∧
    positiveOn q 3 ∧ positiveOn (-q) 1 ∧ (pos d).card = k

private lemma lower {q : V → ℝ} {p k : ℕ} (h : maximum q p) (hk : k ≤ p) :
    positiveOn q k := by
  obtain ⟨U, rfl, hu⟩ := h.1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  let W := Submodule.span ℝ (Set.range v)
  refine ⟨W.map U.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    exact (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  · rintro x ⟨y, _, rfl⟩
    exact hu _ y.property

private lemma witness (d : Fin 5 → ℝ) (hp : 3 ≤ (pos d).card) (hn : 1 ≤ (negs d).card) :
    possible (pos d).card := by
  let a := Pi.basisFun ℝ (Fin 5)
  let q : V → ℝ := fun x => ∑ i, d i * (a.repr x i)^2
  refine ⟨q, a, d, fun _ => rfl, lower (positive a q d (fun _ => rfl)) hp, ?_, rfl⟩
  apply lower (positive a (-q) (-d) (by intro x; simp [q, sum_neg_distrib]))
  rwa [show pos (-d) = negs d by ext; simp [pos, negs]]

theorem what_is_possible (k : ℕ) : possible k ↔ k = 3 ∨ k = 4 := by
  constructor
  · rintro ⟨q, a, d, h, hp, hn, rfl⟩
    have lo : 3 ≤ (pos d).card := (positive a q d h).2 hp
    have hi : 1 ≤ (pos (-d)).card :=
      (positive a (-q) (-d) (by intro x; simp [h, sum_neg_distrib])).2 hn
    rw [show pos (-d) = negs d by ext; simp [pos, negs]] at hi
    have := total d
    omega
  · rintro (rfl | rfl)
    · let d : Fin 5 → ℝ := ![1,1,1,-1,-1]
      have hp : pos d = {0,1,2} := by ext i; fin_cases i <;> norm_num [pos,d]
      have hn : negs d = {3,4} := by ext i; fin_cases i <;> norm_num [negs,d]
      have h := witness d (by rw [hp]; decide) (by rw [hn]; decide)
      rwa [hp, show ({0,1,2} : Finset (Fin 5)).card = 3 by decide] at h
    · let d : Fin 5 → ℝ := ![1,1,1,1,-1]
      have hp : pos d = {0,1,2,3} := by ext i; fin_cases i <;> norm_num [pos,d]
      have hn : negs d = {4} := by ext i; fin_cases i <;> norm_num [negs,d]
      have h := witness d (by rw [hp]; decide) (by rw [hn]; decide)
      rwa [hp, show ({0,1,2,3} : Finset (Fin 5)).card = 4 by decide] at h

end
end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Possible
