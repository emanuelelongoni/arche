import Mathlib

namespace Arche.Lessons.CertFour.PermCycles.Involutions

open Equiv Equiv.Perm

/-- The solutions of `σ² = e`. -/
abbrev Sol (α : Type*) := {σ : Perm α // σ ^ 2 = 1}

/-- `t n` counts the `σ ∈ S_n` with `σ² = e`. -/
noncomputable def t (n : ℕ) : ℕ := Nat.card (Sol (Fin n))

theorem card_sol {α : Type*} [Finite α] : Nat.card (Sol α) = t (Nat.card α) := by
  let e := (Finite.equivFin α).permCongrHom
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun σ => ?_)
  change σ ^ 2 = 1 ↔ e σ ^ 2 = 1
  rw [← map_pow, map_eq_one_iff e e.injective]

section Step

variable {α : Type*} [DecidableEq α]

/-- The solutions that fix the last point `none` are the solutions on the other points. -/
theorem fix_iff (τ : Perm α) : (Equiv.Perm.decomposeOption.symm (none, τ)) ^ 2 = 1 ↔ τ ^ 2 = 1 := by
  rw [Equiv.Perm.decomposeOption_symm_apply]
  constructor
  · intro h
    ext x
    have := DFunLike.congr_fun h (some x)
    simpa [pow_two] using this
  · intro h
    ext1 x
    rcases x with _ | x
    · simp [pow_two]
    · have := DFunLike.congr_fun h x
      simpa [pow_two] using this

/-- The solutions that exchange `none` with `j` are the solutions on the remaining points,
extended by fixing `j`. -/
theorem pair_iff (j : α) (τ : Perm α) :
    (Equiv.Perm.decomposeOption.symm (some j, τ)) ^ 2 = 1 ↔ τ ^ 2 = 1 ∧ τ j = j := by
  rw [Equiv.Perm.decomposeOption_symm_apply]
  have val (x : α) : (swap none (some j) * optionCongr τ) (some x) =
      if τ x = j then none else some (τ x) := by
    simp only [Perm.mul_apply, optionCongr_apply, Option.map_some]
    split_ifs with h
    · rw [h, swap_apply_right]
    · exact swap_apply_of_ne_of_ne (by simp) (by simpa using h)
  have val0 : (swap none (some j) * optionCongr τ) none = some j := by simp
  constructor
  · intro h
    have at_ (x : Option α) := DFunLike.congr_fun h x
    have hj : τ j = j := by
      have := at_ none
      rw [pow_two, Perm.mul_apply, val0, val] at this
      by_contra k
      simp [k] at this
    refine ⟨?_, hj⟩
    ext x
    by_cases hx : x = j
    · simp [pow_two, hx, hj]
    · have n1 : τ x ≠ j := fun e => hx (τ.injective (e.trans hj.symm))
      have n2 : τ (τ x) ≠ j := fun e => n1 (τ.injective (e.trans hj.symm))
      have := at_ (some x)
      rw [pow_two, Perm.mul_apply, val, ite_eq_right n1, val, ite_eq_right n2] at this
      simpa [pow_two] using this
  · rintro ⟨h, hj⟩
    ext1 x
    rcases x with _ | x
    · rw [pow_two, Perm.mul_apply, val0, val, ite_eq_left hj]
      rfl
    · by_cases hx : x = j
      · rw [pow_two, Perm.mul_apply, val, hx, ite_eq_left hj, val0]
        rfl
      · have n1 : τ x ≠ j := fun e => hx (τ.injective (e.trans hj.symm))
        have n2 : τ (τ x) ≠ j := fun e => n1 (τ.injective (e.trans hj.symm))
        rw [pow_two, Perm.mul_apply, val, ite_eq_right n1, val, ite_eq_right n2]
        have := DFunLike.congr_fun h x
        rw [pow_two, Perm.mul_apply] at this
        rw [this]
        rfl

/-- A solution fixing `j` is a solution on the points other than `j`. -/
noncomputable def restrict (j : α) : {τ : Perm α // τ ^ 2 = 1 ∧ τ j = j} ≃ Sol {x // x ≠ j} := by
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun x : α => x ≠ j)
  refine Equiv.symm (Equiv.ofBijective (fun σ => ⟨Perm.ofSubtype σ.1, ?_, ?_⟩) ⟨?_, ?_⟩)
  · rw [← map_pow, σ.2, map_one]
  · exact Perm.ofSubtype_apply_of_not_mem _ (by simp)
  · intro σ ρ h
    exact Subtype.ext (Perm.ofSubtype_injective (congrArg Subtype.val h))
  · rintro ⟨τ, h, hj⟩
    obtain ⟨σ, hσ⟩ := e.surjective ⟨τ, fun x hx => by
      obtain rfl : x = j := not_not.mp hx
      exact hj⟩
    have hσ' : Perm.ofSubtype σ = τ := congrArg Subtype.val hσ
    refine ⟨⟨σ, ?_⟩, Subtype.ext hσ'⟩
    apply Perm.ofSubtype_injective
    rw [map_pow, hσ', h, map_one]

/-- Fix the last point, or pair it with one of the others. -/
theorem fix_or_pair [Finite α] :
    Nat.card (Sol (Option α)) =
      Nat.card (Sol α) + Nat.card α * t (Nat.card α - 1) := by
  have : Fintype α := Fintype.ofFinite α
  let e : Sol (Option α) ≃ Sol α ⊕ Σ j : α, {τ : Perm α // τ ^ 2 = 1 ∧ τ j = j} :=
    { toFun := fun σ => match h : Equiv.Perm.decomposeOption σ.1 with
        | (none, τ) => Sum.inl ⟨τ, (fix_iff τ).mp (by rw [← h, Equiv.symm_apply_apply]; exact σ.2)⟩
        | (some j, τ) => Sum.inr ⟨j, τ, (pair_iff j τ).mp (by
            rw [← h, Equiv.symm_apply_apply]; exact σ.2)⟩
      invFun := Sum.elim (fun τ => ⟨_, (fix_iff τ.1).mpr τ.2⟩)
        fun p => ⟨_, (pair_iff p.1 p.2.1).mpr p.2.2⟩
      left_inv := by
        rintro ⟨σ, hσ⟩
        apply Subtype.ext
        obtain ⟨⟨o, τ⟩, rfl⟩ := Equiv.Perm.decomposeOption.symm.surjective σ
        rcases o with _ | j
        · dsimp only
          split
          · next h => simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and] at h; subst h; rfl
          · next h => simp at h
        · dsimp only
          split
          · next h => simp at h
          · next h =>
            simp only [Equiv.apply_symm_apply, Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
      right_inv := by
        rintro (⟨τ, h⟩ | ⟨j, τ, h⟩)
        · dsimp only [Sum.elim_inl]
          split
          · next h => simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and] at h; subst h; rfl
          · next h => simp at h
        · dsimp only [Sum.elim_inr]
          split
          · next h => simp at h
          · next h =>
            simp only [Equiv.apply_symm_apply, Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl }
  have rest (j : α) : Nat.card {τ : Perm α // τ ^ 2 = 1 ∧ τ j = j} = t (Nat.card α - 1) := by
    rw [Nat.card_congr (restrict j), card_sol]
    congr 1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sigma]
  simp only [rest, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

end Step

/-- Source: grp.permutations.involution-recurrence.proof-fix-or-pair-the-last-point. -/
theorem fixOrPairTheLastPoint :
    t 1 = 1 ∧ t 2 = 2 ∧ (∀ n, 3 ≤ n → t n = t (n - 1) + (n - 1) * t (n - 2)) ∧
      ∀ n, 2 ≤ n → Even (t n) := by
  have step (n : ℕ) : t (n + 1) = t n + n * t (n - 1) := by
    have h := fix_or_pair (α := Fin n)
    rw [card_sol, card_sol] at h
    simpa [Nat.card_eq_fintype_card] using h
  have t1 : t 1 = 1 := by
    rw [t, Nat.card_eq_fintype_card]; decide
  have t2 : t 2 = 2 := by
    rw [t, Nat.card_eq_fintype_card]; decide
  have rec' : ∀ n, 3 ≤ n → t n = t (n - 1) + (n - 1) * t (n - 2) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact step m
  have t3 : t 3 = 4 := by rw [rec' 3 le_rfl]; simp [t1, t2]
  refine ⟨t1, t2, rec', ?_⟩
  have both : ∀ n, 2 ≤ n → Even (t n) ∧ Even (t (n + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨by rw [t2]; decide, by rw [t3]; decide⟩
    | succ n hn ih =>
      refine ⟨ih.2, ?_⟩
      rw [rec' (n + 1 + 1) (by omega)]
      exact ih.2.add (ih.1.mul_left _)
  exact fun n hn => (both n hn).1

end Arche.Lessons.CertFour.PermCycles.Involutions
