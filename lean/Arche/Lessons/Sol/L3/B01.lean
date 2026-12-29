import Mathlib

/-!
Certificates for the solutions of Exercises 5 to 12 on group actions.
-/

namespace Arche.Lessons.Sol.L3.B01

open Equiv MulAction

universe u v w

/-- `x.grp.actions.actions.05.solution`. -/
theorem sol05 :
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [FaithfulSMul G X] (H : Subgroup G),
        FaithfulSMul H X) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X], Nat.card G = 7 → Nat.card X = 5 →
        ∀ (g : G) (x : X), g • x = x) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 8 ∧
        ∀ (X : Type v) [MulAction G X], Nat.card X = 4 → ¬ FaithfulSMul G X) ∧
    (∀ σ : Perm (Fin 4), orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4) ∧
    (8 ∣ Nat.factorial 4) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro G X _ _ _ H
    exact ⟨fun {a b} h => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := X) h)⟩
  · intro G X _ _ hG hX g x
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rcases (toPermHom G X).ker.eq_bot_or_eq_top_of_prime_card (hp := ⟨hG ▸ Fact.out⟩) with h | h
    · have hinj : Function.Injective (toPermHom G X) := (MonoidHom.ker_eq_bot_iff _).1 h
      have := Subgroup.card_dvd_of_injective _ hinj
      rw [hG, Nat.card_perm, hX] at this
      exact absurd this (by decide)
    · have hg : g ∈ (toPermHom G X).ker := h ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      have := congrArg (fun p : Perm X => p x) hg
      simpa using this
  · refine ⟨Multiplicative (ZMod 8), inferInstance, by simp, ?_⟩
    intro X _ hX hf
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have e : X ≃ Fin 4 := Finite.equivFinOfCardEq hX
    have key : ∀ σ : Perm (Fin 4), σ ^ 12 = 1 := by
      set_option maxRecDepth 20000 in decide
    let φ : Multiplicative (ZMod 8) →* Perm (Fin 4) :=
      (e.permCongrHom.toMonoidHom).comp (toPermHom _ X)
    have hφ : Function.Injective φ :=
      e.permCongrHom.injective.comp (MulAction.toPerm_injective (α := Multiplicative (ZMod 8)) (β := X))
    have h1 : φ ((Multiplicative.ofAdd (1 : ZMod 8)) ^ 12) = φ 1 := by
      rw [map_pow, key, map_one]
    have h2 := hφ h1
    exact absurd h2 (by decide)
  · intro σ
    have key : ∀ τ : Perm (Fin 4), τ ^ 2 = 1 ∨ τ ^ 3 = 1 ∨ τ ^ 4 = 1 := by
      set_option maxRecDepth 20000 in decide
    have small : ∀ d : ℕ, d ≤ 4 → orderOf σ ∣ d → 0 < d →
        orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 := by
      intro d hd h hd0
      have := Nat.le_of_dvd hd0 h
      have := orderOf_pos σ
      omega
    rcases key σ with h | h | h
    · exact small 2 (by norm_num) (orderOf_dvd_of_pow_eq_one h) (by norm_num)
    · exact small 3 (by norm_num) (orderOf_dvd_of_pow_eq_one h) (by norm_num)
    · exact small 4 le_rfl (orderOf_dvd_of_pow_eq_one h) (by norm_num)

section six
open MvPolynomial

private def a6 : Perm (Fin 4) := finRotate 4
private def b6 : Perm (Fin 4) := swap 0 2
private noncomputable def f6 : MvPolynomial (Fin 4) ℚ := X 0 * X 2 + X 1 * X 3

private def words : Finset (Perm (Fin 4)) :=
  {1, a6, a6 ^ 2, a6 ^ 3, b6, a6 * b6, a6 ^ 2 * b6, a6 ^ 3 * b6}

private lemma words_le : ∀ σ ∈ words, σ ∈ Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) := by
  have ha : a6 ∈ Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  have hb : b6 ∈ Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  intro σ hσ
  simp only [words, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact ha
  · exact pow_mem ha _
  · exact pow_mem ha _
  · exact hb
  · exact mul_mem ha hb
  · exact mul_mem (pow_mem ha _) hb
  · exact mul_mem (pow_mem ha _) hb

private def stab (P : MvPolynomial (Fin 4) ℚ) : Subgroup (Perm (Fin 4)) where
  carrier := {σ | rename σ P = P}
  one_mem' := by simp
  mul_mem' := by
    intro s t hs ht
    simp only [Set.mem_ofPred_eq, Perm.coe_mul] at *
    rw [← rename_rename, ht, hs]
  inv_mem' := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hs]
    rw [rename_rename]
    have : (⇑s⁻¹ ∘ ⇑s) = id := by funext x; simp
    rw [this, rename_id]
    rfl

private lemma fix_a : rename a6 f6 = f6 := by
  have h0 : a6 0 = 1 := by decide
  have h1 : a6 1 = 2 := by decide
  have h2 : a6 2 = 3 := by decide
  have h3 : a6 3 = 0 := by decide
  simp only [f6, map_add, map_mul, rename_X, h0, h1, h2, h3]
  ring

private lemma fix_b : rename b6 f6 = f6 := by
  have h0 : b6 0 = 2 := by decide
  have h1 : b6 1 = 1 := by decide
  have h2 : b6 2 = 0 := by decide
  have h3 : b6 3 = 3 := by decide
  simp only [f6, map_add, map_mul, rename_X, h0, h1, h2, h3]
  ring

private lemma closure_le_stab (P : MvPolynomial (Fin 4) ℚ) (ha : rename a6 P = P)
    (hb : rename b6 P = P) : Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) ≤ stab P := by
  rw [Subgroup.closure_le]
  intro σ hσ
  rcases hσ with rfl | rfl
  · exact ha
  · exact hb

private lemma mem_words_of_fix (σ : Perm (Fin 4)) (h : rename σ f6 = f6) : σ ∈ words := by
  let w : Fin 4 → ℕ := fun i => if i = 0 ∨ i = 2 then 1 else 0
  have key : ∀ τ : Perm (Fin 4), w (τ 0) * w (τ 2) + w (τ 1) * w (τ 3) = 1 → τ ∈ words := by
    decide
  apply key
  have := congrArg (MvPolynomial.eval (fun i => (w i : ℚ))) h
  have e0 : w 0 = 1 := by decide
  have e1 : w 1 = 0 := by decide
  have e2 : w 2 = 1 := by decide
  have e3 : w 3 = 0 := by decide
  simp only [f6, map_add, map_mul, rename_X, eval_X, e0, e1, e2, e3] at this
  norm_num at this
  exact_mod_cast this

private lemma closure_card :
    Nat.card (Subgroup.closure ({a6, b6} : Set (Perm (Fin 4)))) = 8 := by
  have h : (Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) = words := by
    apply Set.Subset.antisymm
    · intro σ hσ
      exact mem_words_of_fix σ (closure_le_stab f6 fix_a fix_b hσ)
    · intro σ hσ
      exact words_le σ hσ
  change Nat.card ((Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) : Set (Perm (Fin 4)))) = 8
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- `x.grp.actions.actions.06.solution`. Variables `x₁,…,x₄` are `X 0,…,X 3`. -/
theorem sol06 :
    let a : Perm (Fin 4) := finRotate 4
    let b : Perm (Fin 4) := swap 0 2
    let f : MvPolynomial (Fin 4) ℚ := X 0 * X 2 + X 1 * X 3
    rename a f = f ∧ rename b f = f ∧ rename (swap (0 : Fin 4) 1) f ≠ f ∧
    (∀ σ : Perm (Fin 4), rename σ f = f ↔ σ ∈ Subgroup.closure ({a, b} : Set (Perm (Fin 4)))) ∧
    Nat.card (Subgroup.closure ({a, b} : Set (Perm (Fin 4)))) = 8 ∧
    (∀ P : MvPolynomial (Fin 4) ℚ, rename a P = P → rename b P = P →
      (∃ τ : Perm (Fin 4), rename τ P ≠ P) →
      ∀ σ : Perm (Fin 4), rename σ P = P ↔ σ ∈ Subgroup.closure ({a, b} : Set (Perm (Fin 4)))) := by
  intro a b f
  refine ⟨fix_a, fix_b, ?_, ?_, closure_card, ?_⟩
  · intro h
    exact absurd (mem_words_of_fix _ h) (by decide)
  · intro σ
    exact ⟨fun h => words_le σ (mem_words_of_fix σ h),
      fun h => closure_le_stab f6 fix_a fix_b h⟩
  · intro P ha hb ⟨τ, hτ⟩ σ
    have hle := closure_le_stab P ha hb
    have h8 : 8 ∣ Nat.card (stab P) := closure_card ▸ Subgroup.card_dvd_of_le hle
    have h24 : Nat.card (stab P) ∣ 24 := by
      have := Subgroup.card_subgroup_dvd_card (stab P)
      rwa [Nat.card_perm, Nat.card_fin] at this
    have hne : Nat.card (stab P) ≠ 24 := by
      intro h
      have htop : stab P = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h, Nat.card_perm, Nat.card_fin]; rfl)
      exact hτ (show τ ∈ stab P from htop ▸ Subgroup.mem_top τ)
    have hcard : Nat.card (stab P) = 8 := by
      obtain ⟨k, hk⟩ := h8
      have := Nat.le_of_dvd (by norm_num) h24
      have : k ≤ 3 := by omega
      interval_cases k <;> rw [hk] at h24 hne <;> omega
    have heq : Subgroup.closure ({a6, b6} : Set (Perm (Fin 4))) = stab P :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, closure_card])
    change σ ∈ stab P ↔ σ ∈ Subgroup.closure ({a6, b6} : Set (Perm (Fin 4)))
    rw [heq]

/-- `x.grp.actions.actions.07.solution`. Variables `x₁,…,x₄` are `X 0,…,X 3`. -/
theorem sol07 :
    let f : MvPolynomial (Fin 4) ℚ := X 0 + X 1 - X 2 - X 3
    (∀ σ : Perm (Fin 4), rename σ f = f ↔
      σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 2 3 ∨ σ = swap 0 1 * swap 2 3) ∧
    rename (swap (0 : Fin 4) 2 * swap (1 : Fin 4) 3) f = -f ∧
    (∀ (K : Type u) [CommRing K], (2 : K) = 0 → ∀ σ : Perm (Fin 4),
      rename σ (X 0 + X 1 - X 2 - X 3 : MvPolynomial (Fin 4) K) = X 0 + X 1 - X 2 - X 3) := by
  intro f
  refine ⟨fun σ => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · let w : Fin 4 → ℤ := fun i => if i = 0 ∨ i = 1 then 1 else 0
    have key : ∀ τ : Perm (Fin 4), w (τ 0) + w (τ 1) - w (τ 2) - w (τ 3) = 2 →
        τ = 1 ∨ τ = swap 0 1 ∨ τ = swap 2 3 ∨ τ = swap 0 1 * swap 2 3 := by decide
    apply key
    have := congrArg (MvPolynomial.eval (fun i => (w i : ℚ))) h
    have e0 : w 0 = 1 := by decide
    have e1 : w 1 = 1 := by decide
    have e2 : w 2 = 0 := by decide
    have e3 : w 3 = 0 := by decide
    simp only [f, map_add, map_sub, rename_X, eval_X, e0, e1, e2, e3] at this
    norm_num at this
    exact_mod_cast this
  · have key : ∀ τ : Perm (Fin 4),
        (τ = 1 ∨ τ = swap 0 1 ∨ τ = swap 2 3 ∨ τ = swap 0 1 * swap 2 3) →
        (τ 0 = 0 ∧ τ 1 = 1 ∨ τ 0 = 1 ∧ τ 1 = 0) ∧ (τ 2 = 2 ∧ τ 3 = 3 ∨ τ 2 = 3 ∧ τ 3 = 2) := by
      decide
    obtain ⟨h1 | h1, h2 | h2⟩ := key σ h <;>
      simp only [f, map_add, map_sub, rename_X, h1.1, h1.2, h2.1, h2.2] <;> ring
  · have h0 : (swap (0 : Fin 4) 2 * swap (1 : Fin 4) 3) 0 = 2 := by decide
    have h1 : (swap (0 : Fin 4) 2 * swap (1 : Fin 4) 3) 1 = 3 := by decide
    have h2 : (swap (0 : Fin 4) 2 * swap (1 : Fin 4) 3) 2 = 0 := by decide
    have h3 : (swap (0 : Fin 4) 2 * swap (1 : Fin 4) 3) 3 = 1 := by decide
    simp only [f, map_add, map_sub, rename_X, h0, h1, h2, h3]
    ring
  · intro K _ h2 σ
    have hneg : ∀ p : MvPolynomial (Fin 4) K, -p = p := by
      intro p
      have : (2 : MvPolynomial (Fin 4) K) = 0 := by
        rw [← map_ofNat (C : K →+* MvPolynomial (Fin 4) K) 2, h2, map_zero]
      linear_combination -p * this
    have hsum : (X 0 + X 1 - X 2 - X 3 : MvPolynomial (Fin 4) K) = ∑ i : Fin 4, X i := by
      simp only [Fin.sum_univ_four, sub_eq_add_neg, hneg]
    rw [hsum, map_sum]
    simp only [rename_X]
    exact Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin 4) K))

end six

section eight

private lemma dvd_fact {G : Type} [Group G] {n : ℕ} (φ : G →* Perm (Fin n))
    (h : Function.Injective φ) : Nat.card G ∣ n.factorial := by
  have := Subgroup.card_dvd_of_injective φ h
  rwa [Nat.card_perm, Nat.card_fin] at this

private def c6 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 3 4

private def phi6 : Multiplicative (ZMod 6) →* Perm (Fin 5) :=
  MonoidHom.mk' (fun x => c6 ^ (Multiplicative.toAdd x : ZMod 6).val) (by decide)

private def phiV : Multiplicative (ZMod 2 × ZMod 2) →* Perm (Fin 4) :=
  MonoidHom.mk' (fun x => swap 0 1 ^ (Multiplicative.toAdd x).1.val *
    swap 2 3 ^ (Multiplicative.toAdd x).2.val) (by decide)

private def dfun : DihedralGroup 4 → Perm (Fin 4)
  | .r a => Equiv.subRight (a : ZMod 4)
  | .sr a => Equiv.subLeft (a : ZMod 4)

private def phiD : DihedralGroup 4 →* Perm (Fin 4) :=
  MonoidHom.mk' dfun (by decide +kernel)

/-- `x.grp.actions.actions.08.solution`. A faithful action on `n` points is written as an
injective homomorphism into `Perm (Fin n)`. -/
theorem sol08 :
    IsLeast {n | ∃ φ : Multiplicative (ZMod 6) →* Perm (Fin n), Function.Injective φ} 5 ∧
    IsLeast {n | ∃ φ : Multiplicative (ZMod 2 × ZMod 2) →* Perm (Fin n), Function.Injective φ} 4 ∧
    IsLeast {n | ∃ φ : DihedralGroup 4 →* Perm (Fin n), Function.Injective φ} 4 ∧
    IsLeast {n | ∃ φ : QuaternionGroup 2 →* Perm (Fin n), Function.Injective φ} 8 ∧
    (8 ∣ Nat.factorial 4 ∧ 8 ∣ Nat.factorial 5 ∧ 8 ∣ Nat.factorial 6 ∧ 8 ∣ Nat.factorial 7) := by
  refine ⟨⟨⟨phi6, ?_⟩, ?_⟩, ⟨⟨phiV, ?_⟩, ?_⟩, ⟨⟨phiD, ?_⟩, ?_⟩, ⟨?_, ?_⟩, by decide⟩
  · exact (by decide : Function.Injective (fun x : Multiplicative (ZMod 6) =>
      c6 ^ (Multiplicative.toAdd x : ZMod 6).val))
  · rintro n ⟨φ, hφ⟩
    by_contra hn
    have key : ∀ σ : Perm (Fin n), σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by
      have : n ≤ 4 := by omega
      interval_cases n <;> decide
    set c : Multiplicative (ZMod 6) := Multiplicative.ofAdd 1 with hc
    have no : ∀ k : ℕ, c ^ k ≠ 1 → φ c ^ k ≠ 1 := by
      intro k hk h
      rw [← map_pow, ← map_one φ] at h
      exact hk (hφ h)
    rcases key (φ c) with h | h | h
    · exact no 2 (by rw [hc]; decide) h
    · exact no 3 (by rw [hc]; decide) h
    · exact no 4 (by rw [hc]; decide) h
  · exact (by decide : Function.Injective (fun x : Multiplicative (ZMod 2 × ZMod 2) =>
      (swap (0 : Fin 4) 1 ^ (Multiplicative.toAdd x).1.val *
        swap 2 3 ^ (Multiplicative.toAdd x).2.val)))
  · rintro n ⟨φ, hφ⟩
    by_contra hn
    have h := dvd_fact φ hφ
    have hc : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [hc] at h
    have : n ≤ 3 := by omega
    interval_cases n <;> exact absurd h (by decide)
  · exact (by decide +kernel : Function.Injective dfun)
  · rintro n ⟨φ, hφ⟩
    by_contra hn
    have h := dvd_fact φ hφ
    rw [DihedralGroup.nat_card] at h
    have : n ≤ 3 := by omega
    interval_cases n <;> exact absurd h (by decide)
  · have e : QuaternionGroup 2 ≃ Fin 8 := Fintype.equivFinOfCardEq (by rw [QuaternionGroup.card])
    refine ⟨e.permCongrHom.toMonoidHom.comp (toPermHom (QuaternionGroup 2) (QuaternionGroup 2)), ?_⟩
    exact e.permCongrHom.injective.comp
      (MulAction.toPerm_injective (α := QuaternionGroup 2) (β := QuaternionGroup 2))
  · rintro n ⟨φ, hφ⟩
    have pw : ∀ g : QuaternionGroup 2, g ≠ 1 → g = QuaternionGroup.a 2 ∨
        g * g = QuaternionGroup.a 2 := by decide
    have hz : φ (QuaternionGroup.a 2) ≠ 1 := by
      intro h
      rw [← map_one φ] at h
      exact absurd (hφ h) (by decide)
    obtain ⟨x, hx⟩ : ∃ x, φ (QuaternionGroup.a 2) x ≠ x := by
      by_contra h
      push Not at h
      exact hz (Equiv.ext h)
    have stab : ∀ g : QuaternionGroup 2, φ g x = x → g = 1 := by
      intro g hg
      by_contra h1
      rcases pw g h1 with rfl | h2
      · exact hx hg
      · apply hx
        rw [← h2, map_mul, Perm.mul_apply, hg, hg]
    have inj : Function.Injective (fun g : QuaternionGroup 2 => φ g x) := by
      intro g h hgh
      have : h⁻¹ * g = 1 := stab _ (by
        have hgh' : φ g x = φ h x := hgh
        rw [map_mul, Perm.mul_apply, hgh', ← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl)
      exact (inv_mul_eq_one.1 this).symm
    have := Fintype.card_le_of_injective _ inj
    rwa [QuaternionGroup.card, Fintype.card_fin] at this

end eight

section nine

private def P9 : Fin 3 → Finset (Finset (Fin 4)) :=
  ![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]

private def carry (σ : Perm (Fin 4)) (p : Finset (Finset (Fin 4))) : Finset (Finset (Fin 4)) :=
  p.image (fun s => s.image σ)

private def idx (σ : Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  if carry σ (P9 i) = P9 0 then 0 else if carry σ (P9 i) = P9 1 then 1 else 2

set_option maxRecDepth 20000 in
private lemma idx_spec : ∀ (σ : Perm (Fin 4)) (i : Fin 3), P9 (idx σ i) = carry σ (P9 i) := by
  decide +kernel

private lemma P9_inj : Function.Injective P9 := by
  unfold Function.Injective; decide

private lemma carry_mul (s t : Perm (Fin 4)) (p : Finset (Finset (Fin 4))) :
    carry (s * t) p = carry s (carry t p) := by
  simp only [carry, Finset.image_image]
  congr 1
  funext q
  simp [Function.comp, Finset.image_image, Perm.coe_mul]

private lemma carry_one (p : Finset (Finset (Fin 4))) : carry 1 p = p := by
  simp [carry]

private lemma idx_mul (s t : Perm (Fin 4)) (i : Fin 3) : idx (s * t) i = idx s (idx t i) := by
  apply P9_inj
  rw [idx_spec, idx_spec, idx_spec, carry_mul]

private lemma idx_one (i : Fin 3) : idx 1 i = i := by
  apply P9_inj
  rw [idx_spec, carry_one]

private def phi9 : Perm (Fin 4) →* Perm (Fin 3) where
  toFun σ := ⟨idx σ, idx σ⁻¹,
    fun i => by rw [← idx_mul, inv_mul_cancel, idx_one],
    fun i => by rw [← idx_mul, mul_inv_cancel, idx_one]⟩
  map_one' := Equiv.ext idx_one
  map_mul' s t := Equiv.ext (idx_mul s t)

/-- `x.grp.actions.actions.09.solution`. The elements `1,2,3,4` are `0,1,2,3` and `P₁,P₂,P₃`
are the values at `0,1,2`. -/
theorem sol09 :
    let P : Fin 3 → Finset (Finset (Fin 4)) :=
      ![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]
    ∃ φ : Perm (Fin 4) →* Perm (Fin 3),
      (∀ (σ : Perm (Fin 4)) (i : Fin 3), P (φ σ i) = (P i).image (fun s => s.image σ)) ∧
      (∀ σ : Perm (Fin 4), σ ∈ φ.ker ↔
        σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨
          σ = swap 0 3 * swap 1 2) ∧
      Function.Surjective φ ∧
      Nonempty (Perm (Fin 4) ⧸ φ.ker ≃* Perm (Fin 3)) ∧
      φ (swap 0 1) = swap 1 2 ∧
      (φ (swap 0 1 * swap 1 2) 0 = 2 ∧ φ (swap 0 1 * swap 1 2) 2 = 1 ∧
        φ (swap 0 1 * swap 1 2) 1 = 0) := by
  intro P
  have hker : ∀ σ : Perm (Fin 4), (∀ i, idx σ i = i) ↔
      σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
    set_option maxRecDepth 20000 in decide +kernel
  have hsur : Function.Surjective phi9 := by
    have : ∀ τ : Perm (Fin 3), ∃ σ : Perm (Fin 4), ∀ i, idx σ i = τ i := by
      set_option maxRecDepth 20000 in decide +kernel
    intro τ
    obtain ⟨σ, hσ⟩ := this τ
    exact ⟨σ, Equiv.ext hσ⟩
  refine ⟨phi9, idx_spec, ?_, hsur,
    ⟨QuotientGroup.quotientKerEquivOfSurjective phi9 hsur⟩, ?_, ?_⟩
  · intro σ
    rw [MonoidHom.mem_ker, ← hker σ]
    exact ⟨fun h i => by
      have := congrArg (fun p : Perm (Fin 3) => p i) h
      exact this, fun h => Equiv.ext h⟩
  · have : ∀ i, idx (swap 0 1) i = swap (1 : Fin 3) 2 i := by
      set_option maxRecDepth 20000 in decide +kernel
    exact Equiv.ext this
  · change idx (swap 0 1 * swap 1 2) 0 = 2 ∧ idx (swap 0 1 * swap 1 2) 2 = 1 ∧
      idx (swap 0 1 * swap 1 2) 1 = 0
    set_option maxRecDepth 20000 in decide +kernel

end nine

/-- `x.grp.actions.actions.10.solution`. The points `1,2,3` are `0,1,2`. -/
theorem sol10 :
    (∀ (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X] (f : X → Y),
      (fun x => f ((1 : G) • x)) = f) ∧
    (∀ (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X] (f : X → Y) (g h : G),
      (fun x => (fun y => f (h • y)) (g • x)) = fun x => f ((h * g) • x)) ∧
    (∀ (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X],
      (∀ f : X → Y, (fun x => f ((1 : G)⁻¹ • x)) = f) ∧
      ∀ (f : X → Y) (g h : G),
        (fun x => (fun y => f (h⁻¹ • y)) (g⁻¹ • x)) = fun x => f ((g * h)⁻¹ • x)) ∧
    (let f : Fin 3 → Fin 2 := fun x => if x = 0 then 1 else 0
     let g : Perm (Fin 3) := swap 0 1
     let h : Perm (Fin 3) := swap 0 2
     let act : Perm (Fin 3) → (Fin 3 → Fin 2) → (Fin 3 → Fin 2) := fun k φ x => φ (k • x)
     (h * g) 2 = 0 ∧ (g * h) 2 = 1 ∧
      act g (act h f) 2 = 1 ∧ act (g * h) f 2 = 0 ∧ act g (act h f) ≠ act (g * h) f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X Y _ _ f
    funext x
    simp
  · intro G X Y _ _ f g h
    funext x
    simp [mul_smul]
  · intro G X Y _ _
    refine ⟨fun f => ?_, fun f g h => ?_⟩
    · funext x
      simp
    · funext x
      simp [mul_smul]
  · intro f g h act
    have h1 : act g (act h f) 2 = 1 := by decide
    have h2 : act (g * h) f 2 = 0 := by decide
    refine ⟨by decide, by decide, h1, h2, fun e => ?_⟩
    have := congrFun e 2
    rw [h1, h2] at this
    exact absurd this (by decide)

/-- `x.grp.actions.actions.11.solution`. The conclusion of the ordered proof, and the
counterexamples to lines D and H. -/
theorem sol11 :
    (∀ (G : Type u) (X : Type v) [Group G] [Finite G] [IsSimpleGroup G] [MulAction G X]
      [Finite X] (n : ℕ), Nat.card X = n → (∃ (g : G) (x : X), g • x ≠ x) →
      (toPermHom G X).ker = ⊥ ∧ FaithfulSMul G X ∧ Nat.card G ∣ n.factorial) ∧
    (∀ (G : Type u) [Group G], orderOf (1 : G) = 1 ∧ ¬ Nat.Prime (orderOf (1 : G))) ∧
    (IsSimpleGroup (alternatingGroup (Fin 6)) ∧
      ∃ σ : alternatingGroup (Fin 6),
        (σ : Perm (Fin 6)) = swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5 ∧ orderOf σ = 4) ∧
    (∀ x : Fin 3, (toPermHom (Perm (Fin 3)) (Fin 3)).ker ≠ stabilizer (Perm (Fin 3)) x) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro G X _ _ _ _ _ n hn ⟨g, x, hgx⟩
    have hK : (toPermHom G X).ker = ⊥ := by
      rcases (MonoidHom.normal_ker (toPermHom G X)).eq_bot_or_eq_top with h | h
      · exact h
      · have hg : g ∈ (toPermHom G X).ker := h ▸ Subgroup.mem_top g
        rw [MonoidHom.mem_ker] at hg
        have := congrArg (fun p : Perm X => p x) hg
        exact absurd (by simpa using this) hgx
    have hinj : Function.Injective (toPermHom G X) := (MonoidHom.ker_eq_bot_iff _).1 hK
    refine ⟨hK, ⟨fun {a b} h => hinj (Equiv.ext h)⟩, ?_⟩
    have := Subgroup.card_dvd_of_injective _ hinj
    rwa [Nat.card_perm, hn] at this
  · intro G _
    rw [orderOf_one]
    exact ⟨rfl, Nat.not_prime_one⟩
  · exact alternatingGroup.isSimpleGroup (by simp)
  · refine ⟨⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5, ?_⟩, rfl, ?_⟩
    · rw [Perm.mem_alternatingGroup]; decide
    · rw [Subgroup.orderOf_mk]
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  · intro x h
    have : ∀ y : Fin 3, ∃ σ : Perm (Fin 3), σ y = y ∧ σ ≠ 1 := by decide
    obtain ⟨σ, hσ, h1⟩ := this x
    have hm : σ ∈ (toPermHom (Perm (Fin 3)) (Fin 3)).ker := h ▸ (show σ • x = x from hσ)
    rw [MonoidHom.mem_ker] at hm
    exact h1 (Equiv.ext fun y => by
      have := congrArg (fun p : Perm (Fin 3) => p y) hm
      simpa using this)

/-- `x.grp.actions.actions.12.solution`. -/
theorem sol12 (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X] :
    let act : G → (X → Y) → (X → Y) := fun g f x => f (g⁻¹ • x)
    (∀ (g h : G) (f : X → Y) (x : X),
      act g (act h f) x = act h f (g⁻¹ • x) ∧
      act h f (g⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x)) ∧
      h⁻¹ • (g⁻¹ • x) = (h⁻¹ * g⁻¹) • x ∧
      h⁻¹ * g⁻¹ = (g * h)⁻¹ ∧
      f (h⁻¹ • (g⁻¹ • x)) = f ((g * h)⁻¹ • x) ∧
      f ((g * h)⁻¹ • x) = act (g * h) f x) ∧
    (∀ f : X → Y, act 1 f = f) := by
  intro act
  refine ⟨fun g h f x => ⟨rfl, rfl, (mul_smul _ _ _).symm, (mul_inv_rev g h).symm, ?_, rfl⟩, ?_⟩
  · rw [mul_inv_rev, mul_smul]
  · intro f
    funext x
    simp [act]

end Arche.Lessons.Sol.L3.B01
