import Mathlib

/-!
Worked solutions of the exercises on products of subgroups, the quotient by the centre and
quotient groups. Points `1, 2, …, n` of the text are `0, 1, …, n-1` of `Fin n`.
-/

open scoped Pointwise commutatorElement

namespace Arche.Lessons.Sol.L1.B54

open Equiv DihedralGroup
open Fin.NatCast

lemma zpowers_two {G : Type*} [Group G] (x : G) (h : x * x = 1) :
    (Subgroup.zpowers x : Set G) = {1, x} := by
  have hinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right h
  let L : Subgroup G :=
    { carrier := {1, x}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [hinv] }
  apply Set.Subset.antisymm
  · have : Subgroup.zpowers x ≤ L := Subgroup.zpowers_le.2 (Or.inr rfl)
    exact this
  · rintro a (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- x.grp.cosets.product-of-subgroups.01.solution -/
theorem reflectionProducts :
    ∃ H K₁ K₂ : Subgroup (DihedralGroup 4),
      (H : Set (DihedralGroup 4)) = {1, sr 0} ∧
      (K₁ : Set (DihedralGroup 4)) = {1, sr 2} ∧
      (K₂ : Set (DihedralGroup 4)) = {1, sr 1} ∧
      (H : Set (DihedralGroup 4)) * (K₁ : Set _) = {1, sr 0, sr 2, r 2} ∧
      (K₁ : Set (DihedralGroup 4)) * (H : Set _) = {1, sr 0, sr 2, r 2} ∧
      (∃ L : Subgroup (DihedralGroup 4), (L : Set (DihedralGroup 4)) = (H : Set _) * (K₁ : Set _) ∧
        IsKleinFour L) ∧
      (H : Set (DihedralGroup 4)) * (K₂ : Set _) = {1, sr 0, sr 1, r 1} ∧
      (K₂ : Set (DihedralGroup 4)) * (H : Set _) = {1, sr 0, sr 1, r 3} ∧
      (r 1 : DihedralGroup 4) ∈ (H : Set (DihedralGroup 4)) * (K₂ : Set _) ∧
      (r 1 : DihedralGroup 4) ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K₂ : Set _) ∧
      (¬ ∃ L : Subgroup (DihedralGroup 4), (L : Set (DihedralGroup 4)) = (H : Set _) * (K₂ : Set _)) ∧
      H ⊓ K₁ = ⊥ ∧ H ⊓ K₂ = ⊥ := by
  have h0 := zpowers_two (sr 0 : DihedralGroup 4) (by decide)
  have h2 := zpowers_two (sr 2 : DihedralGroup 4) (by decide)
  have h1 := zpowers_two (sr 1 : DihedralGroup 4) (by decide)
  have e1 : ({1, sr 0} : Set (DihedralGroup 4)) * {1, sr 2} = {1, sr 0, sr 2, r 2} := by
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have e2 : ({1, sr 2} : Set (DihedralGroup 4)) * {1, sr 0} = {1, sr 0, sr 2, r 2} := by
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have e3 : ({1, sr 0} : Set (DihedralGroup 4)) * {1, sr 1} = {1, sr 0, sr 1, r 1} := by
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have e4 : ({1, sr 1} : Set (DihedralGroup 4)) * {1, sr 0} = {1, sr 0, sr 1, r 3} := by
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have n1 : (r 1 : DihedralGroup 4) ^ 2 ∉ ({1, sr 0, sr 1, r 1} : Set (DihedralGroup 4)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have m1 : (r 1 : DihedralGroup 4) ∈ ({1, sr 0, sr 1, r 1} : Set (DihedralGroup 4)) := by
    simp
  have triv : ∀ a b : DihedralGroup 4, a * a = 1 → b * b = 1 → a ≠ b →
      Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
    intro a b ha hb hab
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨x1, x2⟩ := Subgroup.mem_inf.1 hx
    rw [← SetLike.mem_coe, zpowers_two a ha] at x1
    rw [← SetLike.mem_coe, zpowers_two b hb] at x2
    rw [Subgroup.mem_bot]
    rcases x1 with x1 | x1
    · exact x1
    rcases x2 with x2 | x2
    · exact x2
    · exact absurd (x1.symm.trans x2) hab
  refine ⟨_, _, _, h0, h2, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    triv _ _ (by decide) (by decide) (by decide),
    triv _ _ (by decide) (by decide) (by decide)⟩
  · rw [h0, h2, e1]
  · rw [h0, h2, e2]
  · let L : Subgroup (DihedralGroup 4) :=
      { carrier := {1, sr 0, sr 2, r 2}
        mul_mem' := by
          intro a b
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          revert a b; decide
        one_mem' := Or.inl rfl
        inv_mem' := by
          intro a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          revert a; decide }
    have hmem : ∀ x : L, x * x = 1 := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change x ∈ ({1, sr 0, sr 2, r 2} : Set (DihedralGroup 4)) at hx
      change x * x = 1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    have hc : Nat.card L = 4 := by
      change Nat.card ({1, sr 0, sr 2, r 2} : Set (DihedralGroup 4)) = 4
      rw [Nat.card_eq_fintype_card]; rfl
    have : Nontrivial L := by
      have : Finite L := Nat.finite_of_card_ne_zero (by omega)
      exact Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine ⟨L, by rw [h0, h2, e1]; rfl, ⟨hc, (Monoid.exponent_eq_prime_iff Nat.prime_two).2
      fun g hg => orderOf_eq_prime (by rw [pow_two]; exact hmem g) hg⟩⟩
  · rw [h0, h1, e3]
  · rw [h0, h1, e4]
  · rw [h0, h1, e3]; exact m1
  · rw [h0, h1, e3]; exact n1
  · rintro ⟨L, hL⟩
    rw [h0, h1, e3] at hL
    have : (r 1 : DihedralGroup 4) ∈ L := by
      rw [← SetLike.mem_coe, hL]; exact m1
    have := pow_mem this 2
    rw [← SetLike.mem_coe, hL] at this
    exact n1 this

/-- x.grp.cosets.product-of-subgroups.05.solution -/
theorem twoPointStabilisers :
    let H := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4);
    let K := MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4);
    Nat.card H = 6 ∧ Nat.card K = 6 ∧
    (∀ x, x ∈ H ⊓ K ↔ x = 1 ∨ x = swap 1 2) ∧
    Nat.card ((H : Set (Perm (Fin 4))) * K : Set (Perm (Fin 4))) = 18 ∧
    ¬ (∃ L : Subgroup (Perm (Fin 4)), (L : Set (Perm (Fin 4))) = (H : Set _) * (K : Set _)) ∧
    (H : Set (Perm (Fin 4))) * (K : Set _) = {σ | σ 0 ≠ 3} ∧
    (K : Set (Perm (Fin 4))) * (H : Set _) = {σ | σ 3 ≠ 0} ∧
    (∃ τ : Perm (Fin 4), τ 0 = 1 ∧ τ 1 = 3 ∧ τ 3 = 0 ∧ τ 2 = 2 ∧
      τ ∈ (H : Set (Perm (Fin 4))) * (K : Set _) ∧ τ ∉ (K : Set (Perm (Fin 4))) * (H : Set _)) := by
  intro H K
  have memH : ∀ x, x ∈ H ↔ x 3 = 3 := fun x => Iff.rfl
  have memK : ∀ x, x ∈ K ↔ x 0 = 0 := fun x => Iff.rfl
  have hHK : (H : Set (Perm (Fin 4))) * (K : Set _) = {σ | σ 0 ≠ 3} := by
    ext σ
    simp only [Set.mem_mul, SetLike.mem_coe, memH, memK, Set.mem_ofPred_eq]
    revert σ; decide +kernel
  have hKH : (K : Set (Perm (Fin 4))) * (H : Set _) = {σ | σ 3 ≠ 0} := by
    ext σ
    simp only [Set.mem_mul, SetLike.mem_coe, memH, memK, Set.mem_ofPred_eq]
    revert σ; decide +kernel
  have h18 : Nat.card ((H : Set (Perm (Fin 4))) * K : Set (Perm (Fin 4))) = 18 := by
    rw [hHK, Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨?_, ?_, ?_, h18, ?_, hHK, hKH, ?_⟩
  · have : Nat.card H = Nat.card {x : Perm (Fin 4) // x 3 = 3} :=
      Nat.card_congr (Equiv.subtypeEquivRight memH)
    rw [this, Nat.card_eq_fintype_card]; decide +kernel
  · have : Nat.card K = Nat.card {x : Perm (Fin 4) // x 0 = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight memK)
    rw [this, Nat.card_eq_fintype_card]; decide +kernel
  · intro x
    rw [Subgroup.mem_inf, memH, memK]
    revert x; decide +kernel
  · rintro ⟨L, hL⟩
    have h1 : Nat.card L = 18 := by
      rw [← h18]; exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [← hL]; rfl)
    have h2 := Subgroup.card_subgroup_dvd_card L
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h2
    revert h2; decide
  · refine ⟨(swap (0:Fin 4) 1 * swap 1 3 : Perm (Fin 4)), by decide, by decide, by decide, by decide, ?_, ?_⟩
    · rw [hHK]; show (swap (0:Fin 4) 1 * swap 1 3 : Perm (Fin 4)) 0 ≠ 3; decide
    · rw [hKH]; show ¬ (swap (0:Fin 4) 1 * swap 1 3 : Perm (Fin 4)) 3 ≠ 0; decide

/-- x.grp.cosets.product-of-subgroups.08.solution -/
theorem interchangeRepair :
    (∃ H K : Subgroup (Perm (Fin 3)),
      (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧ (K : Set (Perm (Fin 3))) = {1, swap 0 2} ∧
      (H : Set (Perm (Fin 3))) * (K : Set _) = {1, swap 0 1, swap 0 2, (finRotate 3)⁻¹} ∧
      (1 * swap 0 2 : Perm (Fin 3)) * (swap 0 1 * 1) = swap 0 2 * swap 0 1 ∧
      (1 * swap 0 2 : Perm (Fin 3)) * (swap 0 1 * 1) = finRotate 3 ∧
      (1 * swap 0 2 : Perm (Fin 3)) ∈ (H : Set (Perm (Fin 3))) * (K : Set _) ∧
      (swap 0 1 * 1 : Perm (Fin 3)) ∈ (H : Set (Perm (Fin 3))) * (K : Set _) ∧
      (1 * swap 0 2) * (swap 0 1 * 1) ∉ (H : Set (Perm (Fin 3))) * (K : Set _) ∧
      ¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) = (H : Set _) * (K : Set _)) ∧
    (∃ H K : Subgroup (Perm (Fin 3)),
      (K : Set (Perm (Fin 3))) * (H : Set _) ⊆ (H : Set _) * (K : Set _) ∧
      ∃ h ∈ H, ∃ k ∈ K, k * h ≠ h * k) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (K : Set G) * (H : Set _) ⊆ (H : Set G) * (K : Set _) →
        (H : Set G) * (K : Set _) = (K : Set G) * (H : Set _) ∧
        ((H : Set G) * (K : Set _)) * ((H : Set G) * (K : Set _)) = (H : Set G) * (K : Set _) ∧
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set _)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (1 : G) ∈ (H : Set G) * (K : Set _) ∧
      (∀ h k h' k' : G, (h * k) * (h' * k') = h * (k * h') * k') ∧
      (∀ h ∈ H, ∀ h' ∈ H, ∀ k ∈ K, ∀ k' ∈ K,
        h * (h' * k) * k' = (h * h') * (k * k') ∧ (h * h') * (k * k') ∈ (H : Set G) * (K : Set _))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (s : Set G), s.Nonempty →
      (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ L : Subgroup G, (L : Set G) = s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := zpowers_two (swap (0 : Fin 3) 1) (by decide)
    have h2 := zpowers_two (swap (0 : Fin 3) 2) (by decide)
    have e : ({1, swap 0 1} : Set (Perm (Fin 3))) * {1, swap 0 2}
        = {1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} := by
      ext x
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x; decide
    have hn : (1 * swap 0 2) * (swap 0 1 * 1) ∉
        ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Set (Perm (Fin 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    have m1 : (1 * swap 0 2 : Perm (Fin 3)) ∈
        ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Set (Perm (Fin 3))) := by simp
    have m2 : (swap 0 1 * 1 : Perm (Fin 3)) ∈
        ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Set (Perm (Fin 3))) := by simp
    have r : (swap 0 1 * swap 0 2 : Perm (Fin 3)) = (finRotate 3)⁻¹ := by decide
    refine ⟨_, _, h1, h2, ?_, by simp, by decide, ?_, ?_, ?_, ?_⟩
    · rw [h1, h2, e, r]
    · rw [h1, h2, e]; exact m1
    · rw [h1, h2, e]; exact m2
    · rw [h1, h2, e]; exact hn
    · rintro ⟨L, hL⟩
      rw [h1, h2, e] at hL
      have a : (1 * swap 0 2 : Perm (Fin 3)) ∈ L := by
        rw [← SetLike.mem_coe, hL]; exact m1
      have b : (swap 0 1 * 1 : Perm (Fin 3)) ∈ L := by
        rw [← SetLike.mem_coe, hL]; exact m2
      have := mul_mem a b
      rw [← SetLike.mem_coe, hL] at this
      exact hn this
  · refine ⟨alternatingGroup (Fin 3), Subgroup.zpowers (swap 0 1), ?_, ?_⟩
    · intro x hx
      clear hx
      rw [zpowers_two (swap (0 : Fin 3) 1) (by decide)]
      simp only [Set.mem_mul, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x; decide
    · refine ⟨swap 0 1 * swap 0 2, ?_, swap 0 1, Subgroup.mem_zpowers _, by decide⟩
      rw [Equiv.Perm.mem_alternatingGroup]; decide
  · intro G _ H K hsub
    have hrev : (H : Set G) * (K : Set _) ⊆ (K : Set G) * (H : Set _) := by
      intro x hx
      have : x⁻¹ ∈ (K : Set G) * (H : Set _) := by
        obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 hx
        exact Set.mem_mul.2 ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, by simp⟩
      obtain ⟨h, hh, k, hk, e⟩ := Set.mem_mul.1 (hsub this)
      refine Set.mem_mul.2 ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, ?_⟩
      rw [← mul_inv_rev, e, inv_inv]
    have heq : (H : Set G) * (K : Set _) = (K : Set G) * (H : Set _) := Set.Subset.antisymm hrev hsub
    have hsq : ((H : Set G) * (K : Set _)) * ((H : Set G) * (K : Set _)) = (H : Set G) * (K : Set _) := by
      calc ((H : Set G) * (K : Set _)) * ((H : Set G) * (K : Set _))
          = (H : Set G) * ((K : Set G) * (H : Set _)) * (K : Set _) := by simp only [mul_assoc]
        _ = ((H : Set G) * (H : Set _)) * ((K : Set G) * (K : Set _)) := by rw [← heq]; simp only [mul_assoc]
        _ = (H : Set G) * (K : Set _) := by rw [coe_mul_coe, coe_mul_coe]
    refine ⟨heq, hsq, ?_⟩
    refine ⟨{ carrier := (H : Set G) * (K : Set _)
              mul_mem' := fun {a b} ha hb => hsq ▸ Set.mul_mem_mul ha hb
              one_mem' := Set.mem_mul.2 ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩
              inv_mem' := ?_ }, rfl⟩
    intro x hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 hx
    exact hsub (Set.mem_mul.2 ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, by simp⟩)

  · intro G _ H K
    refine ⟨Set.mem_mul.2 ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩, fun h k h' k' => by group,
      fun h hh h' hh' k hk k' hk' => ⟨by group, ?_⟩⟩
    exact Set.mem_mul.2 ⟨_, mul_mem hh hh', _, mul_mem hk hk', rfl⟩
  · intro G _ _ s ⟨a, ha⟩ hmul
    have hpow : ∀ x ∈ s, ∀ n : ℕ, x ^ (n + 1) ∈ s := by
      intro x hx n
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
    have hone : ∀ x ∈ s, (1 : G) ∈ s := by
      intro x hx
      have := hpow x hx (orderOf x - 1)
      rwa [Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one] at this
    refine ⟨{ carrier := s
              mul_mem' := fun ha hb => hmul _ ha _ hb
              one_mem' := hone a ha
              inv_mem' := ?_ }, rfl⟩
    intro x hx
    have h1 : x ^ (orderOf x - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    show x⁻¹ ∈ s
    rw [← h1]
    rcases Nat.eq_zero_or_eq_succ_pred (orderOf x - 1) with e | e
    · rw [e, pow_zero]; exact hone x hx
    · rw [e]; exact hpow x hx _

/-- x.grp.cosets.product-of-subgroups.14.solution -/
theorem cycleAndStabiliser (m : ℕ) :
    let n := m + 2;
    let c : Perm (Fin n) := finRotate n;
    let S := MulAction.stabilizer (Perm (Fin n)) (Fin.last (m + 1));
    let C := Subgroup.zpowers c;
    Nat.card S = (n - 1).factorial ∧
    (∀ k, 1 ≤ k → k ≤ n - 1 → ((c ^ k) (Fin.last (m + 1))).val = k - 1) ∧
    orderOf c = n ∧
    (C : Set (Perm (Fin n))) = {x | ∃ k < n, x = c ^ k} ∧
    Nat.card C = n ∧
    S ⊓ C = ⊥ ∧
    (S : Set (Perm (Fin n))) * (C : Set _) = Set.univ ∧
    (C : Set (Perm (Fin n))) * (S : Set _) = Set.univ ∧
    (∀ σ : Perm (Fin n), ∃! p : Perm (Fin n) × ℕ, p.1 ∈ S ∧ p.2 < n ∧ σ = p.1 * c ^ p.2) ∧
    (∀ σ : Perm (Fin n), ∀ k, σ * (c ^ k)⁻¹ ∈ S ↔
      (c ^ k)⁻¹ (Fin.last (m + 1)) = σ⁻¹ (Fin.last (m + 1))) ∧
    (∀ σ : Perm (Fin n), ∃! k, k < n ∧
      (c ^ k)⁻¹ (Fin.last (m + 1)) = σ⁻¹ (Fin.last (m + 1))) := by
  intro n c S C
  set z : Fin n := Fin.last (m + 1) with hz
  have pow_app : ∀ (k : ℕ) (i : Fin n), (c ^ k) i = i + (k : Fin n) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', Perm.mul_apply, ih]
      show finRotate (m + 2) _ = _
      rw [finRotate_apply, Nat.cast_succ, add_assoc]
  have inv_app : ∀ (k : ℕ) (i : Fin n), (c ^ k)⁻¹ i = i - (k : Fin n) := by
    intro k i
    rw [Perm.inv_def, Equiv.symm_apply_eq, pow_app, sub_add_cancel]
  have cast_val : ∀ k, k < n → ((k : Fin n)).val = k := fun k hk => Fin.val_cast_of_lt hk
  have cn : c ^ n = 1 := by
    ext i; rw [pow_app]; simp
  have hord : orderOf c = n := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨cn, fun k hk hk0 h => ?_⟩
    have := congrArg (fun f : Perm (Fin n) => f 0) h
    simp only [pow_app, zero_add, Perm.one_apply] at this
    have := congrArg Fin.val this
    rw [cast_val k hk] at this
    simp at this; omega
  have memS : ∀ x, x ∈ S ↔ x z = z := fun x => Iff.rfl
  have keyk : ∀ σ : Perm (Fin n), ∀ k, k < n →
      ((c ^ k)⁻¹ z = σ⁻¹ z ↔ k = (z - σ⁻¹ z).val) := by
    intro σ k hk
    rw [inv_app]
    constructor
    · intro h
      rw [← h, sub_sub_cancel, cast_val k hk]
    · intro h
      have : (k : Fin n) = z - σ⁻¹ z := by
        apply Fin.ext; rw [cast_val k hk, h]
      rw [this, sub_sub_cancel]
  have iff1 : ∀ σ : Perm (Fin n), ∀ k, σ * (c ^ k)⁻¹ ∈ S ↔ (c ^ k)⁻¹ z = σ⁻¹ z := by
    intro σ k
    rw [memS, Perm.mul_apply]
    constructor
    · intro h
      exact (Perm.eq_inv_iff_eq).2 h
    · intro h
      rw [h]; simp
  have uniq : ∀ σ : Perm (Fin n), ∃! k, k < n ∧ (c ^ k)⁻¹ z = σ⁻¹ z := by
    intro σ
    refine ⟨(z - σ⁻¹ z).val, ⟨Fin.isLt _, (keyk σ _ (Fin.isLt _)).2 rfl⟩, ?_⟩
    rintro k ⟨hk, h⟩
    exact (keyk σ k hk).1 h
  have ex : ∀ σ : Perm (Fin n), ∃! p : Perm (Fin n) × ℕ,
      p.1 ∈ S ∧ p.2 < n ∧ σ = p.1 * c ^ p.2 := by
    intro σ
    obtain ⟨k, ⟨hk, h⟩, hu⟩ := uniq σ
    refine ⟨(σ * (c ^ k)⁻¹, k), ⟨(iff1 σ k).2 h, hk, by group⟩, ?_⟩
    rintro ⟨τ, j⟩ ⟨hτ, hj, e⟩
    have e' : τ = σ * (c ^ j)⁻¹ := by
      simp only at e; rw [e]; group
    have : j = k := hu j ⟨hj, (iff1 σ j).1 (e' ▸ hτ)⟩
    subst this
    rw [e']
  have hC : (C : Set (Perm (Fin n))) = {x | ∃ k < n, x = c ^ k} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ Submonoid.powers c :=
        (isOfFinOrder_of_finite c).mem_powers_iff_mem_zpowers.2 hx
      obtain ⟨k, rfl⟩ := hx'
      refine ⟨k % n, Nat.mod_lt _ (by omega), ?_⟩
      have := pow_mod_orderOf c k
      rw [hord] at this
      exact this.symm
    · rintro ⟨k, _, rfl⟩
      exact pow_mem (Subgroup.mem_zpowers c) k
  have SC : (S : Set (Perm (Fin n))) * (C : Set _) = Set.univ := by
    refine Set.eq_univ_of_forall fun σ => ?_
    obtain ⟨⟨τ, k⟩, ⟨hτ, _, e⟩, _⟩ := ex σ
    exact Set.mem_mul.2 ⟨τ, hτ, c ^ k, pow_mem (Subgroup.mem_zpowers c) k, e.symm⟩
  refine ⟨?_, ?_, hord, hC, ?_, ?_, SC, ?_, ex, iff1, uniq⟩
  · have horb : MulAction.orbit (Perm (Fin n)) z = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨swap z y, swap_apply_left z y⟩
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (Perm (Fin n)) z)
    rw [Nat.card_prod, horb, Nat.card_congr (Equiv.Set.univ _)] at h
    rw [Nat.card_eq_fintype_card (α := Fin n), Nat.card_eq_fintype_card (α := Perm (Fin n)),
      Fintype.card_perm, Fintype.card_fin] at h
    have : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    rw [this] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · intro k hk hk'
    rw [pow_app]
    have : z + (k : Fin n) = ((k - 1 : ℕ) : Fin n) := by
      have hz1 : z + 1 = 0 := Fin.last_add_one _
      have : (k : Fin n) = ((k - 1 : ℕ) : Fin n) + 1 := by
        rw [← Nat.cast_succ]; congr 1; omega
      rw [this, add_comm ((k - 1 : ℕ) : Fin n), ← add_assoc, hz1, zero_add]
    rw [this, cast_val _ (by omega)]
  · rw [Nat.card_zpowers, hord]
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxS, hxC⟩ := Subgroup.mem_inf.1 hx
    have : x ∈ (C : Set (Perm (Fin n))) := hxC
    rw [hC] at this
    obtain ⟨k, hk, rfl⟩ := this
    rw [memS, pow_app, add_eq_left] at hxS
    have := congrArg Fin.val hxS
    rw [cast_val k hk] at this
    simp at this
    rw [this, pow_zero]; exact one_mem _
  · refine Set.eq_univ_of_forall fun σ => ?_
    have : σ⁻¹ ∈ (S : Set (Perm (Fin n))) * (C : Set _) := by rw [SC]; trivial
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 this
    refine Set.mem_mul.2 ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, ?_⟩
    rw [← mul_inv_rev, e, inv_inv]

lemma not_comm_index {G : Type*} [Group G] (h : ¬ ∀ a b : G, a * b = b * a) :
    (Subgroup.center G).index ≠ 1 ∧ ¬ (Subgroup.center G).index.Prime := by
  constructor
  · intro h1
    rw [Subgroup.index_eq_one] at h1
    refine h fun a b => ?_
    have : b ∈ Subgroup.center G := h1 ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.1 this a
  · intro hp
    have : Fact (Subgroup.center G).index.Prime := ⟨hp⟩
    have : IsCyclic (G ⧸ Subgroup.center G) :=
      isCyclic_of_prime_card (p := (Subgroup.center G).index) rfl
    refine h fun a b => ?_
    exact (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
      (by rw [QuotientGroup.ker_mk'])).mul_comm a b

lemma centre_divisor {G : Type*} [Group G] {N : ℕ} (hN : Nat.card G = N) (hN0 : N ≠ 0)
    (h : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Subgroup.center G) ∈
      N.divisors.filter (fun d => N / d ≠ 1 ∧ ¬ (N / d).Prime) := by
  have hd := Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  have hm := Subgroup.card_mul_index (Subgroup.center G)
  rw [hN] at hd hm
  have hpos : 0 < Nat.card (Subgroup.center G) :=
    Nat.pos_of_ne_zero fun h0 => hN0 (by rw [← hm, h0, zero_mul])
  have hi : N / Nat.card (Subgroup.center G) = (Subgroup.center G).index :=
    Nat.div_eq_of_eq_mul_right hpos hm.symm
  rw [Finset.mem_filter, Nat.mem_divisors, hi]
  exact ⟨⟨hd, hN0⟩, not_comm_index h⟩

lemma exists_nonabelian_21 :
    ∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ a b : G, a * b = b * a := by
  let σ : MulAut (Multiplicative (ZMod 7)) :=
    { toFun := fun x => Multiplicative.ofAdd (2 * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (4 * x.toAdd)
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }
  have h3 : σ ^ 3 = 1 := by
    apply MulEquiv.ext
    show ∀ x, σ (σ (σ x)) = x
    decide
  let f : ZMod 3 →+ Additive (MulAut (Multiplicative (ZMod 7))) :=
    ZMod.lift 3 ⟨zmultiplesHom _ (Additive.ofMul σ), by
      show ((3 : ℕ) : ℤ) • Additive.ofMul σ = 0
      rw [natCast_zsmul, ← ofMul_pow, h3, ofMul_one]⟩
  let φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) :=
    AddMonoidHom.toMultiplicativeLeft f
  have hφ : φ (Multiplicative.ofAdd 1) = σ := by
    have : f ((1 : ℤ) : ZMod 3) = Additive.ofMul σ := by
      simp only [f, ZMod.lift_coe]
      exact one_zsmul _
    rw [Int.cast_one] at this
    exact congrArg Additive.toMul this
  refine ⟨SemidirectProduct (Multiplicative (ZMod 7)) (Multiplicative (ZMod 3)) φ,
    inferInstance, ?_, ?_⟩
  · rw [SemidirectProduct.card]
    simp [Nat.card_eq_fintype_card]
  · intro h
    have := congrArg SemidirectProduct.left
      (h (SemidirectProduct.inr (Multiplicative.ofAdd 1))
        (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, one_mul,
      mul_one, hφ] at this
    exact absurd this (by decide)

lemma no_centre_three (G : Type*) [Group G] (hG : Nat.card G = 12) :
    Nat.card (Subgroup.center G) ≠ 3 := by
  intro h3
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : Nat.card P = 4 := by
    rw [P.card_eq_multiplicity, hG]
    have : Nat.factorization 12 2 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    rw [this]; rfl
  have hPc : IsMulCommutative P :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hP]; rfl)
  have comm : ∀ x y : G, x ∈ P → y ∈ P → x * y = y * x := by
    intro x y hx hy
    exact congrArg Subtype.val (hPc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hc : Subgroup.IsComplement' (Subgroup.center G) (P : Subgroup G) := by
    apply Subgroup.isComplement'_of_coprime
    · rw [h3, hG]; exact (congrArg (3 * ·) hP)
    · rw [h3, show Nat.card (P : Subgroup G) = 4 from hP]; decide
  have dec : ∀ g : G, ∃ z ∈ Subgroup.center G, ∃ x ∈ P, g = z * x := by
    intro g
    obtain ⟨⟨⟨z, hz⟩, ⟨x, hx⟩⟩, e⟩ := hc.2 g
    exact ⟨z, hz, x, hx, e.symm⟩
  have htop : Subgroup.center G = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [Subgroup.mem_center_iff]
    intro b
    obtain ⟨z, hz, x, hx, rfl⟩ := dec a
    obtain ⟨w, hw, y, hy, rfl⟩ := dec b
    have c1 : Commute z (w * y) := (Subgroup.mem_center_iff.1 hz (w * y)).symm
    have c2 : Commute x w := Subgroup.mem_center_iff.1 hw x
    have c3 : Commute x y := comm x y hx hy
    exact ((c1.mul_left (c2.mul_right c3))).symm.eq
  rw [htop, Subgroup.card_top, hG] at h3
  omega

/-- x.grp.cosets.quotient-by-centre.03.solution -/
theorem centreOrders :
    (∀ (G : Type*) [Group G], (¬ ∀ a b : G, a * b = b * a) →
      (Nat.card G = 21 → Nat.card (Subgroup.center G) = 1) ∧
      (Nat.card G = 12 → Nat.card (Subgroup.center G) ∈ ({1, 2, 3} : Finset ℕ)) ∧
      (Nat.card G = 16 → Nat.card (Subgroup.center G) ∈ ({1, 2, 4} : Finset ℕ) ∧
        (Nat.card (Subgroup.center G) = 2 ∨ Nat.card (Subgroup.center G) = 4)) ∧
      (Nat.card G = 30 → Nat.card (Subgroup.center G) ∈ ({1, 2, 3, 5} : Finset ℕ))) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ a b : G, a * b = b * a) ∧
    (Nat.divisors 21).filter (fun d => 21 / d ≠ 1 ∧ ¬ (21 / d).Prime) = {1} ∧
    (Nat.divisors 12).filter (fun d => 12 / d ≠ 1 ∧ ¬ (12 / d).Prime) = {1, 2, 3} ∧
    (Nat.divisors 16).filter (fun d => 16 / d ≠ 1 ∧ ¬ (16 / d).Prime) = {1, 2, 4} ∧
    (Nat.divisors 30).filter (fun d => 30 / d ≠ 1 ∧ ¬ (30 / d).Prime) = {1, 2, 3, 5} ∧
    (∀ (G : Type*) [Group G], Nat.card G = 12 → Nat.card (Subgroup.center G) ≠ 3) := by
  refine ⟨fun G _ h => ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩,
    exists_nonabelian_21, by decide, by decide, by decide, by decide,
    fun G _ => no_centre_three G⟩
  · have := centre_divisor hc (by norm_num) h
    rwa [show (Nat.divisors 21).filter (fun d => 21 / d ≠ 1 ∧ ¬ (21 / d).Prime) = {1} by
      decide, Finset.mem_singleton] at this
  · have := centre_divisor hc (by norm_num) h
    rwa [show (Nat.divisors 12).filter (fun d => 12 / d ≠ 1 ∧ ¬ (12 / d).Prime) = {1,2,3} by
      decide] at this
  · have := centre_divisor hc (by norm_num) h
    rw [show (Nat.divisors 16).filter (fun d => 16 / d ≠ 1 ∧ ¬ (16 / d).Prime) = {1,2,4} by
      decide] at this
    refine ⟨this, ?_⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have hp : IsPGroup 2 G := IsPGroup.of_card (n := 4) (by rw [hc]; rfl)
    have := hp.center_nontrivial
    have h1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.2 this
    simp only [Finset.mem_insert, Finset.mem_singleton] at *
    omega
  · have := centre_divisor hc (by norm_num) h
    rwa [show (Nat.divisors 30).filter (fun d => 30 / d ≠ 1 ∧ ¬ (30 / d).Prime) = {1,2,3,5} by
      decide] at this

lemma small_index_comm (G : Type*) [Group G] : (Subgroup.center G).index ≠ 0 →
    (Subgroup.center G).index < 4 → ∀ a b : G, a * b = b * a := by
  intro h0 h4
  by_contra h
  obtain ⟨h1, hp⟩ := not_comm_index h
  have : (Subgroup.center G).index = 2 ∨ (Subgroup.center G).index = 3 := by omega
  rcases this with e | e <;> rw [e] at hp
  · exact hp Nat.prime_two
  · exact hp Nat.prime_three

/-- x.grp.cosets.quotient-by-centre.08.solution -/
theorem smallIndexAbelian :
    (∀ (G : Type*) [Group G], (Subgroup.center G).index ≠ 0 → (Subgroup.center G).index < 4 →
      ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 * Nat.card (Subgroup.center G) →
      ∀ a b : G, a * b = b * a) ∧
    (∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G], Nat.card G = p ^ 2 →
      ∀ a b : G, a * b = b * a) := by
  refine ⟨small_index_comm, ?_, ?_⟩
  · intro G _ _ h
    have hm := Subgroup.card_mul_index (Subgroup.center G)
    refine small_index_comm G (Subgroup.index_ne_zero_of_finite) ?_
    rw [← hm, mul_comm 4] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · intro p hp G _ hG a b
    have : Fact p.Prime := ⟨hp⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hG
    exact this.is_comm.comm a b

lemma eight_quotient {G : Type*} [Group G] (hG : Nat.card G = 8)
    (h : ¬ ∀ a b : G, a * b = b * a) : IsKleinFour (G ⧸ Subgroup.center G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [hG]; rfl)
  have := hp.center_nontrivial
  have h1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.2 this
  have hm := centre_divisor hG (by norm_num) h
  rw [show (Nat.divisors 8).filter (fun d => 8 / d ≠ 1 ∧ ¬ (8 / d).Prime) = {1,2} by
    decide] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have h2 : Nat.card (Subgroup.center G) = 2 := by omega
  have h4 : Nat.card (G ⧸ Subgroup.center G) = 4 := by
    have := Subgroup.card_mul_index (Subgroup.center G)
    rw [h2, hG] at this
    show (Subgroup.center G).index = 4
    omega
  have : Nontrivial (G ⧸ Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨h4, (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg => ?_⟩
  have hd : orderOf g ∣ 2 ^ 2 := by
    have := orderOf_dvd_natCard g
    rwa [h4] at this
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hg (orderOf_eq_one_iff.1 e)
  have hk2 : k ≠ 2 := by
    rintro rfl
    have : IsCyclic (G ⧸ Subgroup.center G) :=
      isCyclic_of_orderOf_eq_card g (by rw [e, h4]; rfl)
    exact h fun a b => (commGroupOfCyclicCenterQuotient
      (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk'])).mul_comm a b
  have : k = 1 := by omega
  rw [e, this, pow_one]

/-- x.grp.cosets.quotient-by-centre.12.solution -/
theorem abelianCentralQuotient :
    (Nat.card (DihedralGroup 4) = 8 ∧ (¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
      IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
      IsKleinFour (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2))) ∧
    (∀ (G : Type*) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) →
      (∀ x y : G ⧸ Subgroup.center G, x * y = y * x) →
      2 ≤ Nat.card (Subgroup.center G) ∧ 4 ≤ (Subgroup.center G).index ∧ 8 ≤ Nat.card G) ∧
    (Infinite (DihedralGroup 4 × Multiplicative ℤ) ∧
      Infinite (Subgroup.center (DihedralGroup 4 × Multiplicative ℤ)) ∧
      Subgroup.center (DihedralGroup 4 × Multiplicative ℤ)
        = (Subgroup.center (DihedralGroup 4)).prod ⊤ ∧
      (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, r 2} ∧
      IsKleinFour ((DihedralGroup 4 × Multiplicative ℤ) ⧸
        Subgroup.center (DihedralGroup 4 × Multiplicative ℤ))) := by
  have cD : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have cQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have nD : ¬ ∀ a b : DihedralGroup 4, a * b = b * a := by decide
  have nQ : ¬ ∀ a b : QuaternionGroup 2, a * b = b * a := by decide
  have kD := eight_quotient cD nD
  refine ⟨⟨cD, nD, kD⟩, ⟨cQ, nQ, eight_quotient cQ nQ⟩, ?_, ?_⟩
  · intro G _ _ h hab
    obtain ⟨h1, hp⟩ := not_comm_index h
    have hz : 2 ≤ Nat.card (Subgroup.center G) := by
      have : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
      by_contra hc
      have hbot : Subgroup.center G = ⊥ := Subgroup.eq_bot_of_card_eq _ (by omega)
      refine h fun a b => ?_
      have := hab (a : G ⧸ Subgroup.center G) b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, hbot,
        Subgroup.mem_bot, inv_mul_eq_one] at this
      exact this
    have hi : 4 ≤ (Subgroup.center G).index := by
      have h0 : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
      by_contra hc
      have : (Subgroup.center G).index = 2 ∨ (Subgroup.center G).index = 3 := by omega
      rcases this with e | e <;> rw [e] at hp
      · exact hp Nat.prime_two
      · exact hp Nat.prime_three
    refine ⟨hz, hi, ?_⟩
    rw [← Subgroup.card_mul_index (Subgroup.center G)]
    exact Nat.mul_le_mul hz hi
  · have hc : Subgroup.center (DihedralGroup 4 × Multiplicative ℤ)
        = (Subgroup.center (DihedralGroup 4)).prod ⊤ := by
      ext ⟨g, n⟩
      simp only [Subgroup.mem_prod, Subgroup.mem_top, and_true, Subgroup.mem_center_iff]
      constructor
      · intro h x
        exact congrArg Prod.fst (h (x, 1))
      · rintro h ⟨x, k⟩
        exact Prod.ext (h x) (mul_comm k n)
    have hs : (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, r 2} := by
      ext x
      simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      revert x; decide
    refine ⟨inferInstance, ?_, hc, hs, ?_⟩
    · refine Infinite.of_injective (fun n : Multiplicative ℤ =>
        (⟨(1, n), by rw [hc]; exact ⟨one_mem _, trivial⟩⟩ :
          Subgroup.center (DihedralGroup 4 × Multiplicative ℤ))) ?_
      intro a b h
      exact congrArg (fun p => p.1.2) h
    · let f := (QuotientGroup.mk' (Subgroup.center (DihedralGroup 4))).comp
        (MonoidHom.fst (DihedralGroup 4) (Multiplicative ℤ))
      have hf : Function.Surjective f := fun y => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
        exact ⟨(x, 1), rfl⟩
      have hk : Subgroup.center (DihedralGroup 4 × Multiplicative ℤ) = f.ker := by
        rw [hc]
        ext ⟨g, n⟩
        simp only [Subgroup.mem_prod, Subgroup.mem_top, and_true, MonoidHom.mem_ker]
        exact (QuotientGroup.eq_one_iff g).symm
      let e := (QuotientGroup.quotientMulEquivOfEq hk).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf)
      exact ⟨(Nat.card_congr e.toEquiv).trans kD.card_four,
        (Monoid.exponent_eq_of_mulEquiv e).trans kD.exponent_two⟩

lemma centre_perm3 : Subgroup.center (Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_center_iff] at hx
  rw [Subgroup.mem_bot]
  revert x; decide

lemma centre_prod {A B : Type*} [Group A] [Group B] :
    Subgroup.center (A × B) = (Subgroup.center A).prod (Subgroup.center B) := by
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_center_iff]
  constructor
  · intro h
    exact ⟨fun x => congrArg Prod.fst (h (x, 1)), fun y => congrArg Prod.snd (h (1, y))⟩
  · rintro ⟨h1, h2⟩ ⟨x, y⟩
    exact Prod.ext (h1 x) (h2 y)

lemma centre_bot_of_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : Subgroup.center B = ⊥) : Subgroup.center A = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have : e x ∈ Subgroup.center B := by
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro y
    have := congrArg e (hx (e.symm y))
    simpa using this
  rw [h, Subgroup.mem_bot, MulEquiv.map_eq_one_iff] at this
  exact this

lemma prod_parts (A B : Type*) [Group A] [Group B] :
    Nonempty ((A × B) ⧸ (⊤ : Subgroup A).prod (⊥ : Subgroup B) ≃* B) ∧
    Nonempty ((A × B) ⧸ (⊥ : Subgroup A).prod (⊤ : Subgroup B) ≃* A) ∧
    Nonempty ((⊤ : Subgroup A).prod (⊥ : Subgroup B) ≃* A) ∧
    Nonempty ((⊥ : Subgroup A).prod (⊤ : Subgroup B) ≃* B) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · have hk : (⊤ : Subgroup A).prod (⊥ : Subgroup B) = (MonoidHom.snd A B).ker := by
      ext ⟨a, b⟩; simp [Subgroup.mem_prod]
    exact (QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ fun b => ⟨(1, b), rfl⟩)
  · have hk : (⊥ : Subgroup A).prod (⊤ : Subgroup B) = (MonoidHom.fst A B).ker := by
      ext ⟨a, b⟩; simp [Subgroup.mem_prod]
    exact (QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ fun a => ⟨(a, 1), rfl⟩)
  · exact
      { toFun := fun x => x.1.1
        invFun := fun a => ⟨(a, 1), ⟨trivial, rfl⟩⟩
        left_inv := fun ⟨⟨a, b⟩, _, hb⟩ => by
          have : b = 1 := hb
          subst this; rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
  · exact
      { toFun := fun x => x.1.2
        invFun := fun b => ⟨(1, b), ⟨rfl, trivial⟩⟩
        left_inv := fun ⟨⟨a, b⟩, ha, _⟩ => by
          have : a = 1 := ha
          subst this; rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }

lemma centre_top_of_comm {A : Type*} [Group A] (h : ∀ a b : A, a * b = b * a) :
    Subgroup.center A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact Subgroup.mem_center_iff.2 fun y => h y x

lemma centre_ext (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    (Subgroup.center (G ⧸ N) = ⊥ → Subgroup.center G ≤ N) ∧
    (Subgroup.center G).subgroupOf N ≤ Subgroup.center N ∧
    (Subgroup.center N = ⊥ → Subgroup.center (G ⧸ N) = ⊥ → Subgroup.center G = ⊥) := by
  have a : Subgroup.center (G ⧸ N) = ⊥ → Subgroup.center G ≤ N := by
    intro h z hz
    have : (z : G ⧸ N) ∈ Subgroup.center (G ⧸ N) := by
      rw [Subgroup.mem_center_iff]
      intro y
      induction y using QuotientGroup.induction_on with
      | H g => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
                  Subgroup.mem_center_iff.1 hz g]
    rw [h, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at this
    exact this
  have b : (Subgroup.center G).subgroupOf N ≤ Subgroup.center N := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.1 (Subgroup.mem_subgroupOf.1 hx) y.1)
  refine ⟨a, b, fun hN hQ => ?_⟩
  rw [eq_bot_iff]
  intro z hz
  have hzN := a hQ hz
  have : (⟨z, hzN⟩ : N) ∈ Subgroup.center N := b (Subgroup.mem_subgroupOf.2 hz)
  rw [hN, Subgroup.mem_bot] at this
  exact congrArg Subtype.val this

/-- x.grp.cosets.quotient-by-centre.17.solution -/
theorem centreOfExtension :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      (Subgroup.center (G ⧸ N) = ⊥ → Subgroup.center G ≤ N) ∧
      (Subgroup.center G).subgroupOf N ≤ Subgroup.center N ∧
      (Subgroup.center N = ⊥ → Subgroup.center (G ⧸ N) = ⊥ → Subgroup.center G = ⊥)) ∧
    (let G := Multiplicative (ZMod 2) × Perm (Fin 3);
      let N₁ : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥;
      let N₂ : Subgroup G := (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤;
      Subgroup.center G = N₁ ∧ Subgroup.center G ≠ ⊥ ∧
      (∃ _ : N₁.Normal, Nonempty (G ⧸ N₁ ≃* Perm (Fin 3)) ∧
        Subgroup.center (G ⧸ N₁) = ⊥ ∧ Subgroup.center N₁ = ⊤ ∧ N₁ ≠ ⊥) ∧
      (∃ _ : N₂.Normal, Subgroup.center N₂ = ⊥ ∧ Nat.card (G ⧸ N₂) = 2 ∧
        Subgroup.center (G ⧸ N₂) = ⊤)) ∧
    (Subgroup.center (Perm (Fin 3)) = ⊥ ∧
      Subgroup.center (alternatingGroup (Fin 3)) = ⊤ ∧
      Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 ∧
      Subgroup.center (alternatingGroup (Fin 3)) ≠ ⊥ ∧
      Subgroup.center (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ≠ ⊥) ∧
    (let G := Perm (Fin 3) × Perm (Fin 3);
      let N : Subgroup G := (⊤ : Subgroup (Perm (Fin 3))).prod ⊥;
      ∃ _ : N.Normal, Nonempty (N ≃* Perm (Fin 3)) ∧ Nonempty (G ⧸ N ≃* Perm (Fin 3)) ∧
        Subgroup.center N = ⊥ ∧ Subgroup.center (G ⧸ N) = ⊥ ∧ Subgroup.center G = ⊥) := by
  refine ⟨centre_ext, ?_, ?_, ?_⟩
  · intro G N₁ N₂
    have hC2 : Subgroup.center (Multiplicative (ZMod 2)) = ⊤ := centre_top_of_comm mul_comm
    have hc : Subgroup.center G = N₁ := by
      show Subgroup.center (Multiplicative (ZMod 2) × Perm (Fin 3)) = _
      rw [centre_prod, hC2, centre_perm3]
    have hne : N₁ ≠ ⊥ := by
      intro h
      have : ((Multiplicative.ofAdd 1, 1) : G) ∈ N₁ := ⟨trivial, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact absurd (congrArg Prod.fst this) (by decide)
    have n1 : N₁.Normal := Subgroup.prod_normal _ _
    have n2 : N₂.Normal := Subgroup.prod_normal _ _
    obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨f1⟩, ⟨f2⟩⟩ := prod_parts (Multiplicative (ZMod 2)) (Perm (Fin 3))
    have q2 : Nat.card (G ⧸ N₂) = 2 := by
      rw [Nat.card_congr e2.toEquiv, Nat.card_eq_fintype_card]; rfl
    refine ⟨hc, hc ▸ hne, ⟨n1, ⟨e1⟩, centre_bot_of_equiv e1 centre_perm3, ?_, hne⟩,
      ⟨n2, centre_bot_of_equiv f2 centre_perm3, q2, ?_⟩⟩
    · apply centre_top_of_comm
      intro a b
      apply f1.injective
      rw [map_mul, map_mul]; exact mul_comm _ _
    · apply centre_top_of_comm
      intro a b
      apply e2.injective
      rw [map_mul, map_mul]; exact mul_comm _ _
  · have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    have h2 : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
      show (alternatingGroup (Fin 3)).index = 2
      exact alternatingGroup.index_eq_two
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have c3 : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card h3
    have c2 : IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := isCyclic_of_prime_card h2
    have t3 : Subgroup.center (alternatingGroup (Fin 3)) = ⊤ :=
      centre_top_of_comm fun a b => (IsCyclic.commGroup.mul_comm a b)
    have t2 : Subgroup.center (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = ⊤ :=
      centre_top_of_comm fun a b => (IsCyclic.commGroup.mul_comm a b)
    have n3 : Nontrivial (alternatingGroup (Fin 3)) :=
      Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have n2 : Nontrivial (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
      Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine ⟨centre_perm3, t3, h3, h2, ?_, ?_⟩
    · rw [t3]; exact top_ne_bot
    · rw [t2]; exact top_ne_bot
  · intro G N
    have n : N.Normal := Subgroup.prod_normal _ _
    obtain ⟨⟨e1⟩, _, ⟨f1⟩, _⟩ := prod_parts (Perm (Fin 3)) (Perm (Fin 3))
    have a := centre_bot_of_equiv f1 centre_perm3
    have b := centre_bot_of_equiv e1 centre_perm3
    exact ⟨n, ⟨f1⟩, ⟨e1⟩, a, b, (centre_ext G N).2.2 a b⟩

lemma mem_z4 (x : ZMod 12) :
    x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x = 0 ∨ x = 4 ∨ x = 8 := by
  constructor
  · rintro ⟨k, rfl⟩
    have : ∀ a : ZMod 12, a * 4 = 0 ∨ a * 4 = 4 ∨ a * 4 = 8 := by decide
    simpa [zsmul_eq_mul] using this k
  · rintro (rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _
    · exact ⟨2, by decide⟩

/-- x.grp.cosets.quotient-group.01.solution -/
theorem quotientZ12 :
    let H := AddSubgroup.zmultiples (4 : ZMod 12);
    let q : ZMod 12 → ZMod 12 ⧸ H := QuotientAddGroup.mk;
    (H : Set (ZMod 12)) = {0, 4, 8} ∧ Nat.card H = 3 ∧
    {x | q x = q 0} = {0, 4, 8} ∧ {x | q x = q 1} = {1, 5, 9} ∧
    {x | q x = q 2} = {2, 6, 10} ∧ {x | q x = q 3} = {3, 7, 11} ∧
    (∀ y, y = q 0 ∨ y = q 1 ∨ y = q 2 ∨ y = q 3) ∧
    (∀ a b : Fin 4, q (a.val : ZMod 12) + q (b.val : ZMod 12)
      = q (((a.val + b.val) % 4 : ℕ) : ZMod 12)) ∧
    addOrderOf (q 2) = 2 ∧ addOrderOf (q 3) = 4 ∧ q 5 = q 1 ∧ addOrderOf (q 5) = 4 ∧
    Nat.card (ZMod 12 ⧸ H) = 4 ∧ AddSubgroup.zmultiples (q 1) = ⊤ ∧
    IsAddCyclic (ZMod 12 ⧸ H) := by
  intro H q
  have eqq : ∀ x y : ZMod 12, q x = q y ↔ (-x + y = 0 ∨ -x + y = 4 ∨ -x + y = 8) := by
    intro x y
    rw [show (q x = q y) ↔ -x + y ∈ H from QuotientAddGroup.eq, mem_z4]
  have set : (H : Set (ZMod 12)) = {0, 4, 8} := by
    ext x; exact mem_z4 x
  have cos : ∀ (c : ZMod 12) (s : Set (ZMod 12)) [DecidablePred (· ∈ s)],
      (∀ x : ZMod 12, (-x + c = 0 ∨ -x + c = 4 ∨ -x + c = 8) ↔ x ∈ s) → {x | q x = q c} = s := by
    intro c s _ h
    ext x
    exact (eqq x c).trans (h x)
  have all : ∀ y, y = q 0 ∨ y = q 1 ∨ y = q 2 ∨ y = q 3 := by
    intro y
    obtain ⟨x, rfl⟩ : ∃ x, q x = y := QuotientAddGroup.mk_surjective y
    simp only [eqq]
    revert x; decide
  have k2 : ∀ x : ZMod 12, ∀ k : ℕ, k • q x = q (k • x) := fun x k => rfl
  have z : ∀ x : ZMod 12, q x = 0 ↔ (x = 0 ∨ x = 4 ∨ x = 8) := by
    intro x
    rw [show (q x = 0) ↔ x ∈ H from QuotientAddGroup.eq_zero_iff x, mem_z4]
  have o4 : ∀ x : ZMod 12, ¬ (2 • x = 0 ∨ 2 • x = 4 ∨ 2 • x = 8) →
      (4 • x = 0 ∨ 4 • x = 4 ∨ 4 • x = 8) → addOrderOf (q x) = 4 := by
    intro x h1 h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine addOrderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [k2, z]; exact h1
    · rw [k2, z]; exact h2
  have o3 : addOrderOf (q 3) = 4 := o4 3 (by decide) (by decide)
  have h5 : q 5 = q 1 := by rw [eqq]; decide
  have c4 : Nat.card (ZMod 12 ⧸ H) = 4 := by
    have hu : (Set.univ : Set (ZMod 12 ⧸ H)) = (({q 0, q 1, q 2, q 3} : Set _)) := by
      ext y; simpa using all y
    have d : ∀ a b : ZMod 12, ¬ (-a + b = 0 ∨ -a + b = 4 ∨ -a + b = 8) → q a ≠ q b :=
      fun a b h e => h ((eqq a b).1 e)
    rw [← Set.ncard_univ, hu, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair]
    · exact d 2 3 (by decide)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨d 1 2 (by decide), d 1 3 (by decide)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨d 0 1 (by decide), d 0 2 (by decide), d 0 3 (by decide)⟩
  have o1 : addOrderOf (q 1) = 4 := o4 1 (by decide) (by decide)
  have top : AddSubgroup.zmultiples (q 1) = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [Nat.card_zmultiples, o1, c4]
  refine ⟨set, ?_, ?_, ?_, ?_, ?_, all, ?_, ?_, o3, h5, h5 ▸ o1, c4, top, ?_⟩
  · have : Nat.card H = Nat.card ({0, 4, 8} : Set (ZMod 12)) := Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [← set]; rfl)
    rw [this, Nat.card_eq_fintype_card]; rfl
  · exact cos 0 _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · exact cos 1 _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · exact cos 2 _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · exact cos 3 _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · intro a b
    rw [show q (a.val : ZMod 12) + q (b.val : ZMod 12) = q ((a.val : ZMod 12) + b.val) from rfl,
      eqq]
    revert a b; decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine addOrderOf_eq_prime ?_ ?_
    · rw [k2, z]; decide
    · rw [Ne, z]; decide
  · exact ⟨⟨q 1, fun y => by
      show y ∈ AddSubgroup.zmultiples (q 1)
      rw [top]; trivial⟩⟩

lemma order_from {A : Type*} [AddCommGroup A] (N : AddSubgroup A) (x : A) (m : ℕ)
    (h : ∀ k : ℕ, k • x ∈ N ↔ m ∣ k) : addOrderOf (x : A ⧸ N) = m := by
  have key : ∀ k : ℕ, addOrderOf (x : A ⧸ N) ∣ k ↔ m ∣ k := by
    intro k
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, h]
  exact Nat.dvd_antisymm ((key m).2 dvd_rfl) ((key _).1 dvd_rfl)

/-- x.grp.cosets.quotient-group.02.solution -/
theorem cosetOrders :
    (∀ (A : Type*) [AddCommGroup A] (N : AddSubgroup A) (x : A) (k : ℕ),
      addOrderOf (x : A ⧸ N) ∣ k ↔ k • x ∈ N) ∧
    (let K := AddSubgroup.zmultiples ((2, 2) : ℤ × ℤ);
      let q : ℤ × ℤ → (ℤ × ℤ) ⧸ K := QuotientAddGroup.mk;
      (∀ v : ℤ × ℤ, v ∈ K ↔ v.1 = v.2 ∧ Even v.1) ∧
      addOrderOf (q (1, 1)) = 2 ∧ addOrderOf (q (3, 3)) = 2 ∧
      addOrderOf ((3, 3) : ℤ × ℤ) = 0 ∧ ((3, 3) : ℤ × ℤ) ∉ K ∧
      addOrderOf (q (2, 0)) = 0 ∧ addOrderOf (q (3, 1)) = 0) ∧
    (let Z := AddSubgroup.zmultiples (1 : ℚ);
      let q : ℚ → ℚ ⧸ Z := QuotientAddGroup.mk;
      addOrderOf (q (5 / 12)) = 12 ∧ addOrderOf (q (3 / 2)) = 2 ∧
      q (3 / 2) = q (1 / 2) ∧ addOrderOf (q (3 / 4)) = 4) ∧
    addOrderOf ((Real.sqrt 2 : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ N x k
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff]
  · intro K q
    have memK : ∀ v : ℤ × ℤ, v ∈ K ↔ v.1 = v.2 ∧ Even v.1 := by
      rintro ⟨a, b⟩
      constructor
      · rintro ⟨n, hn⟩
        have h1 := congrArg Prod.fst hn
        have h2 := congrArg Prod.snd hn
        simp at h1 h2
        exact ⟨by simp; omega, ⟨n, by simp; omega⟩⟩
      · rintro ⟨h1, ⟨n, hn⟩⟩
        refine ⟨n, ?_⟩
        simp at h1 hn
        exact Prod.ext (by simp; omega) (by simp; omega)
    refine ⟨memK, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply order_from
      intro k
      rw [memK]
      have e : k • ((1, 1) : ℤ × ℤ) = ((k : ℤ), (k : ℤ)) := Prod.ext (by simp) (by simp)
      rw [e, even_iff_two_dvd]
      exact ⟨fun h => Int.natCast_dvd_natCast.1 h.2, fun h => ⟨rfl, Int.natCast_dvd_natCast.2 h⟩⟩
    · apply order_from
      intro k
      rw [memK]
      simp [Int.even_iff]
      omega
    · rw [addOrderOf_eq_zero_iff']
      intro n hn h
      have := congrArg Prod.fst h
      simp at this
      omega
    · rw [memK]; simp [Int.even_iff]
    · apply order_from
      intro k
      rw [memK]
      simp
    · apply order_from
      intro k
      rw [memK]
      simp [Int.even_iff]
      omega
  · intro Z q
    have memZ : ∀ x : ℚ, x ∈ Z ↔ ∃ n : ℤ, (n : ℚ) = x := by
      intro x
      simp [Z, AddSubgroup.mem_zmultiples_iff]
    have gen : ∀ (a b k : ℕ), 0 < b → Nat.Coprime b a →
        (k • ((a : ℚ) / b) ∈ Z ↔ b ∣ k) := by
      intro a b k hb hco
      have hbq : (b : ℚ) ≠ 0 := by positivity
      rw [memZ, nsmul_eq_mul]
      constructor
      · rintro ⟨n, hn⟩
        rw [mul_div_assoc', eq_div_iff hbq] at hn
        have h' : (n : ℤ) * b = (k : ℤ) * a := by exact_mod_cast hn
        have : (b : ℤ) ∣ ((k * a : ℕ) : ℤ) := ⟨n, by push_cast; rw [← h', mul_comm]⟩
        exact hco.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 this)
      · rintro ⟨m, rfl⟩
        refine ⟨(m * a : ℕ), ?_⟩
        push_cast
        field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact order_from _ _ _ fun k => gen 5 12 k (by norm_num) (by decide)
    · exact order_from _ _ _ fun k => gen 3 2 k (by norm_num) (by decide)
    · rw [show (q (3/2) = q (1/2)) ↔ -(3/2 : ℚ) + 1/2 ∈ Z from QuotientAddGroup.eq, memZ]
      exact ⟨-1, by norm_num⟩
    · exact order_from _ _ _ fun k => gen 3 4 k (by norm_num) (by decide)
  · apply order_from
    intro k
    rw [zero_dvd_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, hn⟩
      by_contra hk
      have : Irrational ((k : ℕ) * Real.sqrt 2) := irrational_sqrt_two.natCast_mul hk
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
      exact this ⟨n, by simpa using hn⟩
    · rintro rfl
      exact ⟨0, by simp⟩

/-- x.grp.cosets.quotient-group.05.solution -/
theorem representativesMatter :
    ∃ h a a' b : alternatingGroup (Fin 4),
      h.1 = swap 0 1 * swap 2 3 ∧ a = 1 ∧ a' = h ∧ b.1 = swap 0 1 * swap 1 2 ∧
      ∃ H : Subgroup (alternatingGroup (Fin 4)),
        (H : Set (alternatingGroup (Fin 4))) = {1, h} ∧
        (a : alternatingGroup (Fin 4) ⧸ H) = a' ∧
        ((a * b : alternatingGroup (Fin 4)) : alternatingGroup (Fin 4) ⧸ H) ≠ (a' * b : _) ∧
        (b⁻¹ * h * b).1 = swap 0 2 * swap 1 3 ∧ b⁻¹ * h * b ∉ H ∧
        b • (H : Set (alternatingGroup (Fin 4))) = {b, b * h} ∧ h * b ∉ ({b, b * h} : Set _) ∧
        Subtype.val '' (b • (H : Set (alternatingGroup (Fin 4))))
          = {swap 0 1 * swap 1 2, swap 0 2 * swap 2 3} ∧
        (h * b).1 = swap 1 3 * swap 3 2 := by
  let h : alternatingGroup (Fin 4) :=
    ⟨swap 0 1 * swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let b : alternatingGroup (Fin 4) :=
    ⟨swap 0 1 * swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hh : h * h = 1 := Subtype.ext (by
    show (swap (0:Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 2 3) = 1
    decide)
  have set := zpowers_two h hh
  have hconj : (b⁻¹ * h * b).1 = swap 0 2 * swap 1 3 := by
    show (swap (0:Fin 4) 1 * swap 1 2)⁻¹ * (swap 0 1 * swap 2 3) * (swap 0 1 * swap 1 2) = _
    decide
  have hn : b⁻¹ * h * b ∉ Subgroup.zpowers h := by
    rw [← SetLike.mem_coe, set, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro e
      have := hconj.symm.trans (congrArg Subtype.val e)
      exact absurd this (by show (swap (0:Fin 4) 2 * swap 1 3) ≠ 1; decide)
    · intro e
      have := hconj.symm.trans (congrArg Subtype.val e)
      exact absurd this (by
        show (swap (0:Fin 4) 2 * swap 1 3) ≠ swap 0 1 * swap 2 3; decide)
  have bH : b • (Subgroup.zpowers h : Set (alternatingGroup (Fin 4))) = {b, b * h} := by
    rw [set, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one]
  have v1 : (b * h).1 = swap 0 2 * swap 2 3 := by
    show (swap (0:Fin 4) 1 * swap 1 2) * (swap 0 1 * swap 2 3) = _
    decide
  have v2 : (h * b).1 = swap 1 3 * swap 3 2 := by
    show (swap (0:Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 1 2) = _
    decide
  refine ⟨h, 1, h, b, rfl, rfl, rfl, rfl, Subgroup.zpowers h, set, ?_, ?_, hconj, hn, bH, ?_,
    by rw [bH, Set.image_insert_eq, Set.image_singleton, v1], v2⟩
  · rw [QuotientGroup.eq]; simp
  · rw [Ne, QuotientGroup.eq, one_mul, ← mul_assoc]
    exact hn
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro e
      have := congrArg Subtype.val e
      exact absurd this (by
        show (swap (0:Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 1 2) ≠ swap 0 1 * swap 1 2
        decide)
    · intro e
      have := congrArg Subtype.val e
      exact absurd this (by
        show (swap (0:Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 1 2)
          ≠ (swap 0 1 * swap 1 2) * (swap 0 1 * swap 2 3)
        decide)

/-- x.grp.cosets.quotient-group.06.solution -/
theorem exchangeStep :
    (∃ H : Subgroup (Perm (Fin 3)), (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧
      (swap 0 1 : Perm (Fin 3)) ∈ H ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) = (finRotate 3)⁻¹ ∧
      (swap 0 2 * swap 0 1 : Perm (Fin 3)) = finRotate 3 ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) ≠ swap 0 2 * swap 0 1 ∧
      ∃ a a' b b' h k : Perm (Fin 3), h ∈ H ∧ k ∈ H ∧ a' = a * h ∧ b' = b * k ∧
        (a : Perm (Fin 3) ⧸ H) = a' ∧ (b : Perm (Fin 3) ⧸ H) = b' ∧
        a * h * b * k ≠ a * b * h * k ∧
        ((a * b : Perm (Fin 3)) : Perm (Fin 3) ⧸ H) ≠ (a' * b' : Perm (Fin 3))) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ a a' : G, (a : G ⧸ H) = a' ↔ ∃ h ∈ H, a' = a * h) ∧
      (∀ a b h k : G, (a * h) * (b * k) = a * h * b * k) ∧
      (∀ h k : G, h ∈ H → k ∈ H → h * k ∈ H) ∧
      (H.Normal → (∀ h ∈ H, ∀ b : G, h * b = b * (b⁻¹ * h * b) ∧ b⁻¹ * h * b ∈ H) ∧
        ∀ a a' b b' : G, (a : G ⧸ H) = a' → (b : G ⧸ H) = b' →
          ((a * b : G) : G ⧸ H) = (a' * b' : G))) := by
  constructor
  · have set := zpowers_two (swap (0 : Fin 3) 1) (by decide)
    refine ⟨_, set, Subgroup.mem_zpowers _, by decide, by decide, by decide, ?_⟩
    have mem : ∀ x : Perm (Fin 3), x ∈ Subgroup.zpowers (swap (0 : Fin 3) 1) ↔
        x = 1 ∨ x = swap 0 1 := by
      intro x; rw [← SetLike.mem_coe, set]; simp
    refine ⟨1, swap 0 1, swap 0 2, swap 0 2, swap 0 1, 1, Subgroup.mem_zpowers _, one_mem _,
      (one_mul _).symm, (mul_one _).symm, ?_, rfl, by decide, ?_⟩
    · rw [QuotientGroup.eq, mem]; decide
    · rw [Ne, QuotientGroup.eq, mem]; decide
  · intro G _ H
    refine ⟨?_, ?_, fun h k => H.mul_mem, ?_⟩
    · intro a a'
      rw [QuotientGroup.eq]
      constructor
      · intro h
        exact ⟨a⁻¹ * a', h, by group⟩
      · rintro ⟨h, hh, rfl⟩
        simpa using hh
    · intro a b h k
      group
    · intro hn
      refine ⟨fun h hh b => ⟨by group, hn.conj_mem' h hh b⟩, fun a a' b b' e1 e2 => ?_⟩
      exact congrArg₂ (· * ·) (show (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk a' from e1) e2

/-- x.grp.cosets.quotient-group.07.solution -/
theorem quotientIsGroupLines :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      (∀ a a' b b' : G, (a : G ⧸ N) = a' → (b : G ⧸ N) = b' →
        ((a * b : G) : G ⧸ N) = (a' * b' : G)) ∧
      (∀ a b c : G, ((a : G ⧸ N) * b) * c = (a : G ⧸ N) * ((b : G ⧸ N) * c)) ∧
      (∀ a : G, ((1 : G) : G ⧸ N) * a = a ∧ (a : G ⧸ N) * ((1 : G) : G ⧸ N) = a) ∧
      (∀ a : G, ((a⁻¹ : G) : G ⧸ N) * a = ((1 : G) : G ⧸ N) ∧
        (a : G ⧸ N) * ((a⁻¹ : G) : G ⧸ N) = ((1 : G) : G ⧸ N))) ∧
    (∃ N : Subgroup (Perm (Fin 3)), N = ⊥ ∧ ∃ _ : N.Normal,
      (∀ a : Perm (Fin 3), a • (N : Set (Perm (Fin 3))) = MulOpposite.op a • (N : Set _)) ∧
      ¬ ∀ x y : Perm (Fin 3) ⧸ N, x * y = y * x) ∧
    (∃ N : Subgroup (Multiplicative ℤ), ∃ _ : N.Normal,
      Infinite (Multiplicative ℤ ⧸ N)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ N _
    refine ⟨fun a a' b b' e1 e2 => ?_, fun a b c => mul_assoc _ _ _,
      fun a => ⟨one_mul _, mul_one _⟩, fun a => ⟨?_, ?_⟩⟩
    · exact congrArg₂ (· * ·) (show (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk a' from e1) e2
    · exact inv_mul_cancel (a : G ⧸ N)
    · exact mul_inv_cancel (a : G ⧸ N)
  · refine ⟨⊥, rfl, inferInstance, fun a => ?_, fun h => ?_⟩
    · simp
    · have := h (swap 0 1 : Perm (Fin 3)) (swap 0 2 : Perm (Fin 3))
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_bot] at this
      revert this; decide
  · refine ⟨⊥, inferInstance, ?_⟩
    exact Infinite.of_injective _ (QuotientGroup.quotientBot (G := Multiplicative ℤ)).symm.injective

/-- x.grp.cosets.quotient-group.08.solution -/
theorem cubesAndIndexThree :
    (∃ H : Subgroup (Perm (Fin 3)), (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧ H.index = 3 ∧
      (swap 0 2 : Perm (Fin 3)) ^ 3 = swap 0 2 ∧ (swap 0 2 : Perm (Fin 3)) ^ 3 ∉ H ∧
      (swap 0 2 : Perm (Fin 3)) ^ 2 = 1 ∧ (swap 0 2 : Perm (Fin 3)) ^ 2 ∈ H) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], N.index = 3 → ∀ g : G, g ^ 3 ∈ N) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], N.index ≠ 0 → ∀ g : G,
      IsOfFinOrder g → Nat.Coprime (orderOf g) N.index → g ∈ N) := by
  refine ⟨?_, ?_, ?_⟩
  · have set := zpowers_two (swap (0 : Fin 3) 1) (by decide)
    have c : (swap 0 2 : Perm (Fin 3)) ^ 3 = swap 0 2 := by decide
    have s : (swap 0 2 : Perm (Fin 3)) ^ 2 = 1 := by decide
    refine ⟨_, set, ?_, c, ?_, s, s ▸ one_mem _⟩
    · have h2 : Nat.card (Subgroup.zpowers (swap (0 : Fin 3) 1)) = 2 := by
        rw [Nat.card_zpowers]
        exact orderOf_eq_prime (by decide) (by decide)
      have := Subgroup.card_mul_index (Subgroup.zpowers (swap (0 : Fin 3) 1))
      rw [h2, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
        show Nat.factorial 3 = 6 from rfl] at this
      omega
    · rw [c, ← SetLike.mem_coe, set, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
  · intro G _ N _ h g
    have := N.pow_index_mem g
    rwa [h] at this
  · intro G _ N _ _ g _ hco
    have d1 : orderOf (g : G ⧸ N) ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
    have d2 : orderOf (g : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
    have : orderOf (g : G ⧸ N) = 1 := Nat.eq_one_of_dvd_coprimes hco d1 d2
    rwa [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at this

/-- x.grp.cosets.quotient-group.11.solution -/
theorem pExtensions (p : ℕ) (hp : p.Prime) :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (a b : ℕ),
      Nat.card N = p ^ a → Nat.card (G ⧸ N) = p ^ b → Nat.card G = p ^ (a + b)) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      (∀ x : N, ∃ k, orderOf x = p ^ k) → (∀ y : G ⧸ N, ∃ k, orderOf y = p ^ k) →
      ∀ g : G, (∃ k, orderOf g = p ^ k) ∧ g ^ orderOf (g : G ⧸ N) ∈ N ∧
        orderOf g = orderOf (g : G ⧸ N) * orderOf (g ^ orderOf (g : G ⧸ N))) ∧
    (∃ N : Subgroup (Multiplicative (ZMod (p ^ 2))),
      (N : Set (Multiplicative (ZMod (p ^ 2))))
        = Set.range (fun j : Fin p => Multiplicative.ofAdd ((j.val * p : ℕ) : ZMod (p ^ 2))) ∧
      Nat.card N = p ∧ Nat.card (Multiplicative (ZMod (p ^ 2)) ⧸ N) = p ∧
      (∀ x : N, x ≠ 1 → orderOf x = p) ∧
      (∀ y : Multiplicative (ZMod (p ^ 2)) ⧸ N, y ≠ 1 → orderOf y = p) ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = p ^ 2 ∧
      ¬ ∀ g : Multiplicative (ZMod (p ^ 2)), g ≠ 1 → orderOf g = p) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro G _ N _ a b ha hb
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, ha, hb, ← pow_add, add_comm]
  · intro G _ N _ hN hQ g
    obtain ⟨a, ha⟩ := hQ g
    have hmem : g ^ orderOf (g : G ⧸ N) ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
    obtain ⟨b, hb⟩ := hN ⟨_, hmem⟩
    rw [Subgroup.orderOf_mk] at hb
    have hpos : 0 < orderOf (g : G ⧸ N) := by rw [ha]; exact pow_pos hp.pos _
    have hfin : IsOfFinOrder g := by
      apply IsOfFinOrder.of_pow (n := orderOf (g : G ⧸ N))
      · exact orderOf_pos_iff.1 (by rw [hb]; exact pow_pos hp.pos _)
      · exact hpos.ne'
    have hd : orderOf (g : G ⧸ N) ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
    have hmul : orderOf g = orderOf (g : G ⧸ N) * orderOf (g ^ orderOf (g : G ⧸ N)) := by
      rw [orderOf_pow_of_dvd hpos.ne' hd, Nat.mul_div_cancel' hd]
    refine ⟨⟨a + b, ?_⟩, hmem, hmul⟩
    rw [hmul, hb, ha, pow_add]
  · let t : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd (p : ZMod (p ^ 2))
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
    have : NeZero (p ^ 2) := ⟨hp2⟩
    have ot : orderOf t = p := by
      show addOrderOf (p : ZMod (p ^ 2)) = p
      rw [ZMod.addOrderOf_coe _ hp2, Nat.gcd_eq_right (dvd_pow_self p two_ne_zero), pow_two,
        Nat.mul_div_cancel _ hp.pos]
    have o1 : orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = p ^ 2 := by
      show addOrderOf (1 : ZMod (p ^ 2)) = p ^ 2
      exact ZMod.addOrderOf_one _
    have cN : Nat.card (Subgroup.zpowers t) = p := by rw [Nat.card_zpowers, ot]
    have cG : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 := Nat.card_zmod _
    have cQ : Nat.card (Multiplicative (ZMod (p ^ 2)) ⧸ Subgroup.zpowers t) = p := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers t)
      rw [cN, cG] at this
      exact Nat.eq_of_mul_eq_mul_right hp.pos (this.symm.trans (pow_two p))
    have ex : ∀ (A : Type) [Group A], Nat.card A = p → ∀ y : A, y ≠ 1 → orderOf y = p := by
      intro A _ hA y hy
      exact orderOf_eq_prime (hA ▸ pow_card_eq_one') hy
    refine ⟨Subgroup.zpowers t, ?_, cN, cQ, ex _ cN, ex _ cQ, o1, ?_⟩
    · have powt : ∀ j : ℕ, t ^ j = Multiplicative.ofAdd ((j * p : ℕ) : ZMod (p ^ 2)) := by
        intro j
        rw [show t ^ j = Multiplicative.ofAdd (j • (p : ZMod (p ^ 2))) from rfl, nsmul_eq_mul,
          Nat.cast_mul]
      ext x
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.2 hx
        refine ⟨⟨k % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
        change Multiplicative.ofAdd (((k % p) * p : ℕ) : ZMod (p ^ 2)) = t ^ k
        rw [← powt, ← pow_mod_orderOf t k, ot]
      · rintro ⟨j, rfl⟩
        change Multiplicative.ofAdd ((j.val * p : ℕ) : ZMod (p ^ 2)) ∈ Subgroup.zpowers t
        rw [← powt]
        exact pow_mem (Subgroup.mem_zpowers t) _
    · intro h
      have hne : Multiplicative.ofAdd (1 : ZMod (p ^ 2)) ≠ 1 := by
        intro e
        rw [e, orderOf_one] at o1
        exact absurd o1.symm (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
      have := h _ hne
      rw [o1, pow_two] at this
      have h2 := hp.one_lt
      nlinarith

end Arche.Lessons.Sol.L1.B54
