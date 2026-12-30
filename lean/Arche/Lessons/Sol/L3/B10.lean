import Mathlib

/-!
Solutions of exercises on the fixed-point congruence and on `n!`.
-/

namespace Arche.Lessons.Sol.L3.B10

open Matrix
open scoped Pointwise

/-! ### Exercise 7 -/

/-- `x.grp.actions.fixed-point-congruence.07.solution` -/
theorem fixedVector (p : ℕ) [Fact p.Prime] :
    (∀ (n : ℕ), 1 ≤ n → ∀ (P : Subgroup (GL (Fin n) (ZMod p))), (∃ k, Nat.card P = p ^ k) →
      (∃ v : Fin n → ZMod p, v ≠ 0 ∧ ∀ A ∈ P, (A : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = v) ∧
      (∃ W : Submodule (ZMod p) (Fin n → ZMod p),
        (∀ v, v ∈ W ↔ ∀ A ∈ P, (A : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = v) ∧
        ∃ d, 1 ≤ d ∧ Nat.card W = p ^ d)) ∧
    (∃ P : Subgroup (GL (Fin 2) (ZMod 3)),
      (∀ A : GL (Fin 2) (ZMod 3), A ∈ P ↔ A = 1 ∨ A = -1) ∧ Nat.card P = 2 ∧
      (¬ ∃ k, Nat.card P = 3 ^ k) ∧ Nat.card (Fin 2 → ZMod 3) = 9 ∧
      (∀ v : Fin 2 → ZMod 3, (∀ A ∈ P, (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v = v) ↔
        v = 0)) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun n hn P ⟨k, hk⟩ => ?_, ?_⟩
  · let _ : MulAction P (Fin n → ZMod p) :=
      { smul := fun A v => ((A : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v
        one_smul := fun v => by
          change ((1 : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = v
          simp
        mul_smul := fun A B v => by
          change (((A : GL (Fin n) (ZMod p)) * (B : GL (Fin n) (ZMod p)) : GL (Fin n) (ZMod p)) :
            Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = _
          rw [Units.val_mul, ← Matrix.mulVec_mulVec]
          rfl }
    have hP : IsPGroup p P := IsPGroup.of_card hk
    have hcard : p ∣ Nat.card (Fin n → ZMod p) := by
      rw [Nat.card_fun]; simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
      exact dvd_pow_self p (by omega)
    have h0 : (0 : Fin n → ZMod p) ∈ MulAction.fixedPoints P (Fin n → ZMod p) :=
      fun A => Matrix.mulVec_zero _
    obtain ⟨v, hv, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      (Fin n → ZMod p) hcard h0
    have hfix : ∀ A ∈ P, (A : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = v :=
      fun A hA => hv ⟨A, hA⟩
    refine ⟨⟨v, Ne.symm hne, hfix⟩, ?_⟩
    let W : Submodule (ZMod p) (Fin n → ZMod p) :=
      { carrier := {v | ∀ A ∈ P, (A : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = v}
        add_mem' := fun ha hb A hA => by rw [Matrix.mulVec_add, ha A hA, hb A hA]
        zero_mem' := fun A _ => Matrix.mulVec_zero _
        smul_mem' := fun c x hx A hA => by rw [Matrix.mulVec_smul, hx A hA] }
    refine ⟨W, fun v => Iff.rfl, Module.finrank (ZMod p) W, ?_, ?_⟩
    · have : W ≠ ⊥ := by
        intro h
        have : v ∈ W := hfix
        rw [h, Submodule.mem_bot] at this
        exact hne this.symm
      exact Submodule.one_le_finrank_iff.2 this
    · rw [Module.natCard_eq_pow_finrank (K := ZMod p)]
      simp
  · let P : Subgroup (GL (Fin 2) (ZMod 3)) :=
      { carrier := {A | A = 1 ∨ A = -1}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl) (rfl | rfl) <;> simp
        inv_mem' := by
          rintro a (rfl | rfl) <;> simp }
    have hmem : ∀ A : GL (Fin 2) (ZMod 3), A ∈ P ↔ A = 1 ∨ A = -1 := fun A => Iff.rfl
    have hne : (1 : GL (Fin 2) (ZMod 3)) ≠ -1 := by
      intro h
      have := congrArg (fun A : GL (Fin 2) (ZMod 3) =>
        (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) h
      simp at this
      exact absurd this (by decide)
    have hcard : Nat.card P = 2 := by
      have : (P : Set (GL (Fin 2) (ZMod 3))) = {1, -1} := by
        ext A; exact hmem A
      change Nat.card (P : Set (GL (Fin 2) (ZMod 3))) = 2
      rw [this, Nat.card_coe_set_eq, Set.ncard_pair hne]
    refine ⟨P, hmem, hcard, ?_, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      rw [hcard] at hk
      rcases k with _ | k
      · simp at hk
      · have : 3 ∣ 2 := hk ▸ dvd_pow_self 3 (Nat.succ_ne_zero k)
        omega
    · simp [Nat.card_eq_fintype_card]
    · intro v
      constructor
      · intro h
        have h1 := h (-1) (Or.inr rfl)
        rw [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
        have key : ∀ w : Fin 2 → ZMod 3, -w = w → w = 0 := by decide
        exact key v h1
      · rintro rfl A _
        exact Matrix.mulVec_zero _

/-! ### Exercise 8 -/

/-- `x.grp.actions.fixed-point-congruence.08.solution` -/
theorem normalOrderPrimeCentral (p : ℕ) [Fact p.Prime] :
    (∀ (G : Type*) [Group G] (n : ℕ), Nat.card G = p ^ n → ∀ (N : Subgroup G) [N.Normal],
      Nat.card N = p →
      ∃ act : MulAction G N,
        (∀ (g : G) (x : N), ((act.smul g x : N) : G) = g * x * g⁻¹) ∧
        (∀ x : N, (∀ g : G, act.smul g x = x) ↔ (x : G) ∈ Subgroup.center G) ∧
        Nat.card (N ⊓ Subgroup.center G : Subgroup G) ≡ p [MOD p] ∧
        p ≡ 0 [MOD p] ∧
        1 ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∧
        p ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∧
        N ⊓ Subgroup.center G = N ∧ N ≤ Subgroup.center G ∧
        Nat.card (Subgroup.center G) ∣ p ^ n) ∧
    (∃ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal ∧ Nat.card N = 3 ∧
      (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ ¬ N ≤ Subgroup.center (Equiv.Perm (Fin 3))) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = p ^ 2 ∧ (∀ a b : G, a * b = b * a) ∧
      Nat.card (Subgroup.center G) = p ^ 2 ∧ Nat.card (Subgroup.center G) ≠ p) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_, ?_⟩
  · intro G _ n hG N _ hN
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    let act : MulAction G N :=
      { smul := fun g x => ⟨g * x * g⁻¹, (inferInstance : N.Normal).conj_mem _ x.2 g⟩
        one_smul := fun x => Subtype.ext (show 1 * (x : G) * 1⁻¹ = x by group)
        mul_smul := fun a b x => Subtype.ext
          (show a * b * (x : G) * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ by group) }
    have hfix : ∀ x : N, (∀ g : G, act.smul g x = x) ↔ (x : G) ∈ Subgroup.center G := by
      intro x
      rw [Subgroup.mem_center_iff]
      refine forall_congr' fun g => ?_
      rw [Subtype.ext_iff]
      exact mul_inv_eq_iff_eq_mul
    have hmod := (IsPGroup.of_card hG).card_modEq_card_fixedPoints N
    have e : MulAction.fixedPoints G N ≃ (N ⊓ Subgroup.center G : Subgroup G) :=
      { toFun := fun x => ⟨(x.1 : G), x.1.2, (hfix x.1).1 x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, (hfix ⟨y.1, y.2.1⟩).2 y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, hN] at hmod
    have hp0 : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 dvd_rfl
    have h1 : 1 ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) := Nat.card_pos
    have h2 : p ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) :=
      Nat.le_of_dvd h1 (Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans hp0))
    have h3 : N ⊓ Subgroup.center G = N :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (hN ▸ h2)
    exact ⟨act, fun _ _ => rfl, hfix, hmod.symm, hp0, h1, h2, h3, h3 ▸ inf_le_right,
      hG ▸ Subgroup.card_subgroup_dvd_card _⟩
  · refine ⟨alternatingGroup (Fin 3), inferInstance, ?_, ?_, ?_⟩
    · rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    · have : ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 →
          a * b = b * a := by decide
      exact fun a ha b hb => this a b ha hb
    · intro h
      have hc : (finRotate 3) ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup]; decide
      have := Subgroup.mem_center_iff.1 (h hc) (Equiv.swap 0 1)
      exact absurd this (by decide)
  · refine ⟨Multiplicative (ZMod p × ZMod p), inferInstance, ?_, mul_comm, ?_, ?_⟩
    · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
    · rw [CommGroup.center_eq_top, Subgroup.card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
    · rw [CommGroup.center_eq_top, Subgroup.card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
      have := hp.two_le
      intro h
      nlinarith

/-! ### Exercise 9 -/

theorem normIff {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ ∀ h ∈ H, g * h * g⁻¹ ∈ H :=
  ⟨fun hg h hh => (Subgroup.mem_normalizer_iff.1 hg h).1 hh,
    fun h => Subgroup.mem_normalizer_fintype h⟩

theorem cosetFixed (G : Type*) [Group G] (H : Subgroup G) (g h : G) :
    ((h * g : G) : G ⧸ H) = (g : G ⧸ H) ↔ g⁻¹ * h * g ∈ H := by
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

theorem fixedIff (G : Type*) [Group G] [Finite G] (H : Subgroup G) (g : G) :
    (∀ h ∈ H, ((h * g : G) : G ⧸ H) = (g : G ⧸ H)) ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  have : (∀ h ∈ H, ((h * g : G) : G ⧸ H) = (g : G ⧸ H)) ↔
      g⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
    rw [normIff]
    refine forall₂_congr fun h _ => ?_
    rw [cosetFixed, inv_inv]
  rw [this, inv_mem_iff]

/-- `x.grp.actions.fixed-point-congruence.09.solution` -/
theorem normaliserNotCentraliser :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G),
      (∀ h : G, ((h * g : G) : G ⧸ H) = (g : G ⧸ H) ↔ g⁻¹ * h * g ∈ H)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G) (g : G),
      (∀ h ∈ H, ((h * g : G) : G ⧸ H) = (g : G ⧸ H)) ↔ g ∈ Subgroup.normalizer (H : Set G)) ∧
    (∃ (H : Subgroup (Equiv.Perm (Fin 4))) (c t : Equiv.Perm (Fin 4)),
      c = finRotate 4 ∧ t = Equiv.swap 0 2 ∧ H = Subgroup.zpowers c ∧ Nat.card H = 2 ^ 2 ∧
      H.index = 6 ∧ 2 ∣ H.index ∧
      (∀ h ∈ H, ((h * t : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) = t) ∧
      t * c * t⁻¹ = c⁻¹ ∧ t ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))) ∧
      t * c ≠ c * t ∧
      Nat.card {d : Equiv.Perm (Fin 4) // IsConj c d} = 6 ∧
      Subgroup.centralizer (H : Set (Equiv.Perm (Fin 4))) = H ∧
      (¬ ∃ g ∈ Subgroup.centralizer (H : Set (Equiv.Perm (Fin 4))), g ∉ H) ∧
      Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4)))) = 8) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p m : ℕ) [Fact p.Prime] (H : Subgroup G),
      Nat.card H = p ^ m → p ∣ H.index →
        Nat.card (MulAction.fixedPoints H (G ⧸ H)) ≡ H.index [MOD p] ∧
        ((1 : G) : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ H) ∧
        p ≤ Nat.card (MulAction.fixedPoints H (G ⧸ H)) ∧
        Subgroup.normalizer (H : Set G) ≠ H) := by
  refine ⟨fun G _ H g h => cosetFixed G H g h, fun G _ _ H g => fixedIff G H g, ?_, ?_⟩
  · set c : Equiv.Perm (Fin 4) := finRotate 4 with hc
    set t : Equiv.Perm (Fin 4) := Equiv.swap 0 2 with ht
    set H := Subgroup.zpowers c with hH
    have horder : orderOf c = 4 := by
      have : orderOf c = 2 ^ (1 + 1) :=
        orderOf_eq_prime_pow (p := 2) (by rw [hc]; decide) (by rw [hc]; decide)
      simpa using this
    have hcard : Nat.card H = 4 := by rw [hH, Nat.card_zpowers, horder]
    have hG : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have hindex : H.index = 6 := by
      have := H.card_mul_index
      rw [hcard, hG] at this
      omega
    have hconj : t * c * t⁻¹ = c⁻¹ := by rw [hc, ht]; decide
    have htN : t ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))) := by
      rw [normIff]
      intro h hh
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
      rw [← conj_zpow, hconj, _root_.inv_zpow]
      exact inv_mem (Subgroup.zpow_mem_zpowers c k)
    have hne : t * c ≠ c * t := by rw [hc, ht]; decide
    have hclass : Nat.card {d : Equiv.Perm (Fin 4) // IsConj c d} = 6 := by
      rw [Nat.card_eq_fintype_card]
      simp only [isConj_iff]
      rw [hc]
      decide
    have hcent : Subgroup.centralizer (H : Set (Equiv.Perm (Fin 4))) = H := by
      have hle : Subgroup.centralizer (H : Set (Equiv.Perm (Fin 4))) ≤
          Subgroup.zpowers c := by
        intro g hg
        have h1 : c * g = g * c :=
          Subgroup.mem_centralizer_iff.1 hg c (Subgroup.mem_zpowers c)
        have key : ∀ g : Equiv.Perm (Fin 4), finRotate 4 * g = g * finRotate 4 →
            g = 1 ∨ g = finRotate 4 ∨ g = finRotate 4 ^ 2 ∨ g = finRotate 4 ^ 3 := by decide
        rcases key g (hc ▸ h1) with h | h | h | h <;> rw [h]
        · exact one_mem _
        · exact hc ▸ Subgroup.mem_zpowers c
        · exact hc ▸ Subgroup.npow_mem_zpowers c 2
        · exact hc ▸ Subgroup.npow_mem_zpowers c 3
      refine le_antisymm hle fun g hg => Subgroup.mem_centralizer_iff.2 fun h hh => ?_
      obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
      exact (Commute.refl c).zpow_zpow b a
    have hN : Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4)))) = 8 := by
      have key : ∀ g : Equiv.Perm (Fin 4),
          g ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))) ↔
          g * finRotate 4 * g⁻¹ = finRotate 4 ∨ g * finRotate 4 * g⁻¹ = (finRotate 4)⁻¹ := by
        intro g
        have inH : ∀ x : Equiv.Perm (Fin 4), x ∈ H ↔
            x = 1 ∨ x = finRotate 4 ∨ x = finRotate 4 ^ 2 ∨ x = finRotate 4 ^ 3 := by
          intro x
          constructor
          · intro hx
            rw [← hcent] at hx
            have h1 : c * x = x * c :=
              Subgroup.mem_centralizer_iff.1 hx c (Subgroup.mem_zpowers c)
            have key : ∀ g : Equiv.Perm (Fin 4), finRotate 4 * g = g * finRotate 4 →
                g = 1 ∨ g = finRotate 4 ∨ g = finRotate 4 ^ 2 ∨ g = finRotate 4 ^ 3 := by decide
            exact key x (hc ▸ h1)
          · rintro (rfl | rfl | rfl | rfl)
            · exact one_mem _
            · exact Subgroup.mem_zpowers _
            · exact Subgroup.npow_mem_zpowers _ 2
            · exact Subgroup.npow_mem_zpowers _ 3
        have conjord : ∀ x : Equiv.Perm (Fin 4),
            (x = 1 ∨ x = finRotate 4 ∨ x = finRotate 4 ^ 2 ∨ x = finRotate 4 ^ 3) →
            x ^ 2 ≠ 1 → x = finRotate 4 ∨ x = (finRotate 4)⁻¹ := by
          have h3 : finRotate 4 ^ 3 = (finRotate 4)⁻¹ := by decide
          rintro x (rfl | rfl | rfl | rfl) h
          · exact absurd (one_pow 2) h
          · exact Or.inl rfl
          · exact absurd (show (finRotate 4 ^ 2) ^ 2 = 1 by decide) h
          · exact Or.inr h3
        rw [normIff]
        constructor
        · intro h
          refine conjord _ ((inH _).1 (h c (Subgroup.mem_zpowers c))) ?_
          rw [conj_pow]
          intro h2
          rw [conj_eq_one_iff] at h2
          exact absurd (hc ▸ h2) (by decide)
        · intro h x hx
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
          rw [← conj_zpow]
          refine zpow_mem ?_ k
          rcases h with h | h <;> rw [hc, h]
          · exact hc ▸ Subgroup.mem_zpowers c
          · exact inv_mem (hc ▸ Subgroup.mem_zpowers c)
      rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card]
      decide
    refine ⟨H, c, t, rfl, rfl, rfl, hcard, hindex, hindex ▸ (by norm_num), ?_, hconj, htN, hne,
      hclass, hcent, ?_, hN⟩
    · exact (fixedIff _ H t).2 htN
    · rintro ⟨g, hg, hg'⟩
      exact hg' (hcent ▸ hg)
  · intro G _ _ p m _ H hH hdvd
    have hp : p.Prime := Fact.out
    have hmod : Nat.card (MulAction.fixedPoints H (G ⧸ H)) ≡ H.index [MOD p] :=
      ((IsPGroup.of_card hH).card_modEq_card_fixedPoints (G ⧸ H)).symm
    have h1fix : ((1 : G) : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ H) := fun h =>
      (cosetFixed G H 1 h).2 (by simp)
    have : Nonempty (MulAction.fixedPoints H (G ⧸ H)) := ⟨⟨_, h1fix⟩⟩
    have hge : p ≤ Nat.card (MulAction.fixedPoints H (G ⧸ H)) :=
      Nat.le_of_dvd Nat.card_pos (Nat.modEq_zero_iff_dvd.1
        (hmod.trans (Nat.modEq_zero_iff_dvd.2 hdvd)))
    refine ⟨hmod, h1fix, hge, fun heq => ?_⟩
    have hdiv : p ^ (m + 1) ∣ Nat.card G := by
      rw [← H.card_mul_index, hH, pow_succ]
      exact mul_dvd_mul_left _ hdvd
    have h := Sylow.prime_dvd_card_quotient_normalizer hdiv hH
    have htop : H.subgroupOf (Subgroup.normalizer (H : Set G)) = ⊤ := by
      rw [Subgroup.subgroupOf_eq_top, heq]
    have : Nat.card (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G))) = 1 := by
      change (H.subgroupOf (Subgroup.normalizer (H : Set G))).index = 1
      rw [htop, Subgroup.index_top]
    have h1 : p ∣ 1 := this ▸ h
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

/-! ### Exercise 11 -/

/-- Every action of `G` on a finite set satisfies the fixed-point congruence modulo `p`. -/
def Cong.{u, v} (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (X : Type v) [Finite X] [MulAction G X],
    Nat.card (MulAction.fixedPoints G X) ≡ Nat.card X [MOD p]

theorem stable.{u, v} {G : Type u} [Group G] {X : Type v} [MulAction G X] (N : Subgroup G)
    [N.Normal] (g : G) (y : X) (hy : y ∈ MulAction.fixedPoints N X) :
    g • y ∈ MulAction.fixedPoints N X := by
  rintro ⟨w, hw⟩
  have h : (g⁻¹ * w * g) • y = y := hy ⟨_, Subgroup.Normal.conj_mem' ‹_› _ hw g⟩
  change w • g • y = g • y
  conv_rhs => rw [← h]
  rw [smul_smul, smul_smul]
  congr 1
  group

theorem quotientAct.{u, v} {G : Type u} [Group G] {X : Type v} [MulAction G X] (N : Subgroup G)
    [N.Normal] :
    ∃ act : MulAction (G ⧸ N) (MulAction.fixedPoints N X),
      (∀ (g : G) (y : MulAction.fixedPoints N X),
        ((act.smul (g : G ⧸ N) y : MulAction.fixedPoints N X) : X) = g • (y : X)) ∧
      (∀ x : X, x ∈ MulAction.fixedPoints G X ↔
        ∃ y : MulAction.fixedPoints N X, (y : X) = x ∧ ∀ q : G ⧸ N, act.smul q y = y) := by
  let f : G ⧸ N → MulAction.fixedPoints N X → MulAction.fixedPoints N X := fun q y =>
    Quotient.liftOn' q (fun g => ⟨g • (y : X), stable N g (y : X) y.2⟩) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      refine Subtype.ext ?_
      have h : (a⁻¹ * b) • (y : X) = y := y.2 ⟨_, hab⟩
      change a • (y : X) = b • (y : X)
      conv_lhs => rw [← h]
      rw [smul_smul, mul_inv_cancel_left])
  let act : MulAction (G ⧸ N) (MulAction.fixedPoints N X) :=
    { smul := f
      one_smul := fun y => Subtype.ext (one_smul G (y : X))
      mul_smul := fun a b y => by
        induction a using QuotientGroup.induction_on
        induction b using QuotientGroup.induction_on
        exact Subtype.ext (mul_smul _ _ (y : X)) }
  refine ⟨act, fun _ _ => rfl, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · refine ⟨⟨x, fun w => hx w.1⟩, rfl, fun q => ?_⟩
    induction q using QuotientGroup.induction_on with
    | _ g => exact Subtype.ext (hx g)
  · rintro ⟨y, rfl, h⟩ g
    exact congrArg Subtype.val (h (g : G ⧸ N))

theorem congExt.{u, v} (p : ℕ) {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Cong.{u, v} p N) (hQ : Cong.{u, v} p (G ⧸ N)) : Cong.{u, v} p G := by
  intro X _ _
  obtain ⟨act, _, hfix⟩ := quotientAct (X := X) N
  have e : MulAction.fixedPoints (G ⧸ N) (MulAction.fixedPoints N X) ≃
      MulAction.fixedPoints G X :=
    Equiv.ofBijective
      (fun y => ⟨(y.1 : X), (hfix _).2 ⟨y.1, rfl, y.2⟩⟩)
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.fixedPoints G X => (z : X)) h)), fun x => by
        obtain ⟨y, hy, hq⟩ := (hfix x.1).1 x.2
        exact ⟨⟨y, hq⟩, Subtype.ext hy⟩⟩
  rw [← Nat.card_congr e]
  exact (hQ (MulAction.fixedPoints N X)).trans (hN X)

/-- `x.grp.actions.fixed-point-congruence.11.solution` -/
theorem normalSubgroupStep.{u, v} :
    (∀ (G : Type u) [Group G] (X : Type v) [MulAction G X] (N : Subgroup G) [N.Normal],
      (∀ (g : G), ∀ y ∈ MulAction.fixedPoints N X, g • y ∈ MulAction.fixedPoints N X) ∧
      ∃ act : MulAction (G ⧸ N) (MulAction.fixedPoints N X),
        (∀ (g : G) (y : MulAction.fixedPoints N X),
          ((act.smul (g : G ⧸ N) y : MulAction.fixedPoints N X) : X) = g • (y : X)) ∧
        (∀ x : X, x ∈ MulAction.fixedPoints G X ↔
          ∃ y : MulAction.fixedPoints N X, (y : X) = x ∧ ∀ q : G ⧸ N, act.smul q y = y)) ∧
    (∀ (p : ℕ) (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      Cong.{u, v} p N → Cong.{u, v} p (G ⧸ N) → Cong.{u, v} p G) ∧
    (∀ (p n : ℕ) [Fact p.Prime] (G : Type u) [Group G], Nat.card G = p ^ n →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
        ∃ a, 0 < a ∧ a < n ∧ Nat.card N = p ^ a ∧ Nat.card (G ⧸ N) = p ^ (n - a)) ∧
      (2 ≤ n → ∃ Z : Subgroup G, Z ≤ Subgroup.center G ∧ Nat.card Z = p ∧ Z.Normal ∧
        Z ≠ ⊥ ∧ Z ≠ ⊤) ∧
      (n = 1 → ∀ (X : Type v) [MulAction G X] (x : X),
        Nat.card (MulAction.orbit G x) = 1 ∨ Nat.card (MulAction.orbit G x) = p)) ∧
    (∀ (p n : ℕ) [Fact p.Prime] (G : Type u) [Group G], Nat.card G = p ^ n → Cong.{u, v} p G) := by
  have facts : ∀ (p n : ℕ) [Fact p.Prime] (G : Type u) [Group G], Nat.card G = p ^ n →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
        ∃ a, 0 < a ∧ a < n ∧ Nat.card N = p ^ a ∧ Nat.card (G ⧸ N) = p ^ (n - a)) ∧
      (2 ≤ n → ∃ Z : Subgroup G, Z ≤ Subgroup.center G ∧ Nat.card Z = p ∧ Z.Normal ∧
        Z ≠ ⊥ ∧ Z ≠ ⊤) ∧
      (n = 1 → ∀ (X : Type v) [MulAction G X] (x : X),
        Nat.card (MulAction.orbit G x) = 1 ∨ Nat.card (MulAction.orbit G x) = p) := by
    intro p n _ G _ hG
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    refine ⟨fun N _ hbot htop => ?_, fun hn => ?_, fun hn X _ x => ?_⟩
    · obtain ⟨a, ha, hNa⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ N.card_subgroup_dvd_card)
      have ha0 : a ≠ 0 := fun h => hbot (Subgroup.card_eq_one.1 (by rw [hNa, h, pow_zero]))
      have han : a ≠ n := fun h => htop (Subgroup.eq_top_of_card_eq _ (by rw [hNa, h, hG]))
      refine ⟨a, Nat.pos_of_ne_zero ha0, lt_of_le_of_ne ha han, hNa, ?_⟩
      have h := N.card_eq_card_quotient_mul_card_subgroup
      rw [hG, hNa] at h
      have h2 : p ^ n = p ^ (n - a) * p ^ a := by rw [← pow_add]; congr 1; omega
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) (h.symm.trans h2)
    · have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by
        rw [hG]; exact Nat.one_lt_pow (by omega) hp.one_lt)
      have hc := (IsPGroup.of_card hG).center_nontrivial
      have hdvd : p ∣ Nat.card (Subgroup.center G) := by
        obtain ⟨k, hk, h⟩ := ((IsPGroup.of_card hG).to_subgroup
          (Subgroup.center G)).nontrivial_iff_card.1 hc
        rw [h]; exact dvd_pow_self p hk.ne'
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p hdvd
      have hz' : orderOf (z : G) = p := by rw [Subgroup.orderOf_coe]; exact hz
      have hle : Subgroup.zpowers (z : G) ≤ Subgroup.center G := Subgroup.zpowers_le.2 z.2
      have hcard : Nat.card (Subgroup.zpowers (z : G)) = p := by rw [Nat.card_zpowers, hz']
      refine ⟨_, hle, hcard, ⟨fun a ha g => ?_⟩, fun h => ?_, fun h => ?_⟩
      · rw [Subgroup.mem_center_iff.1 (hle ha) g, mul_inv_cancel_right]; exact ha
      · rw [h, Subgroup.card_bot] at hcard
        exact hp.one_lt.ne hcard
      · rw [h, Subgroup.card_top, hG] at hcard
        have : p ^ 1 < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [pow_one] at this
        omega
    · have h : Nat.card (MulAction.orbit G x) ∣ p := by
        rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]
        have := (MulAction.stabilizer G x).index_dvd_card
        rw [hG, hn, pow_one] at this
        exact this
      exact (Nat.dvd_prime hp).1 h
  refine ⟨fun G _ X _ N _ => ⟨fun g y hy => stable N g y hy, quotientAct N⟩,
    fun p G _ N _ hN hQ => congExt p N hN hQ, facts, ?_⟩
  intro p n _
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ hG
    by_cases hn : 2 ≤ n
    · obtain ⟨Z, _, _, hZn, hbot, htop⟩ := (facts p n G hG).2.1 hn
      obtain ⟨a, ha0, han, hNa, hQa⟩ := (facts p n G hG).1 Z hZn hbot htop
      exact congExt p Z (ih a han Z hNa) (ih (n - a) (by omega) (G ⧸ Z) hQa)
    · intro X _ _
      exact ((IsPGroup.of_card hG).card_modEq_card_fixedPoints X).symm

/-! ### Exercise 13 -/

/-- `x.grp.actions.fixed-point-congruence.13.solution` -/
theorem chooseCongruence (p k m : ℕ) [Fact p.Prime] :
    (p ^ k * m).choose (p ^ k) ≡ m [MOD p] ∧ (¬ p ∣ m → ¬ p ∣ (p ^ k * m).choose (p ^ k)) := by
  have hp : p.Prime := Fact.out
  have main : (p ^ k * m).choose (p ^ k) ≡ m [MOD p] := by
    induction k with
    | zero => simp [Nat.ModEq.refl]
    | succ k ih =>
      refine Nat.ModEq.trans ?_ ih
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := p) (n := p ^ (k + 1) * m) (k := p ^ (k + 1))
      have e1 : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
      have e2 : p ^ (k + 1) = p * p ^ k := by ring
      rw [e1, e2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos,
        Nat.mul_div_cancel_left _ hp.pos, Nat.choose_self, one_mul] at h
      rw [e1, e2]
      exact h
  exact ⟨main, fun h h' => h ((main.dvd_iff dvd_rfl).1 h')⟩

/-! ### Exercise 15 -/

theorem countByElements (H : Type*) [Group H] [Finite H] (p : ℕ) [Fact p.Prime] :
    Nat.card {K : Subgroup H // Nat.card K = p} * (p - 1) =
      Nat.card {x : H // orderOf x = p} := by
  classical
  have hp : p.Prime := Fact.out
  let f : {x : H // orderOf x = p} → {K : Subgroup H // Nat.card K = p} :=
    fun x => ⟨Subgroup.zpowers x.1, by rw [Nat.card_zpowers, x.2]⟩
  have hfib : ∀ K, Nat.card {x // f x = K} = p - 1 := by
    intro K
    have hgen : ∀ x : H, x ∈ K.1 → x ≠ 1 → orderOf x = p ∧ Subgroup.zpowers x = K.1 := by
      intro x hx h1
      have ho : orderOf x = p := by
        have h : orderOf x ∣ p := by
          have := orderOf_dvd_natCard (⟨x, hx⟩ : K.1)
          rwa [Subgroup.orderOf_mk, K.2] at this
        rcases (Nat.dvd_prime hp).1 h with h | h
        · exact absurd (orderOf_eq_one_iff.1 h) h1
        · exact h
      exact ⟨ho, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hx)
        (by rw [Nat.card_zpowers, ho, K.2])⟩
    have e : {x // f x = K} ≃ {k : K.1 // k ≠ 1} :=
      { toFun := fun x => ⟨⟨x.1.1, by
            have := congrArg Subtype.val x.2
            change Subgroup.zpowers x.1.1 = K.1 at this
            rw [← this]; exact Subgroup.mem_zpowers _⟩, fun h => by
            have h' : x.1.1 = 1 := congrArg Subtype.val h
            have := x.1.2
            rw [h', orderOf_one] at this
            exact hp.one_lt.ne this⟩
        invFun := fun k =>
          have h := hgen k.1.1 k.1.2 (fun h => k.2 (Subtype.ext h))
          ⟨⟨k.1.1, h.1⟩, Subtype.ext h.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    have h2 := Nat.card_congr (Equiv.optionSubtypeNe (1 : K.1))
    rw [Finite.card_option, K.2] at h2
    omega
  have := Fintype.ofFinite {K : Subgroup H // Nat.card K = p}
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem countOne (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] [Nontrivial G]
    (hG : IsPGroup p G) : Nat.card {K : Subgroup G // Nat.card K = p} ≡ 1 [MOD p] := by
  classical
  have hp : p.Prime := Fact.out
  let act : MulAction (ConjAct G) {K : Subgroup G // Nat.card K = p} :=
    { smul := fun g K => ⟨g • K.1, by
        rw [← Nat.card_congr (Subgroup.equivSMul g K.1).toEquiv, K.2]⟩
      one_smul := fun K => Subtype.ext (one_smul _ K.1)
      mul_smul := fun a b K => Subtype.ext (mul_smul a b K.1) }
  have hG' : IsPGroup p (ConjAct G) := hG.of_equiv ConjAct.toConjAct
  have hmod := hG'.card_modEq_card_fixedPoints {K : Subgroup G // Nat.card K = p}
  have hcentral : ∀ K : Subgroup G, Nat.card K = p →
      ((∀ g : ConjAct G, g • K = K) ↔ K ≤ Subgroup.center G) := by
    intro K hK
    constructor
    · intro h
      have hn : K.Normal := ⟨fun x hx g => by
        have := Subgroup.smul_mem_pointwise_smul x (ConjAct.toConjAct g) K hx
        rw [h] at this
        simpa [ConjAct.smul_def] using this⟩
      have hnt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.1 (by rw [hK]; exact hp.one_lt)
      have hmeet : K ⊓ Subgroup.center G ≠ ⊥ := by
        intro hb
        have hcard : p ∣ Nat.card K := by rw [hK]
        let _ : MulAction G K :=
          { smul := fun g x => ⟨g * x * g⁻¹, hn.conj_mem _ x.2 g⟩
            one_smul := fun x => Subtype.ext (show 1 * (x : G) * 1⁻¹ = x by group)
            mul_smul := fun a b x => Subtype.ext
              (show a * b * (x : G) * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ by group) }
        have h1 : (1 : K) ∈ MulAction.fixedPoints G K := fun g =>
          Subtype.ext (show g * 1 * g⁻¹ = 1 by group)
        obtain ⟨y, hy, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hcard h1
        have : (y : G) ∈ K ⊓ Subgroup.center G := ⟨y.2, Subgroup.mem_center_iff.2 fun g =>
          mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hy g))⟩
        rw [hb, Subgroup.mem_bot] at this
        exact hne (Subtype.ext this.symm)
      have hd := Subgroup.card_dvd_of_le (inf_le_left : K ⊓ Subgroup.center G ≤ K)
      rw [hK] at hd
      rcases (Nat.dvd_prime hp).1 hd with h1 | h1
      · exact absurd (Subgroup.card_eq_one.1 h1) hmeet
      · have : K ⊓ Subgroup.center G = K :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hK, h1])
        exact this ▸ inf_le_right
    · intro h g
      have : ∀ x ∈ K, g • x = x := fun x hx => by
        rw [ConjAct.smul_def, Subgroup.mem_center_iff.1 (h hx), mul_inv_cancel_right]
      ext x
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      constructor
      · intro hx
        have := this _ hx
        rw [smul_inv_smul] at this
        exact this ▸ hx
      · intro hx
        have h2 := this x hx
        rw [inv_smul_eq_iff.2 h2.symm]; exact hx
  have e : MulAction.fixedPoints (ConjAct G) {K : Subgroup G // Nat.card K = p} ≃
      {L : Subgroup (Subgroup.center G) // Nat.card L = p} :=
    { toFun := fun K => ⟨K.1.1.subgroupOf (Subgroup.center G), by
        have hle := (hcentral _ K.1.2).1 (fun g => congrArg Subtype.val (K.2 g))
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, K.1.2]⟩
      invFun := fun L => ⟨⟨L.1.map (Subgroup.center G).subtype, by
          rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), L.2]⟩, fun g =>
        Subtype.ext ((hcentral _ (by
          rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), L.2])).2
            (Subgroup.map_subtype_le _) g)⟩
      left_inv := fun K => by
        have hle := (hcentral _ K.1.2).1 (fun g => congrArg Subtype.val (K.2 g))
        exact Subtype.ext (Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hle))
      right_inv := fun L => Subtype.ext
        (Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) L.1) }
  rw [Nat.card_congr e] at hmod
  refine hmod.trans ?_
  have hcomm : ∀ a b : Subgroup.center G, Commute a b := fun a b =>
    Subtype.ext (Subgroup.mem_center_iff.1 b.2 a.1)
  let Ω : Subgroup (Subgroup.center G) :=
    { carrier := {z | z ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} (ha : a ^ p = 1) (hb : b ^ p = 1) => by
        change (a * b) ^ p = 1
        rw [(hcomm a b).mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} (ha : a ^ p = 1) => by
        change a⁻¹ ^ p = 1
        rw [inv_pow, ha, inv_one] }
  have hZp : IsPGroup p (Subgroup.center G) := hG.to_subgroup (Subgroup.center G)
  obtain ⟨d, hd⟩ := (hZp.to_subgroup Ω).exists_card_eq
  have hZnt : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hdvd : p ∣ Nat.card (Subgroup.center G) := by
    obtain ⟨k, hk, h⟩ := hZp.nontrivial_iff_card.1 hZnt
    rw [h]; exact dvd_pow_self p hk.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := (Subgroup.center G)) p hdvd
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, pow_zero] at hd
    have hzΩ : z ∈ Ω := by
      change z ^ p = 1
      rw [← hz]; exact pow_orderOf_eq_one z
    rw [Subgroup.card_eq_one.1 hd, Subgroup.mem_bot] at hzΩ
    rw [hzΩ, orderOf_one] at hz
    exact hp.one_lt.ne hz
  have e2 : {x : (Subgroup.center G) // orderOf x = p} ≃ {k : Ω // k ≠ 1} :=
    { toFun := fun x => ⟨⟨x.1, by
          change x.1 ^ p = 1
          have h := pow_orderOf_eq_one x.1
          rwa [x.2] at h⟩, fun h => by
          have h' : x.1 = 1 := congrArg Subtype.val h
          have := x.2
          rw [h', orderOf_one] at this
          exact hp.one_lt.ne this⟩
      invFun := fun k => ⟨k.1.1, orderOf_eq_prime k.1.2 (fun h => k.2 (Subtype.ext h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := countByElements (Subgroup.center G) p
  rw [Nat.card_congr e2] at h1
  have h2 := Nat.card_congr (Equiv.optionSubtypeNe (1 : Ω))
  rw [Finite.card_option, hd] at h2
  have h3 : Nat.card {k : Ω // k ≠ 1} = p ^ d - 1 := by omega
  rw [h3] at h1
  have h4 : Nat.card {K : Subgroup (Subgroup.center G) // Nat.card K = p} = ∑ i ∈ Finset.range d, p ^ i := by
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    refine Nat.eq_of_mul_eq_mul_right hp1 (h1.trans ?_)
    have := geom_sum_mul_of_one_le (x := p) hp.one_lt.le d
    exact this.symm
  rw [h4]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  rw [Finset.sum_range_succ', pow_zero]
  have : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  simpa using (Nat.modEq_zero_iff_dvd.2 this).add_right 1

/-- Subgroups of order `p`, counted through the solutions of `x ^ p = 1`. -/
theorem tally (H : Type*) [Group H] [Finite H] (p e s : ℕ) [Fact p.Prime]
    (he : Nat.card {x : H // x ^ p = 1 ∧ x ≠ 1} = e) (hs : s * (p - 1) = e) :
    Nat.card {x : H // orderOf x = p} = e ∧ Nat.card {K : Subgroup H // Nat.card K = p} = s := by
  have h : Nat.card {x : H // orderOf x = p} = e := by
    rw [← he]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => orderOf_eq_prime_iff)
  refine ⟨h, ?_⟩
  have h1 := countByElements H p
  rw [h, ← hs] at h1
  have hp : p.Prime := Fact.out
  exact Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) h1

/-- The upper unitriangular matrix with entries `a`, `b`, `c` above the diagonal. -/
def um (a b c : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, a, b; 0, 1, c; 0, 0, 1]

def uu (a b c : ZMod 3) : GL (Fin 3) (ZMod 3) where
  val := um a b c
  inv := um (-a) (a * c - b) (-c)
  val_inv := by revert a b c; unfold um; decide
  inv_val := by revert a b c; unfold um; decide

def U3 : Subgroup (GL (Fin 3) (ZMod 3)) where
  carrier := Set.range fun t : ZMod 3 × ZMod 3 × ZMod 3 => uu t.1 t.2.1 t.2.2
  one_mem' := ⟨(0, 0, 0), Units.ext (show um 0 0 0 = 1 by unfold um; decide)⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a, b, c⟩, rfl⟩ ⟨⟨d, e, f⟩, rfl⟩
    have key : ∀ a b c d e f : ZMod 3,
        um (a + d) (e + a * f + b) (c + f) = um a b c * um d e f := by
      intro a b c d e f
      ext i j
      fin_cases i <;> fin_cases j <;> simp [um, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    exact ⟨(a + d, e + a * f + b, c + f), Units.ext (key a b c d e f)⟩
  inv_mem' := by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨(-a, a * c - b, -c), Units.ext rfl⟩

theorem U3_mem (A : GL (Fin 3) (ZMod 3)) :
    A ∈ U3 ↔ (∀ i j : Fin 3, j < i → (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) i j = 0) ∧
      ∀ i : Fin 3, (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) i i = 1 := by
  constructor
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    · fin_cases i <;> rfl
  · rintro ⟨h0, h1⟩
    refine ⟨(A.1 0 1, A.1 0 2, A.1 1 2), Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact (h1 0).symm
    · rfl
    · rfl
    · exact (h0 1 0 (by decide)).symm
    · exact (h1 1).symm
    · rfl
    · exact (h0 2 0 (by decide)).symm
    · exact (h0 2 1 (by decide)).symm
    · exact (h1 2).symm

noncomputable def U3equiv : ZMod 3 × ZMod 3 × ZMod 3 ≃ U3 :=
  Equiv.ofInjective (fun t : ZMod 3 × ZMod 3 × ZMod 3 => uu t.1 t.2.1 t.2.2) (by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    have h' : um a b c = um d e f := congrArg Units.val h
    have h1 : a = d := congrFun (congrFun h' 0) 1
    have h2 : b = e := congrFun (congrFun h' 0) 2
    have h3 : c = f := congrFun (congrFun h' 1) 2
    subst h1 h2 h3; rfl)

theorem U3_facts : Nat.card U3 = 27 ∧ (∃ x y : U3, x * y ≠ y * x) ∧
    Nat.card {x : U3 // x ^ 3 = 1 ∧ x ≠ 1} = 26 := by
  classical
  have hcard : Nat.card U3 = 27 := by
    rw [← Nat.card_congr U3equiv, Nat.card_eq_fintype_card]; rfl
  have hcube : ∀ x : U3, x ^ 3 = 1 := by
    intro x
    obtain ⟨⟨a, b, c⟩, rfl⟩ := U3equiv.surjective x
    refine Subtype.ext (Units.ext ?_)
    have key : ∀ a b c : ZMod 3, um a b c ^ 3 = 1 := by unfold um; decide
    change um a b c ^ 3 = 1
    exact key a b c
  refine ⟨hcard, ?_, ?_⟩
  · refine ⟨⟨uu 1 0 0, ⟨(1, 0, 0), rfl⟩⟩, ⟨uu 0 0 1, ⟨(0, 0, 1), rfl⟩⟩, fun h => ?_⟩
    have h' : um 1 0 0 * um 0 0 1 = um 0 0 1 * um 1 0 0 :=
      congrArg (fun z : U3 => (z.1 : Matrix (Fin 3) (Fin 3) (ZMod 3))) h
    exact absurd h' (by unfold um; decide)
  · have : Finite U3 := Finite.of_equiv _ U3equiv
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : U3 => x ≠ 1)
      (fun x => and_iff_right (hcube x)))]
    have h2 := Nat.card_congr (Equiv.optionSubtypeNe (1 : U3))
    rw [Finite.card_option, hcard] at h2
    omega

def four : (ZMod 9)ˣ := ⟨4, 7, by decide, by decide⟩

def act9 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9)) :=
  (MulAutMultiplicative (ZMod 9)).symm.toMonoidHom.comp
    ((AddAut.mulLeft (R := ZMod 9)).comp
      { toFun := fun t => four ^ (Multiplicative.toAdd t).val
        map_one' := rfl
        map_mul' := by unfold four; decide })

abbrev M27 := SemidirectProduct (Multiplicative (ZMod 9)) (Multiplicative (ZMod 3)) act9

instance : Fintype M27 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

instance : DecidableEq M27 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    (by rw [SemidirectProduct.ext_iff])

/-- `act9` sends the generator of `C₃` to multiplication by `4`. -/
theorem act9_gen (z : ZMod 9) :
    act9 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd z) = Multiplicative.ofAdd (4 * z) := rfl

theorem M27_facts : Nat.card M27 = 27 ∧ (∃ x y : M27, x * y ≠ y * x) ∧
    Nat.card {x : M27 // x ^ 3 = 1 ∧ x ≠ 1} = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · refine ⟨⟨Multiplicative.ofAdd 1, 1⟩, ⟨1, Multiplicative.ofAdd 1⟩, ?_⟩
    decide
  · rw [Nat.card_eq_fintype_card]; decide +kernel

theorem sols_c8 : Nat.card {x : Multiplicative (ZMod 8) // x ^ 2 = 1 ∧ x ≠ 1} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem sols_c4c2 : Nat.card {x : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) // x ^ 2 = 1 ∧ x ≠ 1} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem sols_c222 : Nat.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // x ^ 2 = 1 ∧ x ≠ 1} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem sols_d4 : Nat.card {x : DihedralGroup 4 // x ^ 2 = 1 ∧ x ≠ 1} = 5 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem sols_q8 : Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1 ∧ x ≠ 1} = 1 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem sols_c9 : Nat.card {x : Multiplicative (ZMod 9) // x ^ 3 = 1 ∧ x ≠ 1} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem sols_c33 : Nat.card {x : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) // x ^ 3 = 1 ∧ x ≠ 1} = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `x.grp.actions.fixed-point-congruence.15.solution` -/
theorem subgroupsOfPrimeOrder :
    (∀ (H : Type) [Group H] [Finite H] (p : ℕ) [Fact p.Prime],
      Nat.card {K : Subgroup H // Nat.card K = p} * (p - 1) =
        Nat.card {x : H // orderOf x = p}) ∧
    (let C := fun n => Multiplicative (ZMod n)
     (Nat.card {x : C 8 // orderOf x = 2} = 1 ∧
        Nat.card {K : Subgroup (C 8) // Nat.card K = 2} = 1) ∧
     (Nat.card {x : C 4 × C 2 // orderOf x = 2} = 3 ∧
        Nat.card {K : Subgroup (C 4 × C 2) // Nat.card K = 2} = 3) ∧
     (Nat.card {x : C 2 × C 2 × C 2 // orderOf x = 2} = 7 ∧
        Nat.card {K : Subgroup (C 2 × C 2 × C 2) // Nat.card K = 2} = 7) ∧
     (Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 ∧
        Nat.card {K : Subgroup (DihedralGroup 4) // Nat.card K = 2} = 5) ∧
     (Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1 ∧
        Nat.card {K : Subgroup (QuaternionGroup 2) // Nat.card K = 2} = 1) ∧
     (Nat.card {x : C 9 // orderOf x = 3} = 2 ∧
        Nat.card {K : Subgroup (C 9) // Nat.card K = 3} = 1) ∧
     (Nat.card {x : C 3 × C 3 // orderOf x = 3} = 8 ∧
        Nat.card {K : Subgroup (C 3 × C 3) // Nat.card K = 3} = 4)) ∧
    ((∀ A : GL (Fin 3) (ZMod 3), A ∈ U3 ↔
        (∀ i j : Fin 3, j < i → (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) i j = 0) ∧
          ∀ i : Fin 3, (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) i i = 1) ∧
      Nat.card U3 = 27 ∧ (∃ x y : U3, x * y ≠ y * x) ∧
      Nat.card {x : U3 // orderOf x = 3} = 26 ∧
      Nat.card {K : Subgroup U3 // Nat.card K = 3} = 13) ∧
    ((∀ z : ZMod 9,
        act9 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd z) = Multiplicative.ofAdd (4 * z)) ∧
      Nat.card M27 = 27 ∧ (∃ x y : M27, x * y ≠ y * x) ∧
      Nat.card {x : M27 // orderOf x = 3} = 8 ∧
      Nat.card {K : Subgroup M27 // Nat.card K = 3} = 4) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G], IsPGroup p G →
      Nat.card {K : Subgroup G // Nat.card K = p} ≡ 1 [MOD p]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun H _ _ p _ => countByElements H p, ?_, ?_, ?_, fun p _ G _ _ _ h => countOne p G h⟩
  · intro C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact tally (Multiplicative (ZMod 8)) 2 1 1 sols_c8 rfl
    · exact tally (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) 2 3 3 sols_c4c2 rfl
    · exact tally (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 7 7 sols_c222 rfl
    · exact tally (DihedralGroup 4) 2 5 5 sols_d4 rfl
    · exact tally (QuaternionGroup 2) 2 1 1 sols_q8 rfl
    · exact tally (Multiplicative (ZMod 9)) 3 2 1 sols_c9 rfl
    · exact tally (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) 3 8 4 sols_c33 rfl
  · have : Finite U3 := Finite.of_equiv _ U3equiv
    exact ⟨U3_mem, U3_facts.1, U3_facts.2.1, tally U3 3 26 13 U3_facts.2.2 rfl⟩
  · exact ⟨act9_gen, M27_facts.1, M27_facts.2.1, tally M27 3 8 4 M27_facts.2.2 rfl⟩

/-! ### Exercise 16 -/

/-- `x.grp.actions.fixed-point-congruence.16.solution` -/
theorem unitriangularise (p n : ℕ) [Fact p.Prime] (P : Subgroup (GL (Fin n) (ZMod p)))
    (hP : ∃ k, Nat.card P = p ^ k) :
    ∃ Q : GL (Fin n) (ZMod p), ∀ A ∈ P,
      (∀ i j : Fin n, j < i →
        ((Q⁻¹ * A * Q : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) i j = 0) ∧
      (∀ i : Fin n,
        ((Q⁻¹ * A * Q : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hP
  let S : Submonoid (GL (Fin n) (ZMod p)) :=
    { carrier := {A | (A : Matrix (Fin n) (Fin n) (ZMod p)).BlockTriangular id ∧
        ∀ i, (A : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1}
      one_mem' := ⟨by simpa using blockTriangular_one, fun i => by simp⟩
      mul_mem' := fun {A B} hA hB => by
        refine ⟨by simpa using hA.1.mul hB.1, fun i => ?_⟩
        rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [hA.2, hB.2, one_mul]
        · intro j _ hj
          rcases lt_or_gt_of_ne hj with h | h
          · rw [hA.1 (show id j < id i from h), zero_mul]
          · rw [hB.1 (show id i < id j from h), mul_zero]
        · simp }
  let U : Subgroup (GL (Fin n) (ZMod p)) :=
    { S with
      inv_mem' := fun {A} hA => by
        have h : A⁻¹ ∈ Submonoid.powers A := by
          rw [mem_powers_iff_mem_zpowers]
          exact inv_mem (Subgroup.mem_zpowers A)
        exact (Submonoid.powers_le.2 (show A ∈ S from hA)) h }
  let I := {q : Fin n × Fin n // q.1 < q.2}
  have e : U ≃ (I → ZMod p) := by
    let M : (I → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p) := fun f => Matrix.of fun i j =>
      if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
    have hM : ∀ f, (M f).BlockTriangular id ∧ ∀ i, M f i i = 1 := by
      intro f
      refine ⟨fun i j (h : j < i) => ?_, fun i => ?_⟩
      · simp [M, not_lt.2 h.le, h.ne']
      · simp [M]
    have hunit : ∀ f, IsUnit (M f) := by
      intro f
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular (hM f).1]
      simp [(hM f).2]
    refine
      { toFun := fun A q => (A.1 : Matrix (Fin n) (Fin n) (ZMod p)) q.1.1 q.1.2
        invFun := fun f => ⟨(hunit f).unit, by
          change _ ∧ _
          rw [IsUnit.unit_spec]; exact hM f⟩
        left_inv := fun A => ?_
        right_inv := fun f => ?_ }
    · refine Subtype.ext (Units.ext ?_)
      rw [IsUnit.unit_spec]
      ext i j
      simp only [M, Matrix.of_apply]
      split_ifs with h h'
      · rfl
      · subst h'; exact (A.2.2 i).symm
      · exact (A.2.1 (show id j < id i from lt_of_le_of_ne (not_lt.1 h) (Ne.symm h'))).symm
    · funext q
      simp [M, q.2]
  have hI : Nat.card I = ∑ i ∈ Finset.range n, i := by
    have e2 : I ≃ Σ j : Fin n, Fin j.val :=
      { toFun := fun q => ⟨q.1.2, ⟨q.1.1.val, q.2⟩⟩
        invFun := fun s => ⟨(⟨s.2.val, s.2.2.trans s.1.2⟩, s.1), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e2, Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun i => i) n
  have hU : Nat.card U = p ^ (∑ i ∈ Finset.range n, i) := by
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, hI]
  have hG : Nat.card (GL (Fin n) (ZMod p)) =
      p ^ (∑ i ∈ Finset.range n, i) * ∏ i ∈ Finset.range n, (p ^ (n - i) - 1) := by
    rw [Matrix.card_GL_field, ZMod.card, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    rw [Fin.prod_univ_eq_prod_range (fun i => p ^ n - p ^ i) n]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.1 hi
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hi'.le]
  have hindex : ¬ p ∣ U.index := by
    have h := U.card_mul_index
    rw [hU, hG] at h
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h]
    intro hd
    obtain ⟨i, hi, hd⟩ := (Nat.prime_iff.1 hp).exists_mem_finset_dvd hd
    have hi' : i < n := Finset.mem_range.1 hi
    have h1 : p ∣ p ^ (n - i) := dvd_pow_self p (by omega)
    have h2 : 1 ≤ p ^ (n - i) := Nat.one_le_pow _ _ hp.pos
    have : p ∣ 1 := by
      have := Nat.dvd_sub h1 hd
      rwa [Nat.sub_sub_self h2] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hUp : IsPGroup p U := IsPGroup.of_card hU
  let SU : Sylow p (GL (Fin n) (ZMod p)) := hUp.toSylow hindex
  obtain ⟨T, hT⟩ := (IsPGroup.of_card hk).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin n) (ZMod p)) SU T
  refine ⟨g, fun A hA => ?_⟩
  have h1 : A ∈ (g • SU : Sylow p (GL (Fin n) (ZMod p))) := hg ▸ hT hA
  have h2 : A ∈ (MulAut.conj g • U : Subgroup (GL (Fin n) (ZMod p))) := h1
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h2
  have h3 : g⁻¹ * A * g ∈ U := by
    simpa [MulAut.smul_def, MulAut.conj_inv_apply] using h2
  exact ⟨fun i j h => h3.1 (show id j < id i from h), h3.2⟩

/-! ### The index of a core -/

/-- `x.grp.actions.n-factorial.02.solution` -/
theorem coreIndex (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex] (n : ℕ)
    (hn : H.index = n) :
    H.normalCore.index = H.index * H.normalCore.relIndex H ∧
    H.normalCore.index = n * H.normalCore.relIndex H ∧
    H.normalCore.relIndex H ∣ (n - 1).factorial := by
  have h1 : H.normalCore.index = H.index * H.normalCore.relIndex H := by
    rw [mul_comm]
    exact (Subgroup.relIndex_mul_index H.normalCore_le).symm
  refine ⟨h1, hn ▸ h1, ?_⟩
  have h2 : H.normalCore.index ∣ n.factorial := by
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
    have := Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range
    rwa [Nat.card_perm, ← Subgroup.index, hn] at this
  have hn0 : n ≠ 0 := hn ▸ Subgroup.FiniteIndex.index_ne_zero
  rw [h1, hn, ← Nat.mul_factorial_pred hn0] at h2
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hn0) h2

end Arche.Lessons.Sol.L3.B10
