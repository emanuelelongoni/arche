import Mathlib
import Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Finitary

/-! Certificates for worked solutions of exercises on cosets and index (lane 1, batch 40). -/

namespace Arche.Lessons.Sol.L1.B40

open Subgroup
open scoped Pointwise

lemma tower {G : Type*} [Group G] (H K : Subgroup G) (h : K ≤ H) :
    K.index = H.index * K.relIndex H := by
  rw [mul_comm, Subgroup.relIndex_mul_index h]

lemma int_sub (H : AddSubgroup ℤ) : ∃ n : ℤ, H = AddSubgroup.zmultiples n := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
  refine ⟨g, le_antisymm (fun x hx => ?_) (AddSubgroup.zmultiples_le.mpr g.2)⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

lemma int_sub_nat (H : AddSubgroup ℤ) :
    ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) ∧ H.index = n := by
  obtain ⟨n, rfl⟩ := int_sub H
  have e : AddSubgroup.zmultiples n = AddSubgroup.zmultiples (n.natAbs : ℤ) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      exact AddSubgroup.zmultiples_neg
  exact ⟨n.natAbs, e, Int.index_zmultiples n⟩

/-- x.grp.cosets.index.03.solution -/
theorem index03 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Infinite G → H.index ≠ 0 → Infinite H) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → H.index ≠ 0) ∧
    (∀ H : AddSubgroup ℤ, ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) ∧ H.index = n) ∧
    (let H : AddSubgroup (ℤ × ℤ) := (⊥ : AddSubgroup ℤ).prod ⊤;
     let K : AddSubgroup (ℤ × ℤ) := (⊥ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples 2);
     K ≤ H ∧ K ≠ H ∧ Nonempty (((ℤ × ℤ) ⧸ H) ≃ ℤ) ∧ Nonempty (((ℤ × ℤ) ⧸ K) ≃ ℤ × ZMod 2) ∧
       Nonempty (((ℤ × ℤ) ⧸ K) ≃ ((ℤ × ℤ) ⧸ H)) ∧
       Cardinal.mk ((ℤ × ℤ) ⧸ K) = Cardinal.mk ((ℤ × ℤ) ⧸ H)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → K.index ≠ 0 → K.index = H.index → K = H) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → K.index ≠ 0 →
      H.index ≠ 0 ∧ K.relIndex H ≠ 0 ∧ K.index = H.index * K.relIndex H ∧
        K.relIndex H ∣ K.index) := by
  refine ⟨?_, ?_, int_sub_nat, ?_, ?_, ?_⟩
  · intro G _ H hG hH
    by_contra h
    rw [not_infinite_iff_finite] at h
    have h1 := H.card_mul_index
    rw [Nat.card_eq_zero_of_infinite (α := G)] at h1
    exact (Nat.mul_ne_zero Nat.card_pos.ne' hH) h1
  · intro H hH
    obtain ⟨n, rfl⟩ := int_sub H
    rw [Int.index_zmultiples]
    intro h
    apply hH
    rw [Int.natAbs_eq_zero.mp h, AddSubgroup.zmultiples_zero_eq_bot]
  · intro H K
    let f : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ
    let g : ℤ × ℤ →+ ℤ × ZMod 2 :=
      (AddMonoidHom.fst ℤ ℤ).prod ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd ℤ ℤ))
    have hf : f.ker = H := by
      ext ⟨a, b⟩
      simp [f, H, AddSubgroup.mem_prod]
    have hg : g.ker = K := by
      ext ⟨a, b⟩
      simp only [g, K, AddMonoidHom.mem_ker, AddMonoidHom.prod_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_comp, AddMonoidHom.coe_snd, Function.comp_apply, Int.coe_castAddHom,
        Prod.mk_eq_zero, AddSubgroup.mem_prod, AddSubgroup.mem_bot, Int.mem_zmultiples_iff]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rfl
    have fs : Function.Surjective f := fun a => ⟨(a, 0), rfl⟩
    have gs : Function.Surjective g := by
      rintro ⟨a, b⟩
      obtain ⟨c, hc⟩ := ZMod.intCast_surjective b
      exact ⟨(a, c), by simp [g, hc]⟩
    have e1 : ((ℤ × ℤ) ⧸ H) ≃ ℤ := by
      rw [← hf]
      exact (QuotientAddGroup.quotientKerEquivOfSurjective f fs).toEquiv
    have e2 : ((ℤ × ℤ) ⧸ K) ≃ ℤ × ZMod 2 := by
      rw [← hg]
      exact (QuotientAddGroup.quotientKerEquivOfSurjective g gs).toEquiv
    have e3 : Nonempty ((ℤ × ZMod 2) ≃ ℤ) := nonempty_equiv_of_countable
    obtain ⟨e3⟩ := e3
    have e : ((ℤ × ℤ) ⧸ K) ≃ ((ℤ × ℤ) ⧸ H) := e2.trans (e3.trans e1.symm)
    refine ⟨?_, ?_, ⟨e1⟩, ⟨e2⟩, ⟨e⟩, Cardinal.mk_congr e⟩
    · rintro ⟨a, b⟩ h
      simp only [K, H, AddSubgroup.mem_prod] at h ⊢
      exact ⟨h.1, trivial⟩
    · intro h
      have h1 : ((0, 1) : ℤ × ℤ) ∈ H := by simp [H, AddSubgroup.mem_prod]
      rw [← h] at h1
      simp only [K, AddSubgroup.mem_prod, Int.mem_zmultiples_iff] at h1
      omega
  · intro G _ H K h h0 he
    have t := tower H K h
    have hH : H.index ≠ 0 := he ▸ h0
    have : K.relIndex H = 1 := by
      have : H.index * K.relIndex H = H.index * 1 := by rw [mul_one, ← t, he]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hH) this
    exact le_antisymm h (Subgroup.relIndex_eq_one.mp this)
  · intro G _ H K h h0
    have t := tower H K h
    have t' := t
    refine ⟨?_, ?_, t, ⟨H.index, by rw [t', mul_comm]⟩⟩
    · intro c; exact h0 (by rw [t, c, zero_mul])
    · intro c; exact h0 (by rw [t, c, mul_zero])

/-- x.grp.cosets.index.04.solution -/
theorem index04 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → ∀ (m n : ℕ)
      (g : Fin m → G) (h : Fin n → H),
      Function.Bijective (fun i => (g i : G ⧸ H)) →
      Function.Bijective (fun j => (h j : H ⧸ K.subgroupOf H)) →
      (∀ x : G, ∃ i j, (x : G ⧸ K) = ((g i * h j : G) : G ⧸ K)) ∧
      (∀ i i' j j', ((g i * h j : G) : G ⧸ K) = ((g i' * h j' : G) : G ⧸ K) → i = i') ∧
      (∀ i j j', ((g i * h j : G) : G ⧸ K) = ((g i * h j' : G) : G ⧸ K) → j = j') ∧
      Function.Bijective (fun p : Fin m × Fin n => ((g p.1 * h p.2 : G) : G ⧸ K)) ∧
      K.index = m * n) ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G),
      Cardinal.mk G = Cardinal.mk (G ⧸ K) * Cardinal.mk K) ∧
    (∃ (H K : Subgroup (Equiv.Perm (Fin 3))), K ≤ H ∧ ¬ (K.subgroupOf H).Normal) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H K hKH m n g h hg hh
    have F : ∀ x : G, ∃ i j, (x : G ⧸ K) = ((g i * h j : G) : G ⧸ K) := by
      intro x
      obtain ⟨i, hi⟩ := hg.2 (x : G ⧸ H)
      have hi' : (g i)⁻¹ * x ∈ H := QuotientGroup.eq.mp hi
      obtain ⟨j, hj⟩ := hh.2 ((⟨_, hi'⟩ : H) : H ⧸ K.subgroupOf H)
      have hj' : ((h j : G))⁻¹ * ((g i)⁻¹ * x) ∈ K := by
        have := QuotientGroup.eq.mp hj
        simpa [Subgroup.mem_subgroupOf] using this
      refine ⟨i, j, (QuotientGroup.eq.mpr ?_).symm⟩
      simpa [mul_assoc] using hj'
    have E : ∀ i i' j j', ((g i * h j : G) : G ⧸ K) = ((g i' * h j' : G) : G ⧸ K) → i = i' := by
      intro i i' j j' e
      have e' : (g i * h j)⁻¹ * (g i' * h j') ∈ H := hKH (QuotientGroup.eq.mp e)
      apply hg.1
      refine QuotientGroup.eq.mpr ?_
      have := H.mul_mem (H.mul_mem (h j).2 e') (H.inv_mem (h j').2)
      simpa [mul_assoc] using this
    have B : ∀ i j j', ((g i * h j : G) : G ⧸ K) = ((g i * h j' : G) : G ⧸ K) → j = j' := by
      intro i j j' e
      apply hh.1
      refine QuotientGroup.eq.mpr ?_
      have := QuotientGroup.eq.mp e
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
    have bij : Function.Bijective (fun p : Fin m × Fin n => ((g p.1 * h p.2 : G) : G ⧸ K)) := by
      constructor
      · rintro ⟨i, j⟩ ⟨i', j'⟩ e
        obtain rfl := E i i' j j' e
        obtain rfl := B i j j' e
        rfl
      · intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨i, j, e⟩ := F x
        exact ⟨(i, j), e.symm⟩
    refine ⟨F, E, B, bij, ?_⟩
    have := Nat.card_eq_of_bijective _ bij
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
    exact this.symm
  · intro G _ K
    rw [Cardinal.mul_def]
    exact Cardinal.mk_congr Subgroup.groupEquivQuotientProdSubgroup
  · refine ⟨⊤, Subgroup.zpowers (Equiv.swap 0 1), le_top, ?_⟩
    intro hn
    have h1 := hn.conj_mem ⟨Equiv.swap 0 1, trivial⟩
      (by rw [Subgroup.mem_subgroupOf]; exact Subgroup.mem_zpowers _)
      ⟨Equiv.swap 1 2, trivial⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have h3 := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h2 k
    rw [hk] at h3
    revert h3
    decide

/-- x.grp.cosets.index.05.solution -/
theorem index05 :
    (let H : AddSubgroup ℤ := AddSubgroup.zmultiples 2;
     let K : AddSubgroup ℤ := AddSubgroup.zmultiples 6;
     K ≤ H ∧ H.index = 2 ∧ K.relIndex H = 3 ∧ Infinite ℤ ∧ Infinite H ∧ Infinite K) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G), K ≤ H →
      H.index = Nat.card G / Nat.card H ∧ K.relIndex H = Nat.card H / Nat.card K ∧
      (Nat.card G / Nat.card H) * (Nat.card H / Nat.card K) = Nat.card G / Nat.card K ∧
      Nat.card G / Nat.card K = K.index) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → H.index ≠ 0 → K.relIndex H ≠ 0 →
      K.index = H.index * K.relIndex H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H K
    have hKH : K ≤ H := by
      intro x hx
      simp only [K, H, Int.mem_zmultiples_iff] at hx ⊢
      omega
    have hH : H.index = 2 := by simp [H, Int.index_zmultiples]
    have hK : K.index = 6 := by simp [K, Int.index_zmultiples]
    have inf : ∀ a : ℤ, a ≠ 0 → Infinite (AddSubgroup.zmultiples a) := by
      intro a ha
      refine Infinite.of_injective (fun n : ℤ => (⟨n • a, n, rfl⟩ : AddSubgroup.zmultiples a)) ?_
      intro x y h
      have := congrArg Subtype.val h
      simp only [zsmul_eq_mul, Int.cast_eq] at this
      exact mul_right_cancel₀ ha this
    refine ⟨hKH, hH, ?_, inferInstance, inf 2 (by norm_num), inf 6 (by norm_num)⟩
    have := AddSubgroup.relIndex_mul_index hKH
    rw [hH, hK] at this
    omega
  · intro G _ _ H K hKH
    have hc : ∀ {A : Type _} [Group A] [Finite A] (L : Subgroup A),
        L.index = Nat.card A / Nat.card L := by
      intro A _ _ L
      rw [← L.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
    have hcK : Nat.card (K.subgroupOf H) = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
    have h1 := hc H
    have h2 : K.relIndex H = Nat.card H / Nat.card K := by
      rw [← hcK]; exact hc (K.subgroupOf H)
    have h3 := hc K
    have t := Subgroup.relIndex_mul_index hKH
    refine ⟨h1, h2, ?_, h3.symm⟩
    rw [← h1, ← h2, ← h3, mul_comm, t]
  · intro G _ H K hKH _ _
    rw [mul_comm, Subgroup.relIndex_mul_index hKH]

/-- x.grp.cosets.index.06.solution -/
theorem index06 :
    (let H : AddSubgroup (ℤ × ℤ) := (⊤ : AddSubgroup ℤ).prod ⊥;
     Infinite (ℤ × ℤ) ∧ Infinite H ∧ H.index = 0 ∧
       (∀ p q : ℤ × ℤ, (p : (ℤ × ℤ) ⧸ H) = (q : (ℤ × ℤ) ⧸ H) ↔ p.2 = q.2) ∧
       Nonempty (((ℤ × ℤ) ⧸ H) ≃ ℤ)) ∧
    (let Z : AddSubgroup ℚ := AddSubgroup.zmultiples 1;
     Infinite ℚ ∧ Infinite Z ∧ Z.index = 0) ∧
    (∀ H : AddSubgroup ℤ, Finite H ∨ H.index ≠ 0) ∧
    (∀ H : AddSubgroup ℤ, ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) ∧ H.index = n) := by
  refine ⟨?_, ?_, ?_, int_sub_nat⟩
  · intro H
    let f : ℤ × ℤ →+ ℤ := AddMonoidHom.snd ℤ ℤ
    have hf : f.ker = H := by
      ext ⟨a, b⟩
      simp [f, H, AddSubgroup.mem_prod]
    have fs : Function.Surjective f := fun b => ⟨(0, b), rfl⟩
    have e : ((ℤ × ℤ) ⧸ H) ≃ ℤ := by
      rw [← hf]
      exact (QuotientAddGroup.quotientKerEquivOfSurjective f fs).toEquiv
    refine ⟨inferInstance, ?_, ?_, ?_, ⟨e⟩⟩
    · refine Infinite.of_injective (fun a : ℤ => (⟨(a, 0), by simp [H, AddSubgroup.mem_prod]⟩ : H)) ?_
      intro x y h
      exact congrArg (fun z : H => z.1.1) h
    · have : Infinite ((ℤ × ℤ) ⧸ H) := Infinite.of_injective _ e.symm.injective
      exact Nat.card_eq_zero_of_infinite
    · intro p q
      rw [QuotientAddGroup.eq]
      simp only [H, AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and, AddSubgroup.mem_bot,
        Prod.snd_add, Prod.snd_neg]
      omega
  · intro Z
    have hinf : Infinite Z := by
      refine Infinite.of_injective (fun n : ℤ => (⟨n • 1, n, rfl⟩ : Z)) ?_
      intro x y h
      have := congrArg Subtype.val h
      simpa using this
    refine ⟨inferInstance, hinf, ?_⟩
    have : Infinite (ℚ ⧸ Z) := by
      refine Infinite.of_injective (fun n : ℕ => ((1 / ((n : ℚ) + 2) : ℚ) : ℚ ⧸ Z)) ?_
      intro a b h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
      have hpos : ∀ n : ℕ, (0 : ℚ) < 1 / ((n : ℚ) + 2) := fun n => by positivity
      have hle : ∀ n : ℕ, 1 / ((n : ℚ) + 2) ≤ 1 / 2 := fun n => by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [zsmul_eq_mul, mul_one] at hk
      have h1 : (-1 : ℚ) < (k : ℚ) := by rw [hk]; linarith [hpos a, hpos b, hle a, hle b]
      have h2 : (k : ℚ) < 1 := by rw [hk]; linarith [hpos a, hpos b, hle a, hle b]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      have k0 : k = 0 := by omega
      rw [k0, Int.cast_zero] at hk
      have : 1 / ((a : ℚ) + 2) = 1 / ((b : ℚ) + 2) := by linarith
      rw [one_div, one_div, inv_inj] at this
      exact_mod_cast (add_right_cancel this)
    exact Nat.card_eq_zero_of_infinite
  · intro H
    obtain ⟨n, rfl⟩ := int_sub H
    by_cases h : n = 0
    · left
      rw [h, AddSubgroup.zmultiples_zero_eq_bot]
      infer_instance
    · right
      rw [Int.index_zmultiples]
      simpa using h

lemma power_fin {G : Type*} [Group G] (g : G) (k : ℕ) (hk : 0 < k) (h : IsOfFinOrder (g ^ k)) :
    IsOfFinOrder g := by
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k * m, Nat.mul_pos hk hm, by rw [pow_mul, e]⟩

/-- x.grp.cosets.index.07.solution -/
theorem index07 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index ≠ 0 → (∀ h ∈ H, IsOfFinOrder h) →
      ∀ g : G, IsOfFinOrder g) ∧
    (let H : Subgroup (Multiplicative ℤ) := ⊥;
     (∀ h ∈ H, IsOfFinOrder h) ∧ ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) ∧ H.index = 0) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index ≠ 0 → ∀ g : G, ¬ IsOfFinOrder g →
      ∃ k : ℕ, 0 < k ∧ g ^ k ∈ H ∧ ¬ IsOfFinOrder (g ^ k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H hH hfin g
    obtain ⟨k, hk, _, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH g
    exact power_fin g k hk (hfin _ hm)
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro h hh
      rw [Subgroup.mem_bot.mp hh]
      exact IsOfFinOrder.one
    · rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨n, hn, e⟩
      have := congrArg Multiplicative.toAdd e
      simp at this
      omega
    · rw [Subgroup.index_bot]
      exact Nat.card_eq_zero_of_infinite
  · intro G _ H hH g hg
    obtain ⟨k, hk, _, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH g
    exact ⟨k, hk, hm, fun h => hg (power_fin g k hk h)⟩

/-- The permutations of the square that commute with the half turn. -/
def E : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ i, σ (i + 2) = σ i + 2}
  one_mem' := fun i => rfl
  mul_mem' := fun {a b} ha hb i => by
    simp only [Equiv.Perm.mul_apply]; rw [hb i, ha]
  inv_mem' := fun {a} ha i => by
    rw [Equiv.Perm.inv_eq_iff_eq, ha]
    simp

instance : DecidablePred (· ∈ E) := fun σ =>
  decidable_of_iff (∀ i, σ (i + 2) = σ i + 2) Iff.rfl

set_option maxRecDepth 20000 in
/-- x.grp.cosets.index.08.solution -/
theorem index08 :
    let S : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4);
    let c : Equiv.Perm (Fin 4) := finRotate 4;
    Nonempty (S ≃* Equiv.Perm (Fin 3)) ∧ Nat.card S = 6 ∧ S.index = 4 ∧ ¬ S.index.Prime ∧
    (∀ σ τ : Equiv.Perm (Fin 4),
      (σ : Equiv.Perm (Fin 4) ⧸ S) = (τ : Equiv.Perm (Fin 4) ⧸ S) ↔ σ 3 = τ 3) ∧
    IsCoatom S ∧
    (zpowers c).index = 6 ∧
    (∃ D : Subgroup (Equiv.Perm (Fin 4)), D = closure {c, Equiv.swap 0 2} ∧ Nat.card D = 8 ∧
      zpowers c < D ∧ D < ⊤) ∧
    ¬ IsCoatom (zpowers c) := by
  intro S c
  have memS : ∀ σ : Equiv.Perm (Fin 4), σ ∈ S ↔ σ 3 = 3 := fun σ => Iff.rfl
  have coset : ∀ σ τ : Equiv.Perm (Fin 4),
      (σ : Equiv.Perm (Fin 4) ⧸ S) = (τ : Equiv.Perm (Fin 4) ⧸ S) ↔ σ 3 = τ 3 := by
    intro σ τ
    rw [QuotientGroup.eq, memS, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    exact eq_comm
  have P4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have idx : S.index = 4 := by
    have e : (Equiv.Perm (Fin 4) ⧸ S) ≃ Fin 4 := by
      refine Equiv.ofBijective
        (fun q => Quotient.liftOn' q (fun σ => σ 3) (fun a b h => ?_)) ⟨?_, ?_⟩
      · exact (coset a b).mp (Quotient.sound' h)
      · intro a b
        induction a using QuotientGroup.induction_on with | H a =>
        induction b using QuotientGroup.induction_on with | H b =>
        exact (coset a b).mpr
      · intro i
        exact ⟨((Equiv.swap 3 i : Equiv.Perm (Fin 4)) : _ ⧸ S), Equiv.swap_apply_left 3 i⟩
    rw [Subgroup.index, Nat.card_congr e, Nat.card_fin]
  have cS : Nat.card S = 6 := by
    have := S.card_mul_index
    rw [idx, P4] at this
    omega
  have iso : Nonempty (S ≃* Equiv.Perm (Fin 3)) := by
    let p : Fin 4 → Prop := fun x => x ≠ 3
    let e : Fin 3 ≃ {x // p x} := finSuccAboveEquiv (3 : Fin 4)
    let φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 4) := Equiv.Perm.extendDomainHom e
    have inj : Function.Injective φ := Equiv.Perm.extendDomainHom_injective e
    have le : φ.range ≤ S := by
      rintro _ ⟨σ, rfl⟩
      rw [memS]
      exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [p])
    have eq : φ.range = S := by
      apply Subgroup.eq_of_le_of_card_ge le
      rw [cS, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_eq_fintype_card]
      decide
    exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr eq)).symm⟩
  have coatom : IsCoatom S := by
    constructor
    · intro h
      rw [h, Subgroup.index_top] at idx
      omega
    · intro M hM
      obtain ⟨σ, hσ, hn⟩ := SetLike.exists_of_lt hM
      have hj : σ 3 ≠ 3 := fun h => hn ((memS σ).mpr h)
      rw [eq_top_iff]
      intro π _
      by_cases hi : π 3 = 3
      · exact hM.le ((memS π).mpr hi)
      have key : ∃ τ ∈ S, τ (σ 3) = π 3 := by
        by_cases h : π 3 = σ 3
        · exact ⟨1, S.one_mem, by simp [h]⟩
        · exact ⟨Equiv.swap (σ 3) (π 3),
            (memS _).mpr (Equiv.swap_apply_of_ne_of_ne hj.symm (Ne.symm hi)),
            Equiv.swap_apply_left _ _⟩
      obtain ⟨τ, hτ, e⟩ := key
      have hs : (τ * σ)⁻¹ * π ∈ S := by
        rw [memS, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply, e]
      have := M.mul_mem (M.mul_mem (hM.le hτ) hσ) (hM.le hs)
      simpa [mul_assoc] using this
  have oc : orderOf c = 4 := by
    have h := orderOf_eq_prime_pow (x := c) (p := 2) (n := 1) (by decide) (by decide)
    simpa using h
  have cz : Nat.card (zpowers c) = 4 := by rw [Nat.card_zpowers, oc]
  have zi : (zpowers c).index = 6 := by
    have := (zpowers c).card_mul_index
    rw [cz, P4] at this
    omega
  set D : Subgroup (Equiv.Perm (Fin 4)) := closure {c, Equiv.swap 0 2} with hD
  have cD : Nat.card D = 8 := by
    have cE : Nat.card E = 8 := by
      rw [Nat.card_eq_fintype_card]; decide
    have le : D ≤ E := by
      rw [hD, closure_le]
      rintro x (rfl | rfl)
      · change ∀ i, (finRotate 4) (i + 2) = (finRotate 4) i + 2
        decide
      · change ∀ i, (Equiv.swap (0 : Fin 4) 2) (i + 2) = (Equiv.swap (0 : Fin 4) 2) i + 2
        decide
    have ge : E ≤ D := by
      have hc : c ∈ D := subset_closure (by simp)
      have ht : Equiv.swap (0 : Fin 4) 2 ∈ D := subset_closure (by simp)
      have all : ∀ σ : Equiv.Perm (Fin 4), σ ∈ E → ∃ a : Fin 4, ∃ b : Fin 2,
          σ = c ^ (a : ℕ) * (Equiv.swap (0 : Fin 4) 2) ^ (b : ℕ) := by
        change ∀ σ : Equiv.Perm (Fin 4), (∀ i, σ (i + 2) = σ i + 2) → ∃ a : Fin 4, ∃ b : Fin 2,
          σ = (finRotate 4) ^ (a : ℕ) * (Equiv.swap (0 : Fin 4) 2) ^ (b : ℕ)
        decide
      intro σ hσ
      obtain ⟨a, b, e⟩ := all σ hσ
      rw [e]
      exact D.mul_mem (D.pow_mem hc _) (D.pow_mem ht _)
    rw [le_antisymm le ge, cE]
  have lt1 : zpowers c < D := by
    refine lt_of_le_of_ne (zpowers_le.mpr (subset_closure (by simp))) (fun h => ?_)
    rw [h, cD] at cz
    omega
  have lt2 : D < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun h => ?_)
    rw [h, Subgroup.card_top, P4] at cD
    omega
  refine ⟨iso, cS, idx, by rw [idx]; decide, coset, coatom, zi, ⟨D, rfl, cD, lt1, lt2⟩, ?_⟩
  intro h
  exact lt2.ne (h.2 D lt1)

lemma divisible_top {G : Type*} [Group G] (div : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ y : G, y ^ m = g)
    (H : Subgroup G) (hH : H.index ≠ 0) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨y, hy⟩ := div g (H.index.factorial) (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨k, hk, hle, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH y
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hk hle
  rw [← hy, hd, pow_mul]
  exact H.pow_mem hm _

/-- x.grp.cosets.index.10.solution -/
theorem index10 :
    (∀ (G : Type*) [Group G], (∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ y : G, y ^ m = g) →
      ∀ H : Subgroup G, H.index ≠ 0 → H = ⊤) ∧
    (∀ H : AddSubgroup ℚ, (H.index ≠ 0 → H = ⊤) ∧ H.index ≠ 2) ∧
    (⊤ : AddSubgroup ℚ).index = 1 ∧
    (∀ H : Subgroup ℂˣ, H.index ≠ 0 → H = ⊤) ∧
    (∀ H : AddSubgroup (AddCircle (1 : ℚ)), H.index ≠ 0 → H = ⊤) := by
  have addm : ∀ (A : Type) [AddCommGroup A], (∀ g : A, ∀ m : ℕ, 1 ≤ m → ∃ y : A, m • y = g) →
      ∀ H : AddSubgroup A, H.index ≠ 0 → H = ⊤ := by
    intro A _ div H hH
    have h := divisible_top (G := Multiplicative A) (fun g m hm => by
      obtain ⟨y, hy⟩ := div g.toAdd m hm
      exact ⟨Multiplicative.ofAdd y, hy⟩) (AddSubgroup.toSubgroup H) hH
    exact AddSubgroup.toSubgroup.injective (h.trans (OrderIso.map_top _).symm)
  have q : ∀ g : ℚ, ∀ m : ℕ, 1 ≤ m → ∃ y : ℚ, m • y = g := by
    intro g m hm
    have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact ⟨g / m, by rw [nsmul_eq_mul]; field_simp⟩
  refine ⟨fun G _ => divisible_top, ?_, AddSubgroup.index_top, ?_, ?_⟩
  · intro H
    refine ⟨addm ℚ q H, fun h => ?_⟩
    have := addm ℚ q H (by omega)
    rw [this, AddSubgroup.index_top] at h
    omega
  · refine divisible_top (G := ℂˣ) (fun g m hm => ?_)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (g : ℂ) (by omega : 0 < m)
    have z0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at hz
      exact g.ne_zero hz.symm
    exact ⟨Units.mk0 z z0, Units.ext (by simpa using hz)⟩
  · refine addm _ (fun g m hm => ?_)
    induction g using QuotientAddGroup.induction_on with | H x =>
    obtain ⟨y, hy⟩ := q x m hm
    exact ⟨(y : AddCircle (1 : ℚ)), by rw [← hy]; rfl⟩

/-- The number of prime factors, counted with multiplicity. -/
def Om (n : ℕ) : ℕ := n.primeFactorsList.length

lemma Om_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : Om (a * b) = Om a + Om b := by
  unfold Om
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

lemma two_pow_Om {n : ℕ} (hn : n ≠ 0) : 2 ^ Om n ≤ n := by
  have h := List.pow_card_le_prod n.primeFactorsList 2
    (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)
  rwa [Nat.prod_primeFactorsList hn] at h

lemma Om_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (h : A < B) :
    Om (Nat.card A) + 1 ≤ Om (Nat.card B) := by
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le h.le
  have d0 : d ≠ 0 := by
    intro c; rw [c, mul_zero] at hd; exact Nat.card_pos.ne' hd
  have d1 : d ≠ 1 := by
    intro c
    rw [c, mul_one] at hd
    exact h.ne (Subgroup.eq_of_le_of_card_ge h.le hd.le)
  rw [hd, Om_mul Nat.card_pos.ne' d0]
  have : 0 < Om d := by
    unfold Om
    rw [List.length_pos_iff, Ne, Nat.primeFactorsList_eq_nil]
    omega
  omega

lemma gen_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ s : Finset G, closure (s : Set G) = H ∧ s.card ≤ Om (Nat.card H) := by
  classical
  induction hn : Nat.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hb : H = ⊥
    · exact ⟨∅, by simp [hb], by simp⟩
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    obtain ⟨K, -, hK⟩ := Finite.exists_le_maximal (p := fun K : Subgroup G => K < H)
      (bot_lt_iff_ne_bot.mpr hb)
    have hKH : K < H := hK.prop
    obtain ⟨g, hg, hgK⟩ := SetLike.exists_of_lt hKH
    have card : Nat.card K < n := by
      rw [← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hKH.le) (fun c => ?_)
      exact hKH.ne (Subgroup.eq_of_le_of_card_ge hKH.le c.ge)
    obtain ⟨s, hs, hc⟩ := ih _ card K rfl
    have eq : closure ((insert g s : Finset G) : Set G) = H := by
      have le : closure ((insert g s : Finset G) : Set G) ≤ H := by
        rw [closure_le, Finset.coe_insert]
        rintro x (rfl | hx)
        · exact hg
        · exact hKH.le (hs ▸ subset_closure hx)
      have Kle : K ≤ closure ((insert g s : Finset G) : Set G) := by
        rw [← hs]
        exact closure_mono (by simp)
      by_contra c
      have lt := lt_of_le_of_ne le c
      have := hK.eq_of_le lt Kle
      apply hgK
      rw [this]
      exact subset_closure (by simp)
    refine ⟨insert g s, eq, ?_⟩
    have := Om_lt hKH
    rw [hn] at this
    have := Finset.card_insert_le g s
    omega

/-- x.grp.cosets.index.11.solution -/
theorem index11 :
    (∀ (G : Type*) [Group G] [Finite G] (m : ℕ) (f : Fin (m + 1) → Subgroup G), f 0 = ⊤ →
      StrictAnti f → m ≤ (Nat.card G).primeFactorsList.length ∧
        2 ^ (Nat.card G).primeFactorsList.length ≤ Nat.card G ∧
        (m : ℝ) ≤ Real.logb 2 (Nat.card G)) ∧
    (∀ (G : Type*) [Group G] [Finite G], ∃ s : Finset G, closure (s : Set G) = ⊤ ∧
      s.card ≤ (Nat.card G).primeFactorsList.length ∧ (s.card : ℝ) ≤ Real.logb 2 (Nat.card G)) ∧
    (∀ k : ℕ, Nat.card (Fin k → ZMod 2) = 2 ^ k ∧
      (∃ f : Fin (k + 1) → AddSubgroup (Fin k → ZMod 2),
        (∀ i : Fin (k + 1), f i = AddSubgroup.closure
          (Set.range (fun j : {j : Fin k // (i : ℕ) ≤ (j : ℕ)} => Pi.single j.1 (1 : ZMod 2)))) ∧
        f 0 = ⊤ ∧ StrictAnti f) ∧
      (∀ s : Finset (Fin k → ZMod 2), AddSubgroup.closure (s : Set (Fin k → ZMod 2)) = ⊤ →
        k ≤ s.card)) := by
  have lg : ∀ (N k : ℕ), N ≠ 0 → k ≤ Om N → (k : ℝ) ≤ Real.logb 2 N := by
    intro N k hN hk
    have h : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) hk) (two_pow_Om hN)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hN),
      Real.rpow_natCast]
    exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ m f h0 hf
    have key : ∀ i : Fin (m + 1), Om (Nat.card (f i)) + i.val ≤ Om (Nat.card G) := by
      intro i
      induction i using Fin.induction with
      | zero => rw [h0, Subgroup.card_top]; simp
      | succ i ih =>
        have := Om_lt (hf (Fin.castSucc_lt_succ (i := i)))
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
    have h := key (Fin.last m)
    simp only [Fin.val_last] at h
    have hm : m ≤ Om (Nat.card G) := by omega
    exact ⟨hm, two_pow_Om Nat.card_pos.ne', lg _ _ Nat.card_pos.ne' hm⟩
  · intro G _ _
    obtain ⟨s, hs, hc⟩ := gen_le (⊤ : Subgroup G)
    rw [Subgroup.card_top] at hc
    exact ⟨s, hs, hc, lg _ _ Nat.card_pos.ne' hc⟩
  · intro k
    refine ⟨by simp [Nat.card_eq_fintype_card], ?_, ?_⟩
    · refine ⟨fun i => AddSubgroup.closure
        (Set.range (fun j : {j : Fin k // (i : ℕ) ≤ (j : ℕ)} => Pi.single j.1 (1 : ZMod 2))),
        fun _ => rfl, ?_, ?_⟩
      · rw [eq_top_iff]
        intro x _
        rw [← Finset.univ_sum_single x]
        refine AddSubgroup.sum_mem _ (fun j _ => ?_)
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x j) with h | h
        · rw [h, Pi.single_zero]; exact zero_mem _
        · rw [h]
          exact AddSubgroup.subset_closure ⟨⟨j, by simp⟩, rfl⟩
      · apply Fin.strictAnti_iff_succ_lt.mpr
        intro i
        refine lt_of_le_of_ne (AddSubgroup.closure_mono ?_) (fun h => ?_)
        · rintro _ ⟨⟨j, hj⟩, rfl⟩
          exact ⟨⟨j, by simp only [Fin.val_succ] at hj; simp only [Fin.val_castSucc]; omega⟩, rfl⟩
        · have mem : (Pi.single i 1 : Fin k → ZMod 2) ∈ AddSubgroup.closure
              (Set.range (fun j : {j : Fin k // (i.castSucc : ℕ) ≤ (j : ℕ)} =>
                (Pi.single j.1 1 : Fin k → ZMod 2))) :=
            by
              apply AddSubgroup.subset_closure
              exact ⟨⟨i, by simp⟩, rfl⟩
          rw [← h] at mem
          have le : AddSubgroup.closure
              (Set.range (fun j : {j : Fin k // (i.succ : ℕ) ≤ (j : ℕ)} =>
                Pi.single j.1 (1 : ZMod 2))) ≤
              (Pi.evalAddMonoidHom (fun _ : Fin k => ZMod 2) i).ker := by
            rw [AddSubgroup.closure_le]
            rintro _ ⟨⟨j, hj⟩, rfl⟩
            have : i ≠ j := by
              intro c
              subst c
              simp at hj
            change (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) i = 0
            exact Pi.single_eq_of_ne this _
          have := le mem
          rw [AddMonoidHom.mem_ker] at this
          simp at this
    · intro s hs
      have top : Submodule.span (ZMod 2) (s : Set (Fin k → ZMod 2)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have le : AddSubgroup.closure (s : Set (Fin k → ZMod 2)) ≤
            (Submodule.span (ZMod 2) (s : Set (Fin k → ZMod 2))).toAddSubgroup :=
          (AddSubgroup.closure_le _).mpr Submodule.subset_span
        rw [hs] at le
        exact le (AddSubgroup.mem_top x)
      have h := finrank_span_finset_le_card (R := ZMod 2) s
      unfold Set.finrank at h
      rw [top, finrank_top, Module.finrank_fin_fun] at h
      exact h

/-- x.grp.cosets.index.12.solution -/
theorem index12 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 → ∀ g : G, g ^ 2 ∈ H) ∧
    (∀ H : AddSubgroup ℤ, H.index = 2 ↔ H = AddSubgroup.zmultiples 2) ∧
    (∃ A B C : AddSubgroup (ℤ × ℤ),
      (∀ p : ℤ × ℤ, p ∈ A ↔ Even p.1) ∧ (∀ p : ℤ × ℤ, p ∈ B ↔ Even p.2) ∧
      (∀ p : ℤ × ℤ, p ∈ C ↔ Even (p.1 + p.2)) ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      ∀ H : AddSubgroup (ℤ × ℤ), H.index = 2 ↔ H = A ∨ H = B ∨ H = C) ∧
    (let i : QuaternionGroup 2 := QuaternionGroup.a 1;
     let j : QuaternionGroup 2 := QuaternionGroup.xa 0;
     let k : QuaternionGroup 2 := i * j;
     Nat.card (QuaternionGroup 2) = 8 ∧ i * i = j * j ∧ j * j = k * k ∧ k * k = i * j * k ∧
       i * i ≠ 1 ∧
       zpowers i ≠ zpowers j ∧ zpowers i ≠ zpowers k ∧ zpowers j ≠ zpowers k ∧
       ∀ H : Subgroup (QuaternionGroup 2),
         H.index = 2 ↔ H = zpowers i ∨ H = zpowers j ∨ H = zpowers k) := by
  refine ⟨fun G _ H h g => Subgroup.sq_mem_of_index_two h g, ?_, ?_, ?_⟩
  · intro H
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := int_sub H
      rw [Int.index_zmultiples] at h
      rcases Int.natAbs_eq n with e | e <;> rw [h] at e <;> subst e
      · rfl
      · exact AddSubgroup.zmultiples_neg
    · rintro rfl
      simp [Int.index_zmultiples]
  · let f1 : ℤ × ℤ →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)
    let f2 : ℤ × ℤ →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd ℤ ℤ)
    have ev : ∀ n : ℤ, (n : ZMod 2) = 0 ↔ Even n := fun n => by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; rfl
    have mA : ∀ p : ℤ × ℤ, p ∈ f1.ker ↔ Even p.1 := fun p => ev p.1
    have mB : ∀ p : ℤ × ℤ, p ∈ f2.ker ↔ Even p.2 := fun p => ev p.2
    have mC : ∀ p : ℤ × ℤ, p ∈ (f1 + f2).ker ↔ Even (p.1 + p.2) := fun p => by
      rw [← ev, Int.cast_add]; rfl
    have idx : ∀ f : ℤ × ℤ →+ ZMod 2, Function.Surjective f → f.ker.index = 2 := by
      intro f hf
      rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf]
      simp
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have sur : ∀ f : ℤ × ℤ →+ ZMod 2, (∃ p, f p = 1) → Function.Surjective f := by
      intro f ⟨p, hp⟩ a
      rcases two a with h | h
      · exact ⟨0, by rw [map_zero, h]⟩
      · exact ⟨p, by rw [hp, h]⟩
    refine ⟨f1.ker, f2.ker, (f1 + f2).ker, mA, mB, mC, ?_, ?_, ?_, ?_⟩
    · intro h
      have := (mA (0, 1)).mpr (by simp)
      rw [h, mB] at this
      simp at this
    · intro h
      have := (mA (0, 1)).mpr (by simp)
      rw [h, mC] at this
      simp at this
    · intro h
      have := (mB (1, 0)).mpr (by simp)
      rw [h, mC] at this
      simp at this
    intro H
    constructor
    · intro h
      have dbl : ∀ q : ℤ × ℤ, (2 : ℤ) • q ∈ H := by
        intro q
        have := AddSubgroup.two_smul_mem_of_index_two h q
        rwa [show (2 : ℤ) • q = (2 : ℕ) • q from natCast_zsmul q 2]
      have red : ∀ p : ℤ × ℤ, p ∈ H ↔ (p.1 % 2, p.2 % 2) ∈ H := by
        intro p
        have e : p = (2 : ℤ) • (p.1 / 2, p.2 / 2) + (p.1 % 2, p.2 % 2) := by
          ext <;> simp <;> omega
        conv_lhs => rw [e]
        exact H.add_mem_cancel_left (dbl _)
      have h10 : ((1, 0) : ℤ × ℤ) ∈ H → ((0, 1) : ℤ × ℤ) ∈ H → False := by
        intro a b
        have : H = ⊤ := by
          rw [eq_top_iff]
          intro p _
          have e : p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • ((0, 1) : ℤ × ℤ) := by
            ext <;> simp
          rw [e]
          exact H.add_mem (H.zsmul_mem a _) (H.zsmul_mem b _)
        rw [this, AddSubgroup.index_top] at h
        omega
      have h11 : ((1, 1) : ℤ × ℤ) ∈ H ↔ (((1, 0) : ℤ × ℤ) ∈ H ↔ ((0, 1) : ℤ × ℤ) ∈ H) := by
        have := AddSubgroup.add_mem_iff_of_index_two h (a := ((1, 0) : ℤ × ℤ)) (b := (0, 1))
        simpa using this
      have h00 : ((0, 0) : ℤ × ℤ) ∈ H := H.zero_mem
      have cases2 : ∀ n : ℤ, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
      have ee : ∀ n : ℤ, Even n ↔ n % 2 = 0 := fun n => Int.even_iff
      by_cases a : ((1, 0) : ℤ × ℤ) ∈ H
      · have b : ((0, 1) : ℤ × ℤ) ∉ H := fun b => h10 a b
        have c : ((1, 1) : ℤ × ℤ) ∉ H := fun c => b ((h11.mp c).mp a)
        refine Or.inr (Or.inl ?_)
        ext p
        rw [red, mB, ee]
        rcases cases2 p.1 with u | u <;> rcases cases2 p.2 with v | v <;> rw [u, v] <;>
          simp only [h00, a, b, c, one_ne_zero]
      · by_cases b : ((0, 1) : ℤ × ℤ) ∈ H
        · have c : ((1, 1) : ℤ × ℤ) ∉ H := fun c => a ((h11.mp c).mpr b)
          refine Or.inl ?_
          ext p
          rw [red, mA, ee]
          rcases cases2 p.1 with u | u <;> rcases cases2 p.2 with v | v <;> rw [u, v] <;>
            simp only [h00, a, b, c, one_ne_zero]
        · have c : ((1, 1) : ℤ × ℤ) ∈ H := h11.mpr (iff_of_false a b)
          refine Or.inr (Or.inr ?_)
          ext p
          rw [red, mC, ee, Int.add_emod]
          rcases cases2 p.1 with u | u <;> rcases cases2 p.2 with v | v <;> rw [u, v] <;>
            simp [a, b, c, h00]
    · rintro (rfl | rfl | rfl)
      · exact idx _ (sur _ ⟨(1, 0), by simp [f1]⟩)
      · exact idx _ (sur _ ⟨(0, 1), by simp [f2]⟩)
      · exact idx _ (sur _ ⟨(1, 0), by simp [f1, f2]⟩)
  · intro i j k
    have card : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have oi : orderOf i = 4 := QuaternionGroup.orderOf_a_one
    have oj : orderOf j = 4 := QuaternionGroup.orderOf_xa 0
    have k3 : k = QuaternionGroup.xa 3 := by decide
    have ok : orderOf k = 4 := by rw [k3]; exact QuaternionGroup.orderOf_xa 3
    have zc : ∀ x : QuaternionGroup 2, orderOf x = 4 → (zpowers x).index = 2 := by
      intro x hx
      have := (zpowers x).card_mul_index
      rw [Nat.card_zpowers, hx, card] at this
      omega
    have mem : ∀ x y : QuaternionGroup 2, orderOf x = 4 → y ∈ zpowers x →
        ∃ n : Fin 4, x ^ (n : ℕ) = y := by
      intro x y hx hy
      have fo : IsOfFinOrder x := isOfFinOrder_of_finite x
      rw [← fo.mem_powers_iff_mem_zpowers, fo.mem_powers_iff_mem_range_orderOf, hx] at hy
      obtain ⟨n, hn, e⟩ := Finset.mem_image.mp hy
      exact ⟨⟨n, Finset.mem_range.mp hn⟩, e⟩
    have ne : ∀ x y : QuaternionGroup 2, orderOf x = 4 → (∀ n : Fin 4, x ^ (n : ℕ) ≠ y) →
        zpowers x ≠ zpowers y := by
      intro x y hx hn h
      have : y ∈ zpowers x := h ▸ mem_zpowers y
      obtain ⟨n, e⟩ := mem x y hx this
      exact hn n e
    refine ⟨card, by decide, by decide, by decide, by decide,
      ne i j oi (by decide), ne i k oi (by decide), ne j k oj (by decide), fun H => ?_⟩
    constructor
    · intro h
      have cH : Nat.card H = 4 := by
        have := H.card_mul_index
        rw [h, card] at this
        omega
      have ex : ∃ x ∈ H, x ≠ 1 ∧ x ≠ QuaternionGroup.a 2 := by
        by_contra c
        push Not at c
        have : H ≤ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) := by
          intro x hx
          by_cases h1 : x = 1
          · rw [h1]; exact one_mem _
          · rw [c x hx h1]; exact mem_zpowers _
        have le := Subgroup.card_le_of_le this
        have o2 : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
          orderOf_eq_prime (by decide) (by decide)
        rw [cH, Nat.card_zpowers, o2] at le
        omega
      obtain ⟨x, hx, h1, h2⟩ := ex
      have all : ∀ x : QuaternionGroup 2, x ≠ 1 → x ≠ QuaternionGroup.a 2 →
          x = i ∨ x = i⁻¹ ∨ x = j ∨ x = j⁻¹ ∨ x = k ∨ x = k⁻¹ := by decide
      have eq : ∀ y : QuaternionGroup 2, orderOf y = 4 → y ∈ H → H = zpowers y := by
        intro y hy hm
        refine (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hm) ?_).symm
        rw [Nat.card_zpowers, hy, cH]
      rcases all x h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (eq i oi hx)
      · exact Or.inl (eq i oi (by simpa using H.inv_mem hx))
      · exact Or.inr (Or.inl (eq j oj hx))
      · exact Or.inr (Or.inl (eq j oj (by simpa using H.inv_mem hx)))
      · exact Or.inr (Or.inr (eq k ok hx))
      · exact Or.inr (Or.inr (eq k ok (by simpa using H.inv_mem hx)))
    · rintro (rfl | rfl | rfl)
      · exact zc i oi
      · exact zc j oj
      · exact zc k ok

lemma coset_count {G : Type*} [Group G] (H : Subgroup G) (g : G) (k : ℕ)
    (h : IsLeast {k : ℕ | 1 ≤ k ∧ g ^ k ∈ H} k) :
    Nat.card (Set.range (fun n : ℕ => ((g ^ n : G) : G ⧸ H))) = k := by
  obtain ⟨⟨k1, hk⟩, least⟩ := h
  let f : Fin k → G ⧸ H := fun i => ((g ^ (i : ℕ) : G) : G ⧸ H)
  have range : Set.range (fun n : ℕ => ((g ^ n : G) : G ⧸ H)) = Set.range f := by
    apply le_antisymm
    · rintro _ ⟨n, rfl⟩
      refine ⟨⟨n % k, Nat.mod_lt _ (by omega)⟩, QuotientGroup.eq.mpr ?_⟩
      have e : g ^ n = g ^ (n % k) * (g ^ k) ^ (n / k) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [e, inv_mul_cancel_left]
      exact H.pow_mem hk _
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have inj : Function.Injective f := by
    have key : ∀ a b : Fin k, a.val < b.val → f a ≠ f b := by
      intro a b hab e
      have m := QuotientGroup.eq.mp e
      have : (g ^ (a : ℕ))⁻¹ * g ^ (b : ℕ) = g ^ (b.val - a.val) := by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hab.le]
      rw [this] at m
      have := least (a := b.val - a.val) ⟨by omega, m⟩
      omega
    intro a b e
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd e (key a b h)
    · exact Fin.ext h
    · exact absurd e.symm (key b a h)
  rw [range, Nat.card_range_of_injective inj, Nat.card_fin]

/-- x.grp.cosets.index.13.solution -/
theorem index13 :
    let H : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4);
    let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3;
    let b : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3;
    let c : Equiv.Perm (Fin 4) := finRotate 4;
    H.index = 4 ∧
    (a 0 = 1 ∧ a 1 = 3 ∧ a 3 = 0 ∧ a 2 = 2) ∧ (b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 3 ∧ b 3 = 2) ∧
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ c 3 = 0) ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ a ^ k ∈ H} 3 ∧ a ^ 4 ∉ H ∧ a ^ 3 = 1 ∧ a ^ 4 = a ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ b ^ k ∈ H} 2 ∧ b ^ 4 ∈ H ∧ b ^ 4 = 1 ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ c ^ k ∈ H} 4 ∧ c ^ 4 ∈ H ∧ c ^ 4 = 1 ∧
    (∀ g ∈ ({a, b, c} : Set (Equiv.Perm (Fin 4))), ∀ k : ℕ,
      IsLeast {k : ℕ | 1 ≤ k ∧ g ^ k ∈ H} k →
        k ≤ H.index ∧ Nat.card (Set.range (fun n : ℕ => ((g ^ n : Equiv.Perm (Fin 4)) :
          Equiv.Perm (Fin 4) ⧸ H))) = k) := by
  intro H a b c
  have memH : ∀ σ : Equiv.Perm (Fin 4), σ ∈ H ↔ σ 3 = 3 := fun σ => Iff.rfl
  have idx : H.index = 4 := index08.2.2.1
  have least : ∀ (g : Equiv.Perm (Fin 4)) (k : ℕ), 1 ≤ k → (g ^ k) 3 = 3 →
      (∀ m : Fin k, 1 ≤ m.val → (g ^ m.val) 3 ≠ 3) → IsLeast {k : ℕ | 1 ≤ k ∧ g ^ k ∈ H} k := by
    intro g k h1 h2 h3
    refine ⟨⟨h1, h2⟩, fun m hm => ?_⟩
    by_contra c
    exact h3 ⟨m, by omega⟩ hm.1 hm.2
  have la := least a 3 (by norm_num) (by decide) (by decide)
  have lb := least b 2 (by norm_num) (by decide) (by decide)
  have lc := least c 4 (by norm_num) (by decide) (by decide)
  refine ⟨idx, by decide, by decide, by decide, la, ?_, by decide, by decide, lb, ?_, by decide,
    lc, ?_, by decide, ?_⟩
  · rw [memH]; decide
  · rw [memH]; decide
  · rw [memH]; decide
  · intro g hg k hk
    refine ⟨?_, coset_count H g k hk⟩
    rw [idx]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · rw [hk.unique la]; norm_num
    · rw [hk.unique lb]; norm_num
    · rw [hk.unique lc]

/-- x.grp.cosets.index.16.solution -/
theorem index16 :
    (∀ (G : Type*) [Group G] (X : Finset G), Subgroup.closure (X : Set G) = ⊤ → ∀ H : Subgroup G,
      H.index ≠ 0 → H.FG ∧
        (∃ S : Finset H, Subgroup.closure (S : Set H) = ⊤ ∧ S.card ≤ H.index * X.card) ∧
        (∃ S : Finset H, Subgroup.closure (S : Set H) = ⊤ ∧ S.card ≤ 2 * H.index * X.card)) ∧
    (∀ (G : Type*) [Group G] (X : Set G), Subgroup.closure X = ⊤ → ∀ (H : Subgroup G) (rep : G → G),
      (∀ g, (rep g)⁻¹ * g ∈ H) → (∀ g g', g⁻¹ * g' ∈ H → rep g = rep g') → rep 1 = 1 →
      let R : Set G := {r | ∃ y, (y ∈ X ∨ y⁻¹ ∈ X) ∧ ∃ t ∈ Set.range rep,
        r = (rep (y * t))⁻¹ * y * t};
      let RX : Set G := {r | ∃ x ∈ X, ∃ t ∈ Set.range rep, r = (rep (x * t))⁻¹ * x * t};
      R = RX ∪ RX⁻¹ ∧ Subgroup.closure R = H ∧ Subgroup.closure RX = H) ∧
    ((({1, -1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)).image
        (fun p => -((p.1 + p.2) % 2) + p.1 + p.2) = {-2, 0, 2} ∧
      (({1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)).image
        (fun p => -((p.1 + p.2) % 2) + p.1 + p.2) = {0, 2}) ∧
    (∃ (G : Type) (_ : Group G) (a b : G) (N : Subgroup G),
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ ¬ Group.FG N) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro G _ X hX H hH
    have : H.FiniteIndex := ⟨hH⟩
    obtain ⟨T, hc, hT⟩ := Subgroup.exists_finset_card_le_mul H hX
    refine ⟨?_, ⟨T, hT, hc⟩, ⟨T, hT, hc.trans ?_⟩⟩
    · exact (Group.fg_iff_subgroup_fg H).mp (Group.fg_iff.mpr ⟨T, hT, T.finite_toSet⟩)
    · exact Nat.mul_le_mul_right _ (by omega)
  · intro G _ X hX H rep hmem hsame h1 R RX
    have repH : ∀ g, g⁻¹ * rep g ∈ H := fun g => by
      have := H.inv_mem (hmem g); simpa using this
    have idem : ∀ t ∈ Set.range rep, rep t = t := by
      rintro _ ⟨g, rfl⟩
      exact (hsame _ _ (hmem g))
    have back : ∀ x : G, ∀ t ∈ Set.range rep, rep (x * rep (x⁻¹ * t)) = t := by
      intro x t ht
      conv_rhs => rw [← idem t ht]
      apply hsame
      have := hmem (x⁻¹ * t)
      simpa [mul_assoc] using this
    have fwd : ∀ x : G, ∀ s ∈ Set.range rep, rep (x⁻¹ * rep (x * s)) = s := by
      intro x s hs
      have := back x⁻¹ s hs
      rwa [inv_inv] at this
    have inv1 : ∀ x : G, ∀ t ∈ Set.range rep,
        (rep (x⁻¹ * t))⁻¹ * x⁻¹ * t =
          ((rep (x * rep (x⁻¹ * t)))⁻¹ * x * rep (x⁻¹ * t))⁻¹ := by
      intro x t ht
      rw [back x t ht]
      group
    have RXR : RX ⊆ R := by
      rintro r ⟨x, hx, t, ht, rfl⟩
      exact ⟨x, Or.inl hx, t, ht, rfl⟩
    have RXH : RX ⊆ H := by
      rintro r ⟨x, _, t, _, rfl⟩
      simpa [mul_assoc] using hmem (x * t)
    have RR : R = RX ∪ RX⁻¹ := by
      apply Set.Subset.antisymm
      · rintro r ⟨y, hy | hy, t, ht, rfl⟩
        · exact Or.inl ⟨y, hy, t, ht, rfl⟩
        · refine Or.inr ?_
          rw [Set.mem_inv]
          refine ⟨y⁻¹, hy, rep (y * t), ⟨_, rfl⟩, ?_⟩
          have := inv1 y⁻¹ t ht
          rw [inv_inv] at this
          rw [this, inv_inv]
      · rintro r (h | h)
        · exact RXR h
        · rw [Set.mem_inv] at h
          obtain ⟨x, hx, s, hs, e⟩ := h
          refine ⟨x⁻¹, Or.inr (by simpa using hx), rep (x * s), ⟨_, rfl⟩, ?_⟩
          have := inv1 x (rep (x * s)) ⟨_, rfl⟩
          rw [fwd x s hs] at this
          rw [fwd x s hs, this, ← e, inv_inv]
    have genX : Subgroup.closure RX = H := by
      apply le_antisymm ((Subgroup.closure_le H).mpr RXH)
      let K := Subgroup.closure RX
      let U : G → Prop := fun g => ∃ t ∈ Set.range rep, ∃ k ∈ K, g = t * k
      have left : ∀ x ∈ X, ∀ g, U g → U (x * g) := by
        rintro x hx _ ⟨t, ht, k, hk, rfl⟩
        refine ⟨rep (x * t), ⟨_, rfl⟩, ((rep (x * t))⁻¹ * x * t) * k,
          K.mul_mem (Subgroup.subset_closure ⟨x, hx, t, ht, rfl⟩) hk, by group⟩
      have linv : ∀ x ∈ X, ∀ g, U g → U (x⁻¹ * g) := by
        rintro x hx _ ⟨t, ht, k, hk, rfl⟩
        have m : (rep (x * rep (x⁻¹ * t)))⁻¹ * x * rep (x⁻¹ * t) ∈ K :=
          Subgroup.subset_closure ⟨x, hx, _, ⟨_, rfl⟩, rfl⟩
        refine ⟨rep (x⁻¹ * t), ⟨_, rfl⟩,
          ((rep (x * rep (x⁻¹ * t)))⁻¹ * x * rep (x⁻¹ * t))⁻¹ * k,
          K.mul_mem (K.inv_mem m) hk, ?_⟩
        rw [back x t ht]
        group
      have all : ∀ g : G, U g := by
        intro g
        have hg : g ∈ Subgroup.closure X := by rw [hX]; trivial
        induction hg using Subgroup.closure_induction_left with
        | one => exact ⟨1, ⟨1, h1⟩, 1, K.one_mem, (mul_one 1).symm⟩
        | mul_left x hx y _ ih => exact left x hx y ih
        | inv_mul_cancel x hx y _ ih => exact linv x hx y ih
      intro h hh
      obtain ⟨t, ht, k, hk, e⟩ := all h
      have tH : t ∈ H := by
        have : t = h * k⁻¹ := by rw [e, mul_inv_cancel_right]
        rw [this]
        exact H.mul_mem hh (H.inv_mem ((Subgroup.closure_le H).mpr RXH hk))
      have t1 : t = 1 := by
        rw [← idem t ht, ← h1]
        apply hsame
        simpa using H.inv_mem tH
      rw [e, t1, one_mul]
      exact hk
    refine ⟨RR, ?_, genX⟩
    rw [RR, Subgroup.closure_union, Subgroup.closure_inv, sup_idem, genX]
  · obtain ⟨G, i, a, b, N, _, h, hN, _⟩ :=
      Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Finitary.exampleGroup
    exact ⟨G, i, a, b, N, h, hN⟩

section Lattice

variable {n : ℕ}

/-- The linear form with coefficients `a`, read modulo `p`. -/
def phi (p : ℕ) (a : Fin n → ZMod p) : (Fin n → ℤ) →+ ZMod p where
  toFun x := ∑ i, a i * (x i : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

lemma phi_single (p : ℕ) (a : Fin n → ZMod p) (i : Fin n) : phi p a (Pi.single i 1) = a i := by
  change ∑ j, a j * ((Pi.single i 1 : Fin n → ℤ) j : ZMod p) = a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma phi_ext (p : ℕ) (f : (Fin n → ℤ) →+ ZMod p) :
    f = phi p (fun i => f (Pi.single i 1)) := by
  apply AddMonoidHom.functions_ext
  intro i x
  have e : (Pi.single i x : Fin n → ℤ) = x • Pi.single i 1 := by
    rw [← Pi.single_smul]; simp
  rw [e, map_zsmul, map_zsmul, phi_single]

lemma phi_surj (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) (ha : a ≠ 0) :
    Function.Surjective (phi p a) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  intro c
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (c * (a i)⁻¹)
  refine ⟨m • Pi.single i 1, ?_⟩
  rw [map_zsmul, phi_single, zsmul_eq_mul, hm, mul_assoc, inv_mul_cancel₀ hi, mul_one]

lemma phi_index (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) (ha : a ≠ 0) :
    (phi p a).ker.index = p := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (phi_surj p a ha)]
  simp

lemma phi_onto (p : ℕ) [Fact p.Prime] (H : AddSubgroup (Fin n → ℤ)) (h : H.index = p) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ (phi p a).ker = H := by
  have hp : p.Prime := Fact.out
  have c : Nat.card ((Fin n → ℤ) ⧸ H) = p := h
  have : IsAddCyclic ((Fin n → ℤ) ⧸ H) := isAddCyclic_of_prime_card c
  let e : ((Fin n → ℤ) ⧸ H) ≃+ ZMod p :=
    addEquivOfAddCyclicCardEq (by rw [c, Nat.card_zmod])
  let f : (Fin n → ℤ) →+ ZMod p := e.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  have hf : f.ker = H := by
    ext x
    simp [f]
  have he := phi_ext p f
  refine ⟨_, ?_, by rw [← he, hf]⟩
  intro z
  have : f.ker = ⊤ := by
    rw [he, z]
    ext x
    simp [phi]
  rw [hf] at this
  rw [this, AddSubgroup.index_top] at h
  exact hp.one_lt.ne h

lemma phi_eq_iff (p : ℕ) [Fact p.Prime] (a b : Fin n → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    (phi p a).ker = (phi p b).ker ↔ ∃ c : (ZMod p)ˣ, b = c • a := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨x, hx⟩ := phi_surj p a ha 1
    have key : ∀ y, phi p b y = phi p b x * phi p a y := by
      intro y
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (phi p a y)
      have : y - m • x ∈ (phi p a).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hx, zsmul_eq_mul, mul_one, hm, sub_self]
      rw [h, AddMonoidHom.mem_ker, map_sub, map_zsmul, sub_eq_zero] at this
      rw [this, zsmul_eq_mul, hm, mul_comm]
    have e : ∀ j, b j = phi p b x * a j := fun j => by
      have := key (Pi.single j 1)
      rwa [phi_single, phi_single] at this
    have c0 : phi p b x ≠ 0 := by
      intro z
      apply hb
      funext j
      rw [e j, z, zero_mul, Pi.zero_apply]
    exact ⟨Units.mk0 _ c0, funext e⟩
  · rintro ⟨c, rfl⟩
    ext x
    have : phi p (c • a) x = (c : ZMod p) * phi p a x := by
      change ∑ i, ((c : ZMod p) * a i) * (x i : ZMod p) = c * ∑ i, a i * (x i : ZMod p)
      rw [Finset.mul_sum]
      simp [mul_assoc]
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, this, Units.mul_right_eq_zero]

lemma count (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card {H : AddSubgroup (Fin n → ℤ) // H.index = p} * (p - 1) = p ^ n - 1 := by
  classical
  have hp : p.Prime := Fact.out
  let F : {a : Fin n → ZMod p // a ≠ 0} → {H : AddSubgroup (Fin n → ℤ) // H.index = p} :=
    fun a => ⟨(phi p a.1).ker, phi_index p a.1 a.2⟩
  have Fs : Function.Surjective F := by
    rintro ⟨H, h⟩
    obtain ⟨a, ha, e⟩ := phi_onto p H h
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  have : Finite {H : AddSubgroup (Fin n → ℤ) // H.index = p} := Finite.of_surjective F Fs
  have := Fintype.ofFinite {H : AddSubgroup (Fin n → ℤ) // H.index = p}
  have fib : ∀ H, Fintype.card {a // F a = H} = p - 1 := by
    intro H
    obtain ⟨⟨a, ha⟩, rfl⟩ := Fs H
    have cne : ∀ c : (ZMod p)ˣ, c • a ≠ 0 := by
      intro c z
      exact ha (smul_left_cancel c (z.trans (smul_zero c).symm))
    let g : (ZMod p)ˣ → {b // F b = F ⟨a, ha⟩} := fun c =>
      ⟨⟨c • a, cne c⟩, Subtype.ext ((phi_eq_iff p a _ ha (cne c)).mpr ⟨c, rfl⟩).symm⟩
    have gb : Function.Bijective g := by
      constructor
      · intro c d e
        have e' : c • a = d • a := congrArg (fun b => b.1.1) e
        obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
        have := congrFun e' i
        exact Units.ext (mul_right_cancel₀ hi this)
      · rintro ⟨⟨b, hb⟩, e⟩
        have e' : (phi p b).ker = (phi p a).ker := congrArg Subtype.val e
        obtain ⟨c, hc⟩ := (phi_eq_iff p a b ha hb).mp e'.symm
        exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
    rw [← Fintype.card_of_bijective gb, ZMod.card_units]
  have tot := Fintype.card_congr (Equiv.sigmaFiberEquiv F)
  rw [Fintype.card_sigma, Finset.sum_congr rfl (fun H _ => fib H), Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at tot
  rw [Nat.card_eq_fintype_card, tot, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

end Lattice

lemma mem_even {n : ℕ} (a : Fin n → ZMod 2) (x : Fin n → ℤ) :
    x ∈ (phi 2 a).ker ↔ Even (∑ i, ((a i).val : ℤ) * x i) := by
  have e : ((∑ i, ((a i).val : ℤ) * x i : ℤ) : ZMod 2) = phi 2 a x := by
    change _ = ∑ i, a i * (x i : ZMod 2)
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [AddMonoidHom.mem_ker, ← e, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  rfl

/-- x.grp.cosets.index.17.solution -/
theorem index17 :
    -- (p^n - 1)/(p - 1) is also the number of lines through 0 in F_p^n
    (∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      Nat.card {L : Submodule (ZMod p) (Fin n → ZMod p) // Module.finrank (ZMod p) L = 1}
        = (p ^ n - 1) / (p - 1)) ∧
    (∀ n : ℕ, Nat.card {H : AddSubgroup (Fin n → ℤ) // H.index = 2} = 2 ^ n - 1) ∧
    (Nat.card {H : AddSubgroup (Fin 1 → ℤ) // H.index = 2} = 1 ∧
      Nat.card {H : AddSubgroup (Fin 2 → ℤ) // H.index = 2} = 3 ∧
      Nat.card {H : AddSubgroup (Fin 3 → ℤ) // H.index = 2} = 7) ∧
    (∀ (n : ℕ) (H : AddSubgroup (Fin n → ℤ)), H.index = 2 ↔
      ∃ a : Fin n → ZMod 2, a ≠ 0 ∧ ∀ x : Fin n → ℤ, x ∈ H ↔ Even (∑ i, ((a i).val : ℤ) * x i)) ∧
    (∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      Nat.card {H : AddSubgroup (Fin n → ℤ) // H.index = p} = (p ^ n - 1) / (p - 1)) ∧
    Nat.card {H : AddSubgroup (Fin 2 → ℤ) // H.index = 3} = 4 ∧
    (∀ (n : ℕ) (a a' : Fin n → ZMod 2), a ≠ 0 → a' ≠ 0 →
      (∀ x : Fin n → ℤ, Even (∑ i, ((a i).val : ℤ) * x i) ↔ Even (∑ i, ((a' i).val : ℤ) * x i)) →
        a = a') ∧
    (∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      (∀ H : AddSubgroup (Fin n → ℤ), H.index = p ↔
        ∃ a : Fin n → ZMod p, a ≠ 0 ∧ H = (phi p a).ker) ∧
      (∀ a a' : Fin n → ZMod p, a ≠ 0 → a' ≠ 0 →
        ((phi p a).ker = (phi p a').ker ↔ ∃ c : (ZMod p)ˣ, a' = c • a))) := by
  refine ⟨fun p hp n => ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    rw [← Nat.card_congr (Projectivization.equivSubmodule (ZMod p) (Fin n → ZMod p)),
      Projectivization.card_of_finrank (ZMod p) (Fin n → ZMod p) (n := n)
        (Module.finrank_fin_fun _), Nat.card_zmod, Nat.geomSum_eq hp.two_le]
  have gen : ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      Nat.card {H : AddSubgroup (Fin n → ℤ) // H.index = p} = (p ^ n - 1) / (p - 1) := by
    intro p hp n
    have : Fact p.Prime := ⟨hp⟩
    rw [← count p n, Nat.mul_div_cancel]
    have := hp.one_lt
    omega
  have two : ∀ n : ℕ, Nat.card {H : AddSubgroup (Fin n → ℤ) // H.index = 2} = 2 ^ n - 1 := by
    intro n
    rw [gen 2 Nat.prime_two n]
    simp
  refine ⟨two, ⟨by rw [two]; rfl, by rw [two]; rfl, by rw [two]; rfl⟩, ?_, gen,
    by norm_num [gen 3 Nat.prime_three], ?_, ?_⟩
  rotate_left
  · intro n a a' ha ha' h
    have mem2 : ∀ (a : Fin n → ZMod 2) (x : Fin n → ℤ),
        x ∈ (phi 2 a).ker ↔ Even (∑ i, ((a i).val : ℤ) * x i) := mem_even
    have e : (phi 2 a).ker = (phi 2 a').ker := by
      ext x; rw [mem2, mem2, h]
    obtain ⟨c, hc⟩ := (phi_eq_iff 2 a a' ha ha').mp e
    have : c = 1 := Subsingleton.elim _ _
    rw [hc, this, one_smul]
  · intro p hp n
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun H => ⟨fun h => ?_, ?_⟩, fun a a' ha ha' => phi_eq_iff p a a' ha ha'⟩
    · obtain ⟨a, ha, e⟩ := phi_onto p H h
      exact ⟨a, ha, e.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact phi_index p a ha
  intro n H
  have mem : ∀ (a : Fin n → ZMod 2) (x : Fin n → ℤ),
      x ∈ (phi 2 a).ker ↔ Even (∑ i, ((a i).val : ℤ) * x i) := mem_even
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := phi_onto 2 H h
    exact ⟨a, ha, fun x => by rw [← e, mem]⟩
  · rintro ⟨a, ha, e⟩
    have : H = (phi 2 a).ker := by
      ext x; rw [e, mem]
    rw [this, phi_index 2 a ha]

/-- x.grp.cosets.index.18.solution -/
theorem index18 (a b c d : ℤ) :
    let L : AddSubgroup (ℤ × ℤ) := AddSubgroup.closure {(a, b), (c, d)};
    (a * d - b * c ≠ 0 →
      (∃ g β δ : ℤ, 0 < g ∧ 0 < δ ∧ g * δ = |a * d - b * c| ∧
        L = AddSubgroup.closure {(g, β), (0, δ)} ∧
        ∀ p : ℤ × ℤ, ∃! r : ℤ × ℤ,
          (0 ≤ r.1 ∧ r.1 < g ∧ 0 ≤ r.2 ∧ r.2 < δ) ∧ p - r ∈ L) ∧
      (L.index : ℤ) = |a * d - b * c|) ∧
    (a * d - b * c = 0 → L.index = 0) := by
  intro L
  have memL : ∀ q : ℤ × ℤ, q ∈ L ↔ ∃ m n : ℤ, q = (m * a + n * c, m * b + n * d) := by
    intro q
    rw [AddSubgroup.mem_closure_pair]
    constructor
    · rintro ⟨m, n, h⟩
      exact ⟨m, n, by rw [← h]; simp [smul_eq_mul]⟩
    · rintro ⟨m, n, h⟩
      exact ⟨m, n, by rw [h]; simp [smul_eq_mul]⟩
  constructor
  · intro hdet
    set g : ℤ := (Int.gcd a c : ℤ) with hg
    have g0 : 0 < g := by
      have : Int.gcd a c ≠ 0 := by
        intro h
        obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp h
        apply hdet; rw [h1, h2]; ring
      omega
    obtain ⟨a', ha⟩ : g ∣ a := Int.gcd_dvd_left a c
    obtain ⟨c', hc⟩ : g ∣ c := Int.gcd_dvd_right a c
    set s := Int.gcdA a c with hs
    set t := Int.gcdB a c with ht
    have bez : g = a * s + c * t := Int.gcd_eq_gcd_ab a c
    have uni : s * a' + t * c' = 1 := by
      have : g * (s * a' + t * c') = g * 1 := by
        linear_combination (-1 : ℤ) * bez - s * ha - t * hc
      exact mul_left_cancel₀ g0.ne' this
    set β := s * b + t * d with hβ
    set e := a' * d - c' * b with he
    have det : a * d - b * c = g * e := by
      rw [he]; linear_combination d * ha - b * hc
    have e0 : e ≠ 0 := by
      intro h; apply hdet; rw [det, h, mul_zero]
    set δ := |e| with hδ
    have δ0 : 0 < δ := abs_pos.mpr e0
    have prod : g * δ = |a * d - b * c| := by
      rw [det, abs_mul, abs_of_pos g0]
    obtain ⟨u, hu1, hu2⟩ : ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ δ = u * e := by
      rcases abs_choice e with h | h
      · exact ⟨1, Or.inl rfl, by rw [hδ, h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [hδ, h]; ring⟩
    have uu : u * u = 1 := by rcases hu1 with h | h <;> rw [h] <;> norm_num
    have memT : ∀ q : ℤ × ℤ, q ∈ L ↔ ∃ m n : ℤ, q = (m * g, m * β + n * δ) := by
      intro q
      rw [memL]
      constructor
      · rintro ⟨m, n, h⟩
        refine ⟨m * a' + n * c', u * (-m * t + n * s), ?_⟩
        rw [h, hu2]
        refine Prod.ext ?_ ?_
        · change m * a + n * c = (m * a' + n * c') * g
          linear_combination m * ha + n * hc
        · change m * b + n * d = (m * a' + n * c') * β + u * (-m * t + n * s) * (u * e)
          rw [hβ, he]
          linear_combination -(m * b + n * d) * uni
            - (-m * t + n * s) * (a' * d - c' * b) * uu
      · rintro ⟨m, n, h⟩
        refine ⟨m * s - n * u * c', m * t + n * u * a', ?_⟩
        rw [h, hu2]
        refine Prod.ext ?_ ?_
        · change m * g = (m * s - n * u * c') * a + (m * t + n * u * a') * c
          linear_combination m * bez + n * u * c' * ha - n * u * a' * hc
        · change m * β + n * (u * e) = (m * s - n * u * c') * b + (m * t + n * u * a') * d
          rw [hβ, he]; ring
    have tri : L = AddSubgroup.closure {(g, β), (0, δ)} := by
      ext q
      rw [memT, AddSubgroup.mem_closure_pair]
      constructor
      · rintro ⟨m, n, h⟩
        exact ⟨m, n, by rw [h]; simp [smul_eq_mul]⟩
      · rintro ⟨m, n, h⟩
        exact ⟨m, n, by rw [← h]; simp [smul_eq_mul]⟩
    have trans : ∀ p : ℤ × ℤ, ∃! r : ℤ × ℤ,
        (0 ≤ r.1 ∧ r.1 < g ∧ 0 ≤ r.2 ∧ r.2 < δ) ∧ p - r ∈ L := by
      intro p
      set q := p.1 / g with hq
      set y := p.2 - q * β with hy
      refine ⟨(p.1 % g, y % δ), ⟨⟨Int.emod_nonneg _ g0.ne', Int.emod_lt_of_pos _ g0,
        Int.emod_nonneg _ δ0.ne', Int.emod_lt_of_pos _ δ0⟩, ?_⟩, ?_⟩
      · rw [memT]
        refine ⟨q, y / δ, Prod.ext ?_ ?_⟩
        · change p.1 - p.1 % g = q * g
          rw [Int.emod_def, hq]; ring
        · change p.2 - y % δ = q * β + y / δ * δ
          rw [Int.emod_def, hy]; ring
      · rintro ⟨r1, r2⟩ ⟨⟨h1, h2, h3, h4⟩, hm⟩
        rw [memT] at hm
        obtain ⟨m, n, h⟩ := hm
        have x1 : p.1 - r1 = m * g := congrArg Prod.fst h
        have x2 : p.2 - r2 = m * β + n * δ := congrArg Prod.snd h
        have e1 : p.1 % g = r1 := by
          have : p.1 = r1 + m * g := by omega
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
        have qm : q = m := by
          have : p.1 = r1 + m * g := by omega
          rw [hq, this, Int.add_mul_ediv_right _ _ g0.ne', Int.ediv_eq_zero_of_lt h1 h2, zero_add]
        have e2 : y % δ = r2 := by
          have : y = r2 + n * δ := by rw [hy, qm]; omega
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h3 h4]
        rw [e1, e2]
    refine ⟨⟨g, β, δ, g0, δ0, prod, tri, trans⟩, ?_⟩
    let f : Fin g.toNat × Fin δ.toNat → (ℤ × ℤ) ⧸ L := fun r =>
      (((r.1.val : ℤ), (r.2.val : ℤ)) : ℤ × ℤ)
    have fb : Function.Bijective f := by
      constructor
      · rintro ⟨i, j⟩ ⟨i', j'⟩ h
        have m : (((i.val : ℤ), (j.val : ℤ)) : ℤ × ℤ) - ((i'.val : ℤ), (j'.val : ℤ)) ∈ L := by
          have := QuotientAddGroup.eq.mp h.symm
          rwa [neg_add_eq_sub] at this
        have hi := i.isLt
        have hj := j.isLt
        have hi' := i'.isLt
        have hj' := j'.isLt
        have := (trans ((i.val : ℤ), (j.val : ℤ))).unique
          (y₁ := ((i.val : ℤ), (j.val : ℤ))) (y₂ := ((i'.val : ℤ), (j'.val : ℤ)))
          ⟨⟨by positivity, by dsimp only; omega, by positivity, by dsimp only; omega⟩,
            by rw [sub_self]; exact L.zero_mem⟩
          ⟨⟨by positivity, by dsimp only; omega, by positivity, by dsimp only; omega⟩, m⟩
        have x1 := congrArg Prod.fst this
        have x2 := congrArg Prod.snd this
        dsimp only at x1 x2
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · intro z
        obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective z
        obtain ⟨⟨r1, r2⟩, ⟨⟨h1, h2, h3, h4⟩, hm⟩, -⟩ := trans p
        dsimp only at h1 h2 h3 h4
        refine ⟨(⟨r1.toNat, by omega⟩, ⟨r2.toNat, by omega⟩), ?_⟩
        refine QuotientAddGroup.eq.mpr ?_
        have : (((r1.toNat : ℤ)), ((r2.toNat : ℤ))) = (r1, r2) :=
          Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h3)
        change -(((r1.toNat : ℤ)), ((r2.toNat : ℤ))) + p ∈ L
        rw [this, neg_add_eq_sub]
        exact hm
    have cd := Nat.card_eq_of_bijective f fb
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at cd
    rw [AddSubgroup.index, ← cd, Nat.cast_mul, Int.toNat_of_nonneg g0.le,
      Int.toNat_of_nonneg δ0.le, prod]
  · intro hdet
    obtain ⟨l, m, hlm, h1, h2⟩ : ∃ l m : ℤ, (l ≠ 0 ∨ m ≠ 0) ∧ l * a + m * b = 0 ∧
        l * c + m * d = 0 := by
      by_cases v1 : b ≠ 0 ∨ a ≠ 0
      · refine ⟨b, -a, ?_, by ring, by linear_combination (-1 : ℤ) * hdet⟩
        rcases v1 with h | h
        · exact Or.inl h
        · exact Or.inr (neg_ne_zero.mpr h)
      push Not at v1
      obtain ⟨hb, ha⟩ := v1
      by_cases v2 : d ≠ 0 ∨ c ≠ 0
      · refine ⟨d, -c, ?_, by rw [ha, hb]; ring, by ring⟩
        rcases v2 with h | h
        · exact Or.inl h
        · exact Or.inr (neg_ne_zero.mpr h)
      push Not at v2
      obtain ⟨hd, hc⟩ := v2
      exact ⟨1, 0, Or.inl one_ne_zero, by rw [ha, hb]; ring, by rw [hc, hd]; ring⟩
    let ψ : ℤ × ℤ →+ ℤ := (AddMonoidHom.mulLeft l).comp (AddMonoidHom.fst ℤ ℤ) +
      (AddMonoidHom.mulLeft m).comp (AddMonoidHom.snd ℤ ℤ)
    have le : L ≤ ψ.ker := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro x (rfl | rfl)
      · exact h1
      · exact h2
    have inf : Infinite ψ.range := by
      obtain ⟨v, hv⟩ : ∃ v : ℤ × ℤ, ψ v ≠ 0 := by
        rcases hlm with h | h
        · exact ⟨(1, 0), by simpa [ψ] using h⟩
        · exact ⟨(0, 1), by simpa [ψ] using h⟩
      refine Infinite.of_injective (fun k : ℤ => (⟨ψ (k • v), k • v, rfl⟩ : ψ.range)) ?_
      intro x y h
      have := congrArg Subtype.val h
      simp only [map_zsmul, smul_eq_mul] at this
      exact mul_right_cancel₀ hv this
    have z : ψ.ker.index = 0 := by
      rw [AddSubgroup.index_ker]
      exact Nat.card_eq_zero_of_infinite
    have := AddSubgroup.index_dvd_of_le le
    rw [z] at this
    exact zero_dvd_iff.mp this

/-- x.grp.cosets.lagrange.01.solution -/
theorem lagrange01 :
    (∀ (G : Type*) [Group G], Nat.card G = 30 → ∀ H : Subgroup G,
      Nat.card H ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ)) ∧
    Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} ∧
    (Nat.card (ZMod 30) = 30 ∧ ∀ d ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ),
      ∃ H : AddSubgroup (ZMod 30), Nat.card H = d) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 30 → ∀ g : G, orderOf g ≠ 4) ∧
    addOrderOf (2 : ZMod 30) = 15 := by
  have dv : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  refine ⟨?_, dv, ⟨Nat.card_zmod 30, ?_⟩, ?_, ?_⟩
  · intro G _ hG H
    rw [← dv, Nat.mem_divisors, ← hG]
    exact ⟨H.card_subgroup_dvd_card, by omega⟩
  · intro d hd
    rw [← dv, Nat.mem_divisors] at hd
    obtain ⟨⟨k, hk⟩, -⟩ := hd
    refine ⟨AddSubgroup.zmultiples (k : ZMod 30), ?_⟩
    have k0 : k ≠ 0 := by rintro rfl; omega
    have d0 : d ≠ 0 := by rintro rfl; omega
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe k (by norm_num),
      Nat.gcd_eq_right ⟨d, by rw [mul_comm, ← hk]⟩, hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero k0)]
  · intro G _ hG g h
    have := orderOf_dvd_natCard g
    rw [h, hG] at this
    omega
  · have := ZMod.addOrderOf_coe 2 (n := 30) (by norm_num)
    rw [show ((2 : ℕ) : ZMod 30) = 2 from rfl] at this
    rw [this]
    decide

end Arche.Lessons.Sol.L1.B40
