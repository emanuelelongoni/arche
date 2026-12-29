import Mathlib

/-!
Certificates for worked solutions of the exercises on the Dedekind modular law
and on asking for the converse.
-/

namespace Arche.Lessons.Sol.L8.B46

open Subgroup Equiv

/-! ### Dedekind 13: an abelian normal subgroup meeting `Φ(G)` trivially has a complement -/

lemma abelianComplement {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal]
    (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hF : A ⊓ frattini G = ⊥) :
    ∃ H : Subgroup G, A ⊓ H = ⊥ ∧ A ⊔ H = ⊤ := by
  obtain ⟨H, hH, hmin⟩ := Set.exists_min_image {H : Subgroup G | A ⊔ H = ⊤}
    (fun H => Nat.card H) (Set.toFinite _) ⟨⊤, sup_top_eq A⟩
  change A ⊔ H = ⊤ at hH
  refine ⟨H, ?_, hH⟩
  have hD : (A ⊓ H).Normal := by
    refine ⟨fun y hy g => ?_⟩
    obtain ⟨hyA, hyH⟩ := mem_inf.1 hy
    have hg : g ∈ A ⊔ H := hH ▸ mem_top g
    obtain ⟨a, ha, h, hh, rfl⟩ := mem_sup_of_normal_left.1 hg
    have h1 : h * y * h⁻¹ ∈ A := (inferInstance : A.Normal).conj_mem y hyA h
    have h2 : (a * h) * y * (a * h)⁻¹ = h * y * h⁻¹ := by
      have := hab a ha _ h1
      calc (a * h) * y * (a * h)⁻¹ = a * (h * y * h⁻¹) * a⁻¹ := by group
        _ = h * y * h⁻¹ := by rw [this, mul_inv_cancel_right]
    rw [h2]
    exact mem_inf.2 ⟨h1, mul_mem (mul_mem hh hyH) (inv_mem hh)⟩
  by_contra hne
  have hnot : ¬ A ⊓ H ≤ frattini G := fun hle =>
    hne (le_bot_iff.1 (hF ▸ le_inf inf_le_left hle))
  obtain ⟨M, hM, hDM⟩ : ∃ M : Subgroup G, IsCoatom M ∧ ¬ A ⊓ H ≤ M := by
    by_contra h
    push Not at h
    apply hnot
    unfold frattini Order.radical
    exact le_iInf fun M => le_iInf fun hM => h M hM
  have htop : (A ⊓ H) ⊔ M = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_right (fun e => hDM (e ▸ le_sup_left)))
  have hdec : H ≤ A ⊔ (M ⊓ H) := by
    intro h hh
    have : h ∈ (A ⊓ H) ⊔ M := htop ▸ mem_top h
    obtain ⟨d, hd, m, hm, rfl⟩ := mem_sup_of_normal_left.1 this
    have hmH : m ∈ H := by
      have := mul_mem (inv_mem (mem_inf.1 hd).2) hh
      rwa [inv_mul_cancel_left] at this
    exact mul_mem (Subgroup.mem_sup_left (mem_inf.1 hd).1) (Subgroup.mem_sup_right (mem_inf.2 ⟨hm, hmH⟩))
  have h1 : A ⊔ (M ⊓ H) = ⊤ := top_le_iff.1 (hH ▸ sup_le le_sup_left hdec)
  have hlt : M ⊓ H < H := by
    refine lt_of_le_of_ne inf_le_right (fun e => hDM ?_)
    exact inf_le_right.trans (e ▸ inf_le_left)
  have hcard : Nat.card (M ⊓ H : Subgroup G) < Nat.card H :=
    Set.Finite.card_lt_card (t := (H : Set G)) (Set.toFinite _) (SetLike.coe_ssubset_coe.2 hlt)
  exact absurd (hmin _ h1) (not_le.2 hcard)

/-- `C₄` -/
abbrev C4 := Multiplicative (ZMod 4)

lemma c4_order2 (B : Subgroup C4) (hB : Nat.card B = 2) :
    B = zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
  have hle : B ≤ zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
    intro x hx
    have h1 : (⟨x, hx⟩ : B) ^ 2 = 1 := hB ▸ pow_card_eq_one'
    have h2 : x ^ 2 = 1 := by simpa using congrArg Subtype.val h1
    have key : ∀ y : C4, y ^ 2 = 1 → y = 1 ∨ y = Multiplicative.ofAdd 2 := by decide
    rcases key x h2 with h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact mem_zpowers _
  refine eq_of_le_of_card_ge hle (le_of_eq ?_)
  rw [hB, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

/-- The Klein four subgroup of `S₄`. -/
def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' {x} hx := by
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [Set.mem_ofPred_eq] <;> decide

instance : DecidablePred (· ∈ V4) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2))

lemma stab_coatom (i : Fin 4) : IsCoatom (MulAction.stabilizer (Perm (Fin 4)) i) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_ne i
    have : swap i j ∈ MulAction.stabilizer (Perm (Fin 4)) i := h ▸ mem_top _
    rw [MulAction.mem_stabilizer_iff, Perm.smul_def, swap_apply_left] at this
    exact hj this
  · intro K hK
    obtain ⟨g, hgK, hg⟩ := SetLike.exists_of_lt hK
    rw [MulAction.mem_stabilizer_iff, Perm.smul_def] at hg
    have trans : ∀ k : Fin 4, ∃ x ∈ K, x i = k := by
      intro k
      by_cases hk : k = i
      · exact ⟨1, one_mem _, hk ▸ rfl⟩
      · refine ⟨swap (g i) k * g, mul_mem (hK.le ?_) hgK, by simp⟩
        rw [MulAction.mem_stabilizer_iff, Perm.smul_def]
        exact swap_apply_of_ne_of_ne (Ne.symm hg) (Ne.symm hk)
    rw [eq_top_iff]
    intro h _
    obtain ⟨x, hx, hxi⟩ := trans (h i)
    have : x⁻¹ * h ∈ MulAction.stabilizer (Perm (Fin 4)) i := by
      rw [MulAction.mem_stabilizer_iff, Perm.smul_def, Perm.mul_apply, ← hxi]
      simp
    simpa using mul_mem hx (hK.le this)

lemma s4_frattini : frattini (Perm (Fin 4)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have h : ∀ i, g i = i := by
    intro i
    have hle : frattini (Perm (Fin 4)) ≤ MulAction.stabilizer (Perm (Fin 4)) i := by
      unfold frattini Order.radical
      exact iInf₂_le (MulAction.stabilizer (Perm (Fin 4)) i) (stab_coatom i)
    exact hle hg
  exact mem_bot.2 (Equiv.ext h)

lemma s4_complement :
    Subgroup.IsComplement' V4 (MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4)) := by
  apply Subgroup.isComplement'_of_card_mul_and_disjoint
  · have h1 : Nat.card V4 = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    have h2 : Nat.card (MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have h3 : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [h1, h2, h3]
  · rw [disjoint_def]
    intro x hx hs
    rw [MulAction.mem_stabilizer_iff, Perm.smul_def] at hs
    have key : ∀ y : Perm (Fin 4), y ∈ V4 → y 0 = 0 → y = 1 := by decide
    exact key x hx hs

/-- x.tech.apply-dedekind-modular-law.13.solution -/
theorem dedekind13 :
    (∀ (G : Type*) [Group G] [Finite G] (A : Subgroup G) [A.Normal],
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → A ⊓ frattini G = ⊥ →
      ∃ H : Subgroup G, A ⊓ H = ⊥ ∧ A ⊔ H = ⊤) ∧
    (∃ A : Subgroup C4, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ Nat.card A = 2 ∧
      frattini C4 = A ∧ (∀ M : Subgroup C4, IsCoatom M ↔ M = A) ∧
      ¬ ∃ H : Subgroup C4, A ⊓ H = ⊥ ∧ A ⊔ H = ⊤) ∧
    (frattini (Perm (Fin 4)) = ⊥ ∧ V4.Normal ∧ Nat.card V4 = 4 ∧
      Subgroup.IsComplement' V4 (MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4)) ∧
      Nonempty (MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4) ≃* Perm (Fin 3))) := by
  refine ⟨fun G _ _ A _ h1 h2 => abelianComplement A h1 h2, ?_, s4_frattini, ?_, ?_,
    s4_complement, ?_⟩
  · set A : Subgroup C4 := zpowers (Multiplicative.ofAdd (2 : ZMod 4)) with hA
    have hcardA : Nat.card A = 2 := by
      rw [hA, Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have hC : Nat.card C4 = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hne : A ≠ ⊤ := fun h => by
      rw [h, card_top, hC] at hcardA; omega
    have below : ∀ M : Subgroup C4, M ≠ ⊤ → M ≤ A := by
      intro M hM
      have hd : Nat.card M ∣ 2 ^ 2 := by
        have := card_subgroup_dvd_card M
        rwa [hC] at this
      obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      interval_cases k
      · rw [(card_eq_one (H := M)).1 (by simpa using hk')]; exact bot_le
      · exact (c4_order2 M (by simpa using hk')).le
      · exact absurd ((card_eq_iff_eq_top M).1 (by rw [hC]; simpa using hk')) hM
    have coatom : ∀ M : Subgroup C4, IsCoatom M ↔ M = A := by
      intro M
      have cA : IsCoatom A := by
        refine ⟨hne, fun K hK => ?_⟩
        by_contra h
        exact absurd (below K h) (not_le_of_gt hK)
      constructor
      · intro hM
        exact (hM.le_iff.1 (below M hM.1)).resolve_left hne |>.symm
      · rintro rfl; exact cA
    refine ⟨A, inferInstance, fun a _ b _ => mul_comm a b, hcardA, ?_, coatom, ?_⟩
    · unfold frattini Order.radical
      apply le_antisymm
      · exact iInf₂_le A ((coatom A).2 rfl)
      · exact le_iInf fun M => le_iInf fun hM => ((coatom M).1 hM).ge
    · rintro ⟨H, hinf, hsup⟩
      by_cases h : H = ⊤
      · rw [h, inf_top_eq] at hinf
        rw [hinf, card_bot] at hcardA
        omega
      · rw [sup_eq_left.2 (below H h)] at hsup
        exact hne hsup
  · refine ⟨fun n hn g => ?_⟩
    have key : ∀ y : Perm (Fin 4), y ∈ V4 → ∀ g : Perm (Fin 4), g * y * g⁻¹ ∈ V4 := by decide
    exact key n hn g
  · rw [Nat.card_eq_fintype_card]; decide
  · have h1 : ∀ σ : Perm (Fin 3), Perm.decomposeFin.symm (0, σ) 0 = 0 := fun σ => by simp
    let f : Perm (Fin 3) →* MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4) :=
      { toFun := fun σ => ⟨Perm.decomposeFin.symm (0, σ), h1 σ⟩
        map_one' := Subtype.ext (show Perm.decomposeFin.symm (0, (1 : Perm (Fin 3))) = 1 by decide)
        map_mul' := by
          intro a b
          apply Subtype.ext
          change Perm.decomposeFin.symm (0, a * b) =
            Perm.decomposeFin.symm (0, a) * Perm.decomposeFin.symm (0, b)
          revert a b
          decide }
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by decide⟩
      have := Perm.decomposeFin.symm.injective (congrArg Subtype.val hab)
      exact (Prod.mk.inj this).2
    exact ⟨(MulEquiv.ofBijective f hf).symm⟩

/-! ### Dedekind 14: ordering the lines -/

/-- x.tech.apply-dedekind-modular-law.14.solution -/
theorem dedekind14 :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ) [Fact p.Prime]
      (P : Sylow p N) (L : Subgroup G),
      normalizer (((P : Subgroup N).map N.subtype : Subgroup G) : Set G) ≤ L →
      let P' : Subgroup G := (P : Subgroup N).map N.subtype
      let X : Subgroup G := normalizer (L : Set G)
      -- line 2 (true, not used)
      (∀ l ∈ L, ∃ m ∈ normalizer (P' : Set G), ∃ n ∈ N ⊓ L, l = m * n) ∧
      -- line 3
      L ≤ X ∧
      -- line 4
      (P' ≤ N ⊓ L ∧ ∃ Q : Sylow p (N ⊓ L : Subgroup G),
        (Q : Subgroup (N ⊓ L : Subgroup G)).map (N ⊓ L).subtype = P') ∧
      -- line 7
      X ≤ normalizer ((N ⊓ L : Subgroup G) : Set G) ∧
      -- line 6
      (∀ x ∈ X, ∃ a ∈ N ⊓ L, ∃ b ∈ X ⊓ normalizer (P' : Set G), x = a * b) ∧
      -- line 1 and the conclusion
      (N ⊓ L ≤ L ∧ X ⊓ normalizer (P' : Set G) ≤ L ∧ X ≤ L ∧ X = L)) ∧
    -- the orders of lines 3, 4, 7, 6, 1 respecting the needs
    (∀ l : List ℕ, l.Perm [3, 4, 7, 6, 1] →
      ((l.idxOf 3 < l.idxOf 7 ∧ l.idxOf 3 < l.idxOf 6 ∧ l.idxOf 3 < l.idxOf 1 ∧
        l.idxOf 7 < l.idxOf 6 ∧ l.idxOf 4 < l.idxOf 6 ∧ l.idxOf 6 < l.idxOf 1) ↔
      (l = [3, 7, 4, 6, 1] ∨ l = [3, 4, 7, 6, 1] ∨ l = [4, 3, 7, 6, 1]))) ∧
    -- line 5 has a false conclusion
    (∃ (P : Sylow 3 (⊤ : Subgroup (Perm (Fin 4)))) (L : Subgroup (Perm (Fin 4))),
      let P' : Subgroup (Perm (Fin 4)) := (P : Subgroup _).map (Subgroup.subtype ⊤)
      P' = zpowers (swap 0 1 * swap 1 2) ∧ L = ⊤ ∧ normalizer (P' : Set (Perm (Fin 4))) ≤ L ∧
      (L.subgroupOf (normalizer (L : Set (Perm (Fin 4))))).Normal ∧ P' ≤ L ∧
      normalizer (L : Set (Perm (Fin 4))) = ⊤ ∧ ¬ P'.Normal) := by
  set_option maxRecDepth 20000 in
  have orders : ∀ l ∈ [3, 4, 7, 6, 1].permutations',
      (l.idxOf 3 < l.idxOf 7 ∧ l.idxOf 3 < l.idxOf 6 ∧ l.idxOf 3 < l.idxOf 1 ∧
        l.idxOf 7 < l.idxOf 6 ∧ l.idxOf 4 < l.idxOf 6 ∧ l.idxOf 6 < l.idxOf 1) ↔
      (l = [3, 7, 4, 6, 1] ∨ l = [3, 4, 7, 6, 1] ∨ l = [4, 3, 7, 6, 1]) := by decide
  refine ⟨?_, fun l hl => orders l (List.mem_permutations'.2 hl), ?_⟩
  · intro G _ _ N _ p _ P L hL P' X
    have hPN : P' ≤ N := map_subtype_le _
    have hPL : P' ≤ L := le_normalizer.trans hL
    have hPNL : P' ≤ N ⊓ L := le_inf hPN hPL
    have hLX : L ≤ X := le_normalizer
    have frat := Sylow.normalizer_sup_eq_top P
    have line2 : ∀ l ∈ L, ∃ m ∈ normalizer (P' : Set G), ∃ n ∈ N ⊓ L, l = m * n := by
      intro l hl
      have : l ∈ normalizer (P' : Set G) ⊔ N := frat ▸ mem_top l
      obtain ⟨m, hm, n, hn, rfl⟩ := mem_sup_of_normal_right.1 this
      refine ⟨m, hm, n, mem_inf.2 ⟨hn, ?_⟩, rfl⟩
      have := mul_mem (inv_mem (hL hm)) hl
      rwa [inv_mul_cancel_left] at this
    have hQ : ∃ Q : Sylow p (N ⊓ L : Subgroup G),
        (Q : Subgroup (N ⊓ L : Subgroup G)).map (N ⊓ L).subtype = P' := by
      let f : (N ⊓ L : Subgroup G) →* N := inclusion inf_le_left
      have hf : Function.Injective f := inclusion_injective _
      have hr : (P : Subgroup N) ≤ f.range := by
        intro x hx
        have : (x : G) ∈ N ⊓ L := hPNL (mem_map_of_mem N.subtype hx)
        exact ⟨⟨x, this⟩, Subtype.ext rfl⟩
      refine ⟨P.comapOfInjective f hf hr, ?_⟩
      rw [Sylow.coe_comapOfInjective]
      have : (N ⊓ L).subtype = N.subtype.comp f := rfl
      rw [this, ← map_map, map_comap_eq_self hr]
    have line7 : X ≤ normalizer ((N ⊓ L : Subgroup G) : Set G) := by
      intro x hx
      rw [mem_normalizer_iff]
      intro h
      have h1 := (mem_normalizer_iff.1 hx h)
      have h2 : h ∈ N ↔ x * h * x⁻¹ ∈ N := by
        refine ⟨fun hh => (inferInstance : N.Normal).conj_mem h hh x, fun hh => ?_⟩
        have := (inferInstance : N.Normal).conj_mem _ hh x⁻¹
        simpa [mul_assoc] using this
      simp only [mem_inf, ← h1, ← h2]
    have line6 : ∀ x ∈ X, ∃ a ∈ N ⊓ L, ∃ b ∈ X ⊓ normalizer (P' : Set G), x = a * b := by
      intro x hx
      obtain ⟨Q, hQ⟩ := hQ
      let K : Subgroup X := (N ⊓ L).subgroupOf X
      have hK : K.Normal := (normal_subgroupOf_iff_le_normalizer (le_trans inf_le_right hLX)).2 line7
      let e : K ≃* (N ⊓ L : Subgroup G) := subgroupOfEquivOfLe (le_trans inf_le_right hLX)
      let R : Sylow p K := Q.comapOfInjective e.toMonoidHom e.injective
        (by intro y _; exact ⟨e.symm y, e.apply_symm_apply y⟩)
      have hR : ((R : Subgroup K).map K.subtype).map X.subtype = P' := by
        rw [← hQ, map_map]
        have : X.subtype.comp K.subtype = (N ⊓ L).subtype.comp e.toMonoidHom := rfl
        have hR' : (R : Subgroup K) = (Q : Subgroup (N ⊓ L : Subgroup G)).comap e.toMonoidHom := rfl
        rw [this, ← map_map, hR', map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective]
      have htop := Sylow.normalizer_sup_eq_top R
      have : (⟨x, hx⟩ : X) ∈ K ⊔ normalizer (((R : Subgroup K).map K.subtype : Subgroup X) : Set X) := by
        rw [sup_comm, htop]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_left.1 this
      refine ⟨a, ha, b, mem_inf.2 ⟨b.2, ?_⟩, (congrArg Subtype.val hab).symm⟩
      rw [mem_normalizer_iff] at hb ⊢
      intro h
      rw [← hR]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨b * y * b⁻¹, (hb y).1 hy, rfl⟩
      · rintro ⟨y, hy, hy'⟩
        have hy2 : b * (b⁻¹ * y * b) * b⁻¹ = y := by group
        refine ⟨b⁻¹ * y * b, (hb _).2 (by rw [hy2]; exact hy), ?_⟩
        change (b : G)⁻¹ * (y : G) * b = h
        change (y : G) = b * h * (b : G)⁻¹ at hy'
        rw [hy']; group
    have l1b : X ⊓ normalizer (P' : Set G) ≤ L := inf_le_right.trans hL
    have hXL : X ≤ L := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := line6 x hx
      exact mul_mem (mem_inf.1 ha).2 (l1b hb)
    exact ⟨line2, hLX, ⟨hPNL, hQ⟩, line7, line6, inf_le_right, l1b, hXL, le_antisymm hXL hLX⟩
  · set c : Perm (Fin 4) := swap 0 1 * swap 1 2 with hc
    have ho : orderOf c = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by decide) (by decide)
    set d : (⊤ : Subgroup (Perm (Fin 4))) := ⟨c, mem_top _⟩ with hd
    have hod : orderOf d = 3 := by rw [← ho, ← orderOf_coe]
    have hcard : Nat.card (zpowers d) = 3 ^ (Nat.card (⊤ : Subgroup (Perm (Fin 4)))).factorization 3 := by
      have h24 : Nat.card (⊤ : Subgroup (Perm (Fin 4))) = 24 := by
        rw [card_top, Nat.card_eq_fintype_card]; decide
      have : (24 : ℕ).factorization 3 = 1 := by
        rw [show (24 : ℕ) = 3 * 8 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 8 by norm_num)]
      rw [Nat.card_zpowers, hod, h24, this, pow_one]
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let P : Sylow 3 (⊤ : Subgroup (Perm (Fin 4))) := Sylow.ofCard (zpowers d) hcard
    have hP : (P : Subgroup _).map (Subgroup.subtype ⊤) = zpowers c := by
      change (zpowers d).map (Subgroup.subtype ⊤) = _
      rw [MonoidHom.map_zpowers]; rfl
    refine ⟨P, ⊤, hP, rfl, le_top, ?_, le_top, ?_, ?_⟩
    · exact normal_in_normalizer
    · exact normalizer_eq_top _
    · rw [hP]
      intro h
      have := h.conj_mem c (mem_zpowers c) (swap 2 3)
      rw [mem_zpowers_iff_mem_range_orderOf, ho] at this
      revert this
      rw [hc]; decide

/-! ### Converse 01 -/

/-- x.tech.ask-for-the-converse.01.solution -/
theorem converse01 (G : Type*) [Group G] :
    (∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) ↔
      Subsingleton G ∨ (IsCyclic G ∧ (Nat.card G).Prime) := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial G with hs | hn
    · exact Or.inl hs
    right
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have gen : zpowers g = ⊤ := (h _).resolve_left (by simpa [zpowers_eq_bot] using hg)
    have cyc : IsCyclic G := ⟨g, fun x => show x ∈ zpowers g from gen ▸ mem_top x⟩
    letI : CommGroup G := IsCyclic.commGroup
    have : IsSimpleGroup G := ⟨fun H _ => h H⟩
    exact ⟨cyc, IsSimpleGroup.prime_card⟩
  · rintro (hs | ⟨_, hp⟩) H
    · left
      exact Subsingleton.elim _ _
    · haveI : Fact (Nat.card G).Prime := ⟨hp⟩
      exact H.eq_bot_or_eq_top_of_prime_card

/-! ### Converse 02 -/

/-- x.tech.ask-for-the-converse.02.solution -/
theorem converse02 (G : Type*) [Group G] (H : Subgroup G)
    (h : ∀ g : G, ∃ k : G, (fun x => g * x) '' (H : Set G) = (fun x => x * k) '' (H : Set G)) :
    H.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, hk⟩ := h g
  have h1 : g ∈ (fun x => x * k) '' (H : Set G) := hk ▸ ⟨1, H.one_mem, mul_one g⟩
  have h2 : g * n ∈ (fun x => x * k) '' (H : Set G) := hk ▸ ⟨n, hn, rfl⟩
  obtain ⟨a, ha, hag⟩ := h1
  obtain ⟨b, hb, hbg⟩ := h2
  dsimp at hag hbg
  have : g * n * g⁻¹ = b * a⁻¹ := by
    rw [← hbg, ← hag]; group
  rw [this]
  exact H.mul_mem hb (H.inv_mem ha)

/-! ### Converse 03 -/

/-- x.tech.ask-for-the-converse.03.solution -/
theorem converse03 (G : Type*) [Group G] [Finite G] (p : ℕ) (_hp : p.Prime) (g : G)
    (hg : orderOf g = p) : p ∣ Nat.card G :=
  hg ▸ orderOf_dvd_natCard g

/-! ### Converse 04 -/

/-- x.tech.ask-for-the-converse.04.solution -/
theorem converse04 (G : Type*) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal] :
    (∀ x, x ∈ M ⊔ N ↔ ∃ m ∈ M, ∃ n ∈ N, m * n = x) ∧
    (M ≤ M ⊔ N ∧ N ≤ M ⊔ N ∧ ∀ K : Subgroup G, M ≤ K → N ≤ K → M ⊔ N ≤ K) ∧
    (M ⊔ N).Normal ∧ (M ⊓ N).Normal :=
  ⟨fun _ => mem_sup_of_normal_left, ⟨le_sup_left, le_sup_right, fun _ h1 h2 => sup_le h1 h2⟩,
    inferInstance, inferInstance⟩

/-! ### Converse 05 -/

lemma small_abelian (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have prime : (Nat.card G).Prime → a * b = b * a := by
    intro hp
    haveI : Fact (Nat.card G).Prime := ⟨hp⟩
    haveI : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
    letI : CommGroup G := IsCyclic.commGroup
    exact mul_comm a b
  obtain h1 | h2 | h3 | h4 | h5 : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
      Nat.card G = 4 ∨ Nat.card G = 5 := by omega
  · have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact prime (h2 ▸ Nat.prime_two)
  · exact prime (h3 ▸ Nat.prime_three)
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) h4
    exact mul_comm a b
  · exact prime (h5 ▸ Nat.prime_five)

/-- x.tech.ask-for-the-converse.05.solution -/
theorem converse05 :
    (∃ H : Subgroup (Perm (Fin 3)), H = zpowers (swap 0 1) ∧ H.index = 3 ∧ ¬ H.Normal) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.index.Prime → H.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ H : Subgroup G, H.Normal) ∧
    (∃ H : Subgroup (Multiplicative (ZMod 6)), H.Normal ∧ Nat.card H = 2 ∧ H.index = 3) := by
  have h2 : orderOf (swap 0 1 : Perm (Fin 3)) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hidx : (zpowers (swap 0 1 : Perm (Fin 3))).index = 3 := by
    have := card_mul_index (zpowers (swap 0 1 : Perm (Fin 3)))
    rw [Nat.card_zpowers, h2, Nat.card_eq_fintype_card (α := Perm (Fin 3))] at this
    have h6 : Fintype.card (Perm (Fin 3)) = 6 := by decide
    omega
  have hnn : ¬ (zpowers (swap 0 1 : Perm (Fin 3))).Normal := by
    intro h
    have := h.conj_mem _ (mem_zpowers _) (swap 0 2)
    rw [mem_zpowers_iff_mem_range_orderOf, h2] at this
    revert this
    decide
  refine ⟨⟨_, rfl, hidx, hnn⟩, fun h => hnn (h _ _ (by rw [hidx]; exact Nat.prime_three)),
    fun G _ _ h => small_abelian G h, ?_, ?_⟩
  · intro G _ _ h H
    refine ⟨fun n hn g => ?_⟩
    rw [small_abelian G h g n, mul_inv_cancel_right]
    exact hn
  · have h3 : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    refine ⟨zpowers (Multiplicative.ofAdd (3 : ZMod 6)), inferInstance, ?_, ?_⟩
    · rw [Nat.card_zpowers, h3]
    · have := card_mul_index (zpowers (Multiplicative.ofAdd (3 : ZMod 6)))
      rw [Nat.card_zpowers, h3] at this
      have h6 : Nat.card (Multiplicative (ZMod 6)) = 6 := by
        rw [Nat.card_eq_fintype_card]; decide
      omega

/-! ### Converse 06 -/

/-- Upper unitriangular `3 × 3` matrix over `𝔽₃`. -/
def mat (a b c : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, a, b; 0, 1, c; 0, 0, 1]

lemma mat_mul (a b c d e f : ZMod 3) :
    mat a b c * mat d e f = mat (a + d) (e + a * f + b) (c + f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_one : mat 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

/-- The group of upper unitriangular `3 × 3` matrices over `𝔽₃`. -/
def Heis : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  carrier := {M | ∃ a b c, (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) = mat a b c}
  one_mem' := ⟨0, 0, 0, mat_one.symm⟩
  mul_mem' := by
    rintro x y ⟨a, b, c, hx⟩ ⟨d, e, f, hy⟩
    exact ⟨_, _, _, by rw [Units.val_mul, hx, hy, mat_mul]⟩
  inv_mem' := by
    rintro x ⟨a, b, c, hx⟩
    refine ⟨-a, a * c - b, -c, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [hx, mat_mul, ← mat_one]
    congr 1 <;> ring

def u (a b c : ZMod 3) : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  val := mat a b c
  inv := mat (-a) (a * c - b) (-c)
  val_inv := by rw [mat_mul, ← mat_one]; congr 1 <;> ring
  inv_val := by rw [mat_mul, ← mat_one]; congr 1 <;> ring

def h (a b c : ZMod 3) : Heis := ⟨u a b c, a, b, c, rfl⟩

lemma heis_card : Nat.card Heis = 27 := by
  have e : ZMod 3 × ZMod 3 × ZMod 3 ≃ Heis := by
    refine Equiv.ofBijective (fun t => h t.1 t.2.1 t.2.2) ⟨?_, ?_⟩
    · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ he
      have hm : mat a b c = mat d e f := congrArg (fun x : Heis => (x.1.1)) he
      have h1 := congrFun (congrFun hm 0) 1
      have h2 := congrFun (congrFun hm 0) 2
      have h3 := congrFun (congrFun hm 1) 2
      simp [mat] at h1 h2 h3
      simp [h1, h2, h3]
    · rintro ⟨x, a, b, c, hx⟩
      exact ⟨(a, b, c), Subtype.ext (Units.ext hx.symm)⟩
  rw [← Nat.card_congr e]
  simp

lemma heis_cube (x : Heis) : x ^ 3 = 1 := by
  obtain ⟨x, a, b, c, hx⟩ := x
  apply Subtype.ext
  apply Units.ext
  change (x : Matrix (Fin 3) (Fin 3) (ZMod 3)) ^ 3 = 1
  rw [hx]
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [pow_succ, pow_two, mat_mul, mat_mul, ← mat_one]
  congr 1
  · linear_combination a * h3
  · linear_combination (b + a * c) * h3
  · linear_combination c * h3

lemma heis_nonabelian : h 1 0 0 * h 0 0 1 ≠ h 0 0 1 * h 1 0 0 := by
  intro e
  have hm : mat 1 0 0 * mat 0 0 1 = mat 0 0 1 * mat 1 0 0 :=
    congrArg (fun x : Heis => (x.1.1)) e
  rw [mat_mul, mat_mul] at hm
  have := congrFun (congrFun hm 0) 2
  simp [mat] at this

lemma two_abelian (G : Type*) [Group G] (hs : ∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) (x y : G) :
    x * y = y * x := by
  have h1 := hs x y
  simp only [pow_two, mul_assoc] at h1
  have h2 := mul_left_cancel h1
  rw [← mul_assoc, ← mul_assoc] at h2
  exact (mul_right_cancel h2).symm

lemma three_consecutive (G : Type*) [Group G] (n : ℤ)
    (h0 : ∀ x y : G, (x * y) ^ n = x ^ n * y ^ n)
    (h1 : ∀ x y : G, (x * y) ^ (n + 1) = x ^ (n + 1) * y ^ (n + 1))
    (h2 : ∀ x y : G, (x * y) ^ (n + 2) = x ^ (n + 2) * y ^ (n + 2)) (x y : G) :
    x * y = y * x := by
  have step : ∀ m : ℤ, (∀ x y : G, (x * y) ^ m = x ^ m * y ^ m) →
      (∀ x y : G, (x * y) ^ (m + 1) = x ^ (m + 1) * y ^ (m + 1)) →
      (y * x) ^ m = (x * y) ^ m := by
    intro m a b
    have e1 : (x * y) ^ (m + 1) = x * (y * x) ^ m * y := by
      have : x * (y * x) ^ m * x⁻¹ = (x * y) ^ m := by
        rw [← conj_zpow]
        congr 1; group
      rw [zpow_add_one, ← this]; group
    have e2 : x ^ (m + 1) * y ^ (m + 1) = x * (x ^ m * y ^ m) * y := by
      rw [add_comm m 1, zpow_one_add, add_comm 1 m, zpow_add_one]; group
    have := (e1.symm.trans (b x y)).trans e2
    rw [a x y]
    exact mul_left_cancel (mul_right_cancel this)
  have s0 := step n h0 h1
  have h2' : ∀ x y : G, (x * y) ^ (n + 1 + 1) = x ^ (n + 1 + 1) * y ^ (n + 1 + 1) := by
    rw [add_assoc]; exact h2
  have s1 := step (n + 1) h1 h2'
  rw [zpow_add_one, zpow_add_one, s0] at s1
  exact (mul_left_cancel s1).symm

/-- x.tech.ask-for-the-converse.06.solution -/
theorem converse06 :
    ((∀ x y : Heis, (x * y) ^ 3 = x ^ 3 * y ^ 3) ∧ (¬ ∀ x y : Heis, x * y = y * x) ∧
      Nat.card Heis = 27) ∧
    ¬ (∀ (G : Type) [Group G], (∀ x y : G, (x * y) ^ 3 = x ^ 3 * y ^ 3) → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [CommGroup G] (n : ℤ) (x y : G), (x * y) ^ n = x ^ n * y ^ n) ∧
    (∀ (G : Type*) [Group G], (∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) → ∀ x y : G, x * y = y * x) ∧
    (¬ ∀ x y : Perm (Fin 3), (x * y) ^ 3 = x ^ 3 * y ^ 3) ∧
    (∀ (G : Type*) [Group G] (n : ℤ), (∀ x y : G, (x * y) ^ n = x ^ n * y ^ n) →
      (∀ x y : G, (x * y) ^ (n + 1) = x ^ (n + 1) * y ^ (n + 1)) →
      (∀ x y : G, (x * y) ^ (n + 2) = x ^ (n + 2) * y ^ (n + 2)) → ∀ x y : G, x * y = y * x) ∧
    ((∀ x y : Heis, (x * y) ^ 4 = x ^ 4 * y ^ 4) ∧
      ¬ ∀ x y : Heis, (x * y) ^ 5 = x ^ 5 * y ^ 5) := by
  have cube : ∀ x y : Heis, (x * y) ^ 3 = x ^ 3 * y ^ 3 := fun x y => by
    rw [heis_cube, heis_cube, heis_cube, mul_one]
  have nonab : ¬ ∀ x y : Heis, x * y = y * x := fun hc => heis_nonabelian (hc _ _)
  refine ⟨⟨cube, nonab, heis_card⟩, fun hc => nonab (hc Heis cube),
    fun G _ n x y => mul_zpow x y n, fun G _ => two_abelian G, ?_,
    fun G _ n => three_consecutive G n, ?_, ?_⟩
  · intro hc
    have := hc (swap 0 1) (swap 0 2)
    revert this
    decide
  · have four : ∀ x : Heis, x ^ 4 = x := fun x => by rw [pow_succ, heis_cube, one_mul]
    intro x y
    rw [four, four, four]
  · have five : ∀ x : Heis, x ^ 5 = x ^ 2 := fun x => by
      rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, heis_cube, one_mul]
    intro hc
    refine nonab (two_abelian Heis fun x y => ?_)
    have := hc x y
    rwa [five, five, five] at this

end Arche.Lessons.Sol.L8.B46
