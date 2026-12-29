import Mathlib

/-!
# Worked solutions: exercises on the symmetric group S4

The points `1, 2, 3, 4` of the atoms are `0, 1, 2, 3` of `Fin 4`. Permutations compose right to left.
-/

namespace Arche.Lessons.Sol.L8.B33

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2000000

open Equiv Equiv.Perm Matrix

abbrev G := Perm (Fin 4)

/-- `(1 4)(2 3)` -/
abbrev v1 : G := swap 0 3 * swap 1 2
/-- `(2 4)(3 1)` -/
abbrev v2 : G := swap 1 3 * swap 2 0
/-- `(3 4)(1 2)` -/
abbrev v3 : G := swap 2 3 * swap 0 1

/-- The Klein four-group of the double transpositions. -/
def V : Subgroup G where
  carrier := {x | x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ x y : G, (x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3) → (y = 1 ∨ y = v1 ∨ y = v2 ∨ y = v3) →
        (x * y = 1 ∨ x * y = v1 ∨ x * y = v2 ∨ x * y = v3) := by decide +kernel
    exact fun {a b} hx hy => h a b hx hy
  inv_mem' := by
    have h : ∀ x : G, (x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3) →
        (x⁻¹ = 1 ∨ x⁻¹ = v1 ∨ x⁻¹ = v2 ∨ x⁻¹ = v3) := by decide +kernel
    exact fun {a} hx => h a hx

lemma mem_V {x : G} : x ∈ V ↔ x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3 := Iff.rfl

instance : DecidablePred (· ∈ V) := fun _ => decidable_of_iff _ mem_V.symm

lemma card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma V_normal : V.Normal := by
  have h : ∀ x g : G, x ∈ V → g * x * g⁻¹ ∈ V := by decide +kernel
  exact ⟨fun x hx g => h x g hx⟩

lemma ord2 (x : G) : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
  constructor
  · intro h
    refine ⟨by have e := pow_orderOf_eq_one x; rwa [h] at e, ?_⟩
    rintro rfl
    simp at h
  · exact fun h => orderOf_eq_prime h.1 h.2

lemma ord3 (x : G) : orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · intro h
    refine ⟨by have e := pow_orderOf_eq_one x; rwa [h] at e, ?_⟩
    rintro rfl
    simp at h
  · exact fun h => orderOf_eq_prime h.1 h.2

lemma ord4 (x : G) : orderOf x = 4 ↔ x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by
  constructor
  · intro h
    refine ⟨by have e := pow_orderOf_eq_one x; rwa [h] at e, fun h2 => ?_⟩
    have := orderOf_dvd_of_pow_eq_one h2
    rw [h] at this
    omega
  · intro h
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h.2) (by simpa using h.1)

/-! ## Exercise 1 -/

def threes : Finset G :=
  {c[0,1,2], c[0,2,1], c[0,1,3], c[0,3,1], c[0,2,3], c[0,3,2], c[1,2,3], c[1,3,2]}

/-- x.grp.zoo.symmetric-group-s4.01.solution -/
theorem elementsOfOrderThree :
    (∀ σ : G, orderOf σ = 3 ↔ σ ∈ threes) ∧ threes.card = 8 ∧
    (∀ σ : G, orderOf σ = 3 → σ.IsThreeCycle) ∧
    (∀ x : Fin 4, (threes.filter (fun σ => σ x = x)).card = 2 ∧
      ∀ σ ∈ threes, σ x = x → σ⁻¹ ∈ threes ∧ σ⁻¹ x = x ∧ σ⁻¹ ≠ σ) := by
  have h : ∀ σ : G, (σ ^ 3 = 1 ∧ σ ≠ 1) ↔ σ ∈ threes := by decide +kernel
  refine ⟨fun σ => (ord3 σ).trans (h σ), by decide +kernel, fun σ hσ => ?_, by decide +kernel⟩
  have k : ∀ σ : G, σ ∈ threes → σ.supportFinset.card = 3 := by decide +kernel
  exact card_supportFinset_eq_three_iff.mp (k σ ((h σ).mp ((ord3 σ).mp hσ)))

/-! ## Exercise 2 -/

def invs : Finset G :=
  {swap 0 1, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 2 3,
    swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- x.grp.zoo.symmetric-group-s4.02.solution -/
theorem involutions :
    (∀ σ : G, (σ ^ 2 = 1 ∧ σ ≠ 1) ↔ σ ∈ invs) ∧ invs.card = 9 ∧
    (∀ σ ∈ invs, orderOf σ = 2) := by
  have h : ∀ σ : G, (σ ^ 2 = 1 ∧ σ ≠ 1) ↔ σ ∈ invs := by decide +kernel
  exact ⟨h, by decide +kernel, fun σ hσ => (ord2 σ).mpr ((h σ).mpr hσ)⟩

/-! ## Exercise 3 -/

/-- x.grp.zoo.symmetric-group-s4.03.solution -/
theorem cycleOrTwoTranspositions (σ : G) (hσ : σ ≠ 1) :
    σ.IsCycle ∨ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d := by
  have h : ∀ σ : G, σ ≠ 1 → σ.supportFinset.card = 2 ∨ σ.supportFinset.card = 3 ∨
      (∃ x, σ x ≠ x ∧ (σ ^ 2) x ≠ x ∧ (σ ^ 3) x ≠ x) ∨
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d := by decide +kernel
  rcases h σ hσ with h2 | h3 | ⟨x, h1, h2, h3⟩ | h4
  · exact Or.inl (card_supportFinset_eq_two.mp h2).isCycle
  · exact Or.inl (card_supportFinset_eq_three_iff.mp h3).isCycle
  · left
    have k : ∀ σ : G, ∀ x : Fin 4, σ x ≠ x → (σ ^ 2) x ≠ x → (σ ^ 3) x ≠ x →
        ∀ y, σ y ≠ y → y = x ∨ y = σ x ∨ y = (σ ^ 2) x ∨ y = (σ ^ 3) x := by decide +kernel
    refine ⟨x, h1, fun y hy => ?_⟩
    rcases k σ x h1 h2 h3 y hy with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · exact Or.inr h4

/-! ## Exercise 4 -/

abbrev G4 : Subgroup G := MulAction.stabilizer G (3 : Fin 4)

instance : DecidablePred (· ∈ G4) := fun σ => decidable_of_iff (σ 3 = 3) Iff.rfl

lemma card_G4 : Nat.card G4 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma card_G : Nat.card G = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

/-- x.grp.zoo.symmetric-group-s4.04.solution -/
theorem stabiliserMeetsKlein :
    G4 ⊓ V = ⊥ ∧ (∀ v ∈ V, v ≠ 1 → ∀ x, v x ≠ x) ∧
    V.Normal ∧ Nat.card V = 4 ∧ Nat.card G4 = 6 ∧ Nonempty (G4 ≃* Perm (Fin 3)) ∧
    Subgroup.IsComplement' V G4 ∧
    (∀ _ : V.Normal, Function.Bijective ((QuotientGroup.mk' V).comp G4.subtype) ∧
      ((QuotientGroup.mk' V).comp G4.subtype).ker = ⊥ ∧ Nonempty (G ⧸ V ≃* Perm (Fin 3))) := by
  have moves : ∀ v : G, v ∈ V → v ≠ 1 → ∀ x, v x ≠ x := by decide +kernel
  have meet : G4 ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    by_contra h
    exact moves σ hσ.2 h 3 hσ.1
  have iso : Nonempty (G4 ≃* Perm (Fin 3)) := by
    let φ : Perm (Fin 3) →* G := viaEmbeddingHom (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
    have inj : Function.Injective φ := viaEmbeddingHom_injective _
    have le : φ.range ≤ G4 := by
      rintro _ ⟨σ, rfl⟩
      change viaEmbedding σ Fin.castSuccEmb 3 = 3
      apply viaEmbedding_apply_of_notMem
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i hi
    have eq : φ.range = G4 := by
      apply Subgroup.eq_of_le_of_card_ge le
      rw [card_G4, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_perm,
        Nat.card_fin]
      rfl
    exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr eq)).symm⟩
  have comp : Subgroup.IsComplement' V G4 := by
    apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [card_V, card_G4, card_G]
    · rw [disjoint_iff, inf_comm, meet]
  refine ⟨meet, fun v hv h => moves v hv h, V_normal, card_V, card_G4, iso, comp, fun _ => ?_⟩
  have ker : ((QuotientGroup.mk' V).comp G4.subtype).ker = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    have hv : (σ : G) ∈ V := (QuotientGroup.eq_one_iff _).mp hσ
    have : (σ : G) ∈ G4 ⊓ V := ⟨σ.2, hv⟩
    rw [meet, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.mpr (Subtype.ext this)
  have q : Nat.card (G ⧸ V) = 6 := by
    have he := V.card_eq_card_quotient_mul_card_subgroup
    rw [card_V, card_G] at he
    omega
  have bij : Function.Bijective ((QuotientGroup.mk' V).comp G4.subtype) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨(MonoidHom.ker_eq_bot_iff _).mp ker, by rw [card_G4, q]⟩
  obtain ⟨e⟩ := iso
  exact ⟨bij, ker, ⟨(MulEquiv.ofBijective _ bij).symm.trans e⟩⟩

/-! ## Normal subgroups of A4 and S4 -/

abbrev A : Subgroup G := alternatingGroup (Fin 4)

lemma card_A : Nat.card A = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

lemma V_le_A : V ≤ A := by
  have h : ∀ x : G, x ∈ V → sign x = 1 := by decide +kernel
  exact fun x hx => mem_alternatingGroup.mpr (h x hx)

/-- A subgroup of A4 which A4 normalises is 1, V or A4. -/
lemma normalInA (K : Subgroup G) (le : K ≤ A) (n : ∀ g ∈ A, ∀ k ∈ K, g * k * g⁻¹ ∈ K) :
    K = ⊥ ∨ K = V ∨ K = A := by
  by_cases h3 : ∃ c ∈ K, c ^ 3 = 1 ∧ c ≠ 1
  · obtain ⟨c, hc, c3, c1⟩ := h3
    right; right
    apply le_antisymm le
    intro x hx
    have gen : ∀ c : G, c ^ 3 = 1 → c ≠ 1 → ∀ x : G, sign x = 1 →
        (∃ g : G, sign g = 1 ∧ (x = g * c * g⁻¹ ∨ x = g * c⁻¹ * g⁻¹)) ∨
        ∃ g : G, sign g = 1 ∧ ∃ h : G, sign h = 1 ∧ x = (g * c * g⁻¹) * (h * c⁻¹ * h⁻¹) := by
      decide +kernel
    rcases gen c c3 c1 x (mem_alternatingGroup.mp hx) with
      ⟨g, hg, rfl | rfl⟩ | ⟨g, hg, h, hh, rfl⟩
    · exact n g hg c hc
    · exact n g hg _ (inv_mem hc)
    · exact mul_mem (n g hg c hc) (n h hh _ (inv_mem hc))
  · have KV : K ≤ V := by
      intro x hx
      have d : ∀ x : G, sign x = 1 → x ∈ V ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by decide +kernel
      rcases d x (mem_alternatingGroup.mp (le hx)) with h | h
      · exact h
      · exact (h3 ⟨x, hx, h⟩).elim
    by_cases hb : K = ⊥
    · exact Or.inl hb
    right; left
    obtain ⟨⟨v, hv⟩, hne⟩ := K.ne_bot_iff_exists_ne_one.mp hb
    have v1' : v ≠ 1 := fun e => hne (Subtype.ext e)
    apply le_antisymm KV
    intro w hw
    have gen : ∀ v : G, v ∈ V → v ≠ 1 → ∀ w : G, w ∈ V → w = 1 ∨ w = v ∨
        ∃ g : G, sign g = 1 ∧ (w = g * v * g⁻¹ ∨ w = v * (g * v * g⁻¹)) := by decide +kernel
    rcases gen v (KV hv) v1' w hw with rfl | rfl | ⟨g, hg, rfl | rfl⟩
    · exact one_mem _
    · exact hv
    · exact n g hg v hv
    · exact mul_mem hv (n g hg v hv)

lemma A_normal_iff (K : Subgroup G) (le : K ≤ A) :
    (K.subgroupOf A).Normal ↔ K = ⊥ ∨ K = V ∨ K = A := by
  constructor
  · intro h
    refine normalInA K le (fun g hg k hk => ?_)
    have := h.conj_mem ⟨k, le hk⟩ (Subgroup.mem_subgroupOf.mpr hk) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.mp this
  · rintro (rfl | rfl | rfl)
    · rw [Subgroup.bot_subgroupOf]; infer_instance
    · have := V_normal
      infer_instance
    · rw [Subgroup.subgroupOf_self]; infer_instance

lemma normalInS (H : Subgroup G) (n : H.Normal) : H = ⊥ ∨ H = V ∨ H = A ∨ H = ⊤ := by
  by_cases le : H ≤ A
  · rcases normalInA H le (fun g _ k hk => n.conj_mem k hk g) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · right; right; right
    obtain ⟨s, hs, odd⟩ := Set.not_subset.mp le
    have gen : ∀ s : G, sign s ≠ 1 →
        ∃ g h : G, (g * s * g⁻¹) * (h * s * h⁻¹) = c[0,1,2] := by decide +kernel
    obtain ⟨g, h, e⟩ := gen s (fun h => odd (mem_alternatingGroup.mpr h))
    have mc : (c[0,1,2] : G) ∈ H := e ▸ mul_mem (n.conj_mem s hs g) (n.conj_mem s hs h)
    have c3 : (c[0,1,2] : G) ∈ H ⊓ A := by
      have k : sign (c[0,1,2] : G) = 1 := by decide +kernel
      exact ⟨mc, mem_alternatingGroup.mpr k⟩
    have AH : A ≤ H := by
      rcases normalInA (H ⊓ A) inf_le_right
          (fun g hg k hk => Subgroup.mem_inf.mpr
            ⟨n.conj_mem k hk.1 g, A.mul_mem (A.mul_mem hg hk.2) (A.inv_mem hg)⟩)
        with h | h | h
      · rw [h, Subgroup.mem_bot] at c3
        have ne : (c[0,1,2] : G) ≠ 1 := by decide +kernel
        exact (ne c3).elim
      · rw [h] at c3
        have ne : (c[0,1,2] : G) ∉ V := by decide +kernel
        exact (ne c3).elim
      · exact h ▸ inf_le_left
    have lt : A < H := lt_of_le_of_ne AH (fun e => odd (e ▸ hs))
    apply Subgroup.eq_top_of_card_eq
    have d1 : Nat.card A ∣ Nat.card H := Subgroup.card_dvd_of_le AH
    have d2 : Nat.card H ∣ Nat.card G := H.card_subgroup_dvd_card
    rw [card_A] at d1
    rw [card_G] at d2 ⊢
    have ne : Nat.card H ≠ 12 := fun e =>
      lt.ne (Subgroup.eq_of_le_of_card_ge AH (by rw [card_A, e]))
    have le24 := Nat.le_of_dvd (by norm_num) d2
    have pos : 0 < Nat.card H := Nat.card_pos
    omega

/-! ## Exercise 5 -/

/-- x.grp.zoo.symmetric-group-s4.05.solution -/
theorem trueOrFalse :
    -- (a)
    ((∀ σ : G, orderOf σ ∈ ({1, 2, 3, 4} : Finset ℕ)) ∧ ¬ ∃ σ : G, orderOf σ = 6) ∧
    -- (b)
    ((¬ ∀ H : Subgroup G, Nat.card H = 4 → H.Normal) ∧
      (∀ x : G, x ∈ Subgroup.zpowers (c[0,1,2,3] : G) ↔
        x = 1 ∨ x = c[0,1,2,3] ∨ x = swap 0 2 * swap 1 3 ∨ x = c[0,3,2,1]) ∧
      Nat.card (Subgroup.zpowers (c[0,1,2,3] : G)) = 4 ∧
      swap 0 1 * c[0,1,2,3] * (swap 0 1)⁻¹ = (c[0,2,3,1] : G) ∧
      (c[0,2,3,1] : G) ∉ Subgroup.zpowers (c[0,1,2,3] : G) ∧
      Nat.card (Subgroup.closure ({swap 0 1, swap 2 3} : Set G)) = 4 ∧
      swap 1 2 * swap 0 1 * (swap 1 2)⁻¹ = (swap 0 2 : G) ∧
      (swap 0 2 : G) ∉ Subgroup.closure ({swap 0 1, swap 2 3} : Set G) ∧
      (∀ H : Subgroup G, Nat.card H = 4 → (H.Normal ↔ H = V))) ∧
    -- (c)
    ((∀ H : Subgroup G, Nat.card H = 12 → H.Normal ∧ H.index = 2 ∧ H = A) ∧ Nat.card A = 12) ∧
    -- (d)
    (Subgroup.closure {σ : G | orderOf σ = 3} = A ∧ A ≠ ⊤ ∧
      ∀ σ : G, orderOf σ = 3 → σ.IsThreeCycle ∧ sign σ = 1) ∧
    -- (e)
    ((∀ σ τ : G, orderOf σ = 4 → orderOf τ = 4 → sign (σ * τ) = 1 ∧ orderOf (σ * τ) ≠ 4) ∧
      (∀ σ : G, orderOf σ = 4 → sign σ = -1) ∧
      (∀ a b c d : Fin 4, [a, b, c, d].Nodup →
        [a, b, c, d].formPerm = swap a d * swap a c * swap a b) ∧
      (∀ σ ∈ A, orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3) ∧
      (c[0,1,2,3] : G) * c[0,1,2,3] = swap 0 2 * swap 1 3 ∧
      orderOf ((c[0,1,2,3] : G) * c[0,1,2,3]) = 2 ∧
      (c[0,1,2,3] : G) * c[0,1,3,2] = c[0,2,1] ∧
      orderOf ((c[0,1,2,3] : G) * c[0,1,3,2]) = 3 ∧
      orderOf (c[0,1,2,3] : G) = 4 ∧ orderOf (c[0,1,3,2] : G) = 4) := by
  have ords : ∀ σ : G, orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 := by
    intro σ
    have h : ∀ σ : G, σ = 1 ∨ (σ ^ 2 = 1 ∧ σ ≠ 1) ∨ (σ ^ 3 = 1 ∧ σ ≠ 1) ∨
        (σ ^ 4 = 1 ∧ σ ^ 2 ≠ 1) := by decide +kernel
    rcases h σ with h | h | h | h
    · exact Or.inl (orderOf_eq_one_iff.mpr h)
    · exact Or.inr (Or.inl ((ord2 σ).mpr h))
    · exact Or.inr (Or.inr (Or.inl ((ord3 σ).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((ord4 σ).mpr h)))
  have o4 : orderOf (c[0,1,2,3] : G) = 4 := (ord4 _).mpr (by decide +kernel)
  have zp : ∀ x : G, x ∈ Subgroup.zpowers (c[0,1,2,3] : G) ↔
      x = 1 ∨ x = c[0,1,2,3] ∨ x = swap 0 2 * swap 1 3 ∨ x = c[0,3,2,1] := by
    intro x
    have k : ∀ y : G, y ∈ (Finset.range 4).image ((c[0,1,2,3] : G) ^ ·) ↔
        y = 1 ∨ y = c[0,1,2,3] ∨ y = swap 0 2 * swap 1 3 ∨ y = c[0,3,2,1] := by decide +kernel
    rw [mem_zpowers_iff_mem_range_orderOf, o4]
    convert k x
  have notn : (c[0,2,3,1] : G) ∉ Subgroup.zpowers (c[0,1,2,3] : G) := by
    rw [zp]; decide +kernel
  have conj1 : swap 0 1 * c[0,1,2,3] * (swap 0 1)⁻¹ = (c[0,2,3,1] : G) := by decide +kernel
  have cardz : Nat.card (Subgroup.zpowers (c[0,1,2,3] : G)) = 4 := by
    rw [Nat.card_zpowers, o4]
  let W : Subgroup G :=
    { carrier := {x | x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3}
      one_mem' := Or.inl rfl
      mul_mem' := by
        have h : ∀ x y : G,
            (x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3) →
            (y = 1 ∨ y = swap 0 1 ∨ y = swap 2 3 ∨ y = swap 0 1 * swap 2 3) →
            (x * y = 1 ∨ x * y = swap 0 1 ∨ x * y = swap 2 3 ∨
              x * y = swap 0 1 * swap 2 3) := by decide +kernel
        exact fun {a b} hx hy => h a b hx hy
      inv_mem' := by
        have h : ∀ x : G,
            (x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3) →
            (x⁻¹ = 1 ∨ x⁻¹ = swap 0 1 ∨ x⁻¹ = swap 2 3 ∨ x⁻¹ = swap 0 1 * swap 2 3) := by
          decide +kernel
        exact fun {a} hx => h a hx }
  have hW : Subgroup.closure ({swap 0 1, swap 2 3} : Set G) = W := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have a : (swap 0 1 : G) ∈ Subgroup.closure ({swap 0 1, swap 2 3} : Set G) :=
        Subgroup.subset_closure (Or.inl rfl)
      have b : (swap 2 3 : G) ∈ Subgroup.closure ({swap 0 1, swap 2 3} : Set G) :=
        Subgroup.subset_closure (Or.inr rfl)
      rintro x (rfl | rfl | rfl | rfl)
      exacts [one_mem _, a, b, mul_mem a b]
  have cardW : Nat.card W = 4 := by
    classical
    let s : Finset G := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}
    have e : ∀ x : G, x ∈ W ↔ x ∈ s := by
      intro x
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      exact Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_finsetCard]
    decide +kernel
  have notW : (swap 0 2 : G) ∉ Subgroup.closure ({swap 0 1, swap 2 3} : Set G) := by
    rw [hW]
    change ¬ ((swap 0 2 : G) = 1 ∨ (swap 0 2 : G) = swap 0 1 ∨ (swap 0 2 : G) = swap 2 3 ∨
      (swap 0 2 : G) = swap 0 1 * swap 2 3)
    decide +kernel
  have onlyV : ∀ H : Subgroup G, Nat.card H = 4 → (H.Normal ↔ H = V) := by
    intro H hH
    constructor
    · intro n
      rcases normalInS H n with h | h | h | h
      · rw [h, Subgroup.card_bot] at hH; omega
      · exact h
      · rw [h, card_A] at hH; omega
      · rw [h, Subgroup.card_top, card_G] at hH; omega
    · rintro rfl; exact V_normal
  have twelve : ∀ H : Subgroup G, Nat.card H = 12 → H.Normal ∧ H.index = 2 ∧ H = A := by
    intro H hH
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [hH, card_G] at this
      omega
    refine ⟨Subgroup.normal_of_index_eq_two hi, hi, ?_⟩
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · change alternatingGroup (Fin 4) ≤ H
      rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
      intro σ hσ
      have h3 : σ ^ 3 = 1 := by
        rw [← IsThreeCycle.orderOf hσ]; exact pow_orderOf_eq_one σ
      have : σ = (σ ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
      rw [this]
      exact Subgroup.sq_mem_of_index_two hi _
    · rw [card_A, hH]
  have three : ∀ σ : G, orderOf σ = 3 → σ.IsThreeCycle :=
    elementsOfOrderThree.2.2.1
  have gen3 : Subgroup.closure {σ : G | orderOf σ = 3} = A := by
    have : {σ : G | orderOf σ = 3} = {σ : G | σ.IsThreeCycle} := by
      ext σ
      exact ⟨three σ, fun h => IsThreeCycle.orderOf h⟩
    rw [this, closure_three_cycles_eq_alternating]
  have An : A ≠ ⊤ := by
    intro h
    have := card_A
    rw [h, Subgroup.card_top, card_G] at this
    omega
  have sign4 : ∀ σ : G, orderOf σ = 4 → sign σ = -1 := by
    intro σ h
    have k : ∀ σ : G, σ ^ 4 = 1 → σ ^ 2 ≠ 1 → sign σ = -1 := by decide +kernel
    exact k σ ((ord4 σ).mp h).1 ((ord4 σ).mp h).2
  have ev : ∀ σ ∈ A, orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 := by
    intro σ hσ
    rcases ords σ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have := sign4 σ h
      rw [mem_alternatingGroup.mp hσ] at this
      exact absurd this (by decide)
  have prod : ∀ σ τ : G, orderOf σ = 4 → orderOf τ = 4 →
      sign (σ * τ) = 1 ∧ orderOf (σ * τ) ≠ 4 := by
    intro σ τ hσ hτ
    have s : sign (σ * τ) = 1 := by rw [map_mul, sign4 σ hσ, sign4 τ hτ]; decide
    refine ⟨s, fun h => ?_⟩
    rcases ev _ (mem_alternatingGroup.mpr s) with k | k | k <;> omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, zp, cardz, conj1, notn, hW ▸ cardW, by decide +kernel, notW, onlyV⟩,
    ⟨twelve, card_A⟩, ⟨gen3, An, ?_⟩, prod, sign4, by decide +kernel, ev, by decide +kernel,
    (ord2 _).mpr (by decide +kernel), by decide +kernel, (ord3 _).mpr (by decide +kernel), o4,
    (ord4 _).mpr (by decide +kernel)⟩
  · intro σ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ords σ
  · rintro ⟨σ, h⟩
    rcases ords σ with k | k | k | k <;> omega
  · intro h
    exact notn (conj1 ▸ (h _ cardz).conj_mem _ (Subgroup.mem_zpowers _) (swap 0 1))
  · intro σ h
    refine ⟨three σ h, (three σ h).sign⟩

/-! ## Exercise 6 -/

/-- x.grp.zoo.symmetric-group-s4.06.solution -/
theorem subgroupsOfOrderSix :
    (∀ H : Subgroup G, Nat.card H = 6 ↔ ∃ x : Fin 4, H = MulAction.stabilizer G x) ∧
    Function.Injective (fun x : Fin 4 => MulAction.stabilizer G x) ∧
    Nat.card {H : Subgroup G // Nat.card H = 6} = 4 ∧
    (∀ (x : Fin 4) (σ : G), σ ∈ MulAction.stabilizer G x ↔
      σ = 1 ∨ (σ.IsThreeCycle ∧ σ x = x) ∨ (σ.IsSwap ∧ σ x = x)) ∧
    (∀ x : Fin 4, (Finset.univ.filter (fun σ : G => σ ^ 3 = 1 ∧ σ ≠ 1 ∧ σ x = x)).card = 2 ∧
      (Finset.univ.filter (fun σ : G => σ.supportFinset.card = 2 ∧ σ x = x)).card = 3) ∧
    (∀ σ : G, σ ∈ MulAction.stabilizer G (3 : Fin 4) ↔
      σ ∈ ({1, c[0,1,2], c[0,2,1], swap 0 1, swap 0 2, swap 1 2} : Finset G)) := by
  have cs : ∀ x : Fin 4, Nat.card (MulAction.stabilizer G x) = 6 := by
    intro x
    have e : ∀ σ : G, σ ∈ MulAction.stabilizer G x ↔ σ x = x := fun σ => Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    revert x
    have h : ∀ x : Fin 4, Fintype.card {σ : G // σ x = x} = 6 := by decide +kernel
    intro x _
    exact h x
  have all : ∀ H : Subgroup G, Nat.card H = 6 → ∃ x : Fin 4, H = MulAction.stabilizer G x := by
    intro H hH
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
    have hc' : orderOf (c : G) = 3 := by rw [Subgroup.orderOf_coe, hc]
    have c3 := (ord3 _).mp hc'
    have fx : ∀ c : G, c ^ 3 = 1 → c ≠ 1 → ∃ x, c x = x := by decide +kernel
    obtain ⟨x, hx⟩ := fx _ c3.1 c3.2
    refine ⟨x, ?_⟩
    apply Subgroup.eq_of_le_of_card_ge ?_ (by rw [cs, hH])
    intro h hh
    let N : Subgroup H := Subgroup.zpowers c
    have hi : N.index = 2 := by
      have := N.card_mul_index
      rw [show Nat.card N = 3 by rw [Nat.card_zpowers, hc], hH] at this
      omega
    have nN : N.Normal := Subgroup.normal_of_index_eq_two hi
    have m : (⟨h, hh⟩ : H) * c * (⟨h, hh⟩ : H)⁻¹ ∈ N :=
      nN.conj_mem c (Subgroup.mem_zpowers c) _
    rw [mem_zpowers_iff_mem_range_orderOf, hc] at m
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp m
    have e' : (c : G) ^ k = h * c * h⁻¹ := congrArg Subtype.val e
    have d : h * (c : G) * h⁻¹ = c ∨ h * (c : G) * h⁻¹ = (c : G) ^ 2 := by
      have k3 : k < 3 := Finset.mem_range.mp hk
      interval_cases k
      · rw [pow_zero] at e'
        exact (c3.2 (conj_eq_one_iff.mp e'.symm)).elim
      · left; rw [← e', pow_one]
      · exact Or.inr e'.symm
    have fin : ∀ c : G, c ^ 3 = 1 → c ≠ 1 → ∀ x, c x = x → ∀ h : G,
        (h * c * h⁻¹ = c ∨ h * c * h⁻¹ = c ^ 2) → h x = x := by decide +kernel
    exact fin _ c3.1 c3.2 x hx h d
  have inj : Function.Injective (fun x : Fin 4 => MulAction.stabilizer G x) := by
    intro x y e
    have k : ∀ x y : Fin 4, (∀ σ : G, σ x = x → σ y = y) → x = y := by decide +kernel
    refine k x y (fun σ h => ?_)
    have : σ ∈ MulAction.stabilizer G x := h
    change MulAction.stabilizer G x = MulAction.stabilizer G y at e
    rw [e] at this
    exact this
  have iff : ∀ H : Subgroup G, Nat.card H = 6 ↔ ∃ x : Fin 4, H = MulAction.stabilizer G x :=
    fun H => ⟨all H, fun ⟨x, e⟩ => e ▸ cs x⟩
  refine ⟨iff, inj, ?_, ?_, by decide +kernel, ?_⟩
  · let f : Fin 4 → {H : Subgroup G // Nat.card H = 6} :=
      fun x => ⟨MulAction.stabilizer G x, cs x⟩
    have b : Function.Bijective f := by
      refine ⟨fun x y e => inj (congrArg Subtype.val e), fun H => ?_⟩
      obtain ⟨x, e⟩ := all H.1 H.2
      exact ⟨x, Subtype.ext e.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f b), Nat.card_fin]
  · intro x σ
    have k : ∀ (x : Fin 4) (σ : G), σ x = x ↔
        σ = 1 ∨ (σ.supportFinset.card = 3 ∧ σ x = x) ∨ (σ.supportFinset.card = 2 ∧ σ x = x) := by
      decide +kernel
    rw [← card_supportFinset_eq_three_iff, ← card_supportFinset_eq_two]
    exact k x σ
  · have k : ∀ σ : G, σ 3 = 3 ↔
        σ ∈ ({1, c[0,1,2], c[0,2,1], swap 0 1, swap 0 2, swap 1 2} : Finset G) := by
      decide +kernel
    exact k

/-! ## Exercise 7 -/

lemma zp2 (v : G) (h : v ^ 2 = 1) (x : G) :
    x ∈ Subgroup.zpowers v ↔ x = 1 ∨ x = v := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · left
      rw [_root_.zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, h, _root_.one_zpow]
    · right
      rw [_root_.zpow_add_one, _root_.zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, h,
        _root_.one_zpow, one_mul]
  · rintro (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]

/-- x.grp.zoo.symmetric-group-s4.07.solution -/
theorem normalNotTransitive :
    (∀ H K : Subgroup G,
      (K ≤ H ∧ (K.subgroupOf H).Normal ∧ H.Normal ∧ ¬ K.Normal) ↔
        H = V ∧ (K = Subgroup.zpowers v1 ∨ K = Subgroup.zpowers v2 ∨
          K = Subgroup.zpowers v3)) ∧
    (∀ x : G, (x ∈ Subgroup.zpowers v1 ↔ x = 1 ∨ x = v1) ∧
      (x ∈ Subgroup.zpowers v2 ↔ x = 1 ∨ x = v2) ∧
      (x ∈ Subgroup.zpowers v3 ↔ x = 1 ∨ x = v3)) ∧
    (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧
    swap 0 2 * v3 * (swap 0 2)⁻¹ = v1 ∧ v1 ∉ Subgroup.zpowers v3 ∧
    c[0,1,2] * v3 * (c[0,1,2])⁻¹ = v1 ∧
    (∃ g : G, (Subgroup.zpowers v3).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers v1) ∧
    (∃ g : G, (Subgroup.zpowers v3).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers v2) ∧
    (∀ K : Subgroup G, K ≤ A → ((K.subgroupOf A).Normal ↔ K = ⊥ ∨ K = V ∨ K = A)) ∧
    (∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = V ∨ H = A ∨ H = ⊤) := by
  have z1 := zp2 v1 (by decide +kernel)
  have z2 := zp2 v2 (by decide +kernel)
  have z3 := zp2 v3 (by decide +kernel)
  have comm : ∀ x y : G, x ∈ V → y ∈ V → x * y = y * x := by decide +kernel
  have nots : ∀ v : G, v ∈ V → v ≠ 1 →
      (Subgroup.zpowers v ≤ V ∧ ((Subgroup.zpowers v).subgroupOf V).Normal ∧
        ¬ (Subgroup.zpowers v).Normal) := by
    intro v hv h1
    have le : Subgroup.zpowers v ≤ V := Subgroup.zpowers_le.mpr hv
    refine ⟨le, ⟨fun n hn g => ?_⟩, fun n => ?_⟩
    · have : g * n * g⁻¹ = n := by
        apply Subtype.ext
        change (g : G) * n * (g : G)⁻¹ = n
        rw [comm _ _ g.2 n.2, mul_inv_cancel_right]
      rw [this]; exact hn
    · have sq : ∀ v : G, v ∈ V → v ^ 2 = 1 := by decide +kernel
      have k : ∀ v : G, v ∈ V → v ≠ 1 → ∃ g : G, g * v * g⁻¹ ≠ 1 ∧ g * v * g⁻¹ ≠ v := by
        decide +kernel
      obtain ⟨g, a, b⟩ := k v hv h1
      rcases (zp2 v (sq v hv) _).mp (n.conj_mem v (Subgroup.mem_zpowers v) g) with h | h
      exacts [a h, b h]
  have m1 : v1 ∈ V := Or.inr (Or.inl rfl)
  have m2 : v2 ∈ V := Or.inr (Or.inr (Or.inl rfl))
  have m3 : v3 ∈ V := Or.inr (Or.inr (Or.inr rfl))
  have Sn : ∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = V ∨ H = A ∨ H = ⊤ := by
    intro H
    refine ⟨normalInS H, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    exacts [inferInstance, V_normal, inferInstance, inferInstance]
  have main : ∀ H K : Subgroup G,
      (K ≤ H ∧ (K.subgroupOf H).Normal ∧ H.Normal ∧ ¬ K.Normal) ↔
        H = V ∧ (K = Subgroup.zpowers v1 ∨ K = Subgroup.zpowers v2 ∨
          K = Subgroup.zpowers v3) := by
    intro H K
    constructor
    · rintro ⟨le, nK, nH, nn⟩
      rcases normalInS H nH with rfl | rfl | rfl | rfl
      · rw [le_bot_iff] at le
        subst le
        exact (nn inferInstance).elim
      · refine ⟨rfl, ?_⟩
        have nb : K ≠ ⊥ := by rintro rfl; exact nn inferInstance
        have nv : K ≠ V := by rintro rfl; exact nn V_normal
        obtain ⟨⟨k, hk⟩, k1⟩ := K.ne_bot_iff_exists_ne_one.mp nb
        have k1' : k ≠ 1 := fun e => k1 (Subtype.ext e)
        have eq : K = Subgroup.zpowers k := by
          refine le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.mpr hk)
          by_contra hxk
          have x1 : x ≠ 1 := fun e => hxk (e ▸ one_mem _)
          have xk : x ≠ k := fun e => hxk (e ▸ Subgroup.mem_zpowers _)
          have gen : ∀ x k : G, x ∈ V → k ∈ V → x ≠ 1 → k ≠ 1 → x ≠ k →
              ∀ w : G, w ∈ V → w = 1 ∨ w = x ∨ w = k ∨ w = x * k := by decide +kernel
          apply nv
          refine le_antisymm le (fun w hw => ?_)
          rcases gen x k (le hx) (le hk) x1 k1' xk w hw with rfl | rfl | rfl | rfl
          exacts [one_mem _, hx, hk, mul_mem hx hk]
        rcases mem_V.mp (le hk) with h | h | h | h
        · exact (k1' h).elim
        · exact Or.inl (h ▸ eq)
        · exact Or.inr (Or.inl (h ▸ eq))
        · exact Or.inr (Or.inr (h ▸ eq))
      · rcases (A_normal_iff K le).mp nK with rfl | rfl | rfl
        exacts [(nn inferInstance).elim, (nn V_normal).elim, (nn inferInstance).elim]
      · refine (nn ⟨fun n hn g => ?_⟩).elim
        have := nK.conj_mem ⟨n, Subgroup.mem_top _⟩ (Subgroup.mem_subgroupOf.mpr hn)
          ⟨g, Subgroup.mem_top _⟩
        exact Subgroup.mem_subgroupOf.mp this
    · rintro ⟨rfl, rfl | rfl | rfl⟩
      · have h := nots v1 m1 (by decide +kernel)
        exact ⟨h.1, h.2.1, V_normal, h.2.2⟩
      · have h := nots v2 m2 (by decide +kernel)
        exact ⟨h.1, h.2.1, V_normal, h.2.2⟩
      · have h := nots v3 m3 (by decide +kernel)
        exact ⟨h.1, h.2.1, V_normal, h.2.2⟩
  have mp : ∀ g w : G, g * v3 * g⁻¹ = w →
      (Subgroup.zpowers v3).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers w := by
    intro g w e
    rw [MonoidHom.map_zpowers, ← e]
    rfl
  have k2 : ∃ g : G, g * v3 * g⁻¹ = v2 := by decide +kernel
  have c1 : swap 0 2 * v3 * (swap 0 2)⁻¹ = v1 := by decide +kernel
  refine ⟨main, fun x => ⟨z1 x, z2 x, z3 x⟩, fun x hx y hy => comm x y hx hy, c1, ?_,
    by decide +kernel, ⟨_, mp _ _ c1⟩, ?_, A_normal_iff, Sn⟩
  · rw [z3]; decide +kernel
  · obtain ⟨g, hg⟩ := k2
    exact ⟨g, mp g _ hg⟩

/-! ## Exercise 8 -/

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

/-- Representatives of the four diagonals. -/
def u : Fin 4 → (Fin 3 → ℝ) := ![![1,1,1], ![-1,1,1], ![1,-1,1], ![1,1,-1]]

/-- The matrix sends diagonal `i` to diagonal `σ i`. -/
def Acts (R : M) (σ : G) : Prop := ∀ i, R *ᵥ u i = u (σ i) ∨ R *ᵥ u i = -u (σ i)

/-- `(x, y, z) ↦ (-x, z, y)` -/
def g : M := !![-1,0,0; 0,0,1; 0,1,0]
/-- `(x, y, z) ↦ (x, -y, -z)` -/
def h : M := !![1,0,0; 0,-1,0; 0,0,-1]

/-- x.grp.zoo.symmetric-group-s4.08.solution -/
theorem cubeHalfTurns :
    -- the first rotation
    (g ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ g.det = 1 ∧ g * g = 1 ∧ g ≠ 1 ∧
      (∀ x y z : ℝ, g *ᵥ ![x,y,z] = ![-x,z,y]) ∧
      (∀ p : Fin 3 → ℝ, g *ᵥ p = p ↔ ∃ t : ℝ, p = t • ![0,1,1]) ∧
      g *ᵥ u 0 = u 1 ∧ g *ᵥ u 1 = u 0 ∧ g *ᵥ u 2 = -u 2 ∧ g *ᵥ u 3 = -u 3 ∧
      Acts g (swap 0 1)) ∧
    -- the edge and the opposite edge
    ((1/2 : ℝ) • (u 0 + u 1) = ![0,1,1] ∧ (1/2 : ℝ) • (-u 0 + -u 1) = ![0,-1,-1]) ∧
    -- all rotations acting as (12)(34)
    (∀ R : M, (R ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ Acts R (swap 0 1 * swap 2 3)) ↔ R = h) ∧
    (h * h = 1 ∧ h ≠ 1 ∧ (∀ x y z : ℝ, h *ᵥ ![x,y,z] = ![x,-y,-z]) ∧
      (∀ p : Fin 3 → ℝ, h *ᵥ p = p ↔ ∃ t : ℝ, p = t • ![1,0,0]) ∧
      h *ᵥ u 0 = -u 1 ∧ h *ᵥ u 1 = -u 0 ∧ h *ᵥ u 2 = u 3 ∧ h *ᵥ u 3 = u 2) := by
  have fg : ∀ x y z : ℝ, g *ᵥ ![x,y,z] = ![-x,z,y] := by
    intro x y z
    ext i; fin_cases i <;> simp [g, mulVec, dotProduct, Fin.sum_univ_three]
  have fh : ∀ x y z : ℝ, h *ᵥ ![x,y,z] = ![x,-y,-z] := by
    intro x y z
    ext i; fin_cases i <;> simp [h, mulVec, dotProduct, Fin.sum_univ_three]
  have dg : g.det = 1 := by simp [g, det_fin_three]
  have dh : h.det = 1 := by simp [h, det_fin_three]
  have sg : g * g = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_three]
  have sh : h * h = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, Matrix.mul_apply, Fin.sum_univ_three]
  have tg : gᵀ = g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g]
  have th : hᵀ = h := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  have og : g ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr (by
      change gᵀ * g = 1; rw [tg, sg]), dg⟩
  have oh : h ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr (by
      change hᵀ * h = 1; rw [th, sh]), dh⟩
  have eta : ∀ p : Fin 3 → ℝ, p = ![p 0, p 1, p 2] := by
    intro p; ext i; fin_cases i <;> rfl
  have g0 : g *ᵥ u 0 = u 1 := by simp [u, fg]
  have g1 : g *ᵥ u 1 = u 0 := by simp [u, fg]
  have g2 : g *ᵥ u 2 = -u 2 := by simp [u, fg]
  have g3 : g *ᵥ u 3 = -u 3 := by simp [u, fg]
  have h0 : h *ᵥ u 0 = -u 1 := by simp [u, fh]
  have h1 : h *ᵥ u 1 = -u 0 := by simp [u, fh]
  have h2 : h *ᵥ u 2 = u 3 := by simp [u, fh]
  have h3 : h *ᵥ u 3 = u 2 := by simp [u, fh]
  have s0 : (swap 0 1 : G) 0 = 1 := by decide
  have s1 : (swap 0 1 : G) 1 = 0 := by decide
  have s2 : (swap 0 1 : G) 2 = 2 := by decide
  have s3 : (swap 0 1 : G) 3 = 3 := by decide
  have p0 : (swap 0 1 * swap 2 3 : G) 0 = 1 := by decide
  have p1 : (swap 0 1 * swap 2 3 : G) 1 = 0 := by decide
  have p2 : (swap 0 1 * swap 2 3 : G) 2 = 3 := by decide
  have p3 : (swap 0 1 * swap 2 3 : G) 3 = 2 := by decide
  have ag : Acts g (swap 0 1) := by
    intro i
    fin_cases i
    · left; change g *ᵥ u 0 = u ((swap 0 1 : G) 0); rw [s0, g0]
    · left; change g *ᵥ u 1 = u ((swap 0 1 : G) 1); rw [s1, g1]
    · right; change g *ᵥ u 2 = -u ((swap 0 1 : G) 2); rw [s2, g2]
    · right; change g *ᵥ u 3 = -u ((swap 0 1 : G) 3); rw [s3, g3]
  have ah : Acts h (swap 0 1 * swap 2 3) := by
    intro i
    fin_cases i
    · right; change h *ᵥ u 0 = -u ((swap 0 1 * swap 2 3 : G) 0); rw [p0, h0]
    · right; change h *ᵥ u 1 = -u ((swap 0 1 * swap 2 3 : G) 1); rw [p1, h1]
    · left; change h *ᵥ u 2 = u ((swap 0 1 * swap 2 3 : G) 2); rw [p2, h2]
    · left; change h *ᵥ u 3 = u ((swap 0 1 * swap 2 3 : G) 3); rw [p3, h3]
  have uniq : ∀ R : M, R.det = 1 → Acts R (swap 0 1 * swap 2 3) → R = h := by
    intro R dR aR
    have signs : ∀ i : Fin 4, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        R *ᵥ u i = s • u ((swap 0 1 * swap 2 3 : G) i) := by
      intro i
      rcases aR i with e | e
      · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact e⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul]; exact e⟩
    obtain ⟨a, ha, ea⟩ := signs 0
    obtain ⟨b, -, eb⟩ := signs 1
    obtain ⟨c, -, ec⟩ := signs 2
    obtain ⟨d, -, ed⟩ := signs 3
    rw [p0] at ea
    rw [p1] at eb
    rw [p2] at ec
    rw [p3] at ed
    have rel : u 1 + u 2 + u 3 = u 0 := by
      ext i; fin_cases i <;> norm_num [u]
    have e := congrArg (R *ᵥ ·) rel
    simp only [mulVec_add, ea, eb, ec, ed] at e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp [u] at e0 e1 e2
    have hb : b = -a ∨ b = a := Or.inr (by linarith)
    have bb : b = a := by linarith
    have cc : c = -a := by linarith
    have dd : d = -a := by linarith
    have Ra : R = (-a) • h := by
      rw [bb] at eb
      rw [cc] at ec
      rw [dd] at ed
      apply Matrix.ext_of_mulVec_single
      intro j
      have s1 : (Pi.single j 1 : Fin 3 → ℝ) =
          (1/2 : ℝ) • ((if j = 0 then u 2 + u 3 else if j = 1 then u 1 + u 3 else u 1 + u 2)) := by
        ext i; fin_cases j <;> fin_cases i <;> norm_num [u]
      have k1 : R *ᵥ u 1 = ((-a) • h) *ᵥ u 1 := by
        rw [eb, smul_mulVec, h1, smul_neg, neg_smul, neg_neg]
      have k2 : R *ᵥ u 2 = ((-a) • h) *ᵥ u 2 := by rw [ec, smul_mulVec, h2]
      have k3 : R *ᵥ u 3 = ((-a) • h) *ᵥ u 3 := by rw [ed, smul_mulVec, h3]
      rw [s1, mulVec_smul, mulVec_smul]
      congr 1
      split_ifs <;> rw [mulVec_add, mulVec_add] <;> simp only [k1, k2, k3]
    rcases ha with rfl | rfl
    · rw [Ra, neg_one_smul, det_neg, dh] at dR
      norm_num at dR
    · rw [Ra, neg_neg, one_smul]
  refine ⟨⟨og, dg, sg, ?_, fg, ?_, g0, g1, g2, g3, ag⟩, ⟨?_, ?_⟩, ?_,
    sh, ?_, fh, ?_, h0, h1, h2, h3⟩
  · intro e
    have := congrFun (congrFun e 0) 0
    norm_num [g] at this
  · intro p
    constructor
    · intro e
      rw [eta p, fg] at e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp at e0 e1
      refine ⟨p 1, ?_⟩
      have a : p 0 = 0 := by linarith
      ext i; fin_cases i <;> simp [a, e1]
    · rintro ⟨t, rfl⟩
      rw [mulVec_smul, fg]; simp
  · ext i; fin_cases i <;> norm_num [u]
  · ext i; fin_cases i <;> norm_num [u]
  · intro R
    constructor
    · rintro ⟨m, a⟩
      exact uniq R (mem_specialOrthogonalGroup_iff.mp m).2 a
    · rintro rfl
      exact ⟨oh, ah⟩
  · intro e
    have := congrFun (congrFun e 1) 1
    norm_num [h] at this
  · intro p
    constructor
    · intro e
      rw [eta p, fh] at e
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simp at e1 e2
      refine ⟨p 0, ?_⟩
      have a : p 1 = 0 := by linarith
      have b : p 2 = 0 := by linarith
      ext i; fin_cases i <;> simp [a, b]
    · rintro ⟨t, rfl⟩
      rw [mulVec_smul, fh]; simp

end Arche.Lessons.Sol.L8.B33
