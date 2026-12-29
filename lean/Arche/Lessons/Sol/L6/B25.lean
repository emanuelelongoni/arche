import Mathlib
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table

/-!
Solutions of the Frattini subgroup exercises 7 to 14 (lane 6, batch B25).
The Frattini subgroup is Mathlib's `frattini`; a maximal subgroup is a coatom of the subgroup lattice.
-/

namespace Arche.Lessons.Sol.L6.B25

open Subgroup

universe u

/-! ### General facts -/

lemma coatom_of_prime_index {G : Type*} [Group G] {H : Subgroup G} (h : H.index.Prime) :
    IsCoatom H := by
  refine ⟨fun e => by rw [e, index_top] at h; exact Nat.not_prime_one h, fun K hK => ?_⟩
  have hm := relIndex_mul_index hK.le
  have h1 : H.relIndex K ≠ 1 := fun e => hK.not_ge (relIndex_eq_one.mp e)
  rcases (Nat.dvd_prime h).mp (Dvd.intro_left _ hm) with e | e
  · exact index_eq_one.mp e
  · rw [e] at hm
    exact absurd (Nat.eq_of_mul_eq_mul_right h.pos (hm.trans (one_mul _).symm)) h1

lemma coatom_of_card {G : Type*} [Group G] {H : Subgroup G} {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hH : Nat.card H = n) (hG : Nat.card G = n * p) : IsCoatom H := by
  apply coatom_of_prime_index
  have := H.card_mul_index
  rw [hH, hG] at this
  rw [Nat.eq_of_mul_eq_mul_left hn this]; exact hp

lemma le_frattini {G : Type*} [Group G] {N : Subgroup G}
    (h : ∀ M : Subgroup G, IsCoatom M → N ≤ M) : N ≤ frattini G := by
  unfold frattini Order.radical
  exact le_iInf₂ h

lemma mul_of_sup_top {G : Type*} [Group G] {N M : Subgroup G} [N.Normal] (h : M ⊔ N = ⊤) (g : G) :
    ∃ m ∈ M, ∃ n ∈ N, m * n = g :=
  mem_sup_of_normal_right.mp (h ▸ mem_top g)

/-! ### Exercise 7 -/

/-- `x.grp.nilpotent.frattini-subgroup.07.solution`, part (a). -/
theorem cyclic_of_quotient {G : Type*} [Group G] [Finite G]
    (h : IsCyclic (G ⧸ frattini G)) : IsCyclic G := by
  obtain ⟨x, hx⟩ := h.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have : zpowers g ⊔ frattini G = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hx (y : G ⧸ frattini G))
    have hm' : ((g ^ m : G) : G ⧸ frattini G) = y := by simpa using hm
    have := QuotientGroup.eq.mp hm'
    have e : y = g ^ m * ((g ^ m)⁻¹ * y) := by group
    rw [e]
    exact mul_mem_sup (zpow_mem (mem_zpowers g) m) this
  have top := frattini_nongenerating this
  exact ⟨g, fun y => show y ∈ zpowers g by rw [top]; trivial⟩

/-- `x.grp.nilpotent.frattini-subgroup.07.solution`. -/
theorem solution07 {G : Type*} [Group G] [Finite G] :
    (IsCyclic (G ⧸ frattini G) → IsCyclic G) ∧
    (∀ p : ℕ, p.Prime → Nat.card (G ⧸ frattini G) = p →
      IsCyclic G ∧ ∃ k, 1 ≤ k ∧ Nat.card G = p ^ k) := by
  refine ⟨cyclic_of_quotient, fun p hp hc => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have cyc : IsCyclic G := cyclic_of_quotient (isCyclic_of_prime_card hc)
  refine ⟨cyc, ?_⟩
  obtain ⟨g, hg⟩ := cyc.exists_generator
  have hn : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have pos : 0 < Nat.card G := Nat.card_pos
  have only : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p := by
    intro q hq hd
    have ho : orderOf (g ^ q) = Nat.card G / q := by
      rw [orderOf_pow_of_dvd hq.ne_zero (hn ▸ hd), hn]
    have hi : (zpowers (g ^ q)).index = q := by
      have := (zpowers (g ^ q)).card_mul_index
      rw [Nat.card_zpowers, ho] at this
      have e := Nat.div_mul_cancel hd
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd pos hd) hq.pos)
        (this.trans e.symm)
    have co : IsCoatom (zpowers (g ^ q)) := coatom_of_prime_index (by rw [hi]; exact hq)
    have := index_dvd_of_le (frattini_le_coatom co)
    rw [hi, index_eq_card, hc] at this
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp this
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) pos.ne' (fun hq hd => only _ hq hd)
  refine ⟨_, ?_, hpow⟩
  by_contra hk
  have h0 : (Nat.card G).primeFactorsList.length = 0 := by omega
  rw [h0, pow_zero] at hpow
  have : Nat.card (G ⧸ frattini G) ∣ Nat.card G := card_quotient_dvd_card _
  rw [hc, hpow, Nat.dvd_one] at this
  exact hp.one_lt.ne' this

/-! ### Exercise 8 -/

lemma card_preimage {A B : Type*} [Group A] [Group B] (f : A →* B) (hf : Function.Surjective f)
    (S : Set B) : (f ⁻¹' S).ncard = Nat.card f.ker * S.ncard := by
  choose s hs using hf
  let e : (f ⁻¹' S) ≃ f.ker × S :=
    { toFun := fun x => (⟨(s (f x.1))⁻¹ * x.1, by simp [MonoidHom.mem_ker, hs]⟩, ⟨f x.1, x.2⟩)
      invFun := fun y => ⟨s y.2.1 * y.1.1, by
        have : f y.1.1 = 1 := y.1.2
        simp [Set.mem_preimage, hs, this]⟩
      left_inv := fun x => by simp
      right_inv := fun y => by
        have : f y.1.1 = 1 := y.1.2
        ext <;> simp [hs, this] }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod]

/-- `x.grp.nilpotent.frattini-subgroup.08.solution`. -/
theorem solution08 {G : Type*} [Group G] [Finite G] (d : ℕ) (_hd : 1 ≤ d) :
    (∀ g : Fin d → G, closure (Set.range g) = ⊤ ↔
      closure (Set.range fun i => (g i : G ⧸ frattini G)) = ⊤) ∧
    {g : Fin d → G | closure (Set.range g) = ⊤}.ncard =
      Nat.card (frattini G) ^ d *
        {h : Fin d → G ⧸ frattini G | closure (Set.range h) = ⊤}.ncard ∧
    (∀ (N : Subgroup G) [N.Normal] (S : Set G), closure S = ⊤ →
      closure (QuotientGroup.mk' N '' S) = ⊤) ∧
    (∃ N : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), Nat.card N = 2 ∧
      (∃ g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
        zpowers g ⊔ N = ⊤) ∧
      ∀ g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), zpowers g ≠ ⊤) := by
  have img : ∀ (N : Subgroup G) [N.Normal] (S : Set G), closure S = ⊤ →
      closure (QuotientGroup.mk' N '' S) = ⊤ := by
    intro N _ S hS
    rw [← MonoidHom.map_closure, hS,
      map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have key : ∀ g : Fin d → G, closure (Set.range g) = ⊤ ↔
      closure (Set.range fun i => (g i : G ⧸ frattini G)) = ⊤ := by
    intro g
    have er : (Set.range fun i => (g i : G ⧸ frattini G))
        = QuotientGroup.mk' (frattini G) '' Set.range g := by
      rw [← Set.range_comp]; rfl
    rw [er]
    refine ⟨img _ _, fun h => frattini_nongenerating ?_⟩
    rw [← MonoidHom.map_closure] at h
    have := congrArg (comap (QuotientGroup.mk' (frattini G))) h
    rwa [comap_map_eq, QuotientGroup.ker_mk', comap_top] at this
  refine ⟨key, ?_, img, ?_⟩
  · let f : (Fin d → G) →* (Fin d → G ⧸ frattini G) :=
      { toFun := fun g i => (g i : G ⧸ frattini G)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hf : Function.Surjective f := by
      intro h
      choose g hg using fun i => QuotientGroup.mk'_surjective (frattini G) (h i)
      exact ⟨g, funext hg⟩
    have e : {g : Fin d → G | closure (Set.range g) = ⊤}
        = f ⁻¹' {h | closure (Set.range h) = ⊤} := by
      ext g; exact key g
    have hk : Nat.card f.ker = Nat.card (frattini G) ^ d := by
      let e : f.ker ≃ (Fin d → frattini G) :=
        { toFun := fun x i => ⟨x.1 i, (QuotientGroup.eq_one_iff _).mp (congrFun x.2 i)⟩
          invFun := fun y => ⟨fun i => (y i).1, funext fun i =>
            (QuotientGroup.eq_one_iff _).mpr (y i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]
    rw [e, card_preimage f hf, hk]
  · refine ⟨zpowers (Multiplicative.ofAdd 1, 1), ?_, ⟨(1, Multiplicative.ofAdd 1), ?_⟩, ?_⟩
    · rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    · rw [eq_top_iff]
      rintro ⟨x, y⟩ _
      have e : ((x, y) : Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
          = (1, y) * (x, 1) := by simp
      rw [e]
      have h2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
      refine mul_mem_sup ?_ ?_
      · rcases h2 y with h | h <;> rw [h]
        · exact one_mem _
        · exact mem_zpowers _
      · rcases h2 x with h | h <;> rw [h]
        · exact one_mem _
        · exact mem_zpowers _
    · intro g h
      have hs : ∀ g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), g ^ 2 = 1 := by decide
      have := orderOf_le_of_pow_eq_one two_pos (hs g)
      rw [← Nat.card_zpowers, h, card_top] at this
      simp at this

/-! ### The group of order 20 (exercises 10 and 11) -/

/-- The maps `x ↦ a x + b` of `F₅` with `a ≠ 0`. -/
def F := (ZMod 5)ˣ × ZMod 5

instance : DecidableEq F := inferInstanceAs (DecidableEq ((ZMod 5)ˣ × ZMod 5))
instance : Fintype F := inferInstanceAs (Fintype ((ZMod 5)ˣ × ZMod 5))

instance : Group F where
  mul g h := (g.1 * h.1, (g.1 : ZMod 5) * h.2 + g.2)
  one := ((1 : (ZMod 5)ˣ), (0 : ZMod 5))
  inv g := (g.1⁻¹, -((g.1⁻¹ : (ZMod 5)ˣ) : ZMod 5) * g.2)
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- The action of `F` on `F₅`. -/
def act (g : F) (x : ZMod 5) : ZMod 5 := (g.1 : ZMod 5) * x + g.2

lemma act_facts : (∀ g h x, act (g * h) x = act g (act h x)) ∧ (∀ x, act 1 x = x) ∧
    (∀ g h, (∀ x, act g x = act h x) → g = h) := by
  refine ⟨by decide, by decide, by decide⟩

/-- The stabiliser of the point `c`. -/
def Stab (c : ZMod 5) : Subgroup F where
  carrier := {g | act g c = c}
  mul_mem' {g h} hg hh := by
    show act (g * h) c = c
    rw [act_facts.1, hh, hg]
  one_mem' := act_facts.2.1 c
  inv_mem' {g} hg := by
    show act g⁻¹ c = c
    conv_lhs => rw [← hg]
    rw [← act_facts.1, inv_mul_cancel, act_facts.2.1]

instance (c) : DecidablePred (· ∈ Stab c) := fun g => inferInstanceAs (Decidable (act g c = c))

lemma card_F : Nat.card F = 20 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_Stab0 : Nat.card (Stab 0) = 4 := by rw [Nat.card_eq_fintype_card]; decide
lemma card_Stab1 : Nat.card (Stab 1) = 4 := by rw [Nat.card_eq_fintype_card]; decide

lemma coatom_Stab0 : IsCoatom (Stab 0) :=
  coatom_of_card (p := 5) (n := 4) (by norm_num) (by norm_num) card_Stab0 card_F
lemma coatom_Stab1 : IsCoatom (Stab 1) :=
  coatom_of_card (p := 5) (n := 4) (by norm_num) (by norm_num) card_Stab1 card_F

lemma stab_inf : Stab 0 ⊓ Stab 1 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have : ∀ g : F, g ∈ Stab 0 → g ∈ Stab 1 → g = 1 := by decide
  exact mem_bot.mpr (this g hg.1 hg.2)

/-- `x ↦ 2 x`. -/
def two : F := (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5), 0)
/-- `x ↦ 4 x`. -/
def four : F := (ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 5), 0)

/-- The group `L = {x ↦ x, x ↦ 4x}`. -/
def L : Subgroup F := zpowers four

lemma card_L : Nat.card L = 2 := by
  rw [L, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

lemma mem_L (g : F) : g ∈ L ↔ g = 1 ∨ g = four := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
    have h2 : four ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat]; decide
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma L_le : L ≤ Stab 0 := by
  rw [L, zpowers_le]; show act four 0 = 0; decide

lemma two_mem : two ∈ Stab 0 := by show act two 0 = 0; decide

lemma stab0_cases (g : F) (h : g ∈ Stab 0) : g = 1 ∨ g = two ∨ g = four ∨ g = two * four := by
  have : ∀ g : F, g ∈ Stab 0 → g = 1 ∨ g = two ∨ g = four ∨ g = two * four := by decide
  exact this g h

lemma stab0_cyclic : IsCyclic (Stab 0) := by
  refine ⟨⟨two, two_mem⟩, fun g => ?_⟩
  have : ∀ g : F, g ∈ Stab 0 → ∃ k : Fin 4, two ^ (k : ℕ) = g := by decide
  obtain ⟨k, hk⟩ := this g.1 g.2
  exact ⟨(k : ℕ), Subtype.ext (by simpa using hk)⟩

lemma bot_lt_L : (⊥ : Subgroup F) < L := by
  refine bot_lt_iff_ne_bot.mpr fun h => ?_
  have := card_L
  rw [h, card_bot] at this
  omega

lemma L_lt : L < Stab 0 := by
  refine lt_of_le_of_ne L_le fun h => ?_
  have := card_L
  rw [h, card_Stab0] at this
  omega

lemma stab_one_not_coatom : ¬ IsCoatom ((Stab 1).subgroupOf (Stab 0)) := by
  have e : (Stab 1).subgroupOf (Stab 0) = ⊥ := by
    rw [subgroupOf_eq_bot, disjoint_iff, inf_comm, stab_inf]
  rw [e]
  intro h
  have h1 : (⊥ : Subgroup (Stab 0)) < L.subgroupOf (Stab 0) := by
    refine bot_lt_iff_ne_bot.mpr fun h => ?_
    rw [subgroupOf_eq_bot] at h
    exact bot_lt_L.ne' (h.eq_bot_of_le L_le)
  have h2 := h.2 _ h1
  rw [subgroupOf_eq_top] at h2
  exact L_lt.not_ge h2

lemma stab_one_not_normal : ¬ (Stab 1).Normal := by
  intro h
  have h1 := h.conj_mem four
  have : ∃ n g : F, n ∈ Stab 1 ∧ g * n * g⁻¹ ∉ Stab 1 := by decide
  obtain ⟨n, g, hn, hg⟩ := this
  exact hg (h.conj_mem n hn g)

lemma frattini_F : frattini F = ⊥ := by
  rw [eq_bot_iff, ← stab_inf]
  exact le_inf (frattini_le_coatom coatom_Stab0) (frattini_le_coatom coatom_Stab1)

lemma frattini_stab0 : (frattini (Stab 0)).map (Stab 0).subtype = L := by
  have e : frattini (Stab 0) = L.subgroupOf (Stab 0) := by
    apply le_antisymm
    · refine frattini_le_coatom (coatom_of_card (p := 2) (n := 2) Nat.prime_two two_pos ?_ ?_)
      · rw [Nat.card_congr (subgroupOfEquivOfLe L_le).toEquiv, card_L]
      · rw [card_Stab0]
    · apply le_frattini
      intro K hK x hx
      have hx' : (x : F) = 1 ∨ (x : F) = four := (mem_L _).mp hx
      rcases hx' with h | h
      · have : x = 1 := Subtype.ext h
        rw [this]; exact one_mem _
      by_contra hxK
      have h4 : two ^ 2 = four := by decide
      have h4' : (two * four) ^ 2 = four := by decide
      have hbot : K = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        rw [mem_bot]
        rcases stab0_cases y.1 y.2 with c | c | c | c
        · exact Subtype.ext c
        · have : y ^ 2 = x := Subtype.ext (by simp [c, h, h4])
          exact absurd (this ▸ pow_mem hy 2) hxK
        · have : y = x := Subtype.ext (c.trans h.symm)
          exact absurd (this ▸ hy) hxK
        · have : y ^ 2 = x := Subtype.ext (by simp [c, h, h4'])
          exact absurd (this ▸ pow_mem hy 2) hxK
      have h1 : (⊥ : Subgroup (Stab 0)) < L.subgroupOf (Stab 0) := by
        refine bot_lt_iff_ne_bot.mpr fun h => ?_
        rw [subgroupOf_eq_bot] at h
        exact bot_lt_L.ne' (h.eq_bot_of_le L_le)
      have h2 := (hbot ▸ hK).2 _ h1
      rw [subgroupOf_eq_top] at h2
      exact L_lt.not_ge h2
  rw [e]
  exact map_subgroupOf_eq_of_le L_le

/-! ### Exercise 10 -/

/-- `x.grp.nilpotent.frattini-subgroup.10.solution`. -/
theorem solution10 :
    (∀ (G : Type*) [Group G] [Finite G] (U K : Subgroup G) [K.Normal],
      K ≤ (frattini U).map U.subtype →
      (∀ M : Subgroup G, IsCoatom M → ¬ K ≤ M →
        (∀ g : G, ∃ k ∈ K, ∃ m ∈ M, k * m = g) ∧
        (∀ u ∈ U, ∃ k ∈ K, ∃ m ∈ U ⊓ M, k * m = u) ∧
        (∀ u ∈ U, ∃ k ∈ (frattini U).map U.subtype, ∃ m ∈ U ⊓ M, k * m = u) ∧
        U ⊓ M = U ∧ K ≤ M) ∧
      K ≤ frattini G) ∧
    (∃ U M : Subgroup F, IsCoatom M ∧ ¬ IsCoatom (M.subgroupOf U) ∧ ¬ M.Normal) := by
  refine ⟨?_, Stab 0, Stab 1, coatom_Stab1, stab_one_not_coatom, stab_one_not_normal⟩
  intro G _ _ U K _ hK
  have hKU : K ≤ U := hK.trans (map_subtype_le _)
  have main : ∀ M : Subgroup G, IsCoatom M → ¬ K ≤ M →
      (∀ g : G, ∃ k ∈ K, ∃ m ∈ M, k * m = g) ∧
      (∀ u ∈ U, ∃ k ∈ K, ∃ m ∈ U ⊓ M, k * m = u) ∧
      (∀ u ∈ U, ∃ k ∈ (frattini U).map U.subtype, ∃ m ∈ U ⊓ M, k * m = u) ∧
      U ⊓ M = U ∧ K ≤ M := by
    intro M hM hn
    have top : K ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right fun e => hn (e ▸ le_sup_left))
    have l3 : ∀ g : G, ∃ k ∈ K, ∃ m ∈ M, k * m = g := fun g =>
      mem_sup_of_normal_left.mp (top ▸ mem_top g)
    have l7 : ∀ u ∈ U, ∃ k ∈ K, ∃ m ∈ U ⊓ M, k * m = u := by
      intro u hu
      obtain ⟨k, hk, m, hm, rfl⟩ := l3 u
      refine ⟨k, hk, m, ⟨?_, hm⟩, rfl⟩
      simpa using mul_mem (inv_mem (hKU hk)) hu
    have l1 : ∀ u ∈ U, ∃ k ∈ (frattini U).map U.subtype, ∃ m ∈ U ⊓ M, k * m = u := by
      intro u hu
      obtain ⟨k, hk, m, hm, e⟩ := l7 u hu
      exact ⟨k, hK hk, m, hm, e⟩
    have l8 : M.subgroupOf U = ⊤ := by
      apply frattini_nongenerating
      rw [eq_top_iff]
      rintro u -
      obtain ⟨k, hk, m, hm, e⟩ := l1 u.1 u.2
      obtain ⟨k', hk', rfl⟩ := hk
      have : u = k' * ⟨m, hm.1⟩ := Subtype.ext e.symm
      rw [this, sup_comm]
      exact mul_mem_sup hk' (show m ∈ M from hm.2)
    have hUM : U ≤ M := subgroupOf_eq_top.mp l8
    exact ⟨l3, l7, l1, inf_eq_left.mpr hUM, hKU.trans hUM⟩
  refine ⟨main, le_frattini fun M hM => ?_⟩
  by_contra hn
  exact hn (main M hM hn).2.2.2.2

/-! ### Exercise 11 -/

/-- `x.grp.nilpotent.frattini-subgroup.11.solution`. -/
theorem solution11 :
    (∃ H M Lo : Subgroup F, H = Stab 0 ∧ M = Stab 1 ∧ IsCyclic H ∧ Nat.card H = 4 ∧
      IsCoatom M ∧ H ⊓ M = ⊥ ∧ ¬ IsCoatom (M.subgroupOf H) ∧ (Lo : Set F) = {1, four} ∧
      H ⊓ M < Lo ∧ Lo < H ∧ M ⊔ Lo = ⊤ ∧
      (frattini H).map H.subtype = Lo ∧ frattini F = ⊥ ∧
      ¬ (frattini H).map H.subtype ≤ frattini F) ∧
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      (∀ M : Subgroup G, IsCoatom M → (frattini H).map H.subtype ≤ M) →
        (frattini H).map H.subtype ≤ frattini G) ∧
    (∀ (G : Type u) [Group G] (H M : Subgroup G), H ≤ M → (frattini H).map H.subtype ≤ M) ∧
    (∀ (G : Type u) [Group G] (H M : Subgroup G), ¬ H ≤ M → M.subgroupOf H ≠ ⊤) ∧
    (∀ (G : Type u) [Group G] (H M : Subgroup G), IsCoatom (M.subgroupOf H) →
      (frattini H).map H.subtype ≤ M) ∧
    (∀ (G : Type u) [Group G] [Subsingleton G] (H : Subgroup G),
      (frattini H).map H.subtype ≤ frattini G) ∧
    (∀ (G : Type u) [Group G] (H M : Subgroup G) [M.Normal], M.index.Prime → ¬ H ≤ M →
      (∀ g : G, ∃ h ∈ H, ∃ m ∈ M, h * m = g) ∧ (M.subgroupOf H).index = M.index ∧
      IsCoatom (M.subgroupOf H)) ∧
    (∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] (H : Subgroup G),
      (frattini H).map H.subtype ≤ frattini G) := by
  have normal_case : ∀ (G : Type u) [Group G] (H M : Subgroup G) [M.Normal], M.index.Prime →
      ¬ H ≤ M → (∀ g : G, ∃ h ∈ H, ∃ m ∈ M, h * m = g) ∧ (M.subgroupOf H).index = M.index ∧
      IsCoatom (M.subgroupOf H) := by
    intro G _ H M _ hp hn
    have top : H ⊔ M = ⊤ := (coatom_of_prime_index hp).2 _
      (lt_of_le_of_ne le_sup_right fun e => hn (by rw [e]; exact le_sup_left))
    have hr : M.relIndex H = M.index := by
      rw [← relIndex_sup_right H M, top, relIndex_top_right]
    have hi : (M.subgroupOf H).index = M.index := hr
    exact ⟨fun g => mem_sup_of_normal_right.mp (top ▸ mem_top g), hi,
      coatom_of_prime_index (hi ▸ hp)⟩
  have step5 : ∀ (G : Type u) [Group G] (H M : Subgroup G), IsCoatom (M.subgroupOf H) →
      (frattini H).map H.subtype ≤ M := by
    intro G _ H M h
    exact map_le_iff_le_comap.mpr (frattini_le_coatom h)
  have step2 : ∀ (G : Type u) [Group G] (H M : Subgroup G), H ≤ M →
      (frattini H).map H.subtype ≤ M := fun G _ H M h => (map_subtype_le _).trans h
  refine ⟨?_, fun G _ _ H h => le_frattini h, step2,
    fun G _ H M h e => h (subgroupOf_eq_top.mp e), step5, ?_, normal_case, ?_⟩
  · have hL : (L : Set F) = {1, four} := by
      ext g; simp [mem_L]
    have hml : Stab 1 ⊔ L = ⊤ := by
      refine coatom_Stab1.2 _ (lt_of_le_of_ne le_sup_left fun e => ?_)
      have : L ≤ Stab 1 := by rw [e]; exact le_sup_right
      have h4 : four ∈ Stab 1 := this (mem_zpowers _)
      have : act four 1 ≠ 1 := by decide
      exact this h4
    refine ⟨Stab 0, Stab 1, L, rfl, rfl, stab0_cyclic, card_Stab0, coatom_Stab1, stab_inf,
      stab_one_not_coatom, hL, stab_inf ▸ bot_lt_L, L_lt, hml, frattini_stab0, frattini_F, ?_⟩
    rw [frattini_stab0, frattini_F]
    exact bot_lt_L.not_ge
  · intro G _ _ H x _
    rw [Subsingleton.elim x 1]; exact one_mem _
  · intro G _ _ _ H
    apply le_frattini
    intro M hM
    by_cases h : H ≤ M
    · exact step2 G H M h
    have : M.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    have : IsSimpleOrder (Subgroup (G ⧸ M)) := by
      have key : ∀ K : Subgroup (G ⧸ M), K = ⊥ ∨ K = ⊤ := by
        intro K
        have hle : M ≤ K.comap (QuotientGroup.mk' M) := by
          intro m hm
          rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm]
          exact one_mem _
        have hs := QuotientGroup.mk'_surjective M
        rcases eq_or_lt_of_le hle with e | e
        · left
          rw [← map_comap_eq_self_of_surjective hs K, ← e, QuotientGroup.map_mk'_self]
        · right
          rw [← map_comap_eq_self_of_surjective hs K, hM.2 _ e, map_top_of_surjective _ hs]
      have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
      exact ⟨key⟩
    have hsg : IsSimpleGroup (G ⧸ M) :=
      { exists_pair_ne := (QuotientGroup.nontrivial_iff.mpr hM.1 : Nontrivial (G ⧸ M)).exists_pair_ne
        eq_bot_or_eq_top_of_normal := fun K _ => eq_bot_or_eq_top K }
    have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
    have : Group.IsNilpotent (G ⧸ M) := inferInstance
    have hcomm : ∀ a b : G ⧸ M, a * b = b * a :=
      IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
    let _ : CommGroup (G ⧸ M) := { (inferInstance : Group (G ⧸ M)) with mul_comm := hcomm }
    have hp : M.index.Prime := by
      rw [index_eq_card]
      exact IsSimpleGroup.prime_card
    exact step5 G H M (normal_case G H M hp h).2.2

/-! ### Exercise 12 -/

/-- `x.grp.nilpotent.frattini-subgroup.12.solution`. -/
theorem solution12 {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (hA : A ≠ ⊥) (hmin : ∀ B : Subgroup G, B.Normal → B ≤ A → B = ⊥ ∨ B = A) :
    Xor (A ≤ frattini G)
      (∃ H : Subgroup G, (∀ g : G, ∃ a ∈ A, ∃ h ∈ H, a * h = g) ∧ A ⊓ H = ⊥) ∧
    (∀ H : Subgroup G, (∀ g : G, ∃ a ∈ A, ∃ h ∈ H, a * h = g) → A ⊓ H = ⊥ → IsCoatom H) := by
  have comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : A) ⟨b, hb⟩)
  have remark : ∀ (B Lo : Subgroup G), B ≤ A → (∀ l ∈ Lo, ∀ b ∈ B, l * b * l⁻¹ ∈ B) →
      (∀ g : G, ∃ a ∈ A, ∃ l ∈ Lo, a * l = g) → B.Normal := by
    intro B Lo hBA hL hAL
    refine ⟨fun b hb g => ?_⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := hAL g
    have h1 := hL l hl b hb
    have e : a * l * b * (a * l)⁻¹ = a * (l * b * l⁻¹) * a⁻¹ := by group
    rw [e, comm a ha _ (hBA h1), mul_inv_cancel_right]
    exact h1
  have part_b : ∀ H : Subgroup G, (∀ g : G, ∃ a ∈ A, ∃ h ∈ H, a * h = g) → A ⊓ H = ⊥ →
      IsCoatom H := by
    intro H hAH hAHb
    refine ⟨fun e => hA ?_, fun Lo hLo => ?_⟩
    · rwa [e, inf_top_eq] at hAHb
    have hB : (Lo ⊓ A).Normal := by
      refine remark _ Lo inf_le_right (fun l hl b hb => ?_) (fun g => ?_)
      · rw [mem_inf] at hb ⊢
        exact ⟨mul_mem (mul_mem hl hb.1) (inv_mem hl), (‹A.Normal›).conj_mem _ hb.2 _⟩
      · obtain ⟨a, ha, h, hh, e⟩ := hAH g
        exact ⟨a, ha, h, hLo.le hh, e⟩
    have dede : ∀ l ∈ Lo, ∃ a ∈ Lo ⊓ A, ∃ h ∈ H, a * h = l := by
      intro l hl
      obtain ⟨a, ha, h, hh, rfl⟩ := hAH l
      refine ⟨a, ⟨?_, ha⟩, h, hh, rfl⟩
      simpa using mul_mem hl (inv_mem (hLo.le hh))
    rcases hmin _ hB inf_le_right with e | e
    · exfalso
      apply hLo.not_ge
      intro l hl
      obtain ⟨a, ha, h, hh, rfl⟩ := dede l hl
      rw [e, mem_bot] at ha
      simpa [ha] using hh
    · have hAL : A ≤ Lo := e ▸ inf_le_left
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, h, hh, rfl⟩ := hAH g
      exact mul_mem (hAL ha) (hLo.le hh)
  have notboth : A ≤ frattini G →
      ∀ H : Subgroup G, (∀ g : G, ∃ a ∈ A, ∃ h ∈ H, a * h = g) → A ⊓ H = ⊥ → False := by
    intro hf H hAH hb
    have : H ⊔ frattini G = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, h, hh, rfl⟩ := hAH g
      exact mul_mem (Subgroup.mem_sup_right (hf ha)) (Subgroup.mem_sup_left hh)
    have top := frattini_nongenerating this
    rw [top, inf_top_eq] at hb
    exact hA hb
  have atleast : ¬ A ≤ frattini G →
      ∃ H : Subgroup G, (∀ g : G, ∃ a ∈ A, ∃ h ∈ H, a * h = g) ∧ A ⊓ H = ⊥ := by
    intro hf
    have : ∃ M : Subgroup G, IsCoatom M ∧ ¬ A ≤ M := by
      by_contra h
      push Not at h
      exact hf (le_frattini h)
    obtain ⟨M, hM, hn⟩ := this
    have top : A ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right fun e => hn (e ▸ le_sup_left))
    have hAM : ∀ g : G, ∃ a ∈ A, ∃ m ∈ M, a * m = g := fun g =>
      mem_sup_of_normal_left.mp (top ▸ mem_top g)
    refine ⟨M, hAM, ?_⟩
    have hB : (A ⊓ M).Normal := by
      refine remark _ M inf_le_left (fun l hl b hb => ?_) hAM
      rw [mem_inf] at hb ⊢
      exact ⟨(‹A.Normal›).conj_mem _ hb.1 _, mul_mem (mul_mem hl hb.2) (inv_mem hl)⟩
    rcases hmin _ hB inf_le_left with e | e
    · exact e
    · exact absurd (e ▸ inf_le_right : A ≤ M) hn
  refine ⟨?_, part_b⟩
  by_cases hf : A ≤ frattini G
  · exact Or.inl ⟨hf, fun ⟨H, h1, h2⟩ => notboth hf H h1 h2⟩
  · exact Or.inr ⟨atleast hf, hf⟩

/-! ### Exercise 13 -/

/-- `x.grp.nilpotent.frattini-subgroup.13.solution`. -/
theorem solution13 {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (h : ∀ M : Subgroup G, IsCoatom M → M.index = p) : ∃ k, Nat.card G = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have top : (P : Subgroup G) = ⊤ := by
    rcases eq_top_or_exists_le_coatom (P : Subgroup G) with e | ⟨M, hM, hle⟩
    · exact e
    have hd := index_dvd_of_le hle
    rw [h M hM] at hd
    exact absurd hd P.not_dvd_index
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  refine ⟨k, ?_⟩
  rw [← hk, top, card_top]

/-! ### Exercise 9 -/

lemma mem_zp {G : Type*} [Group G] {g x : G} (n : ℕ) (hn : 0 < n) (hg : g ^ n = 1)
    (h : x ∈ zpowers g) : ∃ k : Fin n, g ^ (k : ℕ) = x := by
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp h
  have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have h2 : m % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
  refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, ?_⟩
  show g ^ (m % (n : ℤ)).toNat = g ^ m
  rw [← zpow_natCast, Int.toNat_of_nonneg h1]
  conv_rhs => rw [← Int.emod_add_mul_ediv m n]
  rw [zpow_add, zpow_mul, zpow_natCast g n, hg, one_zpow, mul_one]

lemma central_square_le {G : Type*} [Group G] {y z : G} (hz : z ∈ center G) (hy : y ^ 2 = z)
    (h2 : z ^ 2 = 1) {M : Subgroup G} (hM : IsCoatom M) : z ∈ M := by
  by_contra h
  have : (zpowers z).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have := (zpowers_le.mpr hz) hn
    rw [mem_center_iff.mp this g, mul_inv_cancel_right]; exact hn
  have top : M ⊔ zpowers z = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left fun e => h (e ▸ le_sup_right (a := M) (mem_zpowers z)))
  obtain ⟨m, hm, n, hn, e⟩ := mul_of_sup_top top y
  have hc : Commute m n := mem_center_iff.mp ((zpowers_le.mpr hz) hn) m
  have hn2 : n ^ 2 = 1 := by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h2, one_zpow]
  have : m ^ 2 = z := by rw [← hy, ← e, hc.mul_pow, hn2, mul_one]
  exact h (this ▸ pow_mem hm 2)

/-- Reflections and rotations of `D_n` whose index `i` satisfies `k i = 0`. -/
def Sub (n k : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with
    | .r i => (k : ZMod n) * i = 0
    | .sr i => (k : ZMod n) * i = 0}
  mul_mem' {x y} hx hy := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [Set.mem_ofPred_eq, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] at hx hy ⊢
    · rw [mul_add, hx, hy, add_zero]
    · rw [mul_sub, hx, hy, sub_zero]
    · rw [mul_add, hx, hy, add_zero]
    · rw [mul_sub, hx, hy, sub_zero]
  one_mem' := by
    show (k : ZMod n) * 0 = 0
    rw [mul_zero]
  inv_mem' {x} hx := by
    rcases x with i | i
    · show (k : ZMod n) * -i = 0
      have h : (k : ZMod n) * i = 0 := hx
      rw [mul_neg, h, neg_zero]
    · exact hx

instance (n k : ℕ) : DecidablePred (· ∈ Sub n k) := fun x =>
  match x with
  | .r i => inferInstanceAs (Decidable ((k : ZMod n) * i = 0))
  | .sr i => inferInstanceAs (Decidable ((k : ZMod n) * i = 0))

lemma frattini_D6 : frattini (DihedralGroup 6) = ⊥ := by
  have G12 : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have c1 : IsCoatom (zpowers (DihedralGroup.r (1 : ZMod 6))) :=
    coatom_of_card (p := 2) (n := 6) Nat.prime_two (by norm_num)
      (by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]) G12
  have c2 : IsCoatom (Sub 6 3) :=
    coatom_of_card (p := 2) (n := 6) Nat.prime_two (by norm_num)
      (by rw [Nat.card_eq_fintype_card]; decide) G12
  have c3 : IsCoatom (Sub 6 2) :=
    coatom_of_card (p := 3) (n := 4) Nat.prime_three (by norm_num)
      (by rw [Nat.card_eq_fintype_card]; decide) G12
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨k, hk⟩ := mem_zp 6 (by norm_num) (by decide) (frattini_le_coatom c1 hx)
  have : ∀ k : Fin 6, (DihedralGroup.r (1 : ZMod 6)) ^ (k : ℕ) ∈ Sub 6 3 →
      (DihedralGroup.r (1 : ZMod 6)) ^ (k : ℕ) ∈ Sub 6 2 →
      (DihedralGroup.r (1 : ZMod 6)) ^ (k : ℕ) = 1 := by decide
  rw [mem_bot, ← hk]
  exact this k (hk ▸ frattini_le_coatom c2 hx) (hk ▸ frattini_le_coatom c3 hx)

lemma frattini_A4 : frattini (alternatingGroup (Fin 4)) = ⊥ := by
  have G12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have co : ∀ c : alternatingGroup (Fin 4), c ^ 3 = 1 → c ≠ 1 → IsCoatom (zpowers c) := by
    intro c h3 h1
    have o : orderOf c = 3 := orderOf_eq_prime h3 h1
    have hc : Nat.card (zpowers c) = 3 := by rw [Nat.card_zpowers, o]
    have hi : (zpowers c).index = 4 := by
      have := (zpowers c).card_mul_index
      rw [hc, G12] at this
      omega
    refine ⟨fun e => by rw [e, index_top] at hi; omega, fun K hK => ?_⟩
    have hd := index_dvd_of_le hK.le
    have hm := relIndex_mul_index hK.le
    have h1 : (zpowers c).relIndex K ≠ 1 := fun e => hK.not_ge (relIndex_eq_one.mp e)
    rw [hi] at hd hm
    have : K.index ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have h0 : 0 < K.index := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have : K.index = 1 ∨ K.index = 2 ∨ K.index = 4 := by
      have : K.index ≠ 3 := fun e => by rw [e] at hd; omega
      omega
    rcases this with e | e | e
    · exact index_eq_one.mp e
    · exfalso
      have sq := sq_mem_of_index_two e
      have all : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ∈ K := by
        intro x hx
        have : x = (x ^ 2) ^ 2 := by
          rw [← pow_mul, pow_succ, hx, one_mul]
        rw [this]; exact sq _
      have le : Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} ≤ Nat.card K :=
        Nat.card_le_card_of_injective (fun x => (⟨x.1, all x.1 x.2⟩ : K))
          (fun a b h => Subtype.ext (congrArg (fun y : K => y.1) h))
      have nine : Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} = 9 := by
        rw [Nat.card_eq_fintype_card]; decide
      have := K.card_mul_index
      rw [e, G12] at this
      omega
    · rw [e] at hm
      exact absurd (show (zpowers c).relIndex K = 1 by omega) h1
  have : ∃ c d : alternatingGroup (Fin 4), c ^ 3 = 1 ∧ c ≠ 1 ∧ d ^ 3 = 1 ∧ d ≠ 1 ∧
      ∀ k l : Fin 3, c ^ (k : ℕ) = d ^ (l : ℕ) → c ^ (k : ℕ) = 1 := by decide
  obtain ⟨c, d, c3, c1, d3, d1, h⟩ := this
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨k, hk⟩ := mem_zp 3 (by norm_num) c3 (frattini_le_coatom (co c c3 c1) hx)
  obtain ⟨l, hl⟩ := mem_zp 3 (by norm_num) d3 (frattini_le_coatom (co d d3 d1) hx)
  rw [mem_bot, ← hk]
  exact h k l (hk.trans hl.symm)

lemma frattini_iso_bot {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : frattini H = ⊥) :
    frattini G = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have := frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective hx
  rw [mem_comap, h, mem_bot] at this
  exact mem_bot.mpr (e.injective (by simpa using this))

lemma frattini_twice_prime {G : Type*} [Group G] [Finite G] (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2)
    (hG : Nat.card G = 2 * q) : frattini G = ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 q)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ dvd_mul_left q 2)
  have ca : IsCoatom (zpowers a) :=
    coatom_of_card (p := q) (n := 2) hq two_pos (by rw [Nat.card_zpowers, ha]) hG
  have cb : IsCoatom (zpowers b) :=
    coatom_of_card (p := 2) (n := q) Nat.prime_two hq.pos (by rw [Nat.card_zpowers, hb])
      (by rw [hG, mul_comm])
  have inf : zpowers a ⊓ zpowers b = ⊥ := by
    apply disjoint_iff.mp
    apply disjoint_of_coprime_natCard
    rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]
    exact (Nat.coprime_primes Nat.prime_two hq).mpr h2.symm
  rw [eq_bot_iff, ← inf]
  exact le_inf (frattini_le_coatom ca) (frattini_le_coatom cb)

lemma small_nilpotent {G : Type*} [Group G] [Finite G] (h : Nat.card G < 12)
    (hf : frattini G ≠ ⊥) : Group.IsNilpotent G := by
  have pg : ∀ p k : ℕ, p.Prime → Nat.card G = p ^ k → Group.IsNilpotent G := by
    intro p k hp hc
    have : Fact p.Prime := ⟨hp⟩
    exact (IsPGroup.of_card hc).isNilpotent
  have pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  rw [hn] at h pos
  interval_cases n
  · exact pg 2 0 Nat.prime_two (by simpa using hn)
  · exact pg 2 1 Nat.prime_two (by simpa using hn)
  · exact pg 3 1 Nat.prime_three (by simpa using hn)
  · exact pg 2 2 Nat.prime_two (by simpa using hn)
  · exact pg 5 1 (by norm_num) (by simpa using hn)
  · exact absurd (frattini_twice_prime 3 Nat.prime_three (by norm_num) hn) hf
  · exact pg 7 1 (by norm_num) (by simpa using hn)
  · exact pg 2 3 Nat.prime_two (by simpa using hn)
  · exact pg 3 2 Nat.prime_three (by simpa using hn)
  · exact absurd (frattini_twice_prime 5 (by norm_num) (by norm_num) hn) hf
  · exact pg 11 1 (by norm_num) (by simpa using hn)

open QuaternionGroup in
lemma frattini_Q3 : frattini (QuaternionGroup 3) = zpowers (a 3) := by
  have G12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have c1 : IsCoatom (zpowers (a 1 : QuaternionGroup 3)) :=
    coatom_of_card (p := 2) (n := 6) Nat.prime_two (by norm_num)
      (by rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]) G12
  have c2 : IsCoatom (zpowers (xa 0 : QuaternionGroup 3)) :=
    coatom_of_card (p := 3) (n := 4) Nat.prime_three (by norm_num)
      (by rw [Nat.card_zpowers, QuaternionGroup.orderOf_xa]) G12
  apply le_antisymm
  · intro x hx
    obtain ⟨k, hk⟩ := mem_zp 6 (by norm_num) (by decide) (frattini_le_coatom c1 hx)
    obtain ⟨l, hl⟩ := mem_zp 4 (by norm_num) (by decide) (frattini_le_coatom c2 hx)
    have : ∀ (k : Fin 6) (l : Fin 4), (a 1 : QuaternionGroup 3) ^ (k : ℕ) = xa 0 ^ (l : ℕ) →
        (a 1 : QuaternionGroup 3) ^ (k : ℕ) = 1 ∨ (a 1 : QuaternionGroup 3) ^ (k : ℕ) = a 3 := by
      decide
    rcases this k l (hk.trans hl.symm) with e | e <;> rw [← hk, e]
    · exact one_mem _
    · exact mem_zpowers _
  · apply le_frattini
    intro M hM
    rw [zpowers_le]
    refine central_square_le (y := xa 0) ?_ (by decide) (by decide) hM
    rw [mem_center_iff]; decide

open QuaternionGroup in
/-- `x.grp.nilpotent.frattini-subgroup.09.solution`. -/
theorem solution09 :
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 12 → frattini G ≠ ⊥ →
      Group.IsNilpotent G) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ ¬ Group.IsNilpotent (QuaternionGroup 3) ∧
      frattini (QuaternionGroup 3) = zpowers ((xa 0) ^ 2) ∧
      Nat.card (frattini (QuaternionGroup 3)) = 2 ∧
      orderOf (a 2 : QuaternionGroup 3) = 3 ∧ orderOf (xa 0 : QuaternionGroup 3) = 4 ∧
      (xa 0 : QuaternionGroup 3) * a 2 * (xa 0)⁻¹ = (a 2)⁻¹ ∧
      closure {(a 2 : QuaternionGroup 3), xa 0} = ⊤) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 12 → ¬ Group.IsNilpotent G → frattini G ≠ ⊥ →
      Nonempty (G ≃* QuaternionGroup 3)) ∧
    (Nat.card (DihedralGroup 9) = 18 ∧ center (DihedralGroup 9) = ⊥ ∧
      frattini (DihedralGroup 9) = zpowers (DihedralGroup.r 3) ∧
      Nat.card (frattini (DihedralGroup 9)) = 3) := by
  have G12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have o2 : orderOf (a 2 : QuaternionGroup 3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o4 : orderOf (xa 0 : QuaternionGroup 3) = 4 := QuaternionGroup.orderOf_xa 0
  have z2 : (xa 0 : QuaternionGroup 3) ^ 2 = a 3 := by decide
  have oz : orderOf (a 3 : QuaternionGroup 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have notnil : ¬ Group.IsNilpotent (QuaternionGroup 3) := by
    intro h
    have co : IsCoatom (zpowers (xa 0 : QuaternionGroup 3)) :=
      coatom_of_card (p := 3) (n := 4) Nat.prime_three (by norm_num)
        (by rw [Nat.card_zpowers, o4]) G12
    have := Subgroup.NormalizerCondition.normal_of_coatom _
      Group.normalizerCondition_of_isNilpotent co
    have hm := this.conj_mem _ (mem_zpowers _) (a 1)
    obtain ⟨k, hk⟩ := mem_zp 4 (by norm_num) (by decide) hm
    have : ∀ k : Fin 4, (xa 0 : QuaternionGroup 3) ^ (k : ℕ) ≠ a 1 * xa 0 * (a 1)⁻¹ := by decide
    exact this k hk
  refine ⟨fun G _ _ h hf => small_nilpotent h hf, ⟨G12, notnil, z2 ▸ frattini_Q3, ?_, o2, o4,
    by decide, ?_⟩, ?_, ?_⟩
  · rw [frattini_Q3, Nat.card_zpowers, oz]
  · rw [eq_top_iff]
    intro x _
    have : ∀ x : QuaternionGroup 3, ∃ (k : Fin 3) (l : Fin 4),
        (a 2 : QuaternionGroup 3) ^ (k : ℕ) * xa 0 ^ (l : ℕ) = x := by decide
    obtain ⟨k, l, rfl⟩ := this x
    exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
      (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)
  · intro G _ hG hn hf
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have comm : IsMulCommutative G → False := by
      intro h
      let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := h.is_comm.comm }
      exact hn inferInstance
    rcases (Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table.classification hG P).2.2
      with ⟨_, _, _, _, ⟨e⟩⟩ | ⟨_, h⟩
    · exact absurd (frattini_iso_bot e frattini_A4) hf
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · rcases h with ⟨h, _⟩ | ⟨_, e⟩
      · exact (comm h).elim
      · exact e
    · rcases h with ⟨h, _⟩ | ⟨_, ⟨e⟩⟩
      · exact (comm h).elim
      · exact absurd (frattini_iso_bot e frattini_D6) hf
  · have G18 : Nat.card (DihedralGroup 9) = 18 := by rw [DihedralGroup.nat_card]
    have o3 : orderOf (DihedralGroup.r 3 : DihedralGroup 9) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have c1 : IsCoatom (zpowers (DihedralGroup.r (1 : ZMod 9))) :=
      coatom_of_card (p := 2) (n := 9) Nat.prime_two (by norm_num)
        (by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]) G18
    have c2 : IsCoatom (Sub 9 3) :=
      coatom_of_card (p := 3) (n := 6) Nat.prime_three (by norm_num)
        (by rw [Nat.card_eq_fintype_card]; decide) G18
    have N : (zpowers (DihedralGroup.r 3 : DihedralGroup 9)).Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨k, rfl⟩ := mem_zp 3 (by norm_num) (by decide) hx
      have : ∀ (k : Fin 3) (g : DihedralGroup 9), ∃ l : Fin 3,
          (DihedralGroup.r 3 : DihedralGroup 9) ^ (l : ℕ)
            = g * (DihedralGroup.r 3) ^ (k : ℕ) * g⁻¹ := by decide
      obtain ⟨l, hl⟩ := this k g
      rw [← hl]; exact pow_mem (mem_zpowers _) _
    have phi : frattini (DihedralGroup 9) = zpowers (DihedralGroup.r 3) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨k, hk⟩ := mem_zp 9 (by norm_num) (by decide) (frattini_le_coatom c1 hx)
        have : ∀ k : Fin 9, (DihedralGroup.r (1 : ZMod 9)) ^ (k : ℕ) ∈ Sub 9 3 →
            ∃ l : Fin 3, (DihedralGroup.r 3 : DihedralGroup 9) ^ (l : ℕ)
              = (DihedralGroup.r (1 : ZMod 9)) ^ (k : ℕ) := by decide
        obtain ⟨l, hl⟩ := this k (hk ▸ frattini_le_coatom c2 hx)
        rw [← hk, ← hl]; exact pow_mem (mem_zpowers _) _
      · apply le_frattini
        intro M hM
        rw [zpowers_le]
        by_contra h
        have top : M ⊔ zpowers (DihedralGroup.r 3 : DihedralGroup 9) = ⊤ :=
          hM.2 _ (lt_of_le_of_ne le_sup_left fun e =>
            h (e ▸ le_sup_right (a := M) (mem_zpowers _)))
        obtain ⟨m, hm, n, hn, e⟩ := mul_of_sup_top top (DihedralGroup.r 1)
        obtain ⟨k, rfl⟩ := mem_zp 3 (by norm_num) (by decide) hn
        have em : m = DihedralGroup.r 1 * ((DihedralGroup.r 3 : DihedralGroup 9) ^ (k : ℕ))⁻¹ := by
          rw [← e, mul_inv_cancel_right]
        have : ∀ k : Fin 3, (DihedralGroup.r 1 *
            ((DihedralGroup.r 3 : DihedralGroup 9) ^ (k : ℕ))⁻¹) ^ 3 = DihedralGroup.r 3 := by
          decide
        exact h (this k ▸ em ▸ pow_mem hm 3)
    refine ⟨G18, ?_, phi, by rw [phi, Nat.card_zpowers, o3]⟩
    rw [eq_bot_iff]
    intro z hz
    have : ∀ z : DihedralGroup 9, (∀ g, g * z = z * g) → z = 1 := by decide
    exact mem_bot.mpr (this z (mem_center_iff.mp hz))

/-! ### Exercise 14 -/

abbrev Q := QuaternionGroup 2
abbrev C9 := Multiplicative (ZMod 9)
def c : C9 := Multiplicative.ofAdd 1

open QuaternionGroup in
/-- `x.grp.nilpotent.frattini-subgroup.14.solution`. -/
theorem solution14 :
    frattini (Q × C9) = (zpowers (a 2 : Q)).prod (zpowers (c ^ 3)) ∧
    frattini (Q × C9) = zpowers ((a 2 : Q), c ^ 3) ∧
    orderOf (((a 2 : Q), c ^ 3)) = 6 ∧
    Nat.card (frattini (Q × C9)) = 6 ∧
    Nonempty ((Q × C9) ⧸ frattini (Q × C9) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) ∧
    closure {((a 1 : Q), c), ((xa 0 : Q), 1)} = ⊤ ∧
    (∀ g : Q × C9, zpowers g ≠ ⊤) ∧
    (∃ I J K D : Subgroup (Q × C9), I = (zpowers (a 1 : Q)).prod ⊤ ∧
      J = (zpowers (xa 0 : Q)).prod ⊤ ∧ K = (zpowers (xa 1 : Q)).prod ⊤ ∧
      D = (⊤ : Subgroup Q).prod (zpowers (c ^ 3)) ∧
      {M : Subgroup (Q × C9) | IsCoatom M} = {I, J, K, D} ∧
      I ≠ J ∧ I ≠ K ∧ J ≠ K ∧ I ≠ D ∧ J ≠ D ∧ K ≠ D ∧
      Nat.card I = 36 ∧ Nat.card J = 36 ∧ Nat.card K = 36 ∧ Nat.card D = 24) := by
  have Q8 : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have C9c : Nat.card C9 = 9 := by rw [Nat.card_eq_fintype_card]; decide
  have oq : ∀ g : Q, g ^ 4 = 1 → g ^ 2 ≠ 1 → orderOf g = 4 := fun g h1 h2 =>
    orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1
  have o1 : orderOf (a 1 : Q) = 4 := oq _ (by decide) (by decide)
  have o2 : orderOf (xa 0 : Q) = 4 := oq _ (by decide) (by decide)
  have o3 : orderOf (xa 1 : Q) = 4 := oq _ (by decide) (by decide)
  have oa2 : orderOf (a 2 : Q) = 2 := orderOf_eq_prime (by decide) (by decide)
  have oc3 : orderOf (c ^ 3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have coq : ∀ g : Q, orderOf g = 4 → IsCoatom (zpowers g) := fun g h =>
    coatom_of_card (p := 2) (n := 4) Nat.prime_two (by norm_num) (by rw [Nat.card_zpowers, h]) Q8
  have coc : IsCoatom (zpowers (c ^ 3)) :=
    coatom_of_card (p := 3) (n := 3) Nat.prime_three (by norm_num)
      (by rw [Nat.card_zpowers, oc3]) C9c
  have minus : ∀ M : Subgroup Q, IsCoatom M → (a 2 : Q) ∈ M := fun M hM =>
    central_square_le (y := a 1) (by rw [mem_center_iff]; decide) (by decide) (by decide) hM
  have coatQ : ∀ N : Subgroup Q, IsCoatom N →
      N = zpowers (a 1) ∨ N = zpowers (xa 0) ∨ N = zpowers (xa 1) := by
    intro N hN
    have gen : ∀ g : Q, orderOf g = 4 → g ∈ N → N = zpowers g := by
      intro g hg h
      exact ((coq g hg).le_iff_eq hN.1).mp (zpowers_le.mpr h)
    by_cases h : ∀ x ∈ N, x = 1 ∨ x = a 2
    · left
      have : N ≤ zpowers (a 1) := by
        intro x hx
        rcases h x hx with rfl | rfl
        · exact one_mem _
        · have e : (a 2 : Q) = a 1 ^ 2 := by decide
          rw [e]; exact pow_mem (mem_zpowers _) _
      exact (hN.le_iff_eq (coq _ o1).1).mp this |>.symm
    · push Not at h
      obtain ⟨x, hx, h1, h2⟩ := h
      have : ∀ x : Q, x ≠ 1 → x ≠ a 2 → (a 1 = x ∨ a 1 = x * a 2) ∨
          (xa 0 = x ∨ xa 0 = x * a 2) ∨ (xa 1 = x ∨ xa 1 = x * a 2) := by decide
      have mem : ∀ g : Q, g = x ∨ g = x * a 2 → g ∈ N := by
        rintro g (rfl | rfl)
        · exact hx
        · exact mul_mem hx (minus N hN)
      rcases this x h1 h2 with e | e | e
      · exact .inl (gen _ o1 (mem _ e))
      · exact .inr (.inl (gen _ o2 (mem _ e)))
      · exact .inr (.inr (gen _ o3 (mem _ e)))
  have coatC : ∀ N : Subgroup C9, IsCoatom N → N = zpowers (c ^ 3) := by
    intro N hN
    have : N ≤ zpowers (c ^ 3) := by
      intro x hx
      have : ∀ x : C9, (∃ k : Fin 3, (c ^ 3) ^ (k : ℕ) = x) ∨ ∃ k : Fin 9, x ^ (k : ℕ) = c := by
        decide
      rcases this x with ⟨k, rfl⟩ | ⟨k, hk⟩
      · exact pow_mem (mem_zpowers _) _
      exfalso
      apply hN.1
      rw [eq_top_iff]
      intro y _
      have hc : c ∈ N := hk ▸ pow_mem hx _
      have : ∀ y : C9, ∃ k : Fin 9, c ^ (k : ℕ) = y := by decide
      obtain ⟨m, rfl⟩ := this y
      exact pow_mem hc _
    exact (hN.le_iff_eq coc.1).mp this |>.symm
  have coI : ∀ N : Subgroup Q, IsCoatom N → N.index.Prime →
      IsCoatom (N.prod (⊤ : Subgroup C9)) := fun N _ h =>
    coatom_of_prime_index (by rw [index_prod, index_top, mul_one]; exact h)
  have idx : ∀ g : Q, orderOf g = 4 → (zpowers g).index = 2 := by
    intro g h
    have := (zpowers g).card_mul_index
    rw [Nat.card_zpowers, h, Q8] at this; omega
  have idxc : (zpowers (c ^ 3)).index = 3 := by
    have := (zpowers (c ^ 3)).card_mul_index
    rw [Nat.card_zpowers, oc3, C9c] at this; omega
  have cI : ∀ g : Q, orderOf g = 4 → IsCoatom ((zpowers g).prod (⊤ : Subgroup C9)) := fun g h =>
    coI _ (coq g h) (by rw [idx g h]; exact Nat.prime_two)
  have cD : IsCoatom ((⊤ : Subgroup Q).prod (zpowers (c ^ 3))) :=
    coatom_of_prime_index (by
      rw [index_prod, index_top, one_mul, idxc]; exact Nat.prime_three)
  have classify : ∀ M : Subgroup (Q × C9), IsCoatom M →
      M = (zpowers (a 1 : Q)).prod ⊤ ∨ M = (zpowers (xa 0 : Q)).prod ⊤ ∨
      M = (zpowers (xa 1 : Q)).prod ⊤ ∨ M = (⊤ : Subgroup Q).prod (zpowers (c ^ 3)) := by
    intro M hM
    by_cases h : ((1 : Q), c) ∈ M
    · set N := M.comap (MonoidHom.inl Q C9) with hN
      have hy : ∀ y : C9, ((1 : Q), y) ∈ M := by
        intro y
        have : ∀ y : C9, ∃ k : Fin 9, c ^ (k : ℕ) = y := by decide
        obtain ⟨m, rfl⟩ := this y
        have := pow_mem h (m : ℕ)
        rwa [Prod.pow_mk, one_pow] at this
      have eM : M = N.prod ⊤ := by
        ext ⟨x, y⟩
        have e : ((x, y) : Q × C9) = (x, 1) * (1, y) := by simp
        rw [mem_prod]
        constructor
        · intro hm
          refine ⟨?_, mem_top _⟩
          show ((x, 1) : Q × C9) ∈ M
          have : ((x, 1) : Q × C9) = (x, y) * (1, y)⁻¹ := by simp
          rw [this]; exact mul_mem hm (inv_mem (hy y))
        · rintro ⟨hx, _⟩
          rw [e]; exact mul_mem hx (hy y)
      have cN : IsCoatom N := by
        refine ⟨fun e => hM.1 (by rw [eM, e, top_prod_top]), fun N' hN' => ?_⟩
        have : M < N'.prod ⊤ := by
          rw [eM]
          refine lt_of_le_of_ne (prod_mono hN'.le le_rfl) fun e => hN'.not_ge fun x hx => ?_
          have : ((x, 1) : Q × C9) ∈ N'.prod ⊤ := ⟨hx, mem_top _⟩
          rw [← e] at this
          exact this.1
        have := hM.2 _ this
        rw [eq_top_iff]
        intro x _
        exact (this ▸ mem_top ((x, 1) : Q × C9) : ((x, 1) : Q × C9) ∈ N'.prod ⊤).1
      rcases coatQ N cN with e | e | e
      · exact .inl (e ▸ eM)
      · exact .inr (.inl (e ▸ eM))
      · exact .inr (.inr (.inl (e ▸ eM)))
    · right; right; right
      have : (zpowers ((1 : Q), c)).Normal := by
        have hc : ((1 : Q), c) ∈ center (Q × C9) := by
          rw [mem_center_iff]
          intro g
          exact Prod.ext ((mul_one g.1).trans (one_mul g.1).symm) (mul_comm _ _)
        refine ⟨fun n hn g => ?_⟩
        rw [mem_center_iff.mp ((zpowers_le.mpr hc) hn) g, mul_inv_cancel_right]; exact hn
      have top : M ⊔ zpowers ((1 : Q), c) = ⊤ :=
        hM.2 _ (lt_of_le_of_ne le_sup_left fun e => h (e ▸ le_sup_right (a := M) (mem_zpowers _)))
      have hx : ∀ x : Q, ((x, 1) : Q × C9) ∈ M := by
        intro x
        obtain ⟨m, hm, n, hn, e⟩ := mul_of_sup_top top ((x, 1) : Q × C9)
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
        have h1 : m.1 = x := by
          have := congrArg Prod.fst e
          simpa using this
        have h2 : ∀ y : C9, y ^ 9 = 1 := by decide
        have h3 : ∀ x : Q, x ^ 9 = x := by decide
        have : m ^ 9 = (x, 1) := by
          ext
          · simp [h1, h3]
          · simp [h2]
        exact this ▸ pow_mem hm 9
      set N := M.comap (MonoidHom.inr Q C9) with hN
      have eM : M = (⊤ : Subgroup Q).prod N := by
        ext ⟨x, y⟩
        have e : ((x, y) : Q × C9) = (x, 1) * (1, y) := by simp
        rw [mem_prod]
        constructor
        · intro hm
          refine ⟨mem_top _, ?_⟩
          show ((1, y) : Q × C9) ∈ M
          have : ((1, y) : Q × C9) = (x, 1)⁻¹ * (x, y) := by simp
          rw [this]; exact mul_mem (inv_mem (hx x)) hm
        · rintro ⟨_, hy⟩
          rw [e]; exact mul_mem (hx x) hy
      have cN : IsCoatom N := by
        refine ⟨fun e => hM.1 (by rw [eM, e, top_prod_top]), fun N' hN' => ?_⟩
        have : M < (⊤ : Subgroup Q).prod N' := by
          rw [eM]
          refine lt_of_le_of_ne (prod_mono le_rfl hN'.le) fun e => hN'.not_ge fun y hy => ?_
          have : ((1, y) : Q × C9) ∈ (⊤ : Subgroup Q).prod N' := ⟨mem_top _, hy⟩
          rw [← e] at this
          exact this.2
        have := hM.2 _ this
        rw [eq_top_iff]
        intro y _
        exact (this ▸ mem_top ((1, y) : Q × C9) : ((1, y) : Q × C9) ∈ (⊤ : Subgroup Q).prod N').2
      rw [coatC N cN] at eM
      exact eM
  have phi : frattini (Q × C9) = (zpowers (a 2 : Q)).prod (zpowers (c ^ 3)) := by
    apply le_antisymm
    · rintro ⟨x, y⟩ hx
      have h1 := (frattini_le_coatom (cI _ o1) hx).1
      have h2 := (frattini_le_coatom (cI _ o2) hx).1
      have h3 := (frattini_le_coatom cD hx).2
      refine ⟨?_, h3⟩
      obtain ⟨k, hk⟩ := mem_zp 4 (by norm_num) (by decide) h1
      obtain ⟨l, hl⟩ := mem_zp 4 (by norm_num) (by decide) h2
      have : ∀ k l : Fin 4, (a 1 : Q) ^ (k : ℕ) = xa 0 ^ (l : ℕ) →
          ∃ m : Fin 2, (a 2 : Q) ^ (m : ℕ) = a 1 ^ (k : ℕ) := by decide
      obtain ⟨m, hm⟩ := this k l (hk.trans hl.symm)
      show x ∈ zpowers (a 2 : Q)
      have e : (a 2 : Q) ^ (m : ℕ) = x := hm.trans hk
      rw [← e]; exact pow_mem (mem_zpowers _) _
    · apply le_frattini
      intro M hM
      have ha : ∀ g : Q, orderOf g = 4 → (a 2 : Q) ∈ zpowers g := fun g h => minus _ (coq g h)
      have hb : ∀ g : Q, orderOf g = 4 → (zpowers (a 2 : Q)).prod (zpowers (c ^ 3)) ≤
          (zpowers g).prod ⊤ := fun g h => prod_mono (zpowers_le.mpr (ha g h)) le_top
      rcases classify M hM with rfl | rfl | rfl | rfl
      · exact hb _ o1
      · exact hb _ o2
      · exact hb _ o3
      · exact prod_mono le_top le_rfl
  have o6 : orderOf (((a 2 : Q), c ^ 3)) = 6 := by
    rw [Prod.orderOf_mk, oa2, oc3]; rfl
  have card6 : Nat.card (frattini (Q × C9)) = 6 := by
    rw [phi, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zpowers,
      Nat.card_zpowers, oa2, oc3]
  have gen : frattini (Q × C9) = zpowers ((a 2 : Q), c ^ 3) := by
    symm
    apply eq_of_le_of_card_ge
    · rw [zpowers_le, phi]; exact ⟨mem_zpowers _, mem_zpowers _⟩
    · rw [card6, Nat.card_zpowers, o6]
  refine ⟨phi, gen, o6, card6, ?_, ?_, ?_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  · let h2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)
    let fq : Q →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
      MonoidHom.mk' (fun x => match x with
        | .a i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 2 * 2 by norm_num) (ZMod 2) i), 1)
        | .xa i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 2 * 2 by norm_num) (ZMod 2) i),
            Multiplicative.ofAdd 1)) (by decide)
    let fc : C9 →* Multiplicative (ZMod 3) :=
      (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3)).toAddMonoidHom.toMultiplicative
    let f : Q × C9 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
      MonoidHom.mk' (fun g => ((fq g.1).1, (fq g.1).2, fc g.2))
        (fun g h => by simp [map_mul])
    have sq : ∀ u v : Multiplicative (ZMod 2), ∃ x : Q, fq x = (u, v) := by decide
    have sc : ∀ w : Multiplicative (ZMod 3), ∃ y : C9, fc y = w := by decide
    have kq : ∀ x : Q, fq x = 1 → ∃ m : Fin 2, (a 2 : Q) ^ (m : ℕ) = x := by decide
    have kc : ∀ y : C9, fc y = 1 → ∃ m : Fin 3, (c ^ 3) ^ (m : ℕ) = y := by decide
    have kq' : fq (a 2) = 1 := by decide
    have kc' : fc (c ^ 3) = 1 := by decide
    have surj : Function.Surjective f := by
      rintro ⟨u, v, w⟩
      obtain ⟨x, hx⟩ := sq u v
      obtain ⟨y, hy⟩ := sc w
      refine ⟨(x, y), ?_⟩
      show ((fq x).1, (fq x).2, fc y) = (u, v, w)
      rw [hx, hy]
    have ker : f.ker = frattini (Q × C9) := by
      apply le_antisymm
      · rintro ⟨x, y⟩ h
        have h' : ((fq x).1, (fq x).2, fc y) = (1, 1, 1) := h
        simp only [Prod.mk.injEq] at h'
        rw [phi]
        obtain ⟨m, hm⟩ := kq x (Prod.ext h'.1 h'.2.1)
        obtain ⟨n, hn⟩ := kc y h'.2.2
        exact ⟨show x ∈ zpowers (a 2 : Q) by rw [← hm]; exact pow_mem (mem_zpowers _) _,
          show y ∈ zpowers (c ^ 3) by rw [← hn]; exact pow_mem (mem_zpowers _) _⟩
      · rw [gen, zpowers_le, MonoidHom.mem_ker]
        show ((fq (a 2)).1, (fq (a 2)).2, fc (c ^ 3)) = 1
        rw [kq', kc']; rfl
    exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f surj)⟩
  · set S := closure {((a 1 : Q), c), ((xa 0 : Q), (1 : C9))} with hS
    have s1 : ((a 1 : Q), c) ∈ S := subset_closure (Set.mem_insert _ _)
    have s2 : ((xa 0 : Q), (1 : C9)) ∈ S := subset_closure (Set.mem_insert_of_mem _ rfl)
    have hc : ((1 : Q), c) ∈ S := by
      have e : ((1 : Q), c) = (((a 1 : Q), c) ^ 4) ^ 7 := by decide
      rw [e]; exact pow_mem (pow_mem s1 _) _
    have hi : ((a 1 : Q), (1 : C9)) ∈ S := by
      have e : ((a 1 : Q), (1 : C9)) = ((a 1 : Q), c) * (1, c)⁻¹ := by decide
      rw [e]; exact mul_mem s1 (inv_mem hc)
    rw [eq_top_iff]
    intro g _
    have : ∀ g : Q × C9, ∃ (k l : Fin 4) (m : Fin 9),
        ((a 1 : Q), (1 : C9)) ^ (k : ℕ) * ((xa 0 : Q), (1 : C9)) ^ (l : ℕ) *
          ((1 : Q), c) ^ (m : ℕ) = g := by
      rintro ⟨x, y⟩
      have h1 : ∀ x : Q, ∃ k l : Fin 4, (a 1 : Q) ^ (k : ℕ) * xa 0 ^ (l : ℕ) = x := by decide
      have h2 : ∀ y : C9, ∃ m : Fin 9, c ^ (m : ℕ) = y := by decide
      obtain ⟨k, l, hx⟩ := h1 x
      obtain ⟨m, hy⟩ := h2 y
      refine ⟨k, l, m, ?_⟩
      rw [Prod.pow_mk, Prod.pow_mk, Prod.pow_mk]
      simp only [Prod.mk_mul_mk, one_pow, mul_one, one_mul, hx, hy]
    obtain ⟨k, l, m, rfl⟩ := this g
    exact mul_mem (mul_mem (pow_mem hi _) (pow_mem s2 _)) (pow_mem hc _)
  · intro g h
    have all : ∀ x : Q, x ∈ zpowers g.1 := by
      intro x
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (h ▸ mem_top ((x, 1) : Q × C9) :
        ((x, 1) : Q × C9) ∈ zpowers g)
      exact mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Prod.fst hk⟩
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (all (a 1))
    obtain ⟨l, hl⟩ := mem_zpowers_iff.mp (all (xa 0))
    have : Commute (a 1 : Q) (xa 0) := by
      rw [← hk, ← hl]; exact Commute.zpow_zpow_self _ _ _
    have no : (a 1 : Q) * xa 0 ≠ xa 0 * a 1 := by decide
    exact no this
  · have mI : ∀ x : Q, ∀ g : Q, ((x, c) : Q × C9) ∈ (zpowers g).prod ⊤ ↔ x ∈ zpowers g :=
      fun x g => by simp [mem_prod]
    have ne : ∀ g g' : Q, g ^ 4 = 1 → (∀ k : Fin 4, g' ^ (k : ℕ) ≠ g) →
        (zpowers g).prod (⊤ : Subgroup C9) ≠ (zpowers g').prod ⊤ := by
      intro g g' _ h e
      have h1 : ((g, c) : Q × C9) ∈ (zpowers g).prod ⊤ := (mI _ _).mpr (mem_zpowers _)
      rw [e, mI] at h1
      have o : g' ^ 4 = 1 := by
        have : ∀ g : Q, g ^ 4 = 1 := by decide
        exact this _
      obtain ⟨k, hk⟩ := mem_zp 4 (by norm_num) o h1
      exact h k hk
    have neD : ∀ g : Q, (zpowers g).prod (⊤ : Subgroup C9) ≠
        (⊤ : Subgroup Q).prod (zpowers (c ^ 3)) := by
      intro g e
      have h1 : ((g, c) : Q × C9) ∈ (zpowers g).prod ⊤ := (mI _ _).mpr (mem_zpowers _)
      rw [e] at h1
      have h2 : c ∈ zpowers (c ^ 3) := h1.2
      obtain ⟨k, hk⟩ := mem_zp 3 (by norm_num) (by decide) h2
      have : ∀ k : Fin 3, (c ^ 3) ^ (k : ℕ) ≠ c := by decide
      exact this k hk
    have card : ∀ g : Q, orderOf g = 4 →
        Nat.card ((zpowers g).prod (⊤ : Subgroup C9)) = 36 := by
      intro g h
      rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zpowers, h, card_top, C9c]
    refine ⟨?_, ne _ _ (by decide) (by decide), ne _ _ (by decide) (by decide),
      ne _ _ (by decide) (by decide), neD _, neD _, neD _, card _ o1, card _ o2, card _ o3, ?_⟩
    · ext M
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨classify M, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      exacts [cI _ o1, cI _ o2, cI _ o3, cD]
    · rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, card_top, Nat.card_zpowers, Q8, oc3]

end Arche.Lessons.Sol.L6.B25
