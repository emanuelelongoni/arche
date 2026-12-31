import Mathlib

/-!
Certificates for the worked solutions of the exercises on choosing an extremal object.
-/

namespace Arche.Lessons.Sol.L8.B56

open Equiv

/-! ### Exercise 1 -/

/-- Closed under addition and negation with least positive member `k₀`: the multiples of `k₀`. -/
theorem mem_iff_dvd_of_closed (K : Set ℤ) (hadd : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K)
    (hneg : ∀ a ∈ K, -a ∈ K) (k₀ : ℤ) (hk : k₀ ∈ K) (hpos : 0 < k₀)
    (hmin : ∀ k ∈ K, 0 < k → k₀ ≤ k) (k : ℤ) : k ∈ K ↔ k₀ ∣ k := by
  let S : AddSubgroup ℤ :=
    { carrier := K
      add_mem' := fun ha hb => hadd _ ha _ hb
      zero_mem' := by
        have := hadd _ hk _ (hneg _ hk)
        simpa using this
      neg_mem' := fun ha => hneg _ ha }
  have hmul : ∀ q : ℤ, q * k₀ ∈ K := fun q => by
    have : q • k₀ ∈ S := S.zsmul_mem hk q
    rwa [smul_eq_mul] at this
  constructor
  · intro h
    have hr : k % k₀ ∈ K := by
      have h2 := hadd _ h _ (hneg _ (hmul (k / k₀)))
      have e : k + -(k / k₀ * k₀) = k % k₀ := by
        rw [Int.emod_def, mul_comm]; ring
      rwa [e] at h2
    have h0 : 0 ≤ k % k₀ := Int.emod_nonneg _ hpos.ne'
    have h1 : k % k₀ < k₀ := Int.emod_lt_of_pos _ hpos
    rcases h0.lt_or_eq with h3 | h3
    · have := hmin _ hr h3
      omega
    · exact Int.dvd_of_emod_eq_zero h3.symm
  · rintro ⟨q, rfl⟩
    rw [mul_comm]; exact hmul q

def g : Perm (Fin 6) := finRotate 6

lemma g_zpow (k : ℤ) : g ^ k = g ^ (k % 6).toNat := by
  have h6 : g ^ (6 : ℤ) = 1 := by
    have : g ^ 6 = 1 := by unfold g; decide
    exact_mod_cast this
  have h0 : 0 ≤ k % 6 := Int.emod_nonneg _ (by norm_num)
  rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  conv_lhs => rw [← Int.emod_add_mul_ediv k 6]
  rw [zpow_add, zpow_mul, h6, one_zpow, mul_one]

lemma stab (S : Finset (Fin 6)) (d : ℕ) (hd : d ∣ 6)
    (h : ∀ r : Fin 6, S.image (g ^ (r : ℕ)) = S ↔ d ∣ (r : ℕ)) (k : ℤ) :
    (g ^ k) '' (S : Set (Fin 6)) = S ↔ (d : ℤ) ∣ k := by
  have h0 : 0 ≤ k % 6 := Int.emod_nonneg _ (by norm_num)
  have h1 : k % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
  have hlt : (k % 6).toNat < 6 := by omega
  rw [g_zpow, ← Finset.coe_image, Finset.coe_inj, h ⟨_, hlt⟩]
  have hd' : (d : ℤ) ∣ 6 := by exact_mod_cast hd
  rw [← Int.natCast_dvd_natCast]
  simp only [Int.toNat_of_nonneg h0]
  exact (Int.dvd_iff_dvd_of_dvd_sub (hd'.trans ⟨-(k / 6), by rw [Int.emod_def]; ring⟩))

/-- x.tech.choose-an-extremal-object.01.solution -/
theorem exponent_sets :
    (∀ (k : ℤ) (j : Fin 6), ((((g ^ k) j : Fin 6) : ℕ) : ℤ) = ((j : ℕ) + k) % 6) ∧
    (∀ k : ℤ, (g ^ k) '' {0, 2, 4} = {0, 2, 4} ↔ 2 ∣ k) ∧
    (∀ k : ℤ, (g ^ k) '' {0, 3} = {0, 3} ↔ 3 ∣ k) ∧
    (∀ k : ℤ, (g ^ k) '' {0, 1} = {0, 1} ↔ 6 ∣ k) ∧
    (∀ K : Set ℤ, (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) → (∀ a ∈ K, -a ∈ K) →
      ∀ k₀ ∈ K, 0 < k₀ → (∀ k ∈ K, 0 < k → k₀ ≤ k) → ∀ k, k ∈ K ↔ k₀ ∣ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k j
    have key : ∀ (r j : Fin 6), (((g ^ (r : ℕ)) j : Fin 6) : ℕ) = ((j : ℕ) + (r : ℕ)) % 6 := by
      unfold g; decide
    have h0 : 0 ≤ k % 6 := Int.emod_nonneg _ (by norm_num)
    have h1 : k % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
    have hlt : (k % 6).toNat < 6 := by omega
    have := key ⟨_, hlt⟩ j
    rw [g_zpow, this]
    push_cast
    rw [Int.toNat_of_nonneg h0, Int.add_emod_emod]
  · intro k
    have := stab {0, 2, 4} 2 (by norm_num) (by unfold g; decide) k
    simpa using this
  · intro k
    have := stab {0, 3} 3 (by norm_num) (by unfold g; decide) k
    simpa using this
  · intro k
    have := stab {0, 1} 6 (by norm_num) (by unfold g; decide) k
    simpa using this
  · intro K h1 h2 k₀ hk hp hm k
    exact mem_iff_dvd_of_closed K h1 h2 k₀ hk hp hm k

/-! ### Exercise 2 -/

lemma finite_le_coatom (G : Type*) [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M :=
  (eq_top_or_exists_le_coatom H).resolve_left hH

lemma largest_is_coatom (G : Type*) [Group G] [Finite G] (H K : Subgroup G) (h1 : H ≤ K)
    (h2 : K ≠ ⊤) (hmax : ∀ L : Subgroup G, H ≤ L → L ≠ ⊤ → Nat.card L ≤ Nat.card K) :
    IsCoatom K := by
  refine ⟨h2, fun L hL => ?_⟩
  by_contra hne
  have := hmax L (h1.trans hL.le) hne
  exact hL.ne (Subgroup.eq_of_le_of_card_ge hL.le this)

lemma prime_coatom (p : ℕ) (hp : p.Prime) : IsCoatom (AddSubgroup.zmultiples (p : ℤ)) := by
  constructor
  · intro h
    have : (1 : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := h ▸ AddSubgroup.mem_top _
    rw [Int.mem_zmultiples_iff] at this
    have := Int.le_of_dvd one_pos this
    have := hp.one_lt
    omega
  · intro L hL
    obtain ⟨d, rfl⟩ : ∃ d : ℤ, L = AddSubgroup.zmultiples d := by
      obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq L).mp inferInstance
      exact ⟨d, hd.symm⟩
    have hdp : d ∣ (p : ℤ) := by
      have : (p : ℤ) ∈ AddSubgroup.zmultiples d := hL.le (AddSubgroup.mem_zmultiples _)
      exact Int.mem_zmultiples_iff.mp this
    have : d.natAbs ∣ p := Int.natAbs_dvd_natAbs.mpr hdp
    rcases (Nat.dvd_prime hp).mp this with h | h
    · rw [eq_top_iff]
      intro x _
      rw [Int.mem_zmultiples_iff, ← Int.natAbs_dvd, h]
      exact one_dvd _
    · exfalso
      apply hL.not_ge
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, ← Int.dvd_natAbs, h]

lemma rat_no_coatom (M : AddSubgroup ℚ) (hM : IsCoatom M) : False := by
  have : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.mpr hM
  have : IsSimpleOrder (AddSubgroup (ℚ ⧸ M)) :=
    (QuotientAddGroup.comapMk'OrderIso M).isSimpleOrder
  have : Nontrivial (ℚ ⧸ M) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
      by_contra h
      push Not at h
      exact hM.1 (by rw [eq_top_iff]; exact fun x _ => h x)
    exact ⟨⟨(x : ℚ ⧸ M), 0, fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)⟩⟩
  have : IsSimpleAddGroup (ℚ ⧸ M) :=
    ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
  have hp : (Nat.card (ℚ ⧸ M)).Prime := IsSimpleAddGroup.prime_card
  set p := Nat.card (ℚ ⧸ M) with hpdef
  apply hM.1
  rw [eq_top_iff]
  intro w _
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : p • ((w / p : ℚ) : ℚ ⧸ M) = 0 := by
    rw [hpdef]; exact card_nsmul_eq_zero'
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul,
    mul_div_cancel₀ _ hp0] at h1
  exact h1

/-- x.tech.choose-an-extremal-object.02.solution -/
theorem maximal_subgroups.{u} :
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
      ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M) ∧
    (∀ (G : Type u) [Group G] [Finite G] (H K : Subgroup G), H ≤ K → K ≠ ⊤ →
      (∀ L : Subgroup G, H ≤ L → L ≠ ⊤ → Nat.card L ≤ Nat.card K) → IsCoatom K) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊤ → ∃ M : AddSubgroup ℤ, IsCoatom M ∧ H ≤ M) ∧
    (∀ H : AddSubgroup ℤ, ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ)) ∧
    (∀ n : ℕ, AddSubgroup.zmultiples (n : ℤ) = ⊤ ↔ n = 1) ∧
    (∀ p : ℕ, p.Prime → IsCoatom (AddSubgroup.zmultiples (p : ℤ))) ∧
    (¬ ∀ H : AddSubgroup ℚ, H ≠ ⊤ → ∃ M : AddSubgroup ℚ, IsCoatom M ∧ H ≤ M) ∧
    ((⊥ : AddSubgroup ℚ) ≠ ⊤) ∧
    (∀ M : AddSubgroup ℚ, ¬ IsCoatom M) := by
  have hsub : ∀ H : AddSubgroup ℤ, ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) := by
    intro H
    obtain ⟨d, hd⟩ : ∃ d : ℤ, H = AddSubgroup.zmultiples d := by
      obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp inferInstance
      exact ⟨d, hd.symm⟩
    exact ⟨d.natAbs, by rw [hd, Int.zmultiples_natAbs]⟩
  have htop : ∀ n : ℕ, AddSubgroup.zmultiples (n : ℤ) = ⊤ ↔ n = 1 := by
    intro n
    constructor
    · intro h
      have : (1 : ℤ) ∈ AddSubgroup.zmultiples (n : ℤ) := h ▸ AddSubgroup.mem_top _
      rw [Int.mem_zmultiples_iff] at this
      exact Nat.dvd_one.mp (by exact_mod_cast this)
    · rintro rfl
      rw [eq_top_iff]
      intro x _
      exact Int.mem_zmultiples_iff.mpr (by simp)
  have hq : (⊥ : AddSubgroup ℚ) ≠ ⊤ := by
    intro h
    have : (1 : ℚ) ∈ (⊥ : AddSubgroup ℚ) := h ▸ AddSubgroup.mem_top _
    exact one_ne_zero (AddSubgroup.mem_bot.mp this)
  refine ⟨fun G _ _ H h => finite_le_coatom G H h,
    fun G _ _ H K h1 h2 h3 => largest_is_coatom G H K h1 h2 h3, ?_, hsub, htop, prime_coatom,
    ?_, hq, rat_no_coatom⟩
  · intro H hH
    obtain ⟨n, rfl⟩ := hsub H
    have hn : n ≠ 1 := fun h => hH ((htop n).mpr h)
    have key : ∀ p : ℕ, p.Prime → p ∣ n →
        ∃ M : AddSubgroup ℤ, IsCoatom M ∧ AddSubgroup.zmultiples (n : ℤ) ≤ M := by
      intro p hp hpn
      refine ⟨_, prime_coatom p hp, ?_⟩
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
      exact_mod_cast hpn
    rcases eq_or_ne n 0 with h0 | h0
    · exact key 2 Nat.prime_two (h0 ▸ dvd_zero 2)
    · exact key _ (Nat.minFac_prime hn) (Nat.minFac_dvd n)
  · intro h
    obtain ⟨M, hM, _⟩ := h ⊥ hq
    exact rat_no_coatom M hM

/-! ### Exercise 3 -/

/-- x.tech.choose-an-extremal-object.03.solution -/
theorem missing_step (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (C : Set V) (v : V)
    (hC : LinearIndepOn K id C) (hv : v ∉ Submodule.span K C) :
    v ∉ C ∧ LinearIndepOn K id (insert v C) :=
  ⟨fun h => hv (Submodule.subset_span h), hC.id_insert hv⟩

/-! ### Exercise 4 -/

lemma maximal_props (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Subgroup G)
    (hP : IsPGroup p P) (hmax : ∀ Q : Subgroup G, IsPGroup p Q → P ≤ Q → Q = P) :
    (∀ x ∈ Subgroup.normalizer (P : Set G), (∃ a : ℕ, orderOf x = p ^ a) → x ∈ P) ∧
      ¬ p ∣ P.relIndex (Subgroup.normalizer (P : Set G)) := by
  constructor
  · rintro x hx ⟨a, ha⟩
    have hz : IsPGroup p (Subgroup.zpowers x) :=
      IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, ha])
    have hle : Subgroup.zpowers x ≤ Subgroup.normalizer (P : Set G) :=
      Subgroup.zpowers_le.mpr hx
    have hsup : IsPGroup p (Subgroup.zpowers x ⊔ P : Subgroup G) :=
      hz.to_sup_of_normal_right' hP hle
    have := hmax _ hsup le_sup_right
    rw [← this]
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  · intro hdvd
    set N := Subgroup.normalizer (P : Set G) with hN
    set P' := P.subgroupOf N with hP'
    have hPN : P ≤ N := Subgroup.le_normalizer
    have : P'.Normal := by rw [hP', hN]; infer_instance
    have hcard : p ∣ Nat.card (N ⧸ P') := hdvd
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p hcard
    have hz : IsPGroup p (Subgroup.zpowers q) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hq, pow_one])
    have hker : IsPGroup p (QuotientGroup.mk' P').ker := by
      rw [QuotientGroup.ker_mk']
      exact hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPN).symm
    set K := (Subgroup.zpowers q).comap (QuotientGroup.mk' P') with hK
    have hKp : IsPGroup p K := hz.comap_of_ker_isPGroup _ hker
    have hKG : IsPGroup p (K.map N.subtype) := hKp.map _
    have hPK : P ≤ K.map N.subtype := by
      intro y hy
      refine ⟨⟨y, hPN hy⟩, ?_, rfl⟩
      have h1 : (QuotientGroup.mk' P') ⟨y, hPN hy⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hy
      show (QuotientGroup.mk' P') ⟨y, hPN hy⟩ ∈ Subgroup.zpowers q
      rw [h1]; exact one_mem _
    have heq := hmax _ hKG hPK
    obtain ⟨n, hn⟩ := QuotientGroup.mk'_surjective P' q
    have hnK : n ∈ K := by
      show (QuotientGroup.mk' P') n ∈ Subgroup.zpowers q
      rw [hn]; exact Subgroup.mem_zpowers q
    have hnP : (n : G) ∈ P := by
      rw [← heq]; exact ⟨n, hnK, rfl⟩
    have : q = 1 := by
      rw [← hn]; exact (QuotientGroup.eq_one_iff _).mpr hnP
    rw [this, orderOf_one] at hq
    exact (Fact.out : p.Prime).one_lt.ne hq

lemma join_order (G : Type*) [Group G] [Finite G] (P H : Subgroup G)
    (hle : H ≤ Subgroup.normalizer (P : Set G)) :
    Nat.card (H ⊔ P : Subgroup G) * Nat.card (P ⊓ H : Subgroup G) = Nat.card P * Nat.card H := by
  have : (P.subgroupOf H).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hle
  have : (P.subgroupOf (H ⊔ P)).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (sup_le hle Subgroup.le_normalizer)
  have e := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient H P hle).toEquiv
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P.subgroupOf H)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P.subgroupOf (H ⊔ P))
  have i1 : Nat.card (P.subgroupOf H) = Nat.card (P ⊓ H : Subgroup G) := by
    rw [← Subgroup.inf_subgroupOf_right P H]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have i2 : Nat.card (P.subgroupOf (H ⊔ P)) = Nat.card P :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  rw [i1] at h1
  rw [i2, ← e] at h2
  rw [h2, h1]; ring

lemma preimage_order (G : Type*) [Group G] [Finite G] (N : Subgroup G) (P' : Subgroup N)
    [P'.Normal] (Q : Subgroup (N ⧸ P')) :
    Nat.card (Q.comap (QuotientGroup.mk' P')) = Nat.card Q * Nat.card P' := by
  have a := Subgroup.card_mul_index (Q.comap (QuotientGroup.mk' P'))
  have b := Subgroup.card_mul_index Q
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective P')] at a
  have c := Subgroup.card_eq_card_quotient_mul_card_subgroup P'
  rw [← b] at c
  have : 0 < Q.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine Nat.eq_of_mul_eq_mul_right this ?_
  rw [a, c]; ring

lemma exists_largest (G : Type*) [Group G] [Finite G] (p : ℕ) :
    ∃ P : Subgroup G, IsPGroup p P ∧
      ∀ Q : Subgroup G, IsPGroup p Q → Nat.card Q ≤ Nat.card P := by
  have hne : {Q : Subgroup G | IsPGroup p Q}.Nonempty := ⟨⊥, IsPGroup.of_bot⟩
  obtain ⟨P, hP, hm⟩ := Set.exists_max_image _ (fun Q : Subgroup G => Nat.card Q)
    (Set.toFinite _) hne
  exact ⟨P, hP, hm⟩

abbrev S4 := Perm (Fin 4)

/-- The 3-cycle (1 2 3), written on `Fin 4` as (0 1 2). -/
def c : S4 := swap 0 1 * swap 1 2
def c₂ : S4 := swap 0 1 * swap 1 3
def c₃ : S4 := swap 0 2 * swap 2 3
def c₄ : S4 := swap 1 2 * swap 2 3

lemma mem_zpowers3 {G : Type*} [Group G] (x : G) (hx : x ^ 3 = 1) (y : G) :
    y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x ∨ y = x ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    have h3 : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx
    have e : x ^ k = x ^ (k % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
    have h1 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    simp only [e]
    rcases this with h | h | h <;> rw [h]
    · exact Or.inl (zpow_zero x)
    · exact Or.inr (Or.inl (zpow_one x))
    · exact Or.inr (Or.inr (by exact_mod_cast rfl))
  · rintro (rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · exact pow_mem (Subgroup.mem_zpowers _) 2

lemma card_three (P : Subgroup S4) :
    Nat.card P = 3 ↔ P = Subgroup.zpowers c ∨ P = Subgroup.zpowers c₂ ∨
      P = Subgroup.zpowers c₃ ∨ P = Subgroup.zpowers c₄ := by
  have hz : ∀ x : S4, x ^ 3 = 1 → x ≠ 1 → Nat.card (Subgroup.zpowers x) = 3 := by
    intro x h1 h2
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime h1 h2
  constructor
  · intro h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hP1 : P ≠ ⊥ := by
      intro hb
      rw [hb, Subgroup.card_bot] at h
      omega
    obtain ⟨x, hxP, hx1⟩ := (Subgroup.bot_or_exists_ne_one P).resolve_left hP1
    have hx3 : x ^ 3 = 1 := by
      have := pow_card_eq_one' (G := P) (x := ⟨x, hxP⟩)
      rw [h] at this
      simpa using congrArg Subtype.val this
    have hP : P = Subgroup.zpowers x :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxP)
        (by rw [h, hz x hx3 hx1])).symm
    have key : ∀ y : S4, y ^ 3 = 1 → y ≠ 1 → (y = c ∨ y = c ^ 2) ∨ (y = c₂ ∨ y = c₂ ^ 2) ∨
        (y = c₃ ∨ y = c₃ ^ 2) ∨ (y = c₄ ∨ y = c₄ ^ 2) := by
      unfold c c₂ c₃ c₄; decide
    have sq : ∀ d : S4, d ^ 3 = 1 → Subgroup.zpowers (d ^ 2) = Subgroup.zpowers d := by
      intro d hd
      apply le_antisymm
      · exact Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) 2)
      · apply Subgroup.zpowers_le.mpr
        have e : (d ^ 2) ^ 2 = d := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hd, one_mul, pow_one]
        have := pow_mem (Subgroup.mem_zpowers (d ^ 2)) 2
        rwa [e] at this
    have h1 : c ^ 3 = 1 := by unfold c; decide
    have h2 : c₂ ^ 3 = 1 := by unfold c₂; decide
    have h3 : c₃ ^ 3 = 1 := by unfold c₃; decide
    have h4 : c₄ ^ 3 = 1 := by unfold c₄; decide
    rw [hP]
    rcases key x hx3 hx1 with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl (sq _ h1)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (sq _ h2))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl (sq _ h3)))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inr (sq _ h4)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hz _ (by unfold c; decide) (by unfold c; decide)
    · exact hz _ (by unfold c₂; decide) (by unfold c₂; decide)
    · exact hz _ (by unfold c₃; decide) (by unfold c₃; decide)
    · exact hz _ (by unfold c₄; decide) (by unfold c₄; decide)

lemma three_group_card (P : Subgroup S4) (hP : IsPGroup 3 P) :
    Nat.card P = 1 ∨ Nat.card P = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have hd : Nat.card P ∣ 24 := by
    have := Subgroup.card_subgroup_dvd_card P
    rw [Nat.card_perm, show Nat.card (Fin 4) = 4 by simp] at this
    exact this
  rw [hn] at hd ⊢
  match n, hd with
  | 0, _ => simp
  | 1, _ => simp
  | n + 2, hd =>
    have h9 : 9 ∣ 24 := Nat.dvd_trans (pow_dvd_pow 3 (Nat.le_add_left 2 n)) hd
    omega

lemma s4_iff (P : Subgroup S4) :
    (IsPGroup 3 P ∧ (∀ x ∈ Subgroup.normalizer (P : Set S4),
        (∃ a : ℕ, orderOf x = 3 ^ a) → x ∈ P) ∧
      ¬ 3 ∣ P.relIndex (Subgroup.normalizer (P : Set S4))) ↔ Nat.card P = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · rintro ⟨hP, h, _⟩
    rcases three_group_card P hP with h1 | h3
    · exfalso
      have hb : P = ⊥ := Subgroup.card_eq_one.mp h1
      have hc : orderOf c = 3 := orderOf_eq_prime (by unfold c; decide) (by unfold c; decide)
      have hn : c ∈ Subgroup.normalizer (P : Set S4) := by
        rw [hb, Subgroup.mem_normalizer_iff]
        intro y
        simp only [Subgroup.mem_bot, conj_eq_one_iff]
      have := h c hn ⟨1, by rw [hc, pow_one]⟩
      rw [hb, Subgroup.mem_bot] at this
      rw [this, orderOf_one] at hc
      omega
    · exact h3
  · intro h
    have hP : IsPGroup 3 P := IsPGroup.of_card (n := 1) (by rw [h, pow_one])
    refine ⟨hP, maximal_props S4 3 P hP fun Q hQ hle => ?_⟩
    refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rcases three_group_card Q hQ with h1 | h1 <;> omega

lemma s4_normalizer :
    (∀ g : S4, g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set S4) ↔ g 3 = 3) ∧
    (Subgroup.zpowers c).relIndex (Subgroup.normalizer (Subgroup.zpowers c : Set S4)) = 2 := by
  have h3 : c ^ 3 = 1 := by unfold c; decide
  have hmem : ∀ g : S4, g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set S4) ↔ g 3 = 3 := by
    intro g
    have key : (∀ y : S4, (y = 1 ∨ y = c ∨ y = c ^ 2) ↔
        (g * y * g⁻¹ = 1 ∨ g * y * g⁻¹ = c ∨ g * y * g⁻¹ = c ^ 2)) ↔ g 3 = 3 := by
      revert g; unfold c; decide
    rw [Subgroup.mem_normalizer_iff, ← key]
    simp only [mem_zpowers3 c h3]
  refine ⟨hmem, ?_⟩
  set N := Subgroup.normalizer (Subgroup.zpowers c : Set S4) with hN
  have hcN : Nat.card N = 6 := by
    have e : N ≃ {g : S4 // g 3 = 3} := Equiv.subtypeEquivRight hmem
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have hcP : Nat.card (Subgroup.zpowers c) = 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime h3 (by unfold c; decide)
  have hle : Subgroup.zpowers c ≤ N := Subgroup.le_normalizer
  have := Subgroup.card_mul_index ((Subgroup.zpowers c).subgroupOf N)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcP, hcN] at this
  show ((Subgroup.zpowers c).subgroupOf N).index = 2
  omega

/-- x.tech.choose-an-extremal-object.04.solution -/
theorem normaliser_of_largest.{u} :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      (∃ P : Subgroup G, IsPGroup p P ∧
        ∀ Q : Subgroup G, IsPGroup p Q → Nat.card Q ≤ Nat.card P) ∧
      (∀ P : Subgroup G, IsPGroup p P →
        (∀ Q : Subgroup G, IsPGroup p Q → Nat.card Q ≤ Nat.card P) →
        (∀ x ∈ Subgroup.normalizer (P : Set G), (∃ a : ℕ, orderOf x = p ^ a) → x ∈ P) ∧
          ¬ p ∣ P.relIndex (Subgroup.normalizer (P : Set G)))) ∧
    (∀ P : Subgroup S4, (IsPGroup 3 P ∧ (∀ x ∈ Subgroup.normalizer (P : Set S4),
        (∃ a : ℕ, orderOf x = 3 ^ a) → x ∈ P) ∧
      ¬ 3 ∣ P.relIndex (Subgroup.normalizer (P : Set S4))) ↔ Nat.card P = 3) ∧
    (∀ P : Subgroup S4, Nat.card P = 3 ↔ P = Subgroup.zpowers c ∨ P = Subgroup.zpowers c₂ ∨
      P = Subgroup.zpowers c₃ ∨ P = Subgroup.zpowers c₄) ∧
    Nat.card {P : Subgroup S4 // Nat.card P = 3} = 4 ∧
    (∀ g : S4, g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set S4) ↔ g 3 = 3) ∧
    (Subgroup.zpowers c).relIndex (Subgroup.normalizer (Subgroup.zpowers c : Set S4)) = 2 ∧
    (∀ (G : Type u) [Group G] [Finite G] (P H : Subgroup G),
      H ≤ Subgroup.normalizer (P : Set G) →
      Nat.card (H ⊔ P : Subgroup G) * Nat.card (P ⊓ H : Subgroup G) = Nat.card P * Nat.card H) ∧
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) (P' : Subgroup N) [P'.Normal]
      (Q : Subgroup (N ⧸ P')),
      Nat.card (Q.comap (QuotientGroup.mk' P')) = Nat.card Q * Nat.card P') ∧
    (∀ d ∈ [c₂, c₃, c₄], ∃ h : S4, h * c * h⁻¹ = d) := by
  refine ⟨?_, s4_iff, card_three, ?_, s4_normalizer.1, s4_normalizer.2,
    fun G _ _ P H h => join_order G P H h, fun G _ _ N P' _ Q => preimage_order G N P' Q,
    by unfold c c₂ c₃ c₄; decide⟩
  · intro G _ _ p hp
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨exists_largest G p, fun P hP hm => maximal_props G p P hP fun Q hQ hle => ?_⟩
    exact (Subgroup.eq_of_le_of_card_ge hle (hm Q hQ)).symm
  · have ne : ∀ a b : S4, a ∉ ({1, b, b ^ 2} : Finset S4) →
        b ^ 3 = 1 → Subgroup.zpowers a ≠ Subgroup.zpowers b := by
      intro a b h hb e
      have : a ∈ Subgroup.zpowers b := e ▸ Subgroup.mem_zpowers a
      rw [mem_zpowers3 b hb] at this
      simp [this] at h
    have h2 : c₂ ^ 3 = 1 := by unfold c₂; decide
    have h3 : c₃ ^ 3 = 1 := by unfold c₃; decide
    have h4 : c₄ ^ 3 = 1 := by unfold c₄; decide
    have n12 := ne c c₂ (by unfold c c₂; decide) h2
    have n13 := ne c c₃ (by unfold c c₃; decide) h3
    have n14 := ne c c₄ (by unfold c c₄; decide) h4
    have n23 := ne c₂ c₃ (by unfold c₂ c₃; decide) h3
    have n24 := ne c₂ c₄ (by unfold c₂ c₄; decide) h4
    have n34 := ne c₃ c₄ (by unfold c₃ c₄; decide) h4
    have e : {P : Subgroup S4 | Nat.card P = 3} = {Subgroup.zpowers c, Subgroup.zpowers c₂,
        Subgroup.zpowers c₃, Subgroup.zpowers c₄} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact card_three P
    show Nat.card ({P : Subgroup S4 | Nat.card P = 3}) = 4
    rw [Nat.card_coe_set_eq, e, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair n34]
    · simp [n23, n24]
    · simp [n12, n13, n14]

/-! ### Exercise 5 -/

abbrev S3 := Perm (Fin 3)

lemma maximal_abelian_S3 (H : Subgroup S3) (x y : S3) (hx : x ∈ H) (hxy : x * y ≠ y * x)
    (hy : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (hyH : y ∈ H) : False :=
  hxy (hy x hx y hyH)

/-- x.tech.choose-an-extremal-object.05.solution -/
theorem flaw_in_step_four.{u} :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ R : Subgroup G, IsPGroup p R →
        (∀ Q : Subgroup G, IsPGroup p Q → Nat.card Q ≤ Nat.card R) →
        ∀ S : Subgroup G, IsPGroup p S → ¬ R < S) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ P R : Subgroup G, IsPGroup p P → IsPGroup p R → Nat.card P < Nat.card R →
        ∃ S : Subgroup G, IsPGroup p S ∧ P < S) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ P Q : Subgroup G, IsPGroup p P → (∀ S : Subgroup G, IsPGroup p S → P ≤ S → S = P) →
        IsPGroup p Q → (∀ S : Subgroup G, IsPGroup p S → Q ≤ S → S = Q) →
        Nat.card P = Nat.card Q) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ P : Subgroup G, IsPGroup p P → (∀ S : Subgroup G, IsPGroup p S → P ≤ S → S = P) →
        (∀ x ∈ Subgroup.normalizer (P : Set G), (∃ a : ℕ, orderOf x = p ^ a) → x ∈ P) ∧
          ¬ p ∣ P.relIndex (Subgroup.normalizer (P : Set G))) ∧
    (∃ P Q : Subgroup S3, P = Subgroup.zpowers (swap 0 1) ∧ Q = alternatingGroup (Fin 3) ∧
      (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) ∧
      (∀ S : Subgroup S3, (∀ a ∈ S, ∀ b ∈ S, a * b = b * a) → P ≤ S → S = P) ∧
      (∀ S : Subgroup S3, (∀ a ∈ S, ∀ b ∈ S, a * b = b * a) → Q ≤ S → S = Q) ∧
      Nat.card P = 2 ∧ Nat.card Q = 3) := by
  have same : ∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ P Q : Subgroup G, IsPGroup p P → (∀ S : Subgroup G, IsPGroup p S → P ≤ S → S = P) →
        IsPGroup p Q → (∀ S : Subgroup G, IsPGroup p S → Q ≤ S → S = Q) →
        Nat.card P = Nat.card Q := by
    intro G _ _ p hp P Q hP mP hQ mQ
    have : Fact p.Prime := ⟨hp⟩
    let SP : Sylow p G := ⟨P, ⟨hP, fun S hS hle => (mP S hS hle).le⟩⟩
    let SQ : Sylow p G := ⟨Q, ⟨hQ, fun S hS hle => (mQ S hS hle).le⟩⟩
    have h1 := SP.card_eq_multiplicity
    have h2 := SQ.card_eq_multiplicity
    exact h1.trans h2.symm
  refine ⟨?_, ?_, same, ?_, ?_⟩
  · intro G _ _ p _ R _ hm S hS hlt
    exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (hm S hS))
  · intro G _ _ p hp P R hP hR hlt
    have : Fact p.Prime := ⟨hp⟩
    by_contra hno
    have mP : ∀ S : Subgroup G, IsPGroup p S → P ≤ S → S = P := by
      intro S hS hle
      by_contra hne
      exact hno ⟨S, hS, lt_of_le_of_ne hle (Ne.symm hne)⟩
    obtain ⟨T, hT⟩ := hR.exists_le_sylow
    have := same G p hp P T hP mP T.isPGroup
      (fun S hS hle => le_antisymm (T.maximal_isPGroup.2 hS hle) hle)
    have h2 := Subgroup.card_le_of_le hT
    have h3 : Nat.card (T : Subgroup G) = Nat.card T := rfl
    omega
  · intro G _ _ p hp P hP mP
    have : Fact p.Prime := ⟨hp⟩
    exact maximal_props G p P hP mP
  · have hA : ∀ a : S3, a ∈ alternatingGroup (Fin 3) → ∀ b : S3, b ∈ alternatingGroup (Fin 3) →
        a * b = b * a := by
      simp only [Equiv.Perm.mem_alternatingGroup]; decide
    have h2 : orderOf (swap 0 1 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have memP : ∀ y : S3, y ∈ Subgroup.zpowers (swap 0 1 : S3) ↔ y = 1 ∨ y = swap 0 1 := by
      intro y
      constructor
      · rintro ⟨k, rfl⟩
        have h2' : (swap 0 1 : S3) ^ (2 : ℤ) = 1 := by
          have : (swap 0 1 : S3) ^ 2 = 1 := by decide
          exact_mod_cast this
        have e : (swap 0 1 : S3) ^ k = swap 0 1 ^ (k % 2) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
          rw [zpow_add, zpow_mul, h2', one_zpow, mul_one]
        have : k % 2 = 0 ∨ k % 2 = 1 := by omega
        simp only [e]
        rcases this with h | h <;> rw [h]
        · exact Or.inl (zpow_zero _)
        · exact Or.inr (zpow_one _)
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have cA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    refine ⟨_, _, rfl, rfl, ?_, hA, ?_, ?_, by rw [Nat.card_zpowers, h2], cA⟩
    · intro a ha b hb
      rcases (memP a).mp ha with rfl | rfl <;> rcases (memP b).mp hb with rfl | rfl <;> simp
    · intro S hS hle
      refine le_antisymm (fun y hy => ?_) hle
      have key : ∀ y : S3, y * swap 0 1 = swap 0 1 * y → y = 1 ∨ y = swap 0 1 := by decide
      exact (memP y).mpr (key y (hS y hy _ (hle (Subgroup.mem_zpowers _))))
    · intro S hS hle
      refine le_antisymm (fun y hy => ?_) hle
      have key : ∀ y : S3, (∀ a : S3, Perm.sign a = 1 → y * a = a * y) → Perm.sign y = 1 := by
        decide
      rw [Equiv.Perm.mem_alternatingGroup]
      exact key y fun a ha => hS y hy a (hle (Equiv.Perm.mem_alternatingGroup.mpr ha))

/-! ### Exercise 6 -/

/-- x.tech.choose-an-extremal-object.06.solution -/
theorem fixed_point (G X : Type*) [Group G] [MulAction G X] [Finite X] (p k : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ k) (hX : ¬ p ∣ Nat.card X) :
    (∀ x : X, Nat.card (MulAction.orbit G x) = (MulAction.stabilizer G x).index ∧
      ∃ m, Nat.card (MulAction.orbit G x) = p ^ m) ∧
    (∀ x : X, (∀ g : G, g • x = x) ↔ Nat.card (MulAction.orbit G x) = 1) ∧
    ∃ x : X, ∀ g : G, g • x = x := by
  have : Fact p.Prime := ⟨hp⟩
  have orb : ∀ x : X, Nat.card (MulAction.orbit G x) = (MulAction.stabilizer G x).index :=
    fun x => by rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
  refine ⟨fun x => ⟨orb x, ?_⟩, fun x => ?_, ?_⟩
  · have hd : (MulAction.stabilizer G x).index ∣ p ^ k :=
      hG ▸ Subgroup.index_dvd_card _
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨m, (orb x).trans hm⟩
  · rw [orb, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    rfl
  · have hP : IsPGroup p G := IsPGroup.of_card hG
    obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card X hX
    exact ⟨x, hx⟩

/-! ### Exercise 7 -/

abbrev A := ZMod 8 × ZMod 2

open AddSubgroup

lemma memz (a y : A) : y ∈ zmultiples a ↔ ∃ n : Fin 8, (n : ℕ) • a = y := by
  have h8 : (8 : ℤ) • a = 0 := by
    have : ∀ a : A, (8 : ℕ) • a = 0 := by decide
    exact_mod_cast this a
  constructor
  · rintro ⟨k, rfl⟩
    have h0 : 0 ≤ k % 8 := Int.emod_nonneg _ (by norm_num)
    have h1 : k % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
    have hlt : (k % 8).toNat < 8 := by omega
    refine ⟨⟨_, hlt⟩, ?_⟩
    show (k % 8).toNat • a = k • a
    rw [← natCast_zsmul, Int.toNat_of_nonneg h0]
    conv_rhs => rw [← Int.emod_add_mul_ediv k 8]
    rw [add_zsmul, mul_comm, mul_zsmul, h8, zsmul_zero, add_zero]
  · rintro ⟨n, rfl⟩
    exact nsmul_mem (mem_zmultiples a) _

lemma memH (z : A) : z ∈ zmultiples ((1, 0) : A) ↔ z.2 = 0 := by
  rw [memz]; revert z; decide

lemma complements (X : AddSubgroup A) :
    IsCompl (zmultiples ((1, 0) : A)) X ↔
      X = zmultiples ((0, 1) : A) ∨ X = zmultiples ((4, 1) : A) := by
  constructor
  · intro h
    have hd : ∀ y ∈ X, y.2 = 0 → y = 0 := by
      intro y hy h0
      have : y ∈ zmultiples ((1, 0) : A) ⊓ X := ⟨(memH y).mpr h0, hy⟩
      rwa [h.disjoint.eq_bot, mem_bot] at this
    obtain ⟨x, hx, hx2⟩ : ∃ x ∈ X, x.2 = 1 := by
      have : ((0, 1) : A) ∈ zmultiples ((1, 0) : A) ⊔ X := by
        rw [h.codisjoint.eq_top]; trivial
      obtain ⟨y, hy, z, hz, e⟩ := mem_sup.mp this
      refine ⟨z, hz, ?_⟩
      have := congrArg Prod.snd e
      rw [Prod.snd_add, (memH y).mp hy, zero_add] at this
      exact this
    have h2x : (2 : ℕ) • x = 0 := by
      refine hd _ (nsmul_mem hx 2) ?_
      have : ∀ x : A, ((2 : ℕ) • x).2 = 0 := by decide
      exact this x
    have hXx : X = zmultiples x := by
      refine le_antisymm (fun y hy => ?_) (zmultiples_le.mpr hx)
      have key : ∀ x y : A, x.2 = 1 → y - (y.2.val) • x = 0 ∨ (y - (y.2.val) • x).2 = 0 := by decide
      have key2 : ∀ x y : A, x.2 = 1 → (y - (y.2.val) • x).2 = 0 := by decide
      have := hd _ (sub_mem hy (nsmul_mem hx _)) (key2 x y hx2)
      rw [sub_eq_zero] at this
      rw [this]
      exact nsmul_mem (mem_zmultiples x) _
    have : ∀ x : A, x.2 = 1 → (2 : ℕ) • x = 0 → x = (0, 1) ∨ x = (4, 1) := by decide
    rcases this x hx2 h2x with rfl | rfl
    · exact Or.inl hXx
    · exact Or.inr hXx
  · intro h
    obtain ⟨x, hx2, h2x, rfl⟩ : ∃ x : A, x.2 = 1 ∧ (2 : ℕ) • x = 0 ∧ X = zmultiples x := by
      rcases h with h | h
      · exact ⟨_, rfl, by decide, h⟩
      · exact ⟨_, rfl, by decide, h⟩
    constructor
    · rw [disjoint_def]
      intro y hyH hy
      rw [memH] at hyH
      obtain ⟨n, rfl⟩ := (memz _ _).mp hy
      have : ∀ x : A, x.2 = 1 → (2 : ℕ) • x = 0 → ∀ n : Fin 8, ((n : ℕ) • x).2 = 0 →
          (n : ℕ) • x = 0 := by decide
      exact this x hx2 h2x n hyH
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      refine mem_sup.mpr ⟨z - (z.2.val) • x, ?_, (z.2.val) • x, nsmul_mem (mem_zmultiples x) _,
        sub_add_cancel _ _⟩
      rw [memH]
      have key2 : ∀ x z : A, x.2 = 1 → (z - (z.2.val) • x).2 = 0 := by decide
      exact key2 x z hx2

lemma cyclic_over_v (a : A) (h : ((2, 1) : A) ∈ zmultiples a) :
    zmultiples a = zmultiples ((2, 1) : A) := by
  refine le_antisymm (zmultiples_le.mpr ?_) (zmultiples_le.mpr h)
  have key : ∀ a : A, (∃ n : Fin 8, (n : ℕ) • a = (2, 1)) →
      ∃ m : Fin 8, (m : ℕ) • ((2, 1) : A) = a := by decide
  exact (memz _ _).mpr (key a ((memz _ _).mp h))

lemma no_complement_v (X : AddSubgroup A) : ¬ IsCompl (zmultiples ((2, 1) : A)) X := by
  intro h
  have : ((1, 0) : A) ∈ zmultiples ((2, 1) : A) ⊔ X := by
    rw [h.codisjoint.eq_top]; trivial
  obtain ⟨y, hy, z, hz, e⟩ := mem_sup.mp this
  obtain ⟨n, rfl⟩ := (memz _ _).mp hy
  have key : ∀ (n : Fin 8) (z : A), (n : ℕ) • ((2, 1) : A) + z = (1, 0) →
      (4 : ℕ) • z = (4, 0) := by decide
  have h4 : ((4, 0) : A) ∈ X := key n z e ▸ nsmul_mem hz 4
  have h4' : ((4, 0) : A) ∈ zmultiples ((2, 1) : A) := (memz _ _).mpr ⟨2, by decide⟩
  have := disjoint_def.mp h.disjoint h4' h4
  exact absurd this (by decide)

lemma order_four (Y : AddSubgroup A) (hY : Nat.card Y = 4) :
    (Y : Set A) = ({0, (2, 0), (4, 0), (6, 0)} : Finset A) ∨
    (Y : Set A) = ({0, (2, 1), (4, 0), (6, 1)} : Finset A) ∨
    (Y : Set A) = ({0, (4, 0), (0, 1), (4, 1)} : Finset A) := by
  have h4 : ∀ x ∈ Y, (4 : ℕ) • x = 0 := by
    intro x hx
    have := card_nsmul_eq_zero' (G := Y) (x := ⟨x, hx⟩)
    rw [hY] at this
    simpa using congrArg Subtype.val this
  have set_eq : ∀ (s : Finset A), s.card = 4 → (∀ y ∈ Y, y ∈ s) → (Y : Set A) = s := by
    intro s hs hsub
    refine Set.eq_of_subset_of_ncard_le (fun y hy => hsub y hy) ?_ (Set.toFinite _)
    rw [Set.ncard_coe_finset, hs, ← Nat.card_coe_set_eq]
    exact hY.ge
  by_cases h : ∃ x ∈ Y, (2 : ℕ) • x ≠ 0
  · obtain ⟨x, hx, hx2⟩ := h
    have hox : addOrderOf x = 4 :=
      addOrderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hx2) (by simpa using h4 x hx)
    have hYx : zmultiples x = Y :=
      eq_of_le_of_card_ge (zmultiples_le.mpr hx) (by rw [hY, Nat.card_zmultiples, hox])
    have key : ∀ x : A, (2 : ℕ) • x ≠ 0 → (4 : ℕ) • x = 0 →
        (∀ n : Fin 8, (n : ℕ) • x ∈ ({0, (2, 0), (4, 0), (6, 0)} : Finset A)) ∨
        (∀ n : Fin 8, (n : ℕ) • x ∈ ({0, (2, 1), (4, 0), (6, 1)} : Finset A)) := by decide
    have inY : ∀ y ∈ Y, ∃ n : Fin 8, (n : ℕ) • x = y := fun y hy =>
      (memz _ _).mp (hYx ▸ hy)
    rcases key x hx2 (h4 x hx) with k | k
    · left
      refine set_eq _ (by decide) fun y hy => ?_
      obtain ⟨n, rfl⟩ := inY y hy
      exact k n
    · right; left
      refine set_eq _ (by decide) fun y hy => ?_
      obtain ⟨n, rfl⟩ := inY y hy
      exact k n
  · push Not at h
    right; right
    have key : ∀ y : A, (2 : ℕ) • y = 0 → y ∈ ({0, (4, 0), (0, 1), (4, 1)} : Finset A) := by decide
    exact set_eq _ (by decide) fun y hy => key y (h y hy)

/-- x.tech.choose-an-extremal-object.07.solution -/
theorem complements_in_Z8_Z2 :
    (∀ X : AddSubgroup A, IsCompl (zmultiples ((1, 0) : A)) X ↔
      X = zmultiples ((0, 1) : A) ∨ X = zmultiples ((4, 1) : A)) ∧
    zmultiples ((0, 1) : A) ≠ zmultiples ((4, 1) : A) ∧
    (∀ a : A, ((2, 1) : A) ∈ zmultiples a → zmultiples a = zmultiples ((2, 1) : A)) ∧
    (∀ X : AddSubgroup A, ¬ IsCompl (zmultiples ((2, 1) : A)) X) ∧
    addOrderOf ((1, 0) : A) = 8 ∧ (∀ x : A, addOrderOf x ≤ 8) ∧
    addOrderOf ((2, 1) : A) = 4 ∧
    (∀ x : A, addOrderOf x = 2 ↔ x = (4, 0) ∨ x = (0, 1) ∨ x = (4, 1)) ∧
    (zmultiples ((2, 1) : A) : Set A) = ({0, (2, 1), (4, 0), (6, 1)} : Finset A) ∧
    (∀ Y : AddSubgroup A, Nat.card Y = 4 →
      (Y : Set A) = ({0, (2, 0), (4, 0), (6, 0)} : Finset A) ∨
      (Y : Set A) = ({0, (2, 1), (4, 0), (6, 1)} : Finset A) ∨
      (Y : Set A) = ({0, (4, 0), (0, 1), (4, 1)} : Finset A)) ∧
    (∀ x : A, addOrderOf x = 4 ↔ x = (2, 0) ∨ x = (6, 0) ∨ x = (2, 1) ∨ x = (6, 1)) ∧
    (zmultiples ((2, 0) : A) : Set A) = ({0, (2, 0), (4, 0), (6, 0)} : Finset A) ∧
    (∃ Y : AddSubgroup A, (Y : Set A) = ({0, (4, 0), (0, 1), (4, 1)} : Finset A)) := by
  have o8 : addOrderOf ((1, 0) : A) = 8 :=
    addOrderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  have o4 : addOrderOf ((2, 1) : A) = 4 :=
    addOrderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have ex4 : ∀ x : A, addOrderOf x = 4 ↔
      x = (2, 0) ∨ x = (6, 0) ∨ x = (2, 1) ∨ x = (6, 1) := by
    intro x
    have key : ∀ x : A, ((2 : ℕ) • x ≠ 0 ∧ (4 : ℕ) • x = 0) ↔
        x = (2, 0) ∨ x = (6, 0) ∨ x = (2, 1) ∨ x = (6, 1) := by decide
    rw [← key]
    constructor
    · intro h
      refine ⟨fun h2 => ?_, h ▸ addOrderOf_nsmul_eq_zero x⟩
      have := addOrderOf_dvd_of_nsmul_eq_zero h2
      rw [h] at this
      omega
    · rintro ⟨h2, h4⟩
      exact addOrderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
  have z2 : (zmultiples ((2, 0) : A) : Set A) = ({0, (2, 0), (4, 0), (6, 0)} : Finset A) := by
    ext y
    rw [SetLike.mem_coe, memz, Finset.mem_coe]
    revert y; decide
  let Y : AddSubgroup A :=
    { carrier := ({0, (4, 0), (0, 1), (4, 1)} : Finset A)
      add_mem' := fun {a b} ha hb => by
        have : ∀ a ∈ ({0, (4, 0), (0, 1), (4, 1)} : Finset A),
            ∀ b ∈ ({0, (4, 0), (0, 1), (4, 1)} : Finset A),
            a + b ∈ ({0, (4, 0), (0, 1), (4, 1)} : Finset A) := by decide
        exact this a ha b hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        have : ∀ a ∈ ({0, (4, 0), (0, 1), (4, 1)} : Finset A),
            -a ∈ ({0, (4, 0), (0, 1), (4, 1)} : Finset A) := by decide
        exact this a ha }
  refine ⟨complements, ?_, cyclic_over_v, no_complement_v, o8, ?_, o4, ?_, ?_, order_four,
    ex4, z2, ⟨Y, rfl⟩⟩
  · intro h
    have : ((0, 1) : A) ∈ zmultiples ((4, 1) : A) := h ▸ mem_zmultiples _
    rw [memz] at this
    revert this; decide
  · intro x
    have : ∀ x : A, (8 : ℕ) • x = 0 := by decide
    exact Nat.le_of_dvd (by norm_num) (addOrderOf_dvd_of_nsmul_eq_zero (this x))
  · intro x
    rw [addOrderOf_eq_prime_iff]
    revert x; decide
  · ext y
    rw [SetLike.mem_coe, memz, Finset.mem_coe]
    revert y; decide

/-! ### Exercise 8 -/

lemma quotient_facts (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤)
    (hmax : ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card K ≤ Nat.card N) :
    (∀ L : Subgroup (G ⧸ N), L.Normal → L = ⊥ ∨ L = ⊤) ∧
    (∀ a b : G ⧸ N, a * b = b * a) ∧
    (∀ H : Subgroup (G ⧸ N), H = ⊥ ∨ H = ⊤) ∧ N.index = p := by
  have hsimple : ∀ L : Subgroup (G ⧸ N), L.Normal → L = ⊥ ∨ L = ⊤ := by
    intro L hL
    by_cases htop : L = ⊤
    · exact Or.inr htop
    left
    set K := L.comap (QuotientGroup.mk' N) with hK
    have hKn : K.Normal := hL.comap _
    have hNK : N ≤ K := by
      intro x hx
      show (QuotientGroup.mk' N) x ∈ L
      have : (QuotientGroup.mk' N) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [this]; exact one_mem _
    have hKt : K ≠ ⊤ := by
      intro h
      apply htop
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      have : x ∈ K := h ▸ Subgroup.mem_top x
      exact this
    have e : N = K := Subgroup.eq_of_le_of_card_ge hNK (hmax K hKn hKt)
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    have : x ∈ K := hy
    rw [← e] at this
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr this)
  have hnt : Nontrivial (G ⧸ N) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
      by_contra h
      push Not at h
      exact hN (by rw [eq_top_iff]; exact fun x _ => h x)
    exact ⟨⟨(x : G ⧸ N), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  have hQ : IsPGroup p (G ⧸ N) := hG.to_quotient N
  have hZ : Nontrivial (Subgroup.center (G ⧸ N)) := hQ.center_nontrivial
  have hZt : Subgroup.center (G ⧸ N) = ⊤ :=
    (hsimple _ inferInstance).resolve_left
      ((Subgroup.nontrivial_iff_ne_bot _).mp hZ)
  have hab : ∀ a b : G ⧸ N, a * b = b * a := by
    intro a b
    have : b ∈ Subgroup.center (G ⧸ N) := hZt ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp this a
  have hall : ∀ H : Subgroup (G ⧸ N), H = ⊥ ∨ H = ⊤ := by
    intro H
    refine hsimple H ⟨fun h hh g => ?_⟩
    rw [hab g h, mul_inv_cancel_right]; exact hh
  refine ⟨hsimple, hab, hall, ?_⟩
  have : IsSimpleGroup (G ⧸ N) := ⟨fun H _ => hall H⟩
  let _ : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := hab }
  have hpr : (Nat.card (G ⧸ N)).Prime := IsSimpleGroup.prime_card
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
  rw [hn] at hpr
  have h1 : n = 1 := Nat.Prime.eq_one_of_pow hpr
  rw [Subgroup.index_eq_card, hn, h1, pow_one]

/-- x.tech.choose-an-extremal-object.08.solution -/
theorem ordered_proof.{u} :
    (∀ (p : ℕ), p.Prime → ∀ (G : Type u) [Group G] [Finite G] [Nontrivial G], IsPGroup p G →
      (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧
        ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card K ≤ Nat.card N) ∧
      (∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
        (∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card K ≤ Nat.card N) →
        (∀ L : Subgroup (G ⧸ N), L.Normal → L = ⊥ ∨ L = ⊤) ∧
        (∀ a b : G ⧸ N, a * b = b * a) ∧
        (∀ H : Subgroup (G ⧸ N), H = ⊥ ∨ H = ⊤) ∧ N.index = p ∧
        (∀ K : Subgroup G, K.Normal → K ≠ ⊤ → N.index ≤ K.index)) ∧
      (∃ N : Subgroup G, N.Normal ∧ N.index = p)) ∧
    (IsPGroup 2 (DihedralGroup 4) ∧
      ¬ (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).Normal ∧
      (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ =
        DihedralGroup.r 2 * DihedralGroup.sr 0) := by
  constructor
  · intro p hp G _ _ _ hG
    have : Fact p.Prime := ⟨hp⟩
    have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧
        ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card K ≤ Nat.card N := by
      have hne : {K : Subgroup G | K.Normal ∧ K ≠ ⊤}.Nonempty :=
        ⟨⊥, inferInstance, bot_ne_top⟩
      obtain ⟨N, hN, hm⟩ := Set.exists_max_image _ (fun Q : Subgroup G => Nat.card Q)
        (Set.toFinite _) hne
      exact ⟨N, hN.1, hN.2, fun K h1 h2 => hm K ⟨h1, h2⟩⟩
    refine ⟨hex, ?_, ?_⟩
    · intro N _ hN hm
      obtain ⟨h1, h2, h3, h4⟩ := quotient_facts p G hG N hN hm
      refine ⟨h1, h2, h3, h4, fun K hK hKt => ?_⟩
      have a := Subgroup.card_mul_index N
      have b := Subgroup.card_mul_index K
      have c := hm K hK hKt
      have : 0 < Nat.card K := Nat.card_pos
      refine Nat.le_of_mul_le_mul_left ?_ this
      rw [b, ← a]
      exact Nat.mul_le_mul_right _ c
    · obtain ⟨N, hn, hN, hm⟩ := hex
      exact ⟨N, hn, (quotient_facts p G hG N hN hm).2.2.2⟩
  · have hrel : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 *
        (DihedralGroup.r 1)⁻¹ = DihedralGroup.r 2 * DihedralGroup.sr 0 := by decide
    refine ⟨IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num), ?_, hrel⟩
    intro h
    have := h.conj_mem _ (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
    obtain ⟨k, hk⟩ := this
    have h2 : (DihedralGroup.sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1 := by
      have : (DihedralGroup.sr 0 : DihedralGroup 4) ^ 2 = 1 := by decide
      exact_mod_cast this
    have e : (DihedralGroup.sr 0 : DihedralGroup 4) ^ k = DihedralGroup.sr 0 ^ (k % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
      rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    simp only [e] at hk
    rcases this with h' | h' <;> rw [h'] at hk
    · rw [zpow_zero] at hk
      revert hk; decide
    · rw [zpow_one] at hk
      revert hk; decide

end Arche.Lessons.Sol.L8.B56
