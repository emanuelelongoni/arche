import Mathlib

/-!
Certificates for solutions in the foundations cluster: the subgroup lattice sheet and the
sheet on subgroups of cyclic groups.
-/

namespace Arche.Lessons.Sol.L1.B27

universe u

/-! ### Shared lemmas -/

theorem rat_no_coatom (M : AddSubgroup ℚ) : ¬ IsCoatom M := by
  intro hM
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra h
    push Not at h
    exact hM.1 (eq_top_iff.2 fun y _ => h y)
  have htop : M ⊔ AddSubgroup.zmultiples x = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hx (by
      rw [h]; exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)))
  have key : ∀ y : ℚ, ∃ m ∈ M, ∃ k : ℤ, m + (k : ℚ) * x = y := by
    intro y
    have : y ∈ M ⊔ AddSubgroup.zmultiples x := htop ▸ AddSubgroup.mem_top y
    obtain ⟨m, hm, z, hz, h⟩ := AddSubgroup.mem_sup.1 this
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨m, hm, k, by rw [← zsmul_eq_mul]; exact h⟩
  obtain ⟨m, hm, k, h⟩ := key (x / 2)
  have hj : ((1 - 2 * k : ℤ) : ℚ) * x ∈ M := by
    have e : ((1 - 2 * k : ℤ) : ℚ) * x = m + m := by push_cast; linear_combination (-2 : ℚ) * h
    rw [e]; exact M.add_mem hm hm
  have hj0 : ((1 - 2 * k : ℤ) : ℚ) ≠ 0 := by
    have : (1 - 2 * k : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨m', hm', l, h'⟩ := key (x / ((1 - 2 * k : ℤ) : ℚ))
  apply hx
  have e : x = (1 - 2 * k : ℤ) • m' + l • (((1 - 2 * k : ℤ) : ℚ) * x) := by
    rw [eq_div_iff hj0] at h'
    rw [zsmul_eq_mul, zsmul_eq_mul]; linear_combination -h'
  rw [e]
  exact M.add_mem (M.zsmul_mem hm' _) (M.zsmul_mem hj _)

theorem coatom_of_cosets {G : Type*} [Group G] (H : Subgroup G) (h1 : ∃ a, a ∉ H)
    (h2 : ∀ a, a ∉ H → ∀ b, b ∉ H → a * b ∈ H ∨ a⁻¹ * b ∈ H) : IsCoatom H := by
  refine ⟨fun h => ?_, fun K hK => ?_⟩
  · obtain ⟨a, ha⟩ := h1
    exact ha (h ▸ Subgroup.mem_top a)
  · obtain ⟨a, haK, haH⟩ := SetLike.exists_of_lt hK
    refine eq_top_iff.2 fun b _ => ?_
    by_cases hb : b ∈ H
    · exact hK.le hb
    rcases h2 a haH b hb with h | h
    · have := K.mul_mem (K.inv_mem haK) (hK.le h)
      simpa using this
    · have := K.mul_mem haK (hK.le h)
      simpa using this

theorem mem_coatom_of_central_square {G : Type*} [Group G] (z a : G) (hz : ∀ g, g * z = z * g)
    (hz2 : z * z = 1) (ha : a * a = z) (M : Subgroup G) (hM : IsCoatom M) : z ∈ M := by
  by_contra hzM
  have hsup : M ⊔ Subgroup.zpowers z = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hzM (by
      rw [h]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)))
  have : (Subgroup.zpowers z).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    have : Commute g (z ^ k) := Commute.zpow_right (hz g) k
    rw [this.eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) k
  have hsq : ∀ g : G, g * g ∈ M := by
    intro g
    have : g ∈ M ⊔ Subgroup.zpowers z := hsup ▸ Subgroup.mem_top g
    obtain ⟨m, hm, w, hw, h⟩ := Subgroup.mem_sup_of_normal_right.1 this
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
    have hc : Commute m (z ^ k) := Commute.zpow_right (hz m) k
    have hzz : z ^ k * z ^ k = 1 := by
      rw [← (Commute.refl z).mul_zpow, hz2, one_zpow]
    have : g * g = m * m := by
      rw [← h]
      calc m * z ^ k * (m * z ^ k) = m * (z ^ k * m) * z ^ k := by group
        _ = m * (m * z ^ k) * z ^ k := by rw [hc.eq]
        _ = m * m * (z ^ k * z ^ k) := by group
        _ = m * m := by rw [hzz, mul_one]
    rw [this]; exact M.mul_mem hm hm
  exact hzM (ha ▸ hsq a)

theorem cyclic_subgroup_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G, Nat.card L = Nat.card H →
      (L : Set G) = {x : G | x ^ Nat.card H = 1} := by
    intro L hL
    have hsub : (L : Set G) ⊆ {x : G | x ^ Nat.card H = 1} := by
      intro x hx
      have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
      rw [hL] at this
      exact congrArg Subtype.val this
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    have h1 := IsCyclic.card_pow_eq_one_le (α := G) (n := Nat.card H) Nat.card_pos
    have h2 : (L : Set G).ncard = Nat.card H := by
      rw [← Nat.card_coe_set_eq]; exact hL
    rw [h2, Set.ncard_eq_toFinset_card']
    convert h1 using 2
    ext x; simp
  exact SetLike.coe_injective ((key H rfl).trans (key K h.symm).symm)

theorem card_zpowers_pow_div {G : Type*} [Group G] [Finite G] (g : G)
    (hg : orderOf g = Nat.card G) (d : ℕ) (hd : d ∣ Nat.card G) :
    Nat.card (Subgroup.zpowers (g ^ (Nat.card G / d))) = d := by
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h0 : Nat.card G / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd)
    (Nat.pos_of_dvd_of_pos hd Nat.card_pos)).ne'
  rw [Nat.card_zpowers, orderOf_pow_of_dvd h0 (by rw [hg]; exact Nat.div_dvd_of_dvd hd), hg,
    Nat.div_div_self hd hn]

theorem cyclic_count (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  let f : Subgroup G → (Nat.card G).divisors := fun H =>
    ⟨Nat.card H, Nat.mem_divisors.2 ⟨H.card_subgroup_dvd_card, hn⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro H K h
      exact cyclic_subgroup_eq H K (congrArg Subtype.val h)
    · rintro ⟨d, hd⟩
      exact ⟨Subgroup.zpowers (g ^ (Nat.card G / d)),
        Subtype.ext (card_zpowers_pow_div g hg d (Nat.mem_divisors.1 hd).1)⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The subgroups other than the two extreme ones. -/
def middle (G : Type*) [Group G] : Set (Subgroup G) := {H | H ≠ ⊥ ∧ H ≠ ⊤}

theorem middle_pq {G ι : Type*} [Group G] [Finite G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hG : Nat.card G = p * q) (f : ι → G) (h1 : ∀ i, f i ≠ 1)
    (h2 : ∀ i, f i ^ p = 1 ∨ f i ^ q = 1)
    (hinj : ∀ i j, f j ∈ Subgroup.zpowers (f i) → i = j)
    (hcov : ∀ g : G, g ≠ 1 → g ^ p = 1 ∨ g ^ q = 1 → ∃ i, g ∈ Subgroup.zpowers (f i)) :
    (middle G).ncard = Nat.card ι ∧ IsAntichain (· ≤ ·) (middle G) := by
  have hpr : ∀ H ∈ middle G, (Nat.card H).Prime ∧ (Nat.card H = p ∨ Nat.card H = q) := by
    intro H hH
    have hd : Nat.card H ∣ p * q := hG ▸ H.card_subgroup_dvd_card
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.dvd_mul).1 hd
    have n1 : Nat.card H ≠ 1 := fun h => hH.1 (H.eq_bot_of_card_eq h)
    have n2 : Nat.card H ≠ p * q := fun h => hH.2 (H.eq_top_of_card_eq (h.trans hG.symm))
    rcases (Nat.dvd_prime hp).1 ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
    · simp at hab; exact absurd hab.symm n1
    · rw [one_mul] at hab; rw [← hab]; exact ⟨hq, Or.inr rfl⟩
    · rw [mul_one] at hab; rw [← hab]; exact ⟨hp, Or.inl rfl⟩
    · exact absurd hab.symm n2
  have anti : IsAntichain (· ≤ ·) (middle G) := by
    intro H hH K hK hne hle
    have hd := Subgroup.card_dvd_of_le hle
    have := (Nat.prime_dvd_prime_iff_eq (hpr H hH).1 (hpr K hK).1).1 hd
    exact hne (Subgroup.eq_of_le_of_card_ge hle this.ge)
  have hmem : ∀ i, Subgroup.zpowers (f i) ∈ middle G := by
    intro i
    refine ⟨fun h => h1 i (Subgroup.zpowers_eq_bot.1 h), fun h => ?_⟩
    have hc : Nat.card (Subgroup.zpowers (f i)) = p * q := by
      rw [h, Subgroup.card_top, hG]
    rw [Nat.card_zpowers] at hc
    have : orderOf (f i) = p ∨ orderOf (f i) = q := by
      rcases h2 i with h | h
      · have := Fact.mk hp; exact Or.inl (orderOf_eq_prime h (h1 i))
      · have := Fact.mk hq; exact Or.inr (orderOf_eq_prime h (h1 i))
    rcases this with h | h <;> rw [h] at hc
    · exact hq.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one]; exact hc)).symm
    · exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_right hq.pos (by rw [one_mul]; exact hc)).symm
  have hrange : middle G = Set.range (fun i => Subgroup.zpowers (f i)) := by
    ext H
    constructor
    · intro hH
      obtain ⟨g, hgH, hg1⟩ := H.bot_or_exists_ne_one.resolve_left hH.1
      have hg : g ^ Nat.card H = 1 := by
        have := pow_card_eq_one' (G := H) (x := ⟨g, hgH⟩)
        exact congrArg Subtype.val this
      have hg' : g ^ p = 1 ∨ g ^ q = 1 := by
        rcases (hpr H hH).2 with h | h <;> rw [h] at hg
        · exact Or.inl hg
        · exact Or.inr hg
      obtain ⟨i, hi⟩ := hcov g hg1 hg'
      have le1 : Subgroup.zpowers g ≤ H := Subgroup.zpowers_le.2 hgH
      have le2 : Subgroup.zpowers g ≤ Subgroup.zpowers (f i) := Subgroup.zpowers_le.2 hi
      have hz : Subgroup.zpowers g ∈ middle G := by
        refine ⟨fun h => hg1 (Subgroup.zpowers_eq_bot.1 h), fun h => hH.2 ?_⟩
        exact eq_top_iff.2 (h ▸ le1)
      have e1 := anti.eq hz hH le1
      have e2 := anti.eq hz (hmem i) le2
      exact ⟨i, e2.symm.trans e1⟩
    · rintro ⟨i, rfl⟩; exact hmem i
  refine ⟨?_, anti⟩
  rw [hrange, Set.ncard_range_of_injective]
  intro i j h
  dsimp only at h
  exact hinj i j (h ▸ Subgroup.mem_zpowers (f j))

/-! ### Subgroup lattice 10 -/

/-- The members `Q_n` of the chain. -/
def Qn (n : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples (1 / (n.factorial : ℚ))

/-- x.grp.foundations.subgroup-lattice.10.solution -/
theorem lattice_10 :
    (Monotone Qn ∧ (∀ n, Qn n ≠ ⊤) ∧ (∀ x : ℚ, ∃ n, x ∈ Qn n) ∧
      (∀ M : AddSubgroup ℚ, ¬ IsCoatom M)) ∧
    (∀ (G : Type u) [Group G],
      (∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C →
        ∃ U : Subgroup G, (U : Set G) = ⋃ H ∈ C, (H : Set G)) ∧
      (Nontrivial G →
        (∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C → (∀ H ∈ C, H ≠ ⊤) →
          sSup C ≠ ⊤) → ∃ M : Subgroup G, IsCoatom M) ∧
      (Group.FG G → ∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C →
          (∀ H ∈ C, H ≠ ⊤) → sSup C ≠ ⊤)) := by
  have hf : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by
    exact_mod_cast n.factorial_ne_zero
  refine ⟨⟨?_, ?_, ?_, rat_no_coatom⟩, ?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    apply AddSubgroup.zmultiples_le_of_mem
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨((n + 1 : ℕ) : ℤ), ?_⟩
    rw [zsmul_eq_mul, Nat.factorial_succ]
    have := hf n
    push_cast
    field_simp
  · intro n h
    have : (1 / ((n + 1).factorial : ℚ)) ∈ Qn n := h ▸ AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    rw [zsmul_eq_mul, Nat.factorial_succ] at hk
    have := hf n
    push_cast at hk
    field_simp at hk
    have h2 : k * ((n : ℤ) + 1) = 1 := by exact_mod_cast hk
    have h3 := Int.eq_one_of_mul_eq_one_left (by positivity) h2
    have hn : n = 0 := by omega
    subst hn
    have h4 : (1 / ((0 + 1).factorial : ℚ)) ∈ Qn 0 := h ▸ AddSubgroup.mem_top _
    have h5 : (1 / 2 : ℚ) ∈ Qn 0 := h ▸ AddSubgroup.mem_top _
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 h5
    simp at hj
    have : (2 : ℤ) * j = 1 := by
      have : (2 : ℚ) * j = 1 := by rw [hj]; norm_num
      exact_mod_cast this
    omega
  · intro x
    refine ⟨x.den, AddSubgroup.mem_zmultiples_iff.2
      ⟨x.num * ((x.den - 1).factorial : ℤ), ?_⟩⟩
    have hd : x.den.factorial = x.den * (x.den - 1).factorial :=
      (Nat.mul_factorial_pred x.den_nz).symm
    rw [zsmul_eq_mul, hd]
    have h1 := hf (x.den - 1)
    have h2 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    conv_rhs => rw [← Rat.num_div_den x]
    push_cast
    field_simp
  · intro G _
    have union : ∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C →
        ((sSup C : Subgroup G) : Set G) = ⋃ H ∈ C, (H : Set G) := by
      intro C hC hch
      ext x
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
      exact Subgroup.mem_sSup_of_directedOn hC hch.directedOn
    refine ⟨fun C hC hch => ⟨sSup C, union C hC hch⟩, ?_, ?_⟩
    · intro _ h4
      have hbot : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
      obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {H : Subgroup G | H ≠ ⊤}
        (fun c hc hch y hy => ⟨sSup c, h4 c ⟨y, hy⟩ hch (fun H hH => hc hH),
          fun z hz => le_sSup hz⟩) ⊥ hbot
      refine ⟨M, hM.prop, fun K hK => ?_⟩
      by_contra hKt
      exact hK.not_ge (hM.le_of_ge hKt hK.le)
    · intro hfg C hC hch hprop htop
      obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hfg
      have : ∀ T : Finset G, ∃ H ∈ C, ∀ x ∈ T, x ∈ H := by
        classical
        intro T
        induction T using Finset.induction with
        | empty => obtain ⟨H, hH⟩ := hC; exact ⟨H, hH, by simp⟩
        | insert a T _ ih =>
          obtain ⟨H, hH, hT⟩ := ih
          have ha : a ∈ sSup C := htop ▸ Subgroup.mem_top a
          obtain ⟨K, hK, haK⟩ := (Subgroup.mem_sSup_of_directedOn hC hch.directedOn).1 ha
          obtain ⟨L, hL, hHL, hKL⟩ := hch.directedOn H hH K hK
          refine ⟨L, hL, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hKL haK
          · exact hHL (hT x hx)
      obtain ⟨H, hH, hSH'⟩ := this hSf.toFinset
      have hSH : S ⊆ H := fun x hx => hSH' x (hSf.mem_toFinset.2 hx)
      apply hprop H hH
      rw [eq_top_iff, ← hS, Subgroup.closure_le]
      exact hSH

/-! ### Subgroup lattice 11 -/

/-- The set `{1, -1}` of the quaternion group, and the other centres used below. -/
theorem sInf_coatoms_eq {G : Type*} [Group G] (z a : G) (hz : ∀ g, g * z = z * g)
    (hz2 : z * z = 1) (ha : a * a = z) (H K : Subgroup G) (hH : IsCoatom H) (hK : IsCoatom K)
    (h : ∀ x, x ∈ H → x ∈ K → x = 1 ∨ x = z) :
    sInf {M : Subgroup G | IsCoatom M} = Subgroup.zpowers z := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_sInf] at hx
    rcases h x (hx H hH) (hx K hK) with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · exact le_sInf fun M hM =>
      Subgroup.zpowers_le.2 (mem_coatom_of_central_square z a hz hz2 ha M hM)

/-- The subgroup of a finite group given by a finite set closed under products. -/
def ofFinset {G : Type*} [Group G] [Finite G] [DecidableEq G] (s : Finset G) (h1 : (1 : G) ∈ s)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) : Subgroup G :=
  subgroupOfIdempotent (s : Set G) ⟨1, h1⟩ (by
    apply Set.Subset.antisymm
    · rintro x ⟨a, ha, b, hb, rfl⟩
      exact hm a ha b hb
    · intro x hx
      exact ⟨1, h1, x, hx, one_mul x⟩)

theorem mem_ofFinset {G : Type*} [Group G] [Finite G] [DecidableEq G] (s : Finset G)
    (h1 : (1 : G) ∈ s) (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (x : G) :
    x ∈ ofFinset s h1 hm ↔ x ∈ s := Iff.rfl

theorem coatom_ofFinset {G : Type*} [Group G] [Finite G] [DecidableEq G] (s : Finset G)
    (h1 : (1 : G) ∈ s) (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (ha : ∃ a, a ∉ s)
    (h2 : ∀ a, a ∉ s → ∀ b, b ∉ s → a * b ∈ s ∨ a⁻¹ * b ∈ s) :
    IsCoatom (ofFinset s h1 hm) :=
  coatom_of_cosets _ ha h2

/-- x.grp.foundations.subgroup-lattice.11.solution -/
theorem lattice_11 :
    sInf {M : AddSubgroup ℤ | IsCoatom M} = ⊥ ∧
    sInf {M : Subgroup (Multiplicative (ZMod 12)) | IsCoatom M} =
      Subgroup.zpowers (Multiplicative.ofAdd (6 : ZMod 12)) ∧
    sInf {M : Subgroup (DihedralGroup 4) | IsCoatom M} =
      Subgroup.zpowers (DihedralGroup.r 2) ∧
    sInf {M : Subgroup (QuaternionGroup 2) | IsCoatom M} =
      Subgroup.zpowers (QuaternionGroup.a 2) ∧
    sInf {M : AddSubgroup ℚ | IsCoatom M} = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro n hn
    rw [AddSubgroup.mem_sInf] at hn
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hco : IsCoatom (AddSubgroup.zmultiples (p : ℤ)) := by
      refine ⟨fun h => ?_, fun K hK => ?_⟩
      · have : (1 : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := h ▸ AddSubgroup.mem_top _
        have := Int.le_of_dvd one_pos (Int.mem_zmultiples_iff.1 this)
        have := hp.two_le
        omega
      · obtain ⟨a, haK, hap⟩ := SetLike.exists_of_lt hK
        have hcop : IsCoprime (p : ℤ) a :=
          (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2
            (fun h => hap (Int.mem_zmultiples_iff.2 h))
        obtain ⟨u, v, huv⟩ := hcop
        have h1 : (1 : ℤ) ∈ K := by
          rw [← huv, ← smul_eq_mul u, ← smul_eq_mul v]
          exact K.add_mem (K.zsmul_mem (hK.le (AddSubgroup.mem_zmultiples _)) _)
            (K.zsmul_mem haK _)
        refine eq_top_iff.2 fun y _ => ?_
        simpa using K.zsmul_mem h1 y
    have := Int.mem_zmultiples_iff.1 (hn _ hco)
    have h0 : n.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natAbs_dvd_natAbs.2 this |>.trans
      (by simp)) (by omega)
    simpa using Int.natAbs_eq_zero.1 h0
  · refine sInf_coatoms_eq (Multiplicative.ofAdd (6 : ZMod 12)) (Multiplicative.ofAdd (3 : ZMod 12))
      (fun g => mul_comm _ _) (by decide) (by decide)
      (ofFinset ((Finset.univ : Finset (ZMod 6)).image
        (fun k => Multiplicative.ofAdd ((2 * k.val : ℕ) : ZMod 12))) (by decide) (by decide))
      (ofFinset ((Finset.univ : Finset (ZMod 4)).image
        (fun k => Multiplicative.ofAdd ((3 * k.val : ℕ) : ZMod 12))) (by decide) (by decide))
      (coatom_ofFinset _ _ _ (by decide) (by decide))
      (coatom_ofFinset _ _ _ (by decide) (by decide)) ?_
    intro x
    simp only [mem_ofFinset]
    revert x; decide
  · refine sInf_coatoms_eq (DihedralGroup.r 2) (DihedralGroup.r 1)
      (by decide) (by decide) (by decide)
      (ofFinset {.r 0, .r 1, .r 2, .r 3} (by decide) (by decide))
      (ofFinset {.r 0, .r 2, .sr 0, .sr 2} (by decide) (by decide))
      (coatom_ofFinset _ _ _ (by decide) (by decide))
      (coatom_ofFinset _ _ _ (by decide) (by decide)) ?_
    intro x
    simp only [mem_ofFinset]
    revert x; decide
  · refine sInf_coatoms_eq (QuaternionGroup.a 2) (QuaternionGroup.a 1)
      (by decide) (by decide) (by decide)
      (ofFinset {.a 0, .a 1, .a 2, .a 3} (by decide) (by decide))
      (ofFinset {.a 0, .a 2, .xa 0, .xa 2} (by decide) (by decide))
      (coatom_ofFinset _ _ _ (by decide) (by decide))
      (coatom_ofFinset _ _ _ (by decide) (by decide)) ?_
    intro x
    simp only [mem_ofFinset]
    revert x; decide
  · rw [eq_top_iff]
    exact le_sInf fun M hM => absurd hM (rat_no_coatom M)

/-! ### Subgroup lattice 12 -/

/-- x.grp.foundations.subgroup-lattice.12.solution -/
theorem lattice_12 (p : ℕ) [hp : Fact p.Prime] :
    {H : AddSubgroup (ZMod p × ZMod p) | Nat.card H = p}.ncard = p + 1 ∧
    (∀ H : AddSubgroup (ZMod p × ZMod p), H = ⊥ ∨ Nat.card H = p ∨ H = ⊤) ∧
    (∀ H K : AddSubgroup (ZMod p × ZMod p), Nat.card H = p → Nat.card K = p → H ≤ K → H = K) := by
  have hpp := hp.out
  have hcard : Nat.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Nat.card_prod, Nat.card_zmod, sq]
  have heq : ∀ H K : AddSubgroup (ZMod p × ZMod p), Nat.card H = p → Nat.card K = p →
      H ≤ K → H = K := fun H K hH hK h =>
    AddSubgroup.eq_of_le_of_card_ge h (by rw [hH, hK])
  have hz : ∀ v : ZMod p × ZMod p, v ≠ 0 → Nat.card (AddSubgroup.zmultiples v) = p := by
    intro v hv
    rw [Nat.card_zmultiples]
    refine addOrderOf_eq_prime ?_ hv
    ext <;> simp
  let L : Option (ZMod p) → AddSubgroup (ZMod p × ZMod p) := fun o =>
    AddSubgroup.zmultiples (Option.elim o ((0 : ZMod p), (1 : ZMod p)) (fun t => (1, t)))
  have hL : ∀ o, Nat.card (L o) = p := by
    intro o
    apply hz
    cases o <;> simp [Prod.ext_iff]
  have hinj : Function.Injective L := by
    intro a b h
    have hm : a.elim ((0 : ZMod p), (1 : ZMod p)) (fun t => (1, t)) ∈ L b :=
      h ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
    cases a <;> cases b <;> simp [Prod.ext_iff] at hk ⊢
    · rw [hk.1] at hk; simp at hk
    · rw [hk.1, one_mul] at hk; exact hk.2.symm
  have hrange : {H : AddSubgroup (ZMod p × ZMod p) | Nat.card H = p} = Set.range L := by
    ext H
    constructor
    · intro hH
      change Nat.card H = p at hH
      have hne : H ≠ ⊥ := by
        rintro rfl
        rw [AddSubgroup.card_bot] at hH
        exact hpp.one_lt.ne hH
      obtain ⟨v, hv, hv0⟩ := H.bot_or_exists_ne_zero.resolve_left hne
      have key : ∀ o : Option (ZMod p),
          (∃ c : ZMod p, c • v = Option.elim o ((0 : ZMod p), (1 : ZMod p)) (fun t => (1, t)))
          → H ∈ Set.range L := by
        rintro o ⟨c, hc⟩
        refine ⟨o, heq _ _ (hL o) hH (AddSubgroup.zmultiples_le_of_mem ?_)⟩
        rw [← hc]
        have : c • v = c.val • v := by
          ext <;> simp [nsmul_eq_mul]
        rw [this]
        exact H.nsmul_mem hv _
      by_cases h1 : v.1 = 0
      · have h2 : v.2 ≠ 0 := fun h2 => hv0 (Prod.ext h1 h2)
        exact key none ⟨v.2⁻¹, Prod.ext (by simp [h1]) (by simp [h2])⟩
      · exact key (some (v.1⁻¹ * v.2)) ⟨v.1⁻¹, Prod.ext (by simp [h1]) (by simp)⟩
    · rintro ⟨o, rfl⟩; exact hL o
  refine ⟨?_, fun H => ?_, heq⟩
  · rw [hrange, Set.ncard_range_of_injective hinj, Finite.card_option, Nat.card_zmod]
  · have hd : Nat.card H ∣ p ^ 2 := hcard ▸ H.card_addSubgroup_dvd_card
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hpp).1 hd
    interval_cases k
    · exact Or.inl (H.eq_bot_of_card_eq (by simpa using h))
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (H.eq_top_of_card_eq (h.trans hcard.symm)))

/-! ### Subgroup lattice 14 -/

open Pointwise in
theorem dedekind_law {G : Type*} [Group G] (H K L : Subgroup G) (hHL : H ≤ L) :
    (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ∩ (L : Set G) := by
  ext x
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨⟨h, hh, k, hk.1, rfl⟩, L.mul_mem (hHL hh) hk.2⟩
  · rintro ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
    refine ⟨h, hh, k, ⟨hk, ?_⟩, rfl⟩
    have := L.mul_mem (L.inv_mem (hHL hh)) hx
    simpa using this

open Pointwise in
/-- x.grp.foundations.subgroup-lattice.14.solution -/
theorem lattice_14 :
    (∀ (G : Type u) [Group G] (H K L : Subgroup G), H ≤ L → H ⊔ (K ⊓ L) ≤ (H ⊔ K) ⊓ L) ∧
    (∃ H K L : Subgroup (DihedralGroup 4), H ≤ L ∧ H ⊔ (K ⊓ L) < (H ⊔ K) ⊓ L ∧
      H < L ∧ K ⊓ L = ⊥ ∧ K ⊓ H = ⊥ ∧ H ⊔ K = ⊤ ∧ L ⊔ K = ⊤ ∧
      H = Subgroup.zpowers (.sr 0) ∧ K = Subgroup.zpowers (.sr 3) ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∩ L = H ∧
      (L : Set (DihedralGroup 4)) = {1, .r 2, .sr 0, .sr 2} ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = {1, .sr 3, .sr 0, .r 3} ∧
      (H ⊔ K) ⊓ L = L ∧ Nat.card (H ⊔ K : Subgroup (DihedralGroup 4)) = 8) ∧
    (∀ (G : Type u) [Group G] (H K L : Subgroup G), H ≤ L →
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ∩ (L : Set G)) ∧
    (∀ (G : Type u) [CommGroup G] (H K L : Subgroup G), H ≤ L →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) := by
  refine ⟨fun G _ H K L h => le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right),
    ?_, fun G _ H K L h => dedekind_law H K L h,
    fun G _ H K L h => (sup_inf_assoc_of_le K h).symm⟩
  have two : ∀ (a : DihedralGroup 4), a * a = 1 → ∀ x, x ∈ Subgroup.zpowers a → x = 1 ∨ x = a := by
    intro a ha x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ha]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Or.inl (by rw [zpow_mul, h2, one_zpow])
    · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
  set H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.sr 0) with hH
  set K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.sr 3) with hK
  set L : Subgroup (DihedralGroup 4) :=
    ofFinset {.r 0, .r 2, .sr 0, .sr 2} (by decide) (by decide) with hL
  have memL : ∀ x, x ∈ L ↔ x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) :=
    fun x => Iff.rfl
  have hHL : H ≤ L := Subgroup.zpowers_le.2 ((memL _).2 (by decide))
  have hKL : K ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rcases two _ (by decide) x h1 with rfl | rfl
    · exact one_mem _
    · exact absurd ((memL _).1 h2) (by decide)
  have hsr2 : DihedralGroup.sr (2 : ZMod 4) ∉ H := by
    intro h
    rcases two _ (by decide) _ h with h | h <;> exact absurd h (by decide)
  have hlt : H < L := lt_of_le_of_ne hHL fun h => hsr2 (h ▸ (memL _).2 (by decide))
  have hKH : K ⊓ H = ⊥ := by
    rw [eq_bot_iff, ← hKL]
    exact inf_le_inf_left _ hHL
  have h0 : (.sr 0 : DihedralGroup 4) ∈ H ⊔ K := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have h3 : (.sr 3 : DihedralGroup 4) ∈ H ⊔ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have htop : H ⊔ K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hr : (.r 3 : DihedralGroup 4) ∈ H ⊔ K := by
      have e : (.r 3 : DihedralGroup 4) = .sr 0 * .sr 3 := by decide
      rw [e]; exact mul_mem h0 h3
    have key : ∀ x : DihedralGroup 4, ∃ k : Fin 4,
        x = (.r 3) ^ (k : ℕ) ∨ x = .sr 0 * (.r 3) ^ (k : ℕ) := by decide
    obtain ⟨k, rfl | rfl⟩ := key x
    · exact pow_mem hr _
    · exact mul_mem h0 (pow_mem hr _)
  have hLset : (L : Set (DihedralGroup 4)) = {1, .r 2, .sr 0, .sr 2} := by
    ext x
    rw [SetLike.mem_coe, memL]
    simp [← DihedralGroup.r_zero]
  have hprod : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))
      = {1, .sr 3, .sr 0, .r 3} := by
    ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      rcases two _ (by decide) h hh with rfl | rfl <;>
        rcases two _ (by decide) k hk with rfl | rfl <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
    · intro hx
      have a1 : (1 : DihedralGroup 4) ∈ H := one_mem _
      have b1 : (1 : DihedralGroup 4) ∈ K := one_mem _
      have a2 : (.sr 0 : DihedralGroup 4) ∈ H := Subgroup.mem_zpowers _
      have b2 : (.sr 3 : DihedralGroup 4) ∈ K := Subgroup.mem_zpowers _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨1, a1, 1, b1, mul_one _⟩
      · exact ⟨1, a1, _, b2, one_mul _⟩
      · exact ⟨_, a2, 1, b1, mul_one _⟩
      · exact ⟨_, a2, _, b2, show (.sr 0 * .sr 3 : DihedralGroup 4) = .r 3 by decide⟩
  have hcard : Nat.card (H ⊔ K : Subgroup (DihedralGroup 4)) = 8 := by
    rw [htop, Subgroup.card_top, DihedralGroup.nat_card]
  refine ⟨H, K, L, hHL, ?_, hlt, hKL, hKH, htop, ?_, rfl, rfl, ?_, hLset, hprod,
    by rw [htop, top_inf_eq], hcard⟩
  · rw [hKL, sup_bot_eq, htop, top_inf_eq]; exact hlt
  · exact eq_top_iff.2 (htop ▸ sup_le_sup_right hHL K)
  · rw [← dedekind_law H K L hHL, hKL]
    ext x
    simp

/-! ### Subgroup lattice 15 -/

theorem no_five_arith (a : Fin 5 → ℕ) (n : ℕ) (hpr : ∀ i, (a i).Prime)
    (hsum : n + 4 = ∑ i, a i) (hdvd : ∀ i, a i ∣ n) (hmul : ∀ i j, i ≠ j → a i * a j ≤ n)
    (hcau : ∀ r : ℕ, r.Prime → r ∣ n → ∃ i, a i = r) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ a ⟨0, Finset.mem_univ _⟩
  have hm' : ∀ i, a i ≤ a m := fun i => hm i (Finset.mem_univ _)
  set p := a m with hp
  have hpp : p.Prime := hpr m
  have h2 : ∀ i, 2 ≤ a i := fun i => (hpr i).two_le
  by_cases hc : ∃ j, j ≠ m ∧ a j = p
  · obtain ⟨j, hj, hjp⟩ := hc
    have h1 := hmul j m hj
    rw [hjp, ← hp] at h1
    have h5 : n + 4 ≤ 5 * p := by
      rw [hsum]
      calc ∑ i, a i ≤ ∑ _i : Fin 5, p := Finset.sum_le_sum fun i _ => hm' i
        _ = 5 * p := by simp
    have hp5 : p < 5 := by
      by_contra h
      have : 5 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hb : ∀ i, a i ≤ 3 := by
      intro i
      have h4 : p ≠ 4 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
      have := hm' i
      omega
    rw [Fin.sum_univ_five] at hsum
    have c3 := hcau 3 Nat.prime_three
    have c2 := hcau 2 Nat.prime_two
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
      show Fin.succ (0 : Fin 4) = 1 from rfl, show Fin.succ (Fin.succ (0 : Fin 3)) = 2 from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))) = 3 from rfl,
      show Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) = 4 from rfl] at c2 c3
    have d0 := hdvd 0
    have d1 := hdvd 1
    have d2 := hdvd 2
    have d3 := hdvd 3
    have d4 := hdvd 4
    have b0 := hb 0
    have b1 := hb 1
    have b2 := hb 2
    have b3 := hb 3
    have b4 := hb 4
    have l0 := h2 0
    have l1 := h2 1
    have l2 := h2 2
    have l3 := h2 3
    have l4 := h2 4
    generalize a 0 = x0, a 1 = x1, a 2 = x2, a 3 = x3, a 4 = x4 at *
    interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;>
      interval_cases x4 <;> omega
  · push Not at hc
    have hlt : ∀ j ∈ Finset.univ.erase m, a j < p := fun j hj =>
      lt_of_le_of_ne (hm' j) (hc j (Finset.mem_erase.1 hj).1)
    set s := ∑ j ∈ Finset.univ.erase m, (a j - 1) with hs
    have hcard : (Finset.univ.erase m).card = 4 := by simp
    have hsplit : ∑ j ∈ Finset.univ.erase m, a j = s + 4 := by
      rw [hs, ← hcard, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by have := h2 j; omega
    have hn : n = p + s := by
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ m)
      rw [hsplit, ← hp] at this
      omega
    have hs4 : 4 ≤ s := by
      calc 4 = ∑ _j ∈ Finset.univ.erase m, 1 := by simp
        _ ≤ s := Finset.sum_le_sum fun j _ => by have := h2 j; omega
    have hsu : s < 4 * p := by
      have h1 : s ≤ ∑ _j ∈ Finset.univ.erase m, (p - 2) :=
        Finset.sum_le_sum fun j hj => by have := hlt j hj; omega
      rw [Finset.sum_const, hcard, smul_eq_mul] at h1
      have := hpp.two_le
      omega
    have hps : p ∣ s := (Nat.dvd_add_right dvd_rfl).1 (hn ▸ hdvd m)
    obtain ⟨t, ht⟩ := hps
    have ht4 : t < 4 := by
      by_contra h
      have : p * 4 ≤ p * t := Nat.mul_le_mul_left p (by omega)
      omega
    have ht0 : t ≠ 0 := fun h => by rw [h, mul_zero] at ht; omega
    have hnt : n = (t + 1) * p := by rw [hn, ht]; ring
    have hq : ∀ j ∈ Finset.univ.erase m, a j ∣ t + 1 := by
      intro j hj
      have hcop : (a j).Coprime p :=
        (Nat.coprime_primes (hpr j) hpp).2 (hlt j hj).ne
      exact hcop.dvd_of_dvd_mul_right (hnt ▸ hdvd j)
    have hall : ∀ q : ℕ, (∀ j ∈ Finset.univ.erase m, a j = q) → s = 4 * (q - 1) := by
      intro q h
      rw [hs, Finset.sum_congr rfl (g := fun _ => q - 1) (fun j hj => by rw [h j hj]),
        Finset.sum_const, hcard, smul_eq_mul]
    have hp4 : p ≠ 4 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl
    · have := hall 2 fun j hj =>
        (Nat.prime_dvd_prime_iff_eq (hpr j) Nat.prime_two).1 (hq j hj)
      omega
    · have := hall 3 fun j hj =>
        (Nat.prime_dvd_prime_iff_eq (hpr j) Nat.prime_three).1 (hq j hj)
      omega
    · have := hall 2 fun j hj =>
        (Nat.prime_dvd_prime_iff_eq (hpr j) Nat.prime_two).1
          ((hpr j).dvd_of_dvd_pow (show a j ∣ 2 ^ 2 from hq j hj))
      omega

theorem no_five (G : Type u) [Group G] [Finite G] :
    ¬ ((middle G).ncard = 5 ∧ IsAntichain (· ≤ ·) (middle G)) := by
  rintro ⟨h5, anti⟩
  classical
  have := Fintype.ofFinite G
  have minimal : ∀ H ∈ middle G, ∀ K ≤ H, K ≠ ⊥ → K = H := by
    intro H hH K hK hK0
    have hKm : K ∈ middle G := ⟨hK0, fun h => hH.2 (eq_top_iff.2 (h ▸ hK))⟩
    exact anti.eq hKm hH hK
  have prime : ∀ H ∈ middle G, (Nat.card H).Prime := by
    intro H hH
    have h1 : Nat.card H ≠ 1 := fun h => hH.1 (H.eq_bot_of_card_eq h)
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h1
    have := Fact.mk hr
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) r hd
    have hx' : orderOf (x : G) = r := by rw [Subgroup.orderOf_coe, hx]
    have : Subgroup.zpowers (x : G) = H := by
      refine minimal H hH _ (Subgroup.zpowers_le.2 x.2) fun h => ?_
      rw [Subgroup.zpowers_eq_bot] at h
      rw [h, orderOf_one] at hx'
      exact hr.one_lt.ne hx'
    rw [← this, Nat.card_zpowers, hx']; exact hr
  have disj : ∀ H ∈ middle G, ∀ K ∈ middle G, H ≠ K → H ⊓ K = ⊥ := by
    intro H hH K hK hne
    by_contra h
    have h1 := minimal H hH _ inf_le_left h
    exact hne (anti.eq hH hK (h1 ▸ inf_le_right))
  have ncyc : ¬ IsCyclic G := by
    intro hc
    have : Finite (middle G) := Set.toFinite _ |>.to_subtype
    have hcard : Nat.card (middle G) = 5 := by rw [Nat.card_coe_set_eq, h5]
    have e := (Finite.equivFinOfCardEq hcard).symm
    have hinj : Function.Injective (fun i : Fin 5 => Nat.card (e i).1) := by
      intro i j h
      exact e.injective (Subtype.ext (cyclic_subgroup_eq _ _ h))
    set p := Nat.card (e 0).1 with hp
    set q := Nat.card (e 1).1 with hq
    set r := Nat.card (e 2).1 with hr
    have pp : p.Prime := prime _ (e 0).2
    have qp : q.Prime := prime _ (e 1).2
    have rp : r.Prime := prime _ (e 2).2
    have pq : p ≠ q := fun h => absurd (hinj (a₁ := 0) (a₂ := 1) h) (by decide)
    have pr : p ≠ r := fun h => absurd (hinj (a₁ := 0) (a₂ := 2) h) (by decide)
    have qr : q ≠ r := fun h => absurd (hinj (a₁ := 1) (a₂ := 2) h) (by decide)
    have dp : p ∣ Nat.card G := (e 0).1.card_subgroup_dvd_card
    have dq : q ∣ Nat.card G := (e 1).1.card_subgroup_dvd_card
    have dr : r ∣ Nat.card G := (e 2).1.card_subgroup_dvd_card
    have dpq : p * q ∣ Nat.card G :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes pp qp).2 pq) dp dq
    have dpqr : p * q * r ∣ Nat.card G :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left ((Nat.coprime_primes pp rp).2 pr)
        ((Nat.coprime_primes qp rp).2 qr)) dpq dr
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have hK := card_zpowers_pow_div g hg (p * q) dpq
    have hmid : Subgroup.zpowers (g ^ (Nat.card G / (p * q))) ∈ middle G := by
      constructor
      · intro h
        rw [h, Subgroup.card_bot] at hK
        have := Nat.mul_le_mul pp.two_le qp.two_le
        omega
      · intro h
        rw [h, Subgroup.card_top] at hK
        have h1 := Nat.le_of_dvd Nat.card_pos dpqr
        have h2 : p * q * 2 ≤ p * q * r := Nat.mul_le_mul_left _ rp.two_le
        have h3 : 0 < p * q := Nat.mul_pos pp.pos qp.pos
        omega
    have := prime _ hmid
    rw [hK] at this
    exact Nat.not_prime_mul pp.one_lt.ne' qp.one_lt.ne' this
  set S : Finset (Subgroup G) := (Set.toFinite (middle G)).toFinset with hS
  have memS : ∀ H, H ∈ S ↔ H ∈ middle G := fun H => by simp [hS]
  have hScard : Fintype.card S = 5 := by
    rw [Fintype.card_coe, hS, ← Set.ncard_eq_toFinset_card (middle G), h5]
  have cover : ∀ g : G, g ≠ 1 → ∃ H ∈ middle G, g ∈ H := by
    intro g hg
    refine ⟨Subgroup.zpowers g, ⟨fun h => hg (Subgroup.zpowers_eq_bot.1 h), fun h => ?_⟩,
      Subgroup.mem_zpowers g⟩
    exact ncyc ⟨g, fun x => show x ∈ Subgroup.zpowers g by rw [h]; trivial⟩
  set F : Subgroup G → Finset G := fun H => (Set.toFinite (H : Set G)).toFinset.erase 1 with hF
  have memF : ∀ H g, g ∈ F H ↔ g ≠ 1 ∧ g ∈ H := fun H g => by simp [hF]
  have hFcard : ∀ H : Subgroup G, (F H).card + 1 = Nat.card H := by
    intro H
    have h1 : (1 : G) ∈ (Set.toFinite (H : Set G)).toFinset := by simp
    rw [hF]
    simp only
    rw [Finset.card_erase_add_one h1, ← Set.ncard_eq_toFinset_card (H : Set G),
      ← Nat.card_coe_set_eq]
    rfl
  have hU : (Finset.univ : Finset G).erase 1 = S.biUnion F := by
    ext g
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, memF, memS]
    constructor
    · intro hg
      obtain ⟨H, hH, h⟩ := cover g hg
      exact ⟨H, hH, hg, h⟩
    · rintro ⟨_, _, hg, _⟩; exact hg
  have hdisj : (S : Set (Subgroup G)).PairwiseDisjoint F := by
    intro H hH K hK hne
    refine Finset.disjoint_left.2 fun g h1 h2 => ?_
    have : g ∈ H ⊓ K := ⟨((memF _ _).1 h1).2, ((memF _ _).1 h2).2⟩
    rw [disj H ((memS _).1 hH) K ((memS _).1 hK) hne, Subgroup.mem_bot] at this
    exact ((memF _ _).1 h1).1 this
  have hsum : Nat.card G + 4 = ∑ H : S, Nat.card (H.1 : Subgroup G) := by
    have h1 := Finset.card_biUnion hdisj
    rw [← hU] at h1
    have h2 : ((Finset.univ : Finset G).erase 1).card + 1 = Nat.card G := by
      rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ,
        Nat.card_eq_fintype_card]
    have h3 : ∑ H ∈ S, Nat.card H = (∑ H ∈ S, (F H).card) + 5 := by
      have h4 : S.card = 5 := by rw [← hScard, Fintype.card_coe]
      rw [← h4, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun H _ => (hFcard H).symm
    rw [Finset.sum_coe_sort S (fun H => Nat.card H), h3, ← h1]
    omega
  have e := (Fintype.equivFinOfCardEq hScard).symm
  refine no_five_arith (fun i => Nat.card (e i).1) (Nat.card G) (fun i => ?_) ?_
    (fun i => (e i).1.card_subgroup_dvd_card) (fun i j hij => ?_) (fun r hr hd => ?_)
  · exact prime _ ((memS _).1 (e i).2)
  · rw [hsum]; exact (e.sum_comp (fun H : S => Nat.card H.1)).symm
  · have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have hd := disj _ ((memS _).1 (e i).2) _ ((memS _).1 (e j).2) hne
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun x => (x.1 : G) * (x.2 : G)) ?_
    exact Subgroup.mul_injective_of_disjoint (disjoint_iff.2 hd)
  · have := Fact.mk hr
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) r hd
    have hg1 : g ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hg
      exact hr.one_lt.ne hg
    obtain ⟨H, hH, hgH⟩ := cover g hg1
    refine ⟨e.symm ⟨H, (memS _).2 hH⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    have h1 : r ∣ Nat.card H := hg ▸ Subgroup.orderOf_dvd_natCard H hgH
    exact ((Nat.prime_dvd_prime_iff_eq hr (prime H hH)).1 h1).symm

theorem middle_fin {G : Type*} [Group G] [Finite G] [DecidableEq G] (p q k : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hG : Nat.card G = p * q) (f : Fin k → G) (h1 : ∀ i, f i ≠ 1)
    (h2 : ∀ i, f i ^ p = 1 ∨ f i ^ q = 1)
    (hinj : ∀ i j, (∃ n : Fin (p * q), f i ^ (n : ℕ) = f j) → i = j)
    (hcov : ∀ g : G, g ≠ 1 → g ^ p = 1 ∨ g ^ q = 1 → ∃ i, ∃ n : Fin (p * q), f i ^ (n : ℕ) = g) :
    (middle G).ncard = k ∧ IsAntichain (· ≤ ·) (middle G) := by
  have mem : ∀ a b : G, a ∈ Subgroup.zpowers b ↔ ∃ n : Fin (p * q), b ^ (n : ℕ) = a := by
    intro a b
    constructor
    · intro h
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at h
      obtain ⟨n, hn⟩ := h
      refine ⟨⟨n % (p * q), Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)⟩, ?_⟩
      show b ^ (n % (p * q)) = a
      rw [← hG, pow_mod_natCard, hn]
    · rintro ⟨n, rfl⟩
      exact pow_mem (Subgroup.mem_zpowers b) _
  have := middle_pq p q hp hq hG f h1 h2 (fun i j h => hinj i j ((mem _ _).1 h))
    (fun g hg h => by
      obtain ⟨i, n, hn⟩ := hcov g hg h
      exact ⟨i, (mem _ _).2 ⟨n, hn⟩⟩)
  rwa [Nat.card_fin] at this

/-- x.grp.foundations.subgroup-lattice.15.solution -/
theorem lattice_15 :
    (∀ (p : ℕ), p.Prime → ∀ (G : Type u) [Group G] [IsCyclic G], Nat.card G = p ^ 2 →
      (middle G).ncard = 1 ∧ IsAntichain (· ≤ ·) (middle G)) ∧
    ((middle (Multiplicative (ZMod 6))).ncard = 2 ∧
      IsAntichain (· ≤ ·) (middle (Multiplicative (ZMod 6)))) ∧
    ((middle (Multiplicative (ZMod 2 × ZMod 2))).ncard = 3 ∧
      IsAntichain (· ≤ ·) (middle (Multiplicative (ZMod 2 × ZMod 2)))) ∧
    ((middle (Equiv.Perm (Fin 3))).ncard = 4 ∧
      IsAntichain (· ≤ ·) (middle (Equiv.Perm (Fin 3))) ∧ Nat.card (Equiv.Perm (Fin 3)) = 6) ∧
    ((middle (Multiplicative (ZMod 3 × ZMod 3))).ncard = 4 ∧
      IsAntichain (· ≤ ·) (middle (Multiplicative (ZMod 3 × ZMod 3))) ∧
      Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9) ∧
    (∀ (G : Type u) [Group G] [Finite G],
      ¬ ((middle G).ncard = 5 ∧ IsAntichain (· ≤ ·) (middle G))) ∧
    ((middle (Multiplicative (ZMod 5 × ZMod 5))).ncard = 6 ∧
      IsAntichain (· ≤ ·) (middle (Multiplicative (ZMod 5 × ZMod 5))) ∧
      Nat.card (Multiplicative (ZMod 5 × ZMod 5)) = 25) ∧
    ((middle (DihedralGroup 5)).ncard = 6 ∧
      IsAntichain (· ≤ ·) (middle (DihedralGroup 5)) ∧ Nat.card (DihedralGroup 5) = 10) := by
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c9 : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have c25 : Nat.card (Multiplicative (ZMod 5 × ZMod 5)) = 25 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have c10 : Nat.card (DihedralGroup 5) = 10 := by
    rw [DihedralGroup.nat_card]
  have p2 := Nat.prime_two
  have p3 := Nat.prime_three
  have p5 := Nat.prime_five
  refine ⟨?_, ?_, ?_, ?_, ?_, fun G _ _ => no_five G, ?_, ?_⟩
  · intro p hp G _ _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.pos.ne')
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have hgp : orderOf (g ^ p) = p := by
      rw [orderOf_pow_of_dvd hp.pos.ne' (by rw [hg, hG]; exact dvd_pow_self p two_ne_zero), hg, hG,
        sq, Nat.mul_div_cancel _ hp.pos]
    have := middle_pq (ι := Fin 1) p p hp hp (by rw [hG, sq]) (fun _ => g ^ p)
      (fun _ h => by rw [h, orderOf_one] at hgp; exact hp.one_lt.ne hgp)
      (fun _ => Or.inl (by have := pow_orderOf_eq_one (g ^ p); rwa [hgp] at this))
      (fun i j _ => Subsingleton.elim i j)
      (fun x _ hx => by
        refine ⟨0, ?_⟩
        have hx' : x ^ p = 1 := hx.elim id id
        have hxg : x ∈ Subgroup.zpowers g := by
          have : Subgroup.zpowers g = ⊤ :=
            Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
          rw [this]; trivial
        rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hxg
        obtain ⟨n, rfl⟩ := hxg
        rw [← pow_mul] at hx'
        have h1 := orderOf_dvd_of_pow_eq_one hx'
        rw [hg, hG, sq] at h1
        obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_right hp.pos h1
        rw [hm, pow_mul]
        exact pow_mem (Subgroup.mem_zpowers _) _)
    rwa [Nat.card_fin] at this
  · exact middle_fin 2 3 2 p2 p3 (by simp)
      ![Multiplicative.ofAdd 3, Multiplicative.ofAdd 2] (by decide) (by decide) (by decide)
      (by decide)
  · exact middle_fin 2 2 3 p2 p2 (by rw [Nat.card_eq_fintype_card]; rfl)
      ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)]
      (by decide) (by decide) (by decide) (by decide)
  · have := middle_fin (G := Equiv.Perm (Fin 3)) 2 3 4 p2 p3 c6
      ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2]
      (by decide) (by decide) (by decide) (by decide)
    exact ⟨this.1, this.2, c6⟩
  · have := middle_fin 3 3 4 p3 p3 c9
      ![Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1),
        Multiplicative.ofAdd (1, 2)] (by decide) (by decide) (by decide) (by decide)
    exact ⟨this.1, this.2, c9⟩
  · have := middle_fin 5 5 6 p5 p5 c25
      ![Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1),
        Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (1, 3), Multiplicative.ofAdd (1, 4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨this.1, this.2, c25⟩
  · have := middle_fin 2 5 6 p2 p5 c10
      ![DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2, DihedralGroup.sr 3,
        DihedralGroup.sr 4, DihedralGroup.r 1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨this.1, this.2, c10⟩

/-! ### Subgroup lattice 16 -/

/-- `μ_{2^k}`. -/
noncomputable def mu (k : ℕ) : Subgroup ℂˣ := rootsOfUnity (2 ^ k) ℂ

/-- `μ_{2^∞}`. -/
noncomputable def muInf : Subgroup ℂˣ := ⨆ k, mu k

/-- x.grp.foundations.subgroup-lattice.16.solution -/
theorem lattice_16 :
    ((muInf : Set ℂˣ) = ⋃ k, (mu k : Set ℂˣ)) ∧ (∀ k, Nat.card (mu k) = 2 ^ k) ∧
    (∀ H : Subgroup ℂˣ, H ≤ muInf → H = muInf ∨ ∃ k, H = mu k) ∧
    (StrictMono mu ∧ ∀ k, mu k < muInf) ∧
    (∀ H K : Subgroup ℂˣ, H ≤ muInf → K ≤ muInf → H ≤ K ∨ K ≤ H) ∧
    (∀ H : Subgroup ℂˣ, H < muInf → Finite H) ∧
    (∀ H : Subgroup ℂˣ, H < muInf → ∃ K, H < K ∧ K < muInf) := by
  have mono : Monotone mu := fun a b h x hx => by
    rw [mu, mem_rootsOfUnity] at hx ⊢
    obtain ⟨c, hc⟩ := pow_dvd_pow 2 h
    rw [hc, pow_mul, hx, one_pow]
  have union : (muInf : Set ℂˣ) = ⋃ k, (mu k : Set ℂˣ) :=
    Subgroup.coe_iSup_of_directed mono.directed_le
  have card : ∀ k, Nat.card (mu k) = 2 ^ k := fun k => by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩
    show Nat.card (rootsOfUnity (2 ^ k) ℂ) = 2 ^ k
    exact Complex.card_rootsOfUnity (2 ^ k)
  have fin : ∀ k, Finite (mu k) := fun k =>
    Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ two_ne_zero)
  have strict : StrictMono mu := by
    intro a b h
    refine lt_of_le_of_ne (mono h.le) fun e => ?_
    have h1 := card a
    rw [e, card b] at h1
    exact h.ne' (Nat.pow_right_injective le_rfl h1)
  have gen : ∀ z ∈ muInf, ∃ j, Subgroup.zpowers z = mu j := by
    intro z hz
    rw [← SetLike.mem_coe, union, Set.mem_iUnion] at hz
    obtain ⟨k, hk⟩ := hz
    have h1 : z ^ 2 ^ k = 1 := (mem_rootsOfUnity _ _).1 hk
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h1)
    refine ⟨j, ?_⟩
    have := fin j
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 ?_) ?_
    · rw [mu, mem_rootsOfUnity, ← hj, pow_orderOf_eq_one]
    · rw [Nat.card_zpowers, hj, card]
  have le_inf : ∀ k, mu k ≤ muInf := fun k => le_iSup mu k
  have classify : ∀ H : Subgroup ℂˣ, H ≤ muInf → H = muInf ∨ ∃ k, H = mu k := by
    intro H hH
    by_cases h : ∀ k, mu k ≤ H
    · exact Or.inl (le_antisymm hH (iSup_le h))
    · push Not at h
      classical
      have h0 : mu 0 ≤ H := by
        intro x hx
        have : x = 1 := by simpa [mu] using (mem_rootsOfUnity _ _).1 hx
        rw [this]; exact one_mem _
      obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
        have := Nat.find_spec h
        rw [e] at this
        exact this h0
      have hmH : mu m ≤ H := not_not.1 (Nat.find_min h (by omega))
      refine Or.inr ⟨m, le_antisymm (fun x hx => ?_) hmH⟩
      obtain ⟨j, hj⟩ := gen x (hH hx)
      have hjm : j ≤ m := by
        by_contra hc
        have h1 : mu (m + 1) ≤ H :=
          (mono (by omega : m + 1 ≤ j)).trans (hj ▸ Subgroup.zpowers_le.2 hx)
        exact Nat.find_spec h (hm ▸ h1)
      exact mono hjm (hj ▸ Subgroup.mem_zpowers x)
  have lt_inf : ∀ k, mu k < muInf := fun k =>
    lt_of_lt_of_le (strict (Nat.lt_succ_self k)) (le_inf _)
  have proper : ∀ H : Subgroup ℂˣ, H < muInf → ∃ k, H = mu k := fun H h =>
    (classify H h.le).resolve_left h.ne
  refine ⟨union, card, classify, ⟨strict, lt_inf⟩, ?_, ?_, ?_⟩
  · intro H K hH hK
    rcases classify H hH with rfl | ⟨a, rfl⟩
    · exact Or.inr hK
    rcases classify K hK with rfl | ⟨b, rfl⟩
    · exact Or.inl hH
    rcases le_total a b with h | h
    · exact Or.inl (mono h)
    · exact Or.inr (mono h)
  · intro H h
    obtain ⟨k, rfl⟩ := proper H h
    exact fin k
  · intro H h
    obtain ⟨k, rfl⟩ := proper H h
    exact ⟨mu (k + 1), strict (Nat.lt_succ_self k), lt_inf _⟩

/-! ### Subgroup lattice 19 -/

/-- There is a chain of length `ℓ` from the trivial subgroup to the whole group. -/
def HasChain (G : Type*) [Group G] (ℓ : ℕ) : Prop :=
  ∃ s : LTSeries (Subgroup G), s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = ℓ

open ArithmeticFunction in
theorem chain_le (G : Type*) [Group G] [Finite G] (ℓ : ℕ) (h : HasChain G ℓ) :
    ℓ ≤ cardFactors (Nat.card G) := by
  obtain ⟨s, _, h1, rfl⟩ := h
  have step : ∀ i : Fin (s.length + 1), (i : ℕ) ≤ cardFactors (Nat.card (s i)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := s.step i
      obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hlt.le
      have hA : Nat.card (s i.castSucc) ≠ 0 := Nat.card_pos.ne'
      have hc0 : c ≠ 0 := fun e => by
        rw [e, mul_zero] at hc; exact Nat.card_pos.ne' hc
      have hc1 : c ≠ 1 := fun e => by
        rw [e, mul_one] at hc
        exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hc.le)
      have h2 : 0 < cardFactors c := cardFactors_pos_iff_one_lt.2 (by omega)
      rw [hc, cardFactors_mul hA hc0]
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  have := step (Fin.last _)
  change _ ≤ cardFactors (Nat.card s.last) at this
  rw [h1, Subgroup.card_top] at this
  simpa using this

open ArithmeticFunction in
theorem cyclic_chain (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    HasChain G (cardFactors (Nat.card G)) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  set n := Nat.card G with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  set l := n.primeFactorsList with hl
  have hprod : l.prod = n := Nat.prod_primeFactorsList hn0
  let d : ℕ → ℕ := fun i => (l.take i).prod
  have hd : ∀ i, d i ∣ n := fun i => by
    rw [← hprod, ← List.prod_take_mul_prod_drop l i]; exact dvd_mul_right _ _
  let H : ℕ → Subgroup G := fun i => Subgroup.zpowers (g ^ (n / d i))
  have hc : ∀ i, Nat.card (H i) = d i := fun i => card_zpowers_pow_div g hg (d i) (hd i)
  have hstep : ∀ i < l.length, H i < H (i + 1) := by
    intro i hi
    have hs : d (i + 1) = d i * l[i] := List.prod_take_succ l i hi
    have hle : H i ≤ H (i + 1) := by
      refine Subgroup.zpowers_le.2 ?_
      have e : n / d i = (n / d (i + 1)) * l[i] := by
        obtain ⟨c, hc⟩ := hd (i + 1)
        have d0 : 0 < d (i + 1) := Nat.pos_of_dvd_of_pos (hd _) (by omega)
        have d1 : 0 < d i := Nat.pos_of_dvd_of_pos (hd _) (by omega)
        have h1 : n / d (i + 1) = c := by rw [hc, Nat.mul_div_cancel_left _ d0]
        have h2 : n / d i = l[i] * c := by
          rw [hc, hs, mul_assoc, Nat.mul_div_cancel_left _ d1]
        rw [h1, h2, mul_comm]
      rw [e, pow_mul]
      exact pow_mem (Subgroup.mem_zpowers _) _
    refine lt_of_le_of_ne hle fun e => ?_
    have h1 := congrArg (fun K : Subgroup G => Nat.card K) e
    simp only [hc, hs] at h1
    have hp : l[i].Prime := Nat.prime_of_mem_primeFactorsList (List.getElem_mem hi)
    have d1 : 0 < d i := Nat.pos_of_dvd_of_pos (hd _) (by omega)
    have h2 : d i * 1 < d i * l[i] := Nat.mul_lt_mul_of_pos_left hp.one_lt d1
    omega
  have hlen : cardFactors n = l.length := cardFactors_apply
  refine ⟨⟨l.length, fun i => H i, fun i => hstep i i.2⟩, ?_, ?_, hlen.symm⟩
  · change H 0 = ⊥
    exact Subgroup.eq_bot_of_card_eq _ (by rw [hc]; rfl)
  · change H l.length = ⊤
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [hc]
    show (l.take l.length).prod = _
    rw [List.take_length, hprod]

open ArithmeticFunction in
/-- x.grp.foundations.subgroup-lattice.19.solution -/
theorem lattice_19 :
    (∀ n : ℕ, n ≠ 0 → IsGreatest {ℓ | HasChain (Multiplicative (ZMod n)) ℓ} (cardFactors n)) ∧
    (cardFactors 2 = 1 ∧ cardFactors 4 = 2 ∧ cardFactors 6 = 2 ∧ cardFactors 8 = 3 ∧
      cardFactors 12 = 3 ∧ cardFactors 30 = 3 ∧ cardFactors 36 = 4) ∧
    IsGreatest {ℓ | HasChain (Equiv.Perm (Fin 3)) ℓ} 2 ∧
    IsGreatest {ℓ | HasChain (DihedralGroup 4) ℓ} 3 ∧
    (∀ n : ℕ, n ≠ 0 →
      (∀ (G : Type u) [Group G], Nat.card G = n → ∀ ℓ, HasChain G ℓ → ℓ ≤ cardFactors n) ∧
      (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ HasChain G (cardFactors n))) := by
  have zc : ∀ n : ℕ, Nat.card (Multiplicative (ZMod n)) = n := fun n =>
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  have bound : ∀ (G : Type u) [Group G] (n : ℕ), n ≠ 0 → Nat.card G = n → ∀ ℓ, HasChain G ℓ →
      ℓ ≤ cardFactors n := by
    intro G _ n hn hG ℓ h
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hn)
    exact hG ▸ chain_le G ℓ h
  have attain : ∀ n : ℕ, n ≠ 0 → HasChain (Multiplicative (ZMod n)) (cardFactors n) := by
    intro n hn
    have : NeZero n := ⟨hn⟩
    have := cyclic_chain (Multiplicative (ZMod n))
    rwa [zc] at this
  have val : cardFactors 2 = 1 ∧ cardFactors 4 = 2 ∧ cardFactors 6 = 2 ∧ cardFactors 8 = 3 ∧
      cardFactors 12 = 3 ∧ cardFactors 30 = 3 ∧ cardFactors 36 = 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cardFactors_apply]
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c8 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  refine ⟨fun n hn => ⟨attain n hn, fun ℓ h => ?_⟩, val, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun n hn => ⟨fun G _ hG ℓ h => bound G n hn hG ℓ h, ?_⟩⟩
  · have : NeZero n := ⟨hn⟩
    have h1 := chain_le _ ℓ h
    rwa [zc] at h1
  · let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    have h0 : ⊥ < H := by
      rw [bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]
      decide
    have h1 : H < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      have h2 : Nat.card H = 6 := by rw [h, Subgroup.card_top, c6]
      have h3 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      rw [Nat.card_zpowers, h3] at h2
      omega
    refine ⟨⟨2, ![⊥, H, ⊤], fun i => ?_⟩, ?h, ?l, rfl⟩
    case h => simp [RelSeries.head]
    case l => simp [RelSeries.last, Fin.last]
    fin_cases i
    · exact h0
    · exact h1
  · intro ℓ h
    have := chain_le (Equiv.Perm (Fin 3)) ℓ h
    rw [c6, val.2.2.1] at this
    exact this
  · let A : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.sr 0)
    let B : Subgroup (DihedralGroup 4) :=
      ofFinset {.r 0, .r 2, .sr 0, .sr 2} (by decide) (by decide)
    have h0 : ⊥ < A := by
      rw [bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]
      decide
    have h1 : A < B := by
      have hle : A ≤ B := Subgroup.zpowers_le.2
        (show DihedralGroup.sr 0 ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) by
          decide)
      refine lt_of_le_of_ne hle fun e => ?_
      have h2 : DihedralGroup.r 2 ∈ A := e ▸
        (show DihedralGroup.r 2 ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) by
          decide)
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at h2
      obtain ⟨k, hk⟩ := h2
      have hs : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by decide
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [pow_mul, hs, one_pow] at hk
        exact absurd hk (by decide)
      · rw [pow_succ, pow_mul, hs, one_pow, one_mul] at hk
        exact absurd hk (by decide)
    have h2 : B < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      have h3 : DihedralGroup.r 1 ∈ B := h ▸ Subgroup.mem_top _
      exact absurd (show DihedralGroup.r 1 ∈
        ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) from h3) (by decide)
    refine ⟨⟨3, ![⊥, A, B, ⊤], fun i => ?_⟩, ?h, ?l, rfl⟩
    case h => simp [RelSeries.head]
    case l => simp [RelSeries.last, Fin.last]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro ℓ h
    have := chain_le (DihedralGroup 4) ℓ h
    rw [c8, val.2.2.2.1] at this
    exact this
  · exact ⟨Multiplicative (ZMod n), inferInstance, zc n, attain n hn⟩

/-! ### Subgroups of cyclic groups 01 -/

theorem zpowers_pow_gcd {G : Type*} [Group G] [Finite G] (g : G) (n k : ℕ) (hg : orderOf g = n) :
    Subgroup.zpowers (g ^ k) = Subgroup.zpowers (g ^ n.gcd k) ∧
      Nat.card (Subgroup.zpowers (g ^ k)) = n / n.gcd k := by
  have hn : n ≠ 0 := hg ▸ (orderOf_pos g).ne'
  have h1 : orderOf (g ^ k) = n / n.gcd k := by rw [orderOf_pow, hg]
  have h2 : orderOf (g ^ n.gcd k) = n / n.gcd k := by
    rw [orderOf_pow, hg, Nat.gcd_eq_right (Nat.gcd_dvd_left n k)]
  refine ⟨?_, by rw [Nat.card_zpowers, h1]⟩
  have hle : Subgroup.zpowers (g ^ k) ≤ Subgroup.zpowers (g ^ n.gcd k) := by
    refine Subgroup.zpowers_le.2 ?_
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n k
    have : g ^ k = (g ^ n.gcd k) ^ c := by rw [← pow_mul, ← hc]
    rw [this]
    exact pow_mem (Subgroup.mem_zpowers _) _
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, h1, h2])

/-- x.grp.foundations.subgroups-of-cyclic.01.solution -/
theorem cyclic_01 (G : Type u) [Group G] (g : G) (hg : orderOf g = 18)
    (htop : Subgroup.zpowers g = ⊤) :
    (∀ H : Subgroup G, ∃ c ∈ Nat.divisors 18, H = Subgroup.zpowers (g ^ c)) ∧
    (∀ c ∈ Nat.divisors 18, Nat.card (Subgroup.zpowers (g ^ c)) = 18 / c) ∧
    Subgroup.zpowers (g ^ 18) = ⊥ ∧
    (Subgroup.zpowers (g ^ 12) = Subgroup.zpowers (g ^ 6) ∧
      Nat.card (Subgroup.zpowers (g ^ 12)) = 3) ∧
    (Subgroup.zpowers (g ^ 8) = Subgroup.zpowers (g ^ 2) ∧
      Nat.card (Subgroup.zpowers (g ^ 8)) = 9) ∧
    (Subgroup.zpowers (g ^ 15) = Subgroup.zpowers (g ^ 3) ∧
      Nat.card (Subgroup.zpowers (g ^ 15)) = 6) ∧
    (Subgroup.zpowers (g ^ (-3 : ℤ)) = Subgroup.zpowers (g ^ 3) ∧
      Nat.card (Subgroup.zpowers (g ^ (-3 : ℤ))) = 6) ∧
    Subgroup.zpowers (g ^ 10) ≤ Subgroup.zpowers (g ^ 4) ∧
    ¬ Subgroup.zpowers (g ^ 15) ≤ Subgroup.zpowers (g ^ 8) ∧
    Subgroup.zpowers (g ^ 12) ≤ Subgroup.zpowers (g ^ 15) := by
  have hfin : Finite G := by
    have : Finite (Subgroup.zpowers g) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hg]; decide)
    rw [htop] at this
    exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  have key := fun k => zpowers_pow_gcd g 18 k hg
  have e12 : Subgroup.zpowers (g ^ 12) = Subgroup.zpowers (g ^ 6) := (key 12).1
  have e8 : Subgroup.zpowers (g ^ 8) = Subgroup.zpowers (g ^ 2) := (key 8).1
  have e15 : Subgroup.zpowers (g ^ 15) = Subgroup.zpowers (g ^ 3) := (key 15).1
  have e10 : Subgroup.zpowers (g ^ 10) = Subgroup.zpowers (g ^ 2) := (key 10).1
  have e4 : Subgroup.zpowers (g ^ 4) = Subgroup.zpowers (g ^ 2) := (key 4).1
  have c12 : Nat.card (Subgroup.zpowers (g ^ 12)) = 3 := (key 12).2
  have c8 : Nat.card (Subgroup.zpowers (g ^ 8)) = 9 := (key 8).2
  have c15 : Nat.card (Subgroup.zpowers (g ^ 15)) = 6 := (key 15).2
  have em : Subgroup.zpowers (g ^ (-3 : ℤ)) = Subgroup.zpowers (g ^ 3) := by
    rw [zpow_neg, Subgroup.zpowers_inv]; norm_cast
  refine ⟨fun H => ?_, fun c hc => ?_, ?_, ⟨e12, c12⟩, ⟨e8, c8⟩, ⟨e15, c15⟩,
    ⟨em, by rw [em, ← e15, c15]⟩, by rw [e10, e4], fun h => ?_, ?_⟩
  · have : IsCyclic G := ⟨g, fun x => show x ∈ Subgroup.zpowers g by rw [htop]; trivial⟩
    obtain ⟨h, hh⟩ := H.isCyclic_iff_exists_zpowers_eq.1 inferInstance
    have hx : h ∈ Subgroup.zpowers g := by rw [htop]; trivial
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    exact ⟨Nat.gcd 18 k, Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, by decide⟩,
      hh.symm.trans (key k).1⟩
  · rw [(key c).2, Nat.gcd_eq_right (Nat.mem_divisors.1 hc).1]
  · rw [← hg, pow_orderOf_eq_one, Subgroup.zpowers_one_eq_bot]
  · have := Subgroup.card_dvd_of_le h
    rw [c15, c8] at this
    exact absurd this (by decide)
  · rw [e12, e15]
    refine Subgroup.zpowers_le.2 ?_
    have : g ^ 6 = (g ^ 3) ^ 2 := by rw [← pow_mul]
    rw [this]
    exact pow_mem (Subgroup.mem_zpowers _) _

/-! ### Subgroups of cyclic groups 02 -/

/-- x.grp.foundations.subgroups-of-cyclic.02.solution -/
theorem cyclic_02 :
    (∀ u : (ZMod 17)ˣ, ∃ k : ℕ, (u : ZMod 17) = 3 ^ k) ∧
    (∃ H : Subgroup (ZMod 17)ˣ, Nat.card H = 4) ∧
    (∀ H : Subgroup (ZMod 17)ˣ, Nat.card H = 4 → ∀ u, u ∈ H ↔
      (u : ZMod 17) ∈ ({1, 4, 13, 16} : Finset (ZMod 17))) ∧
    (∃ H : Subgroup (ZMod 17)ˣ, Nat.card H = 8) ∧
    (∀ H : Subgroup (ZMod 17)ˣ, Nat.card H = 8 → ∀ u, u ∈ H ↔
      (u : ZMod 17) ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17))) ∧
    (∀ u : (ZMod 17)ˣ, orderOf u = 2 ↔ (u : ZMod 17) = 16) ∧
    Nat.card (Subgroup (ZMod 17)ˣ) = 5 := by
  have pow : ∀ u : (ZMod 17)ˣ, ∃ k : Fin 16, (u : ZMod 17) = 3 ^ (k : ℕ) := by decide
  have d4 : ∀ u : (ZMod 17)ˣ, u ^ 4 = 1 ↔ (u : ZMod 17) ∈ ({1, 4, 13, 16} : Finset (ZMod 17)) := by
    decide
  have d8 : ∀ u : (ZMod 17)ˣ, u ^ 8 = 1 ↔
      (u : ZMod 17) ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) := by decide
  have d2 : ∀ u : (ZMod 17)ˣ, (u ^ 2 = 1 ∧ u ≠ 1) ↔ (u : ZMod 17) = 16 := by decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hc : Nat.card (ZMod 17)ˣ = 16 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have sub : ∀ (d : ℕ) (s : Finset (ZMod 17)),
      (∀ u : (ZMod 17)ˣ, u ^ d = 1 ↔ (u : ZMod 17) ∈ s) → d ∣ 16 →
      (∃ H : Subgroup (ZMod 17)ˣ, Nat.card H = d) ∧
      (∀ H : Subgroup (ZMod 17)ˣ, Nat.card H = d → ∀ u, u ∈ H ↔ (u : ZMod 17) ∈ s) := by
    intro d s hs hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod 17)ˣ)
    have hK := card_zpowers_pow_div g hg d (hc ▸ hd)
    refine ⟨⟨_, hK⟩, fun H hH u => ?_⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hker : ∀ L : Subgroup (ZMod 17)ˣ, Nat.card L = d →
        L = (powMonoidHom d : (ZMod 17)ˣ →* (ZMod 17)ˣ).ker := by
      intro L hL
      refine cyclic_subgroup_eq _ _ ?_
      rw [hL, IsCyclic.card_powMonoidHom_ker, hc, Nat.gcd_eq_right hd]
    rw [hker H hH, MonoidHom.mem_ker, powMonoidHom_apply, hs]
  have s4 := sub 4 {1, 4, 13, 16} d4 (by decide)
  have s8 := sub 8 {1, 2, 4, 8, 9, 13, 15, 16} d8 (by decide)
  refine ⟨fun u => ?_, s4.1, s4.2, s8.1, s8.2, fun u => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := pow u; exact ⟨k, hk⟩
  · rw [← d2, orderOf_eq_prime_iff]
  · rw [cyclic_count, hc]; decide

/-! ### Subgroups of cyclic groups 03 -/

/-- x.grp.foundations.subgroups-of-cyclic.03.solution -/
theorem cyclic_03 :
    (¬ ∀ (G : Type) [CommGroup G] (H : Subgroup G), IsCyclic H) ∧
    (∀ (G : Type u) [Group G] [IsCyclic G], Nat.card G = 20 → ¬ ∃ H : Subgroup G, Nat.card H = 8) ∧
    (∃ (G : Type) (_ : Group G) (_ : IsCyclic G), Nat.card G = 20) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → Nonempty (H ≃+ ℤ)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G],
      (∀ d ∈ (Nat.card G).divisors, ∃ H : Subgroup G, Nat.card H = d) → IsCyclic G) ∧
    ((∀ x y : Multiplicative (ZMod 2 × ZMod 2), x * y = y * x) ∧
      (∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1) ∧
      Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ IsCyclic (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) ∧
      (∀ d : ℕ, d ∣ Nat.card (Multiplicative (ZMod 2 × ZMod 2)) →
        ∃ H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = d)) := by
  have c4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have nc : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
      (α := Multiplicative (ZMod 2 × ZMod 2))
    have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (h2 g))
    omega
  have nct : ¬ IsCyclic (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := fun h =>
    nc (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
  have all : ∀ d : ℕ, d ∣ Nat.card (Multiplicative (ZMod 2 × ZMod 2)) →
      ∃ H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = d := by
    intro d hd
    rw [c4] at hd
    have : d = 1 ∨ d = 2 ∨ d = 4 := by
      have hm : d ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by decide⟩
      have : Nat.divisors 4 = {1, 2, 4} := by decide
      rw [this] at hm; simpa using hm
    rcases this with rfl | rfl | rfl
    · exact ⟨⊥, Subgroup.card_bot⟩
    · refine ⟨Subgroup.zpowers (Multiplicative.ofAdd (1, 0)), ?_⟩
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    · exact ⟨⊤, by rw [Subgroup.card_top, c4]⟩
  refine ⟨fun h => ?_, fun G _ _ hG => ?_,
    ⟨Multiplicative (ZMod 20), inferInstance, inferInstance,
      (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 20)⟩, fun H hH => ?_, fun h => ?_,
    mul_comm, by decide, c4, nc, nct, all⟩
  · have := h (Multiplicative (ZMod 2 × ZMod 2)) ⊤
    exact nc (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
  · rintro ⟨H, hH⟩
    have := H.card_subgroup_dvd_card
    rw [hH, hG] at this
    exact absurd this (by decide)
  · obtain ⟨n, hn'⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.1 inferInstance
    have hn : H = AddSubgroup.zmultiples n := hn'.symm
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hH (by rw [hn, AddSubgroup.zmultiples_zero_eq_bot])
    subst hn
    let f : ℤ →+ AddSubgroup.zmultiples n :=
      (zmultiplesHom ℤ n).codRestrict _ (fun k => ⟨k, rfl⟩)
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have : a • n = b • n := congrArg Subtype.val hab
        simp only [smul_eq_mul] at this
        exact mul_right_cancel₀ hn0 this
      · rintro ⟨x, k, rfl⟩
        exact ⟨k, rfl⟩
    exact ⟨(AddEquiv.ofBijective f hf).symm⟩
  · exact nc (h (Multiplicative (ZMod 2 × ZMod 2)) fun d hd => all d (Nat.mem_divisors.1 hd).1)

/-! ### Subgroups of cyclic groups 04 -/

/-- x.grp.foundations.subgroups-of-cyclic.04.solution -/
theorem cyclic_04 (G : Type u) [Group G] (g : G) (H : Subgroup G) (m : ℕ) (hm : 0 < m)
    (hmH : g ^ m ∈ H) (hmin : ∀ r : ℕ, 0 < r → g ^ r ∈ H → m ≤ r) :
    (∀ (k q r : ℤ), k = q * m + r → g ^ k ∈ H →
      g ^ r = g ^ k * (g ^ m) ^ (-q) ∧ g ^ r ∈ H) ∧
    (H ≤ Subgroup.zpowers g → H = Subgroup.zpowers (g ^ m)) := by
  have step : ∀ (k q r : ℤ), k = q * m + r → g ^ k ∈ H →
      g ^ r = g ^ k * (g ^ m) ^ (-q) ∧ g ^ r ∈ H := by
    intro k q r h hk
    have e : g ^ r = g ^ k * (g ^ m) ^ (-q) := by
      rw [← zpow_natCast g m, ← zpow_mul, ← zpow_add, h]
      congr 1; ring
    exact ⟨e, e ▸ H.mul_mem hk (H.zpow_mem hmH _)⟩
  refine ⟨step, fun hle => le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.2 hmH)⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hle hx)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg k hm'.ne'
  have h2 := Int.emod_lt_of_pos k hm'
  have h3 : k = (k / m) * m + k % m := (Int.ediv_mul_add_emod k m).symm
  have h4 := (step k _ _ h3 hx).2
  have h5 : k % (m : ℤ) = 0 := by
    by_contra h
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = k % m := ⟨(k % m).toNat, Int.toNat_of_nonneg h1⟩
    have := hmin r (by omega) (by rw [← zpow_natCast, hr]; exact h4)
    omega
  have h6 : g ^ k = (g ^ m) ^ (k / m) := by
    rw [← zpow_natCast g m, ← zpow_mul]
    congr 1
    rw [h5, add_zero, mul_comm] at h3
    exact h3
  rw [h6]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

/-! ### Subgroups of cyclic groups 05 -/

/-- x.grp.foundations.subgroups-of-cyclic.05.solution -/
theorem cyclic_05 (G : Type u) [Group G] [Finite G] [IsCyclic G] (d : ℕ) (_hd : 0 < d)
    (H : Subgroup G) (hH : Nat.card H = d) :
    (H : Set G) ⊆ {x : G | x ^ d = 1} ∧
    d ∣ Nat.card G ∧
    {x : G | x ^ d = 1}.ncard = d.gcd (Nat.card G) ∧
    {x : G | x ^ d = 1}.ncard = d ∧
    (H : Set G) = {x : G | x ^ d = 1} ∧
    (∀ x y : G, x ^ d = 1 → y ^ d = 1 → (x * y) ^ d = 1) ∧
    (∀ K : Subgroup G, Nat.card K = d → K = H) := by
  let := IsCyclic.commGroup (α := G)
  have sub : (H : Set G) ⊆ {x : G | x ^ d = 1} := by
    intro x hx
    have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
    rw [hH] at this
    exact congrArg Subtype.val this
  have dv : d ∣ Nat.card G := hH ▸ H.card_subgroup_dvd_card
  have count : {x : G | x ^ d = 1}.ncard = d.gcd (Nat.card G) := by
    have h1 : {x : G | x ^ d = 1} = ((powMonoidHom d : G →* G).ker : Set G) := by
      ext x; simp [MonoidHom.mem_ker]
    rw [h1, ← Nat.card_coe_set_eq, Nat.gcd_comm]
    exact IsCyclic.card_powMonoidHom_ker G d
  have count' : {x : G | x ^ d = 1}.ncard = d := by rw [count, Nat.gcd_eq_left dv]
  refine ⟨sub, dv, count, count', ?_, fun x y hx hy => by rw [mul_pow, hx, hy, one_mul],
    fun K hK => cyclic_subgroup_eq K H (hK.trans hH.symm)⟩
  refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
  rw [count', ← Nat.card_coe_set_eq]
  exact hH.ge

/-! ### Subgroups of cyclic groups 06 -/

/-- x.grp.foundations.subgroups-of-cyclic.06.solution -/
theorem cyclic_06 :
    (∀ (G : Type u) [Group G] [Finite G] (d : ℕ) (H K : Subgroup G),
      Nat.card H = d → Nat.card K = d →
      (H : Set G) ⊆ {x : G | x ^ d = 1} ∧ (K : Set G) ⊆ {x : G | x ^ d = 1} ∧
      ({x : G | x ^ d = 1}.ncard = d → H = K)) ∧
    (∀ (G : Type u) [Group G] [Finite G] [IsCyclic G] (d : ℕ), d ∣ Nat.card G →
      {x : G | x ^ d = 1}.ncard = d) ∧
    ((∀ a b : Multiplicative (ZMod 2 × ZMod 2), a * b = b * a) ∧
      {x : Multiplicative (ZMod 2 × ZMod 2) | x ^ 2 = 1}.ncard = 4 ∧
      {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) | Nat.card H = 2}.ncard = 3) := by
  have c4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨fun G _ _ d H K hH hK => ?_, fun G _ _ _ d hd => ?_, fun a b => mul_comm a b, ?_, ?_⟩
  · have sub : ∀ L : Subgroup G, Nat.card L = d → (L : Set G) ⊆ {x : G | x ^ d = 1} := by
      intro L hL x hx
      have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
      rw [hL] at this
      exact congrArg Subtype.val this
    refine ⟨sub H hH, sub K hK, fun h => ?_⟩
    have eq : ∀ L : Subgroup G, Nat.card L = d → (L : Set G) = {x : G | x ^ d = 1} := by
      intro L hL
      refine Set.eq_of_subset_of_ncard_le (sub L hL) ?_ (Set.toFinite _)
      rw [h, ← Nat.card_coe_set_eq]
      exact hL.ge
    exact SetLike.coe_injective ((eq H hH).trans (eq K hK).symm)
  · let := IsCyclic.commGroup (α := G)
    have h1 : {x : G | x ^ d = 1} = ((powMonoidHom d : G →* G).ker : Set G) := by
      ext x; simp [MonoidHom.mem_ker]
    rw [h1, ← Nat.card_coe_set_eq]
    change Nat.card (powMonoidHom d : G →* G).ker = d
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]
  · have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    have : {x : Multiplicative (ZMod 2 × ZMod 2) | x ^ 2 = 1} = Set.univ :=
      Set.eq_univ_of_forall h2
    rw [this, Set.ncard_univ, c4]
  · have m := (middle_fin 2 2 3 Nat.prime_two Nat.prime_two c4
      ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)]
      (by decide) (by decide) (by decide) (by decide)).1
    have : {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) | Nat.card H = 2} =
        middle (Multiplicative (ZMod 2 × ZMod 2)) := by
      ext H
      change Nat.card H = 2 ↔ H ≠ ⊥ ∧ H ≠ ⊤
      constructor
      · intro h
        constructor
        · rintro rfl
          rw [Subgroup.card_bot] at h; omega
        · rintro rfl
          rw [Subgroup.card_top, c4] at h; omega
      · rintro ⟨h0, h1⟩
        have hd : Nat.card H ∣ 2 ^ 2 := by
          have := H.card_subgroup_dvd_card
          rwa [c4] at this
        obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
        interval_cases k
        · exact absurd (H.eq_bot_of_card_eq (by simpa using h)) h0
        · simpa using h
        · exact absurd (H.eq_top_of_card_eq (by rw [h, c4]; rfl)) h1
    rw [this, m]

/-! ### Subgroups of cyclic groups 09 -/

/-- x.grp.foundations.subgroups-of-cyclic.09.solution -/
theorem cyclic_09 :
    let N : ℕ → ℕ := fun n => Nat.card (Subgroup (Multiplicative (ZMod n)));
    (∀ n : ℕ, n ≠ 0 → N n = n.divisors.card ∧
      N n = ∏ p ∈ n.primeFactors, (n.factorization p + 1)) ∧
    (N 60 = 12 ∧ N 64 = 7 ∧ N 97 = 2 ∧ N 100 = 9) ∧
    IsLeast {n : ℕ | n ≠ 0 ∧ N n = 5} 16 ∧
    IsLeast {n : ℕ | n ≠ 0 ∧ N n = 6} 12 ∧
    IsLeast {n : ℕ | n ≠ 0 ∧ N n = 8} 24 := by
  intro N
  have count : ∀ n : ℕ, n ≠ 0 → N n = n.divisors.card := by
    intro n hn
    have : NeZero n := ⟨hn⟩
    have h1 : Nat.card (Multiplicative (ZMod n)) = n :=
      (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
    show Nat.card (Subgroup (Multiplicative (ZMod n))) = _
    rw [cyclic_count, h1]
  have least : ∀ m k : ℕ, m ≠ 0 → m.divisors.card = k →
      (∀ n < m, n ≠ 0 → n.divisors.card ≠ k) → IsLeast {n : ℕ | n ≠ 0 ∧ N n = k} m := by
    intro m k hm hk h
    refine ⟨⟨hm, (count m hm).trans hk⟩, fun n hn => ?_⟩
    by_contra hc
    exact h n (by omega) hn.1 ((count n hn.1).symm.trans hn.2)
  refine ⟨fun n hn => ⟨count n hn, (count n hn).trans (Nat.card_divisors hn)⟩,
    ⟨?_, ?_, ?_, ?_⟩, least 16 5 (by decide) (by decide) (by decide),
    least 12 6 (by decide) (by decide) (by decide),
    least 24 8 (by decide) (by decide) (by decide)⟩
  all_goals rw [count _ (by decide)]; decide

end Arche.Lessons.Sol.L1.B27
