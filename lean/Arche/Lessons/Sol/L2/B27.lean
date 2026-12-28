import Mathlib

/-!
Certificates for the worked solutions of the exercises on posets (x.grp.order.poset.05 to 12).
-/

namespace Arche.Lessons.Sol.L2.B27

universe u

/-! ### Exercise 5 -/

section Five

variable (G : Type u) [Group G]

/-- The proper non-trivial subgroups. -/
def Proper : Set (Subgroup G) := {H | H ≠ ⊥ ∧ H ≠ ⊤}

/-- They form an antichain with more than one element. -/
def Good : Prop := (Proper G).Nontrivial ∧ IsAntichain (· ≤ ·) (Proper G)

variable {G}

lemma antichain_of_prime (h : ∀ H ∈ Proper G, (Nat.card H).Prime) [Finite G] :
    IsAntichain (· ≤ ·) (Proper G) := by
  intro H hH K hK hne hle
  have h1 := h H hH
  have h2 := h K hK
  have hd := Subgroup.card_dvd_of_le hle
  have he := (Nat.prime_dvd_prime_iff_eq h1 h2).1 hd
  exact hne (Subgroup.eq_of_le_of_card_ge hle he.symm.le)

lemma mem_proper_iff [Finite G] (H : Subgroup G) :
    H ∈ Proper G ↔ Nat.card H ≠ 1 ∧ Nat.card H ≠ Nat.card G := by
  unfold Proper
  rw [Set.mem_setOf_eq, Ne, Ne, ← Subgroup.card_eq_one, ← Subgroup.card_eq_iff_eq_top]

lemma proper_empty_of_small [Finite G] (h : Nat.card G < 4) : Proper G = ∅ := by
  ext H
  rw [mem_proper_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro h1
  have hd := Subgroup.card_subgroup_dvd_card H
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hH : 0 < Nat.card H := Nat.card_pos
  have hle := Nat.le_of_dvd hpos hd
  interval_cases hG : Nat.card G <;> interval_cases hH' : Nat.card H <;> omega

lemma card_two_of_proper [Finite G] (h4 : Nat.card G = 4) {H : Subgroup G} (hH : H ∈ Proper G) :
    Nat.card H = 2 := by
  rw [mem_proper_iff] at hH
  have hd := Subgroup.card_subgroup_dvd_card H
  rw [h4] at hd hH
  have hle := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases hH' : Nat.card H <;> omega

lemma klein_facts [IsKleinFour G] :
    Good G ∧ (Proper G).ncard = 3 ∧ (∀ H ∈ Proper G, Nat.card H = 2) := by
  have h4 : Nat.card G = 4 := IsKleinFour.card_four
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h2 : ∀ H ∈ Proper G, Nat.card H = 2 := fun H hH => card_two_of_proper h4 hH
  have hz : ∀ x : G, x ≠ 1 → Nat.card (Subgroup.zpowers x) = 2 := by
    intro x hx
    rw [Nat.card_zpowers]
    have : x ^ 2 = 1 := by rw [pow_two]; exact IsKleinFour.mul_self x
    exact orderOf_eq_prime this hx
  have hzm : ∀ x : G, x ≠ 1 → Subgroup.zpowers x ∈ Proper G := by
    intro x hx
    rw [mem_proper_iff, hz x hx, h4]; omega
  have hmem : ∀ x y : G, y ∈ Subgroup.zpowers x → x ≠ 1 → y = 1 ∨ y = x := by
    intro x y hy hx
    by_contra hc
    push Not at hc
    have h3 : ({1, x, y} : Set G) ⊆ (Subgroup.zpowers x : Set G) := by
      intro z hz'
      rcases hz' with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact hy
    have := Set.ncard_le_ncard h3 (Set.toFinite _)
    have e : (Subgroup.zpowers x : Set G).ncard = 2 := by
      rw [← Nat.card_coe_set_eq]; exact hz x hx
    have e3 : ({1, x, y} : Set G).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm hc.2)]
      simp [Ne.symm hx, Ne.symm hc.1]
    omega
  have himage : Proper G = Subgroup.zpowers '' {x : G | x ≠ 1} := by
    ext H
    constructor
    · intro hH
      have hb : H ≠ ⊥ := hH.1
      obtain ⟨y, hy⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hb
      obtain ⟨x, hxH, hx⟩ : ∃ x : G, x ∈ H ∧ x ≠ 1 := ⟨y, y.2, by simpa using hy⟩
      refine ⟨x, hx, ?_⟩
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hxH) (by rw [h2 H hH, hz x hx])
    · rintro ⟨x, hx, rfl⟩
      exact hzm x hx
  have hinj : Set.InjOn (Subgroup.zpowers : G → Subgroup G) {x : G | x ≠ 1} := by
    intro x hx y hy hxy
    have : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
    rcases hmem x y this hx with h | h
    · exact absurd h hy
    · exact h.symm
  have h3 : (Proper G).ncard = 3 := by
    rw [himage, hinj.ncard_image]
    have : {x : G | x ≠ 1} = {1}ᶜ := by ext; simp
    rw [this, Set.ncard_compl, Set.ncard_singleton, h4]
  refine ⟨⟨?_, antichain_of_prime fun H hH => by rw [h2 H hH]; exact Nat.prime_two⟩, h3, h2⟩
  exact Set.one_lt_ncard_iff_nontrivial.1 (by omega)

/-- A finite cyclic group has at most one subgroup of each order. -/
lemma cyclic_unique [IsCyclic G] [Finite G] (H K : Subgroup G) (h : Nat.card H = Nat.card K) :
    H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G, Nat.card L = Nat.card H →
      (L : Set G).toFinset = Finset.univ.filter (fun a : G => a ^ Nat.card H = 1) := by
    intro L hL
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Set.mem_toFinset] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
      rw [hL] at this
      exact congrArg Subtype.val this
    · refine le_trans (IsCyclic.card_pow_eq_one_le Nat.card_pos) ?_
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact hL.ge
  have := (key H rfl).trans (key K h.symm).symm
  exact SetLike.coe_injective (Set.toFinset_inj.1 this)

lemma cyclic_exists [IsCyclic G] [Finite G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hpos : 0 < Nat.card G := Nat.card_pos
  refine ⟨Subgroup.zpowers (g ^ (Nat.card G / d)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd, hg, Nat.div_div_self hd hpos.ne']
  · exact (Nat.div_pos (Nat.le_of_dvd hpos hd) (Nat.pos_of_dvd_of_pos hd hpos)).ne'
  · rw [hg]; exact Nat.div_dvd_of_dvd hd

lemma cyclic_four [IsCyclic G] (h4 : Nat.card G = 4) : (Proper G).ncard = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨H, hH⟩ := cyclic_exists (G := G) 2 (by rw [h4]; norm_num)
  rw [Set.ncard_eq_one]
  refine ⟨H, ?_⟩
  ext K
  constructor
  · intro hK
    exact cyclic_unique K H (by rw [card_two_of_proper h4 hK, hH])
  · rintro rfl
    rw [mem_proper_iff, hH, h4]; omega

lemma order_four_klein (h4 : Nat.card G = 4) (hc : ¬ IsCyclic G) : IsKleinFour G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨h4, ?_⟩
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have hsq : ∀ x : G, x ^ 2 = 1 := by
    intro x
    have hd := orderOf_dvd_natCard x
    rw [h4] at hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h4' : orderOf x ≠ 4 := fun h => hc (isCyclic_of_orderOf_eq_card x (by omega))
    have : orderOf x ∣ 2 := by
      have hpos : 0 < orderOf x := orderOf_pos x
      interval_cases h : orderOf x <;> omega
    exact orderOf_dvd_iff_pow_eq_one.1 this
  have h1 : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
  rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
  · exact absurd (Monoid.exp_eq_one_iff.1 h) (not_subsingleton G)
  · exact h

lemma s3_facts : Good (Equiv.Perm (Fin 3)) ∧ (Proper (Equiv.Perm (Fin 3))).ncard = 4 ∧
    ∀ H ∈ Proper (Equiv.Perm (Fin 3)), (Nat.card H).Prime := by
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hp : ∀ H ∈ Proper (Equiv.Perm (Fin 3)), (Nat.card H).Prime := by
    intro H hH
    rw [mem_proper_iff] at hH
    have hd := Subgroup.card_subgroup_dvd_card H
    rw [h6] at hd hH
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hpos : 0 < Nat.card H := Nat.card_pos
    interval_cases h : Nat.card H <;> first | omega | norm_num
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let c : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let r : Equiv.Perm (Fin 3) := finRotate 3
  have hall : ∀ x : Equiv.Perm (Fin 3), x ≠ 1 → x = a ∨ x = b ∨ x = c ∨ x = r ∨ x = r⁻¹ := by
    decide
  have hz : ∀ x : Equiv.Perm (Fin 3), x ∈ ({a, b, c, r} : Set _) →
      Subgroup.zpowers x ∈ Proper (Equiv.Perm (Fin 3)) := by
    intro x hx
    have key : ∀ (x : Equiv.Perm (Fin 3)) (q : ℕ), q.Prime → q ≠ 6 → x ^ q = 1 → x ≠ 1 →
        Subgroup.zpowers x ∈ Proper (Equiv.Perm (Fin 3)) := by
      intro x q hq h6' h1 h2
      have : Fact q.Prime := ⟨hq⟩
      rw [mem_proper_iff, Nat.card_zpowers, orderOf_eq_prime h1 h2, h6]
      exact ⟨hq.one_lt.ne', h6'⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact key a 2 Nat.prime_two (by norm_num) (by decide) (by decide)
    · exact key b 2 Nat.prime_two (by norm_num) (by decide) (by decide)
    · exact key c 2 Nat.prime_two (by norm_num) (by decide) (by decide)
    · exact key r 3 Nat.prime_three (by norm_num) (by decide) (by decide)
  have himage : Proper (Equiv.Perm (Fin 3)) = Subgroup.zpowers '' {a, b, c, r} := by
    ext H
    constructor
    · intro hH
      obtain ⟨y, hy⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH.1
      have hx : (y : Equiv.Perm (Fin 3)) ≠ 1 := by simpa using hy
      have e : Subgroup.zpowers (y : Equiv.Perm (Fin 3)) = H := by
        have hle : Subgroup.zpowers (y : Equiv.Perm (Fin 3)) ≤ H := Subgroup.zpowers_le.2 y.2
        have hd := Subgroup.card_dvd_of_le hle
        rcases (Nat.dvd_prime (hp H hH)).1 hd with h | h
        · exact absurd (Subgroup.zpowers_eq_bot.1 (Subgroup.card_eq_one.1 h)) hx
        · exact Subgroup.eq_of_le_of_card_ge hle h.ge
      rcases hall _ hx with h | h | h | h | h
      · exact ⟨a, by simp, h ▸ e⟩
      · exact ⟨b, by simp, h ▸ e⟩
      · exact ⟨c, by simp, h ▸ e⟩
      · exact ⟨r, by simp, h ▸ e⟩
      · refine ⟨r, by simp, ?_⟩
        rw [← Subgroup.zpowers_inv, ← h]; exact e
    · rintro ⟨x, hx, rfl⟩
      exact hz x hx
  have hinj : Set.InjOn (Subgroup.zpowers : Equiv.Perm (Fin 3) → _) {a, b, c, r} := by
    intro x hx y hy hxy
    have hm : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hm
    have hcomm : x * y = y * x := by
      rw [← hn]; exact (Commute.self_zpow x n).eq
    have key : ∀ x y : Equiv.Perm (Fin 3), (x = a ∨ x = b ∨ x = c ∨ x = r) →
        (y = a ∨ y = b ∨ y = c ∨ y = r) → x * y = y * x → x = y := by decide
    exact key x y (by simpa using hx) (by simpa using hy) hcomm
  have h4 : (Proper (Equiv.Perm (Fin 3))).ncard = 4 := by
    rw [himage, hinj.ncard_image, Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact (by decide : c ≠ r)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide
  exact ⟨⟨Set.one_lt_ncard_iff_nontrivial.1 (by omega),
    antichain_of_prime hp⟩, h4, hp⟩

lemma six_facts [IsCyclic G] (h6 : Nat.card G = 6) :
    Good G ∧ ∃ H K : Subgroup G, Nat.card H = 2 ∧ Nat.card K = 3 ∧ ¬ H ≤ K ∧ ¬ K ≤ H ∧
      Proper G = {H, K} := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨H, hH⟩ := cyclic_exists (G := G) 2 (by rw [h6]; norm_num)
  obtain ⟨K, hK⟩ := cyclic_exists (G := G) 3 (by rw [h6]; norm_num)
  have hHK : ¬ H ≤ K := fun h => by
    have := Subgroup.card_dvd_of_le h; rw [hH, hK] at this; omega
  have hKH : ¬ K ≤ H := fun h => by
    have := Subgroup.card_dvd_of_le h; rw [hH, hK] at this; omega
  have hP : Proper G = {H, K} := by
    ext L
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hL
      rw [mem_proper_iff] at hL
      have hd := Subgroup.card_subgroup_dvd_card L
      rw [h6] at hd hL
      have hle := Nat.le_of_dvd (by norm_num) hd
      have hpos : 0 < Nat.card L := Nat.card_pos
      have : Nat.card L = 2 ∨ Nat.card L = 3 := by
        interval_cases h : Nat.card L <;> omega
      rcases this with h | h
      · exact Or.inl (cyclic_unique L H (by rw [h, hH]))
      · exact Or.inr (cyclic_unique L K (by rw [h, hK]))
    · rintro (rfl | rfl)
      · rw [mem_proper_iff, hH, h6]; omega
      · rw [mem_proper_iff, hK, h6]; omega
  have hne : H ≠ K := fun h => hHK h.le
  refine ⟨⟨?_, ?_⟩, H, K, hH, hK, hHK, hKH, hP⟩
  · rw [hP]; exact Set.nontrivial_pair hne
  · refine antichain_of_prime fun L hL => ?_
    rw [hP] at hL
    rcases hL with rfl | rfl
    · rw [hH]; exact Nat.prime_two
    · rw [hK]; exact Nat.prime_three

lemma prime_power_facts [IsCyclic G] (p k : ℕ) (hp : p.Prime) (hG : Nat.card G = p ^ k) :
    (∀ i ≤ k, ∃! H : Subgroup G, Nat.card H = p ^ i) ∧
    (∀ (H K : Subgroup G) (i j : ℕ), Nat.card H = p ^ i → Nat.card K = p ^ j → i ≤ j → H ≤ K) ∧
    (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧
    (IsAntichain (· ≤ ·) (Proper G) → (Proper G).Subsingleton) ∧
    ¬ Good G ∧ (k = 0 → Proper G = ∅) ∧ (k = 1 → Proper G = ∅) ∧ (k = 2 → (Proper G).ncard = 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have h1 : ∀ i ≤ k, ∃! H : Subgroup G, Nat.card H = p ^ i := by
    intro i hi
    obtain ⟨H, hH⟩ := cyclic_exists (G := G) (p ^ i) (by rw [hG]; exact pow_dvd_pow p hi)
    exact ⟨H, hH, fun K hK => cyclic_unique K H (by rw [hK, hH])⟩
  have h2 : ∀ (H K : Subgroup G) (i j : ℕ), Nat.card H = p ^ i → Nat.card K = p ^ j → i ≤ j →
      H ≤ K := by
    intro H K i j hH hK hij
    have : IsCyclic K := inferInstance
    obtain ⟨L, hL⟩ := cyclic_exists (G := K) (p ^ i) (by rw [hK]; exact pow_dvd_pow p hij)
    have e : L.map K.subtype = H := by
      apply cyclic_unique
      rw [Subgroup.card_map_of_injective K.subtype_injective, hL, hH]
    rw [← e]; exact Subgroup.map_subtype_le L
  have hcard : ∀ H : Subgroup G, ∃ i ≤ k, Nat.card H = p ^ i := by
    intro H
    have hd := Subgroup.card_subgroup_dvd_card H
    rw [hG] at hd
    exact (Nat.dvd_prime_pow hp).1 hd
  have h3 : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H := by
    intro H K
    obtain ⟨i, -, hi⟩ := hcard H
    obtain ⟨j, -, hj⟩ := hcard K
    rcases le_total i j with h | h
    · exact Or.inl (h2 H K i j hi hj h)
    · exact Or.inr (h2 K H j i hj hi h)
  have h4 : IsAntichain (· ≤ ·) (Proper G) → (Proper G).Subsingleton := by
    intro ha H hH K hK
    by_contra hne
    rcases h3 H K with h | h
    · exact ha hH hK hne h
    · exact ha hK hH (Ne.symm hne) h
  have hsmall : k ≤ 1 → Proper G = ∅ := by
    intro hk
    ext H
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hH
    rw [mem_proper_iff] at hH
    obtain ⟨i, hi, e⟩ := hcard H
    rw [e, hG] at hH
    have : i = 0 ∨ i = k := by omega
    rcases this with rfl | rfl
    · exact hH.1 (pow_zero p)
    · exact hH.2 rfl
  refine ⟨h1, h2, h3, h4, fun h => h.1.not_subsingleton (h4 h.2), fun h => hsmall (by omega),
    fun h => hsmall (by omega), fun hk => ?_⟩
  obtain ⟨H, hH, huniq⟩ := h1 1 (by omega)
  rw [Set.ncard_eq_one]
  refine ⟨H, ?_⟩
  have hlt1 : p ^ 1 ≠ 1 := by rw [pow_one]; exact hp.one_lt.ne'
  have hlt2 : p ^ 1 ≠ p ^ 2 := fun h => by
    have := Nat.pow_right_injective hp.two_le h; omega
  ext L
  constructor
  · intro hL
    rw [mem_proper_iff] at hL
    obtain ⟨i, hi, e⟩ := hcard L
    rw [e, hG, hk] at hL
    have : i = 1 := by
      have : i ≠ 0 := fun h => hL.1 (by rw [h, pow_zero])
      have : i ≠ 2 := fun h => hL.2 (by rw [h])
      omega
    subst this
    exact huniq L e
  · rintro rfl
    rw [mem_proper_iff, hH, hG, hk]
    exact ⟨hlt1, hlt2⟩

end Five

/-- x.grp.order.poset.05.solution -/
theorem poset05 :
    -- (a) V4 has the property: three subgroups of order 2
    (Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧ Good (Multiplicative (ZMod 2 × ZMod 2)) ∧
      (Proper (Multiplicative (ZMod 2 × ZMod 2))).ncard = 3 ∧
      ∀ H ∈ Proper (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = 2) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 4 → Proper G = ∅ ∧ ¬ Good G) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G = 4 → IsCyclic G → (Proper G).ncard = 1) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 4 → Good G →
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    -- (b)
    (∀ (P : Type u) [PartialOrder P], (∀ x : P, IsMax x ∧ IsMin x) ↔
      IsAntichain (· ≤ ·) (Set.univ : Set P)) ∧
    ((Proper (Multiplicative (ZMod 2 × ZMod 2))).Nonempty ∧
      IsAntichain (· ≤ ·) (Proper (Multiplicative (ZMod 2 × ZMod 2)))) ∧
    -- (c)
    (∀ (G : Type u) [Group G] [IsCyclic G], Nat.card G = 6 → Good G ∧
      ∃ H K : Subgroup G, Nat.card H = 2 ∧ Nat.card K = 3 ∧ ¬ H ≤ K ∧ ¬ K ≤ H ∧
        Proper G = {H, K}) ∧
    (Good (Equiv.Perm (Fin 3)) ∧ (Proper (Equiv.Perm (Fin 3))).ncard = 4 ∧
      ∀ H ∈ Proper (Equiv.Perm (Fin 3)), (Nat.card H).Prime) ∧
    (∀ (G : Type u) [Group G] [IsCyclic G] (p k : ℕ), p.Prime → Nat.card G = p ^ k →
      (∀ i ≤ k, ∃! H : Subgroup G, Nat.card H = p ^ i) ∧
      (∀ (H K : Subgroup G) (i j : ℕ), Nat.card H = p ^ i → Nat.card K = p ^ j → i ≤ j → H ≤ K) ∧
      (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧
      (IsAntichain (· ≤ ·) (Proper G) → (Proper G).Subsingleton) ∧
      ¬ Good G ∧ (k = 0 → Proper G = ∅) ∧ (k = 1 → Proper G = ∅) ∧
      (k = 2 → (Proper G).ncard = 1)) := by
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hk : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) := inferInstance
  have V := klein_facts (G := Multiplicative (ZMod 2 × ZMod 2))
  have small : ∀ (G : Type u) [Group G] [Finite G], Nat.card G < 4 → Proper G = ∅ ∧ ¬ Good G := by
    intro G _ _ h
    have e := proper_empty_of_small h
    refine ⟨e, fun hg => ?_⟩
    have := hg.1.nonempty
    rw [e] at this
    exact Set.not_nonempty_empty this
  refine ⟨⟨hcard, V⟩, small, fun G _ _ h _ => cyclic_four h, ?_, ?_,
    ⟨V.1.1.nonempty, V.1.2⟩, fun G _ _ h => six_facts h, s3_facts,
    fun G _ _ p k hp h => prime_power_facts p k hp h⟩
  · intro G _ _ h hg
    have h4 : Nat.card G = 4 := by
      by_contra hne
      exact (small G (by omega)).2 hg
    have hc : ¬ IsCyclic G := by
      intro hc
      have := cyclic_four (G := G) h4
      obtain ⟨H, hH⟩ := Set.ncard_eq_one.1 this
      have := hg.1
      rw [hH] at this
      exact Set.not_nontrivial_singleton this
    have := order_four_klein h4 hc
    exact IsKleinFour.nonempty_mulEquiv
  · intro P _
    constructor
    · intro h x _ y _ hne hle
      exact hne (le_antisymm hle ((h x).1 hle))
    · intro h x
      constructor
      · intro y hxy
        by_cases e : x = y
        · exact e ▸ le_rfl
        · exact absurd hxy (h trivial trivial e)
      · intro y hyx
        by_cases e : y = x
        · exact e ▸ le_rfl
        · exact absurd hyx (h trivial trivial e)

/-! ### Exercise 11 -/

/-- x.grp.order.poset.11.solution -/
theorem poset11 (G : Type u) [Group G] :
    (∃ M : Subgroup G, M ≠ ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M) ↔
      IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ Nat.card G = p ^ k := by
  constructor
  · rintro ⟨M, hM, hmax⟩
    obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hM)
    have htop : Subgroup.zpowers g = ⊤ := by
      by_contra h
      exact hg (hmax _ h (Subgroup.mem_zpowers g))
    have hcyc : IsCyclic G := ⟨g, fun x => show x ∈ Subgroup.zpowers g by rw [htop]; trivial⟩
    refine ⟨hcyc, ?_⟩
    have hmem : ∀ a : ℕ, g ∉ Subgroup.zpowers (g ^ a) → g ^ a ∈ M := by
      intro a h
      exact hmax _ (fun e => h (by rw [e]; trivial)) (Subgroup.mem_zpowers _)
    have hcop : ∀ a b : ℕ, Nat.Coprime a b → g ^ a ∈ M → g ^ b ∈ M → g ∈ M := by
      intro a b hab ha hb
      have key : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
        have e := Nat.gcd_eq_gcd_ab a b
        rw [hab] at e
        rw [← zpow_natCast g a, ← zpow_natCast g b, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e]
        simp
      rw [key]
      exact mul_mem (zpow_mem ha _) (zpow_mem hb _)
    have hno : ∀ a : ℕ, g ∈ Subgroup.zpowers (g ^ a) → ∃ m : ℤ, g ^ ((a : ℤ) * m - 1) = 1 := by
      intro a h
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
      exact ⟨m, by rw [zpow_sub, zpow_mul, zpow_natCast, hm, zpow_one, mul_inv_cancel]⟩
    have hfin : orderOf g ≠ 0 := by
      intro h0
      have notin : ∀ a : ℕ, 2 ≤ a → g ∉ Subgroup.zpowers (g ^ a) := by
        intro a ha h
        obtain ⟨m, hm⟩ := hno a h
        rw [← orderOf_dvd_iff_zpow_eq_one, h0] at hm
        have e : (a : ℤ) * m = 1 := by
          have := zero_dvd_iff.1 hm; omega
        have := Int.eq_one_of_mul_eq_one_right (by positivity) e
        omega
      exact hg (hcop 2 3 (by norm_num) (hmem 2 (notin 2 le_rfl)) (hmem 3 (notin 3 (by norm_num))))
    have hcard : Nat.card G = orderOf g := by
      rw [← Nat.card_zpowers, htop, Subgroup.card_top]
    have hne1 : orderOf g ≠ 1 := by
      intro h
      rw [orderOf_eq_one_iff] at h
      exact hg (h ▸ one_mem M)
    have hprime : ∀ q : ℕ, q.Prime → q ∣ orderOf g → g ^ q ∈ M := by
      intro q hq hd
      apply hmem
      intro h
      obtain ⟨m, hm⟩ := hno q h
      rw [← orderOf_dvd_iff_zpow_eq_one] at hm
      have h1 : (q : ℤ) ∣ (q : ℤ) * m - 1 := (Int.natCast_dvd_natCast.2 hd).trans hm
      have h2 : (q : ℤ) ∣ 1 := by
        have := dvd_sub (dvd_mul_right (q : ℤ) m) h1
        simpa using this
      exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
    have hp := Nat.minFac_prime hne1
    have hpd := Nat.minFac_dvd (orderOf g)
    have huniq : ∀ {q : ℕ}, q.Prime → q ∣ orderOf g → q = (orderOf g).minFac := by
      intro q hq hqd
      by_contra hne
      exact hg (hcop q (orderOf g).minFac ((Nat.coprime_primes hq hp).2 hne)
        (hprime q hq hqd) (hprime _ hp hpd))
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hfin huniq
    refine ⟨(orderOf g).minFac, (orderOf g).primeFactorsList.length, hp, ?_, hcard.trans hpow⟩
    rcases Nat.eq_zero_or_pos (orderOf g).primeFactorsList.length with h | h
    · rw [h, pow_zero] at hpow
      exact absurd hpow hne1
    · exact h
  · rintro ⟨hcyc, p, k, hp, hk, hG⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    obtain ⟨M, hM⟩ := cyclic_exists (G := G) (p ^ (k - 1)) (by rw [hG]; exact pow_dvd_pow p (by omega))
    have facts := (prime_power_facts (G := G) p k hp hG).2.1
    refine ⟨M, fun h => ?_, fun H hH => ?_⟩
    · rw [h, Subgroup.card_top, hG] at hM
      have := Nat.pow_right_injective hp.two_le hM
      omega
    · have hd := Subgroup.card_subgroup_dvd_card H
      rw [hG] at hd
      obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).1 hd
      have : i ≠ k := by
        rintro rfl
        exact hH (Subgroup.eq_top_of_card_eq H (e.trans hG.symm))
      exact facts H M i (k - 1) e hM (by omega)

/-! ### Exercise 12 -/

/-- A minimal element of the poset of non-trivial subgroups. -/
def MinSub {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  H ≠ ⊥ ∧ ∀ K : Subgroup G, K ≠ ⊥ → K ≤ H → K = H

lemma minsub_prime {G : Type u} [Group G] (H : Subgroup G) (h : MinSub H) :
    IsCyclic H ∧ (Nat.card H).Prime := by
  obtain ⟨y, hy⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h.1
  obtain ⟨x, hxH, hx⟩ : ∃ x : G, x ∈ H ∧ x ≠ 1 := ⟨y, y.2, by simpa using hy⟩
  have gen : ∀ z : G, z ∈ H → z ≠ 1 → Subgroup.zpowers z = H := fun z hz hz1 =>
    h.2 _ (fun e => hz1 (Subgroup.zpowers_eq_bot.1 e)) (Subgroup.zpowers_le.2 hz)
  have hfin : orderOf x ≠ 0 := by
    intro h0
    have h2 : x ^ 2 ≠ 1 := fun e => by
      have := orderOf_dvd_of_pow_eq_one e
      rw [h0] at this; simp at this
    have e := gen (x ^ 2) (pow_mem hxH 2) h2
    rw [← e] at hxH
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hxH
    have : x ^ ((2 : ℤ) * m - 1) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_ofNat, hm, zpow_one, mul_inv_cancel]
    rw [← orderOf_dvd_iff_zpow_eq_one, h0] at this
    have := zero_dvd_iff.1 this
    omega
  have hne1 : orderOf x ≠ 1 := fun e => hx (orderOf_eq_one_iff.1 e)
  have hp := Nat.minFac_prime hne1
  have hd := Nat.minFac_dvd (orderOf x)
  have ho : orderOf (x ^ (orderOf x / (orderOf x).minFac)) = (orderOf x).minFac :=
    orderOf_pow_orderOf_div hfin hd
  have hz1 : x ^ (orderOf x / (orderOf x).minFac) ≠ 1 := fun e => by
    rw [e, orderOf_one] at ho
    exact hp.one_lt.ne ho
  have e := gen _ (pow_mem hxH _) hz1
  have hc : Nat.card H = (orderOf x).minFac := by rw [← e, Nat.card_zpowers, ho]
  have : Fact (Nat.card H).Prime := ⟨hc ▸ hp⟩
  exact ⟨isCyclic_of_prime_card rfl, hc ▸ hp⟩

lemma prime_minsub {G : Type u} [Group G] (H : Subgroup G) (h : (Nat.card H).Prime) : MinSub H := by
  have : Finite H := Nat.finite_of_card_ne_zero h.ne_zero
  refine ⟨fun e => h.ne_one (Subgroup.card_eq_one.2 e), fun K hK hle => ?_⟩
  have hd := Subgroup.card_dvd_of_le hle
  rcases (Nat.dvd_prime h).1 hd with e | e
  · exact absurd (Subgroup.card_eq_one.1 e) hK
  · have : (K : Set G) = (H : Set G) := by
      have hf : (H : Set G).Finite := Set.toFinite (H : Set G)
      refine Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.2 hle) ?_ hf
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact e.ge
    exact SetLike.coe_injective this

/-- x.grp.order.poset.12.solution -/
theorem poset12 :
    (∀ (G : Type u) [Group G] (H : Subgroup G), MinSub H → IsCyclic H ∧ (Nat.card H).Prime) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G), (Nat.card H).Prime → MinSub H) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → ∃ K : AddSubgroup ℤ, K ≠ ⊥ ∧ K < H) ∧
    (∀ (G : Type u) [Group G] [Finite G] [Nontrivial G],
      ∃ H : Subgroup G, (Nat.card H).Prime) ∧
    (∀ (G : Type u) [Group G] [Nontrivial G], (∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) →
      IsCyclic G ∧ (Nat.card G).Prime) := by
  refine ⟨fun G _ H => minsub_prime H, fun G _ H => prime_minsub H, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨⟨n, hnH⟩, hn'⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).1 hH
    have hn : n ≠ 0 := by simpa using hn'
    refine ⟨AddSubgroup.closure {2 * n}, ?_, ?_⟩
    · intro h
      have : (2 * n : ℤ) ∈ AddSubgroup.closure {2 * n} := AddSubgroup.subset_closure rfl
      rw [h, AddSubgroup.mem_bot] at this
      omega
    · refine lt_of_le_of_ne ?_ ?_
      · rw [AddSubgroup.closure_le, Set.singleton_subset_iff]
        have := AddSubgroup.zsmul_mem H hnH 2
        simpa using this
      · intro h
        have : n ∈ AddSubgroup.closure {2 * n} := by
          rw [h]; exact hnH
        obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.1 this
        rw [smul_eq_mul] at hm
        have : (m * 2 - 1) * n = 0 := by linear_combination hm
        rcases mul_eq_zero.1 this with h | h
        · omega
        · exact hn h
  · intro G _ _ _
    have h1 : Nat.card G ≠ 1 := (Finite.one_lt_card (α := G)).ne'
    have hp := Nat.minFac_prime h1
    have : Fact (Nat.card G).minFac.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) (Nat.card G).minFac
      (Nat.minFac_dvd _)
    exact ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, hx]; exact hp⟩
  · intro G _ _ h
    have hm : MinSub (⊤ : Subgroup G) := by
      refine ⟨top_ne_bot, fun K hK _ => ?_⟩
      exact (h K).resolve_left hK
    obtain ⟨hc, hp⟩ := minsub_prime _ hm
    rw [Subgroup.card_top] at hp
    exact ⟨isCyclic_of_surjective _ (Subgroup.topEquiv (G := G)).surjective, hp⟩

/-! ### Exercise 6 -/

/-- x.grp.order.poset.06.solution -/
theorem poset06 :
    -- step (3) fails in Z with one further point
    (let P := ℤ ⊕ Unit
     (∃! m : P, IsMax m) ∧ (∀ m : P, IsMax m → ¬ IsTop m) ∧
      {y : P | Sum.inl 0 ≤ y} = Sum.inl '' {n : ℤ | 0 ≤ n} ∧
      ¬ ∃ y : {y : P // Sum.inl 0 ≤ y}, IsMax y) ∧
    -- steps (2), (4) and (5) to (6)
    (∀ (P : Type u) [PartialOrder P] (x : P), x ∈ {y : P | x ≤ y}) ∧
    (∀ (P : Type u) [PartialOrder P] (x : P) (y : {y : P // x ≤ y}), IsMax y → IsMax (y : P)) ∧
    (∀ (P : Type u) [PartialOrder P] (m : P), (∀ z : P, IsMax z → z = m) →
      (∀ x : P, ∃ y : {y : P // x ≤ y}, IsMax y) → IsTop m) ∧
    -- finite posets
    (∀ (P : Type u) [PartialOrder P] [Finite P] (m : P), IsMax m → (∀ z : P, IsMax z → z = m) →
      (∀ x : P, ∃ y : {y : P // x ≤ y}, IsMax y) ∧ IsTop m) := by
  have step4 : ∀ (P : Type u) [PartialOrder P] (x : P) (y : {y : P // x ≤ y}), IsMax y →
      IsMax (y : P) := by
    intro P _ x y hy z hz
    exact hy (b := ⟨z, y.2.trans hz⟩) hz
  have concl : ∀ (P : Type u) [PartialOrder P] (m : P), (∀ z : P, IsMax z → z = m) →
      (∀ x : P, ∃ y : {y : P // x ≤ y}, IsMax y) → IsTop m := by
    intro P _ m hu hex x
    obtain ⟨y, hy⟩ := hex x
    exact y.2.trans_eq (hu _ (step4 P x y hy))
  refine ⟨?_, fun P _ x => le_refl x, step4, concl, ?_⟩
  · intro P
    have hmaxω : IsMax (Sum.inr () : P) := by
      rintro (n | u) h
      · exact absurd h Sum.not_inr_le_inl
      · exact le_rfl
    have hinl : ∀ n : ℤ, ¬ IsMax (Sum.inl n : P) := by
      intro n h
      have : (Sum.inl (n + 1) : P) ≤ Sum.inl n := h (Sum.inl_le_inl_iff.2 (by omega))
      rw [Sum.inl_le_inl_iff] at this
      omega
    have huniq : ∀ m : P, IsMax m → m = Sum.inr () := by
      rintro (n | u) h
      · exact absurd h (hinl n)
      · rfl
    refine ⟨⟨_, hmaxω, huniq⟩, ?_, ?_, ?_⟩
    · intro m hm htop
      rw [huniq m hm] at htop
      exact Sum.not_inl_le_inr (htop (Sum.inl 0))
    · ext (n | u)
      · show (Sum.inl 0 : P) ≤ Sum.inl n ↔ Sum.inl n ∈ Sum.inl '' {n : ℤ | 0 ≤ n}
        rw [Sum.inl_le_inl_iff]
        exact ⟨fun h => ⟨n, h, rfl⟩, fun ⟨x, h, e⟩ => Sum.inl.inj e ▸ h⟩
      · simp
    · rintro ⟨⟨(n | u), hy⟩, h⟩
      · have h0 : (0 : ℤ) ≤ n := Sum.inl_le_inl_iff.1 hy
        have : (Sum.inl 0 : P) ≤ Sum.inl (n + 1) := Sum.inl_le_inl_iff.2 (by omega)
        have h' := h (b := ⟨Sum.inl (n + 1), this⟩)
          (show (Sum.inl n : P) ≤ Sum.inl (n + 1) from Sum.inl_le_inl_iff.2 (by omega))
        have : (Sum.inl (n + 1) : P) ≤ Sum.inl n := h'
        rw [Sum.inl_le_inl_iff] at this
        omega
      · exact Sum.not_inl_le_inr hy
  · intro P _ _ m hm hu
    have hex : ∀ x : P, ∃ y : {y : P // x ≤ y}, IsMax y := by
      intro x
      have : Nonempty {y : P // x ≤ y} := ⟨⟨x, le_rfl⟩⟩
      obtain ⟨y, -, hy⟩ := (Set.finite_univ (α := {y : P // x ≤ y})).exists_maximal
        Set.univ_nonempty
      exact ⟨y, fun z hz => hy (Set.mem_univ z) hz⟩
    exact ⟨hex, concl P m hu hex⟩

/-! ### Exercise 7 -/

lemma union_two {G : Type u} [Group G] (H K : Subgroup G) (h : (H : Set G) ∪ (K : Set G) = Set.univ) :
    H = ⊤ ∨ K = ⊤ := by
  by_contra hc
  push Not at hc
  have hHK : ¬ H ≤ K := by
    intro hle
    apply hc.2
    rw [eq_top_iff]
    intro g _
    have : g ∈ (H : Set G) ∪ K := h ▸ Set.mem_univ g
    rcases this with hg | hg
    · exact hle hg
    · exact hg
  have hKH : ¬ K ≤ H := by
    intro hle
    apply hc.1
    rw [eq_top_iff]
    intro g _
    have : g ∈ (H : Set G) ∪ K := h ▸ Set.mem_univ g
    rcases this with hg | hg
    · exact hg
    · exact hle hg
  obtain ⟨a, haH, haK⟩ := not_le_iff_exists_mem_notMem.1 hHK
  obtain ⟨b, hbK, hbH⟩ := not_le_iff_exists_mem_notMem.1 hKH
  have : a * b ∈ (H : Set G) ∪ K := h ▸ Set.mem_univ _
  rcases this with hab | hab
  · apply hbH
    have := mul_mem (inv_mem haH) hab
    rwa [inv_mul_cancel_left] at this
  · apply haK
    have := mul_mem hab (inv_mem hbK)
    rwa [mul_inv_cancel_right] at this

lemma union_subgroup {G : Type u} [Group G] (H K L : Subgroup G) (h : (L : Set G) = (H : Set G) ∪ (K : Set G)) :
    H ≤ K ∨ K ≤ H := by
  have hH : H ≤ L := by
    intro x hx
    rw [← SetLike.mem_coe, h]; exact Or.inl hx
  have hK : K ≤ L := by
    intro x hx
    rw [← SetLike.mem_coe, h]; exact Or.inr hx
  have : (H.subgroupOf L : Set L) ∪ K.subgroupOf L = Set.univ := by
    ext ⟨x, hx⟩
    rw [← SetLike.mem_coe, h] at hx
    simpa [Subgroup.mem_subgroupOf] using hx
  rcases union_two _ _ this with e | e
  · rw [Subgroup.subgroupOf_eq_top] at e
    exact Or.inr (hK.trans e)
  · rw [Subgroup.subgroupOf_eq_top] at e
    exact Or.inl (hH.trans e)

/-- x.grp.order.poset.07.solution -/
theorem poset07 :
    -- the proof of lines A to F
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H ≠ ⊤ → K ≠ ⊤ → (H : Set G) ∪ (K : Set G) ≠ Set.univ) ∧
    -- line G is false
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ (K : Set G)) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = 2 ∧ Nat.card K = 2 ∧
      ¬ ∃ L : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), (L : Set (Multiplicative (ZMod 2 × ZMod 2))) = (H : Set _) ∪ (K : Set _)) ∧
    -- line H is false
    (∀ (G : Type u) [Group G] (H : Subgroup G), (1 : G) ∈ H) ∧
    -- a union of two subgroups is a subgroup only if one contains the other
    (∀ (G : Type u) [Group G] (H K L : Subgroup G), (L : Set G) = (H : Set G) ∪ (K : Set G) →
      H ≤ K ∨ K ≤ H) ∧
    -- the supremum is the generated subgroup, and it is the union only in that case
    (∀ (G : Type u) [Group G] (H K : Subgroup G),
      IsLUB {H, K} (Subgroup.closure ((H : Set G) ∪ (K : Set G))) ∧
      ((Subgroup.closure ((H : Set G) ∪ (K : Set G)) : Set G) = (H : Set G) ∪ (K : Set G) →
        H ≤ K ∨ K ≤ H)) ∧
    -- in V4, any two distinct subgroups of order 2
    (∀ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = 2 → Nat.card K = 2 → H ≠ K →
      ¬ ∃ L : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
        (L : Set (Multiplicative (ZMod 2 × ZMod 2))) = (H : Set _) ∪ (K : Set _)) ∧
    -- lines B to F, in order, under the supposition of line A
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H ≠ ⊤ → K ≠ ⊤ →
      (H : Set G) ∪ (K : Set G) = Set.univ →
      -- B
      (¬ H ≤ K ∧ ¬ K ≤ H) ∧
      -- C, from B
      ((¬ H ≤ K ∧ ¬ K ≤ H) → ∃ h ∈ H, ∃ k ∈ K, h ∉ K ∧ k ∉ H) ∧
      -- D, E and F, for the elements chosen in C
      (∀ h ∈ H, ∀ k ∈ K, h ∉ K → k ∉ H →
        (h * k ∈ H ∨ h * k ∈ K) ∧
        (h * k ∈ H → k = h⁻¹ * (h * k) ∧ k ∈ H ∧ False) ∧
        (h * k ∈ K → h = (h * k) * k⁻¹ ∧ h ∈ K ∧ False))) := by
  have V : ∃ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = 2 ∧ Nat.card K = 2 ∧
      ¬ ∃ L : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), (L : Set (Multiplicative (ZMod 2 × ZMod 2))) = (H : Set _) ∪ (K : Set _) := by
    have hk : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) := inferInstance
    obtain ⟨hg, -, h2⟩ := klein_facts (G := Multiplicative (ZMod 2 × ZMod 2))
    obtain ⟨H, hH, K, hK, hne⟩ := hg.1
    refine ⟨H, K, h2 H hH, h2 K hK, fun ⟨L, hL⟩ => ?_⟩
    rcases union_subgroup H K L hL with h | h
    · exact hg.2 hH hK hne h
    · exact hg.2 hK hH (Ne.symm hne) h
  refine ⟨fun G _ H K hH hK h => ?_, fun h => ?_, V, fun G _ H => one_mem H,
    fun G _ H K L h => union_subgroup H K L h, fun G _ H K => ⟨?_, fun h => union_subgroup H K _ h⟩,
    fun H K hH hK hne ⟨L, hL⟩ => ?_, fun G _ H K hH hK hu => ?_⟩
  · exact (union_two H K h).elim hH hK
  · obtain ⟨H, K, -, -, hn⟩ := V
    exact hn (h _ H K)
  · have e : Subgroup.closure ((H : Set G) ∪ (K : Set G)) = H ⊔ K :=
      (Subgroup.sup_eq_closure H K).symm
    rw [e]; exact isLUB_pair
  · rcases union_subgroup H K L hL with h | h
    · exact hne (Subgroup.eq_of_le_of_card_ge h (by omega))
    · exact hne (Subgroup.eq_of_le_of_card_ge h (by omega)).symm
  · have hHK : ¬ H ≤ K := by
      intro hle
      rw [Set.union_eq_right.2 (show (H : Set G) ⊆ K from hle)] at hu
      exact hK (SetLike.coe_injective (hu.trans Subgroup.coe_top.symm))
    have hKH : ¬ K ≤ H := by
      intro hle
      rw [Set.union_eq_left.2 (show (K : Set G) ⊆ H from hle)] at hu
      exact hH (SetLike.coe_injective (hu.trans Subgroup.coe_top.symm))
    refine ⟨⟨hHK, hKH⟩, fun ⟨h1, h2⟩ => ?_, fun a ha b hb haK hbH => ⟨?_, fun hab => ?_, fun hab => ?_⟩⟩
    · obtain ⟨a, haH, haK⟩ := not_le_iff_exists_mem_notMem.1 h1
      obtain ⟨b, hbK, hbH⟩ := not_le_iff_exists_mem_notMem.1 h2
      exact ⟨a, haH, b, hbK, haK, hbH⟩
    · have : a * b ∈ (H : Set G) ∪ K := hu ▸ Set.mem_univ _
      exact this
    · have e : b = a⁻¹ * (a * b) := (inv_mul_cancel_left a b).symm
      have m : b ∈ H := e ▸ mul_mem (inv_mem ha) hab
      exact ⟨e, m, hbH m⟩
    · have e : a = a * b * b⁻¹ := (mul_inv_cancel_right a b).symm
      have m : a ∈ K := e ▸ mul_mem hab (inv_mem hb)
      exact ⟨e, m, haK m⟩

/-! ### Exercise 8 -/

/-- x.grp.order.poset.08.solution -/
theorem poset08 (G : Type u) [Group G] (H K : Subgroup G) :
    Subgroup.closure ((H : Set G) ∪ (K : Set G)) = sInf {L : Subgroup G | (H : Set G) ∪ (K : Set G) ⊆ L} ∧
    (∀ L : Subgroup G, H ≤ L → K ≤ L → Subgroup.closure ((H : Set G) ∪ (K : Set G)) ≤ L) ∧
    IsLUB {H, K} (Subgroup.closure ((H : Set G) ∪ (K : Set G))) ∧
    ((H ⊓ K : Subgroup G) : Set G) = (H : Set G) ∩ K ∧
    IsGLB {H, K} (H ⊓ K) ∧
    ((Subgroup.closure ((H : Set G) ∪ (K : Set G)) : Set G) = (H : Set G) ∪ (K : Set G) ↔ H ≤ K ∨ K ≤ H) := by
  have hle : ∀ L : Subgroup G, H ≤ L → K ≤ L → Subgroup.closure ((H : Set G) ∪ (K : Set G)) ≤ L :=
    fun L h1 h2 => (Subgroup.closure_le L).2 (Set.union_subset h1 h2)
  have hH : H ≤ Subgroup.closure ((H : Set G) ∪ (K : Set G)) :=
    fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hK : K ≤ Subgroup.closure ((H : Set G) ∪ (K : Set G)) :=
    fun x hx => Subgroup.subset_closure (Or.inr hx)
  refine ⟨rfl, hle, ?_, rfl, isGLB_pair, ?_⟩
  · have e : Subgroup.closure ((H : Set G) ∪ (K : Set G)) = H ⊔ K :=
      le_antisymm (hle _ le_sup_left le_sup_right) (sup_le hH hK)
    rw [e]; exact isLUB_pair
  · constructor
    · intro h
      exact union_subgroup H K _ h
    · rintro (h | h)
      · have e : (H : Set G) ∪ (K : Set G) = K := Set.union_eq_right.2 h
        rw [e, Subgroup.closure_eq]
      · have e : (H : Set G) ∪ (K : Set G) = H := Set.union_eq_left.2 h
        rw [e, Subgroup.closure_eq]

/-! ### Exercise 9 -/

/-- x.grp.order.poset.09.solution -/
theorem poset09 (P : Type u) :
    (∀ le : P → P → Prop, IsPartialOrder P le → IsStrictOrder P (fun x y => le x y ∧ x ≠ y)) ∧
    (∀ lt : P → P → Prop, IsStrictOrder P lt → IsPartialOrder P (fun x y => lt x y ∨ x = y)) ∧
    ∃ e : {le : P → P → Prop // IsPartialOrder P le} ≃ {lt : P → P → Prop // IsStrictOrder P lt},
      (∀ le x y, (e le).1 x y ↔ le.1 x y ∧ x ≠ y) ∧
      (∀ lt x y, (e.symm lt).1 x y ↔ lt.1 x y ∨ x = y) := by
  have a : ∀ le : P → P → Prop, IsPartialOrder P le →
      IsStrictOrder P (fun x y => le x y ∧ x ≠ y) := by
    intro le h
    refine { irrefl := fun x hx => hx.2 rfl, trans := fun x y z hxy hyz => ?_ }
    refine ⟨h.trans _ _ _ hxy.1 hyz.1, fun e => ?_⟩
    subst e
    exact hxy.2 (h.antisymm _ _ hxy.1 hyz.1)
  have b : ∀ lt : P → P → Prop, IsStrictOrder P lt →
      IsPartialOrder P (fun x y => lt x y ∨ x = y) := by
    intro lt h
    refine { refl := fun x => Or.inr rfl, trans := fun x y z hxy hyz => ?_,
             antisymm := fun x y hxy hyx => ?_ }
    · rcases hxy with hxy | rfl
      · rcases hyz with hyz | rfl
        · exact Or.inl (h.trans _ _ _ hxy hyz)
        · exact Or.inl hxy
      · exact hyz
    · rcases hxy with hxy | e
      · rcases hyx with hyx | e
        · exact absurd (h.trans _ _ _ hxy hyx) (h.irrefl x)
        · exact e.symm
      · exact e
  refine ⟨a, b, ⟨fun le => ⟨_, a le.1 le.2⟩, fun lt => ⟨_, b lt.1 lt.2⟩, ?_, ?_⟩,
    fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  · rintro ⟨le, h⟩
    apply Subtype.ext
    funext x y
    apply propext
    change (le x y ∧ x ≠ y) ∨ x = y ↔ le x y
    constructor
    · rintro (h1 | rfl)
      · exact h1.1
      · exact h.refl x
    · intro h1
      by_cases e : x = y
      · exact Or.inr e
      · exact Or.inl ⟨h1, e⟩
  · rintro ⟨lt, h⟩
    apply Subtype.ext
    funext x y
    apply propext
    change (lt x y ∨ x = y) ∧ x ≠ y ↔ lt x y
    constructor
    · rintro ⟨h1 | e, h2⟩
      · exact h1
      · exact absurd e h2
    · intro h1
      exact ⟨Or.inl h1, fun e => h.irrefl x (e ▸ h1)⟩

/-! ### Exercise 10 -/

/-- Position of the pair (i, j), i ≠ j, among the off-diagonal pairs. -/
def pos (n i j : ℕ) : ℕ := (n - 1) * i + if j < i then j else j - 1

/-- The reflexive relation coded by the off-diagonal bits of m. -/
def bit (n m i j : ℕ) : Bool := i == j || m.testBit (pos n i j)

def isPO (n m : ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    (!(bit n m i j && bit n m j i) || i == j) &&
    (List.range n).all fun k => !(bit n m i j && bit n m j k) || bit n m i k

def Rel (n m : ℕ) : Fin n → Fin n → Prop := fun i j => bit n m i.val j.val = true

lemma isPO_iff (n m : ℕ) : isPO n m = true ↔ IsPartialOrder (Fin n) (Rel n m) := by
  constructor
  · intro h
    simp only [isPO, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
    refine { refl := fun i => by simp [Rel, bit], trans := fun i j k h1 h2 => ?_,
             antisymm := fun i j h1 h2 => ?_ }
    · have := (h i.1 i.2 j.1 j.2).2 k.1 k.2
      unfold Rel at *
      rw [h1, h2] at this
      simpa using this
    · have := (h i.1 i.2 j.1 j.2).1
      unfold Rel at *
      rw [h1, h2] at this
      exact Fin.ext (by simpa using this)
  · intro h
    simp only [isPO, List.all_eq_true, List.mem_range, Bool.and_eq_true]
    intro i hi j hj
    constructor
    · cases h1 : bit n m i j <;> cases h2 : bit n m j i <;> simp
      have := h.antisymm ⟨i, hi⟩ ⟨j, hj⟩ h1 h2
      exact congrArg Fin.val this
    · intro k hk
      cases h1 : bit n m i j <;> cases h2 : bit n m j k <;> simp
      exact h.trans ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ h1 h2

lemma code_exists (n : ℕ) (hn : ∀ i j : Fin n, i ≠ j → pos n i j < n * (n - 1))
    (hinj : ∀ i j k l : Fin n, i ≠ j → k ≠ l → pos n i j = pos n k l → i = k ∧ j = l)
    (r : Fin n → Fin n → Prop) (hr : ∀ i, r i i) :
    ∃ m < 2 ^ (n * (n - 1)), Rel n m = r := by
  classical
  let f : Fin (n * (n - 1)) → Bool := fun t =>
    decide (∃ i j : Fin n, i ≠ j ∧ pos n i j = t.val ∧ r i j)
  refine ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f, ?_⟩
  funext i j
  apply propext
  unfold Rel bit
  by_cases e : i = j
  · subst e; simp [hr]
  · have e' : i.val ≠ j.val := fun h => e (Fin.ext h)
    rw [beq_false_of_ne e', Bool.false_or, Nat.testBit_ofBits, dif_pos (hn i j e)]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨k, l, hkl, h, hrkl⟩
      obtain ⟨rfl, rfl⟩ := hinj k l i j hkl e h
      exact hrkl
    · intro h
      exact ⟨i, j, e, rfl, h⟩

lemma rel_inj (n m m' : ℕ) (h : Rel n m = Rel n m') (hm : m < 2 ^ (n * (n - 1)))
    (hm' : m' < 2 ^ (n * (n - 1)))
    (hsurj : ∀ t < n * (n - 1), ∃ i j : Fin n, i ≠ j ∧ pos n i j = t) : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n * (n - 1)
  · obtain ⟨i, j, hij, e⟩ := hsurj t ht
    have := congrFun (congrFun h i) j
    have e' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [Rel, bit, beq_false_of_ne e', Bool.false_or, e] at this
    exact Bool.eq_iff_iff.2 (Iff.of_eq this)
  · have hle : 2 ^ (n * (n - 1)) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hle), Nat.testBit_lt_two_pow (hm'.trans_le hle)]

lemma labelled (n c : ℕ) (hn : ∀ i j : Fin n, i ≠ j → pos n i j < n * (n - 1))
    (hinj : ∀ i j k l : Fin n, i ≠ j → k ≠ l → pos n i j = pos n k l → i = k ∧ j = l)
    (hsurj : ∀ t < n * (n - 1), ∃ i j : Fin n, i ≠ j ∧ pos n i j = t)
    (hc : ((Finset.range (2 ^ (n * (n - 1)))).filter (fun m => isPO n m = true)).card = c) :
    Nat.card {r : Fin n → Fin n → Prop // IsPartialOrder (Fin n) r} = c := by
  let S := (Finset.range (2 ^ (n * (n - 1)))).filter (fun m => isPO n m = true)
  let f : S → {r : Fin n → Fin n → Prop // IsPartialOrder (Fin n) r} := fun m =>
    ⟨Rel n m.1, (isPO_iff n m.1).1 (Finset.mem_filter.1 m.2).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      exact rel_inj n _ _ (congrArg Subtype.val h)
        (Finset.mem_range.1 (Finset.mem_filter.1 a.2).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 b.2).1) hsurj
    · rintro ⟨r, hr⟩
      obtain ⟨m, hm, e⟩ := code_exists n hn hinj r hr.refl
      refine ⟨⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, ?_⟩⟩, Subtype.ext e⟩
      rw [isPO_iff, e]; exact hr
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hc

/-- The code of the relation m relabelled by the permutation s. -/
def relab (n m : ℕ) (s : List ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => (List.range n).foldl (fun acc j =>
    if i != j && bit n m (s.getD i 0) (s.getD j 0) then acc ||| (2 ^ pos n i j) else acc) acc) 0

def Iso {n : ℕ} (r s : Fin n → Fin n → Prop) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y)

lemma iso_classes (n c : ℕ) (hn : ∀ i j : Fin n, i ≠ j → pos n i j < n * (n - 1))
    (hinj : ∀ i j k l : Fin n, i ≠ j → k ≠ l → pos n i j = pos n k l → i = k ∧ j = l)
    (reps : Fin c → ℕ) (perms : List (List ℕ))
    (hPO : ∀ a, isPO n (reps a) = true)
    (hperm : ∀ s ∈ perms, ∃ e : Fin n ≃ Fin n, ∀ x, (e x).val = s.getD x.val 0)
    (hall : ∀ e : Fin n ≃ Fin n, ∃ s ∈ perms, ∀ x, (e x).val = s.getD x.val 0)
    (hrel : ∀ a, ∀ s ∈ perms, ∀ i j : Fin n,
      bit n (relab n (reps a) s) i j = bit n (reps a) (s.getD i 0) (s.getD j 0))
    (hcover : ∀ m < 2 ^ (n * (n - 1)), isPO n m = true → ∃ a, ∃ s ∈ perms, relab n (reps a) s = m)
    (hdist : ∀ a b, ∀ s ∈ perms,
      (∀ i j : Fin n, bit n (reps a) i j = bit n (reps b) (s.getD i 0) (s.getD j 0)) → a = b) :
    ∃ R : Fin c → (Fin n → Fin n → Prop), (∀ a, IsPartialOrder (Fin n) (R a)) ∧
      ∀ r : Fin n → Fin n → Prop, IsPartialOrder (Fin n) r → ∃! a, Iso r (R a) := by
  refine ⟨fun a => Rel n (reps a), fun a => (isPO_iff _ _).1 (hPO a), fun r hr => ?_⟩
  obtain ⟨m, hm, rfl⟩ := code_exists n hn hinj r hr.refl
  obtain ⟨a, s, hs, e⟩ := hcover m hm ((isPO_iff _ _).2 hr)
  obtain ⟨σ, hσ⟩ := hperm s hs
  have h1 : Iso (Rel n m) (Rel n (reps a)) := by
    refine ⟨σ, fun x y => ?_⟩
    unfold Rel
    rw [hσ, hσ, ← e, hrel a s hs]
  refine ⟨a, h1, fun b hb => ?_⟩
  obtain ⟨τ, hτ⟩ := hb
  obtain ⟨t, ht, htv⟩ := hall (σ.symm.trans τ)
  symm
  refine hdist a b t ht (fun i j => ?_)
  have h2 : ∀ x y, Rel n (reps a) x y ↔
      Rel n (reps b) ((σ.symm.trans τ) x) ((σ.symm.trans τ) y) := by
    intro x y
    have hxy : Rel n m (σ.symm x) (σ.symm y) ↔ Rel n (reps a) x y := by
      unfold Rel
      rw [← e, hrel a s hs, ← hσ, ← hσ]
      simp
    rw [← hxy, hτ]
    rfl
  have := h2 i j
  unfold Rel at this
  rw [htv, htv] at this
  exact Bool.eq_iff_iff.2 this

def perms3 : List (List ℕ) := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def perms4 : List (List ℕ) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

/-- Code of the reflexive relation with the listed strict pairs. -/
def code (n : ℕ) (l : List (ℕ × ℕ)) : ℕ := l.foldl (fun acc p => acc ||| 2 ^ pos n p.1 p.2) 0

def reps3 : Fin 5 → ℕ := fun a =>
  code 3 ([[], [(0,1)], [(0,1),(1,2),(0,2)], [(0,1),(0,2)], [(1,0),(2,0)]].getD a.val [])

def reps4 : Fin 16 → ℕ := fun a =>
  code 4 ([
    [],
    [(0,1)],
    [(0,1),(1,2),(0,2)],
    [(0,1),(0,2)],
    [(1,0),(2,0)],
    [(0,1),(2,3)],
    [(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)],
    [(0,1),(1,2),(0,2),(0,3)],
    [(0,1),(1,2),(0,2),(3,2)],
    [(0,1),(0,3),(1,2),(3,2),(0,2)],
    [(0,1),(1,2),(1,3),(0,2),(0,3)],
    [(0,2),(1,2),(2,3),(0,3),(1,3)],
    [(0,1),(0,2),(0,3)],
    [(1,0),(2,0),(3,0)],
    [(0,2),(1,2),(1,3)],
    [(0,2),(0,3),(1,2),(1,3)]].getD a.val [])

lemma cover3 : ∀ m < 2 ^ (3 * (3 - 1)), isPO 3 m = true →
    ∃ a, ∃ s ∈ perms3, relab 3 (reps3 a) s = m := by decide +kernel

def images4 : List ℕ := (List.finRange 16).flatMap fun a => perms4.map (relab 4 (reps4 a))

lemma cover4b :
    (List.range 4096).all (fun m => !(isPO 4 m) || images4.contains m) = true := by decide +kernel

lemma cover4 : ∀ m < 2 ^ (4 * (4 - 1)), isPO 4 m = true →
    ∃ a, ∃ s ∈ perms4, relab 4 (reps4 a) s = m := by
  intro m hm h
  have := List.all_eq_true.1 cover4b m (List.mem_range.2 (by simpa using hm))
  rw [h] at this
  simp only [Bool.not_true, Bool.false_or, List.contains_iff_mem, images4, List.mem_flatMap,
    List.mem_map] at this
  obtain ⟨a, -, s, hs, e⟩ := this
  exact ⟨a, s, hs, e⟩

lemma hperm3 : ∀ s ∈ perms3, ∃ e : Fin 3 ≃ Fin 3, ∀ x, (e x).val = s.getD x.val 0 := by
  have : ∀ s ∈ perms3, ∃ e : Fin 3 ≃ Fin 3, ∀ x, (e x).val = s.getD x.val 0 := by decide +kernel
  exact this

lemma hperm4 : ∀ s ∈ perms4, ∃ e : Fin 4 ≃ Fin 4, ∀ x, (e x).val = s.getD x.val 0 := by
  decide +kernel

lemma hall3 : ∀ e : Fin 3 ≃ Fin 3, ∃ s ∈ perms3, ∀ x, (e x).val = s.getD x.val 0 := by
  decide +kernel

lemma hall4 : ∀ e : Fin 4 ≃ Fin 4, ∃ s ∈ perms4, ∀ x, (e x).val = s.getD x.val 0 := by
  decide +kernel

/-- x.grp.order.poset.10.solution -/
theorem poset10 :
    Nat.card {r : Fin 2 → Fin 2 → Prop // IsPartialOrder (Fin 2) r} = 3 ∧
    Nat.card {r : Fin 3 → Fin 3 → Prop // IsPartialOrder (Fin 3) r} = 19 ∧
    (∃ R : Fin 5 → (Fin 3 → Fin 3 → Prop), (∀ a, IsPartialOrder (Fin 3) (R a)) ∧
      ∀ r : Fin 3 → Fin 3 → Prop, IsPartialOrder (Fin 3) r → ∃! a, Iso r (R a)) ∧
    (∃ R : Fin 16 → (Fin 4 → Fin 4 → Prop), (∀ a, IsPartialOrder (Fin 4) (R a)) ∧
      ∀ r : Fin 4 → Fin 4 → Prop, IsPartialOrder (Fin 4) r → ∃! a, Iso r (R a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact labelled 2 3 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact labelled 3 19 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact iso_classes 3 5 (by decide) (by decide) reps3 perms3 (by decide +kernel) hperm3 hall3
      (by decide +kernel) cover3 (by decide +kernel)
  · exact iso_classes 4 16 (by decide) (by decide) reps4 perms4 (by decide +kernel) hperm4 hall4
      (by decide +kernel) cover4 (by decide +kernel)

end Arche.Lessons.Sol.L2.B27
