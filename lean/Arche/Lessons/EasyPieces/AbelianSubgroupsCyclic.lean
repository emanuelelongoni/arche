import Mathlib

/-! Certificate of `grp.extensions.false-every-abelian-subgroup-cyclic-suffices.witness`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.AbelianSubgroupsCyclic

abbrev Q := QuaternionGroup 2
abbrev qi : Q := QuaternionGroup.a 1
abbrev qj : Q := QuaternionGroup.xa 0
abbrev qk : Q := QuaternionGroup.xa 1
abbrev qz : Q := QuaternionGroup.a 2

lemma card_Q : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma order_a1 : orderOf (QuaternionGroup.a 1 : Q) = 4 := by simp
lemma order_a2 : orderOf (QuaternionGroup.a 2 : Q) = 2 := by
  rw [QuaternionGroup.orderOf_a]; decide
lemma order_a3 : orderOf (QuaternionGroup.a 3 : Q) = 4 := by
  rw [QuaternionGroup.orderOf_a]; decide
lemma order_xa0 : orderOf (QuaternionGroup.xa 0 : Q) = 4 := by simp
lemma order_xa1 : orderOf (QuaternionGroup.xa 1 : Q) = 4 := by simp
lemma order_xa2 : orderOf (QuaternionGroup.xa 2 : Q) = 4 := by simp
lemma order_xa3 : orderOf (QuaternionGroup.xa 3 : Q) = 4 := by simp

lemma elements_Q (x : Q) :
    x = QuaternionGroup.a 0 ∨ x = QuaternionGroup.a 1 ∨ x = QuaternionGroup.a 2 ∨
    x = QuaternionGroup.a 3 ∨ x = QuaternionGroup.xa 0 ∨ x = QuaternionGroup.xa 1 ∨
    x = QuaternionGroup.xa 2 ∨ x = QuaternionGroup.xa 3 := by
  rcases x with i | i
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · fin_cases i
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

lemma involution_eq (x : Q) (hx : orderOf x = 2) : x = qz := by
  rcases elements_Q x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hx
  · simp at hx
  · rfl
  · rw [order_a3] at hx; norm_num at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx

lemma layer_order4_elements (x : Q) (hx : orderOf x = 4) :
    x = QuaternionGroup.a 1 ∨ x = QuaternionGroup.a 3 ∨
    x = QuaternionGroup.xa 0 ∨ x = QuaternionGroup.xa 1 ∨
    x = QuaternionGroup.xa 2 ∨ x = QuaternionGroup.xa 3 := by
  rcases elements_Q x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hx
  · exact Or.inl rfl
  · rw [order_a2] at hx; norm_num at hx
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

lemma inv_a1 : qi⁻¹ = QuaternionGroup.a 3 := by decide
lemma inv_a3 : (QuaternionGroup.a 3 : Q)⁻¹ = qi := by decide
lemma inv_xa0 : qj⁻¹ = QuaternionGroup.xa 2 := by decide
lemma inv_xa1 : qk⁻¹ = QuaternionGroup.xa 3 := by decide
lemma inv_xa2 : (QuaternionGroup.xa 2 : Q)⁻¹ = qj := by decide
lemma inv_xa3 : (QuaternionGroup.xa 3 : Q)⁻¹ = qk := by decide

lemma zpowers_order4_class (x : Q) (hx : orderOf x = 4) :
    Subgroup.zpowers x = Subgroup.zpowers qi ∨
    Subgroup.zpowers x = Subgroup.zpowers qj ∨
    Subgroup.zpowers x = Subgroup.zpowers qk := by
  rcases layer_order4_elements x hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · left; rw [← Subgroup.zpowers_inv, inv_a3]
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · right; rw [← Subgroup.zpowers_inv, inv_xa2]; exact Or.inl rfl
  · right; rw [← Subgroup.zpowers_inv, inv_xa3]; exact Or.inr rfl

lemma eq_zpowers_a2_of_card_two (H : Subgroup Q) (hcard : Nat.card H = 2) :
    H = Subgroup.zpowers qz := by
  have hne : H ≠ ⊥ := by
    intro hbot; rw [hbot, Subgroup.card_bot] at hcard; norm_num at hcard
  have hnt : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hne
  obtain ⟨x, hxH, hx1⟩ := Subgroup.exists_ne_one_of_nontrivial H
  have hdvd : orderOf x ∣ 2 := by
    simpa [hcard] using Subgroup.orderOf_dvd_natCard H hxH
  have hxne1 : orderOf x ≠ 1 := by
    intro ho
    exact hx1 (orderOf_eq_one_iff.mp ho)
  have hord : orderOf x = 2 := by
    have hcases := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (orderOf x) hdvd
    exact hcases.resolve_left hxne1
  have hx : x = qz := involution_eq x hord
  rw [hx] at hxH
  have hle : Subgroup.zpowers qz ≤ H :=
    (Subgroup.zpowers_le).mpr hxH
  have hcardle : Nat.card H ≤ Nat.card (Subgroup.zpowers qz) := by
    rw [Nat.card_zpowers, order_a2, hcard]
  exact (Subgroup.eq_of_le_of_card_ge hle hcardle).symm

lemma eq_class_of_card_four (H : Subgroup Q) (hcard : Nat.card H = 4) :
    H = Subgroup.zpowers qi ∨
    H = Subgroup.zpowers qj ∨
    H = Subgroup.zpowers qk := by
  have hex : ∃ g ∈ H, orderOf g = 4 := by
    by_contra h
    push Not at h
    have hle : H ≤ Subgroup.zpowers qz := by
      intro x hxH
      by_cases hx1 : x = 1
      · subst hx1
        exact Subgroup.one_mem _
      · have hdvd : orderOf x ∣ 4 := by
          simpa [hcard] using Subgroup.orderOf_dvd_natCard H hxH
        have hxne1 : orderOf x ≠ 1 := by
          intro ho
          exact hx1 (orderOf_eq_one_iff.mp ho)
        have hxne4 : orderOf x ≠ 4 := h x hxH
        have hpp : orderOf x ∣ 2 ^ 2 := by simpa using hdvd
        obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow (p := 2) (m := 2) Nat.prime_two).mp hpp
        have hk0 : k ≠ 0 := by
          intro hk0; apply hxne1; simp [hk, hk0]
        have hk2' : k ≠ 2 := by
          intro hk2'; apply hxne4; simp [hk, hk2']
        have hk1 : k = 1 := by omega
        have h2 : orderOf x = 2 := by simp [hk, hk1]
        rw [involution_eq x h2]
        exact Subgroup.mem_zpowers _
    have hcardle : Nat.card H ≤ Nat.card (Subgroup.zpowers qz) :=
      Subgroup.card_le_of_le hle
    rw [Nat.card_zpowers, order_a2] at hcardle
    omega
  obtain ⟨g, hgH, hgord⟩ := hex
  have hle : Subgroup.zpowers g ≤ H := (Subgroup.zpowers_le).mpr hgH
  have hcardle : Nat.card H ≤ Nat.card (Subgroup.zpowers g) := by
    rw [Nat.card_zpowers, hgord, hcard]
  have hEq : Subgroup.zpowers g = H := Subgroup.eq_of_le_of_card_ge hle hcardle
  rw [← hEq]
  exact zpowers_order4_class g hgord

lemma subgroup_classification (H : Subgroup Q) :
    H = ⊥ ∨ H = Subgroup.zpowers qz ∨ H = Subgroup.zpowers qi ∨
    H = Subgroup.zpowers qj ∨ H = Subgroup.zpowers qk ∨ H = ⊤ := by
  have hdiv : Nat.card H ∣ 8 := by
    rw [← card_Q]
    exact Subgroup.card_subgroup_dvd_card H
  have hle : Nat.card H ≤ 8 := Nat.le_of_dvd (by norm_num) hdiv
  haveI : Nonempty H := ⟨1⟩
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases hcard : Nat.card H
  · left; exact Subgroup.eq_bot_of_card_eq (H := H) hcard
  · right; left; exact eq_zpowers_a2_of_card_two H hcard
  · norm_num at hdiv
  · rcases eq_class_of_card_four H hcard with h | h | h
    · right; right; left; exact h
    · right; right; right; left; exact h
    · right; right; right; right; left; exact h
  · norm_num at hdiv
  · norm_num at hdiv
  · norm_num at hdiv
  · right; right; right; right; right
    apply Subgroup.eq_top_of_card_eq
    rwa [card_Q]

lemma zpowers_isCyclic (g : Q) : IsCyclic (Subgroup.zpowers g) :=
  (Subgroup.isCyclic_iff_exists_zpowers_eq (Subgroup.zpowers g)).mpr ⟨g, rfl⟩

lemma bot_isCyclic : IsCyclic (⊥ : Subgroup Q) :=
  (Subgroup.isCyclic_iff_exists_zpowers_eq (⊥ : Subgroup Q)).mpr
    ⟨1, Subgroup.zpowers_one_eq_bot⟩

lemma proper_subgroup_isCyclic (H : Subgroup Q) (hH : H ≠ ⊤) : IsCyclic H := by
  rcases subgroup_classification H with h | h | h | h | h | h
  · rw [h]; exact bot_isCyclic
  · rw [h]; exact zpowers_isCyclic qz
  · rw [h]; exact zpowers_isCyclic qi
  · rw [h]; exact zpowers_isCyclic qj
  · rw [h]; exact zpowers_isCyclic qk
  · exact absurd h hH

lemma not_commutative_Q : ¬ IsMulCommutative Q := by
  intro h
  have hc : qi * qj = qj * qi := h.is_comm.comm qi qj
  simp [qi, qj] at hc
  exact (by decide : (-1 : ZMod 4) ≠ 1) hc

lemma not_isCyclic_Q : ¬ IsCyclic Q := by
  intro h
  haveI : IsMulCommutative Q := inferInstance
  exact not_commutative_Q inferInstance

lemma not_isCyclic_top : ¬ IsCyclic (⊤ : Subgroup Q) := by
  intro h
  haveI : IsMulCommutative (⊤ : Subgroup Q) := inferInstance
  apply not_commutative_Q
  refine IsMulCommutative.of_comm ?_
  intro x y
  have hxy := mul_comm' (⟨x, trivial⟩ : (⊤ : Subgroup Q)) (⟨y, trivial⟩ : (⊤ : Subgroup Q))
  exact congrArg Subtype.val hxy

lemma every_abelian_subgroup_cyclic (H : Subgroup Q) (hcomm : IsMulCommutative H) :
    IsCyclic H := by
  by_cases htop : H = ⊤
  · subst htop
    exfalso
    haveI : IsMulCommutative (⊤ : Subgroup Q) := hcomm
    apply not_commutative_Q
    refine IsMulCommutative.of_comm ?_
    intro x y
    have hxy := mul_comm' (⟨x, trivial⟩ : (⊤ : Subgroup Q)) (⟨y, trivial⟩ : (⊤ : Subgroup Q))
    exact congrArg Subtype.val hxy
  · exact proper_subgroup_isCyclic H htop

lemma top_isPGroup_two : IsPGroup 2 (⊤ : Subgroup Q) := by
  haveI : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  refine IsPGroup.of_card_dvd_pow (n := 3) ?_
  rw [Subgroup.card_top, card_Q]
  norm_num

lemma Q_isPGroup_two : IsPGroup 2 Q := by
  haveI : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  refine IsPGroup.of_card_dvd_pow (n := 3) ?_
  rw [card_Q]
  norm_num

lemma not_isZGroup_Q : ¬ IsZGroup Q := by
  intro hZ
  haveI : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  haveI : IsZGroup Q := hZ
  have hcyc : IsCyclic (⊤ : Subgroup Q) := IsPGroup.isCyclic_of_isZGroup top_isPGroup_two
  exact not_isCyclic_top hcyc

lemma sylow_top_noncyclic :
    ∃ P : Sylow 2 Q, (P : Subgroup Q) = ⊤ ∧ ¬ IsCyclic P := by
  haveI : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  obtain ⟨P, hP⟩ := top_isPGroup_two.exists_le_sylow
  have htop : (P : Subgroup Q) = ⊤ := top_le_iff.mp hP
  refine ⟨P, htop, ?_⟩
  rw [htop]
  exact not_isCyclic_top

lemma unique_order_two_subgroup (H K : Subgroup Q)
    (hH : Nat.card H = 2) (hK : Nat.card K = 2) : H = K := by
  rw [eq_zpowers_a2_of_card_two H hH, eq_zpowers_a2_of_card_two K hK]

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

lemma card_V4 : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]
  simp [V4]

lemma V4_sq_one (x : V4) : x ^ 2 = 1 := by
  revert x
  decide

lemma V4_comm : IsMulCommutative V4 := inferInstance

lemma V4_not_isCyclic : ¬ IsCyclic V4 := by
  intro h
  haveI : IsCyclic V4 := h
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V4)
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (V4_sq_one g)
  rw [hg, card_V4] at hdvd
  norm_num at hdvd

lemma no_V4_subgroup : ¬ ∃ K : Subgroup Q, Nonempty (K ≃* V4) := by
  rintro ⟨K, ⟨e⟩⟩
  let u : V4 := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
  let v : V4 := Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)
  have hu_sq : u ^ 2 = 1 := by decide
  have hv_sq : v ^ 2 = 1 := by decide
  have hu_ne : u ≠ 1 := by decide
  have hv_ne : v ≠ 1 := by decide
  have huv : u ≠ v := by decide
  have huord : orderOf u = 2 := orderOf_eq_prime hu_sq hu_ne
  have hvord : orderOf v = 2 := orderOf_eq_prime hv_sq hv_ne
  let a : K := e.symm u
  let b : K := e.symm v
  have haordK : orderOf a = 2 := by
    have h1 : orderOf (e.symm u) = orderOf u := by
      simpa using orderOf_injective e.symm.toMonoidHom e.symm.injective u
    exact h1.trans huord
  have hbordK : orderOf b = 2 := by
    have h1 : orderOf (e.symm v) = orderOf v := by
      simpa using orderOf_injective e.symm.toMonoidHom e.symm.injective v
    exact h1.trans hvord
  have haord : orderOf (a : Q) = 2 := by
    have h1 : orderOf (a : Q) = orderOf a := by
      simpa using orderOf_injective K.subtype K.subtype_injective a
    exact h1.trans haordK
  have hbord : orderOf (b : Q) = 2 := by
    have h1 : orderOf (b : Q) = orderOf b := by
      simpa using orderOf_injective K.subtype K.subtype_injective b
    exact h1.trans hbordK
  have ha : (a : Q) = qz := involution_eq (a : Q) haord
  have hb : (b : Q) = qz := involution_eq (b : Q) hbord
  have hab : a = b := Subtype.ext (ha.trans hb.symm)
  have : u = v := e.symm.injective hab
  exact huv this

lemma small_noncyclic_sylow_card_four (G : Type*) [Group G] [Finite G]
    (hcard : Nat.card G < 8) {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    (hPnc : ¬ IsCyclic P) : Nat.card G = 4 := by
  let Psub : Subgroup G := P
  change ¬ IsCyclic Psub at hPnc
  haveI : Fact p.Prime := Fact.mk hp
  have hPpg : IsPGroup p Psub := P.isPGroup
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := Psub)).mp hPpg
  have hn2 : 2 ≤ n := by
    by_contra hnlt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · apply hPnc
      apply isCyclic_of_orderOf_eq_card (1 : Psub)
      rw [orderOf_one, hn]
      norm_num
    · apply hPnc
      apply isCyclic_of_prime_card (p := p)
      simpa using hn
  have hlePG : Nat.card Psub ≤ Nat.card G :=
    Subgroup.card_le_card_group (H := Psub)
  have hP_lt : Nat.card Psub < 8 := lt_of_le_of_lt hlePG hcard
  have hpn_lt : p ^ n < 8 := by simpa [hn] using hP_lt
  have hn_lt3 : n < 3 := by
    by_contra hge
    have h3 : 3 ≤ n := by omega
    have h23 : 8 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
      simpa using this
    have hpn_ge : 8 ≤ p ^ n := le_trans h23 (Nat.pow_le_pow_left hp.two_le n)
    omega
  have hn_eq : n = 2 := by omega
  have hp2_lt : p ^ 2 < 8 := by simpa [hn_eq] using hpn_lt
  have hp_lt3 : p < 3 := by
    by_contra hge
    have h3 : 3 ≤ p := by omega
    have hpow : 9 ≤ p ^ 2 := by
      have := Nat.pow_le_pow_left h3 2
      simpa using this
    omega
  have hp_eq : p = 2 := by
    have := hp.two_le
    omega
  have hcardP : Nat.card Psub = 4 := by
    rw [hn, hn_eq, hp_eq]
    norm_num
  have hdivPG : 4 ∣ Nat.card G := by
    rw [← hcardP]
    exact Subgroup.card_subgroup_dvd_card Psub
  obtain ⟨k, hk⟩ := hdivPG
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    omega
  have hk_lt2 : k < 2 := by omega
  have hk_eq : k = 1 := by omega
  rw [hk, hk_eq]

lemma no_smaller_witness (G : Type*) [Group G] [Finite G]
    (hcard : Nat.card G < 8)
    (hab : ∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) :
    IsZGroup G := by
  by_contra hnot
  rw [isZGroup_iff] at hnot
  push Not at hnot
  obtain ⟨p, hp, P, hPnc⟩ := hnot
  let Psub : Subgroup G := P
  change ¬ IsCyclic Psub at hPnc
  haveI : Fact p.Prime := Fact.mk hp
  have hPpg : IsPGroup p Psub := P.isPGroup
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := Psub)).mp hPpg
  have hn2 : 2 ≤ n := by
    by_contra hnlt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · apply hPnc
      apply isCyclic_of_orderOf_eq_card (1 : Psub)
      rw [orderOf_one, hn]
      norm_num
    · apply hPnc
      apply isCyclic_of_prime_card (p := p)
      simpa using hn
  have hlePG : Nat.card Psub ≤ Nat.card G :=
    Subgroup.card_le_card_group (H := Psub)
  have hP_lt : Nat.card Psub < 8 := lt_of_le_of_lt hlePG hcard
  have hpn_lt : p ^ n < 8 := by simpa [hn] using hP_lt
  have hn_lt3 : n < 3 := by
    by_contra hge
    have h3 : 3 ≤ n := by omega
    have h23 : 8 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
      simpa using this
    have hpn_ge : 8 ≤ p ^ n := le_trans h23 (Nat.pow_le_pow_left hp.two_le n)
    omega
  have hn_eq : n = 2 := by omega
  have hp2_lt : p ^ 2 < 8 := by simpa [hn_eq] using hpn_lt
  have hp_lt3 : p < 3 := by
    by_contra hge
    have h3 : 3 ≤ p := by omega
    have hpow : 9 ≤ p ^ 2 := by
      have := Nat.pow_le_pow_left h3 2
      simpa using this
    omega
  have hp_eq : p = 2 := by
    have := hp.two_le
    omega
  have hcardP : Nat.card Psub = 4 := by
    rw [hn, hn_eq, hp_eq]
    norm_num
  have hdivPG : 4 ∣ Nat.card G := by
    rw [← hcardP]
    exact Subgroup.card_subgroup_dvd_card Psub
  obtain ⟨k, hk⟩ := hdivPG
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    omega
  have hk_lt2 : k < 2 := by omega
  have hk_eq : k = 1 := by omega
  have hGcard : Nat.card G = 4 := by rw [hk, hk_eq]
  haveI : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  haveI : IsMulCommutative G := by
    apply IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G)
    rw [hGcard]
    norm_num
  have hcommTop : IsMulCommutative (⊤ : Subgroup G) := by
    apply IsMulCommutative.of_comm
    intro x y
    exact Subtype.ext (mul_comm' x.val y.val)
  have hcycTop : IsCyclic (⊤ : Subgroup G) := hab ⊤ hcommTop
  have hPtop : Psub = ⊤ := by
    apply Subgroup.eq_top_of_card_eq (H := Psub)
    rw [hcardP, hGcard]
  have hcycP : IsCyclic Psub := by
    rw [hPtop]
    exact hcycTop
  exact hPnc hcycP

lemma false_claim_fails :
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) → IsZGroup G) := by
  intro h
  exact not_isZGroup_Q (h Q (fun H hH => every_abelian_subgroup_cyclic H hH))

theorem main :
    Nat.card Q = 8 ∧
    (∀ H : Subgroup Q,
      H = ⊥ ∨ H = Subgroup.zpowers qz ∨ H = Subgroup.zpowers qi ∨
      H = Subgroup.zpowers qj ∨ H = Subgroup.zpowers qk ∨ H = ⊤) ∧
    (∀ H : Subgroup Q, H < ⊤ → IsCyclic H) ∧
    (¬ IsMulCommutative Q) ∧
    (∀ H K : Subgroup Q, Nat.card H = 2 → Nat.card K = 2 → H = K) ∧
    (¬ ∃ K : Subgroup Q, Nonempty (K ≃* V4)) ∧
    (∃ P : Sylow 2 Q, (P : Subgroup Q) = ⊤ ∧ ¬ IsCyclic P) ∧
    (¬ IsZGroup Q) ∧
    (∀ H : Subgroup Q, IsMulCommutative H → IsCyclic H) ∧
    (¬ IsCyclic Q) ∧
    IsPGroup 2 Q ∧
    (Nat.card V4 = 4 ∧ IsMulCommutative V4 ∧ ¬ IsCyclic V4) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 →
      ∀ {p : ℕ}, p.Prime → ∀ P : Sylow p G, ¬ IsCyclic P → Nat.card G = 4) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 →
      (∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) → IsZGroup G) ∧
    (¬ (∀ (G : Type) [Group G] [Finite G],
      (∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) → IsZGroup G)) := by
  refine ⟨card_Q, subgroup_classification, ?_, not_commutative_Q,
    unique_order_two_subgroup, no_V4_subgroup, sylow_top_noncyclic,
    not_isZGroup_Q, every_abelian_subgroup_cyclic, not_isCyclic_Q,
    Q_isPGroup_two, ⟨card_V4, V4_comm, V4_not_isCyclic⟩, ?_, ?_,
    false_claim_fails⟩
  · intro H hH
    exact proper_subgroup_isCyclic H (ne_of_lt hH)
  · intro G _ _ hcard p hp P hPnc
    exact small_noncyclic_sylow_card_four G hcard hp P hPnc
  · intro G _ _ hcard hab
    exact no_smaller_witness G hcard hab

end Arche.Lessons.EasyPieces.AbelianSubgroupsCyclic
