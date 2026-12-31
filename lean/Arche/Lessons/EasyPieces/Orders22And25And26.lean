import Mathlib

/-! Certificate of `grp.classification.eg-orders-22-25-26`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
namespace Arche.Lessons.EasyPieces.Orders22And25And26
open scoped Finset
noncomputable section

lemma sq_eq_one_iff_eq_one_or_neg_one {K : Type*} [Field K] (t : K) :
    t ^ 2 = 1 ↔ t = 1 ∨ t = -1 := by
  constructor
  · intro h
    have h0 : (t - 1) * (t + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  · rintro (rfl | rfl) <;> ring

lemma zpow_val_add {G : Type*} [Group G] (x : G) (n : ℕ) [NeZero n] (hx : x ^ n = 1)
    (a b : ZMod n) :
    x ^ ((a + b).val : ℤ) = x ^ (a.val : ℤ) * x ^ (b.val : ℤ) := by
  rw [← zpow_add]
  rw [zpow_eq_zpow_iff_modEq]
  have hZ : (((a + b).val : ℕ) : ZMod n) = ((a.val + b.val : ℕ) : ZMod n) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hmodN : (a + b).val ≡ a.val + b.val [MOD n] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
  have hmodI : (((a + b).val : ℕ) : ℤ) ≡ ((a.val + b.val : ℕ) : ℤ) [ZMOD n] :=
    Int.natCast_modEq_iff.mpr hmodN
  have hdiv : (orderOf x : ℤ) ∣ (n : ℤ) := by
    exact_mod_cast (orderOf_dvd_of_pow_eq_one hx)
  exact Int.ModEq.of_dvd hdiv hmodI

def zmodPowHom {G : Type*} [Group G] (x : G) (n : ℕ) [NeZero n] (hx : x ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun a := x ^ ((Multiplicative.toAdd a).val : ℤ)
  map_one' := by simp
  map_mul' a b := by
    simpa using zpow_val_add x n hx (Multiplicative.toAdd a) (Multiplicative.toAdd b)

lemma dihedralGroupMulEquivOf {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [NeZero p] (a b : G)
    (ha : orderOf a = p) (hb : orderOf b = 2)
    (hnot : b ∉ Subgroup.zpowers a)
    (hconj : b * a * b⁻¹ = a⁻¹)
    (hcard : Nat.card G = 2 * p) :
    Nonempty (DihedralGroup p ≃* G) := by
  have hb2 : b ^ 2 = 1 := by simpa [hb] using pow_orderOf_eq_one b
  have hb22 : b * b = 1 := by simpa [pow_two] using hb2
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb22
  have hconj_zpow (n : ℤ) : b * a ^ n * b⁻¹ = a ^ (-n) := by
    calc
      b * a ^ n * b⁻¹ = (MulAut.conj b) (a ^ n) := by rw [MulAut.conj_apply]
      _ = ((MulAut.conj b) a) ^ n := map_zpow (MulAut.conj b) a n
      _ = (a⁻¹) ^ n := by rw [MulAut.conj_apply, hconj]
      _ = a ^ (-n) := by simp
  have hconj_zpow' (n : ℤ) : b * a ^ n * b = a ^ (-n) := by
    simpa [hbinv] using hconj_zpow n
  have hswap (n : ℤ) : a ^ n * b = b * a ^ (-n) := by
    calc
      a ^ n * b = a ^ n * b⁻¹ := by rw [hbinv]
      _ = (b * b) * (a ^ n * b⁻¹) := by rw [hb22, one_mul]
      _ = b * (b * a ^ n * b⁻¹) := by group
      _ = b * a ^ (-n) := by rw [hconj_zpow n]
  have hpow (i j : ℤ) (hij : (i : ZMod p) = (j : ZMod p)) :
      a ^ i = a ^ j := by
    rw [zpow_eq_zpow_iff_modEq, ha]
    exact (ZMod.intCast_eq_intCast_iff i j p).mp hij
  let f : DihedralGroup p →* G :=
    { toFun := fun x =>
        match x with
        | DihedralGroup.r i => a ^ (i.val : ℤ)
        | DihedralGroup.sr i => b * a ^ (i.val : ℤ)
      map_one' := by
        rw [DihedralGroup.one_def]
        simp
      map_mul' := by
        rintro (i | i) (j | j)
        · simp only [DihedralGroup.r_mul_r]
          rw [← zpow_add]
          apply hpow
          simp
        · simp only [DihedralGroup.r_mul_sr]
          symm
          calc
            a ^ (i.val : ℤ) * (b * a ^ (j.val : ℤ))
                = (a ^ (i.val : ℤ) * b) * a ^ (j.val : ℤ) := by group
            _ = (b * a ^ (-(i.val : ℤ))) * a ^ (j.val : ℤ) := by rw [hswap]
            _ = b * (a ^ (-(i.val : ℤ)) * a ^ (j.val : ℤ)) := by group
            _ = b * a ^ (-(i.val : ℤ) + (j.val : ℤ)) := by rw [← zpow_add]
            _ = b * a ^ ((j - i).val : ℤ) := by
                rw [hpow (-(i.val : ℤ) + (j.val : ℤ)) ((j - i).val : ℤ)]
                simp
                ring
        · simp only [DihedralGroup.sr_mul_r]
          symm
          calc
            (b * a ^ (i.val : ℤ)) * a ^ (j.val : ℤ)
                = b * (a ^ (i.val : ℤ) * a ^ (j.val : ℤ)) := by group
            _ = b * a ^ ((i.val : ℤ) + (j.val : ℤ)) := by rw [← zpow_add]
            _ = b * a ^ ((i + j).val : ℤ) := by
                rw [hpow ((i.val : ℤ) + (j.val : ℤ)) ((i + j).val : ℤ)]
                simp
        · simp only [DihedralGroup.sr_mul_sr]
          symm
          calc
            (b * a ^ (i.val : ℤ)) * (b * a ^ (j.val : ℤ))
                = (b * a ^ (i.val : ℤ) * b) * a ^ (j.val : ℤ) := by group
            _ = a ^ (-(i.val : ℤ)) * a ^ (j.val : ℤ) := by rw [hconj_zpow']
            _ = a ^ (-(i.val : ℤ) + (j.val : ℤ)) := by rw [zpow_add]
            _ = a ^ ((j - i).val : ℤ) := by
                apply hpow
                simp
                ring
    }
  have hpow_val_inj (i j : ZMod p)
      (h : a ^ (i.val : ℤ) = a ^ (j.val : ℤ)) : i = j := by
    have hmod : ((i.val : ℕ) : ℤ) ≡ ((j.val : ℕ) : ℤ) [ZMOD p] := by
      have := (zpow_eq_zpow_iff_modEq.mp h)
      simpa [ha] using this
    have hZ : (((i.val : ℕ) : ℤ) : ZMod p) = (((j.val : ℕ) : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    have hnat : (i.val : ZMod p) = (j.val : ZMod p) := by simpa using hZ
    simpa [ZMod.natCast_zmod_val] using hnat
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | r i =>
      cases y with
      | r j =>
        dsimp [f] at hxy
        have hij : i = j := hpow_val_inj i j hxy
        rw [hij]
      | sr j =>
        dsimp [f] at hxy
        have hbH : b ∈ Subgroup.zpowers a := by
          have hb_eq : b = a ^ (i.val : ℤ) * (a ^ (j.val : ℤ))⁻¹ := by
            rw [hxy]
            group
          rw [hb_eq]
          exact (Subgroup.zpowers a).mul_mem
            (Subgroup.zpow_mem_zpowers a _)
            ((Subgroup.zpowers a).inv_mem (Subgroup.zpow_mem_zpowers a _))
        exact (hnot hbH).elim
    | sr i =>
      cases y with
      | r j =>
        dsimp [f] at hxy
        have hbH : b ∈ Subgroup.zpowers a := by
          have hb_eq : b = a ^ (j.val : ℤ) * (a ^ (i.val : ℤ))⁻¹ := by
            rw [← hxy]
            group
          rw [hb_eq]
          exact (Subgroup.zpowers a).mul_mem
            (Subgroup.zpow_mem_zpowers a _)
            ((Subgroup.zpowers a).inv_mem (Subgroup.zpow_mem_zpowers a _))
        exact (hnot hbH).elim
      | sr j =>
        dsimp [f] at hxy
        have haeq : a ^ (i.val : ℤ) = a ^ (j.val : ℤ) := by
          exact mul_left_cancel hxy
        have hij : i = j := hpow_val_inj i j haeq
        rw [hij]
  have hbij : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card f]
    refine ⟨hinj, ?_⟩
    rw [DihedralGroup.nat_card, hcard]
  exact ⟨MulEquiv.ofBijective f hbij⟩

lemma classify_card_two_mul_prime {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hcard : Nat.card G = 2 * p) :
    Nonempty (G ≃* Multiplicative (ZMod (2 * p))) ∨
      Nonempty (G ≃* DihedralGroup p) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcardF : Fintype.card G = 2 * p := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdvd_p : p ∣ Fintype.card G := by
    rw [hcardF]
    exact ⟨2, by ring⟩
  obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card (G := G) p hdvd_p
  let H : Subgroup G := Subgroup.zpowers a
  have hHcard : Nat.card H = p := by
    change Nat.card (Subgroup.zpowers a) = p
    rw [Nat.card_zpowers, ha_ord]
  have hHindex : H.index = 2 := by
    have hmul : H.index * p = 2 * p := by
      calc
        H.index * p = H.index * Nat.card H := by rw [hHcard]
        _ = Nat.card G := H.index_mul_card
        _ = 2 * p := hcard
    exact mul_right_cancel₀ (Nat.Prime.ne_zero (Fact.out : p.Prime)) hmul
  have hHnormal : H.Normal := Subgroup.normal_of_index_eq_two hHindex
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hdvd2 : 2 ∣ Fintype.card G := by
    rw [hcardF]
    exact ⟨p, by ring⟩
  obtain ⟨b, hb_ord⟩ := exists_prime_orderOf_dvd_card (G := G) 2 hdvd2
  have hb_not_H : b ∉ H := by
    intro hbH
    have hdvd : orderOf b ∣ Nat.card H := Subgroup.orderOf_dvd_natCard H hbH
    rw [hb_ord, hHcard] at hdvd
    have h2eqp : (2 : ℕ) = p :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) (Fact.out : p.Prime)).mp hdvd
    exact hp2 h2eqp.symm
  have hb_not_zpowers : b ∉ Subgroup.zpowers a := by simpa [H] using hb_not_H
  have hb2 : b ^ 2 = 1 := by simpa [hb_ord] using pow_orderOf_eq_one b
  have hb22 : b * b = 1 := by simpa [pow_two] using hb2
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb22
  have hconj_mem : b * a * b⁻¹ ∈ H :=
    hHnormal.conj_mem a (Subgroup.mem_zpowers a) b
  rcases (Subgroup.mem_zpowers_iff).mp (by simpa [H] using hconj_mem) with ⟨k, hk⟩
  have hconj_sq : b * (a ^ k) * b⁻¹ = a := by
    calc
      b * (a ^ k) * b⁻¹ = b * (b * a * b⁻¹) * b⁻¹ := by rw [hk]
      _ = (b * b) * a * (b⁻¹ * b⁻¹) := by group
      _ = a := by simp [hb22, hbinv]
  have hconj_pow : b * (a ^ k) * b⁻¹ = (b * a * b⁻¹) ^ k := by
    simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj b) a k)
  have hsquare : a ^ (k * k) = a := by
    calc
      a ^ (k * k) = (a ^ k) ^ k := zpow_mul' a k k
      _ = (b * a * b⁻¹) ^ k := by rw [hk]
      _ = b * (a ^ k) * b⁻¹ := by rw [← hconj_pow]
      _ = a := hconj_sq
  have hk2mod : k * k ≡ 1 [ZMOD p] := by
    have hpow := (zpow_eq_zpow_iff_modEq (x := a) (m := k * k) (n := 1)).mp (by simpa using hsquare)
    simpa [ha_ord] using hpow
  have ht2 : ((k : ZMod p) ^ 2) = 1 := by
    have hcast : (((k * k : ℤ) : ZMod p)) = ((1 : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff (k * k) 1 p).mpr hk2mod
    simpa [Int.cast_mul, sq] using hcast
  have ht : (k : ZMod p) = 1 ∨ (k : ZMod p) = -1 :=
    (sq_eq_one_iff_eq_one_or_neg_one (k : ZMod p)).mp ht2
  rcases ht with ht | ht
  · have hkmod : k ≡ 1 [ZMOD p] := by
      have hcast : ((k : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by simpa using ht
      exact (ZMod.intCast_eq_intCast_iff k 1 p).mp hcast
    have hae : a ^ k = a := by
      have h := (zpow_eq_zpow_iff_modEq (x := a) (m := k) (n := 1)).mpr (by simpa [ha_ord] using hkmod)
      simpa using h
    have hbab : b * a * b = a := by
      have : b * a * b⁻¹ = a := by
        rw [← hk]
        exact hae
      simpa [hbinv] using this
    have hba : b * a = a * b := by
      calc
        b * a = (b * a) * (b * b) := by rw [hb22, mul_one]
        _ = (b * a * b) * b := by group
        _ = a * b := by rw [hbab]
    have hab : a * b = b * a := hba.symm
    have hcomm : Commute a b := (commute_iff_eq a b).mpr hab
    have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    have hcop : (orderOf a).Coprime (orderOf b) := by
      rw [ha_ord, hb_ord]
      exact Nat.coprime_two_right.mpr hpodd
    have hord : orderOf (a * b) = p * 2 := by
      simpa [ha_ord, hb_ord] using hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
    have hordcard : orderOf (a * b) = Nat.card G := by
      rw [hord, hcard]
      ring
    have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) hordcard
    haveI : IsCyclic G := hcyc
    exact Or.inl ⟨mulEquivOfCyclicCardEq (G := G) (G' := Multiplicative (ZMod (2 * p))) (by
      rw [hcard]
      simp)⟩
  · have hkmod : k ≡ -1 [ZMOD p] := by
      have hcast : ((k : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by simpa using ht
      exact (ZMod.intCast_eq_intCast_iff k (-1) p).mp hcast
    have hae : a ^ k = a ^ (-1 : ℤ) := by
      have h := (zpow_eq_zpow_iff_modEq (x := a) (m := k) (n := -1)).mpr (by simpa [ha_ord] using hkmod)
      simpa using h
    have hconj : b * a * b⁻¹ = a⁻¹ := by
      have : b * a * b⁻¹ = a ^ (-1 : ℤ) := by
        rw [← hk]
        exact hae
      simpa using this
    rcases dihedralGroupMulEquivOf p a b ha_ord hb_ord hb_not_zpowers hconj hcard with ⟨e⟩
    exact Or.inr ⟨e.symm⟩

lemma classify_card_25 {G : Type*} [Group G] [Fintype G]
    (hcard : Nat.card G = 25) :
    Nonempty (G ≃* Multiplicative (ZMod 25)) ∨
      Nonempty (G ≃* (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hpow25 : Nat.card G = 5 ^ 2 := by simpa using hcard
  have hpg : IsPGroup 5 G := IsPGroup.of_card hpow25
  have hcommG : IsMulCommutative G :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hpow25
  have mul_commG : ∀ x y : G, x * y = y * x := (isMulCommutative_iff).mp hcommG
  have hcardF : Fintype.card G = 25 := by simpa [Nat.card_eq_fintype_card] using hcard
  by_cases hcyc25 : ∃ a : G, orderOf a = 25
  · rcases hcyc25 with ⟨a, ha⟩
    have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card a (by rw [ha, hcard])
    haveI : IsCyclic G := hcyc
    exact Or.inl ⟨mulEquivOfCyclicCardEq (G := G) (G' := Multiplicative (ZMod 25)) (by
      rw [hcard]
      simp)⟩
  · have hno25 : ∀ x : G, orderOf x ≠ 25 := by
      intro x hx
      exact hcyc25 ⟨x, hx⟩
    have hdvd5 : 5 ∣ Fintype.card G := by
      rw [hcardF]
      norm_num
    obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card (G := G) 5 hdvd5
    let H : Subgroup G := Subgroup.zpowers a
    have hHcard : Nat.card H = 5 := by
      change Nat.card (Subgroup.zpowers a) = 5
      rw [Nat.card_zpowers, ha_ord]
    have hHneTop : H ≠ ⊤ := by
      have hnecard : Nat.card H ≠ Nat.card G := by
        rw [hHcard, hcard]
        norm_num
      exact fun htop => hnecard ((Subgroup.card_eq_iff_eq_top H).mpr htop)
    have hb_exists : ∃ b : G, b ∉ H := by
      by_contra h
      have hall : ∀ x : G, x ∈ H := by
        intro x
        by_contra hx
        exact h ⟨x, hx⟩
      have htop : H = ⊤ := by
        ext x
        exact ⟨fun _ => Subgroup.mem_top x, fun _ => hall x⟩
      exact hHneTop htop
    obtain ⟨b, hb_not_H⟩ := hb_exists
    have hb_ne_one : b ≠ 1 := by
      intro hb1
      exact hb_not_H (by rw [hb1]; exact H.one_mem)
    have hb_ord : orderOf b = 5 := by
      have hb_dvd25 : orderOf b ∣ 25 := by
        rw [← hcard]
        exact orderOf_dvd_natCard b
      have hb_dvd : orderOf b ∣ 5 ^ 2 := by simpa using hb_dvd25
      rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hb_dvd with ⟨k, hk, hord⟩
      interval_cases k
      · have h1 : orderOf b = 1 := by simpa using hord
        exact absurd (orderOf_eq_one_iff.mp h1) hb_ne_one
      · simpa using hord
      · exact absurd (by simpa using hord) (hno25 b)
    let K : Subgroup G := Subgroup.zpowers b
    have hKcard : Nat.card K = 5 := by
      change Nat.card (Subgroup.zpowers b) = 5
      rw [Nat.card_zpowers, hb_ord]
    have ha5 : a ^ 5 = 1 := by simpa [ha_ord] using pow_orderOf_eq_one a
    have hb5 : b ^ 5 = 1 := by simpa [hb_ord] using pow_orderOf_eq_one b
    let f1 : Multiplicative (ZMod 5) →* G := zmodPowHom a 5 ha5
    let f2 : Multiplicative (ZMod 5) →* G := zmodPowHom b 5 hb5
    let f : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) →* G :=
      { toFun := fun z => f1 z.1 * f2 z.2
        map_one' := by
          show f1 1 * f2 1 = 1
          rw [map_one, map_one, mul_one]
        map_mul' := by
          rintro ⟨x1, x2⟩ ⟨y1, y2⟩
          simp only [Prod.mul_def, map_mul]
          calc
            (f1 x1 * f1 y1) * (f2 x2 * f2 y2)
                = f1 x1 * ((f1 y1 * f2 x2) * f2 y2) := by group
            _ = f1 x1 * ((f2 x2 * f1 y1) * f2 y2) := by rw [mul_commG (f1 y1) (f2 x2)]
            _ = (f1 x1 * f2 x2) * (f1 y1 * f2 y2) := by group
      }
    have hinter : ∀ c : G, c ∈ H → c ∈ K → c = 1 := by
      intro c hcH hcK
      by_contra hcne
      have hc_dvd : orderOf c ∣ 5 := by
        have h := Subgroup.orderOf_dvd_natCard K hcK
        rwa [hKcard] at h
      have hc_ord : orderOf c = 5 := by
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hc_dvd with h1 | h5
        · exact absurd (orderOf_eq_one_iff.mp h1) hcne
        · exact h5
      have hH_eq : Subgroup.zpowers c = H := by
        apply Subgroup.eq_of_le_of_card_ge
        · exact Subgroup.zpowers_le.mpr hcH
        · rw [hHcard, Nat.card_zpowers, hc_ord]
      have hK_eq : Subgroup.zpowers c = K := by
        apply Subgroup.eq_of_le_of_card_ge
        · exact Subgroup.zpowers_le.mpr hcK
        · rw [hKcard, Nat.card_zpowers, hc_ord]
      have hb_mem_zp : b ∈ Subgroup.zpowers c := by
        rw [hK_eq]
        exact Subgroup.mem_zpowers b
      rw [hH_eq] at hb_mem_zp
      exact hb_not_H hb_mem_zp
    have hf_eq_one : ∀ z : Multiplicative (ZMod 5) × Multiplicative (ZMod 5),
        f z = 1 → z = 1 := by
      intro z hz
      let u : ZMod 5 := Multiplicative.toAdd z.1
      let v : ZMod 5 := Multiplicative.toAdd z.2
      have hzprod : a ^ (u.val : ℤ) * b ^ (v.val : ℤ) = 1 := by
        simpa [f, f1, f2, zmodPowHom, u, v] using hz
      have hcH : a ^ (u.val : ℤ) ∈ H := Subgroup.zpow_mem_zpowers a _
      have hcK : a ^ (u.val : ℤ) ∈ K := by
        have ha_eq : a ^ (u.val : ℤ) = (b ^ (v.val : ℤ))⁻¹ := by
          calc
            a ^ (u.val : ℤ) = a ^ (u.val : ℤ) * b ^ (v.val : ℤ) * (b ^ (v.val : ℤ))⁻¹ := by group
            _ = (b ^ (v.val : ℤ))⁻¹ := by rw [hzprod, one_mul]
        rw [ha_eq]
        exact K.inv_mem (Subgroup.zpow_mem_zpowers b _)
      have hc1 : a ^ (u.val : ℤ) = 1 := hinter _ hcH hcK
      have hu0 : u = 0 := by
        have hmod : ((u.val : ℕ) : ℤ) ≡ 0 [ZMOD 5] := by
          have := (zpow_eq_one_iff_modEq (x := a) (n := (u.val : ℤ))).mp hc1
          simpa [ha_ord] using this
        have hcast : (((u.val : ℕ) : ℤ) : ZMod 5) = ((0 : ℤ) : ZMod 5) :=
          (ZMod.intCast_eq_intCast_iff _ _ 5).mpr hmod
        have huZ : (u.val : ZMod 5) = 0 := by simpa using hcast
        simpa [ZMod.natCast_zmod_val] using huZ
      have hbpow1 : b ^ (v.val : ℤ) = 1 := by
        rw [hc1, one_mul] at hzprod
        exact hzprod
      have hv0 : v = 0 := by
        have hmod : ((v.val : ℕ) : ℤ) ≡ 0 [ZMOD 5] := by
          have := (zpow_eq_one_iff_modEq (x := b) (n := (v.val : ℤ))).mp hbpow1
          simpa [hb_ord] using this
        have hcast : (((v.val : ℕ) : ℤ) : ZMod 5) = ((0 : ℤ) : ZMod 5) :=
          (ZMod.intCast_eq_intCast_iff _ _ 5).mpr hmod
        have hvZ : (v.val : ZMod 5) = 0 := by simpa using hcast
        simpa [ZMod.natCast_zmod_val] using hvZ
      have hz1 : z.1 = 1 := by
        have := congrArg Multiplicative.ofAdd hu0
        simpa [u] using this
      have hz2 : z.2 = 1 := by
        have := congrArg Multiplicative.ofAdd hv0
        simpa [v] using this
      exact Prod.ext hz1 hz2
    have hinj : Function.Injective f := by
      intro x y hxy
      have hker : x * y⁻¹ = 1 := by
        apply hf_eq_one
        rw [map_mul, map_inv, hxy]
        simp
      have := congrArg (fun z => z * y) hker
      simpa using this
    have hbij : Function.Bijective f := by
      rw [Nat.bijective_iff_injective_and_card f]
      refine ⟨hinj, ?_⟩
      rw [hcard]
      simp
    exact Or.inr ⟨(MulEquiv.ofBijective f hbij).symm⟩

lemma prod_zmod5_pow_five (x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) :
    x ^ 5 = 1 := by
  have hcomp : ∀ y : Multiplicative (ZMod 5), y ^ 5 = 1 := by
    intro y
    apply orderOf_dvd_iff_pow_eq_one.mp
    have h := orderOf_dvd_natCard y
    simpa using h
  ext <;> simp [hcomp]

lemma count_order25_cyclic : #{x : Multiplicative (ZMod 25) | orderOf x = 25} = 20 := by
  have hd : 25 ∣ Fintype.card (Multiplicative (ZMod 25)) := by simp
  have h := IsCyclic.card_orderOf_eq_totient (α := Multiplicative (ZMod 25)) (d := 25) hd
  rw [h]
  have htot : Nat.totient 25 = 20 := by
    have := Nat.totient_prime_pow_succ (p := 5) (by norm_num : Nat.Prime 5) 1
    norm_num at this
    exact this
  exact htot

lemma count_order5_prod : #{x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) | orderOf x = 5} = 24 := by
  have h5iff : ∀ x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5),
      orderOf x = 5 ↔ x ≠ 1 := by
    intro x
    constructor
    · intro hx hx1
      rw [hx1, orderOf_one] at hx
      norm_num at hx
    · intro hxne
      have hdvd : orderOf x ∣ 5 := orderOf_dvd_of_pow_eq_one (prod_zmod5_pow_five x)
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd with h1 | h5
      · exact absurd (orderOf_eq_one_iff.mp h1) hxne
      · exact h5
  have hset1 : (Finset.univ.filter
      (fun x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) => orderOf x = 5)) =
      (Finset.univ.filter (fun x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) => x ≠ 1)) := by
    ext x
    simp [h5iff x]
  have hset2 : (Finset.univ.filter
      (fun x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) => x ≠ 1)) =
      ({1} : Finset (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)))ᶜ := by
    ext x
    simp
  rw [hset1, hset2, Finset.card_compl]
  simp

lemma count_order25_prod : #{x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) | orderOf x = 25} = 0 := by
  have hnone : ∀ x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5), orderOf x ≠ 25 := by
    intro x hx
    have hdvd : orderOf x ∣ 5 := orderOf_dvd_of_pow_eq_one (prod_zmod5_pow_five x)
    rw [hx] at hdvd
    norm_num at hdvd
  exact Finset.card_filter_eq_zero_iff.mpr (by intro x hx; exact hnone x)

lemma not_iso_C22_D11 : ¬ Nonempty (Multiplicative (ZMod 22) ≃* DihedralGroup 11) := by
  rintro ⟨e⟩
  have hcyc : IsCyclic (DihedralGroup 11) := by
    have h := (MulEquiv.isCyclic e).mp (inferInstance : IsCyclic (Multiplicative (ZMod 22)))
    exact h
  exact DihedralGroup.not_isCyclic (by norm_num : (11 : ℕ) ≠ 1) hcyc

lemma not_iso_C26_D13 : ¬ Nonempty (Multiplicative (ZMod 26) ≃* DihedralGroup 13) := by
  rintro ⟨e⟩
  have hcyc : IsCyclic (DihedralGroup 13) := by
    have h := (MulEquiv.isCyclic e).mp (inferInstance : IsCyclic (Multiplicative (ZMod 26)))
    exact h
  exact DihedralGroup.not_isCyclic (by norm_num : (13 : ℕ) ≠ 1) hcyc

lemma not_iso_C25_prod : ¬ Nonempty (Multiplicative (ZMod 25) ≃*
    (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))) := by
  rintro ⟨e⟩
  have hcyc : IsCyclic (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) :=
    (MulEquiv.isCyclic e).mp (inferInstance : IsCyclic (Multiplicative (ZMod 25)))
  haveI : IsCyclic (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) := hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := Multiplicative (ZMod 5) × Multiplicative (ZMod 5))
  have hcard : Nat.card (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) = 25 := by simp
  rw [hcard] at hg
  have hdvd : orderOf g ∣ 5 := orderOf_dvd_of_pow_eq_one (prod_zmod5_pow_five g)
  rw [hg] at hdvd
  norm_num at hdvd

theorem main :
    (22 = 2 * 11 ∧ 26 = 2 * 13 ∧ 25 = 5 ^ 2 ∧
      (1 : ZMod 11) ≠ -1 ∧ (1 : ZMod 13) ≠ -1) ∧
    (Nat.card (Multiplicative (ZMod 22)) = 22 ∧
      Nat.card (DihedralGroup 11) = 22 ∧
      Nat.card (Multiplicative (ZMod 26)) = 26 ∧
      Nat.card (DihedralGroup 13) = 26 ∧
      Nat.card (Multiplicative (ZMod 25)) = 25 ∧
      Nat.card (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) = 25) ∧
    (∀ (G : Type*) [Group G] [Fintype G], Nat.card G = 22 →
      (Nonempty (G ≃* Multiplicative (ZMod 22)) ∨
        Nonempty (G ≃* DihedralGroup 11))) ∧
    (¬ Nonempty (Multiplicative (ZMod 22) ≃* DihedralGroup 11)) ∧
    (∀ (G : Type*) [Group G] [Fintype G], Nat.card G = 26 →
      (Nonempty (G ≃* Multiplicative (ZMod 26)) ∨
        Nonempty (G ≃* DihedralGroup 13))) ∧
    (¬ Nonempty (Multiplicative (ZMod 26) ≃* DihedralGroup 13)) ∧
    (∀ t : ZMod 11, t ^ 2 = 1 ↔ t = 1 ∨ t = -1) ∧
    (∀ t : ZMod 13, t ^ 2 = 1 ↔ t = 1 ∨ t = -1) ∧
    (∀ (G : Type*) [Group G] [Fintype G], Nat.card G = 25 →
      (Nonempty (G ≃* Multiplicative (ZMod 25)) ∨
        Nonempty (G ≃* (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))))) ∧
    (¬ Nonempty (Multiplicative (ZMod 25) ≃*
      (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)))) ∧
    (#{x : Multiplicative (ZMod 25) | orderOf x = 25} = 20) ∧
    (#{x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) | orderOf x = 5} = 24) ∧
    (#{x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) | orderOf x = 25} = 0) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, not_iso_C22_D11, ?_, not_iso_C26_D13, ?_, ?_, ?_,
    not_iso_C25_prod, count_order25_cyclic, count_order5_prod, count_order25_prod⟩
  · decide
  · simp [DihedralGroup.card]
  · intro G _ _ hG
    have h := classify_card_two_mul_prime (G := G) (p := 11) (by norm_num) (by simpa using hG)
    simpa using h
  · intro G _ _ hG
    have h := classify_card_two_mul_prime (G := G) (p := 13) (by norm_num) (by simpa using hG)
    simpa using h
  · intro t
    exact sq_eq_one_iff_eq_one_or_neg_one t
  · intro t
    exact sq_eq_one_iff_eq_one_or_neg_one t
  · intro G _ _ hG
    exact classify_card_25 hG

end
end Arche.Lessons.EasyPieces.Orders22And25And26