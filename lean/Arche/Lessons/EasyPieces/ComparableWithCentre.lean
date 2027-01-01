import Mathlib

/-! Certificate of `grp.pgroups.false-normal-comparable-with-centre.witness`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

set_option maxRecDepth 10000

namespace Arche.Lessons.EasyPieces.ComparableWithCentre

abbrev C2 := Multiplicative (ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)
abbrev D4 := DihedralGroup 4
abbrev G2 := C2 × D4

def D4r : Subgroup D4 := Subgroup.zpowers (DihedralGroup.r 1)
def D4z : Subgroup D4 := Subgroup.zpowers (DihedralGroup.r 2)

lemma nat_card_subgroup_prod {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) :
    Nat.card (A.prod B) = Nat.card A * Nat.card B := by
  rw [Nat.card_congr (Subgroup.prodEquiv A B).toEquiv, Nat.card_prod]

lemma C2_card : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma C3_card : Nat.card C3 = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma D4r_card : Nat.card D4r = 4 := by
  rw [D4r, Nat.card_zpowers, DihedralGroup.orderOf_r_one]

lemma D4r_index : D4r.index = 2 := by
  rw [Subgroup.index_eq_card_div, DihedralGroup.nat_card, D4r_card]

lemma D4r_normal : D4r.Normal :=
  Subgroup.normal_of_index_eq_two D4r_index

lemma D4_center_eq : Subgroup.center D4 = D4z := by
  rw [D4z, DihedralGroup.center_eq_closure_of_even_ne_two (n := 4) (by decide) (by decide)]
  norm_num

lemma D4z_card : Nat.card D4z = 2 := by
  rw [D4z, Nat.card_zpowers]
  change orderOf (DihedralGroup.r (2 : ZMod 4)) = 2
  rw [DihedralGroup.orderOf_r]
  decide

lemma D4r_two : ((DihedralGroup.r 1 : D4) ^ 2) = DihedralGroup.r 2 := by
  simp

lemma D4z_eq_r_sq :
    D4z = Subgroup.zpowers ((DihedralGroup.r 1 : D4) ^ 2) := by
  rw [D4z, D4r_two]

lemma D4z_le_D4r : D4z ≤ D4r := by
  intro x hx
  rw [D4z, Subgroup.mem_zpowers_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [D4r, Subgroup.mem_zpowers_iff]
  refine ⟨2 * k, ?_⟩
  simp only [DihedralGroup.r_zpow]
  push_cast
  ring_nf

lemma G2_card : Nat.card G2 = 16 := by
  rw [Nat.card_prod, C2_card, DihedralGroup.nat_card]

lemma G2_center_eq :
    Subgroup.center G2 = (⊤ : Subgroup C2).prod D4z := by
  change Subgroup.center (C2 × D4) = (⊤ : Subgroup C2).prod D4z
  rw [Subgroup.center_prod, CommGroup.center_eq_top, D4_center_eq]

lemma center_C2_card : Nat.card (Subgroup.center C2) = 2 := by
  rw [CommGroup.center_eq_top, Subgroup.card_top, C2_card]

lemma G2_center_card : Nat.card (Subgroup.center G2) = 4 := by
  change Nat.card (Subgroup.center (C2 × D4)) = 4
  rw [Subgroup.center_prod, nat_card_subgroup_prod, center_C2_card]
  rw [show Subgroup.center D4 = D4z from D4_center_eq, D4z_card]

def N2 : Subgroup G2 := (⊥ : Subgroup C2).prod D4r

lemma N2_normal : N2.Normal := by
  haveI : D4r.Normal := D4r_normal
  exact (⊥ : Subgroup C2).prod_normal D4r

lemma N2_inter_center_eq : N2 ⊓ Subgroup.center G2 =
    (⊥ : Subgroup C2).prod D4z := by
  change N2 ⊓ Subgroup.center (C2 × D4) = (⊥ : Subgroup C2).prod D4z
  ext p
  constructor
  · intro hp
    rw [Subgroup.mem_inf] at hp
    have hpN := hp.1
    have hpZ := hp.2
    rw [N2, Subgroup.mem_prod] at hpN
    change p ∈ Subgroup.center (C2 × D4) at hpZ
    rw [Subgroup.center_prod, Subgroup.mem_prod] at hpZ
    rw [Subgroup.mem_prod]
    refine ⟨hpN.1, ?_⟩
    rw [← D4_center_eq]
    exact hpZ.2
  · intro hp
    rw [Subgroup.mem_prod] at hp
    rw [Subgroup.mem_inf]
    constructor
    · rw [N2, Subgroup.mem_prod]
      exact ⟨hp.1, D4z_le_D4r hp.2⟩
    · change p ∈ Subgroup.center (C2 × D4)
      rw [Subgroup.center_prod, Subgroup.mem_prod]
      refine ⟨?_, ?_⟩
      · rw [CommGroup.center_eq_top]
        trivial
      · rw [D4_center_eq]
        exact hp.2

lemma N2_inter_center_card : Nat.card ↥(N2 ⊓ Subgroup.center G2) = 2 := by
  rw [N2_inter_center_eq, nat_card_subgroup_prod, Subgroup.card_bot, D4z_card]

lemma N2_not_le_center : ¬ N2 ≤ Subgroup.center G2 := by
  intro h
  have hmemN : ((1 : C2), (DihedralGroup.r 1 : D4)) ∈ N2 := by
    rw [N2, Subgroup.mem_prod]
    exact ⟨by simp, Subgroup.mem_zpowers _⟩
  have hz := h hmemN
  change ((1 : C2), (DihedralGroup.r 1 : D4)) ∈ Subgroup.center (C2 × D4) at hz
  rw [Subgroup.center_prod, Subgroup.mem_prod] at hz
  have hc : DihedralGroup.r 1 ∈ Subgroup.center D4 := hz.2
  rw [Subgroup.mem_center_iff] at hc
  have hcomm := hc (DihedralGroup.sr 0)
  have hsr : (1 : ZMod 4) = -1 := by
    simpa using DihedralGroup.sr.inj hcomm
  have hne : (1 : ZMod 4) ≠ -1 := by decide
  exact hne hsr

lemma center_not_le_N2 : ¬ Subgroup.center G2 ≤ N2 := by
  intro h
  let c : C2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hz : (c, (1 : D4)) ∈ Subgroup.center G2 := by
    change (c, (1 : D4)) ∈ Subgroup.center (C2 × D4)
    rw [Subgroup.center_prod, Subgroup.mem_prod]
    refine ⟨?_, ?_⟩
    · rw [CommGroup.center_eq_top]
      trivial
    · rw [D4_center_eq]
      exact Subgroup.one_mem D4z
  have hmem := h hz
  rw [N2, Subgroup.mem_prod] at hmem
  have hc : c = 1 := by simpa using hmem.1
  have hzero : (1 : ZMod 2) = 0 := by
    simpa [c] using congrArg Multiplicative.toAdd hc
  exact one_ne_zero hzero

/-! The Heisenberg group of order 27 -/

structure H3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

@[ext] theorem H3.ext {x y : H3} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x
  cases y
  simp_all

instance : Group H3 where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    apply H3.ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a)
      ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b)
      ring
    · change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
          x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring
  one_mul x := by
    apply H3.ext
    · change (0 : ZMod 3) + x.a = x.a
      ring
    · change (0 : ZMod 3) + x.b = x.b
      ring
    · change (0 : ZMod 3) + x.c + (0 : ZMod 3) * x.b = x.c
      ring
  mul_one x := by
    apply H3.ext
    · change x.a + (0 : ZMod 3) = x.a
      ring
    · change x.b + (0 : ZMod 3) = x.b
      ring
    · change x.c + (0 : ZMod 3) + x.a * (0 : ZMod 3) = x.c
      ring
  inv_mul_cancel x := by
    apply H3.ext
    · change (-x.a) + x.a = (0 : ZMod 3)
      ring
    · change (-x.b) + x.b = (0 : ZMod 3)
      ring
    · change (-x.c + x.a * x.b) + x.c + (-x.a) * x.b = (0 : ZMod 3)
      ring

@[simp] lemma H3.mul_a (x y : H3) : (x * y).a = x.a + y.a := rfl
@[simp] lemma H3.mul_b (x y : H3) : (x * y).b = x.b + y.b := rfl
@[simp] lemma H3.mul_c (x y : H3) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma H3.inv_a (x : H3) : x⁻¹.a = -x.a := rfl
@[simp] lemma H3.inv_b (x : H3) : x⁻¹.b = -x.b := rfl
@[simp] lemma H3.inv_c (x : H3) : x⁻¹.c = -x.c + x.a * x.b := rfl
@[simp] lemma H3.one_a : (1 : H3).a = 0 := rfl
@[simp] lemma H3.one_b : (1 : H3).b = 0 := rfl
@[simp] lemma H3.one_c : (1 : H3).c = 0 := rfl

def H3.equivProd : H3 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv x := by cases x; rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

lemma H3.card : Nat.card H3 = 27 := by
  rw [Nat.card_congr H3.equivProd]
  simp

lemma H3.mem_center_iff (p : H3) :
    p ∈ Subgroup.center H3 ↔ p.a = 0 ∧ p.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hb : p.b = 0 := by
      have h1 := congrArg H3.c (h ⟨1, 0, 0⟩)
      simp only [H3.mul_c, add_zero, zero_add, one_mul, mul_zero] at h1
      have h' := congrArg (fun t : ZMod 3 => -p.c + t) h1
      simpa [add_assoc] using h'
    have ha : p.a = 0 := by
      have h1 := congrArg H3.c (h ⟨0, 1, 0⟩)
      simp only [H3.mul_c, add_zero, zero_add, one_mul, mul_zero] at h1
      have h' := congrArg (fun t : ZMod 3 => -p.c + t) h1
      simpa [add_assoc] using h'.symm
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩ q
    ext <;> simp [ha, hb] <;> ring

def H3.centerEquiv : Subgroup.center H3 ≃ ZMod 3 where
  toFun p := p.1.c
  invFun c := ⟨⟨0, 0, c⟩, (H3.mem_center_iff _).2 ⟨rfl, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    obtain ⟨ha, hb⟩ := (H3.mem_center_iff p).1 hp
    cases p
    apply Subtype.ext
    simp_all
  right_inv c := rfl

lemma H3.center_card : Nat.card (Subgroup.center H3) = 3 := by
  rw [Nat.card_congr H3.centerEquiv, Nat.card_zmod]

def H3.toC3 : H3 →* C3 where
  toFun p := Multiplicative.ofAdd p.a
  map_one' := rfl
  map_mul' p q := rfl

def H3.K : Subgroup H3 := H3.toC3.ker

lemma H3.mem_K_iff (p : H3) : p ∈ H3.K ↔ p.a = 0 := by
  rw [H3.K, MonoidHom.mem_ker, H3.toC3]
  change Multiplicative.ofAdd p.a = 1 ↔ p.a = 0
  constructor
  · intro h
    simpa using congrArg Multiplicative.toAdd h
  · intro h
    simp [h]

lemma H3.K_normal : H3.K.Normal := by
  unfold H3.K
  infer_instance

lemma H3.center_le_K : Subgroup.center H3 ≤ H3.K := by
  intro p hp
  rw [H3.mem_K_iff]
  exact ((H3.mem_center_iff p).1 hp).1

abbrev G3 := C3 × H3

def N3 : Subgroup G3 := (⊥ : Subgroup C3).prod H3.K

lemma N3_normal : N3.Normal := by
  haveI : H3.K.Normal := H3.K_normal
  exact (⊥ : Subgroup C3).prod_normal H3.K

lemma G3_card : Nat.card G3 = 81 := by
  rw [Nat.card_prod, C3_card, H3.card]

lemma G3_center_eq :
    Subgroup.center G3 = (⊤ : Subgroup C3).prod (Subgroup.center H3) := by
  change Subgroup.center (C3 × H3) =
    (⊤ : Subgroup C3).prod (Subgroup.center H3)
  rw [Subgroup.center_prod, CommGroup.center_eq_top]

lemma center_C3_card : Nat.card (Subgroup.center C3) = 3 := by
  rw [CommGroup.center_eq_top, Subgroup.card_top, C3_card]

lemma G3_center_card : Nat.card (Subgroup.center G3) = 9 := by
  change Nat.card (Subgroup.center (C3 × H3)) = 9
  rw [Subgroup.center_prod, nat_card_subgroup_prod, center_C3_card, H3.center_card]

lemma N3_inter_center_eq : N3 ⊓ Subgroup.center G3 =
    (⊥ : Subgroup C3).prod (Subgroup.center H3) := by
  change N3 ⊓ Subgroup.center (C3 × H3) =
    (⊥ : Subgroup C3).prod (Subgroup.center H3)
  ext p
  constructor
  · intro hp
    rw [Subgroup.mem_inf] at hp
    have hpN := hp.1
    have hpZ := hp.2
    rw [N3, Subgroup.mem_prod] at hpN
    change p ∈ Subgroup.center (C3 × H3) at hpZ
    rw [Subgroup.center_prod, Subgroup.mem_prod] at hpZ
    rw [Subgroup.mem_prod]
    exact ⟨hpN.1, hpZ.2⟩
  · intro hp
    rw [Subgroup.mem_prod] at hp
    rw [Subgroup.mem_inf]
    constructor
    · rw [N3, Subgroup.mem_prod]
      exact ⟨hp.1, H3.center_le_K hp.2⟩
    · change p ∈ Subgroup.center (C3 × H3)
      rw [Subgroup.center_prod, Subgroup.mem_prod]
      exact ⟨by rw [CommGroup.center_eq_top]; trivial, hp.2⟩

lemma N3_inter_center_card : Nat.card ↥(N3 ⊓ Subgroup.center G3) = 3 := by
  rw [N3_inter_center_eq, nat_card_subgroup_prod, Subgroup.card_bot, H3.center_card]

lemma N3_not_le_center : ¬ N3 ≤ Subgroup.center G3 := by
  intro h
  let y : H3 := ⟨0, 1, 0⟩
  have hmemN : ((1 : C3), y) ∈ N3 := by
    rw [N3, Subgroup.mem_prod]
    refine ⟨by simp, ?_⟩
    rw [H3.mem_K_iff]
  have hz := h hmemN
  change ((1 : C3), y) ∈ Subgroup.center (C3 × H3) at hz
  rw [Subgroup.center_prod, Subgroup.mem_prod] at hz
  have hyc : y ∈ Subgroup.center H3 := hz.2
  have hb : (1 : ZMod 3) = 0 := ((H3.mem_center_iff y).1 hyc).2
  exact one_ne_zero hb

lemma center_not_le_N3 : ¬ Subgroup.center G3 ≤ N3 := by
  intro h
  let c : C3 := Multiplicative.ofAdd (1 : ZMod 3)
  have hz : (c, (1 : H3)) ∈ Subgroup.center G3 := by
    change (c, (1 : H3)) ∈ Subgroup.center (C3 × H3)
    rw [Subgroup.center_prod, Subgroup.mem_prod]
    refine ⟨?_, ?_⟩
    · rw [CommGroup.center_eq_top]; trivial
    · rw [H3.mem_center_iff]; simp
  have hmem := h hz
  rw [N3, Subgroup.mem_prod] at hmem
  have hc : c = 1 := by simpa using hmem.1
  have hzero : (1 : ZMod 3) = 0 := by
    simpa [c] using congrArg Multiplicative.toAdd hc
  exact one_ne_zero hzero

def FalseClaim : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G],
    IsPGroup p G → ∀ (N : Subgroup G), N.Normal →
      Subgroup.center G ≤ N ∨ N ≤ Subgroup.center G

lemma false_claim_fails : ¬ FalseClaim := by
  intro h
  have hG2 : IsPGroup 2 G2 := by
    apply IsPGroup.of_card (n := 4)
    rw [G2_card]
    norm_num
  have hdisj := h 2 Nat.prime_two G2 hG2 N2 N2_normal
  rcases hdisj with hle | hle
  · exact center_not_le_N2 hle
  · exact N2_not_le_center hle

theorem main :
    Nat.card G2 = 16 ∧
    D4z = Subgroup.zpowers ((DihedralGroup.r 1 : D4) ^ 2) ∧
    Subgroup.center G2 = (⊤ : Subgroup C2).prod D4z ∧
    Nat.card (Subgroup.center G2) = 4 ∧
    N2.Normal ∧
    N2 ⊓ Subgroup.center G2 = (⊥ : Subgroup C2).prod D4z ∧
    Nat.card ↥(N2 ⊓ Subgroup.center G2) = 2 ∧
    ¬ N2 ≤ Subgroup.center G2 ∧
    ¬ Subgroup.center G2 ≤ N2 ∧
    Nat.card G3 = 81 ∧
    (∀ x : H3, x ∈ H3.K ↔ x.a = 0) ∧
    Subgroup.center G3 = (⊤ : Subgroup C3).prod (Subgroup.center H3) ∧
    Nat.card (Subgroup.center G3) = 9 ∧
    N3.Normal ∧
    N3 ⊓ Subgroup.center G3 = (⊥ : Subgroup C3).prod (Subgroup.center H3) ∧
    Nat.card ↥(N3 ⊓ Subgroup.center G3) = 3 ∧
    ¬ N3 ≤ Subgroup.center G3 ∧
    ¬ Subgroup.center G3 ≤ N3 ∧
    ¬ FalseClaim := by
  refine ⟨G2_card, D4z_eq_r_sq, G2_center_eq, G2_center_card, N2_normal,
    N2_inter_center_eq, N2_inter_center_card,
    N2_not_le_center, center_not_le_N2, G3_card, H3.mem_K_iff, G3_center_eq,
    G3_center_card, N3_normal, N3_inter_center_eq, N3_inter_center_card,
    N3_not_le_center, center_not_le_N3, false_claim_fails⟩

end Arche.Lessons.EasyPieces.ComparableWithCentre