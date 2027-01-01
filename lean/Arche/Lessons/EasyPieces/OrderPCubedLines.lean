import Mathlib

/-! Certificate of `x.grp.pgroups.order-p-cubed.09.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.OrderPCubedLines

namespace Ex11

open Multiplicative
open scoped commutatorElement Pointwise

/-- The cyclic group of order `p ^ 2`, written multiplicatively. -/
abbrev Cp2 (p : ℕ) := Multiplicative (ZMod (p ^ 2))

/-- The cyclic group of order `p`, written multiplicatively. -/
abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

/-- Multiplication by a unit as an automorphism of `Multiplicative (ZMod n)`. -/
noncomputable def mulByUnit {n : ℕ} (u : (ZMod n)ˣ) : MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul, mul_add]

@[simp] lemma mulByUnit_apply {n : ℕ} (u : (ZMod n)ˣ) (x : Multiplicative (ZMod n)) :
    Multiplicative.toAdd (mulByUnit u x) = (u : ZMod n) * Multiplicative.toAdd x := rfl

/-- The unit `1 + p` of `ZMod (p ^ 2)`. -/
noncomputable def onePlusPUnit (p : ℕ) : (ZMod (p ^ 2))ˣ :=
  ZMod.unitOfCoprime (1 + p) <| by
    rw [Nat.coprime_pow_right_iff two_pos]
    rw [Nat.coprime_comm]
    have h := Nat.coprime_add_mul_left_left 1 p 1
    simp

lemma coe_onePlusPUnit (p : ℕ) :
    ((onePlusPUnit p : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = (1 + p : ℕ) :=
  ZMod.coe_unitOfCoprime (1 + p) _

lemma onePlusPUnit_pow_p (p : ℕ) : (onePlusPUnit p) ^ p = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, coe_onePlusPUnit]
  have hcast : ((1 + p : ℕ) : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) := by push_cast; ring
  rw [hcast]
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [add_comm (1 : ZMod (p ^ 2)) (p : ZMod (p ^ 2)), add_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    simp only [one_pow, mul_one]
    rcases lt_or_ge m 2 with hm1 | hm2
    · have : m = 1 := by omega
      subst this
      simpa [pow_two] using hp2
    · have hzero : (p : ZMod (p ^ 2)) ^ m = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, m = 2 + k := ⟨m - 2, by omega⟩
        rw [hk, pow_add, hp2, zero_mul]
      simp [hzero]
  · intro h0
    simp at h0

/-- Hom from the cyclic group `C_n` to a group, sending the standard generator to `x`,
provided `x ^ n = 1`. -/
noncomputable def cyclicHom (n : ℕ) {G : Type*} [Group G] (x : G) (hx : x ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft <|
    ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
      rw [zmultiplesHom_apply]
      rw [← ofMul_zpow]
      have hxz : x ^ (n : ℤ) = 1 := by rw [zpow_natCast, hx]
      rw [hxz]
      simp⟩

@[simp] lemma cyclicHom_apply_ofAdd_intCast (n : ℕ) {G : Type*} [Group G]
    (x : G) (hx : x ^ n = 1) (k : ℤ) :
    cyclicHom n x hx (Multiplicative.ofAdd (k : ZMod n)) = x ^ k := by
  simp [cyclicHom, ZMod.lift_coe, zmultiplesHom_apply]

@[simp] lemma cyclicHom_apply_generator (n : ℕ) {G : Type*} [Group G]
    (x : G) (hx : x ^ n = 1) :
    cyclicHom n x hx (Multiplicative.ofAdd (1 : ZMod n)) = x := by
  simpa using cyclicHom_apply_ofAdd_intCast n x hx 1

/-- A homomorphism `Multiplicative (ZMod p) →* (ZMod (p^2))ˣ` sending `1` to `1 + p`. -/
noncomputable def unitPowHom (p : ℕ) : Multiplicative (ZMod p) →* (ZMod (p ^ 2))ˣ :=
  AddMonoidHom.toMultiplicativeLeft <|
    ZMod.lift p ⟨zmultiplesHom (Additive (ZMod (p ^ 2))ˣ) (Additive.ofMul (onePlusPUnit p)), by
      rw [zmultiplesHom_apply]
      have hz : onePlusPUnit p ^ (p : ℤ) = 1 := by
        rw [zpow_natCast, onePlusPUnit_pow_p p]
      rw [← ofMul_zpow, hz]
      simp⟩

noncomputable def unitsToMulAut (p : ℕ) : (ZMod (p ^ 2))ˣ →* MulAut (Cp2 p) where
  toFun u := mulByUnit u
  map_one' := by
    ext x
    apply Multiplicative.toAdd.injective
    simp
  map_mul' u v := by
    ext x
    apply Multiplicative.toAdd.injective
    simp [mul_assoc]

/-- The standard action of `C_p` on `C_{p^2}`, with the generator acting as multiplication
by `1 + p`. -/
noncomputable def standardAction (p : ℕ) : Cp p →* MulAut (Cp2 p) :=
  (unitsToMulAut p).comp (unitPowHom p)

/-- The recognition target `C_{p^2} ⋊ C_p` with the nontrivial action. -/
abbrev P3Group (p : ℕ) := Cp2 p ⋊[standardAction p] Cp p

/-- For a nonabelian group of order `p ^ 3` (`p` prime), the centre has order `p`. -/
lemma center_card_eq_prime {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Subgroup.center G) = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos 3).ne')
  have hpG : IsPGroup p G := IsPGroup.of_card hG
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow (p := p) (G := G) hG (by norm_num)
  have hk_le : k ≤ 3 := by
    have hdvd : p ^ k ∣ p ^ 3 := by
      rw [← hk, ← hG]
      exact Subgroup.card_subgroup_dvd_card (Subgroup.center G)
    have hle : p ^ k ≤ p ^ 3 := Nat.le_of_dvd (pow_pos hp.pos 3) hdvd
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  have hk_ne3 : k ≠ 3 := by
    intro hk3
    have hcenter_top : Subgroup.center G = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hk, hk3, hG]
    have hcomm : IsMulCommutative G := Subgroup.center_eq_top_iff.mp hcenter_top
    exact hnonab (isMulCommutative_iff.mp hcomm)
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    have hcenter2 : Nat.card (Subgroup.center G) = p ^ 2 := by rw [hk, hk2]
    have hindex : (Subgroup.center G).index = p := by
      have hmul := Subgroup.card_mul_index (H := Subgroup.center G)
      rw [hcenter2, hG] at hmul
      have h2 : p ^ 2 * (Subgroup.center G).index = p ^ 2 * p := by
        calc
          p ^ 2 * (Subgroup.center G).index = p ^ 3 := hmul
          _ = p ^ 2 * p := by ring
      exact Nat.mul_left_cancel (pow_pos hp.pos 2) h2
    have hquot : Nat.card (G ⧸ Subgroup.center G) = p := by
      rw [← Subgroup.index_eq_card]
      exact hindex
    haveI : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hquot
    have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
    exact hnonab (isMulCommutative_iff.mp hcomm)
  have hk1 : k = 1 := by omega
  rw [hk, hk1]
  simp

/-- In a nonabelian group of order `p ^ 3`, every commutator lies in the centre. -/
lemma commutator_mem_center {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos 3).ne')
  have hcenter : Nat.card (Subgroup.center G) = p := center_card_eq_prime hp hG hnonab
  have hindex : (Subgroup.center G).index = p ^ 2 := by
    have hmul := Subgroup.card_mul_index (H := Subgroup.center G)
    rw [hcenter, hG] at hmul
    have h2 : p * (Subgroup.center G).index = p * p ^ 2 := by
      calc
        p * (Subgroup.center G).index = p ^ 3 := hmul
        _ = p * p ^ 2 := by ring
    exact Nat.mul_left_cancel hp.pos h2
  have hquot_card : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
    rw [← Subgroup.index_eq_card]
    exact hindex
  have hcommquot : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hquot_card
  have hval : (QuotientGroup.mk' (Subgroup.center G)) ⁅a, b⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (isMulCommutative_iff.mp hcommquot _ _)
  have hker : (QuotientGroup.mk' (Subgroup.center G)).ker = Subgroup.center G :=
    QuotientGroup.ker_mk' (Subgroup.center G)
  rw [← hker]
  exact MonoidHom.mem_ker.mpr hval

/-- Cardinality of the cyclic group of order `p ^ 2`. -/
lemma cp2_card (p : ℕ) : Nat.card (Cp2 p) = p ^ 2 := by
  change Nat.card (ZMod (p ^ 2)) = p ^ 2
  exact Nat.card_zmod (p ^ 2)

/-- The cyclic group of order `p ^ 2` has `p ^ 2 - p` elements of order `p ^ 2`. -/
lemma cp2_order_card {p : ℕ} (hp : p.Prime) :
    Nat.card {y : Cp2 p // orderOf y = p ^ 2} = p ^ 2 - p := by
  classical
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcard : Fintype.card (Cp2 p) = p ^ 2 := by
    simp [Cp2]
  have hpow_iff : ∀ y : Cp2 p, y ^ p ≠ 1 ↔ orderOf y = p ^ 2 := by
    intro y
    constructor
    · intro hne
      have hdvd : orderOf y ∣ p ^ 2 := by
        simpa [hcard] using orderOf_dvd_card (x := y)
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).1 hdvd
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have h1 : orderOf y = 1 := by simpa using hk_eq
        have hy : y = 1 := orderOf_eq_one_iff.mp h1
        exact (hne (by simp [hy])).elim
      · have hd : orderOf y ∣ p := by
          rw [hk_eq]
          simp
        exact (hne (orderOf_dvd_iff_pow_eq_one.mp hd)).elim
      · simpa using hk_eq
    · intro hord hpow
      have hdvd : orderOf y ∣ p := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
      nlinarith [hp.two_le]
  have hbad_nat : Nat.card {y : Cp2 p // y ^ p = 1} = p := by
    have hker : Nat.card (powMonoidHom (α := Cp2 p) p).ker = p := by
      have h := IsCyclic.card_powMonoidHom_ker (G := Cp2 p) p
      rw [cp2_card p] at h
      rw [h]
      exact Nat.gcd_eq_right (dvd_pow_self p (by norm_num))
    simpa [powMonoidHom] using hker
  have hbad : Fintype.card {y : Cp2 p // y ^ p = 1} = p := by
    rw [← Nat.card_eq_fintype_card]
    exact hbad_nat
  calc
    Nat.card {y : Cp2 p // orderOf y = p ^ 2}
        = Nat.card {y : Cp2 p // y ^ p ≠ 1} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun y => (hpow_iff y).symm)
    _ = Fintype.card {y : Cp2 p // ¬ y ^ p = 1} := Nat.card_eq_fintype_card
    _ = Fintype.card (Cp2 p) - Fintype.card {y : Cp2 p // y ^ p = 1} :=
          Fintype.card_subtype_compl (fun y : Cp2 p => y ^ p = 1)
    _ = p ^ 2 - p := by rw [hcard, hbad]

/-- Labels for the nine lines of the question. -/
inductive Step where
  | A | B | C | D | E | F | G | H | I
  deriving DecidableEq

/-- The seven lines that belong in the proof. -/
def Accepted : Step → Prop
  | .A | .B | .C | .D | .E | .F | .G => True
  | .H | .I => False

/-- The strict inequalities specified by the solution force the ordering `A, ..., G`. -/
lemma forced_order (r : Step → Fin 7)
    (hAB : r .A < r .B) (hAC : r .A < r .C) (hBC : r .B < r .C)
    (hCD : r .C < r .D) (hDE : r .D < r .E) (hEF : r .E < r .F)
    (hFG : r .F < r .G) :
    r .A = 0 ∧ r .B = 1 ∧ r .C = 2 ∧ r .D = 3 ∧
    r .E = 4 ∧ r .F = 5 ∧ r .G = 6 := by
  have h1 : (r .A).val < (r .B).val := hAB
  have h2 : (r .B).val < (r .C).val := hBC
  have h3 : (r .C).val < (r .D).val := hCD
  have h4 : (r .D).val < (r .E).val := hDE
  have h5 : (r .E).val < (r .F).val := hEF
  have h6 : (r .F).val < (r .G).val := hFG
  have hB := (r .B).isLt
  have hC := (r .C).isLt
  have hD := (r .D).isLt
  have hE := (r .E).isLt
  have hF := (r .F).isLt
  have hG := (r .G).isLt
  have hA0 : (r .A).val = 0 := by omega
  have hB1 : (r .B).val = 1 := by omega
  have hC2 : (r .C).val = 2 := by omega
  have hD3 : (r .D).val = 3 := by omega
  have hE4 : (r .E).val = 4 := by omega
  have hF5 : (r .F).val = 5 := by omega
  have hG6 : (r .G).val = 6 := by omega
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · simpa using hA0
  · simpa using hB1
  · simpa using hC2
  · simpa using hD3
  · simpa using hE4
  · simpa using hF5
  · simpa using hG6

/-- The standard generator `ofAdd 1` has order `p ^ 2` in `C_{p^2}`. -/
lemma cp2_generator_order (p : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = p ^ 2 := by
  rw [orderOf_ofAdd_eq_addOrderOf]
  exact ZMod.addOrderOf_one (p ^ 2)

/-- Every element of `C_{p^2}` is a power of the standard generator. -/
lemma cp2_generator_generates {p : ℕ} (hp : p.Prime) :
    ∀ y : Cp2 p, y ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) := by
  intro y
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (n := p ^ 2) (Multiplicative.toAdd y)
  refine ⟨(n : ℤ), ?_⟩
  change Multiplicative.ofAdd (1 : ZMod (p ^ 2)) ^ (n : ℤ) = y
  rw [zpow_natCast]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change (n : ℕ) • (1 : ZMod (p ^ 2)) = Multiplicative.toAdd y
  rw [← hn, nsmul_eq_mul, mul_one]

/-- In the cyclic group of order `p^2`, the set of generators is a two-element set
precisely when `p = 2`. -/
lemma cp2_order_set_eq_pair_iff {p : ℕ} (hp : p.Prime) :
    ((({y : Cp2 p | orderOf y = p ^ 2} : Set (Cp2 p)) =
        {Multiplicative.ofAdd (1 : ZMod (p ^ 2)),
         (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))⁻¹}) ↔ p = 2) := by
  let g : Cp2 p := Multiplicative.ofAdd (1 : ZMod (p ^ 2))
  have hgen : orderOf g = p ^ 2 := cp2_generator_order p
  have hne_gen : g ≠ g⁻¹ := by
    intro h
    have hsq : g ^ 2 = 1 := by
      rw [pow_two]
      calc
        g * g = g * g⁻¹ := congrArg (g * ·) h
        _ = 1 := mul_inv_cancel g
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [hgen] at hdvd
    have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    nlinarith [hp.two_le]
  have hpair_card : ({g, g⁻¹} : Set (Cp2 p)).ncard = 2 := Set.ncard_pair hne_gen
  have hS_card : ({y : Cp2 p | orderOf y = p ^ 2} : Set (Cp2 p)).ncard = p ^ 2 - p := by
    rw [Set.ncard_ofPred]
    exact cp2_order_card hp
  constructor
  · intro hset
    have hEq : p ^ 2 - p = 2 := by
      have h := hS_card
      rw [hset, hpair_card] at h
      exact h.symm
    by_contra hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hmul : p * (p - 1) = 2 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_two]
      exact hEq
    have hge : p * (p - 1) ≥ 3 * 2 := by
      exact Nat.mul_le_mul hp3 (by omega)
    omega
  · intro hp2
    subst p
    have hpair_sub : ({g, g⁻¹} : Set (Cp2 2)) ⊆ {y : Cp2 2 | orderOf y = 4} := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · show orderOf g = 4
        simpa using hgen
      · show orderOf g⁻¹ = 4
        rw [orderOf_inv]
        simpa using hgen
    have hS2 : ({y : Cp2 2 | orderOf y = 4} : Set (Cp2 2)).ncard = 2 := by
      have h := hS_card
      norm_num at h
      exact h
    have hpair2 : ({g, g⁻¹} : Set (Cp2 2)).ncard = 2 := by
      simpa using hpair_card
    exact (Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hS2, hpair2])).symm

/-- In a nonabelian group of order `p ^ 3`, the centre has index `p ^ 2`. -/
lemma center_index_eq_prime_sq {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    (Subgroup.center G).index = p ^ 2 := by
  have hcenter : Nat.card (Subgroup.center G) = p := center_card_eq_prime hp hG hnonab
  have hmul := Subgroup.card_mul_index (H := Subgroup.center G)
  rw [hcenter, hG] at hmul
  have h2 : p * (Subgroup.center G).index = p * p ^ 2 := by
    calc
      p * (Subgroup.center G).index = p ^ 3 := hmul
      _ = p * p ^ 2 := by ring
  exact Nat.mul_left_cancel hp.pos h2

/-- The quotient of a nonabelian group of order `p ^ 3` by its centre has order `p ^ 2`. -/
lemma quotient_center_card {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
  rw [← Subgroup.index_eq_card]
  exact center_index_eq_prime_sq hp hG hnonab

/-- Every `p`-th power in a nonabelian group of order `p ^ 3` lies in the centre. -/
lemma pow_mem_center {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) (g : G) :
    g ^ p ∈ Subgroup.center G := by
  classical
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos 3).ne')
  have hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 :=
    quotient_center_card hp hG hnonab
  let Q := G ⧸ Subgroup.center G
  let q : Q := QuotientGroup.mk' (Subgroup.center G) g
  have hdvd : orderOf q ∣ p ^ 2 := by
    have hq := orderOf_dvd_natCard (G := Q) q
    change orderOf q ∣ Nat.card (G ⧸ Subgroup.center G) at hq
    rwa [hcardQ] at hq
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    have hqcard : orderOf q = p ^ 2 := by rw [hk_eq, hk2]
    have htop : Subgroup.zpowers q = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hqcard, hcardQ]
    haveI : IsCyclic Q := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q, htop⟩
    have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
    exact hnonab (isMulCommutative_iff.mp hcomm)
  have hdvd_p : orderOf q ∣ p := by
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [hk_eq]
      simp
    · rw [hk_eq]
      simpa using dvd_refl p
  have hqpow : q ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_p
  change (QuotientGroup.mk' (Subgroup.center G) g) ^ p = 1 at hqpow
  rw [← map_pow] at hqpow
  have hker : g ^ p ∈ (QuotientGroup.mk' (Subgroup.center G)).ker :=
    MonoidHom.mem_ker.mpr hqpow
  rwa [QuotientGroup.ker_mk'] at hker

/-- Every element of the centre has `p`-th power equal to `1`. -/
lemma center_pow_prime_eq_one {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) {z : G} (hz : z ∈ Subgroup.center G) :
    z ^ p = 1 := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos 3).ne')
  have hcenter : Nat.card (Subgroup.center G) = p := center_card_eq_prime hp hG hnonab
  let z' : Subgroup.center G := ⟨z, hz⟩
  have h := @pow_card_eq_one' (Subgroup.center G) _ z'
  rw [hcenter] at h
  exact congr_arg Subtype.val h

/-- Commutators have `p`-th power equal to `1`. -/
lemma commutator_pow_prime_eq_one {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) (a b : G) :
    ⁅a, b⁆ ^ p = 1 := by
  exact center_pow_prime_eq_one hp hG hnonab (commutator_mem_center hp hG hnonab a b)

/-- If `⁅b,a⁆` is central, then `b^n a = ⁅b,a⁆^n a b^n`. -/
lemma pow_mul_eq_central_commutator {G : Type*} [Group G] (a b : G)
    (hc : ⁅b, a⁆ ∈ Subgroup.center G) :
    ∀ n : ℕ, b ^ n * a = ⁅b, a⁆ ^ n * a * b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hcb : Commute b ⁅b, a⁆ := Subgroup.mem_center_iff.mp hc b
      have hba : b * a = ⁅b, a⁆ * a * b := by
        rw [commutatorElement_def]
        group
      calc
        b ^ (n + 1) * a = (b * b ^ n) * a := by rw [pow_succ']
        _ = b * (b ^ n * a) := by rw [mul_assoc]
        _ = b * (⁅b, a⁆ ^ n * a * b ^ n) := by rw [ih]
        _ = (b * ⁅b, a⁆ ^ n) * a * b ^ n := by group
        _ = (⁅b, a⁆ ^ n * b) * a * b ^ n := by rw [(hcb.pow_right n).eq]
        _ = ⁅b, a⁆ ^ n * (b * a) * b ^ n := by group
        _ = ⁅b, a⁆ ^ n * (⁅b, a⁆ * a * b) * b ^ n := by rw [hba]
        _ = ⁅b, a⁆ ^ (n + 1) * a * b ^ (n + 1) := by
          rw [pow_succ, pow_succ']
          group

/-- In a class-two group, `(a b)^n = ⁅b,a⁆^(n choose 2) a^n b^n`. -/
lemma pow_mul_eq_central_commutator_pow {G : Type*} [Group G] (a b : G)
    (hc : ⁅b, a⁆ ∈ Subgroup.center G) :
    ∀ n : ℕ, (a * b) ^ n = ⁅b, a⁆ ^ (Nat.choose n 2) * a ^ n * b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hbn := pow_mul_eq_central_commutator a b hc n
      have hca : Commute ⁅b, a⁆ a := (Subgroup.mem_center_iff.mp hc a).symm
      have hcb : Commute ⁅b, a⁆ b := (Subgroup.mem_center_iff.mp hc b).symm
      calc
        (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := by rw [pow_succ]
        _ = ⁅b, a⁆ ^ (Nat.choose n 2) * a ^ n * (b ^ n * a) * b := by
          rw [ih]
          group
        _ = ⁅b, a⁆ ^ (Nat.choose n 2) * a ^ n *
            (⁅b, a⁆ ^ n * a * b ^ n) * b := by rw [hbn]
        _ = ⁅b, a⁆ ^ (Nat.choose n 2 + n) * a ^ (n + 1) * b ^ (n + 1) := by
          have hcomm : Commute (a ^ n) (⁅b, a⁆ ^ n) := hca.symm.pow_pow n n
          have hstep : a ^ n * (⁅b, a⁆ ^ n * a * b ^ n) =
              ⁅b, a⁆ ^ n * (a ^ n * a * b ^ n) := by
            calc
              a ^ n * (⁅b, a⁆ ^ n * a * b ^ n) =
                  (a ^ n * ⁅b, a⁆ ^ n) * (a * b ^ n) := by group
              _ = (⁅b, a⁆ ^ n * a ^ n) * (a * b ^ n) := by rw [hcomm.eq]
              _ = ⁅b, a⁆ ^ n * (a ^ n * a * b ^ n) := by group
          calc
            ⁅b, a⁆ ^ (Nat.choose n 2) * a ^ n *
                (⁅b, a⁆ ^ n * a * b ^ n) * b =
                ⁅b, a⁆ ^ (Nat.choose n 2) *
                  (a ^ n * (⁅b, a⁆ ^ n * a * b ^ n)) * b := by group
            _ = ⁅b, a⁆ ^ (Nat.choose n 2) *
                  (⁅b, a⁆ ^ n * (a ^ n * a * b ^ n)) * b := by rw [hstep]
            _ = ⁅b, a⁆ ^ (Nat.choose n 2 + n) * a ^ (n + 1) * b ^ (n + 1) := by
              rw [pow_add, pow_succ, pow_succ]
              group
        _ = ⁅b, a⁆ ^ (Nat.choose (n + 1) 2) * a ^ (n + 1) * b ^ (n + 1) := by
          have hchoose : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          rw [hchoose]

/-- For odd prime `p`, the `p`-th power map is a homomorphism into the centre. -/
lemma pow_prime_hom {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hpodd : Odd p) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    ∃ f : G →* G, (∀ g : G, f g = g ^ p) ∧
      (∀ g : G, f g ∈ Subgroup.center G) := by
  classical
  have hpgt2 : 2 < p := by
    have h2 := hp.two_le
    rcases hpodd with ⟨k, hk⟩
    omega
  let f : G →* G :=
    { toFun := fun g => g ^ p
      map_one' := one_pow p
      map_mul' := fun a b => ?_ }
  refine ⟨f, fun g => rfl, fun g => pow_mem_center hp hG hnonab g⟩
  let c : G := ⁅b, a⁆
  have hc : c ∈ Subgroup.center G := commutator_mem_center hp hG hnonab b a
  have hcpow : c ^ p = 1 := center_pow_prime_eq_one hp hG hnonab hc
  have hdvd : p ∣ Nat.choose p 2 := hp.dvd_choose_self (by norm_num) hpgt2
  obtain ⟨k, hk⟩ := hdvd
  have hchoose : c ^ (Nat.choose p 2) = 1 := by
    rw [hk, pow_mul, hcpow, one_pow]
  have hformula := pow_mul_eq_central_commutator_pow a b hc p
  change (a * b) ^ p = a ^ p * b ^ p
  rw [hformula, hchoose, one_mul]

/-- The cyclic subgroup generated by an element of order `p ^ 2` has order `p ^ 2`,
index `p`, and is normal. -/
lemma zpowers_card_index_normal {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (x : G) (hx : orderOf x = p ^ 2) :
    Nat.card (Subgroup.zpowers x) = p ^ 2 ∧
      (Subgroup.zpowers x).index = p ∧
      (Subgroup.zpowers x).Normal := by
  have hcard : Nat.card (Subgroup.zpowers x) = p ^ 2 := by
    rw [Nat.card_zpowers, hx]
  have hidx : (Subgroup.zpowers x).index = p := by
    have hmul := Subgroup.card_mul_index (H := Subgroup.zpowers x)
    rw [hcard, hG] at hmul
    have hcancel : p ^ 2 * (Subgroup.zpowers x).index = p ^ 2 * p := by
      calc
        p ^ 2 * (Subgroup.zpowers x).index = p ^ 3 := hmul
        _ = p ^ 2 * p := by ring
    exact Nat.mul_left_cancel (pow_pos hp.pos 2) hcancel
  have hmin : (Nat.card G).minFac = p := by
    rw [hG]
    exact hp.pow_minFac (by norm_num)
  have hnormal : (Subgroup.zpowers x).Normal :=
    Subgroup.normal_of_index_eq_minFac_card (by rw [hidx, hmin])
  exact ⟨hcard, hidx, hnormal⟩

/-- The kernel of the `p`-th power map has order `p ^ 2`, does not contain `x`, and has
index `p`. -/
lemma powHom_ker_props {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (f : G →* G) (hf : ∀ g, f g = g ^ p)
    (hfcenter : ∀ g, f g ∈ Subgroup.center G)
    (x : G) (hx : orderOf x = p ^ 2) :
    Nat.card f.ker = p ^ 2 ∧ x ∉ f.ker ∧ f.ker.index = p := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos 3).ne')
  have hxpow_ne : x ^ p ≠ 1 := by
    intro hpow
    have hdvd : orderOf x ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hx] at hdvd
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  have hxnot : x ∉ f.ker := by
    intro hxker
    have hfx : f x = 1 := MonoidHom.mem_ker.mp hxker
    have hpow : x ^ p = 1 := by simpa [hf x] using hfx
    exact hxpow_ne hpow
  have hrange_le : f.range ≤ Subgroup.center G := by
    rintro z ⟨g, rfl⟩
    exact hfcenter g
  have hcenter_card : Nat.card (Subgroup.center G) = p :=
    center_card_eq_prime hp hG hnonab
  have hrange_dvd : Nat.card f.range ∣ p := by
    rw [← hcenter_card]
    exact Subgroup.card_dvd_of_le hrange_le
  have hrange_ne_one : Nat.card f.range ≠ 1 := by
    intro h1
    have hbot : f.range = ⊥ := (f.range.eq_bot_iff_card).mpr h1
    have hmem : f x ∈ f.range := ⟨x, rfl⟩
    rw [hbot] at hmem
    have hfx : f x = 1 := by simpa using hmem
    exact hxnot (MonoidHom.mem_ker.mpr hfx)
  have hrange_card : Nat.card f.range = p := by
    rcases hp.eq_one_or_self_of_dvd _ hrange_dvd with h1 | hp'
    · exact (hrange_ne_one h1).elim
    · exact hp'
  have hidx : f.ker.index = p := by
    rw [Subgroup.index_ker, hrange_card]
  have hker_card : Nat.card f.ker = p ^ 2 := by
    have hmul : Nat.card f.ker * Nat.card f.range = Nat.card G :=
      Subgroup.card_ker_mul_card_range f
    rw [hrange_card, hG] at hmul
    have hcancel : Nat.card f.ker * p = p ^ 2 * p := by
      calc
        Nat.card f.ker * p = p ^ 3 := hmul
        _ = p ^ 2 * p := by ring
    exact Nat.mul_right_cancel hp.pos hcancel
  exact ⟨hker_card, hxnot, hidx⟩

/-- The intersection of the `p`-th power kernel with `⟨x⟩` is `⟨x ^ p⟩`, and there is an
element of order `p` in the kernel outside `⟨x⟩`. -/
lemma ker_inf_zpowers_props {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (x : G) (hx : orderOf x = p ^ 2)
    (f : G →* G) (hf : ∀ g, f g = g ^ p)
    (hker : Nat.card f.ker = p ^ 2)
    (hxnot : x ∉ f.ker) :
    f.ker ⊓ Subgroup.zpowers x = Subgroup.zpowers (x ^ p) ∧
      Nat.card ↥(f.ker ⊓ Subgroup.zpowers x) = p ∧
      ∃ y₀ : G, y₀ ∈ f.ker ∧ y₀ ∉ Subgroup.zpowers x ∧ orderOf y₀ = p := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos 3).ne')
  let N : Subgroup G := Subgroup.zpowers x
  let K : Subgroup G := f.ker
  let H : Subgroup G := K ⊓ N
  have hNcard : Nat.card N = p ^ 2 := by
    rw [show N = Subgroup.zpowers x from rfl, Nat.card_zpowers, hx]
  have hfxp : f (x ^ p) = 1 := by
    rw [hf (x ^ p)]
    calc
      (x ^ p) ^ p = x ^ (p * p) := by rw [pow_mul]
      _ = x ^ (p ^ 2) := by rw [pow_two]
      _ = 1 := by simpa [hx] using pow_orderOf_eq_one x
  have hleA_K : Subgroup.zpowers (x ^ p) ≤ K :=
    Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hfxp)
  have hleA_N : Subgroup.zpowers (x ^ p) ≤ N :=
    Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x p)
  let A : Subgroup G := Subgroup.zpowers (x ^ p)
  have hleA_H : A ≤ H := le_inf hleA_K hleA_N
  have hAcard : Nat.card A = p := by
    rw [show A = Subgroup.zpowers (x ^ p) from rfl, Nat.card_zpowers, orderOf_pow, hx]
    have hgcd : Nat.gcd (p ^ 2) p = p := Nat.gcd_eq_right (dvd_pow_self p (by norm_num))
    rw [hgcd, pow_two]
    exact Nat.mul_div_cancel_left p hp.pos
  have hH_dvd_p : p ∣ Nat.card H := by
    have hdvd := Subgroup.card_dvd_of_le hleA_H
    rwa [hAcard] at hdvd
  have hH_dvd_p2 : Nat.card H ∣ p ^ 2 := by
    have hdvd := Subgroup.card_dvd_of_le (show H ≤ N from inf_le_right)
    rwa [hNcard] at hdvd
  have hHcard : Nat.card H = p := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).1 hH_dvd_p2
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rw [hk_eq] at hH_dvd_p
      simp at hH_dvd_p
      exact (hp.ne_one hH_dvd_p).elim
    · rw [hk_eq]
      simp
    · exfalso
      have hHeqN : H = N := by
        apply Subgroup.eq_of_le_of_card_ge (show H ≤ N from inf_le_right)
        rw [hk_eq, hNcard]
      have hxH : x ∈ H := by
        rw [hHeqN]
        exact Subgroup.mem_zpowers x
      have hxK : x ∈ K := (Subgroup.mem_inf.mp hxH).1
      exact hxnot hxK
  have hH_eq_A : H = A := by
    exact (Subgroup.eq_of_le_of_card_ge hleA_H (by rw [hHcard, hAcard])).symm
  have hK_not_le_N : ¬ K ≤ N := by
    intro hle
    have hHK : H = K := inf_eq_left.mpr hle
    rw [hHK, hker] at hHcard
    nlinarith [hp.two_le]
  have hy_exists : ∃ y : G, y ∈ K ∧ y ∉ N := by
    by_contra hnone
    apply hK_not_le_N
    intro y hy
    by_contra hyN
    exact hnone ⟨y, hy, hyN⟩
  obtain ⟨y₀, hy₀K, hy₀N⟩ := hy_exists
  have hy₀pow : y₀ ^ p = 1 := by
    have hfy : f y₀ = 1 := MonoidHom.mem_ker.mp hy₀K
    simpa [hf y₀] using hfy
  have hy₀dvd : orderOf y₀ ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hy₀pow
  have hy₀ne : y₀ ≠ 1 := by
    intro h1
    apply hy₀N
    rw [h1]
    exact Subgroup.one_mem N
  have hy₀ord : orderOf y₀ = p := by
    rcases hp.eq_one_or_self_of_dvd _ hy₀dvd with h1 | hp'
    · exact (hy₀ne (orderOf_eq_one_iff.mp h1)).elim
    · exact hp'
  refine ⟨?_, ?_, ⟨y₀, ?_, ?_, hy₀ord⟩⟩
  · exact hH_eq_A
  · exact hHcard
  · exact hy₀K
  · exact hy₀N

lemma pow_eq_one_add_mul_of_sq_zero {R : Type*} [CommRing R] {x : R}
    (hx : x ^ 2 = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + (n : R) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      have hxx : x * x = 0 := by simpa [pow_two] using hx
      rw [mul_add, mul_one, add_mul, one_mul, mul_assoc, hxx, mul_zero, add_zero]
      push_cast
      ring

lemma conj_pow_apply_eq_pow {G : Type*} [Group G] (a x : G) (r n : ℕ)
    (h : a * x * a⁻¹ = x ^ r) :
    ((MulAut.conj a) ^ n) x = x ^ (r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        ((MulAut.conj a) ^ (n + 1)) x
            = ((MulAut.conj a) ^ n * MulAut.conj a) x := by rw [pow_succ]
        _ = ((MulAut.conj a) ^ n) ((MulAut.conj a) x) := by rw [MulAut.mul_apply]
        _ = ((MulAut.conj a) ^ n) (x ^ r) := by
              rw [MulAut.conj_apply, h]
        _ = (((MulAut.conj a) ^ n) x) ^ r := by rw [map_pow]
        _ = (x ^ (r ^ n)) ^ r := by rw [ih]
        _ = x ^ (r ^ (n + 1)) := by rw [← pow_mul, pow_succ]

lemma conj_power_modEq {p : ℕ} {G : Type*} [Group G] {a x : G} {r : ℕ}
    (hx : orderOf x = p ^ 2) (hap : a ^ p = 1)
    (hconj : a * x * a⁻¹ = x ^ r) :
    r ^ p ≡ 1 [MOD p ^ 2] := by
  have hiter := conj_pow_apply_eq_pow a x r p hconj
  have hφp : (MulAut.conj a) ^ p = 1 := by
    have h := map_pow (MulAut.conj : G →* MulAut G) a p
    rw [← h, hap]
    ext z
    simp
  have hxp : x ^ (r ^ p) = x := by
    rw [← hiter, hφp]
    rfl
  have hmod : r ^ p ≡ 1 [MOD orderOf x] := by
    exact (pow_eq_pow_iff_modEq (x := x)).mp (by simpa using hxp)
  rwa [hx] at hmod

lemma coprime_exponent_of_order {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    {x : G} {r : ℕ} (hx : orderOf x = p ^ 2) (hord : orderOf (x ^ r) = p ^ 2) :
    Nat.Coprime r p := by
  have hnot : ¬ p ∣ r := by
    intro hpr
    obtain ⟨s, rfl⟩ := hpr
    have hxp_ord : orderOf (x ^ p) = p := by
      rw [orderOf_pow' (x := x) hp.ne_zero, hx]
      have hgcd : Nat.gcd (p ^ 2) p = p := Nat.gcd_eq_right (dvd_pow_self p (by norm_num))
      rw [hgcd, pow_two]
      exact Nat.mul_div_cancel_left p hp.pos
    rw [pow_mul] at hord
    have hdvd : orderOf ((x ^ p) ^ s) ∣ p := by
      have h := orderOf_pow_dvd (x := x ^ p) s
      rwa [hxp_ord] at h
    have hle : p ^ 2 ≤ p := by
      calc
        p ^ 2 = orderOf ((x ^ p) ^ s) := hord.symm
        _ ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  exact (hp.coprime_iff_not_dvd.mpr hnot).symm

lemma exists_nat_pow_eq_of_mem_zpowers {G : Type*} [Group G] {x y : G}
    (hxpos : 0 < orderOf x) (hy : y ∈ Subgroup.zpowers x) :
    ∃ r : ℕ, x ^ r = y := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  let r : ℕ := (k % (orderOf x : ℤ)).toNat
  refine ⟨r, ?_⟩
  have hnonneg : 0 ≤ k % (orderOf x : ℤ) :=
    Int.emod_nonneg k (by exact_mod_cast hxpos.ne')
  have hrcast : (r : ℤ) = k % (orderOf x : ℤ) := Int.toNat_of_nonneg hnonneg
  calc
    x ^ r = x ^ (r : ℤ) := by rw [zpow_natCast]
    _ = x ^ (k % (orderOf x : ℤ)) := by rw [hrcast]
    _ = x ^ k := zpow_mod_orderOf x k
    _ = y := hk

lemma mod_prime_of_pow_modEq {p r : ℕ} (hp : p.Prime)
    (h : r ^ p ≡ 1 [MOD p ^ 2]) : r ≡ 1 [MOD p] := by
  have hpdiv : p ∣ p ^ 2 := by
    rw [pow_two]
    exact dvd_mul_right p p
  have h1 : r ^ p ≡ 1 [MOD p] := h.of_dvd hpdiv
  have h2 : r ^ p ≡ r [MOD p] := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hz : ((r : ZMod p) ^ p) = (r : ZMod p) := ZMod.pow_card (r : ZMod p)
    have hz' : ((r ^ p : ℕ) : ZMod p) = (r : ZMod p) := by
      push_cast
      exact hz
    exact (ZMod.natCast_eq_natCast_iff (r ^ p) r p).mp hz'
  exact h2.symm.trans h1

lemma conjugate_props {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) {x : G} (hx : orderOf x = p ^ 2)
    (hNnormal : (Subgroup.zpowers x).Normal)
    {y0 : G} (hy0pow : y0 ^ p = 1) :
    ∃ r : ℕ, y0 * x * y0⁻¹ = x ^ r ∧
      Nat.Coprime r p ∧ r ^ p ≡ 1 [MOD p ^ 2] ∧ r ≡ 1 [MOD p] := by
  have hmem : y0 * x * y0⁻¹ ∈ Subgroup.zpowers x :=
    hNnormal.conj_mem x (Subgroup.mem_zpowers x) y0
  have hxpos : 0 < orderOf x := by rw [hx]; exact pow_pos hp.pos 2
  obtain ⟨r, hr⟩ := exists_nat_pow_eq_of_mem_zpowers hxpos hmem
  have hconj : y0 * x * y0⁻¹ = x ^ r := hr.symm
  have hord_conj : orderOf (y0 * x * y0⁻¹) = p ^ 2 := by
    have h := MulEquiv.orderOf_eq (MulAut.conj y0) x
    simpa [MulAut.conj_apply, hx] using h
  have hord_r : orderOf (x ^ r) = p ^ 2 := by rw [← hconj]; exact hord_conj
  exact ⟨r, hconj, coprime_exponent_of_order hp hx hord_r,
    conj_power_modEq hx hy0pow hconj, mod_prime_of_pow_modEq hp (conj_power_modEq hx hy0pow hconj)⟩

lemma eq_one_add_mul_of_modEq_one {p r : ℕ} (hp : p.Prime) (hr : r ≡ 1 [MOD p]) :
    ∃ k : ℕ, r = 1 + k * p := by
  have hmod : r % p = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hr
  refine ⟨r / p, ?_⟩
  have hdiv := Nat.div_add_mod r p
  rw [hmod] at hdiv
  calc
    r = p * (r / p) + 1 := hdiv.symm
    _ = 1 + r / p * p := by rw [add_comm, mul_comm]

lemma commute_iff_dvd_k {p k : ℕ} {G : Type*} [Group G] {x y0 : G}
    (hp : p.Prime) (hx : orderOf x = p ^ 2)
    (hconj : y0 * x * y0⁻¹ = x ^ (1 + k * p)) :
    Commute y0 x ↔ p ∣ k := by
  constructor
  · intro hcommc
    have hconjx : y0 * x * y0⁻¹ = x := by
      rw [Commute] at hcommc
      calc
        y0 * x * y0⁻¹ = (x * y0) * y0⁻¹ := by rw [hcommc]
        _ = x := by simp
    have hpow : x ^ (1 + k * p) = x ^ 1 := by
      rw [pow_one, ← hconj, hconjx]
    have hmod : (1 + k * p) ≡ 1 [MOD p ^ 2] := by
      have hmod' : 1 + k * p ≡ 1 [MOD orderOf x] :=
        (pow_eq_pow_iff_modEq (x := x)).mp hpow
      rwa [hx] at hmod'
    have hdvd : p ^ 2 ∣ (1 + k * p) - 1 :=
      (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + k * p)).mp hmod.symm
    have hsub : (1 + k * p) - 1 = k * p := by omega
    rw [hsub, pow_two] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd
  · intro hpk
    have hdvd : p ^ 2 ∣ k * p := by
      obtain ⟨t, rfl⟩ := hpk
      refine ⟨t, ?_⟩
      rw [pow_two]
      ring
    have hmodeq : (1 + k * p) ≡ 1 [MOD p ^ 2] := by
      have hzero : k * p ≡ 0 [MOD p ^ 2] :=
        Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa using Nat.ModEq.add_left 1 hzero
    have hmodord : (1 + k * p) ≡ 1 [MOD orderOf x] := by rwa [hx]
    have hxeq : x ^ (1 + k * p) = x := by
      have := (pow_eq_pow_iff_modEq (x := x)).mpr hmodord
      simpa using this
    have hconjx : y0 * x * y0⁻¹ = x := by rw [hconj, hxeq]
    rw [Commute]
    exact mul_inv_eq_iff_eq_mul.mp hconjx

lemma not_dvd_k_of_nonabelian {p k : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) {x y0 : G} (hx : orderOf x = p ^ 2)
    (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hconj : y0 * x * y0⁻¹ = x ^ (1 + k * p))
    (hcommabel : Commute y0 x → ∀ a b : G, a * b = b * a) :
    ¬ p ∣ k := by
  intro hpk
  have hcomm : Commute y0 x := (commute_iff_dvd_k hp hx hconj).mpr hpk
  exact hnonab (hcommabel hcomm)


lemma ofAdd_natCast_eq_pow (n k : ℕ) :
    Multiplicative.ofAdd (k : ZMod n) =
      (Multiplicative.ofAdd (1 : ZMod n)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)
            = Multiplicative.ofAdd ((k : ZMod n) + 1) := by
              rw [Nat.cast_add, Nat.cast_one]
        _ = Multiplicative.ofAdd (k : ZMod n) * Multiplicative.ofAdd 1 := rfl
        _ = (Multiplicative.ofAdd (1 : ZMod n)) ^ k *
              Multiplicative.ofAdd (1 : ZMod n) := by rw [ih]
        _ = (Multiplicative.ofAdd (1 : ZMod n)) ^ (k + 1) := by rw [pow_succ]

@[simp] lemma cyclicHom_apply_ofAdd_natCast (n : ℕ) {G : Type*} [Group G]
    (x : G) (hx : x ^ n = 1) (k : ℕ) :
    cyclicHom n x hx (Multiplicative.ofAdd (k : ZMod n)) = x ^ k := by
  have hk : (((k : ℤ) : ZMod n) = (k : ZMod n)) := by norm_cast
  rw [← hk, cyclicHom_apply_ofAdd_intCast]
  exact zpow_natCast x k

lemma cyclicHom_injective_of_order {n : ℕ} [NeZero n] {G : Type*} [Group G]
    {x : G} (hx : orderOf x = n) (hpow : x ^ n = 1) :
    Function.Injective (cyclicHom n x hpow) := by
  intro u v huv
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (n := n) (Multiplicative.toAdd u)
  obtain ⟨b, hb⟩ := ZMod.natCast_zmod_surjective (n := n) (Multiplicative.toAdd v)
  have hu : u = Multiplicative.ofAdd (a : ZMod n) := by
    apply Multiplicative.toAdd.injective
    simpa using ha.symm
  have hv : v = Multiplicative.ofAdd (b : ZMod n) := by
    apply Multiplicative.toAdd.injective
    simpa using hb.symm
  rw [hu, hv] at huv
  have hpowEq : x ^ a = x ^ b := by
    simpa [cyclicHom_apply_ofAdd_natCast] using huv
  have hmod : a ≡ b [MOD orderOf x] :=
    (pow_eq_pow_iff_modEq (x := x)).mp hpowEq
  rw [hx] at hmod
  have hcast : (a : ZMod n) = (b : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff a b n).mpr hmod
  rw [hu, hv, hcast]

lemma cyclicHom_mem_zpowers {n : ℕ} [NeZero n] {G : Type*} [Group G]
    {x : G} (hxpow : x ^ n = 1)
    (a : Multiplicative (ZMod n)) :
    cyclicHom n x hxpow a ∈ Subgroup.zpowers x := by
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (n := n) (Multiplicative.toAdd a)
  have ha : a = Multiplicative.ofAdd (k : ZMod n) := by
    apply Multiplicative.toAdd.injective
    simpa using hk.symm
  rw [ha, cyclicHom_apply_ofAdd_natCast]
  exact Subgroup.npow_mem_zpowers x k

lemma cp_card (p : ℕ) : Nat.card (Cp p) = p := by
  change Nat.card (ZMod p) = p
  exact Nat.card_zmod p

@[simp] lemma unitPowHom_apply_ofAdd_intCast (p : ℕ) (k : ℤ) :
    unitPowHom p (Multiplicative.ofAdd (k : ZMod p)) =
      (onePlusPUnit p) ^ k := by
  simp [unitPowHom, ZMod.lift_coe, zmultiplesHom_apply]

lemma unitPowHom_generator (p : ℕ) :
    unitPowHom p (Multiplicative.ofAdd (1 : ZMod p)) = onePlusPUnit p := by
  have h : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by norm_num
  rw [h, unitPowHom_apply_ofAdd_intCast]
  simp

lemma standardAction_generator_generator (p : ℕ) :
    standardAction p (Multiplicative.ofAdd (1 : ZMod p))
      (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) =
    Multiplicative.ofAdd ((1 + p : ℕ) : ZMod (p ^ 2)) := by
  apply Multiplicative.toAdd.injective
  simp [standardAction, unitsToMulAut, mulByUnit,
    unitPowHom_generator, coe_onePlusPUnit]

lemma conj_pow_eq_pow {G : Type*} [Group G] (a x : G) (r m : ℕ)
    (h : a * x * a⁻¹ = x ^ r) :
    (a ^ m) * x * (a ^ m)⁻¹ = x ^ (r ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hconjpow : (a ^ m) * (x ^ r) * (a ^ m)⁻¹ =
          ((a ^ m) * x * (a ^ m)⁻¹) ^ r := by
        exact (conj_pow (i := r) (a := a ^ m) (b := x)).symm
      calc
        (a ^ (m + 1)) * x * (a ^ (m + 1))⁻¹
            = a ^ m * (a * x * a⁻¹) * (a ^ m)⁻¹ := by
              rw [pow_succ]
              group
        _ = a ^ m * (x ^ r) * (a ^ m)⁻¹ := by rw [h]
        _ = ((a ^ m) * x * (a ^ m)⁻¹) ^ r := hconjpow
        _ = (x ^ (r ^ m)) ^ r := by rw [ih]
        _ = x ^ (r ^ (m + 1)) := by
              rw [← pow_mul, pow_succ]

lemma pow_one_add_mul_modEq {p k m : ℕ} (hp : p.Prime)
    (hmk : m * k ≡ 1 [MOD p]) :
    (1 + k * p) ^ m ≡ 1 + p [MOD p ^ 2] := by
  have hzsq : (((k * p : ℕ) : ZMod (p ^ 2)) ^ 2 = 0) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    have hnat : (k * p) ^ 2 = k ^ 2 * p ^ 2 := by ring
    rw [hnat]
    exact ⟨k ^ 2, by rw [mul_comm]⟩
  have hzpow := pow_eq_one_add_mul_of_sq_zero hzsq m
  have hcast1 : (((1 + k * p) ^ m : ℕ) : ZMod (p ^ 2)) =
      (1 + ((k * p : ℕ) : ZMod (p ^ 2))) ^ m := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have hmulR : (m : ZMod (p ^ 2)) * ((k * p : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) := by
    obtain ⟨t, ht⟩ := eq_one_add_mul_of_modEq_one hp hmk
    have hnat : m * (k * p) = p + t * p ^ 2 := by
      calc
        m * (k * p) = (m * k) * p := by ring
        _ = (1 + t * p) * p := by rw [ht]
        _ = p + t * p ^ 2 := by ring
    calc
      (m : ZMod (p ^ 2)) * ((k * p : ℕ) : ZMod (p ^ 2))
          = ((m * (k * p) : ℕ) : ZMod (p ^ 2)) := by norm_cast
      _ = ((p + t * p ^ 2 : ℕ) : ZMod (p ^ 2)) := by rw [hnat]
      _ = (p : ZMod (p ^ 2)) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
            have hp2zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
              rw [← Nat.cast_pow, ZMod.natCast_self]
            rw [hp2zero, mul_zero, add_zero]
  have hEqZ : (((1 + k * p) ^ m : ℕ) : ZMod (p ^ 2)) =
      ((1 + p : ℕ) : ZMod (p ^ 2)) := by
    rw [hcast1, hzpow, hmulR, Nat.cast_add, Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hEqZ

lemma sup_zpowers_eq_top_of_index_prime {p : ℕ} {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hp : p.Prime) (hNidx : N.index = p) {y : G}
    (hy : y ∉ N) :
    N ⊔ Subgroup.zpowers y = ⊤ := by
  let L : Subgroup G := N ⊔ Subgroup.zpowers y
  by_cases htop : L = ⊤
  · exact htop
  · exfalso
    have hLidx_ne1 : L.index ≠ 1 := by
      intro h1
      exact htop (Subgroup.index_eq_one.mp h1)
    have hdvd : L.index ∣ p := by
      have h := Subgroup.index_dvd_of_le (show N ≤ L from le_sup_left)
      rwa [hNidx] at h
    have hLidx : L.index = p := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact (hLidx_ne1 h1).elim
      · exact hp'
    have hN_eq_L : N = L := by
      apply Subgroup.eq_of_index_dvd_index (show N ≤ L from le_sup_left)
      rw [hNidx, hLidx]
    have hyL : y ∈ L := (le_sup_right : Subgroup.zpowers y ≤ L)
      (Subgroup.mem_zpowers y)
    have hyN : y ∈ N := by rwa [hN_eq_L]
    exact hy hyN

lemma abelian_of_commute_of_index_prime {p : ℕ} {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hNnormal : N.Normal) (hp : p.Prime)
    (hNidx : N.index = p) {x y : G} (hN : N = Subgroup.zpowers x)
    (hyN : y ∉ N) (hcomm : Commute y x) :
    ∀ a b : G, a * b = b * a := by
  haveI : N.Normal := hNnormal
  let Y : Subgroup G := Subgroup.zpowers y
  have hsup : N ⊔ Y = ⊤ :=
    sup_zpowers_eq_top_of_index_prime hp hNidx hyN
  have hdecomp : ∀ g : G, ∃ n ∈ N, ∃ z ∈ Y, n * z = g := by
    intro g
    have hset : g ∈ (N : Set G) * (Y : Set G) := by
      have hnormal : (↑(N ⊔ Y) : Set G) = (N : Set G) * (Y : Set G) :=
        Subgroup.normal_mul N Y
      have htopmem : g ∈ (↑(N ⊔ Y) : Set G) := by
        rw [hsup]
        exact Subgroup.mem_top g
      rwa [hnormal] at htopmem
    rw [Set.mem_mul] at hset
    exact hset
  intro a b
  obtain ⟨n1, hn1, z1, hz1, rfl⟩ := hdecomp a
  obtain ⟨n2, hn2, z2, hz2, rfl⟩ := hdecomp b
  rw [Subgroup.mem_zpowers_iff] at hz1 hz2
  obtain ⟨j, rfl⟩ := hz1
  obtain ⟨k, rfl⟩ := hz2
  rw [hN] at hn1 hn2
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hn1
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp hn2
  rw [← hi, ← hl]
  have h11 : Commute (x ^ i) (x ^ l) := (Commute.refl x).zpow_zpow i l
  have h12 : Commute (x ^ i) (y ^ k) := hcomm.symm.zpow_zpow i k
  have h21 : Commute (y ^ j) (x ^ l) := hcomm.zpow_zpow j l
  have h22 : Commute (y ^ j) (y ^ k) := (Commute.refl y).zpow_zpow j k
  have h1 : Commute (x ^ i) ((x ^ l) * (y ^ k)) := h11.mul_right h12
  have h2 : Commute (y ^ j) ((x ^ l) * (y ^ k)) := h21.mul_right h22
  exact (h1.mul_left h2).eq

lemma exists_mulEquiv_P3Group {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    {x y : G} (hx : orderOf x = p ^ 2) (hy : orderOf y = p)
    (hyN : y ∉ Subgroup.zpowers x)
    (hconj : y * x * y⁻¹ = x ^ (1 + p)) :
    Nonempty (G ≃* P3Group p) := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hxpow : x ^ (p ^ 2) = 1 := by
    simpa [hx] using pow_orderOf_eq_one x
  have hypow : y ^ p = 1 := by
    simpa [hy] using pow_orderOf_eq_one y
  let fN : Cp2 p →* G := cyclicHom (p ^ 2) x hxpow
  let fY : Cp p →* G := cyclicHom p y hypow
  have hfN_nat : ∀ k : ℕ,
      fN (Multiplicative.ofAdd (k : ZMod (p ^ 2))) = x ^ k := by
    intro k
    simpa [fN] using cyclicHom_apply_ofAdd_natCast (p ^ 2) x hxpow k
  let cg : Cp p := Multiplicative.ofAdd (1 : ZMod p)
  have hfY_cg : fY cg = y := by
    simpa [fY, cg] using cyclicHom_apply_generator p y hypow
  have hstd : standardAction p cg
      (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) =
      (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (1 + p) := by
    rw [← ofAdd_natCast_eq_pow (p ^ 2) (1 + p)]
    simpa [cg] using standardAction_generator_generator p
  have hgen_action : ∀ a : Cp2 p,
      fN (standardAction p cg a) = y * fN a * y⁻¹ := by
    intro a
    obtain ⟨t, ht⟩ := ZMod.natCast_zmod_surjective (n := p ^ 2)
      (Multiplicative.toAdd a)
    have ha : a = (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ t := by
      rw [← ofAdd_natCast_eq_pow (p ^ 2) t]
      apply Multiplicative.toAdd.injective
      simpa using ht.symm
    have hft : fN ((Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ t) = x ^ t := by
      rw [← ofAdd_natCast_eq_pow (p ^ 2) t]
      exact hfN_nat t
    rw [ha]
    calc
      fN (standardAction p cg
          ((Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ t))
          = fN ((standardAction p cg
              (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))) ^ t) := by
                rw [map_pow]
      _ = fN ((Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ ((1 + p) * t)) := by
            rw [hstd, pow_mul]
      _ = x ^ ((1 + p) * t) := by
            rw [← ofAdd_natCast_eq_pow (p ^ 2) ((1 + p) * t)]
            exact hfN_nat ((1 + p) * t)
      _ = (x ^ (1 + p)) ^ t := by rw [pow_mul]
      _ = (y * x * y⁻¹) ^ t := by rw [← hconj]
      _ = y * x ^ t * y⁻¹ := conj_pow (i := t) (a := y) (b := x)
      _ = y * fN ((Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ t) * y⁻¹ := by
            rw [hft]
  have hiter : ∀ n : ℕ, ∀ a : Cp2 p,
      fN (((standardAction p cg) ^ n) a) =
        (y ^ n) * fN a * (y ^ n)⁻¹ := by
    intro n
    induction n with
    | zero =>
        intro a
        simp
    | succ n ih =>
        intro a
        have hpowAut : ((standardAction p cg) ^ (n + 1)) a =
            (((standardAction p cg) ^ n) * (standardAction p cg)) a :=
          congrArg (fun f : MulAut (Cp2 p) => f a)
            (pow_succ (standardAction p cg) n)
        have hpowAut2 : (((standardAction p cg) ^ n) * (standardAction p cg)) a =
            ((standardAction p cg) ^ n) ((standardAction p cg) a) :=
          MulAut.mul_apply (Cp2 p) ((standardAction p cg) ^ n)
            (standardAction p cg) a
        have hyn : y ^ (n + 1) = y ^ n * y := pow_succ y n
        calc
          fN (((standardAction p cg) ^ (n + 1)) a)
              = fN (((standardAction p cg) ^ n)
                    ((standardAction p cg) a)) := by
                  exact congrArg fN (hpowAut.trans hpowAut2)
          _ = (y ^ n) * fN ((standardAction p cg) a) * (y ^ n)⁻¹ := ih _
          _ = (y ^ n) * (y * fN a * y⁻¹) * (y ^ n)⁻¹ := by
                rw [hgen_action a]
          _ = (y ^ (n + 1)) * fN a * (y ^ (n + 1))⁻¹ := by
                rw [hyn]
                group
  have hcomp : ∀ g : Cp p,
      fN.comp (standardAction p g).toMonoidHom =
        (MulAut.conj (fY g)).toMonoidHom.comp fN := by
    intro g
    apply MonoidHom.ext
    intro a
    change fN (standardAction p g a) = fY g * fN a * (fY g)⁻¹
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (n := p)
      (Multiplicative.toAdd g)
    have hg : g = cg ^ n := by
      rw [show cg = Multiplicative.ofAdd (1 : ZMod p) from rfl,
        ← ofAdd_natCast_eq_pow p n]
      apply Multiplicative.toAdd.injective
      simpa using hn.symm
    rw [hg]
    have hstd_pow : standardAction p (cg ^ n) =
        (standardAction p cg) ^ n := map_pow (standardAction p) cg n
    have hfY_pow : fY (cg ^ n) = (fY cg) ^ n := map_pow fY cg n
    calc
      fN (standardAction p (cg ^ n) a)
          = fN (((standardAction p cg) ^ n) a) := by rw [hstd_pow]
      _ = (y ^ n) * fN a * (y ^ n)⁻¹ := hiter n a
      _ = (fY (cg ^ n)) * fN a * (fY (cg ^ n))⁻¹ := by
            rw [hfY_pow, hfY_cg]
  let F : P3Group p →* G := SemidirectProduct.lift fN fY hcomp
  have hN_inj : Function.Injective fN := by
    simpa [fN] using cyclicHom_injective_of_order (n := p ^ 2) hx hxpow
  have hY_inj : Function.Injective fY := by
    simpa [fY] using cyclicHom_injective_of_order (n := p) hy hypow
  have hInter_bot : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
    let H : Subgroup G := Subgroup.zpowers x ⊓ Subgroup.zpowers y
    have hHY : H ≤ Subgroup.zpowers y := inf_le_right
    have hYcard : Nat.card (Subgroup.zpowers y) = p := by
      rw [Nat.card_zpowers, hy]
    have hH_dvd : Nat.card H ∣ p := by
      have h := Subgroup.card_dvd_of_le hHY
      rwa [hYcard] at h
    have hHcard : Nat.card H = 1 := by
      rcases hp.eq_one_or_self_of_dvd _ hH_dvd with h1 | hp'
      · exact h1
      · exfalso
        have hEqY : H = Subgroup.zpowers y := by
          apply Subgroup.eq_of_le_of_card_ge hHY
          rw [hp', hYcard]
        have hyH : y ∈ H := by
          rw [hEqY]
          exact Subgroup.mem_zpowers y
        exact hyN (Subgroup.mem_inf.mp hyH).1
    exact (Subgroup.eq_bot_iff_card (H := H)).mpr hHcard
  have hF_kernel : ∀ z : P3Group p, F z = 1 → z = 1 := by
    intro z hz
    have hFz : fN z.left * fY z.right = 1 := by
      change F z = 1 at hz
      exact hz
    have hfn_mem : fN z.left ∈ Subgroup.zpowers x := by
      simpa [fN] using cyclicHom_mem_zpowers (n := p ^ 2) hxpow z.left
    have hfy_mem : fY z.right ∈ Subgroup.zpowers y := by
      simpa [fY] using cyclicHom_mem_zpowers (n := p) hypow z.right
    have hfn_inY : fN z.left ∈ Subgroup.zpowers y := by
      have hfn_eq : fN z.left = (fY z.right)⁻¹ := by
        simpa [mul_assoc] using congrArg (fun t => t * (fY z.right)⁻¹) hFz
      rw [hfn_eq]
      exact Subgroup.inv_mem _ hfy_mem
    have hfn1 : fN z.left = 1 := by
      have hmem : fN z.left ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
        Subgroup.mem_inf.mpr ⟨hfn_mem, hfn_inY⟩
      rw [hInter_bot] at hmem
      simpa using hmem
    have hfy1 : fY z.right = 1 := by
      simpa [hfn1] using hFz
    have hleft : z.left = 1 := hN_inj (by simpa using hfn1)
    have hright : z.right = 1 := hY_inj (by simpa using hfy1)
    exact SemidirectProduct.ext hleft hright
  have hF_inj : Function.Injective F := by
    intro a b hab
    have hker : F (a * b⁻¹) = 1 := by
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hF_kernel (a * b⁻¹) hker)
  have hcardP : Nat.card (P3Group p) = p ^ 3 := by
    rw [SemidirectProduct.card, cp2_card, cp_card]
    ring
  have hbij : Function.Bijective F :=
    hF_inj.bijective_of_nat_card_le (by rw [hG, hcardP])
  exact ⟨(MulEquiv.ofBijective F hbij).symm⟩

theorem main :
    -- The arithmetic statement behind line H: in a cyclic group of order `p^2`, the
    -- elements of order `p^2` are `p^2 - p` in number, and they are exactly `{x, x⁻¹}`
    -- if and only if `p = 2`.
    (∀ p : ℕ, p.Prime →
      Nat.card {y : Cp2 p // orderOf y = p ^ 2} = p ^ 2 - p ∧
      ((({y : Cp2 p | orderOf y = p ^ 2} : Set (Cp2 p)) =
          {Multiplicative.ofAdd (1 : ZMod (p ^ 2)),
           (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))⁻¹}) ↔ p = 2)) ∧
    -- The order of the seven valid lines is forced by the dependencies stated in the solution.
    (∀ r : Step → Fin 7,
      r .A < r .B → r .A < r .C → r .B < r .C →
      r .C < r .D → r .D < r .E → r .E < r .F → r .F < r .G →
      r .A = 0 ∧ r .B = 1 ∧ r .C = 2 ∧ r .D = 3 ∧
      r .E = 4 ∧ r .F = 5 ∧ r .G = 6) ∧
    -- The mathematical content of the question and solution for every odd prime and group.
    (∀ (p : ℕ) (G : Type*) [Group G],
      (hp : p.Prime) → Odd p → Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      (∃ x₀ : G, orderOf x₀ = p ^ 2) →
      ∀ x : G, orderOf x = p ^ 2 →
        let N : Subgroup G := Subgroup.zpowers x;
        N.index = p ∧
        N.Normal ∧
        Nat.card N = p ^ 2 ∧
        -- (B) existence of the pth-power homomorphism into the center and its kernel
        ∃ f : G →* G,
          (∀ g : G, f g = g ^ p) ∧
          (∀ g : G, f g ∈ Subgroup.center G) ∧
          Nat.card f.ker = p ^ 2 ∧
          x ∉ f.ker ∧
          f.ker.index = p ∧
          -- (C) intersection with N, element y₀ outside N of order p
          f.ker ⊓ N = Subgroup.zpowers (x ^ p) ∧
          Nat.card ↥(f.ker ⊓ N) = p ∧
          ∃ y₀ : G,
            y₀ ∈ f.ker ∧
            y₀ ∉ N ∧
            orderOf y₀ = p ∧
            -- (H) fails for odd p: the conjugate is neither x nor x⁻¹
            (y₀ * x * y₀⁻¹) ≠ x ∧
            (y₀ * x * y₀⁻¹) ≠ x⁻¹ ∧
            -- (I) fails: not every element outside N has order p²
            (¬ ∀ g : G, g ∉ N → orderOf g = p ^ 2) ∧
            -- (D)
            ∃ r : ℕ,
              y₀ * x * y₀⁻¹ = x ^ r ∧
              Nat.Coprime r p ∧
              r ^ p ≡ 1 [MOD p ^ 2] ∧
              r ≡ 1 [MOD p] ∧
              -- (E)
              ∃ k : ℕ,
                r = 1 + k * p ∧
                ¬ p ∣ k ∧
                (Commute y₀ x ↔ p ∣ k) ∧
                (Commute y₀ x → ∀ a b : G, a * b = b * a) ∧
                (p ∣ k → Commute y₀ x) ∧
                -- (F)
                ∃ m : ℕ,
                  m * k ≡ 1 [MOD p] ∧
                  let y : G := y₀ ^ m;
                  y ∈ f.ker ∧
                  y ∉ N ∧
                  orderOf y = p ∧
                  y * x * y⁻¹ = x ^ (1 + p) ∧
                  x ^ ((1 + k * p) ^ m) = x ^ (1 + p) ∧
                  -- (G)
                  Nonempty (G ≃* P3Group p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact ⟨cp2_order_card hp, cp2_order_set_eq_pair_iff hp⟩
  · intro r hAB hAC hBC hCD hDE hEF hFG
    exact forced_order r hAB hAC hBC hCD hDE hEF hFG
  · intro p G _ hp hpodd hG hnonab hx₀ x hx
    classical
    haveI : Finite G := Nat.finite_of_card_ne_zero
      (by rw [hG]; exact (pow_pos hp.pos 3).ne')
    dsimp only
    set N : Subgroup G := Subgroup.zpowers x with hN
    haveI : N.Normal := by
      obtain ⟨_, _, hNnormal0⟩ := zpowers_card_index_normal hp hG x hx
      simpa [hN] using hNnormal0
    obtain ⟨hNcard0, hNidx0, hNnormal0⟩ := zpowers_card_index_normal hp hG x hx
    have hNcard : Nat.card N = p ^ 2 := by simpa [hN] using hNcard0
    have hNidx : N.index = p := by simpa [hN] using hNidx0
    have hNnormal : N.Normal := hNnormal0
    have hNnormal' : (Subgroup.zpowers x).Normal := by
      simpa [hN] using hNnormal
    obtain ⟨f, hf, hfcenter⟩ := pow_prime_hom hp hpodd hG hnonab
    obtain ⟨hkerCard, hxnot, hkerIdx⟩ :=
      powHom_ker_props hp hG hnonab f hf hfcenter x hx
    obtain ⟨hInterEq0, hInterCard0, hy0exists0⟩ :=
      ker_inf_zpowers_props hp hG x hx f hf hkerCard hxnot
    have hInterEq : f.ker ⊓ N = Subgroup.zpowers (x ^ p) := by
      simpa [hN] using hInterEq0
    have hInterCard : Nat.card ↥(f.ker ⊓ N) = p := by
      simpa [hN] using hInterCard0
    have hy0exists : ∃ y₀ : G, y₀ ∈ f.ker ∧ y₀ ∉ N ∧ orderOf y₀ = p := by
      obtain ⟨y0, hyK, hyN0, hyord⟩ := hy0exists0
      exact ⟨y0, hyK, by simpa [hN] using hyN0, hyord⟩
    obtain ⟨y0, hy0K, hy0N, hy0ord⟩ := hy0exists
    have hy0pow : y0 ^ p = 1 := by
      simpa [hy0ord] using pow_orderOf_eq_one y0
    obtain ⟨r, hconj, hcop, hrp, hr1⟩ :=
      conjugate_props hp hx hNnormal' hy0pow
    have habel_of_comm : Commute y0 x → ∀ a b : G, a * b = b * a := by
      intro hcomm
      exact abelian_of_commute_of_index_prime hNnormal hp hNidx hN hy0N hcomm
    obtain ⟨k, hk⟩ := eq_one_add_mul_of_modEq_one hp hr1
    have hconjk : y0 * x * y0⁻¹ = x ^ (1 + k * p) := by
      rwa [hk] at hconj
    have hnotdvd : ¬ p ∣ k :=
      not_dvd_k_of_nonabelian hp hx hnonab hconjk habel_of_comm
    have hconj_ne_x : y0 * x * y0⁻¹ ≠ x := by
      intro hxeq
      have hcomm : Commute y0 x := by
        rw [Commute]
        exact mul_inv_eq_iff_eq_mul.mp hxeq
      exact hnotdvd ((commute_iff_dvd_k hp hx hconjk).mp hcomm)
    have hpgt2 : 2 < p := by
      have h2 := hp.two_le
      rcases hpodd with ⟨t, ht⟩
      omega
    have hconj_ne_inv : y0 * x * y0⁻¹ ≠ x⁻¹ := by
      intro hxin
      have hpoweq : x ^ (1 + k * p) = x⁻¹ := hconjk.symm.trans hxin
      have hx2 : x ^ (2 + k * p) = 1 := by
        calc
          x ^ (2 + k * p) = x ^ ((1 + k * p) + 1) := by
            rw [show (1 + k * p) + 1 = 2 + k * p by omega]
          _ = x ^ (1 + k * p) * x := by rw [pow_succ]
          _ = x⁻¹ * x := by rw [hpoweq]
          _ = 1 := inv_mul_cancel x
      have hdvd : p ^ 2 ∣ 2 + k * p := by
        have hd := orderOf_dvd_of_pow_eq_one hx2
        rwa [hx] at hd
      have hpdvd_sum : p ∣ 2 + k * p :=
        dvd_trans (dvd_pow_self p (by norm_num)) hdvd
      have hz0 : ((2 + k * p : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd_sum
      have hz2 : ((2 : ℕ) : ZMod p) = 0 := by
        rw [← hz0]
        push_cast
        rw [ZMod.natCast_self]
        ring
      have hp2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hz2
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2dvd
      omega
    have hI_false : ¬ ∀ g : G, g ∉ N → orderOf g = p ^ 2 := by
      intro hall
      have h := hall y0 hy0N
      rw [hy0ord, pow_two] at h
      have hp2gt : p * p > p := by
        have hle : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
        omega
      omega
    have hcop_kp : Nat.Coprime k p :=
      (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
    obtain ⟨m, hm_lt, hm_mod⟩ :=
      Nat.exists_mul_mod_eq_one_of_coprime (k := p) (n := k) hcop_kp hp.one_lt
    have hmk_mod : m * k ≡ 1 [MOD p] := by
      rw [Nat.ModEq]
      calc
        (m * k) % p = (k * m) % p := by rw [Nat.mul_comm]
        _ = 1 := hm_mod
        _ = 1 % p := by
              symm
              exact Nat.mod_eq_of_lt hp.one_lt
    have hy_ker : y0 ^ m ∈ f.ker := f.ker.pow_mem hy0K m
    have hm_mod_eq : (m * k) % p = 1 := by
      have hcopy := hmk_mod
      rw [Nat.ModEq] at hcopy
      simpa [Nat.mod_eq_of_lt hp.one_lt] using hcopy
    have hm_notdvd : ¬ p ∣ m := by
      intro hpm
      have hpmk : p ∣ m * k := dvd_mul_of_dvd_left hpm k
      have hzero_mod : m * k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpmk
      have h10 : 1 ≡ 0 [MOD p] := hmk_mod.symm.trans hzero_mod
      rw [Nat.ModEq] at h10
      rw [Nat.mod_eq_of_lt hp.one_lt, Nat.zero_mod] at h10
      omega
    have hyN : y0 ^ m ∉ N := by
      classical
      let Q := G ⧸ N
      have hQcard : Nat.card Q = p := by
        change Nat.card (G ⧸ N) = p
        rw [← Subgroup.index_eq_card, hNidx]
      let q : Q := QuotientGroup.mk' N y0
      have hq_ne1 : q ≠ 1 := by
        intro hq1
        have hmem : y0 ∈ (QuotientGroup.mk' N).ker :=
          MonoidHom.mem_ker.mpr hq1
        rw [QuotientGroup.ker_mk'] at hmem
        exact hy0N hmem
      have hq_ord : orderOf q = p := by
        have hq_dvd : orderOf q ∣ p := by
          have hq := orderOf_dvd_natCard (G := Q) q
          rwa [hQcard] at hq
        rcases hp.eq_one_or_self_of_dvd _ hq_dvd with h1 | hp'
        · exact (hq_ne1 (orderOf_eq_one_iff.mp h1)).elim
        · exact hp'
      intro hyNmem
      have hyq1 : q ^ m = 1 := by
        have hmem : y0 ^ m ∈ (QuotientGroup.mk' N).ker := by
          rw [QuotientGroup.ker_mk']
          exact hyNmem
        have hmkq := MonoidHom.mem_ker.mp hmem
        simpa [q, map_pow] using hmkq
      have hdvd_m : orderOf q ∣ m := orderOf_dvd_of_pow_eq_one hyq1
      rw [hq_ord] at hdvd_m
      exact hm_notdvd hdvd_m
    have hy_pow : (y0 ^ m) ^ p = 1 := by
      rw [← pow_mul, mul_comm m p, pow_mul, hy0pow, one_pow]
    have hy_ne1 : y0 ^ m ≠ 1 := by
      intro h1
      apply hyN
      rw [h1]
      exact N.one_mem
    have hyord : orderOf (y0 ^ m) = p := by
      rcases hp.eq_one_or_self_of_dvd _
          (orderOf_dvd_of_pow_eq_one hy_pow) with h1 | hp'
      · exact (hy_ne1 (orderOf_eq_one_iff.mp h1)).elim
      · exact hp'
    have hpow_eq : x ^ ((1 + k * p) ^ m) = x ^ (1 + p) := by
      have hmod := pow_one_add_mul_modEq hp hmk_mod
      have hmodord : (1 + k * p) ^ m ≡ 1 + p [MOD orderOf x] := by
        rwa [hx]
      exact (pow_eq_pow_iff_modEq (x := x)).mpr hmodord
    have hy_conj : (y0 ^ m) * x * (y0 ^ m)⁻¹ = x ^ (1 + p) := by
      calc
        (y0 ^ m) * x * (y0 ^ m)⁻¹ = x ^ (r ^ m) :=
          conj_pow_eq_pow y0 x r m hconj
        _ = x ^ ((1 + k * p) ^ m) := by rw [hk]
        _ = x ^ (1 + p) := hpow_eq
    have hyNz : (y0 ^ m) ∉ Subgroup.zpowers x := by
      simpa [hN] using hyN
    have hiso : Nonempty (G ≃* P3Group p) :=
      exists_mulEquiv_P3Group hp hG hx hyord hyNz hy_conj
    refine ⟨hNidx, hNnormal, hNcard, ?_⟩
    refine ⟨f, hf, hfcenter, hkerCard, hxnot, hkerIdx,
      hInterEq, hInterCard, ?_⟩
    refine ⟨y0, hy0K, hy0N, hy0ord, hconj_ne_x, hconj_ne_inv,
      hI_false, ?_⟩
    refine ⟨r, hconj, hcop, hrp, hr1, ?_⟩
    refine ⟨k, hk, hnotdvd, ?_, habel_of_comm, ?_, ?_⟩
    · exact commute_iff_dvd_k hp hx hconjk
    · intro hpk
      exact (commute_iff_dvd_k hp hx hconjk).mpr hpk
    · refine ⟨m, hmk_mod, ?_⟩
      exact ⟨hy_ker, hyN, hyord, hy_conj, hpow_eq, hiso⟩

end Ex11

end Arche.Lessons.EasyPieces.OrderPCubedLines
