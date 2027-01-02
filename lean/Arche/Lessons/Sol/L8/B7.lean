import Mathlib
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Six
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.OddCriterion
import Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Torsion

/-!
Certificates for witnesses of false claims in the group zoo, and for one solution about S5.
-/

namespace Arche.Lessons.Sol.L8.B7

open Subgroup

/-! ## Subgroups of abelian groups need not be characteristic -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)
def vc : V4 := va * vb

def swapAB : V4 ≃* V4 := AddEquiv.toMultiplicative (AddEquiv.prodComm)

def swapAC : V4 ≃* V4 := AddEquiv.toMultiplicative
  { toFun := fun x => (x.1, x.1 + x.2)
    invFun := fun x => (x.1, x.1 + x.2)
    left_inv := by decide
    right_inv := by decide
    map_add' := by decide }

lemma moved {G : Type*} [Group G] (H : Subgroup G) (φ : G ≃* G) (x : G) (hx : x ∈ H)
    (hn : φ x ∉ H) : ¬ H.Characteristic := by
  intro h
  exact hn ((characteristic_iff_le_comap.mp h φ) hx)

lemma cyclic_all_characteristic {G : Type*} [Group G] [IsCyclic G] (H : Subgroup G) :
    H.Characteristic := by
  refine characteristic_iff_le_comap.mpr (fun φ x hx => ?_)
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic φ.toMonoidHom
  change φ.toMonoidHom x ∈ H
  rw [hm]
  exact H.zpow_mem hx m

lemma v4_zp (x y : V4) : y ∈ zpowers x ↔ y = 1 ∨ y = x := by
  have h2 : x ^ 2 = 1 := by revert x; decide
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · left
      change x ^ (2 * m) = 1
      rw [zpow_mul, show x ^ (2 : ℤ) = 1 from by exact_mod_cast h2, one_zpow]
    · right
      change x ^ (2 * m + 1) = x
      rw [zpow_add, zpow_mul, show x ^ (2 : ℤ) = 1 from by exact_mod_cast h2, one_zpow,
        one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

/-- grp.zoo.false-subgroups-of-abelian-groups-are-characteristic.witness -/
theorem abelian_not_characteristic :
    (swapAB va = vb ∧ swapAB vb = va ∧ swapAB vc = vc) ∧
    (swapAC va = vc ∧ swapAC vc = va ∧ swapAC vb = vb) ∧
    (zpowers va).map swapAB.toMonoidHom = zpowers vb ∧
    ((zpowers va).Normal ∧ ¬ (zpowers va).Characteristic) ∧
    ((zpowers vb).Normal ∧ ¬ (zpowers vb).Characteristic) ∧
    ((zpowers vc).Normal ∧ ¬ (zpowers vc).Characteristic) ∧
    (∀ H : Subgroup V4, H.Characteristic ↔ H = ⊥ ∨ H = ⊤) ∧
    (∀ H : Subgroup V4, Nat.card H = 2 ↔ H = zpowers va ∨ H = zpowers vb ∨ H = zpowers vc) ∧
    (zpowers va ≠ zpowers vb ∧ zpowers va ≠ zpowers vc ∧ zpowers vb ≠ zpowers vc) ∧
    (∀ (G : Type) [CommGroup G] (g x : G), MulAut.conj g x = x) ∧
    (∀ (G : Type) [Group G] [IsCyclic G] (H : Subgroup G), H.Characteristic) ∧
    ¬ (∀ (G : Type) [CommGroup G] (H : Subgroup G), H.Characteristic) := by
  have hab : swapAB va = vb := by decide
  have hba : swapAB vb = va := by decide
  have na : ¬ (zpowers va).Characteristic :=
    moved _ swapAB va (mem_zpowers _) (by rw [v4_zp]; decide)
  have nb : ¬ (zpowers vb).Characteristic :=
    moved _ swapAB vb (mem_zpowers _) (by rw [v4_zp]; decide)
  have nc : ¬ (zpowers vc).Characteristic :=
    moved _ swapAC vc (mem_zpowers _) (by rw [v4_zp]; decide)
  have cases3 : ∀ x : V4, x = 1 ∨ x = va ∨ x = vb ∨ x = vc := by decide
  have char : ∀ H : Subgroup V4, H.Characteristic ↔ H = ⊥ ∨ H = ⊤ := by
    intro H
    constructor
    · intro h
      by_cases hb : H = ⊥
      · exact Or.inl hb
      right
      obtain ⟨x, hx, hx1⟩ := (bot_or_exists_ne_one H).resolve_left hb
      have img : ∀ φ : V4 ≃* V4, ∀ y ∈ H, φ y ∈ H := fun φ y hy =>
        (characteristic_iff_le_comap.mp h φ) hy
      have ha : va ∈ H := by
        rcases cases3 x with rfl | rfl | rfl | rfl
        · exact absurd rfl hx1
        · exact hx
        · rw [← hba]; exact img _ _ hx
        · rw [← show swapAC vc = va by decide]; exact img _ _ hx
      have hb' : vb ∈ H := hab ▸ img swapAB _ ha
      rw [eq_top_iff]
      intro y _
      rcases cases3 y with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact ha
      · exact hb'
      · exact mul_mem ha hb'
    · rintro (rfl | rfl)
      · infer_instance
      · infer_instance
  refine ⟨⟨hab, hba, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_,
    ⟨inferInstance, na⟩, ⟨inferInstance, nb⟩, ⟨inferInstance, nc⟩, char, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MonoidHom.map_zpowers]
    exact congrArg zpowers hab
  · intro H
    have card2 : ∀ x : V4, x ≠ 1 → Nat.card (zpowers x) = 2 := by
      intro x hx
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by revert x; decide) hx
    constructor
    · intro h
      have hb : H ≠ ⊥ := by
        rintro rfl
        rw [card_bot] at h
        omega
      obtain ⟨x, hx, hx1⟩ := (bot_or_exists_ne_one H).resolve_left hb
      have : zpowers x = H := by
        have : Finite H := inferInstance
        exact eq_of_le_of_card_ge (zpowers_le.mpr hx) (by rw [h, card2 x hx1])
      rcases cases3 x with rfl | rfl | rfl | rfl
      · exact absurd rfl hx1
      · exact Or.inl this.symm
      · exact Or.inr (Or.inl this.symm)
      · exact Or.inr (Or.inr this.symm)
    · rintro (rfl | rfl | rfl)
      · exact card2 _ (by decide)
      · exact card2 _ (by decide)
      · exact card2 _ (by decide)
  · have ne : ∀ x y : V4, x ≠ 1 → x ≠ y → zpowers x ≠ zpowers y := by
      intro x y h1 h2 e
      have : x ∈ zpowers y := e ▸ mem_zpowers x
      rcases (v4_zp y x).mp this with h | h
      · exact h1 h
      · exact h2 h
    exact ⟨ne _ _ (by decide) (by decide), ne _ _ (by decide) (by decide),
      ne _ _ (by decide) (by decide)⟩
  · intro G _ g x
    simp [MulAut.conj_apply, mul_comm g x]
  · intro G _ _ H
    exact cyclic_all_characteristic H
  · intro h
    exact na (h V4 _)

/-! ## Subgroups of equal order need not be conjugate -/

open DihedralGroup

lemma card_zp2 {G : Type*} [Group G] (x : G) (h2 : x ^ 2 = 1) (h1 : x ≠ 1) :
    Nat.card (zpowers x) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime h2 h1

lemma not_conj_zp {G : Type*} [Group G] (x y : G) (h2 : y ^ 2 = 1)
    (hn : ∀ g : G, g * x * g⁻¹ ≠ y) (hx : x ≠ 1) (g : G) :
    (zpowers x).map (MulAut.conj g).toMonoidHom ≠ zpowers y := by
  intro e
  rw [MonoidHom.map_zpowers] at e
  have m : g * x * g⁻¹ ∈ zpowers y := e ▸ mem_zpowers _
  obtain ⟨k, hk⟩ := m
  have y2 : y ^ (2 : ℤ) = 1 := by exact_mod_cast h2
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · change y ^ (2 * m) = _ at hk
    rw [zpow_mul, y2, one_zpow] at hk
    apply hx
    have := congrArg (fun z => g⁻¹ * z * g) hk.symm
    simpa [mul_assoc] using this
  · change y ^ (2 * m + 1) = _ at hk
    rw [zpow_add, zpow_mul, y2, one_zpow, one_mul, zpow_one] at hk
    exact hn g hk.symm

/-- grp.zoo.false-subgroups-of-equal-order-are-conjugate.witness -/
theorem equal_order_not_conjugate :
    (Subgroup.center (DihedralGroup 6) = zpowers (r 3) ∧
      (zpowers (r 3 : DihedralGroup 6)).Normal ∧
      Nat.card (zpowers (r 3 : DihedralGroup 6)) = 2 ∧
      Nat.card (zpowers (sr 0 : DihedralGroup 6)) = 2 ∧
      (∀ g : DihedralGroup 6,
        (zpowers (r 3)).map (MulAut.conj g).toMonoidHom = zpowers (r 3)) ∧
      (∀ g : DihedralGroup 6,
        (zpowers (r 3)).map (MulAut.conj g).toMonoidHom ≠ zpowers (sr 0))) ∧
    ((∀ g : DihedralGroup 4, g * sr 0 * g⁻¹ ≠ sr 1) ∧
      Nat.card (zpowers (sr 0 : DihedralGroup 4)) = 2 ∧
      Nat.card (zpowers (sr 1 : DihedralGroup 4)) = 2 ∧
      (∀ g : DihedralGroup 4,
        (zpowers (sr 0)).map (MulAut.conj g).toMonoidHom ≠ zpowers (sr 1))) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ Nat.card (DihedralGroup 4) = 8 ∧
      2 ^ 2 ∣ 12 ∧ 2 ^ 3 ∣ 8) ∧
    ¬ (∀ (n : ℕ) (H K : Subgroup (DihedralGroup n)), Nat.card H = Nat.card K →
      ∃ g : DihedralGroup n, H.map (MulAut.conj g).toMonoidHom = K) := by
  have central : ∀ g : DihedralGroup 6, g * r 3 = r 3 * g := by decide
  have cen : Subgroup.center (DihedralGroup 6) = zpowers (r 3) := by
    have h : ∀ z : DihedralGroup 6, (∀ g, g * z = z * g) → z = 1 ∨ z = r 3 := by decide
    apply le_antisymm
    · intro z hz
      rcases h z (mem_center_iff.mp hz) with rfl | rfl
      · exact one_mem _
      · exact mem_zpowers _
    · exact zpowers_le.mpr (mem_center_iff.mpr central)
  have c1 : Nat.card (zpowers (r 3 : DihedralGroup 6)) = 2 := card_zp2 _ (by decide) (by decide)
  have c2 : Nat.card (zpowers (sr 0 : DihedralGroup 6)) = 2 := card_zp2 _ (by decide) (by decide)
  have nc1 : ∀ g : DihedralGroup 6,
      (zpowers (r 3)).map (MulAut.conj g).toMonoidHom ≠ zpowers (sr 0) :=
    not_conj_zp _ _ (by decide) (by decide) (by decide)
  refine ⟨⟨cen, cen ▸ inferInstance, c1, c2, ?_, nc1⟩,
    ⟨by decide, card_zp2 _ (by decide) (by decide), card_zp2 _ (by decide) (by decide),
      not_conj_zp _ _ (by decide) (by decide) (by decide)⟩,
    ⟨by rw [DihedralGroup.nat_card], by rw [DihedralGroup.nat_card], by decide, by decide⟩, ?_⟩
  · intro g
    rw [MonoidHom.map_zpowers]
    congr 1
    change g * r 3 * g⁻¹ = r 3
    rw [central, mul_inv_cancel_right]
  · intro h
    obtain ⟨g, hg⟩ := h 6 _ _ (c1.trans c2.symm)
    exact nc1 g hg

/-! ## Subgroups of every order without nilpotence -/

open Equiv Equiv.Perm

/-- grp.zoo.false-subgroups-of-every-order-means-nilpotent.witness -/
theorem every_order_not_nilpotent :
    Nat.card (Perm (Fin 4)) = 24 ∧
    (∀ d, d ∣ 24 → ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = d) ∧
    Subgroup.center (Perm (Fin 4)) = ⊥ ∧
    ¬ Group.IsNilpotent (Perm (Fin 4)) ∧
    (∀ P : Sylow 2 (Perm (Fin 4)), ¬ (P : Subgroup (Perm (Fin 4))).Normal) ∧
    (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 6 →
      ∃ x : Fin 4, H = MulAction.stabilizer (Perm (Fin 4)) x) ∧
    (∀ x : Fin 4, {σ : Perm (Fin 4) | σ.IsSwap ∧ σ x = x}.ncard = 3) ∧
    (∀ x : Fin 4, ¬ MulAction.stabilizer (Perm (Fin 4)) x ≤ alternatingGroup (Fin 4)) ∧
    (¬ ∃ K : Subgroup (alternatingGroup (Fin 4)), Nat.card K = 6) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
      (∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d) → Group.IsNilpotent G) := by
  have c24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have six : ∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 6 →
      ∃ x : Fin 4, H = MulAction.stabilizer (Perm (Fin 4)) x := by
    intro H hH
    obtain ⟨x, hx⟩ := Astra.ZooSymmetricGroupS41.Six.normal_fixed H hH
    refine ⟨x, eq_of_le_of_card_ge hx (le_of_eq ?_)⟩
    rw [hH]
    exact Astra.ZooSymmetricGroupS41.Six.size x
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have allorders : ∀ d, d ∣ 24 → ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = d := by
    intro d hd
    have mem : d ∈ Nat.divisors 24 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
    rw [show Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} by decide] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    have pow : ∀ p n : ℕ, p.Prime → p ^ n ∣ 24 →
        ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = p ^ n := by
      intro p n hp h
      have : Fact p.Prime := ⟨hp⟩
      exact Sylow.exists_subgroup_card_pow_prime p (c24 ▸ h)
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⊥, card_bot⟩
    · simpa using pow 2 1 Nat.prime_two (by decide)
    · simpa using pow 3 1 Nat.prime_three (by decide)
    · simpa using pow 2 2 Nat.prime_two (by decide)
    · exact ⟨_, Astra.ZooSymmetricGroupS41.Six.size 0⟩
    · simpa using pow 2 3 Nat.prime_two (by decide)
    · exact ⟨_, cA⟩
    · exact ⟨⊤, by rw [card_top, c24]⟩
  have nn : ∀ P : Sylow 2 (Perm (Fin 4)), ¬ (P : Subgroup (Perm (Fin 4))).Normal := by
    intro P hP
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := Sylow.unique_of_normal P hP
    have card8 : ∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 8 → H = (P : Subgroup _) := by
      intro H hH
      have hp : IsPGroup 2 H := IsPGroup.of_card (n := 3) (by rw [hH]; rfl)
      obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
      rw [Subsingleton.elim Q P] at hQ
      refine eq_of_le_of_card_ge hQ (le_of_eq ?_)
      rw [hH, Sylow.card_eq_multiplicity, c24]
      have : (24 : ℕ).factorization 2 = 3 := by
        rw [show (24 : ℕ) = 2 ^ 3 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
          add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by decide)]
      rw [this]
      rfl
    have three := Astra.ZooSymmetricGroupS41.Sylow.certificate.1
    have le : {H : Subgroup (Perm (Fin 4)) | Nat.card H = 8} ⊆ {(P : Subgroup _)} :=
      fun H hH => card8 H hH
    have := Set.ncard_le_ncard le
    rw [three, Set.ncard_singleton] at this
    omega
  have notnil : ¬ Group.IsNilpotent (Perm (Fin 4)) := by
    intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have all := ((Group.isNilpotent_of_finite_tfae (G := Perm (Fin 4))).out 1 4).mp h
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Perm (Fin 4))))
    exact nn P (all 2 ⟨Nat.prime_two⟩ P)
  have odd : ∀ x : Fin 4, ¬ MulAction.stabilizer (Perm (Fin 4)) x ≤ alternatingGroup (Fin 4) := by
    intro x h
    have : ∀ x : Fin 4, ∃ a b : Fin 4, a ≠ b ∧ a ≠ x ∧ b ≠ x := by decide
    obtain ⟨a, b, hab, ha, hb⟩ := this x
    have m : swap a b ∈ MulAction.stabilizer (Perm (Fin 4)) x :=
      swap_apply_of_ne_of_ne ha.symm hb.symm
    have := h m
    rw [mem_alternatingGroup, sign_swap hab] at this
    exact absurd this (by decide)
  refine ⟨c24, allorders, ?_, notnil, nn, six, ?_, odd, ?_, ?_⟩
  · have h : ∀ z : Perm (Fin 4), (∀ g, g * z = z * g) → z = 1 := by decide
    rw [eq_bot_iff]
    intro z hz
    exact mem_bot.mpr (h z (mem_center_iff.mp hz))
  · intro x
    have e : {σ : Perm (Fin 4) | σ.IsSwap ∧ σ x = x} =
        ↑(Finset.univ.filter (fun σ : Perm (Fin 4) =>
          (∃ a b, a ≠ b ∧ σ = swap a b) ∧ σ x = x)) := by
      ext σ
      simp [Equiv.Perm.IsSwap]
    rw [e, Set.ncard_coe_finset]
    clear e
    revert x
    decide
  · rintro ⟨K, hK⟩
    have h6 : Nat.card (K.map (alternatingGroup (Fin 4)).subtype) = 6 := by
      rw [card_map_of_injective (subtype_injective _), hK]
    obtain ⟨x, hx⟩ := six _ h6
    exact odd x (hx ▸ map_subtype_le K)
  · intro h
    exact notnil (h (Perm (Fin 4)) (c24.symm ▸ allorders))

/-! ## An infinite torsion group -/

open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1 in
/-- grp.zoo.false-torsion-group-is-finite.witness -/
theorem torsion_infinite :
    ((∀ x : Torsion.Q, IsOfFinAddOrder x) ∧ Infinite Torsion.Q) ∧
    (∀ p : ℕ, p.Prime → Infinite (Torsion.P p) ∧
      ∀ g : Torsion.P p, IsOfFinAddOrder g ∧ ∃ k : ℕ, addOrderOf g = p ^ k) ∧
    (∀ (G : Type) [Group G] (k : ℕ) (g : Fin k → G), Pairwise (fun i j => Commute (g i) (g j)) →
      (∀ i, IsOfFinOrder (g i)) →
      Finite (Subgroup.closure (Set.range g)) ∧
        Nat.card (Subgroup.closure (Set.range g)) ≤ ∏ i, orderOf (g i)) ∧
    ¬ AddGroup.FG Torsion.Q ∧
    ¬ (∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) → Finite G) := by
  have c := Torsion.certificate
  have tor := c.2.1
  have inf := c.2.2.2.1
  refine ⟨⟨tor, inf⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have d := c.2.2.2.2.2.2 p hp
    have mem := d.2.2.2.2.1
    have layers := d.2.2.2.2.2
    constructor
    · refine ⟨fun hf => ?_⟩
      have le : Torsion.layer (p ^ Nat.card (Torsion.P p)) ≤ Torsion.P p :=
        fun g hg => (mem g).mpr ⟨_, hg⟩
      have : Finite (Torsion.P p) := hf
      have := AddSubgroup.card_le_of_le le
      rw [(layers _).2] at this
      exact absurd this (not_le.mpr (Nat.lt_pow_self hp.one_lt))
    · intro g
      have fin : IsOfFinAddOrder g := by
        rw [← AddSubmonoid.isOfFinAddOrder_coe]
        exact tor _
      refine ⟨fin, ?_⟩
      obtain ⟨k, hk⟩ := (mem g.val).mp g.2
      have h1 := (layers k).1
      have h2 := (layers k).2
      have : Finite (Torsion.layer (p ^ k)) :=
        Nat.finite_of_card_ne_zero (by rw [h2]; exact pow_ne_zero _ hp.ne_zero)
      have dvd := addOrderOf_dvd_natCard (⟨g.val, hk⟩ : Torsion.layer (p ^ k))
      rw [h2, AddSubgroup.addOrderOf_mk] at dvd
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp dvd
      exact ⟨j, by rw [← AddSubgroup.addOrderOf_coe]; exact hj⟩
  · intro G _ k g comm fin
    have hc : Pairwise (fun i j => ∀ x y : G, x ∈ zpowers (g i) → y ∈ zpowers (g j) →
        Commute x y) := by
      rintro i j hij x y ⟨m, rfl⟩ ⟨n, rfl⟩
      exact (comm hij).zpow_zpow m n
    let f := noncommPiCoprod (H := fun i => zpowers (g i)) hc
    have range : f.range = Subgroup.closure (Set.range g) := by
      rw [show f.range = ⨆ i, zpowers (g i) from noncommPiCoprod_range]
      apply le_antisymm
      · exact iSup_le (fun i => zpowers_le.mpr (subset_closure ⟨i, rfl⟩))
      · rw [closure_le]
        rintro _ ⟨i, rfl⟩
        exact le_iSup (fun i => zpowers (g i)) i (mem_zpowers _)
    have : ∀ i, Finite (zpowers (g i)) := fun i => (fin i).finite_zpowers
    rw [← range]
    have surj := f.rangeRestrict_surjective
    refine ⟨Finite.of_surjective _ surj, ?_⟩
    refine (Nat.card_le_card_of_surjective _ surj).trans_eq ?_
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl (fun i _ => Nat.card_zpowers _)
  · intro h
    have : Module.Finite ℤ Torsion.Q := Module.Finite.iff_addGroup_fg.mpr h
    have : Finite Torsion.Q := Module.finite_of_fg_torsion Torsion.Q (by
      intro x
      obtain ⟨n, hn, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (tor x)
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
      change (n : ℤ) • x = 0
      rw [natCast_zsmul]; exact e)
    exact inf.not_finite this
  · intro h
    have : Finite (Multiplicative Torsion.Q) :=
      h (Multiplicative Torsion.Q) (fun g => by
        obtain ⟨n, hn, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (tor g.toAdd)
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Multiplicative.toAdd.injective e⟩)
    exact inf.not_finite (Finite.of_equiv _ Multiplicative.toAdd)

/-! ## Two reflections -/

lemma reflections {n : ℕ} (i j : ℤ) :
    (∀ x : DihedralGroup n, x ∈ Subgroup.closure {sr (i : ZMod n), sr (j : ZMod n)} ↔
      x ∈ zpowers (r ((j - i : ℤ) : ZMod n)) ∨
      ∃ y ∈ zpowers (r ((j - i : ℤ) : ZMod n)), x = sr (i : ZMod n) * y) ∧
    (Subgroup.closure {sr (i : ZMod n), sr (j : ZMod n)} = ⊤ ↔ Int.gcd (j - i) n = 1) := by
  set d : ZMod n := ((j - i : ℤ) : ZMod n) with hd
  set C := Subgroup.closure {sr (i : ZMod n), sr (j : ZMod n)}
  have zp : ∀ x, x ∈ zpowers (r d) ↔ ∃ k : ℤ, x = r (d * (k : ZMod n)) := by
    intro x
    rw [mem_zpowers_iff]
    simp only [r_zpow, eq_comm]
  have prod : sr (i : ZMod n) * sr (j : ZMod n) = r d := by
    rw [sr_mul_sr, hd, Int.cast_sub]
  have hi : sr (i : ZMod n) ∈ C := subset_closure (by simp)
  have hr : zpowers (r d) ≤ C :=
    zpowers_le.mpr (prod ▸ mul_mem hi (subset_closure (by simp)))
  have mem : ∀ x, x ∈ C ↔ x ∈ zpowers (r d) ∨ ∃ y ∈ zpowers (r d), x = sr (i : ZMod n) * y := by
    intro x
    constructor
    · intro hx
      let K : Subgroup (DihedralGroup n) :=
        { carrier := {x | (∃ k : ℤ, x = r (d * (k : ZMod n))) ∨ ∃ k : ℤ, x = sr ((i : ZMod n) + d * (k : ZMod n))}
          one_mem' := Or.inl ⟨0, by simp⟩
          mul_mem' := by
            rintro a b (⟨k, rfl⟩ | ⟨k, rfl⟩) (⟨l, rfl⟩ | ⟨l, rfl⟩)
            · exact Or.inl ⟨k + l, by rw [r_mul_r]; push_cast; ring_nf⟩
            · exact Or.inr ⟨l - k, by rw [r_mul_sr]; push_cast; ring_nf⟩
            · exact Or.inr ⟨k + l, by rw [sr_mul_r]; push_cast; ring_nf⟩
            · exact Or.inl ⟨l - k, by rw [sr_mul_sr]; push_cast; ring_nf⟩
          inv_mem' := by
            rintro a (⟨k, rfl⟩ | ⟨k, rfl⟩)
            · exact Or.inl ⟨-k, by rw [inv_r]; push_cast; ring_nf⟩
            · exact Or.inr ⟨k, by rw [inv_sr]⟩ }
      have le : C ≤ K := by
        refine (closure_le _).mpr ?_
        rintro y (rfl | rfl)
        · exact Or.inr ⟨0, by simp⟩
        · exact Or.inr ⟨1, by rw [hd]; push_cast; ring_nf⟩
      rcases le hx with h | ⟨k, rfl⟩
      · exact Or.inl ((zp _).mpr h)
      · exact Or.inr ⟨r (d * (k : ZMod n)), (zp _).mpr ⟨k, rfl⟩, by rw [sr_mul_r]⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact hr h
      · exact mul_mem hi (hr hy)
  refine ⟨mem, ?_⟩
  have key : C = ⊤ ↔ ∃ k : ℤ, d * k = 1 := by
    constructor
    · intro h
      have : (r 1 : DihedralGroup n) ∈ C := h ▸ mem_top _
      rcases (mem _).mp this with h1 | ⟨y, hy, e⟩
      · obtain ⟨k, hk⟩ := (zp _).mp h1
        exact ⟨k, (r.inj hk).symm⟩
      · obtain ⟨k, rfl⟩ := (zp _).mp hy
        rw [sr_mul_r] at e
        cases e
    · rintro ⟨k, hk⟩
      have rot : ∀ a : ZMod n, (r a : DihedralGroup n) ∈ zpowers (r d) := by
        intro a
        obtain ⟨m, hm⟩ := ZMod.intCast_surjective a
        refine (zp _).mpr ⟨k * m, ?_⟩
        rw [Int.cast_mul, ← mul_assoc, hk, one_mul, hm]
      rw [eq_top_iff]
      rintro (a | a) _
      · exact hr (rot a)
      · have : (sr a : DihedralGroup n) = sr (i : ZMod n) * r (a - (i : ZMod n)) := by
          rw [sr_mul_r]; congr 1; ring
        rw [this]
        exact mul_mem hi (hr (rot _))
  have unit : (∃ k : ℤ, d * k = 1) ↔ IsUnit d := by
    constructor
    · rintro ⟨k, hk⟩
      exact IsUnit.of_mul_eq_one _ hk
    · intro h
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective b
      exact ⟨m, by rw [hm, hb]⟩
  rw [key, unit, hd, ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one,
    Int.gcd_comm]

/-- grp.zoo.false-two-reflections-always-generate-dn.witness -/
theorem two_reflections :
    (sr 0 ≠ (sr 2 : DihedralGroup 4) ∧
      (sr 0 : DihedralGroup 4) * sr 2 = r 2 ∧ orderOf (r 2 : DihedralGroup 4) = 2 ∧
      (Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2} : Set (DihedralGroup 4)) =
        {1, r 2, sr 0, sr 2} ∧
      Nat.card (Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2}) = 4 ∧
      Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2} ≠ ⊤) ∧
    (∀ (n : ℕ) (i j : ℤ),
      (sr (i : ZMod n) * sr (j : ZMod n) = r ((j - i : ℤ) : ZMod n)) ∧
      (∀ x : DihedralGroup n, x ∈ Subgroup.closure {sr (i : ZMod n), sr (j : ZMod n)} ↔
        x ∈ zpowers (r ((j - i : ℤ) : ZMod n)) ∨
        ∃ y ∈ zpowers (r ((j - i : ℤ) : ZMod n)), x = sr (i : ZMod n) * y) ∧
      (Subgroup.closure {sr (i : ZMod n), sr (j : ZMod n)} = ⊤ ↔ Int.gcd (j - i) n = 1)) ∧
    ¬ (∀ (n : ℕ) (a b : ZMod n), a ≠ b →
      Subgroup.closure {(sr a : DihedralGroup n), sr b} = ⊤) := by
  have set4 : (Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2} : Set (DihedralGroup 4)) =
      {1, r 2, sr 0, sr 2} := by
    have h := (reflections (n := 4) 0 2).1
    simp only [Int.cast_zero, Int.cast_ofNat, sub_zero] at h
    have z : ∀ x : DihedralGroup 4, x ∈ zpowers (r 2 : DihedralGroup 4) ↔ x = 1 ∨ x = r 2 := by
      intro x
      constructor
      · intro hx
        let K : Subgroup (DihedralGroup 4) :=
          { carrier := {x | x = 1 ∨ x = r 2}
            one_mem' := Or.inl rfl
            mul_mem' := by
              rintro a b (rfl | rfl) (rfl | rfl)
              · exact Or.inl (by decide)
              · exact Or.inr (by decide)
              · exact Or.inr (by decide)
              · exact Or.inl (by decide)
            inv_mem' := by
              rintro a (rfl | rfl)
              · exact Or.inl (by decide)
              · exact Or.inr (by decide) }
        exact (zpowers_le.mpr (show r 2 ∈ K from Or.inr rfl)) hx
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    ext x
    rw [SetLike.mem_coe, h x]
    simp only [z, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      mul_one]
    rw [show (sr 0 : DihedralGroup 4) * r 2 = sr 2 by decide, or_assoc]
  have c4 : Nat.card (Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2}) = 4 := by
    change Nat.card (Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2} : Set (DihedralGroup 4)) = 4
    rw [Nat.card_coe_set_eq, set4,
      show ({1, r 2, sr 0, sr 2} : Set (DihedralGroup 4)) =
        ↑({1, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) by simp,
      Set.ncard_coe_finset]
    decide
  have nt : Subgroup.closure {(sr 0 : DihedralGroup 4), sr 2} ≠ ⊤ := by
    intro h
    rw [h, card_top, DihedralGroup.nat_card] at c4
    omega
  refine ⟨⟨by decide, by decide, ?_, set4, c4, nt⟩, ?_, ?_⟩
  · exact orderOf_eq_prime (by decide) (by decide)
  · intro n i j
    exact ⟨by rw [sr_mul_sr, Int.cast_sub], reflections i j⟩
  · intro h
    exact nt (h 4 0 2 (by decide))

/-! ## A unique involution -/

open QuaternionGroup

lemma dic_invol (n : ℕ) [NeZero n] (x : QuaternionGroup n) :
    orderOf x = 2 ↔ x = a (n : ZMod (2 * n)) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have hn : (n : ZMod (2 * n)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) h
    have := NeZero.ne n
    omega
  have two : (n : ZMod (2 * n)) + n = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have an1 : (a (n : ZMod (2 * n)) : QuaternionGroup n) ≠ 1 := by
    rw [QuaternionGroup.one_def]
    exact fun h => hn (QuaternionGroup.a.inj h)
  constructor
  · intro h
    have h2 : x * x = 1 := by rw [← pow_two, ← h, pow_orderOf_eq_one]
    have h1 : x ≠ 1 := fun e => by rw [e, orderOf_one] at h; omega
    rcases x with i | i
    · rw [a_mul_a, QuaternionGroup.one_def] at h2
      have e : i + i = 0 := QuaternionGroup.a.inj h2
      have dvd : 2 * n ∣ i.val + i.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
        exact e
      have lt := ZMod.val_lt i
      have : i.val = 0 ∨ i.val = n := by
        obtain ⟨k, hk⟩ := dvd
        have : k < 2 := by
          by_contra hc
          have := Nat.mul_le_mul_left (2 * n) (not_lt.mp hc)
          omega
        interval_cases k <;> omega
      rcases this with v | v
      · refine absurd ?_ h1
        rw [(ZMod.val_eq_zero i).mp v]
        rfl
      · have e2 := ZMod.natCast_zmod_val i
        rw [v] at e2
        exact congrArg a e2.symm
    · rw [xa_mul_xa, QuaternionGroup.one_def] at h2
      have e := QuaternionGroup.a.inj h2
      rw [add_sub_cancel_right] at e
      exact absurd e hn
  · rintro rfl
    exact orderOf_eq_prime (by rw [pow_two, a_mul_a, two]; rfl) an1

lemma dic_nonabelian (n : ℕ) (hn : 2 ≤ n) :
    ∃ x y : QuaternionGroup n, x * y ≠ y * x := by
  refine ⟨a 1, xa 0, fun h => ?_⟩
  rw [a_mul_xa, xa_mul_a] at h
  have e := QuaternionGroup.xa.inj h
  have : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
    have : (0 : ZMod (2 * n)) + 1 - (0 - 1) = 0 := by rw [← e, sub_self]
    push_cast
    linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by omega) this
  omega

lemma dic_card (n : ℕ) [NeZero n] : Nat.card (QuaternionGroup n) = 4 * n := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma central_of_unique {G : Type*} [Group G] (z : G) (hz : orderOf z = 2)
    (uniq : ∀ w : G, orderOf w = 2 → w = z) : z ∈ Subgroup.center G := by
  refine mem_center_iff.mpr (fun g => ?_)
  have h : orderOf (g * z * g⁻¹) = 2 := by
    rw [← hz]
    exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z
  have := uniq _ h
  calc g * z = g * z * g⁻¹ * g := by group
    _ = z * g := by rw [this]

lemma sylow_of_unique {G : Type*} [Group G] [Finite G] (even : 2 ∣ Nat.card G)
    (z : G) (uniq : ∀ w : G, orderOf w = 2 ↔ w = z) (P : Sylow 2 G) :
    (∃! w : P, orderOf w = 2) ∧
      (IsCyclic P ∨ ∃ m : ℕ, 3 ≤ m ∧ Nat.card P = 2 ^ m ∧
        Nonempty (P ≃* QuaternionGroup (2 ^ (m - 2)))) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dvd : 2 ∣ Nat.card P := P.dvd_card_of_dvd_card even
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 dvd
  have wz : (w : G) = z := (uniq _).mp (by rw [Subgroup.orderOf_coe]; exact hw)
  have one : ∀ v : P, orderOf v = 2 → v = w := by
    intro v hv
    apply Subtype.ext
    rw [wz]
    exact (uniq _).mp (by rw [Subgroup.orderOf_coe]; exact hv)
  refine ⟨⟨w, hw, one⟩, ?_⟩
  obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
  have m1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; rw [hm] at dvd; omega
    · exact h
  have uq : ∃! H : Subgroup P, Nat.card H = 2 := by
    refine ⟨zpowers w, by simp only [Nat.card_zpowers, hw], fun H hH => ?_⟩
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hH])
    have vw : (v : P) = w := one _ (by rw [Subgroup.orderOf_coe]; exact hv)
    symm
    refine eq_of_le_of_card_ge (zpowers_le.mpr (vw ▸ v.2)) (le_of_eq ?_)
    rw [hH, Nat.card_zpowers, hw]
  rcases ((Astra.PgroupsUniqueSubgroupOfOrderP1.Classification.certificate (p := 2) m1 hm).1.mp
      uq) with c | ⟨_, m3, e⟩
  · exact Or.inl c
  · exact Or.inr ⟨m, m3, hm, e⟩

lemma split_of_unique {G : Type*} [Group G] [Finite G] (z : G)
    (uniq : ∀ w : G, orderOf w = 2 ↔ w = z) (P : Sylow 2 G) (hP : Nat.card P = 2)
    (M : Subgroup G) (hM : M.index = 2) : Nonempty (G ≃* M × P) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : orderOf z = 2 := (uniq z).mpr rfl
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 (by rw [hP])
  have wz : (w : G) = z := (uniq _).mp (by rw [Subgroup.orderOf_coe]; exact hw)
  have zP : zpowers z = (P : Subgroup G) := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr (wz ▸ w.2)) (le_of_eq ?_)
    rw [hP, Nat.card_zpowers, hz]
  have central : ∀ x ∈ (P : Subgroup G), ∀ g : G, g * x = x * g := by
    intro x hx g
    rw [← zP] at hx
    have : zpowers z ≤ Subgroup.center G :=
      zpowers_le.mpr (central_of_unique z hz (fun w h => (uniq w).mp h))
    exact mem_center_iff.mp (this hx) g
  have cM : Nat.card M * 2 = Nat.card G := by rw [← hM]; exact M.card_mul_index
  have nd : ¬ 2 ∣ Nat.card M := by
    intro h
    have : 2 ^ 2 ∣ Nat.card G := by
      rw [← cM, pow_two]; exact Nat.mul_dvd_mul_right h 2
    have le := (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp this
    rw [Sylow.card_eq_multiplicity] at hP
    have : (Nat.card G).factorization 2 = 1 :=
      Nat.pow_right_injective (le_refl 2) (by simpa using hP)
    omega
  have zM : z ∉ M := by
    intro h
    apply nd
    have := orderOf_dvd_natCard (⟨z, h⟩ : M)
    rwa [Subgroup.orderOf_mk, hz] at this
  let f : M × (P : Subgroup G) →* G :=
    MonoidHom.noncommCoprod M.subtype (P : Subgroup G).subtype
      (fun m x => central x.1 x.2 m.1)
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨m, x⟩ h
    change (m : G) * (x : G) = 1 at h
    have xM : (x : G) ∈ M := by
      rw [eq_inv_of_mul_eq_one_right h]; exact inv_mem m.2
    have x1 : (x : G) = 1 := by
      by_contra hx
      have : orderOf (⟨x, x.2⟩ : (P : Subgroup G)) = 2 := by
        have d := orderOf_dvd_natCard (⟨x, x.2⟩ : (P : Subgroup G))
        rw [hP] at d
        rcases (Nat.dvd_prime Nat.prime_two).mp d with e | e
        · exact absurd (congrArg Subtype.val (orderOf_eq_one_iff.mp e)) hx
        · exact e
      have xz : (x : G) = z := (uniq _).mp ((Subgroup.orderOf_coe (⟨x, x.2⟩ : (P : Subgroup G))).trans this)
      exact zM (xz ▸ xM)
    rw [x1, mul_one] at h
    exact Prod.ext (Subtype.ext h) (Subtype.ext x1)
  have bij : Function.Bijective f := by
    have := Fintype.ofFinite G
    refine (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
    rw [Nat.card_prod, hP, cM]
  exact ⟨(MulEquiv.ofBijective f bij).symm⟩

lemma dic3_sylow (P : Sylow 2 (QuaternionGroup 3)) : IsCyclic P ∧ Nat.card P = 4 := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c : Nat.card (QuaternionGroup 3) = 12 := dic_card 3
  have f : (12 : ℕ).factorization 2 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
      add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have cP : Nat.card P = 4 := by rw [Sylow.card_eq_multiplicity, c, f]; rfl
  have ob : orderOf (xa 0 : QuaternionGroup 3) = 4 := QuaternionGroup.orderOf_xa 0
  have cb : Nat.card (zpowers (xa 0 : QuaternionGroup 3)) = 4 := by rw [Nat.card_zpowers, ob]
  let Q : Sylow 2 (QuaternionGroup 3) := Sylow.ofCard (zpowers (xa 0)) (by rw [cb, c, f]; rfl)
  have : IsCyclic Q := inferInstanceAs (IsCyclic (zpowers (xa 0 : QuaternionGroup 3)))
  have e := Sylow.equiv Q P
  exact ⟨isCyclic_of_surjective e e.surjective, cP⟩

lemma dic3_b : ∃ P : Sylow 2 (QuaternionGroup 3),
    (P : Subgroup (QuaternionGroup 3)) = zpowers (xa 0) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb : IsPGroup 2 (zpowers (xa 0 : QuaternionGroup 3)) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers]; exact QuaternionGroup.orderOf_xa 0)
  obtain ⟨P, hP⟩ := hb.exists_le_sylow
  refine ⟨P, (eq_of_le_of_card_ge hP (le_of_eq ?_)).symm⟩
  rw [(dic3_sylow P).2, Nat.card_zpowers]
  exact (QuaternionGroup.orderOf_xa 0).symm

def q6map : QuaternionGroup 2 → QuaternionGroup 6
  | a i => a ((3 * i.val : ℕ) : ZMod 12)
  | xa i => xa ((3 * i.val : ℕ) : ZMod 12)

def q6hom : QuaternionGroup 2 →* QuaternionGroup 6 := MonoidHom.mk' q6map (by decide)

lemma dic6 :
    let S := Subgroup.closure {(a 3 : QuaternionGroup 6), xa 0}
    Nonempty (S ≃* QuaternionGroup 2) ∧ Nat.card S = 8 ∧
      ∃ P : Sylow 2 (QuaternionGroup 6), (P : Subgroup (QuaternionGroup 6)) = S := by
  intro S
  have inj : Function.Injective q6hom := by
    change Function.Injective q6map
    decide
  have ha : (a 3 : QuaternionGroup 6) ∈ S := subset_closure (by simp)
  have hx : (xa 0 : QuaternionGroup 6) ∈ S := subset_closure (by simp)
  have range : q6hom.range = S := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have h1 : ∀ i : ZMod 4, q6map (a i) = (a 3 : QuaternionGroup 6) ^ i.val := by decide
      have h2 : ∀ i : ZMod 4, q6map (xa i) = xa 0 * (a 3 : QuaternionGroup 6) ^ i.val := by
        decide
      rcases y with i | i
      · change q6map (a i) ∈ S
        rw [h1]; exact pow_mem ha _
      · change q6map (xa i) ∈ S
        rw [h2]; exact mul_mem hx (pow_mem ha _)
    · refine (closure_le _).mpr ?_
      rintro y (rfl | rfl)
      · exact ⟨a 1, by decide⟩
      · exact ⟨xa 0, by decide⟩
  have e : QuaternionGroup 2 ≃* S :=
    (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr range)
  have cS : Nat.card S = 8 := by
    rw [← Nat.card_congr e.toEquiv, dic_card]
  refine ⟨⟨e.symm⟩, cS, ?_⟩
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c : Nat.card (QuaternionGroup 6) = 24 := dic_card 6
  have f : (24 : ℕ).factorization 2 = 3 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
      add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  exact ⟨Sylow.ofCard S (by rw [cS, c, f]; rfl), rfl⟩

/-- grp.zoo.false-unique-involution-means-cyclic-or-two-group.witness -/
theorem unique_involution :
    (Nat.card (QuaternionGroup 3) = 12 ∧ (∃ x y : QuaternionGroup 3, x * y ≠ y * x) ∧
      ∃! x : QuaternionGroup 3, orderOf x = 2) ∧
    (∀ n : ℕ, 2 ≤ n → (¬ ∃ m, n = 2 ^ m) →
      (∃ x y : QuaternionGroup n, x * y ≠ y * x) ∧ (∃! x : QuaternionGroup n, orderOf x = 2) ∧
      Nat.card (QuaternionGroup n) = 4 * n ∧ ¬ IsCyclic (QuaternionGroup n) ∧
      ¬ IsPGroup 2 (QuaternionGroup n)) ∧
    (∀ m : ℕ, IsPGroup 2 (QuaternionGroup (2 ^ m))) ∧
    (∀ (G : Type) [Group G] [Finite G] (z : G), (∀ w : G, orderOf w = 2 ↔ w = z) →
      z ∈ Subgroup.center G ∧
      (2 ∣ Nat.card G → ∀ P : Sylow 2 G, (∃! w : P, orderOf w = 2) ∧
        (IsCyclic P ∨ ∃ m : ℕ, 3 ≤ m ∧ Nat.card P = 2 ^ m ∧
          Nonempty (P ≃* QuaternionGroup (2 ^ (m - 2))))) ∧
      (∀ P : Sylow 2 G, Nat.card P = 2 → ∀ M : Subgroup G, M.index = 2 →
        Nonempty (G ≃* M × P))) ∧
    (Nat.card (zpowers (xa 0 : QuaternionGroup 3)) = 4 ∧
      (∃ P : Sylow 2 (QuaternionGroup 3),
        (P : Subgroup (QuaternionGroup 3)) = zpowers (xa 0)) ∧
      ∀ P : Sylow 2 (QuaternionGroup 3), IsCyclic P ∧ Nat.card P = 4) ∧
    (Nonempty (Subgroup.closure {(a 3 : QuaternionGroup 6), xa 0} ≃* QuaternionGroup 2) ∧
      Nat.card (Subgroup.closure {(a 3 : QuaternionGroup 6), xa 0}) = 8 ∧
      ∃ P : Sylow 2 (QuaternionGroup 6), (P : Subgroup (QuaternionGroup 6)) =
        Subgroup.closure {(a 3 : QuaternionGroup 6), xa 0}) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], (∃! x : G, orderOf x = 2) →
      IsCyclic G ∨ IsPGroup 2 G) := by
  have uniq : ∀ (n : ℕ) [NeZero n], ∃! x : QuaternionGroup n, orderOf x = 2 := fun n _ =>
    ⟨_, (dic_invol n _).mpr rfl, fun x hx => (dic_invol n x).mp hx⟩
  have gen : ∀ n : ℕ, 2 ≤ n → (¬ ∃ m, n = 2 ^ m) →
      (∃ x y : QuaternionGroup n, x * y ≠ y * x) ∧ (∃! x : QuaternionGroup n, orderOf x = 2) ∧
      Nat.card (QuaternionGroup n) = 4 * n ∧ ¬ IsCyclic (QuaternionGroup n) ∧
      ¬ IsPGroup 2 (QuaternionGroup n) := by
    intro n hn np
    have : NeZero n := ⟨by omega⟩
    obtain ⟨x, y, h⟩ := dic_nonabelian n hn
    refine ⟨⟨x, y, h⟩, uniq n, dic_card n, fun c => ?_, fun p => ?_⟩
    · let := IsCyclic.commGroup (α := QuaternionGroup n)
      exact h (mul_comm x y)
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨k, hk⟩ := p.exists_card_eq
      rw [dic_card] at hk
      have : n ∣ 2 ^ k := hk ▸ Nat.dvd_mul_left n 4
      obtain ⟨m, _, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp this
      exact np ⟨m, e⟩
  have np3 : ¬ ∃ m, 3 = 2 ^ m := by
    rintro ⟨m, hm⟩
    rcases m with _ | m
    · simp at hm
    · rw [pow_succ] at hm; omega
  have g3 := gen 3 (by omega) np3
  refine ⟨⟨dic_card 3, g3.1, g3.2.1⟩, gen, ?_, ?_,
    ⟨by rw [Nat.card_zpowers]; exact QuaternionGroup.orderOf_xa 0, dic3_b, dic3_sylow⟩, dic6, ?_⟩
  · intro m
    refine IsPGroup.of_card (n := m + 2) ?_
    rw [dic_card]; ring
  · intro G _ _ z u
    exact ⟨central_of_unique z ((u z).mpr rfl) (fun w h => (u w).mp h),
      fun even P => sylow_of_unique even z u P,
      fun P hP M hM => split_of_unique z u P hP M hM⟩
  · intro h
    rcases h (QuaternionGroup 3) g3.2.1 with c | p
    · exact g3.2.2.2.1 c
    · exact g3.2.2.2.2 p

/-! ## A unique subgroup of order p -/

lemma unique_sub_of_unique_invol {G : Type*} [Group G] (z : G)
    (uniq : ∀ w : G, orderOf w = 2 ↔ w = z) [Finite G] :
    ∃! H : Subgroup G, Nat.card H = 2 := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : orderOf z = 2 := (uniq z).mpr rfl
  refine ⟨zpowers z, by simp only [Nat.card_zpowers, hz], fun H hH => ?_⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hH])
  have vz : (v : G) = z := (uniq _).mp (by rw [Subgroup.orderOf_coe]; exact hv)
  symm
  refine eq_of_le_of_card_ge (zpowers_le.mpr (vz ▸ v.2)) (le_of_eq ?_)
  rw [hH, Nat.card_zpowers, hz]

/-- grp.zoo.false-unique-subgroup-of-order-p-means-cyclic.witness -/
theorem unique_subgroup :
    (Nat.card (QuaternionGroup 2) = 8 ∧ IsPGroup 2 (QuaternionGroup 2) ∧
      (∃! H : Subgroup (QuaternionGroup 2), Nat.card H = 2) ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧
      (∀ g : QuaternionGroup 2, orderOf g ≤ 4) ∧
      ¬ ∃ H : Subgroup (QuaternionGroup 2),
        Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G → Nat.card G < 8 → ¬ IsCyclic G →
      ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      ¬ IsCyclic G →
      ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
        Nat.card {K : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) //
          Nat.card K = p} = p + 1) ∧
    (∀ (G : Type) [Group G] (n : ℕ), 1 ≤ n → Nat.card G = 2 ^ n →
      ((∃! H : Subgroup G, Nat.card H = 2) ↔
        IsCyclic G ∨ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))))) ∧
    ¬ (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      (∃! H : Subgroup G, Nat.card H = p) → IsCyclic G) := by
  have c8 : Nat.card (QuaternionGroup 2) = 8 := dic_card 2
  have pg : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) (by rw [c8]; rfl)
  have uq : ∃! H : Subgroup (QuaternionGroup 2), Nat.card H = 2 :=
    unique_sub_of_unique_invol _ (dic_invol 2)
  have nc : ¬ IsCyclic (QuaternionGroup 2) := by
    intro c
    obtain ⟨x, y, h⟩ := dic_nonabelian 2 (le_refl _)
    let := IsCyclic.commGroup (α := QuaternionGroup 2)
    exact h (mul_comm x y)
  refine ⟨⟨c8, pg, uq, nc, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro g
    have h : g ^ 4 = 1 := by revert g; decide
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h)
  · rintro ⟨H, ⟨e⟩⟩
    have inv : ∀ w : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), w ≠ 1 →
        w * w = 1 := by decide
    have img : ∀ w : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), w ≠ 1 →
        ((e.symm w : H) : QuaternionGroup 2) = a ((2 : ℕ) : ZMod (2 * 2)) := by
      intro w hw
      refine (dic_invol 2 _).mp (orderOf_eq_prime ?_ ?_)
      · rw [← Subgroup.coe_pow, ← map_pow, pow_two, inv w hw, map_one]
        rfl
      · intro h
        apply hw
        have : e.symm w = 1 := Subtype.ext h
        exact e.symm.injective (this.trans (map_one e.symm).symm)
    have h1 := img (Multiplicative.ofAdd 1, 1) (by decide)
    have h2 := img (1, Multiplicative.ofAdd 1) (by decide)
    have := e.symm.injective (Subtype.ext (h1.trans h2.symm))
    exact absurd this (by decide)
  · intro G _ _ p2 lt hnc
    have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := p2.exists_card_eq
    have n3 : n < 3 := by
      by_contra h
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (not_lt.mp h)
      omega
    interval_cases n
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by rw [hn]; rfl)).1
      exact absurd (isCyclic_of_subsingleton (α := G)) hnc
    · exact absurd (isCyclic_of_prime_card (p := 2) (by rw [hn]; rfl)) hnc
    · have c4 : Nat.card G = 4 := by rw [hn]; rfl
      have expo : Monoid.exponent G = 2 := (not_isCyclic_iff_exponent_eq_prime Nat.prime_two
        (by rw [c4]; rfl)).mp hnc
      have : IsKleinFour G := ⟨c4, expo⟩
      have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
        ⟨by simp [Nat.card_eq_fintype_card], by
          rw [Monoid.exponent_prod]
          simp [Monoid.exponent_multiplicative, ZMod.exponent]⟩
      obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := G)
        (G₂ := Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
      exact ⟨⊤, ⟨Subgroup.topEquiv.trans e⟩⟩
  · intro p _ odd G _ _ pgp hnc
    obtain ⟨N, _, _, ⟨e⟩⟩ := Astra.PgroupsUniqueSubgroupOfOrderP1.Rank.rank odd pgp hnc
    exact ⟨N, ⟨e⟩, (Astra.PgroupsOrderPSquared1.Subgroups.certificate.{0} p Fact.out).2.1.2.1⟩
  · intro G _ n n1 hn
    have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hn]; positivity)
    have h := (Astra.PgroupsUniqueSubgroupOfOrderP1.Classification.certificate (p := 2) n1 hn).1
    simpa using h
  · intro h
    exact nc (h 2 Nat.prime_two _ pg uq)

/-! ## Commuting with a double transposition in S5 -/

def c5 : Perm (Fin 5) := swap 0 1 * swap 2 3

/-- The eight permutations of the answer, the points 1..5 being 0..4. -/
def eight : Finset (Perm (Fin 5)) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2,
    swap 0 1, swap 2 3, List.formPerm [0, 2, 1, 3], List.formPerm [0, 3, 1, 2]}

def four : Finset (Perm (Fin 5)) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

set_option maxRecDepth 20000 in
/-- x.grp.zoo.a5-and-s5.01.solution -/
theorem s5_centralizer :
    (∀ σ : Perm (Fin 5), σ * c5 = c5 * σ ↔ σ ∈ eight) ∧
    eight.card = 8 ∧ four.card = 4 ∧
    (∀ σ : Perm (Fin 5), (σ ∈ alternatingGroup (Fin 5) ∧ σ * c5 = c5 * σ) ↔ σ ∈ four) ∧
    (∀ σ : Perm (Fin 5), σ * c5 * σ⁻¹ = swap (σ 0) (σ 1) * swap (σ 2) (σ 3)) ∧
    (∀ σ : Perm (Fin 5), σ * c5 * σ⁻¹ = c5 ↔
      (({σ 0, σ 1} : Finset (Fin 5)) = {0, 1} ∧ ({σ 2, σ 3} : Finset (Fin 5)) = {2, 3}) ∨
      (({σ 0, σ 1} : Finset (Fin 5)) = {2, 3} ∧ ({σ 2, σ 3} : Finset (Fin 5)) = {0, 1})) ∧
    (∀ σ : Perm (Fin 5), σ * c5 = c5 * σ → σ 4 = 4) ∧
    (sign (swap 0 1 : Perm (Fin 5)) = -1 ∧ sign (swap 2 3 : Perm (Fin 5)) = -1 ∧
      sign (List.formPerm [0, 2, 1, 3] : Perm (Fin 5)) = -1 ∧
      sign (List.formPerm [0, 3, 1, 2] : Perm (Fin 5)) = -1 ∧
      ∀ σ ∈ four, sign σ = 1) := by
  have h1 : ∀ σ : Perm (Fin 5), σ * c5 = c5 * σ ↔ σ ∈ eight := by decide +kernel
  have sg : ∀ σ ∈ four, sign σ = 1 := by decide +kernel
  have h4 : ∀ σ : Perm (Fin 5), σ ∈ eight → sign σ = 1 → σ ∈ four := by decide +kernel
  have sub : ∀ σ : Perm (Fin 5), σ ∈ four → σ ∈ eight := by decide +kernel
  have rel : ∀ σ : Perm (Fin 5), σ * c5 * σ⁻¹ = swap (σ 0) (σ 1) * swap (σ 2) (σ 3) := by
    intro σ
    rw [swap_apply_apply, swap_apply_apply, c5]
    group
  refine ⟨h1, by decide +kernel, by decide +kernel, ?_, rel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, sg⟩
  intro σ
  rw [mem_alternatingGroup, h1]
  exact ⟨fun h => h4 σ h.2 h.1, fun h => ⟨sg σ h, sub σ h⟩⟩

end Arche.Lessons.Sol.L8.B7
