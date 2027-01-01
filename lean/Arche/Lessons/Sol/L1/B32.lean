import Mathlib

/-!
Witnesses of false claims about cosets, normal subgroups and quotients.
-/

namespace Arche.Lessons.Sol.L1.B32

open Equiv Equiv.Perm
open scoped Pointwise

/-! ### Helpers -/

lemma mem_zpowers_two {G : Type*} [Group G] {x y : G} (hx : x * x = 1) :
    y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hx
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; simp only [zpow_mul, h2, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

lemma not_normal_of {G : Type*} [Group G] {H : Subgroup G} (g h : G) (hh : h ∈ H)
    (hc : g * h * g⁻¹ ∉ H) : ¬ H.Normal := fun n => hc (n.conj_mem h hh g)

lemma comm_of_card_le_five (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    ∀ a b : G, a * b = b * a := by
  intro a b
  have h0 : 0 < Nat.card G := Nat.card_pos
  have key : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := isCyclic_of_prime_card hc
    exact (IsCyclic.commGroup (α := G)).mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  rcases this with h1 | h2 | h3 | h4 | h5
  · have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · exact key 2 Nat.prime_two h2
  · exact key 3 Nat.prime_three h3
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h4' : Nat.card G = 2 ^ 2 := h4
    exact (IsPGroup.commGroupOfCardEqPrimeSq h4').mul_comm a b
  · exact key 5 Nat.prime_five h5

/-- In a finite group of order below 8 there is no chain `⊥ < H < L < ⊤`. -/
lemma no_long_chain {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8)
    {H L : Subgroup G} (hHL : H ≤ L) : H = ⊥ ∨ H = L ∨ L = ⊤ := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hHL
  obtain ⟨c, hc⟩ := Subgroup.card_subgroup_dvd_card L
  have hH1 : Nat.card H ≠ 1 := fun h => h1 (Subgroup.card_eq_one.mp h)
  have hH0 : 0 < Nat.card H := Nat.card_pos
  have hb1 : b ≠ 1 := by
    intro h
    rw [h, mul_one] at hb
    exact h2 (Subgroup.eq_of_le_of_card_ge hHL hb.le)
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, mul_one] at hc
    exact h3 (Subgroup.eq_top_of_card_eq L hc.symm)
  have hG0 : 0 < Nat.card G := Nat.card_pos
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb
    have : 0 < Nat.card L := Nat.card_pos
    omega
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    omega
  have : 2 * 2 * 2 ≤ Nat.card H * b * c :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rw [← hb, ← hc] at this
  omega

/-! ### Intersection with a normal subgroup -/

/-- grp.cosets.false-intersection-with-normal-is-normal.witness -/
theorem intersection_with_normal_witness :
    (let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
      (⊤ : Subgroup (Perm (Fin 3))).Normal ∧ H ⊓ ⊤ = H ∧ ¬ H.Normal) ∧
    (let g : Perm (Fin 4) := finRotate 4;
     let H : Subgroup (Perm (Fin 4)) := Subgroup.zpowers g;
     let t : Perm (Fin 4) := swap 0 2 * swap 1 3;
      (alternatingGroup (Fin 4)).Normal ∧ alternatingGroup (Fin 4) ≠ ⊤ ∧
      g ^ 2 = t ∧ H ⊓ alternatingGroup (Fin 4) = Subgroup.zpowers t ∧
      (Subgroup.zpowers t).map (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom
        = Subgroup.zpowers (swap 1 2 * swap 0 3) ∧
      ¬ (H ⊓ alternatingGroup (Fin 4)).Normal) ∧
    (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
      (∃ N : Subgroup (DihedralGroup 4),
        (N : Set (DihedralGroup 4)) = {1, DihedralGroup.r 2, s, DihedralGroup.r 2 * s} ∧
        N.Normal ∧ N ≠ ⊤ ∧ H ⊓ N = H) ∧ ¬ H.Normal) ∧
    (∀ (G : Type*) [Group G] (H N : Subgroup G) [N.Normal],
      ∀ h ∈ H, ∀ x ∈ H ⊓ N, h * x * h⁻¹ ∈ H ⊓ N) ∧
    ¬ (∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal], (H ⊓ N).Normal) := by
  have A : ¬ (Subgroup.zpowers (swap (0 : Fin 3) 1)).Normal := by
    refine not_normal_of (swap 0 2) (swap 0 1) (Subgroup.mem_zpowers _) ?_
    rw [mem_zpowers_two (by decide)]; decide
  refine ⟨⟨inferInstance, inf_top_eq _, A⟩, ?_, ?_, ?_, ?_⟩
  · intro g H t
    have hgt : g ^ 2 = t := by decide
    have ht : t * t = 1 := by decide
    have hHt : H ⊓ alternatingGroup (Fin 4) = Subgroup.zpowers t := by
      apply le_antisymm
      · rintro x ⟨⟨k, rfl⟩, hx⟩
        have hs : sign g = -1 := by decide
        have hx' : sign (g ^ k) = 1 := hx
        rw [map_zpow, hs] at hx'
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · change g ^ (2 * m) ∈ _
          rw [zpow_mul]
          have : g ^ (2 : ℤ) = t := by rw [zpow_two, ← pow_two, hgt]
          rw [this]; exact ⟨m, rfl⟩
        · rw [Odd.neg_one_zpow ⟨m, rfl⟩] at hx'
          exact absurd hx' (by decide)
      · rw [Subgroup.zpowers_le]
        refine ⟨hgt ▸ Subgroup.npow_mem_zpowers g 2, ?_⟩
        change sign t = 1
        decide
    refine ⟨inferInstance, ?_, hgt, hHt, ?_, ?_⟩
    · intro h
      have : (swap (0 : Fin 4) 1) ∈ alternatingGroup (Fin 4) := h ▸ Subgroup.mem_top _
      rw [mem_alternatingGroup] at this
      exact absurd this (by decide)
    · rw [MonoidHom.map_zpowers]
      congr 1
      change swap (0 : Fin 4) 1 * t * (swap 0 1)⁻¹ = _
      decide
    · rw [hHt]
      refine not_normal_of (swap 0 1) t (Subgroup.mem_zpowers _) ?_
      rw [mem_zpowers_two ht]; decide
  · intro s H
    have hs : s * s = 1 := by decide
    let N : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.r 2 ∨ x = s ∨ x = DihedralGroup.r 2 * s}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ x y : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
                x = DihedralGroup.r 2 * DihedralGroup.sr 0) →
              (y = 1 ∨ y = DihedralGroup.r 2 ∨ y = DihedralGroup.sr 0 ∨
                y = DihedralGroup.r 2 * DihedralGroup.sr 0) →
              (x * y = 1 ∨ x * y = DihedralGroup.r 2 ∨ x * y = DihedralGroup.sr 0 ∨
                x * y = DihedralGroup.r 2 * DihedralGroup.sr 0) := by decide
          intro x y hx hy; exact this x y hx hy
        inv_mem' := by
          have : ∀ x : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
                x = DihedralGroup.r 2 * DihedralGroup.sr 0) →
              (x⁻¹ = 1 ∨ x⁻¹ = DihedralGroup.r 2 ∨ x⁻¹ = DihedralGroup.sr 0 ∨
                x⁻¹ = DihedralGroup.r 2 * DihedralGroup.sr 0) := by decide
          intro x hx; exact this x hx }
    refine ⟨⟨N, rfl, ⟨?_⟩, ?_, ?_⟩, ?_⟩
    · have : ∀ x g : DihedralGroup 4,
          (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
            x = DihedralGroup.r 2 * DihedralGroup.sr 0) →
          (g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = DihedralGroup.r 2 ∨ g * x * g⁻¹ = DihedralGroup.sr 0 ∨
            g * x * g⁻¹ = DihedralGroup.r 2 * DihedralGroup.sr 0) := by decide
      intro x hx g; exact this x g hx
    · intro h
      have : (DihedralGroup.r 1 : DihedralGroup 4) ∈ N := h ▸ Subgroup.mem_top _
      revert this
      change ¬ (_ ∨ _ ∨ _ ∨ _)
      decide
    · refine inf_eq_left.mpr ?_
      rw [Subgroup.zpowers_le]; exact Or.inr (Or.inr (Or.inl rfl))
    · refine not_normal_of (DihedralGroup.r 1) s (Subgroup.mem_zpowers _) ?_
      rw [mem_zpowers_two hs]; decide
  · intro G _ H N _ h hh x hx
    exact ⟨H.mul_mem (H.mul_mem hh hx.1) (H.inv_mem hh), (inferInstance : N.Normal).conj_mem x hx.2 h⟩
  · intro h
    exact A (by simpa using h (Perm (Fin 3)) ⊤ (Subgroup.zpowers (swap 0 1)))

/-! ### Isomorphic normal subgroups, non-isomorphic quotients -/

lemma small_quotients_iso (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 8)
    (N M : Subgroup G) [N.Normal] [M.Normal] (e : N ≃* M) : Nonempty (G ⧸ N ≃* G ⧸ M) := by
  have hNM : Nat.card N = Nat.card M := Nat.card_congr e.toEquiv
  by_cases h1 : Nat.card N = 1
  · have hN : N = ⊥ := Subgroup.card_eq_one.mp h1
    have hM : M = ⊥ := Subgroup.card_eq_one.mp (hNM ▸ h1)
    exact ⟨QuotientGroup.quotientMulEquivOfEq (hN.trans hM.symm)⟩
  have a := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have b := Subgroup.card_eq_card_quotient_mul_card_subgroup M
  have hN0 : 0 < Nat.card N := Nat.card_pos
  have hq : Nat.card (G ⧸ N) = Nat.card (G ⧸ M) := by
    rw [← hNM] at b
    exact Nat.eq_of_mul_eq_mul_right hN0 (a.symm.trans b)
  have h3 : Nat.card (G ⧸ N) ≤ 3 := by
    by_contra h
    have : 4 * 2 ≤ Nat.card (G ⧸ N) * Nat.card N := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h0 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  have cyc : ∀ (Q : Type _) [Group Q] [Finite Q], 0 < Nat.card Q → Nat.card Q ≤ 3 → IsCyclic Q := by
    intro Q _ _ h0 h3
    have : Nat.card Q = 1 ∨ Nat.card Q = 2 ∨ Nat.card Q = 3 := by omega
    rcases this with h | h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact inferInstance
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card h
    · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card h
  haveI := cyc (G ⧸ N) h0 h3
  haveI := cyc (G ⧸ M) (hq ▸ h0) (hq ▸ h3)
  exact ⟨mulEquivOfCyclicCardEq hq⟩

lemma aux_two : ¬ (2 • ((1, 0) : ZMod 4 × ZMod 2) = (0, 0) ∨
    2 • ((1, 0) : ZMod 4 × ZMod 2) = (0, 1)) := by decide

lemma aux_four : 4 • ((1, 0) : ZMod 4 × ZMod 2) = (0 : ZMod 4 × ZMod 2) := by decide

/-- grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients.witness -/
theorem isomorphic_normal_quotients_witness :
    (let G := ZMod 4 × ZMod 2;
     let N : AddSubgroup G := AddSubgroup.zmultiples (2, 0);
     let M : AddSubgroup G := AddSubgroup.zmultiples (0, 1);
      (N : Set G) = {(0, 0), (2, 0)} ∧ (M : Set G) = {(0, 0), (0, 1)} ∧
      IsAddCyclic N ∧ IsAddCyclic M ∧ Nat.card N = 2 ∧ Nat.card M = 2 ∧
      Nonempty (N ≃+ M) ∧
      Nat.card (G ⧸ N) = 4 ∧ Nat.card (G ⧸ M) = 4 ∧
      (∀ q : G ⧸ N, q + q = 0) ∧ ¬ IsAddCyclic (G ⧸ N) ∧
      addOrderOf (((1, 0) : G) : G ⧸ M) = 4 ∧ IsAddCyclic (G ⧸ M) ∧
      ¬ Nonempty (G ⧸ N ≃+ G ⧸ M) ∧
      (∀ f : G ≃+ G, N.map f.toAddMonoidHom ≠ M)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 →
      ∀ (N M : Subgroup G) [N.Normal] [M.Normal], Nonempty (N ≃* M) →
        Nonempty (G ⧸ N ≃* G ⧸ M)) ∧
    (let A : AddSubgroup ℤ := AddSubgroup.zmultiples 2;
     let B : AddSubgroup ℤ := AddSubgroup.zmultiples 3;
      Nonempty (A ≃+ ℤ) ∧ Nonempty (B ≃+ ℤ) ∧ Nat.card (ℤ ⧸ A) = 2 ∧ Nat.card (ℤ ⧸ B) = 3 ∧
      ¬ Nonempty (ℤ ⧸ A ≃+ ℤ ⧸ B)) ∧
    ¬ (∀ (G : Type) [AddCommGroup G] (N M : AddSubgroup G),
        Nonempty (N ≃+ M) → Nonempty (G ⧸ N ≃+ G ⧸ M)) := by
  have W : (let G := ZMod 4 × ZMod 2;
     let N : AddSubgroup G := AddSubgroup.zmultiples (2, 0);
     let M : AddSubgroup G := AddSubgroup.zmultiples (0, 1);
      (N : Set G) = {(0, 0), (2, 0)} ∧ (M : Set G) = {(0, 0), (0, 1)} ∧
      IsAddCyclic N ∧ IsAddCyclic M ∧ Nat.card N = 2 ∧ Nat.card M = 2 ∧
      Nonempty (N ≃+ M) ∧
      Nat.card (G ⧸ N) = 4 ∧ Nat.card (G ⧸ M) = 4 ∧
      (∀ q : G ⧸ N, q + q = 0) ∧ ¬ IsAddCyclic (G ⧸ N) ∧
      addOrderOf (((1, 0) : G) : G ⧸ M) = 4 ∧ IsAddCyclic (G ⧸ M) ∧
      ¬ Nonempty (G ⧸ N ≃+ G ⧸ M) ∧
      (∀ f : G ≃+ G, N.map f.toAddMonoidHom ≠ M)) := by
    intro G N M
    have hset : ∀ a : G, a + a = 0 → a ≠ 0 →
        (AddSubgroup.zmultiples a : Set G) = {0, a} := by
      intro a ha _
      ext y
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : (2 : ℤ) • a = 0 := by rw [two_zsmul]; exact ha
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left; show (2 * m) • a = 0
          rw [mul_comm, mul_zsmul, h2, zsmul_zero]
        · right; show (2 * m + 1) • a = a
          rw [add_zsmul, mul_comm, mul_zsmul, h2, zsmul_zero, zero_add, one_zsmul]
      · rintro (rfl | rfl)
        · exact zero_mem _
        · exact AddSubgroup.mem_zmultiples _
    have hN : (N : Set G) = {(0, 0), (2, 0)} := hset (2, 0) (by decide) (by decide)
    have hM : (M : Set G) = {(0, 0), (0, 1)} := hset (0, 1) (by decide) (by decide)
    have cN : Nat.card N = 2 := by
      change Nat.card (N : Set G) = 2
      rw [Nat.card_coe_set_eq, hN, Set.ncard_pair (by decide)]
    have cM : Nat.card M = 2 := by
      change Nat.card (M : Set G) = 2
      rw [Nat.card_coe_set_eq, hM, Set.ncard_pair (by decide)]
    have cycN : IsAddCyclic N := inferInstance
    have cycM : IsAddCyclic M := inferInstance
    have cG : Nat.card G = 8 := by
      show Nat.card (ZMod 4 × ZMod 2) = 8
      rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have qN : Nat.card (G ⧸ N) = 4 := by
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N
      rw [cG, cN] at this; omega
    have qM : Nat.card (G ⧸ M) = 4 := by
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup M
      rw [cG, cM] at this; omega
    have two : ∀ q : G ⧸ N, q + q = 0 := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
        have : ∀ a : ZMod 4 × ZMod 2, a + a = (0, 0) ∨ a + a = (2, 0) := by decide
        rw [← SetLike.mem_coe, hN]
        exact this a
    have ncN : ¬ IsAddCyclic (G ⧸ N) := by
      intro h
      obtain ⟨g, hg⟩ := h.exists_generator
      have h4 := addOrderOf_eq_card_of_forall_mem_zmultiples hg
      have : addOrderOf g ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact two g)
      rw [h4, qN] at this
      omega
    have o4 : addOrderOf (((1, 0) : G) : G ⧸ M) = 4 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine addOrderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
      · change ¬ (2 • (((1, 0) : G) : G ⧸ M)) = 0
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← SetLike.mem_coe, hM]
        have : ¬ (2 • ((1, 0) : ZMod 4 × ZMod 2) = (0, 0) ∨
          2 • ((1, 0) : ZMod 4 × ZMod 2) = (0, 1)) := aux_two
        exact this
      · change (4 • (((1, 0) : G) : G ⧸ M)) = 0
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        have : 4 • ((1, 0) : ZMod 4 × ZMod 2) = (0 : ZMod 4 × ZMod 2) := aux_four
        change 4 • ((1, 0) : ZMod 4 × ZMod 2) ∈ M
        rw [this]; exact zero_mem _
    have cycQ : IsAddCyclic (G ⧸ M) :=
      isAddCyclic_of_addOrderOf_eq_card _ (o4.trans qM.symm)
    have hNMiso : Nonempty (N ≃+ M) := ⟨addEquivOfAddCyclicCardEq (cN.trans cM.symm)⟩
    refine ⟨hN, hM, cycN, cycM, cN, cM, hNMiso, qN, qM, two, ncN, o4, cycQ, ?_, ?_⟩
    · rintro ⟨e⟩
      exact ncN (e.isAddCyclic.mpr cycQ)
    · intro f hf
      have h1 : f (2, 0) ∈ M := by
        rw [← hf]; exact ⟨(2, 0), AddSubgroup.mem_zmultiples _, rfl⟩
      have h2 : f (2, 0) = f (1, 0) + f (1, 0) := by
        rw [← map_add]; congr 1
      have h3 : f (2, 0) ≠ 0 := by
        intro h
        have : ((2, 0) : G) = 0 := f.injective (h.trans (map_zero f).symm)
        exact absurd this (by decide)
      rw [← SetLike.mem_coe, hM] at h1
      rcases h1 with h1 | h1
      · exact h3 h1
      · have : ∀ a : ZMod 4 × ZMod 2, a + a ≠ (0, 1) := by decide
        exact this (f (1, 0)) (h2.symm.trans h1)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro G _ _ hG N M _ _ ⟨e⟩
    exact small_quotients_iso G hG N M e
  · intro A B
    have iso : ∀ n : ℤ, n ≠ 0 → Nonempty (AddSubgroup.zmultiples n ≃+ ℤ) := by
      intro n hn
      let f : ℤ →+ AddSubgroup.zmultiples n :=
        (zmultiplesHom ℤ n).codRestrict _ (fun k => ⟨k, rfl⟩)
      refine ⟨(AddEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
      · intro a b h
        have : a • n = b • n := congrArg Subtype.val h
        simpa [hn] using this
      · rintro ⟨_, k, rfl⟩
        exact ⟨k, rfl⟩
    have cA : Nat.card (ℤ ⧸ A) = 2 := by
      exact (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 2).toEquiv).trans (Nat.card_zmod 2)
    have cB : Nat.card (ℤ ⧸ B) = 3 := by
      exact (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 3).toEquiv).trans (Nat.card_zmod 3)
    refine ⟨iso 2 (by norm_num), iso 3 (by norm_num), cA, cB, ?_⟩
    rintro ⟨e⟩
    have := Nat.card_congr e.toEquiv
    omega
  · intro h
    obtain ⟨_, _, _, _, _, _, hiso, _, _, _, _, _, _, hne, _⟩ := W
    exact hne (h _ _ _ hiso)

/-! ### Left cosets and right cosets -/

/-- grp.cosets.false-left-coset-is-right-coset.witness -/
theorem left_coset_right_coset_witness :
    (let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
     let g : Perm (Fin 3) := swap 0 2;
     let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
      (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧
      g • (H : Set (Perm (Fin 3))) = {swap 0 2, c} ∧
      MulOpposite.op g • (H : Set (Perm (Fin 3))) = {swap 0 2, c⁻¹} ∧
      g • (H : Set (Perm (Fin 3))) ≠ MulOpposite.op g • (H : Set (Perm (Fin 3))) ∧
      g * swap 0 1 * g⁻¹ = swap 1 2 ∧ swap 1 2 ∉ H) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ (H : Subgroup G) (g : G),
      g • (H : Set G) = MulOpposite.op g • (H : Set G)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G) (g : G),
      g • (H : Set G) = MulOpposite.op g • (H : Set G)) := by
  have hs : (swap (0 : Fin 3) 1) * swap 0 1 = 1 := by decide
  have hH : (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) = {1, swap 0 1} := by
    ext y; simp [mem_zpowers_two hs]
  have h1 : (swap (0 : Fin 3) 2) • ({1, swap 0 1} : Set (Perm (Fin 3)))
      = {swap 0 2, swap 0 1 * swap 1 2} := by
    rw [Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one]
    congr 2
    decide
  have h2 : MulOpposite.op (swap (0 : Fin 3) 2) • ({1, swap 0 1} : Set (Perm (Fin 3)))
      = {swap 0 2, (swap 0 1 * swap 1 2)⁻¹} := by
    rw [Set.smul_set_insert, Set.smul_set_singleton, MulOpposite.smul_eq_mul_unop,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
    congr 2
    decide
  have hne : (swap (0 : Fin 3) 2) • (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3)))
      ≠ MulOpposite.op (swap (0 : Fin 3) 2) •
        (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) := by
    rw [hH, h1, h2]
    intro h
    have : swap (0 : Fin 3) 1 * swap 1 2 ∈
        ({swap 0 2, (swap 0 1 * swap 1 2)⁻¹} : Set (Perm (Fin 3))) := by
      rw [← h]; exact Set.mem_insert_of_mem _ rfl
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact absurd this (by decide)
  refine ⟨⟨hH, by rw [hH]; exact h1, by rw [hH]; exact h2, hne, by decide, ?_⟩, ?_, ?_⟩
  · rw [mem_zpowers_two hs]; decide
  · intro G _ _ hG H g
    have c := comm_of_card_le_five G hG
    ext y
    simp only [Set.mem_smul_set, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact exists_congr fun a => and_congr_right fun _ => by rw [c g a]
  · intro h
    exact hne (h _ _ _)

/-! ### Maximal subgroups of non-prime index -/

lemma small_maximal_prime_index (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 12)
    (M : Subgroup G) (hM : IsCoatom M) : M.index.Prime := by
  have hmul := M.card_mul_index
  have h0 : 0 < Nat.card G := Nat.card_pos
  have hM0 : 0 < Nat.card M := Nat.card_pos
  have hi1 : M.index ≠ 1 := fun h => hM.1 (Subgroup.index_eq_one.mp h)
  have hi0 : M.index ≠ 0 := by
    intro h; rw [h, mul_zero] at hmul; omega
  by_cases hb : Nat.card M = 1
  · have hbot : M = ⊥ := Subgroup.card_eq_one.mp hb
    have hGn : Nat.card G ≠ 1 := by
      intro h
      rw [h, hb, one_mul] at hmul
      exact hi1 hmul
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hGn
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hpd
    have : M < Subgroup.zpowers y := by
      rw [hbot, bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]
      intro h
      rw [h, orderOf_one] at hy
      exact hp.ne_one hy.symm
    have htop := hM.2 _ this
    have : Nat.card G = p := by
      rw [← hy, ← Nat.card_zpowers, htop, Subgroup.card_top]
    rw [hb, one_mul] at hmul
    rw [hmul, this]; exact hp
  have h2 : 2 ≤ Nat.card M := by omega
  have h5 : M.index ≤ 5 := by
    by_contra h
    have : 2 * 6 ≤ Nat.card M * M.index := Nat.mul_le_mul h2 (by omega)
    omega
  have h4 : M.index ≠ 4 := by
    intro h4
    rw [h4] at hmul
    have hc : Nat.card M = 2 := by omega
    have h8 : Nat.card G = 2 ^ 3 := by omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨K, hK, hMK⟩ := Sylow.exists_subgroup_card_pow_succ (G := G) (p := 2) (n := 1)
      (H := M) (by rw [h8]; norm_num) (by rw [hc, pow_one])
    have : M < K := by
      refine lt_of_le_of_ne hMK fun h => ?_
      rw [← h, hc] at hK
      norm_num at hK
    have htop := hM.2 _ this
    rw [htop, Subgroup.card_top, h8] at hK
    norm_num at hK
  have : M.index = 2 ∨ M.index = 3 ∨ M.index = 5 := by omega
  rcases this with h | h | h <;> rw [h]
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five

/-- grp.cosets.false-maximal-has-prime-index.witness -/
theorem maximal_prime_index_witness :
    (∃ c : alternatingGroup (Fin 4),
      (c : Perm (Fin 4)) = swap 0 1 * swap 1 2 ∧
      Nat.card (Subgroup.zpowers c) = 3 ∧ (Subgroup.zpowers c).index = 4 ∧
      IsCoatom (Subgroup.zpowers c) ∧ ¬ (Subgroup.zpowers c).index.Prime) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 →
      ∀ M : Subgroup G, IsCoatom M → M.index.Prime) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (M : Subgroup G), IsCoatom M → M.index.Prime) := by
  have hc : (swap (0 : Fin 4) 1 * swap 1 2) ∈ alternatingGroup (Fin 4) := by
    rw [mem_alternatingGroup]; decide
  set c : alternatingGroup (Fin 4) := ⟨_, hc⟩ with hcdef
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have ho : orderOf c = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [← orderOf_injective (alternatingGroup (Fin 4)).subtype Subtype.val_injective]
    change orderOf (swap (0 : Fin 4) 1 * swap 1 2) = 3
    exact orderOf_eq_prime (by decide) (by decide)
  have h3 : Nat.card (Subgroup.zpowers c) = 3 := by rw [Nat.card_zpowers, ho]
  have hi : (Subgroup.zpowers c).index = 4 := by
    have := (Subgroup.zpowers c).card_mul_index
    rw [h3, hA] at this; omega
  have hco : IsCoatom (Subgroup.zpowers c) := by
    constructor
    · intro h
      rw [h, Subgroup.card_top, hA] at h3
      omega
    · intro M hM
      have d1 : 3 ∣ Nat.card M := h3 ▸ Subgroup.card_dvd_of_le hM.le
      have d2 : Nat.card M ∣ 12 := hA ▸ Subgroup.card_subgroup_dvd_card M
      have n3 : Nat.card M ≠ 3 := fun h =>
        hM.ne (Subgroup.eq_of_le_of_card_ge hM.le (by rw [h, h3]))
      have le12 := Nat.le_of_dvd (by norm_num) d2
      have pos : 0 < Nat.card M := Nat.card_pos
      have : Nat.card M = 6 ∨ Nat.card M = 12 := by
        generalize Nat.card M = m at d1 d2 n3 le12 pos ⊢
        interval_cases m <;> omega
      rcases this with h6 | h12
      · exfalso
        have hidx : M.index = 2 := by
          have := M.card_mul_index
          rw [h6, hA] at this; omega
        have sub : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ∈ M := by
          intro x hx
          have : x = (x ^ 2) ^ 2 := by
            rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hx, one_mul, pow_one]
          rw [this]
          exact Subgroup.sq_mem_of_index_two hidx _
        have nine : Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} = 9 := by
          rw [Nat.card_eq_fintype_card]; decide
        have le : Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} ≤ Nat.card M :=
          Nat.card_le_card_of_injective (fun x => (⟨x.1, sub x.1 x.2⟩ : M))
            (fun a b h => Subtype.ext (by simpa using h))
        omega
      · exact Subgroup.eq_top_of_card_eq M (h12.trans hA.symm)
  have np : ¬ (Subgroup.zpowers c).index.Prime := by rw [hi]; decide
  refine ⟨⟨c, rfl, h3, hi, hco, np⟩, fun G _ _ h M hM => small_maximal_prime_index G h M hM, ?_⟩
  intro h
  exact np (h _ _ hco)

/-! ### The modular law for joins -/

lemma small_modular (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 8)
    (H K L : Subgroup G) (h : H ≤ L) : H ⊔ K ⊓ L = (H ⊔ K) ⊓ L := by
  rcases no_long_chain hG h with rfl | rfl | rfl
  · rw [bot_sup_eq, bot_sup_eq]
  · rw [sup_eq_left.mpr inf_le_right, inf_eq_right.mpr le_sup_left]
  · rw [inf_top_eq, inf_top_eq]

/-- grp.cosets.false-modular-law-for-joins.witness -/
theorem modular_law_joins_witness :
    (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let r : DihedralGroup 4 := DihedralGroup.r 1;
     let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
     let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (s * r);
     ∃ L : Subgroup (DihedralGroup 4),
      (L : Set (DihedralGroup 4)) = {1, r ^ 2, s, s * r ^ 2} ∧ H ≤ L ∧ K ⊓ L = ⊥ ∧
      H ⊔ K ⊓ L = H ∧ Nat.card H = 2 ∧ H ⊔ K = ⊤ ∧ (H ⊔ K) ⊓ L = L ∧ Nat.card L = 4 ∧
      H ⊔ K ⊓ L ≠ (H ⊔ K) ⊓ L ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = {1, s, s * r, r} ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∩ L = H ∧
      r ^ 2 ∈ H ⊔ K ∧ r ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
      s * r ^ 2 ∈ H ⊔ K ∧
      s * r ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 →
      ∀ H K L : Subgroup G, H ≤ L → H ⊔ K ⊓ L = (H ⊔ K) ⊓ L) ∧
    Nat.card (DihedralGroup 4) = 8 ∧
    ¬ (∀ (G : Type) [Group G] (H K L : Subgroup G), H ≤ L → H ⊔ K ⊓ L = (H ⊔ K) ⊓ L) := by
  have W : (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let r : DihedralGroup 4 := DihedralGroup.r 1;
     let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
     let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (s * r);
     ∃ L : Subgroup (DihedralGroup 4),
      (L : Set (DihedralGroup 4)) = {1, r ^ 2, s, s * r ^ 2} ∧ H ≤ L ∧ K ⊓ L = ⊥ ∧
      H ⊔ K ⊓ L = H ∧ Nat.card H = 2 ∧ H ⊔ K = ⊤ ∧ (H ⊔ K) ⊓ L = L ∧ Nat.card L = 4 ∧
      H ⊔ K ⊓ L ≠ (H ⊔ K) ⊓ L ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = {1, s, s * r, r} ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∩ L = H ∧
      r ^ 2 ∈ H ⊔ K ∧ r ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
      s * r ^ 2 ∈ H ⊔ K ∧
      s * r ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) := by
    intro s r H K
    have hs : s * s = 1 := by decide
    have hk : (s * r) * (s * r) = 1 := by decide
    let L : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
          x = DihedralGroup.sr 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ x y : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2) →
              (y = 1 ∨ y = DihedralGroup.r 2 ∨ y = DihedralGroup.sr 0 ∨ y = DihedralGroup.sr 2) →
              (x * y = 1 ∨ x * y = DihedralGroup.r 2 ∨ x * y = DihedralGroup.sr 0 ∨
                x * y = DihedralGroup.sr 2) := by decide
          intro x y hx hy; exact this x y hx hy
        inv_mem' := by
          have : ∀ x : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2) →
              (x⁻¹ = 1 ∨ x⁻¹ = DihedralGroup.r 2 ∨ x⁻¹ = DihedralGroup.sr 0 ∨
                x⁻¹ = DihedralGroup.sr 2) := by decide
          intro x hx; exact this x hx }
    have e2 : r ^ 2 = DihedralGroup.r 2 := by decide
    have e3 : s * r ^ 2 = DihedralGroup.sr 2 := by decide
    have hL : (L : Set (DihedralGroup 4)) = {1, r ^ 2, s, s * r ^ 2} := by
      rw [e3, e2]; rfl
    have hH : (H : Set (DihedralGroup 4)) = {1, s} := by
      ext y; simp [H, mem_zpowers_two hs]
    have hK : (K : Set (DihedralGroup 4)) = {1, s * r} := by
      ext y; simp [K, mem_zpowers_two hk]
    have hHL : H ≤ L := by
      rw [Subgroup.zpowers_le]; exact Or.inr (Or.inr (Or.inl rfl))
    have hKL : K ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxK, hxL⟩
      rcases (mem_zpowers_two hk).mp hxK with h | h
      · exact h
      · subst h
        exact absurd (show s * r = 1 ∨ s * r = DihedralGroup.r 2 ∨ s * r = DihedralGroup.sr 0 ∨
          s * r = DihedralGroup.sr 2 from hxL) (by decide)
    have cH : Nat.card H = 2 := by
      change Nat.card (H : Set (DihedralGroup 4)) = 2
      rw [Nat.card_coe_set_eq, hH, Set.ncard_pair (by decide)]
    have htop : H ⊔ K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have sm : s ∈ H ⊔ K := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      have km : s * r ∈ H ⊔ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      have rm : r ∈ H ⊔ K := by
        have := mul_mem sm km
        rwa [← mul_assoc, hs, one_mul] at this
      have gen : ∀ x : DihedralGroup 4, ∃ n : Fin 4,
          x = (DihedralGroup.r 1) ^ n.val ∨ x = DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ n.val := by
        decide
      obtain ⟨n, h | h⟩ := gen x
      · rw [h]; exact pow_mem rm _
      · rw [h]; exact mul_mem sm (pow_mem rm _)
    have cL : Nat.card L = 4 := by
      change Nat.card (L : Set (DihedralGroup 4)) = 4
      have e : (L : Set (DihedralGroup 4)) = (({1, DihedralGroup.r 2, DihedralGroup.sr 0,
          DihedralGroup.sr 2} : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) := by
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]; rfl
      rw [Nat.card_coe_set_eq, e, Set.ncard_coe_finset]
      decide
    have hsup : H ⊔ K ⊓ L = H := by rw [hKL, sup_bot_eq]
    have hinf : (H ⊔ K) ⊓ L = L := by rw [htop, top_inf_eq]
    have hmul : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = {1, s, s * r, r} := by
      have e1 : s * (s * r) = r := by rw [← mul_assoc, hs, one_mul]
      rw [hH, hK]
      ext y
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, e1]
      simp only [eq_comm]
      tauto
    refine ⟨L, hL, hHL, hKL, hsup, cH, htop, hinf, cL, ?_, hmul, ?_,
      htop ▸ Subgroup.mem_top _, ?_, htop ▸ Subgroup.mem_top _, ?_⟩
    · rw [hsup, hinf]
      intro h
      rw [h, cL] at cH
      omega
    · rw [hmul, hL, hH]
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [s, r]
      revert y
      decide
    · rw [hmul]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s, r]
      decide
    · rw [hmul]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s, r]
      decide
  have c8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [DihedralGroup.nat_card]
  refine ⟨W, fun G _ _ h H K L hHL => small_modular G h H K L hHL, c8, ?_⟩
  intro h
  obtain ⟨L, _, hHL, _, _, _, _, _, _, hne, _⟩ := W
  exact hne (h _ _ _ _ hHL)

/-! ### Abelian normal subgroups need not be central -/

/-- grp.cosets.false-normal-abelian-is-central.witness -/
theorem normal_abelian_central_witness :
    (let A := alternatingGroup (Fin 3);
     let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
      (A : Set (Perm (Fin 3))) = {1, c, c⁻¹} ∧ IsCyclic A ∧ (∀ a b : A, a * b = b * a) ∧
      A.Normal ∧ A = (sign : Perm (Fin 3) →* ℤˣ).ker ∧ A.index = 2 ∧
      Subgroup.center (Perm (Fin 3)) = ⊥ ∧ ¬ A ≤ Subgroup.center (Perm (Fin 3)) ∧
      swap 0 1 * c = swap 1 2 ∧ c * swap 0 1 = swap 0 2 ∧ swap 0 1 * c ≠ c * swap 0 1 ∧
      swap 0 1 * c * (swap 0 1)⁻¹ = c⁻¹ ∧
      A ≤ Subgroup.centralizer (A : Set (Perm (Fin 3)))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      ∀ H : Subgroup G, H ≤ Subgroup.center G) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], Nat.card N = 2 →
      N ≤ Subgroup.center G) ∧
    (∀ (G : Type*) [Group G] (A : Subgroup G), (∀ a b : A, a * b = b * a) →
      A ≤ Subgroup.centralizer (A : Set G)) ∧
    ¬ (∀ (G : Type) [Group G] (A : Subgroup G), A.Normal → (∀ a b : A, a * b = b * a) →
      A ≤ Subgroup.center G) := by
  have W : (let A := alternatingGroup (Fin 3);
     let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
      (A : Set (Perm (Fin 3))) = {1, c, c⁻¹} ∧ IsCyclic A ∧ (∀ a b : A, a * b = b * a) ∧
      A.Normal ∧ A = (sign : Perm (Fin 3) →* ℤˣ).ker ∧ A.index = 2 ∧
      Subgroup.center (Perm (Fin 3)) = ⊥ ∧ ¬ A ≤ Subgroup.center (Perm (Fin 3)) ∧
      swap 0 1 * c = swap 1 2 ∧ c * swap 0 1 = swap 0 2 ∧ swap 0 1 * c ≠ c * swap 0 1 ∧
      swap 0 1 * c * (swap 0 1)⁻¹ = c⁻¹ ∧
      A ≤ Subgroup.centralizer (A : Set (Perm (Fin 3)))) := by
    intro A c
    have hset : (A : Set (Perm (Fin 3))) = {1, c, c⁻¹} := by
      ext x
      simp only [A, SetLike.mem_coe, mem_alternatingGroup, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      revert x
      decide
    have h3 : Nat.card A = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have cyc : IsCyclic A := isCyclic_of_prime_card h3
    have comm : ∀ a b : A, a * b = b * a := (IsCyclic.commGroup (α := A)).mul_comm
    have idx : A.index = 2 := alternatingGroup.index_eq_two
    have hne : swap (0 : Fin 3) 1 * c ≠ c * swap 0 1 := by decide
    have hc : c ∈ A := by
      rw [← SetLike.mem_coe, hset]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hZ : Subgroup.center (Perm (Fin 3)) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_center_iff] at hz
      have : ∀ z : Perm (Fin 3), swap 0 1 * z = z * swap 0 1 → swap 1 2 * z = z * swap 1 2 →
          z = 1 := by decide
      exact this z (hz _) (hz _)
    refine ⟨hset, cyc, comm, inferInstance, alternatingGroup_eq_sign_ker, idx, hZ, ?_,
      by decide, by decide, hne, by decide, ?_⟩
    · intro h
      exact hne (Subgroup.mem_center_iff.mp (h hc) _)
    · intro a ha
      rw [Subgroup.mem_centralizer_iff]
      intro b hb
      exact congrArg Subtype.val (comm ⟨b, hb⟩ ⟨a, ha⟩)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro G _ _ h H x _
    rw [Subgroup.mem_center_iff]
    intro g
    exact comm_of_card_le_five G (by omega) g x
  · intro G _ N _ h n hn
    rw [Subgroup.mem_center_iff]
    intro g
    by_cases h1 : n = 1
    · rw [h1, mul_one, one_mul]
    obtain ⟨y, _, hu⟩ := (Nat.card_eq_two_iff' (1 : N)).mp h
    have a : (⟨n, hn⟩ : N) = y := hu _ (fun h => h1 (congrArg Subtype.val h))
    have b : (⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n hn g⟩ : N) = y :=
      hu _ (fun h => h1 (conj_eq_one_iff.mp (congrArg Subtype.val h)))
    have : g * n * g⁻¹ = n := congrArg Subtype.val (b.trans a.symm)
    exact mul_inv_eq_iff_eq_mul.mp this
  · intro G _ A h a ha
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    exact congrArg Subtype.val (h ⟨b, hb⟩ ⟨a, ha⟩)
  · intro h
    obtain ⟨_, _, comm, hn, _, _, _, hnot, _⟩ := W
    exact hnot (h _ _ hn comm)

/-! ### The normal closure is not the union of the conjugates -/

/-- grp.cosets.false-normal-closure-is-union-of-conjugates.witness -/
theorem normal_closure_union_witness :
    (let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
     let U : Set (Perm (Fin 3)) := ⋃ g : Perm (Fin 3), (H.map (MulAut.conj g).toMonoidHom : Set _);
      U = {1, swap 0 1, swap 0 2, swap 1 2} ∧
      swap 0 1 * swap 1 2 ∉ U ∧ orderOf (swap (0 : Fin 3) 1 * swap 1 2) = 3 ∧
      (¬ ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) ∧
      Subgroup.closure U = ⊤ ∧ Subgroup.normalClosure (H : Set (Perm (Fin 3))) = ⊤ ∧
      (Subgroup.normalClosure (H : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) ≠ U) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G),
      (Subgroup.normalClosure (H : Set G) : Set G)
        = ⋃ g : G, (H.map (MulAut.conj g).toMonoidHom : Set G)) := by
  have W : (let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
     let U : Set (Perm (Fin 3)) := ⋃ g : Perm (Fin 3), (H.map (MulAut.conj g).toMonoidHom : Set _);
      U = {1, swap 0 1, swap 0 2, swap 1 2} ∧
      swap 0 1 * swap 1 2 ∉ U ∧ orderOf (swap (0 : Fin 3) 1 * swap 1 2) = 3 ∧
      (¬ ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) ∧
      Subgroup.closure U = ⊤ ∧ Subgroup.normalClosure (H : Set (Perm (Fin 3))) = ⊤ ∧
      (Subgroup.normalClosure (H : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) ≠ U) := by
    intro H U
    have hs : (swap (0 : Fin 3) 1) * swap 0 1 = 1 := by decide
    have hU : U = {1, swap 0 1, swap 0 2, swap 1 2} := by
      ext x
      have : x ∈ U ↔ ∃ g : Perm (Fin 3), x = 1 ∨ x = g * swap 0 1 * g⁻¹ := by
        simp only [U, H, Set.mem_iUnion, SetLike.mem_coe, MonoidHom.map_zpowers]
        refine exists_congr fun g => ?_
        rw [mem_zpowers_two]
        · rfl
        · rw [← map_mul, hs, map_one]
      rw [this]
      clear this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x
      decide
    have hnot : swap (0 : Fin 3) 1 * swap 1 2 ∉ U := by
      rw [hU]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    have m1 : swap (0 : Fin 3) 1 ∈ U := by rw [hU]; simp
    have m2 : swap (1 : Fin 3) 2 ∈ U := by rw [hU]; simp
    have ho : orderOf (swap (0 : Fin 3) 1 * swap 1 2) = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)
    have hcl : Subgroup.closure U = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have a := Subgroup.subset_closure m1
      have b := Subgroup.subset_closure m2
      have gen : ∀ x : Perm (Fin 3), x = 1 ∨ x = swap 0 1 ∨ x = swap 1 2 ∨
          x = swap 0 1 * swap 1 2 ∨ x = swap 1 2 * swap 0 1 ∨
          x = swap 0 1 * swap 1 2 * swap 0 1 := by decide
      rcases gen x with h | h | h | h | h | h <;> rw [h]
      · exact one_mem _
      · exact a
      · exact b
      · exact mul_mem a b
      · exact mul_mem b a
      · exact mul_mem (mul_mem a b) a
    have hn : Subgroup.normalClosure (H : Set (Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← hcl, Subgroup.closure_le]
      intro x hx
      obtain ⟨g, h, hh, rfl⟩ := Set.mem_iUnion.mp hx
      exact (Subgroup.normalClosure_normal).conj_mem h (Subgroup.subset_normalClosure hh) g
    refine ⟨hU, hnot, ho, fun h => hnot (h _ m1 _ m2), hcl, hn, ?_⟩
    rw [hn]
    intro h
    exact hnot (h ▸ Set.mem_univ _)
  refine ⟨W, fun h => ?_⟩
  obtain ⟨_, _, _, _, _, _, hne⟩ := W
  exact hne (h _ _)

/-! ### Normal does not mean elementwise commuting -/

/-- grp.cosets.false-normal-means-elementwise-commuting.witness -/
theorem normal_not_commuting_witness :
    (let N := alternatingGroup (Fin 3);
     let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
      N.Normal ∧ (N : Set (Perm (Fin 3))) = {1, c, c⁻¹} ∧
      swap 0 1 * c = swap 1 2 ∧ c * swap 0 1 = swap 0 2 ∧ swap 0 1 * c ≠ c * swap 0 1 ∧
      swap 0 1 * c = c⁻¹ * swap 0 1 ∧ swap 0 1 * c * (swap 0 1)⁻¹ = c⁻¹) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], ∀ g : G, ∀ n ∈ N,
      g * n * g⁻¹ ∈ N ∧ g * n = (g * n * g⁻¹) * g) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), N ≤ Subgroup.center G →
      ∀ g : G, ∀ n ∈ N, g * n = n * g) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G), N.Normal → ∀ g : G, ∀ n ∈ N, g * n = n * g) := by
  have hset : (alternatingGroup (Fin 3) : Set (Perm (Fin 3)))
      = {1, swap 0 1 * swap 1 2, (swap 0 1 * swap 1 2)⁻¹} := by
    ext x
    simp only [SetLike.mem_coe, mem_alternatingGroup, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  refine ⟨⟨inferInstance, hset, by decide, by decide, by decide, by decide, by decide⟩,
    ?_, ?_, ?_⟩
  · intro G _ N _ g n hn
    exact ⟨(inferInstance : N.Normal).conj_mem n hn g, by group⟩
  · intro G _ N h g n hn
    exact Subgroup.mem_center_iff.mp (h hn) g
  · intro h
    have hc : swap (0 : Fin 3) 1 * swap 1 2 ∈ alternatingGroup (Fin 3) := by
      rw [← SetLike.mem_coe, hset]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    exact absurd (h _ _ inferInstance (swap 0 1) _ hc) (by decide)

/-! ### A normal product with no normal factor -/

lemma small_product_factor (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 8)
    (H K P : Subgroup G) (hP : (P : Set G) = (H : Set G) * (K : Set G)) [P.Normal] :
    H.Normal ∨ K.Normal := by
  by_cases hcomm : ∀ a b : G, a * b = b * a
  · left
    exact ⟨fun n hn g => by rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
  have h6 : Nat.card G = 6 := by
    have h0 : 0 < Nat.card G := Nat.card_pos
    have h5 : ¬ Nat.card G ≤ 5 := fun h => hcomm (comm_of_card_le_five G h)
    have h7 : Nat.card G ≠ 7 := by
      intro h
      haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      haveI := isCyclic_of_prime_card h
      exact hcomm (IsCyclic.commGroup (α := G)).mul_comm
    omega
  have nn : ∀ J : Subgroup G, ¬ J.Normal → Nat.card J = 2 := by
    intro J hJ
    have hm := J.card_mul_index
    have d : Nat.card J ∣ 6 := h6 ▸ Subgroup.card_subgroup_dvd_card J
    have le := Nat.le_of_dvd (by norm_num) d
    have pos : 0 < Nat.card J := Nat.card_pos
    have : Nat.card J = 1 ∨ Nat.card J = 2 ∨ Nat.card J = 3 ∨ Nat.card J = 6 := by
      have : Nat.card J ≠ 4 := fun h => by rw [h] at d; norm_num at d
      have : Nat.card J ≠ 5 := fun h => by rw [h] at d; norm_num at d
      omega
    rcases this with h | h | h | h
    · exact absurd (Subgroup.card_eq_one.mp h ▸ inferInstance : J.Normal) hJ
    · exact h
    · have : J.index = 2 := by rw [h, h6] at hm; omega
      exact absurd (Subgroup.normal_of_index_eq_two this) hJ
    · have : J = ⊤ := Subgroup.eq_top_of_card_eq J (h.trans h6.symm)
      exact absurd (this ▸ inferInstance : J.Normal) hJ
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hH, hK⟩ := hc
  have cH := nn H hH
  have cK := nn K hK
  have hHP : H ≤ P := fun x hx => by
    rw [← SetLike.mem_coe, hP]; exact ⟨x, hx, 1, one_mem _, mul_one _⟩
  have hKP : K ≤ P := fun x hx => by
    rw [← SetLike.mem_coe, hP]; exact ⟨1, one_mem _, x, hx, one_mul _⟩
  by_cases hHK : H = K
  · have : P = H := by
      apply SetLike.coe_injective
      rw [hP, ← hHK, coe_mul_coe]
    exact hH (this ▸ inferInstance)
  -- distinct subgroups of order 2 generate a subgroup of order 4
  obtain ⟨a, ha1, hau⟩ := (Nat.card_eq_two_iff' (1 : H)).mp cH
  obtain ⟨b, hb1, hbu⟩ := (Nat.card_eq_two_iff' (1 : K)).mp cK
  have memH : ∀ x ∈ H, x = 1 ∨ x = (a : G) := by
    intro x hx
    by_cases h : x = 1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (hau ⟨x, hx⟩ (fun e => h (congrArg Subtype.val e))))
  have memK : ∀ x ∈ K, x = 1 ∨ x = (b : G) := by
    intro x hx
    by_cases h : x = 1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (hbu ⟨x, hx⟩ (fun e => h (congrArg Subtype.val e))))
  have a1 : (a : G) ≠ 1 := fun h => ha1 (Subtype.ext h)
  have b1 : (b : G) ≠ 1 := fun h => hb1 (Subtype.ext h)
  have hab : (a : G) ≠ b := by
    intro h
    apply hHK
    apply le_antisymm
    · intro x hx
      rcases memH x hx with rfl | rfl
      · exact one_mem _
      · rw [h]; exact b.2
    · intro x hx
      rcases memK x hx with rfl | rfl
      · exact one_mem _
      · rw [← h]; exact a.2
  have disj : Disjoint H K := by
    rw [Subgroup.disjoint_def]
    intro x hx hx'
    rcases memH x hx with h | h
    · exact h
    rcases memK x hx' with h' | h'
    · exact h'
    exact absurd (h.symm.trans h') hab
  have cP : Nat.card P = 4 := by
    let f : H × K → P := fun p => ⟨p.1.1 * p.2.1, by
      rw [← SetLike.mem_coe, hP]; exact Set.mul_mem_mul p.1.2 p.2.2⟩
    have bij : Function.Bijective f := by
      constructor
      · intro p q h
        exact Subgroup.mul_injective_of_disjoint disj (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        rw [← SetLike.mem_coe, hP] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, cH, cK]
  have d := Subgroup.card_subgroup_dvd_card P
  rw [cP, h6] at d
  norm_num at d

/-- grp.cosets.false-normal-product-has-normal-factor.witness -/
theorem normal_product_factor_witness :
    (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let r : DihedralGroup 4 := DihedralGroup.r 1;
     let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
     let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (r ^ 2 * s);
      s * (r ^ 2 * s) = r ^ 2 ∧
      (∃ V : Subgroup (DihedralGroup 4),
        (V : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
        (V : Set (DihedralGroup 4)) = {1, s, r ^ 2 * s, r ^ 2} ∧ V.Normal) ∧
      r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∉ H ∧ r * (r ^ 2 * s) * r⁻¹ = s ∧ s ∉ K ∧
      ¬ H.Normal ∧ ¬ K.Normal) ∧
    (∃ D S : Subgroup (Perm (Fin 4)),
      D = Subgroup.closure {finRotate 4, swap 0 2} ∧
      (∀ x, x ∈ S ↔ x 3 = 3) ∧ Nat.card D = 8 ∧ Nat.card S = 6 ∧
      (D : Set (Perm (Fin 4))) * (S : Set (Perm (Fin 4))) = Set.univ ∧ ¬ D.Normal ∧ ¬ S.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ H K P : Subgroup G,
      (P : Set G) = (H : Set G) * (K : Set G) → P.Normal → H.Normal ∨ K.Normal) ∧
    ¬ (∀ (G : Type) [Group G] (H K P : Subgroup G),
      (P : Set G) = (H : Set G) * (K : Set G) → P.Normal → H.Normal ∨ K.Normal) := by
  have W : (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let r : DihedralGroup 4 := DihedralGroup.r 1;
     let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
     let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (r ^ 2 * s);
      s * (r ^ 2 * s) = r ^ 2 ∧
      (∃ V : Subgroup (DihedralGroup 4),
        (V : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
        (V : Set (DihedralGroup 4)) = {1, s, r ^ 2 * s, r ^ 2} ∧ V.Normal) ∧
      r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∉ H ∧ r * (r ^ 2 * s) * r⁻¹ = s ∧ s ∉ K ∧
      ¬ H.Normal ∧ ¬ K.Normal) := by
    intro s r H K
    have hs : s * s = 1 := by decide
    have hk : (r ^ 2 * s) * (r ^ 2 * s) = 1 := by decide
    have hH : (H : Set (DihedralGroup 4)) = {1, s} := by
      ext y; simp [H, mem_zpowers_two hs]
    have hK : (K : Set (DihedralGroup 4)) = {1, r ^ 2 * s} := by
      ext y; simp [K, mem_zpowers_two hk]
    have e1 : s * (r ^ 2 * s) = r ^ 2 := by decide
    have n1 : r ^ 2 * s ∉ H := by rw [mem_zpowers_two hs]; decide
    have n2 : s ∉ K := by rw [mem_zpowers_two hk]; decide
    let V : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨
          x = DihedralGroup.r 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ x y : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨ x = DihedralGroup.r 2) →
              (y = 1 ∨ y = DihedralGroup.sr 0 ∨ y = DihedralGroup.sr 2 ∨ y = DihedralGroup.r 2) →
              (x * y = 1 ∨ x * y = DihedralGroup.sr 0 ∨ x * y = DihedralGroup.sr 2 ∨
                x * y = DihedralGroup.r 2) := by decide
          intro x y hx hy; exact this x y hx hy
        inv_mem' := by
          have : ∀ x : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨ x = DihedralGroup.r 2) →
              (x⁻¹ = 1 ∨ x⁻¹ = DihedralGroup.sr 0 ∨ x⁻¹ = DihedralGroup.sr 2 ∨
                x⁻¹ = DihedralGroup.r 2) := by decide
          intro x hx; exact this x hx }
    have e2 : r ^ 2 = DihedralGroup.r 2 := by decide
    have e3 : r ^ 2 * s = DihedralGroup.sr 2 := by decide
    have hV : (V : Set (DihedralGroup 4)) = {1, s, r ^ 2 * s, r ^ 2} := by
      rw [e3, e2]; rfl
    have hVm : (V : Set (DihedralGroup 4))
        = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) := by
      rw [hV, hH, hK]
      ext y
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, e1]
      simp only [eq_comm]
      tauto
    have vn : V.Normal := by
      refine ⟨?_⟩
      have : ∀ x g : DihedralGroup 4,
          (x = 1 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨ x = DihedralGroup.r 2) →
          (g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = DihedralGroup.sr 0 ∨
            g * x * g⁻¹ = DihedralGroup.sr 2 ∨ g * x * g⁻¹ = DihedralGroup.r 2) := by decide
      intro x hx g; exact this x g hx
    have c1 : r * s * r⁻¹ = r ^ 2 * s := by decide
    have c2 : r * (r ^ 2 * s) * r⁻¹ = s := by decide
    refine ⟨e1, ⟨V, hVm, hV, vn⟩, c1, n1, c2, n2,
      not_normal_of r s (Subgroup.mem_zpowers _) (by rw [c1]; exact n1),
      not_normal_of r _ (Subgroup.mem_zpowers _) (by rw [c2]; exact n2)⟩
  have W4 : (∃ D S : Subgroup (Perm (Fin 4)),
      D = Subgroup.closure {finRotate 4, swap 0 2} ∧
      (∀ x, x ∈ S ↔ x 3 = 3) ∧ Nat.card D = 8 ∧ Nat.card S = 6 ∧
      (D : Set (Perm (Fin 4))) * (S : Set (Perm (Fin 4))) = Set.univ ∧ ¬ D.Normal ∧ ¬ S.Normal) := by
    obtain ⟨g, hg⟩ : ∃ g : Perm (Fin 4), g = finRotate 4 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : Perm (Fin 4), t = swap 0 2 := ⟨_, rfl⟩
    let p : Perm (Fin 4) → Prop := fun x => ∃ i : Fin 4, x = g ^ i.val ∨ x = g ^ i.val * t
    let D : Subgroup (Perm (Fin 4)) :=
      { carrier := {x | p x}
        one_mem' := ⟨0, Or.inl rfl⟩
        mul_mem' := by
          have : ∀ i j : Fin 4, p (g ^ i.val * g ^ j.val) ∧ p (g ^ i.val * (g ^ j.val * t)) ∧
              p (g ^ i.val * t * g ^ j.val) ∧ p (g ^ i.val * t * (g ^ j.val * t)) := by
            simp only [p, hg, ht]; decide
          rintro x y ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
          · exact (this i j).1
          · exact (this i j).2.1
          · exact (this i j).2.2.1
          · exact (this i j).2.2.2
        inv_mem' := by
          have : ∀ i : Fin 4, p (g ^ i.val)⁻¹ ∧ p (g ^ i.val * t)⁻¹ := by
            simp only [p, hg, ht]; decide
          rintro x ⟨i, rfl | rfl⟩
          · exact (this i).1
          · exact (this i).2 }
    have hD : D = Subgroup.closure {g, t} := by
      apply le_antisymm
      · have a : g ∈ Subgroup.closure ({g, t} : Set (Perm (Fin 4))) :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have b : t ∈ Subgroup.closure ({g, t} : Set (Perm (Fin 4))) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        rintro x ⟨i, rfl | rfl⟩
        · exact pow_mem a _
        · exact mul_mem (pow_mem a _) b
      · rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ⟨1, Or.inl (by rw [show (1 : Fin 4).val = 1 from rfl, pow_one])⟩
        · exact ⟨0, Or.inr (by rw [show (0 : Fin 4).val = 0 from rfl, pow_zero, one_mul])⟩
    let S : Subgroup (Perm (Fin 4)) := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)
    have hS : ∀ x, x ∈ S ↔ x 3 = 3 := fun x => Iff.rfl
    have cD : Nat.card D = 8 := by
      change Nat.card {x : Perm (Fin 4) // ∃ i : Fin 4, x = g ^ i.val ∨ x = g ^ i.val * t} = 8
      rw [Nat.card_eq_fintype_card]
      simp only [hg, ht]; decide
    have cS : Nat.card S = 6 := by
      change Nat.card {x : Perm (Fin 4) // x 3 = 3} = 6
      rw [Nat.card_eq_fintype_card]
      decide
    refine ⟨D, S, hg ▸ ht ▸ hD, hS, cD, cS, ?_, ?_, ?_⟩
    · rw [Set.eq_univ_iff_forall]
      intro x
      have : ∀ x : Perm (Fin 4), ∃ i : Fin 4,
          (g ^ i.val)⁻¹ • x 3 = 3 ∨ (g ^ i.val * t)⁻¹ • x 3 = 3 := by
        simp only [hg, ht]; decide
      obtain ⟨i, h | h⟩ := this x
      · refine ⟨g ^ i.val, ⟨i, Or.inl rfl⟩, (g ^ i.val)⁻¹ * x, ?_, by group⟩
        exact h
      · refine ⟨g ^ i.val * t, ⟨i, Or.inr rfl⟩, (g ^ i.val * t)⁻¹ * x, ?_,
          mul_inv_cancel_left _ _⟩
        exact h
    · refine not_normal_of (swap 0 1) g
        ⟨1, Or.inl (by rw [show (1 : Fin 4).val = 1 from rfl, pow_one])⟩ ?_
      show ¬ ∃ i : Fin 4, swap 0 1 * g * (swap 0 1)⁻¹ = g ^ i.val ∨
        swap 0 1 * g * (swap 0 1)⁻¹ = g ^ i.val * t
      simp only [hg, ht]; decide
    · refine not_normal_of (swap 0 3) (swap 0 1) ?_ ?_
      · rw [hS]; decide
      · rw [hS]; decide
  refine ⟨W, W4, fun G _ _ h H K P hP hn => small_product_factor G h H K P hP, ?_⟩
  intro h
  obtain ⟨_, ⟨V, hVm, _, vn⟩, _, _, _, _, nH, nK⟩ := W
  rcases h _ _ _ _ hVm vn with h | h
  · exact nH h
  · exact nK h

/-! ### Normality is not transitive -/

lemma small_normal_trans (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 8)
    (K N : Subgroup G) (hKN : K ≤ N) (hK : (K.subgroupOf N).Normal) [N.Normal] : K.Normal := by
  rcases no_long_chain hG hKN with rfl | rfl | rfl
  · infer_instance
  · infer_instance
  · exact ⟨fun n hn g => hK.conj_mem ⟨n, trivial⟩ hn ⟨g, trivial⟩⟩

lemma order_eight_witness (G : Type*) [Group G] [Finite G] (h8 : Nat.card G = 8)
    (K N : Subgroup G) (hKN : K ≤ N) (hK : (K.subgroupOf N).Normal) [N.Normal]
    (hnot : ¬ K.Normal) : Nonempty (DihedralGroup 4 ≃* G) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have k1 : K ≠ ⊥ := by
    intro h; exact hnot (h ▸ inferInstance)
  have k2 : K ≠ N := by
    intro h; exact hnot (h ▸ inferInstance)
  have k3 : N ≠ ⊤ := by
    intro h; subst h
    exact hnot ⟨fun n hn g => hK.conj_mem ⟨n, trivial⟩ hn ⟨g, trivial⟩⟩
  have cK : Nat.card K = 2 := by
    obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hKN
    obtain ⟨c, hc⟩ := Subgroup.card_subgroup_dvd_card N
    have hH1 : Nat.card K ≠ 1 := fun h => k1 (Subgroup.card_eq_one.mp h)
    have hH0 : 0 < Nat.card K := Nat.card_pos
    have hb1 : b ≠ 1 := by
      intro h; rw [h, mul_one] at hb
      exact k2 (Subgroup.eq_of_le_of_card_ge hKN hb.le)
    have hc1 : c ≠ 1 := by
      intro h; rw [h, mul_one] at hc
      exact k3 (Subgroup.eq_top_of_card_eq N hc.symm)
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hb
      have : 0 < Nat.card N := Nat.card_pos
      omega
    have hc0 : c ≠ 0 := by
      intro h; rw [h, mul_zero] at hc; omega
    rw [h8, hb] at hc
    by_contra h2
    have : 3 * 2 * 2 ≤ Nat.card K * b * c :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  obtain ⟨y, hy1, hyu⟩ := (Nat.card_eq_two_iff' (1 : K)).mp cK
  set x : G := (y : G) with hxdef
  have x1 : x ≠ 1 := fun h => hy1 (Subtype.ext h)
  have memK : ∀ z ∈ K, z = 1 ∨ z = x := by
    intro z hz
    by_cases h : z = 1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (hyu ⟨z, hz⟩ (fun e => h (congrArg Subtype.val e))))
  have xx : x * x = 1 := by
    rcases memK (x * x) (mul_mem y.2 y.2) with h | h
    · exact h
    · exact absurd (mul_left_cancel (h.trans (mul_one x).symm)) x1
  have notcentral : ¬ ∀ g : G, g * x * g⁻¹ = x := by
    intro h
    refine hnot ⟨fun n hn g => ?_⟩
    rcases memK n hn with rfl | rfl
    · simp
    · rw [h]; exact y.2
  have noncomm : ¬ ∀ a b : G, a * b = b * a := by
    intro h
    exact notcentral fun g => by rw [h g x, mul_inv_cancel_right]
  obtain ⟨a, ha⟩ : ∃ a : G, a * a ≠ 1 := by
    by_contra h
    push Not at h
    refine noncomm fun a b => ?_
    have inv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (h z)
    rw [← inv (a * b), mul_inv_rev, inv, inv]
  have oa : orderOf a = 4 := by
    have d : orderOf a ∣ 2 ^ 3 := by
      have := orderOf_dvd_natCard a
      rwa [h8] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    have n8 : orderOf a ≠ 8 := by
      intro h
      haveI := isCyclic_of_orderOf_eq_card a (h.trans h8.symm)
      exact noncomm (IsCyclic.commGroup (α := G)).mul_comm
    have n2 : ¬ orderOf a ∣ 2 := by
      intro h
      exact ha (by rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.mp h)
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd (e ▸ one_dvd 2 : orderOf a ∣ 2) n2
    · exact absurd (e ▸ dvd_rfl : orderOf a ∣ 2) n2
    · exact e
    · exact absurd e n8
  have a4 : a ^ 4 = 1 := oa ▸ pow_orderOf_eq_one a
  set A := Subgroup.zpowers a with hA
  have cA : Nat.card A = 4 := by rw [hA, Nat.card_zpowers, oa]
  have iA : A.index = 2 := by
    have := A.card_mul_index
    rw [cA, h8] at this; omega
  haveI : A.Normal := Subgroup.normal_of_index_eq_two iA
  have pows : ∀ z ∈ A, ∃ n < 4, a ^ n = z := by
    intro z hz
    have : z ∈ (Finset.range (orderOf a)).image (a ^ ·) :=
      (isOfFinOrder_of_finite a).mem_zpowers_iff_mem_range_orderOf.mp hz
    rw [oa] at this
    simpa using this
  have conjA : ∀ g : G, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹ := by
    intro g
    have hm : g * a * g⁻¹ ∈ A :=
      (inferInstance : A.Normal).conj_mem a (Subgroup.mem_zpowers a) g
    obtain ⟨n, hn, e⟩ := pows _ hm
    have o : orderOf (g * a * g⁻¹) = 4 := by
      rw [← oa]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective a
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [← e, pow_zero, orderOf_one] at o; omega
    · left; rw [← e, pow_one]
    · have : (g * a * g⁻¹) ^ 2 = 1 := by
        rw [← e, ← pow_mul]; exact a4
      have := orderOf_dvd_of_pow_eq_one this
      rw [o] at this; omega
    · right
      rw [← e]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact a4)
  have xA : x ∉ A := by
    intro hx
    obtain ⟨n, hn, e⟩ := pows _ hx
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    have x2 : x = a ^ 2 := by
      rcases this with rfl | rfl | rfl | rfl
      · rw [pow_zero] at e; exact absurd e.symm x1
      · rw [pow_one] at e; rw [← e] at xx; exact absurd xx ha
      · exact e.symm
      · have : a ^ 6 = 1 := by
          rw [show 6 = 3 + 3 from rfl, pow_add, e]; exact xx
        rw [show 6 = 4 + 2 from rfl, pow_add, a4, one_mul, pow_two] at this
        exact absurd this ha
    refine notcentral fun g => ?_
    have : g * a ^ 2 * g⁻¹ = (g * a * g⁻¹) ^ 2 := (conj_pow ..).symm
    rw [x2, this]
    rcases conjA g with h | h <;> rw [h]
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact a4)
  have xinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right xx
  have xax : x * a * x = a⁻¹ := by
    rcases conjA x with h | h
    · exfalso
      have cxa : Commute x a := mul_inv_eq_iff_eq_mul.mp h
      refine notcentral fun g => ?_
      rw [mul_inv_eq_iff_eq_mul]
      by_cases hg : g ∈ A
      · obtain ⟨k, rfl⟩ := hg
        exact (cxa.zpow_right k).eq.symm
      · have : x⁻¹ * g ∈ A := by
          rw [Subgroup.mul_mem_iff_of_index_two iA, inv_mem_iff]
          exact iff_of_false xA hg
        obtain ⟨k, hk⟩ := this
        have : g = x * a ^ k := by
          have hk' : a ^ k = x⁻¹ * g := hk
          rw [hk', mul_inv_cancel_left]
        rw [this, mul_assoc, ← (cxa.zpow_right k).eq]
    · rw [xinv] at h; exact h
  let P : ZMod 4 → G := fun i => a ^ i.val
  have Padd : ∀ i j, P (i + j) = P i * P j := by
    intro i j
    have := pow_mod_orderOf a (i.val + j.val)
    rw [oa] at this
    simp only [P, ZMod.val_add]
    rw [this, pow_add]
  have P0 : P 0 = 1 := by simp [P]
  have Pneg : ∀ i, P (-i) = (P i)⁻¹ := by
    intro i
    exact eq_inv_of_mul_eq_one_left (by rw [← Padd, neg_add_cancel, P0])
  have xPx : ∀ i, x * P i * x = (P i)⁻¹ := by
    intro i
    have h1 : x * a ^ i.val * x = (x * a * x) ^ i.val := by
      have := conj_pow (i := i.val) (a := x) (b := a)
      rw [xinv] at this
      exact this.symm
    change x * a ^ i.val * x = (a ^ i.val)⁻¹
    rw [h1, xax, inv_pow]
  have key : ∀ i j, P i * (x * P j) = x * P (j - i) := by
    intro i j
    have : P i * x = x * (P i)⁻¹ := by
      rw [← xPx i, ← mul_assoc, ← mul_assoc, xx, one_mul]
    rw [← mul_assoc, this, mul_assoc, sub_eq_neg_add, Padd, Pneg]
  let f : DihedralGroup 4 → G := fun d =>
    match d with
    | .r i => P i
    | .sr i => x * P i
  have fmul : ∀ u v, f (u * v) = f u * f v := by
    rintro (i | i) (j | j)
    · exact Padd i j
    · exact (key i j).symm
    · show x * P (i + j) = x * P i * P j
      rw [Padd, mul_assoc]
    · show P (j - i) = x * P i * (x * P j)
      rw [mul_assoc, key, ← mul_assoc, xx, one_mul]
  let F : DihedralGroup 4 →* G := MonoidHom.mk' f fmul
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · have h' : a ^ i.val = 1 := h
      have d := orderOf_dvd_of_pow_eq_one h'
      rw [oa] at d
      have lt := ZMod.val_lt i
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt d lt
      rw [(ZMod.val_eq_zero i).mp this]
      rfl
    · have h' : x * a ^ i.val = 1 := h
      refine absurd ?_ xA
      rw [eq_inv_of_mul_eq_one_left h']
      exact inv_mem (Subgroup.npow_mem_zpowers a _)
  have bij : Function.Bijective F := by
    haveI : Fintype G := Fintype.ofFinite G
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨inj, ?_⟩
    rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, h8]
  exact ⟨MulEquiv.ofBijective F bij⟩

/-- grp.cosets.false-normality-transitive.witness -/
theorem normality_transitive_witness :
    (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let r : DihedralGroup 4 := DihedralGroup.r 1;
     let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
     ∃ N : Subgroup (DihedralGroup 4),
      (N : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} ∧ K ≤ N ∧ (∀ a b : N, a * b = b * a) ∧
      (K.subgroupOf N).Normal ∧ N.Normal ∧ r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∉ K ∧
      ¬ K.Normal) ∧
    (let k : Perm (Fin 4) := swap 0 1 * swap 2 3;
     let V : Set (Perm (Fin 4)) := {1, k, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2};
     let K : Subgroup (Perm (Fin 4)) := Subgroup.zpowers k;
     ∃ N : Subgroup (Perm (Fin 4)), (N : Set (Perm (Fin 4))) = V ∧ K ≤ N ∧
      (K.subgroupOf N).Normal ∧ N.Normal ∧ ¬ K.Normal ∧
      N ≤ alternatingGroup (Fin 4) ∧
      (K.subgroupOf (alternatingGroup (Fin 4))) ≤ N.subgroupOf (alternatingGroup (Fin 4)) ∧
      (N.subgroupOf (alternatingGroup (Fin 4))).Normal ∧
      ¬ (K.subgroupOf (alternatingGroup (Fin 4))).Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ K N : Subgroup G, K ≤ N →
      (K.subgroupOf N).Normal → N.Normal → K.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 8 → ∀ K N : Subgroup G, K ≤ N →
      (K.subgroupOf N).Normal → N.Normal → ¬ K.Normal → Nonempty (DihedralGroup 4 ≃* G)) ∧
    ¬ (∀ (G : Type) [Group G] (K N : Subgroup G), K ≤ N → (K.subgroupOf N).Normal →
      N.Normal → K.Normal) := by
  have abnormal : ∀ (G : Type) [Group G] (K N : Subgroup G), (∀ a b : N, a * b = b * a) →
      (K.subgroupOf N).Normal := by
    intro G _ K N h
    exact ⟨fun n hn g => by rw [h g n, mul_inv_cancel_right]; exact hn⟩
  have W : (let s : DihedralGroup 4 := DihedralGroup.sr 0;
     let r : DihedralGroup 4 := DihedralGroup.r 1;
     let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers s;
     ∃ N : Subgroup (DihedralGroup 4),
      (N : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} ∧ K ≤ N ∧ (∀ a b : N, a * b = b * a) ∧
      (K.subgroupOf N).Normal ∧ N.Normal ∧ r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∉ K ∧
      ¬ K.Normal) := by
    intro s r K
    have hs : s * s = 1 := by decide
    let V : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
          x = DihedralGroup.sr 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ x y : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2) →
              (y = 1 ∨ y = DihedralGroup.r 2 ∨ y = DihedralGroup.sr 0 ∨ y = DihedralGroup.sr 2) →
              (x * y = 1 ∨ x * y = DihedralGroup.r 2 ∨ x * y = DihedralGroup.sr 0 ∨
                x * y = DihedralGroup.sr 2) := by decide
          intro x y hx hy; exact this x y hx hy
        inv_mem' := by
          have : ∀ x : DihedralGroup 4,
              (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2) →
              (x⁻¹ = 1 ∨ x⁻¹ = DihedralGroup.r 2 ∨ x⁻¹ = DihedralGroup.sr 0 ∨
                x⁻¹ = DihedralGroup.sr 2) := by decide
          intro x hx; exact this x hx }
    have e2 : r ^ 2 = DihedralGroup.r 2 := by decide
    have e3 : r ^ 2 * s = DihedralGroup.sr 2 := by decide
    have hV : (V : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} := by
      rw [e3, e2]; rfl
    have comm : ∀ a b : V, a * b = b * a := by
      have : ∀ x y : DihedralGroup 4,
          (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2) →
          (y = 1 ∨ y = DihedralGroup.r 2 ∨ y = DihedralGroup.sr 0 ∨ y = DihedralGroup.sr 2) →
          x * y = y * x := by decide
      intro a b; exact Subtype.ext (this a.1 b.1 a.2 b.2)
    have vn : V.Normal := by
      refine ⟨?_⟩
      have : ∀ x g : DihedralGroup 4,
          (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2) →
          (g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = DihedralGroup.r 2 ∨
            g * x * g⁻¹ = DihedralGroup.sr 0 ∨ g * x * g⁻¹ = DihedralGroup.sr 2) := by decide
      intro x hx g; exact this x g hx
    have c1 : r * s * r⁻¹ = r ^ 2 * s := by decide
    have n1 : r ^ 2 * s ∉ K := by rw [mem_zpowers_two hs]; decide
    refine ⟨V, hV, ?_, comm, abnormal _ _ _ comm, vn, c1, n1,
      not_normal_of r s (Subgroup.mem_zpowers _) (by rw [c1]; exact n1)⟩
    rw [Subgroup.zpowers_le]; exact Or.inr (Or.inr (Or.inl rfl))
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro k Vs K
    have hk : k * k = 1 := by decide
    let V : Subgroup (Perm (Fin 4)) :=
      { carrier := {x | x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
          x = swap 0 3 * swap 1 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
              Finset (Perm (Fin 4))),
              ∀ y ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
              Finset (Perm (Fin 4))),
              x * y ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
              Finset (Perm (Fin 4))) := by decide
          intro x y hx hy
          simpa using this x (by simpa using hx) y (by simpa using hy)
        inv_mem' := by
          have : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
              Finset (Perm (Fin 4))),
              x⁻¹ ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
              Finset (Perm (Fin 4))) := by decide
          intro x hx
          simpa using this x (by simpa using hx) }
    have memV : ∀ x, x ∈ V ↔ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
        swap 0 3 * swap 1 2} : Finset (Perm (Fin 4))) := fun x => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rfl
    have comm : ∀ a b : V, a * b = b * a := by
      have : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))),
          ∀ y ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))), x * y = y * x := by decide
      intro a b
      exact Subtype.ext (this _ ((memV _).mp a.2) _ ((memV _).mp b.2))
    have vn : V.Normal := by
      refine ⟨fun x hx g => ?_⟩
      have : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))), ∀ g : Perm (Fin 4),
          g * x * g⁻¹ ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))) := by decide
      exact (memV _).mpr (this x ((memV _).mp hx) g)
    have hKV : K ≤ V := by
      rw [Subgroup.zpowers_le]; exact Or.inr (Or.inl rfl)
    have hVA : V ≤ alternatingGroup (Fin 4) := by
      intro x hx
      have : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Finset (Perm (Fin 4))), sign x = 1 := by decide
      exact this x ((memV _).mp hx)
    have nk : (swap 0 1 * swap 1 2) * k * (swap 0 1 * swap 1 2)⁻¹ ∉ K := by
      rw [mem_zpowers_two hk]; decide
    have hc : (swap (0 : Fin 4) 1 * swap 1 2) ∈ alternatingGroup (Fin 4) := by
      rw [mem_alternatingGroup]; decide
    have hkA : k ∈ alternatingGroup (Fin 4) := hVA (hKV (Subgroup.mem_zpowers _))
    refine ⟨V, rfl, hKV, abnormal _ _ _ comm, vn,
      not_normal_of _ k (Subgroup.mem_zpowers _) nk, hVA, fun x hx => hKV hx,
      vn.subgroupOf _, ?_⟩
    intro h
    exact nk (h.conj_mem ⟨k, hkA⟩ (Subgroup.mem_zpowers _) ⟨_, hc⟩)
  · intro G _ _ h K N hKN hK hN
    exact small_normal_trans G h K N hKN hK
  · intro G _ _ h K N hKN hK hN hnot
    exact order_eight_witness G h K N hKN hK hnot
  · intro h
    obtain ⟨N, _, hKN, _, hK, hN, _, _, hnot⟩ := W
    exact hnot (h _ _ _ hKN hK hN)

/-! ### One-sided containment of a conjugate -/

/-- grp.cosets.false-one-sided-containment.witness -/
theorem one_sided_containment_witness :
    (∃ A : Subgroup (Perm ℚ),
      (∀ f : Perm ℚ, f ∈ A ↔ ∃ α β : ℚ, α ≠ 0 ∧ ∀ q, f q = α * q + β) ∧
      ∃ g ∈ A, (∀ q, g q = 2 * q) ∧
      ∃ H : Subgroup (Perm ℚ), H ≤ A ∧
        (∀ f : Perm ℚ, f ∈ H ↔ ∃ m : ℤ, ∀ q, f q = q + m) ∧
        (∀ f : Perm ℚ, f ∈ H.map (MulAut.conj g).toMonoidHom ↔
          ∃ m : ℤ, ∀ q, f q = q + 2 * m) ∧
        H.map (MulAut.conj g).toMonoidHom < H ∧
        (∀ t : Perm ℚ, (∀ q, t q = q + 1) →
          t ∈ H ∧ (∀ q, (g⁻¹ * t * g) q = q + 1 / 2) ∧ g⁻¹ * t * g ∉ H)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G), (H : Set G).Finite →
      (∀ h ∈ H, g * h * g⁻¹ ∈ H) → H.map (MulAut.conj g).toMonoidHom = H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ g : G, H.map (MulAut.conj g).toMonoidHom ≤ H) ↔
      (∀ g : G, H.map (MulAut.conj g).toMonoidHom = H)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G) (g : G),
      H.map (MulAut.conj g).toMonoidHom ≤ H → H.map (MulAut.conj g).toMonoidHom = H) := by
  have W : (∃ A : Subgroup (Perm ℚ),
      (∀ f : Perm ℚ, f ∈ A ↔ ∃ α β : ℚ, α ≠ 0 ∧ ∀ q, f q = α * q + β) ∧
      ∃ g ∈ A, (∀ q, g q = 2 * q) ∧
      ∃ H : Subgroup (Perm ℚ), H ≤ A ∧
        (∀ f : Perm ℚ, f ∈ H ↔ ∃ m : ℤ, ∀ q, f q = q + m) ∧
        (∀ f : Perm ℚ, f ∈ H.map (MulAut.conj g).toMonoidHom ↔
          ∃ m : ℤ, ∀ q, f q = q + 2 * m) ∧
        H.map (MulAut.conj g).toMonoidHom < H ∧
        (∀ t : Perm ℚ, (∀ q, t q = q + 1) →
          t ∈ H ∧ (∀ q, (g⁻¹ * t * g) q = q + 1 / 2) ∧ g⁻¹ * t * g ∉ H)) := by
    let A : Subgroup (Perm ℚ) :=
      { carrier := {f | ∃ α β : ℚ, α ≠ 0 ∧ ∀ q, f q = α * q + β}
        one_mem' := ⟨1, 0, one_ne_zero, fun q => by simp⟩
        mul_mem' := by
          rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
          refine ⟨a * c, a * d + b, mul_ne_zero ha hc, fun q => ?_⟩
          rw [Perm.mul_apply, hg, hf]; ring
        inv_mem' := by
          rintro f ⟨a, b, ha, hf⟩
          refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun q => ?_⟩
          rw [Perm.inv_eq_iff_eq, hf]; field_simp; ring }
    let H : Subgroup (Perm ℚ) :=
      { carrier := {f | ∃ m : ℤ, ∀ q, f q = q + m}
        one_mem' := ⟨0, fun q => by simp⟩
        mul_mem' := by
          rintro f g ⟨a, hf⟩ ⟨b, hg⟩
          refine ⟨b + a, fun q => ?_⟩
          rw [Perm.mul_apply, hg, hf]; push_cast; ring
        inv_mem' := by
          rintro f ⟨a, hf⟩
          refine ⟨-a, fun q => ?_⟩
          rw [Perm.inv_eq_iff_eq, hf]; push_cast; ring }
    let g : Perm ℚ := Equiv.mulLeft₀ 2 (by norm_num)
    have hg : ∀ q, g q = 2 * q := fun q => rfl
    have hgi : ∀ q, g⁻¹ q = q / 2 := fun q => by
      rw [Perm.inv_eq_iff_eq, hg]; ring
    have gA : g ∈ A := ⟨2, 0, by norm_num, fun q => by rw [hg, add_zero]⟩
    have hmap : ∀ f : Perm ℚ, f ∈ H.map (MulAut.conj g).toMonoidHom ↔
        ∃ m : ℤ, ∀ q, f q = q + 2 * m := by
      intro f
      constructor
      · rintro ⟨h, ⟨m, hm⟩, rfl⟩
        refine ⟨m, fun q => ?_⟩
        change g (h (g⁻¹ q)) = _
        rw [hgi, hm, hg]; ring
      · rintro ⟨m, hm⟩
        refine ⟨Equiv.addRight (m : ℚ), ⟨m, fun q => rfl⟩, ?_⟩
        apply Equiv.ext
        intro q
        change g (g⁻¹ q + (m : ℚ)) = f q
        rw [hgi, hg, hm]; ring
    have key : ∀ t : Perm ℚ, (∀ q, t q = q + 1) →
        t ∈ H ∧ (∀ q, (g⁻¹ * t * g) q = q + 1 / 2) ∧ g⁻¹ * t * g ∉ H := by
      intro t ht
      have h2 : ∀ q, (g⁻¹ * t * g) q = q + 1 / 2 := by
        intro q
        rw [Perm.mul_apply, Perm.mul_apply, hgi, ht, hg]; ring
      refine ⟨⟨1, fun q => by rw [ht]; simp⟩, h2, ?_⟩
      rintro ⟨m, hm⟩
      have := (h2 0).symm.trans (hm 0)
      have : (2 : ℚ) * m = 1 := by linarith
      have : (2 : ℤ) * m = 1 := by exact_mod_cast this
      omega
    refine ⟨A, fun f => Iff.rfl, g, gA, hg, H, ?_, fun f => Iff.rfl, hmap, ?_, key⟩
    · rintro f ⟨m, hm⟩
      exact ⟨1, m, one_ne_zero, fun q => by rw [hm, one_mul]⟩
    · refine lt_of_le_of_ne ?_ ?_
      · intro f hf
        obtain ⟨m, hm⟩ := (hmap f).mp hf
        exact ⟨2 * m, fun q => by rw [hm]; push_cast; ring⟩
      · intro e
        have h1 : Equiv.addRight (1 : ℚ) ∈ H := (key _ (fun q => rfl)).1
        rw [← e, hmap] at h1
        obtain ⟨m, hm⟩ := h1
        have h0 : (0 : ℚ) + 1 = 0 + 2 * m := hm 0
        have : (2 : ℚ) * m = 1 := by linarith
        have : (2 : ℤ) * m = 1 := by exact_mod_cast this
        omega
  refine ⟨W, ?_, ?_, ?_⟩
  · intro G _ H g hf h
    have le : H.map (MulAut.conj g).toMonoidHom ≤ H := by
      rintro x ⟨y, hy, rfl⟩; exact h y hy
    haveI : Finite H := hf.to_subtype
    refine Subgroup.eq_of_le_of_card_ge le (le_of_eq ?_)
    exact Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv
  · intro G _ H
    constructor
    · intro h g
      refine le_antisymm (h g) fun x hx => ?_
      have : g⁻¹ * x * g ∈ H := by
        have := h g⁻¹ (show MulAut.conj g⁻¹ x ∈ H.map (MulAut.conj g⁻¹).toMonoidHom from
          ⟨x, hx, rfl⟩)
        simpa using this
      refine ⟨_, this, ?_⟩
      change g * (g⁻¹ * x * g) * g⁻¹ = x
      group
    · intro h g
      exact (h g).le
  · intro h
    obtain ⟨_, _, g, _, _, H, _, _, _, lt, _⟩ := W
    exact lt.ne (h _ H g lt.le)

/-! ### One-sided normaliser -/

/-- grp.cosets.false-one-sided-normaliser.witness -/
theorem one_sided_normaliser_witness :
    (let g : Perm ℤ := Equiv.addRight 1;
     let H := fixingSubgroup (Perm ℤ) {n : ℤ | n < 0};
      (∀ f : Perm ℤ, f ∈ H ↔ ∀ n < 0, f n = n) ∧
      (∀ f : Perm ℤ, f ∈ H.map (MulAut.conj g).toMonoidHom ↔ ∀ n ≤ 0, f n = n) ∧
      H.map (MulAut.conj g).toMonoidHom < H ∧
      swap (0 : ℤ) 1 ∈ H ∧ swap (0 : ℤ) 1 0 ≠ 0 ∧
      swap (0 : ℤ) 1 ∉ H.map (MulAut.conj g).toMonoidHom ∧
      (∀ h ∈ H, g * h * g⁻¹ ∈ H) ∧ g ∉ Subgroup.normalizer (H : Set (Perm ℤ))) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G),
      {g : G | ∀ h ∈ H, g * h * g⁻¹ ∈ H} = (Subgroup.normalizer (H : Set G) : Set G)) := by
  have W : (let g : Perm ℤ := Equiv.addRight 1;
     let H := fixingSubgroup (Perm ℤ) {n : ℤ | n < 0};
      (∀ f : Perm ℤ, f ∈ H ↔ ∀ n < 0, f n = n) ∧
      (∀ f : Perm ℤ, f ∈ H.map (MulAut.conj g).toMonoidHom ↔ ∀ n ≤ 0, f n = n) ∧
      H.map (MulAut.conj g).toMonoidHom < H ∧
      swap (0 : ℤ) 1 ∈ H ∧ swap (0 : ℤ) 1 0 ≠ 0 ∧
      swap (0 : ℤ) 1 ∉ H.map (MulAut.conj g).toMonoidHom ∧
      (∀ h ∈ H, g * h * g⁻¹ ∈ H) ∧ g ∉ Subgroup.normalizer (H : Set (Perm ℤ))) := by
    intro g H
    have hH : ∀ f : Perm ℤ, f ∈ H ↔ ∀ n < 0, f n = n := by
      intro f
      rw [mem_fixingSubgroup_iff]
      exact Iff.rfl
    have hg : ∀ n, g n = n + 1 := fun n => rfl
    have hgi : ∀ n, g⁻¹ n = n - 1 := fun n => by
      rw [Perm.inv_eq_iff_eq, hg]; ring
    have hmap : ∀ f : Perm ℤ, f ∈ H.map (MulAut.conj g).toMonoidHom ↔ ∀ n ≤ 0, f n = n := by
      intro f
      constructor
      · rintro ⟨h, hh, rfl⟩ n hn
        change g (h (g⁻¹ n)) = n
        rw [hgi, (hH h).mp hh _ (by omega), hg]; ring
      · intro hf
        refine ⟨g⁻¹ * f * g, ?_, ?_⟩
        · apply (hH _).mpr
          intro n hn
          rw [Perm.mul_apply, Perm.mul_apply, hg, hf _ (by omega), hgi]; ring
        · change g * (g⁻¹ * f * g) * g⁻¹ = f
          group
    have le : H.map (MulAut.conj g).toMonoidHom ≤ H := by
      intro f hf
      exact (hH f).mpr fun n hn => (hmap f).mp hf n hn.le
    have mem : swap (0 : ℤ) 1 ∈ H :=
      (hH _).mpr fun n hn => swap_apply_of_ne_of_ne (by omega) (by omega)
    have mv : swap (0 : ℤ) 1 0 ≠ 0 := by rw [swap_apply_left]; decide
    have nm : swap (0 : ℤ) 1 ∉ H.map (MulAut.conj g).toMonoidHom := fun h =>
      mv ((hmap _).mp h 0 le_rfl)
    have inc : ∀ h ∈ H, g * h * g⁻¹ ∈ H := fun h hh => le ⟨h, hh, rfl⟩
    refine ⟨hH, hmap, lt_of_le_of_ne le (fun e => nm (by rw [e]; exact mem)), mem, mv, nm, inc, ?_⟩
    intro hn
    rw [Subgroup.mem_normalizer_iff] at hn
    have h2 := (hn (g⁻¹ * swap 0 1 * g))
    have e : g * (g⁻¹ * swap 0 1 * g) * g⁻¹ = swap 0 1 := by group
    rw [e] at h2
    have h3 : g⁻¹ * swap 0 1 * g ∈ H := h2.mpr mem
    exact nm ⟨_, h3, e⟩
  refine ⟨W, fun h => ?_⟩
  obtain ⟨_, _, _, _, _, _, inc, nn⟩ := W
  have := h _ (fixingSubgroup (Perm ℤ) {n : ℤ | n < 0})
  exact nn (by rw [← SetLike.mem_coe, ← this]; exact inc)

/-! ### Lifting orders -/

/-- grp.cosets.false-order-lifting-without-coprime.witness -/
theorem order_lifting_witness :
    (let N : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples 2;
     let q : ZMod 4 ⧸ N := ((1 : ZMod 4) : ZMod 4 ⧸ N);
      (N : Set (ZMod 4)) = {0, 2} ∧ Nat.card N = 2 ∧ q ≠ 0 ∧
      {x : ZMod 4 | (x : ZMod 4 ⧸ N) = q} = {1, 3} ∧ addOrderOf q = 2 ∧
      addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (3 : ZMod 4) = 4 ∧
      (∀ x : ZMod 4, (x : ZMod 4 ⧸ N) = q → addOrderOf x ≠ addOrderOf q)) ∧
    ¬ (∀ (G : Type) [AddGroup G] (N : AddSubgroup G) [N.Normal] (q : G ⧸ N),
      IsOfFinAddOrder q → ∃ x : G, (x : G ⧸ N) = q ∧ addOrderOf x = addOrderOf q) := by
  have W : (let N : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples 2;
     let q : ZMod 4 ⧸ N := ((1 : ZMod 4) : ZMod 4 ⧸ N);
      (N : Set (ZMod 4)) = {0, 2} ∧ Nat.card N = 2 ∧ q ≠ 0 ∧
      {x : ZMod 4 | (x : ZMod 4 ⧸ N) = q} = {1, 3} ∧ addOrderOf q = 2 ∧
      addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (3 : ZMod 4) = 4 ∧
      (∀ x : ZMod 4, (x : ZMod 4 ⧸ N) = q → addOrderOf x ≠ addOrderOf q)) := by
    intro N q
    have hN : (N : Set (ZMod 4)) = {0, 2} := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have h4 : (4 : ZMod 4) = 0 := by decide
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left
          show (2 * m) • (2 : ZMod 4) = 0
          rw [zsmul_eq_mul]; push_cast
          linear_combination (m : ZMod 4) * h4
        · right
          show (2 * m + 1) • (2 : ZMod 4) = 2
          rw [zsmul_eq_mul]; push_cast
          linear_combination (m : ZMod 4) * h4
      · rintro (rfl | rfl)
        · exact zero_mem _
        · exact AddSubgroup.mem_zmultiples _
    have mem : ∀ z, z ∈ N ↔ z = 0 ∨ z = 2 := fun z => by
      rw [← SetLike.mem_coe, hN]; rfl
    have cN : Nat.card N = 2 := by
      change Nat.card (N : Set (ZMod 4)) = 2
      rw [Nat.card_coe_set_eq, hN, Set.ncard_pair (by decide)]
    have q0 : q ≠ 0 := by
      rw [Ne, QuotientAddGroup.eq_zero_iff, mem]; decide
    have coset : {x : ZMod 4 | (x : ZMod 4 ⧸ N) = q} = {1, 3} := by
      ext x
      simp only [q, Set.mem_setOf_eq, QuotientAddGroup.eq, mem, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      revert x
      decide
    have oq : addOrderOf q = 2 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine addOrderOf_eq_prime ?_ q0
      change 2 • (((1 : ZMod 4)) : ZMod 4 ⧸ N) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem]; decide
    have o : ∀ x : ZMod 4, 2 • x ≠ 0 → 4 • x = 0 → addOrderOf x = 4 := by
      intro x h1 h2
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact addOrderOf_eq_prime_pow (p := 2) (n := 1) h1 h2
    have o1 := o 1 (by decide) (by decide)
    have o3 := o 3 (by decide) (by decide)
    refine ⟨hN, cN, q0, coset, oq, o1, o3, fun x hx => ?_⟩
    have : x ∈ ({1, 3} : Set (ZMod 4)) := coset ▸ hx
    rcases this with rfl | rfl
    · rw [o1, oq]; decide
    · rw [o3, oq]; decide
  refine ⟨W, fun h => ?_⟩
  obtain ⟨_, _, _, _, oq, _, _, no⟩ := W
  obtain ⟨x, hx, ho⟩ := h _ _ _ (addOrderOf_pos_iff.mp (by rw [oq]; norm_num))
  exact no x hx ho

/-! ### The order of a product -/

/-- grp.cosets.false-order-of-product-divides.witness -/
theorem order_of_product_witness :
    (let h : Perm (Fin 3) := swap 0 1;
     let k : Perm (Fin 3) := swap 0 2;
     let c : Perm (Fin 3) := swap 0 2 * swap 2 1;
      orderOf h = 2 ∧ orderOf k = 2 ∧ h * k = c ∧ orderOf (h * k) = 3 ∧
      ¬ orderOf (h * k) ∣ orderOf h * orderOf k ∧
      (let S : Set (Perm (Fin 3)) :=
          (Subgroup.zpowers h : Set (Perm (Fin 3))) * (Subgroup.zpowers k : Set (Perm (Fin 3)));
        S.ncard = 4 ∧ ¬ ∃ J : Subgroup (Perm (Fin 3)), (J : Set (Perm (Fin 3))) = S) ∧
      Subgroup.closure ({h, k} : Set (Perm (Fin 3))) = ⊤ ∧ Nat.card (Perm (Fin 3)) = 6) ∧
    ¬ (∀ (G : Type) [Group G] (h k : G), IsOfFinOrder h → IsOfFinOrder k →
      orderOf (h * k) ∣ orderOf h * orderOf k) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have o1 : orderOf (swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf (swap (0 : Fin 3) 2) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf (swap (0 : Fin 3) 1 * swap 0 2) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have nd : ¬ orderOf (swap (0 : Fin 3) 1 * swap 0 2)
      ∣ orderOf (swap (0 : Fin 3) 1) * orderOf (swap (0 : Fin 3) 2) := by
    rw [o1, o2, o3]; decide
  have c6 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  refine ⟨?_, fun H => nd (H _ _ _ (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _))⟩
  intro h k c
  have hh : h * h = 1 := by decide
  have kk : k * k = 1 := by decide
  have S4 : ((Subgroup.zpowers h : Set (Perm (Fin 3))) *
      (Subgroup.zpowers k : Set (Perm (Fin 3)))).ncard = 4 := by
    have e : (Subgroup.zpowers h : Set (Perm (Fin 3))) *
        (Subgroup.zpowers k : Set (Perm (Fin 3)))
        = (({1, h, k, h * k} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
      have a : (Subgroup.zpowers h : Set (Perm (Fin 3))) = {1, h} := by
        ext y; simp [mem_zpowers_two hh]
      have b : (Subgroup.zpowers k : Set (Perm (Fin 3))) = {1, k} := by
        ext y; simp [mem_zpowers_two kk]
      rw [a, b]
      ext y
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, Finset.coe_insert, Finset.coe_singleton]
      simp only [eq_comm]
      tauto
    rw [e, Set.ncard_coe_finset]
    decide
  have top : Subgroup.closure ({h, k} : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have a : h ∈ Subgroup.closure ({h, k} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have b : k ∈ Subgroup.closure ({h, k} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have gen : ∀ x : Perm (Fin 3), x = 1 ∨ x = swap 0 1 ∨ x = swap 0 2 ∨
        x = swap 0 1 * swap 0 2 ∨ x = swap 0 2 * swap 0 1 ∨
        x = swap 0 1 * swap 0 2 * swap 0 1 := by decide
    rcases gen x with e | e | e | e | e | e <;> rw [e]
    · exact one_mem _
    · exact a
    · exact b
    · exact mul_mem a b
    · exact mul_mem b a
    · exact mul_mem (mul_mem a b) a
  refine ⟨o1, o2, by decide, o3, nd, ⟨S4, ?_⟩, top, c6⟩
  rintro ⟨J, hJ⟩
  have d := Subgroup.card_subgroup_dvd_card J
  have : Nat.card J = 4 := by
    change Nat.card (J : Set (Perm (Fin 3))) = 4
    rw [Nat.card_coe_set_eq, hJ, S4]
  rw [this, c6] at d
  norm_num at d

end Arche.Lessons.Sol.L1.B32
