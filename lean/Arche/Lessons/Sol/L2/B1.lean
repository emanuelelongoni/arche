import Mathlib
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal

/-! Worked solutions of the exercises on quotient groups (lesson 11 on cosets),
problems 15, 16, 17, 18, 19, 20, 22 and 24. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L2.B1

open Subgroup

/-! ### Problem 15 -/

private lemma ker15 (m n : ℕ) :
    ((Int.castAddHom (ZMod m)).prodMap (Int.castAddHom (ZMod n))).ker
      = AddSubgroup.closure {((m : ℤ), (0 : ℤ)), ((0 : ℤ), (n : ℤ))} := by
  apply le_antisymm
  · rintro ⟨a, b⟩ h
    rw [AddMonoidHom.mem_ker, Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    change (a : ZMod m) = 0 at h1
    change (b : ZMod n) = 0 at h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨j, rfl⟩ := h2
    have e : (((m : ℤ) * i, (n : ℤ) * j) : ℤ × ℤ) = i • ((m : ℤ), (0 : ℤ)) + j • ((0 : ℤ), (n : ℤ)) := by
      ext <;> simp [mul_comm]
    rw [e]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
  · rw [AddSubgroup.closure_le]
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [AddMonoidHom.mem_ker, Prod.ext_iff]

private lemma quot15 (m n : ℕ) :
    Nonempty ((ℤ × ℤ) ⧸ AddSubgroup.closure {((m : ℤ), (0 : ℤ)), ((0 : ℤ), (n : ℤ))}
      ≃+ ZMod m × ZMod n) := by
  have surj : Function.Surjective
      ((Int.castAddHom (ZMod m)).prodMap (Int.castAddHom (ZMod n))) := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨(a, b), rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (ker15 m n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ surj)⟩

/-- x.grp.cosets.quotient-group.15.solution -/
theorem sol15 :
    (let H := AddSubgroup.closure {((2 : ℤ), (0 : ℤ)), ((0 : ℤ), (3 : ℤ))}
     Nonempty ((ℤ × ℤ) ⧸ H ≃+ ZMod 6) ∧
      addOrderOf (QuotientAddGroup.mk (1, 1) : (ℤ × ℤ) ⧸ H) = 6 ∧
      AddSubgroup.zmultiples (QuotientAddGroup.mk (1, 1) : (ℤ × ℤ) ⧸ H) = ⊤) ∧
    Nonempty ((ℤ × ℤ) ⧸ AddSubgroup.closure {((2 : ℤ), (0 : ℤ)), ((0 : ℤ), (2 : ℤ))}
      ≃+ ZMod 2 × ZMod 2) := by
  refine ⟨?_, quot15 2 2⟩
  intro H
  obtain ⟨e⟩ := quot15 2 3
  have f : (ℤ × ℤ) ⧸ H ≃+ ZMod 6 :=
    e.trans (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).symm.toAddEquiv
  have hord : addOrderOf (QuotientAddGroup.mk (1, 1) : (ℤ × ℤ) ⧸ H) = 6 := by
    have key : ∀ k : ℕ, k • (QuotientAddGroup.mk (1, 1) : (ℤ × ℤ) ⧸ H) = 0 ↔ 6 ∣ k := by
      intro k
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      have hk : H = ((Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 3))).ker :=
        (ker15 2 3).symm
      rw [hk, AddMonoidHom.mem_ker, Prod.ext_iff]
      have h1 : (((k • ((1 : ℤ), (1 : ℤ))).1 : ℤ) : ZMod 2) = (k : ZMod 2) := by simp
      have h2 : (((k • ((1 : ℤ), (1 : ℤ))).2 : ℤ) : ZMod 3) = (k : ZMod 3) := by simp
      change (((k • ((1 : ℤ), (1 : ℤ))).1 : ℤ) : ZMod 2) = 0 ∧
        (((k • ((1 : ℤ), (1 : ℤ))).2 : ℤ) : ZMod 3) = 0 ↔ _
      rw [h1, h2, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
      omega
    apply Nat.dvd_antisymm
    · exact addOrderOf_dvd_of_nsmul_eq_zero ((key 6).mpr dvd_rfl)
    · exact (key _).mp (addOrderOf_nsmul_eq_zero _)
  refine ⟨⟨f⟩, hord, ?_⟩
  have : Finite ((ℤ × ℤ) ⧸ H) := Finite.of_equiv _ f.symm.toEquiv
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, hord, Nat.card_congr f.toEquiv, Nat.card_zmod]

/-! ### Problem 16 -/

/-- Subgroups of a cyclic subgroup, pulled back to the integers. -/
private lemma int_pull (S : AddSubgroup ℤ) (n : ℕ) (hn : (n : ℤ) ∈ S) :
    ∃ d : ℕ, d ∣ n ∧ ∀ k : ℤ, k ∈ S ↔ (d : ℤ) ∣ k := by
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq S).mp inferInstance
  have mem : ∀ k : ℤ, k ∈ S ↔ (a.natAbs : ℤ) ∣ k := by
    intro k
    rw [← ha, Int.mem_zmultiples_iff, Int.natAbs_dvd]
  exact ⟨a.natAbs, Int.natCast_dvd_natCast.mp ((mem _).mp hn), mem⟩

private def redD {n d : ℕ} (h : d ∣ n) : DihedralGroup n →* DihedralGroup d where
  toFun
    | .r i => .r (ZMod.castHom h (ZMod d) i)
    | .sr i => .sr (ZMod.castHom h (ZMod d) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom h (ZMod d) 0) = .r 0
    rw [map_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, map_add, map_sub]

private lemma redD_surj {n d : ℕ} (h : d ∣ n) : Function.Surjective (redD h) := by
  rintro (i | i)
  · obtain ⟨j, hj⟩ := ZMod.castHom_surjective h i
    exact ⟨.r j, congrArg DihedralGroup.r hj⟩
  · obtain ⟨j, hj⟩ := ZMod.castHom_surjective h i
    exact ⟨.sr j, congrArg DihedralGroup.sr hj⟩

/-- x.grp.cosets.quotient-group.16.solution -/
theorem sol16 (n : ℕ) (hn : 1 ≤ n) (K : Subgroup (DihedralGroup n))
    (hK : K ≤ zpowers (DihedralGroup.r 1)) :
    ∃ _ : K.Normal, ∃ d : ℕ, d ∣ n ∧ Nonempty (DihedralGroup n ⧸ K ≃* DihedralGroup d) ∧
      Nat.card (DihedralGroup n ⧸ K) = 2 * d ∧
      (d = 1 → Nonempty (DihedralGroup n ⧸ K ≃* Multiplicative (ZMod 2))) ∧
      (d = 2 → Nonempty (DihedralGroup n ⧸ K ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  have : NeZero n := ⟨by omega⟩
  let φ : Multiplicative ℤ →* DihedralGroup n := zpowersHom _ (DihedralGroup.r 1)
  have φv : ∀ k : ℤ, φ (.ofAdd k) = DihedralGroup.r (k : ZMod n) := by
    intro k
    simp [φ, zpowersHom_apply]
  let S : AddSubgroup ℤ := Subgroup.toAddSubgroup' (K.comap φ)
  have hS : ∀ k : ℤ, k ∈ S ↔ DihedralGroup.r (k : ZMod n) ∈ K := by
    intro k
    change φ (.ofAdd k) ∈ K ↔ _
    rw [φv]
  have hnS : (n : ℤ) ∈ S := by
    rw [hS]
    have : (((n : ℤ)) : ZMod n) = 0 := by simp
    rw [this]
    exact K.one_mem
  obtain ⟨d, hd, mem⟩ := int_pull S n hnS
  have hker : (redD hd).ker = K := by
    ext x
    rw [MonoidHom.mem_ker]
    cases x with
    | r i =>
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      rw [← hS, mem]
      change DihedralGroup.r (ZMod.castHom hd (ZMod d) (k : ZMod n)) = .r 0 ↔ _
      rw [map_intCast, DihedralGroup.r.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    | sr i =>
      constructor
      · intro h
        have h' : DihedralGroup.sr (ZMod.castHom hd (ZMod d) i) = .r 0 := h
        exact nomatch h'
      · intro h
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hK h)
        rw [DihedralGroup.r_one_zpow] at hk
        exact absurd hk (by simp)
  have normal : K.Normal := hker ▸ (inferInstance : (redD hd).ker.Normal)
  have e : DihedralGroup n ⧸ K ≃* DihedralGroup d :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (redD_surj hd))
  have card : Nat.card (DihedralGroup n ⧸ K) = 2 * d := by
    rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  refine ⟨normal, d, hd, ⟨e⟩, card, ?_, ?_⟩
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨mulEquivOfPrimeCardEq (p := 2) (by rw [card, h]) (by simp)⟩
  · intro h
    subst h
    obtain ⟨f⟩ : Nonempty (DihedralGroup 2 ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
      IsKleinFour.nonempty_mulEquiv
    exact ⟨e.trans f⟩

/-! ### Problem 18 -/

local notation "QZ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private lemma qz_zero (x : ℚ) : (x : QZ) = 0 ↔ ∃ k : ℤ, (k : ℚ) = x := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp

private lemma qz_order (n : ℕ) (hn : 1 ≤ n) : addOrderOf (((1 : ℚ) / n : ℚ) : QZ) = n := by
  have := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := n) hn
  exact this

private lemma qz_subgroup (n : ℕ) (hn : 1 ≤ n) (B : AddSubgroup QZ) (hB : Nat.card B = n) :
    B = AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ) := by
  have hnq : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have le : B ≤ AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ) := by
    intro y hy
    have h0 : n • y = 0 := by
      have := card_nsmul_eq_zero' (G := B) (x := ⟨y, hy⟩)
      rw [hB] at this
      exact congrArg Subtype.val this
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [← QuotientAddGroup.mk_nsmul, qz_zero] at h0
    obtain ⟨k, hk⟩ := h0
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    rw [nsmul_eq_mul] at hk
    rw [zsmul_eq_mul, hk]
    field_simp
  have : Finite (AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, qz_order n hn]; omega)
  apply AddSubgroup.eq_of_le_of_card_ge le
  rw [Nat.card_zmultiples, qz_order n hn, hB]

private lemma qz_elements (n : ℕ) (hn : 1 ≤ n) :
    (AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ) : Set QZ)
      = {y | ∃ k : ℕ, k < n ∧ y = (((k : ℚ) / n : ℚ) : QZ)} := by
  have hnq : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hz : (0 : ℤ) < n := by exact_mod_cast hn
  have val : ∀ k : ℤ, k • (((1 : ℚ) / n : ℚ) : QZ) = (((k : ℚ) / n : ℚ) : QZ) := by
    intro k
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one_div]
  ext y
  constructor
  · intro hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    have h1 := Int.emod_nonneg k hz.ne'
    have h2 := Int.emod_lt_of_pos k hz
    refine ⟨(k % n).toNat, by omega, ?_⟩
    have : (((k % n).toNat : ℕ) : ℚ) = ((k % n : ℤ) : ℚ) := by
      have : (((k % n).toNat : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg h1
      exact_mod_cast this
    rw [this, ← val]
    have o := mod_addOrderOf_zsmul (((1 : ℚ) / n : ℚ) : QZ) k
    rw [qz_order n hn] at o
    exact o.symm
  · rintro ⟨k, -, rfl⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    rw [val]
    simp

/-- x.grp.cosets.quotient-group.18.solution -/
theorem sol18 :
    (∀ n : ℕ, 1 ≤ n → ∃ C : AddSubgroup QZ,
      (C : Set QZ) = {y | ∃ k : ℕ, k < n ∧ y = (((k : ℚ) / n : ℚ) : QZ)} ∧
      Nat.card C = n ∧ ∀ B : AddSubgroup QZ, Nat.card B = n → B = C) ∧
    (∀ B : AddSubgroup QZ, B.index ≠ 0 → B = ⊤) := by
  constructor
  · intro n hn
    refine ⟨AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ), qz_elements n hn, ?_,
      fun B hB => qz_subgroup n hn B hB⟩
    rw [Nat.card_zmultiples, qz_order n hn]
  · intro B hB
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h := B.nsmul_index_mem ((x / B.index : ℚ) : QZ)
    have hq : (B.index : ℚ) ≠ 0 := by exact_mod_cast hB
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ x hq] at h
    exact h

/-! ### Problem 22 -/

/-- x.grp.cosets.quotient-group.22.solution -/
theorem sol22 :
    (∀ n : ℕ, 2 ≤ n → ∃ N : AddSubgroup QZ,
      (N : Set QZ) = {y | ∃ k : ℕ, k < n ∧ y = (((k : ℚ) / n : ℚ) : QZ)} ∧
      N ≠ ⊥ ∧ Nonempty (QZ ⧸ N ≃+ QZ)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      ¬ Nonempty (G ⧸ N ≃* G)) := by
  constructor
  · intro n hn
    have hnq : (n : ℚ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    refine ⟨AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ), qz_elements n (by omega), ?_, ?_⟩
    · intro h
      have := qz_order n (by omega)
      rw [AddSubgroup.zmultiples_eq_bot] at h
      rw [h, addOrderOf_zero] at this
      omega
    · let f : QZ →+ QZ := nsmulAddMonoidHom n
      have surj : Function.Surjective f := by
        intro y
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
        refine ⟨((x / n : ℚ) : QZ), ?_⟩
        change n • ((x / n : ℚ) : QZ) = _
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ x hnq]
      have ker : f.ker = AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : QZ) := by
        ext y
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
        change n • (x : QZ) = 0 ↔ _
        rw [← QuotientAddGroup.mk_nsmul, qz_zero]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [← QuotientAddGroup.mk_zsmul]
          congr 1
          rw [nsmul_eq_mul] at hk
          rw [zsmul_eq_mul, hk]
          field_simp
        · rintro ⟨k, hk⟩
          rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq,
            AddSubgroup.mem_zmultiples_iff] at hk
          obtain ⟨m, hm⟩ := hk
          rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hm
          refine ⟨m * n + k, ?_⟩
          rw [nsmul_eq_mul]
          push_cast
          rw [hm]
          field_simp
          ring
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f surj)⟩
  · intro G _ _ N _ hN ⟨e⟩
    have h1 := N.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr e.toEquiv] at h1
    have h2 : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hN
    have h3 : 0 < Nat.card G := Nat.card_pos
    have : Nat.card G * 1 < Nat.card G * Nat.card N := Nat.mul_lt_mul_of_pos_left h2 h3
    omega

/-! ### Problem 19 -/

/-- The complex numbers of absolute value `1`, inside `ℂˣ`. -/
private noncomputable def normHom : ℂˣ →* Units.posSubgroup ℝ where
  toFun z := ⟨Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero),
    norm_pos_iff.mpr z.ne_zero⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext; simp
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext; simp

/-- x.grp.cosets.quotient-group.19.solution -/
theorem sol19 :
    Nonempty (Multiplicative (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) ≃* Circle) ∧
    (∃ T : Subgroup ℂˣ, (∀ z : ℂˣ, z ∈ T ↔ ‖(z : ℂ)‖ = 1) ∧ ∃ _ : T.Normal,
      Nonempty (ℂˣ ⧸ T ≃* Units.posSubgroup ℝ)) := by
  constructor
  · let f : Multiplicative (AddCircle (1 : ℝ)) →* Circle :=
      { toFun := fun x => AddCircle.toCircle x.toAdd
        map_one' := AddCircle.toCircle_zero
        map_mul' := fun x y => AddCircle.toCircle_add _ _ }
    have inj : Function.Injective f := fun x y h =>
      AddCircle.injective_toCircle one_ne_zero h
    have surj : Function.Surjective f := by
      intro z
      obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
      rw [AddCircle.homeomorphCircle_apply] at hx
      exact ⟨.ofAdd x, hx⟩
    exact ⟨MulEquiv.ofBijective f ⟨inj, surj⟩⟩
  · have mem : ∀ z : ℂˣ, z ∈ normHom.ker ↔ ‖(z : ℂ)‖ = 1 := by
      intro z
      rw [MonoidHom.mem_ker]
      constructor
      · intro h
        exact congrArg (fun u : Units.posSubgroup ℝ => ((u : ℝˣ) : ℝ)) h
      · intro h
        apply Subtype.ext; apply Units.ext
        exact h
    have surj : Function.Surjective normHom := by
      rintro ⟨c, hc⟩
      have hc' : (0 : ℝ) < (c : ℝ) := hc
      have ne : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c.ne_zero
      refine ⟨Units.mk0 ((c : ℝ) : ℂ) ne, ?_⟩
      apply Subtype.ext; apply Units.ext
      change ‖((c : ℝ) : ℂ)‖ = (c : ℝ)
      rw [Complex.norm_real, Real.norm_of_nonneg hc'.le]
    exact ⟨normHom.ker, mem, inferInstance,
      ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩⟩

/-! ### Problems 17 and 20 -/

section Lists
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- A list that contains every finite set closed under multiplication lists all subgroups. -/
private lemma listed (L : List (Finset G))
    (h : ∀ S : Finset G, (1 : G) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S ∈ L)
    (H : Subgroup G) : ∃ S ∈ L, (H : Set G) = S := by
  classical
  refine ⟨(H : Set G).toFinset, h _ ?_ ?_, by simp⟩
  · simp [H.one_mem]
  · intro a ha b hb
    simp only [Set.mem_toFinset, SetLike.mem_coe] at ha hb ⊢
    exact H.mul_mem ha hb

omit [Fintype G] [DecidableEq G] in
private lemma realised (S : Finset G)
    (h : (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ ∀ a ∈ S, a⁻¹ ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S :=
  ⟨{ carrier := S
     one_mem' := h.1
     mul_mem' := fun ha hb => h.2.1 _ ha _ hb
     inv_mem' := fun ha => h.2.2 _ ha }, rfl⟩

omit [Fintype G] [DecidableEq G] in
private lemma card_of_coe (H : Subgroup G) (S : Finset G) (h : (H : Set G) = S) :
    Nat.card H = S.card := by
  have : (H : Set G).ncard = S.card := by rw [h, Set.ncard_coe_finset]
  exact (Nat.card_coe_set_eq _).trans this

omit [Fintype G] [DecidableEq G] in
private lemma normal_of (H : Subgroup G) (S : Finset G) (h : (H : Set G) = S)
    (c : ∀ a ∈ S, ∀ g : G, g * a * g⁻¹ ∈ S) : H.Normal := by
  refine ⟨fun a ha g => ?_⟩
  have ha' : a ∈ (S : Set G) := h ▸ ha
  change g * a * g⁻¹ ∈ (H : Set G)
  rw [h]
  exact c a ha' g

end Lists

private lemma quot_card {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (g h q : ℕ)
    (hg : Nat.card G = g) (hh : Nat.card H = h) (e : g = q * h) (hpos : 0 < h) :
    Nat.card (G ⧸ H) = q := by
  have := H.card_eq_card_quotient_mul_card_subgroup
  rw [hg, hh, e] at this
  exact (Nat.eq_of_mul_eq_mul_right hpos this).symm

private lemma two_iso {A B : Type*} [Group A] [Group B] (ha : Nat.card A = 2)
    (hb : Nat.card B = 2) : Nonempty (A ≃* B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mulEquivOfPrimeCardEq ha hb⟩

private abbrev D4 := DihedralGroup 4
private abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev C2 := Multiplicative (ZMod 2)

private def dOne : Finset D4 := {.r 0}
private def dZ : Finset D4 := {.r 0, .r 2}
private def dR : Finset D4 := {.r 0, .r 1, .r 2, .r 3}
private def dA : Finset D4 := {.r 0, .r 2, .sr 0, .sr 2}
private def dB : Finset D4 := {.r 0, .r 2, .sr 3, .sr 1}
private def dTop : Finset D4 := Finset.univ
private def dNormal : List (Finset D4) := [dOne, dZ, dR, dA, dB, dTop]
private def dAll : List (Finset D4) :=
  [dOne, dZ, dR, dA, dB, dTop, {.r 0, .sr 0}, {.r 0, .sr 1}, {.r 0, .sr 2}, {.r 0, .sr 3}]

private lemma d4_all : ∀ S : Finset D4, (1 : D4) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    S ∈ dAll := by
  unfold D4; decide +kernel

private lemma d4_real : ∀ S ∈ dAll, (1 : D4) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
    ∀ a ∈ S, a⁻¹ ∈ S := by
  unfold D4; decide +kernel

private lemma d4_conj : ∀ S ∈ dAll, ((∀ a ∈ S, ∀ g : D4, g * a * g⁻¹ ∈ S) ↔ S ∈ dNormal) := by
  unfold D4; decide +kernel

private lemma d4_sub : ∀ S ∈ dNormal, S ∈ dAll := by
  unfold D4; decide +kernel

private lemma d4_normal_iff (H : Subgroup D4) :
    H.Normal ↔ ∃ S ∈ dNormal, (H : Set D4) = S := by
  constructor
  · intro hn
    obtain ⟨S, hS, e⟩ := listed dAll d4_all H
    refine ⟨S, (d4_conj S hS).mp ?_, e⟩
    intro a ha g
    have : a ∈ H := by
      change a ∈ (H : Set D4)
      rw [e]; exact ha
    have := hn.conj_mem a this g
    change g * a * g⁻¹ ∈ (H : Set D4) at this
    rwa [e] at this
  · rintro ⟨S, hS, e⟩
    have hS' : S ∈ dAll := d4_sub S hS
    exact normal_of H S e ((d4_conj S hS').mpr hS)

private lemma two_dvd_four : 2 ∣ 4 := by decide

private lemma d4_mod_Z (H : Subgroup D4) [H.Normal] (e : (H : Set D4) = dZ) :
    Nonempty (D4 ⧸ H ≃* V4) := by
  have hker : (redD two_dvd_four).ker = H := by
    ext x
    have : x ∈ H ↔ x ∈ dZ := by
      change x ∈ (H : Set D4) ↔ _
      rw [e]; rfl
    rw [this, MonoidHom.mem_ker]
    clear this
    revert x
    unfold D4; decide +kernel
  obtain ⟨f⟩ : Nonempty (DihedralGroup 2 ≃* V4) := IsKleinFour.nonempty_mulEquiv
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (redD_surj two_dvd_four))).trans f⟩

private lemma klein_of {K : Type*} [Group K] (h4 : Nat.card K = 4) (sq : ∀ x : K, x ^ 2 = 1) :
    Nonempty (K ≃* V4) := by
  have : Nontrivial K := by
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have ex : Monoid.exponent K = 2 := by
    have d : Monoid.exponent K ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
    have ne : Monoid.exponent K ≠ 1 := by
      intro h
      obtain ⟨x, hx⟩ := exists_ne (1 : K)
      have := Monoid.pow_exponent_eq_one x
      rw [h, pow_one] at this
      exact hx this
    rcases (Nat.dvd_prime Nat.prime_two).mp d with h | h
    · exact absurd h ne
    · exact h
  have : IsKleinFour K := ⟨h4, ex⟩
  exact IsKleinFour.nonempty_mulEquiv

private lemma d4_part :
    (∀ H : Subgroup D4, H.Normal ↔ ∃ S ∈ dNormal, (H : Set D4) = S) ∧
    (∀ S ∈ dNormal, ∃ H : Subgroup D4, (H : Set D4) = S) ∧ dNormal.Nodup ∧
    (∀ S ∈ dAll, ∃ H : Subgroup D4, (H : Set D4) = S) ∧ dAll.Nodup ∧
    (∀ H : Subgroup D4, ∃ S ∈ dAll, (H : Set D4) = S) ∧
    (∀ (H : Subgroup D4) [H.Normal],
      (Nat.card H = 1 → Nonempty (D4 ⧸ H ≃* D4)) ∧
      (Nat.card H = 2 → Nonempty (D4 ⧸ H ≃* V4)) ∧
      (Nat.card H = 4 → Nonempty (D4 ⧸ H ≃* C2)) ∧
      (Nat.card H = 8 → Nat.card (D4 ⧸ H) = 1) ∧
      ∃ K : Subgroup D4, Nonempty (D4 ⧸ H ≃* K)) := by
  have cG : Nat.card D4 = 8 := DihedralGroup.nat_card
  refine ⟨d4_normal_iff, ?_, by unfold dNormal D4; decide +kernel, ?_,
    by unfold dAll D4; decide +kernel, listed dAll d4_all, ?_⟩
  · intro S hS
    exact realised S (d4_real S (d4_sub S hS))
  · intro S hS
    exact realised S (d4_real S hS)
  · intro H hn
    have one : Nat.card H = 1 → Nonempty (D4 ⧸ H ≃* D4) := by
      intro h
      have hb : H = ⊥ := H.eq_bot_of_card_eq h
      exact ⟨(QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot⟩
    obtain ⟨S, hS, e⟩ := (d4_normal_iff H).mp hn
    have cH : Nat.card H = S.card := card_of_coe H S e
    have two : Nat.card H = 2 → Nonempty (D4 ⧸ H ≃* V4) := by
      intro h
      have : S = dZ := by
        have key : ∀ S ∈ dNormal, S.card = 2 → S = dZ := by unfold D4; decide +kernel
        exact key S hS (cH ▸ h)
      exact d4_mod_Z H (this ▸ e)
    have four : Nat.card H = 4 → Nonempty (D4 ⧸ H ≃* C2) := by
      intro h
      exact two_iso (quot_card H 8 4 2 cG h rfl (by omega)) (by simp)
    have eight : Nat.card H = 8 → Nat.card (D4 ⧸ H) = 1 := by
      intro h
      exact quot_card H 8 8 1 cG h rfl (by omega)
    refine ⟨one, two, four, eight, ?_⟩
    have sizes : ∀ S ∈ dNormal, S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 8 := by
      unfold D4; decide +kernel
    rcases sizes S hS with h | h | h | h <;> rw [← cH] at h
    · obtain ⟨f⟩ := one h
      exact ⟨⊤, ⟨f.trans Subgroup.topEquiv.symm⟩⟩
    · obtain ⟨f⟩ := two h
      obtain ⟨K, hK⟩ := realised dA (d4_real dA (by unfold D4; decide +kernel))
      have cK : Nat.card K = 4 := by
        rw [card_of_coe K dA hK]; unfold dA D4; decide +kernel
      have sq : ∀ x : K, x ^ 2 = 1 := by
        intro x
        have hx : (x : D4) ∈ (dA : Set D4) := hK ▸ x.2
        have key : ∀ y ∈ dA, y ^ 2 = 1 := by unfold D4; decide +kernel
        exact Subtype.ext (key _ hx)
      obtain ⟨g⟩ := klein_of cK sq
      exact ⟨K, ⟨f.trans g.symm⟩⟩
    · obtain ⟨K, hK⟩ := realised ({.r 0, .sr 0} : Finset D4)
        (d4_real _ (by unfold dAll D4; decide +kernel))
      have cK : Nat.card K = 2 := by
        rw [card_of_coe K _ hK]; unfold D4; decide +kernel
      exact ⟨K, two_iso (quot_card H 8 4 2 cG h rfl (by omega)) cK⟩
    · have q := eight h
      have : Subsingleton (D4 ⧸ H) := (Nat.card_eq_one_iff_unique.mp q).1
      have : Unique (D4 ⧸ H) := uniqueOfSubsingleton 1
      exact ⟨⊥, ⟨MulEquiv.ofUnique⟩⟩

private abbrev Q8 := QuaternionGroup 2

private def qOne : Finset Q8 := {.a 0}
private def qZ : Finset Q8 := {.a 0, .a 2}
private def qI : Finset Q8 := {.a 0, .a 1, .a 2, .a 3}
private def qJ : Finset Q8 := {.a 0, .a 2, .xa 0, .xa 2}
private def qK : Finset Q8 := {.a 0, .a 2, .xa 1, .xa 3}
private def qTop : Finset Q8 := Finset.univ
private def qAll : List (Finset Q8) := [qOne, qZ, qI, qJ, qK, qTop]

private lemma q8_all : ∀ S : Finset Q8, (1 : Q8) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    S ∈ qAll := by
  unfold Q8; decide +kernel

private lemma q8_real : ∀ S ∈ qAll, (1 : Q8) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
    ∀ a ∈ S, a⁻¹ ∈ S := by
  unfold Q8; decide +kernel

private lemma q8_conj : ∀ S ∈ qAll, ∀ a ∈ S, ∀ g : Q8, g * a * g⁻¹ ∈ S := by
  unfold Q8; decide +kernel

private lemma q8_part :
    (∀ H : Subgroup Q8, H.Normal) ∧
    (∀ H : Subgroup Q8, ∃ S ∈ qAll, (H : Set Q8) = S) ∧
    (∀ S ∈ qAll, ∃ H : Subgroup Q8, (H : Set Q8) = S) ∧ qAll.Nodup ∧
    (∀ (H : Subgroup Q8) [H.Normal],
      (Nat.card H = 1 → Nonempty (Q8 ⧸ H ≃* Q8)) ∧
      (Nat.card H = 2 → Nonempty (Q8 ⧸ H ≃* V4) ∧
        ¬ ∃ K : Subgroup Q8, Nonempty (Q8 ⧸ H ≃* K)) ∧
      (Nat.card H = 4 → Nonempty (Q8 ⧸ H ≃* C2)) ∧
      (Nat.card H = 8 → Nat.card (Q8 ⧸ H) = 1) ∧
      (Nat.card H ≠ 2 → ∃ K : Subgroup Q8, Nonempty (Q8 ⧸ H ≃* K))) := by
  have cG : Nat.card Q8 = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have normal : ∀ H : Subgroup Q8, H.Normal := by
    intro H
    obtain ⟨S, hS, e⟩ := listed qAll q8_all H
    exact normal_of H S e (q8_conj S hS)
  refine ⟨normal, listed qAll q8_all, fun S hS => realised S (q8_real S hS),
    by unfold qAll Q8; decide +kernel, ?_⟩
  intro H hn
  obtain ⟨S, hS, e⟩ := listed qAll q8_all H
  have cH : Nat.card H = S.card := card_of_coe H S e
  have one : Nat.card H = 1 → Nonempty (Q8 ⧸ H ≃* Q8) := by
    intro h
    have hb : H = ⊥ := H.eq_bot_of_card_eq h
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot⟩
  have two : Nat.card H = 2 → Nonempty (Q8 ⧸ H ≃* V4) ∧
      ¬ ∃ K : Subgroup Q8, Nonempty (Q8 ⧸ H ≃* K) := by
    intro h
    have hZ : S = qZ := by
      have key : ∀ S ∈ qAll, S.card = 2 → S = qZ := by unfold Q8; decide +kernel
      exact key S hS (cH ▸ h)
    have sq : ∀ x : Q8 ⧸ H, x ^ 2 = 1 := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change y ^ 2 ∈ (H : Set Q8)
      rw [e, hZ]
      change y ^ 2 ∈ qZ
      revert y
      unfold Q8; decide +kernel
    obtain ⟨f⟩ := klein_of (quot_card H 8 2 4 cG h rfl (by omega)) sq
    refine ⟨⟨f⟩, ?_⟩
    rintro ⟨K, ⟨g⟩⟩
    let ι : V4 →* Q8 := K.subtype.comp ((f.symm.trans g).toMonoidHom)
    have inj : Function.Injective ι :=
      Subtype.val_injective.comp (f.symm.trans g).injective
    have inv : ∀ x : Q8, x ^ 2 = 1 → x = 1 ∨ x = .a 2 := by unfold Q8; decide +kernel
    have im : ∀ v : V4, v ≠ 1 → ι v = .a 2 := by
      intro v hv
      have s2 : ∀ w : V4, w ^ 2 = 1 := by decide
      rcases inv (ι v) (by rw [← map_pow, s2, map_one]) with h1 | h1
      · exact absurd (inj (h1.trans (map_one ι).symm)) hv
      · exact h1
    have := inj ((im (.ofAdd (1, 0)) (by decide)).trans (im (.ofAdd (0, 1)) (by decide)).symm)
    exact absurd this (by decide)
  have four : Nat.card H = 4 → Nonempty (Q8 ⧸ H ≃* C2) := by
    intro h
    exact two_iso (quot_card H 8 4 2 cG h rfl (by omega)) (by simp)
  have eight : Nat.card H = 8 → Nat.card (Q8 ⧸ H) = 1 := by
    intro h
    exact quot_card H 8 8 1 cG h rfl (by omega)
  refine ⟨one, two, four, eight, fun hne => ?_⟩
  have sizes : ∀ S ∈ qAll, S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 8 := by
    unfold Q8; decide +kernel
  rcases sizes S hS with h | h | h | h <;> rw [← cH] at h
  · obtain ⟨f⟩ := one h
    exact ⟨⊤, ⟨f.trans Subgroup.topEquiv.symm⟩⟩
  · exact absurd h hne
  · obtain ⟨K, hK⟩ := realised qZ (q8_real qZ (by unfold qAll Q8; decide +kernel))
    have cK : Nat.card K = 2 := by
      rw [card_of_coe K _ hK]; unfold qZ Q8; decide +kernel
    exact ⟨K, two_iso (quot_card H 8 4 2 cG h rfl (by omega)) cK⟩
  · have : Subsingleton (Q8 ⧸ H) := (Nat.card_eq_one_iff_unique.mp (eight h)).1
    have : Unique (Q8 ⧸ H) := uniqueOfSubsingleton 1
    exact ⟨⊥, ⟨MulEquiv.ofUnique⟩⟩

private lemma z12_card (m : ℕ) (hm : m ∣ 12) :
    Nat.card (AddSubgroup.zmultiples (m : ZMod 12)) = 12 / m := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe m (by decide), Nat.gcd_eq_right hm]

private lemma z12_quot (m : ℕ) (hm : m ∣ 12) :
    Nonempty (ZMod 12 ⧸ AddSubgroup.zmultiples (m : ZMod 12) ≃+ ZMod m) := by
  let f : ZMod 12 →+ ZMod m := (ZMod.castHom hm (ZMod m)).toAddMonoidHom
  have ker : f.ker = AddSubgroup.zmultiples (m : ZMod 12) := by
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
    change (ZMod.castHom hm (ZMod m)) (k : ZMod 12) = 0 ↔ _
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, by simp [mul_comm]⟩
    · rintro ⟨j, hj⟩
      have h := congrArg (ZMod.castHom hm (ZMod m)) hj
      rw [map_zsmul, map_natCast, ZMod.natCast_self, smul_zero, map_intCast] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f (ZMod.castHom_surjective hm))⟩

private lemma z12_part :
    (∀ B : AddSubgroup (ZMod 12), B.Normal) ∧
    (∀ B : AddSubgroup (ZMod 12), ∃ m ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      B = AddSubgroup.zmultiples (m : ZMod 12)) ∧
    (∀ m ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      Nat.card (AddSubgroup.zmultiples (m : ZMod 12)) = 12 / m ∧
      Nonempty (ZMod 12 ⧸ AddSubgroup.zmultiples (m : ZMod 12) ≃+ ZMod m) ∧
      Nonempty (ZMod m ≃+ AddSubgroup.zmultiples (((12 / m : ℕ)) : ZMod 12))) := by
  have dv : ∀ m ∈ ([1, 2, 3, 4, 6, 12] : List ℕ), m ∣ 12 ∧ 12 / m ∣ 12 ∧ 12 / (12 / m) = m := by decide
  refine ⟨fun B => inferInstance, ?_, ?_⟩
  · intro B
    let S : AddSubgroup ℤ := B.comap (Int.castAddHom (ZMod 12))
    have h12 : ((12 : ℕ) : ℤ) ∈ S := by
      change (((12 : ℕ) : ℤ) : ZMod 12) ∈ B
      have : (((12 : ℕ) : ℤ) : ZMod 12) = 0 := by decide
      rw [this]; exact B.zero_mem
    obtain ⟨d, hd, mem⟩ := int_pull S 12 h12
    have all : ∀ d, d ∣ 12 → d ∈ ([1, 2, 3, 4, 6, 12] : List ℕ) := by
      intro d hd
      have hle : d ≤ 12 := Nat.le_of_dvd (by omega) hd
      interval_cases d <;> revert hd <;> decide
    refine ⟨d, all d hd, ?_⟩
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change k ∈ S ↔ _
    rw [mem, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, by simp [mul_comm]⟩
    · rintro ⟨j, hj⟩
      have h := congrArg (ZMod.castHom hd (ZMod d)) hj
      rw [map_zsmul, map_natCast, ZMod.natCast_self, smul_zero, map_intCast] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.symm
  · intro m hm
    obtain ⟨h1, h2, h3⟩ := dv m hm
    refine ⟨z12_card m h1, z12_quot m h1, ?_⟩
    have c : Nat.card (AddSubgroup.zmultiples (((12 / m : ℕ)) : ZMod 12)) = m := by
      rw [z12_card _ h2, h3]
    have e := zmodAddCyclicAddEquiv
      (G := AddSubgroup.zmultiples (((12 / m : ℕ)) : ZMod 12)) inferInstance
    rw [c] at e
    exact ⟨e⟩

open Arche.Lessons.CertFour.PermSmall.Shared (V card_V)

private abbrev S4 := Equiv.Perm (Fin 4)

private lemma s4_part :
    (∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = V ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤) ∧
    (⊥ < V ∧ V < alternatingGroup (Fin 4) ∧ alternatingGroup (Fin 4) < (⊤ : Subgroup S4)) ∧
    (∀ [V.Normal],
      Nonempty (S4 ⧸ (⊥ : Subgroup S4) ≃* S4) ∧
      Nonempty (S4 ⧸ V ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (S4 ⧸ V ≃* MulAction.stabilizer S4 (3 : Fin 4)) ∧
      Nonempty (S4 ⧸ alternatingGroup (Fin 4) ≃* C2) ∧
      Nonempty (S4 ⧸ alternatingGroup (Fin 4) ≃* zpowers (Equiv.swap (0 : Fin 4) 1)) ∧
      Nat.card (S4 ⧸ (⊤ : Subgroup S4)) = 1) := by
  have cert := Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate
  refine ⟨cert.1, cert.2.1, ?_⟩
  intro hV
  let f : Equiv.Perm (Fin 3) →* S4 :=
    Equiv.Perm.extendDomainHom (finSuccAboveEquiv (3 : Fin 4))
  have finj : Function.Injective f := Equiv.Perm.extendDomainHom_injective _
  have triv : ∀ σ : Equiv.Perm (Fin 3), f σ ∈ V → σ = 1 := by
    simp only [Arche.Lessons.CertFour.PermSmall.Shared.mem_V]
    decide +kernel
  have cS4 : Nat.card S4 = 24 := Arche.Lessons.CertFour.PermSmall.Shared.card_S4
  have c3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have cq : Nat.card (S4 ⧸ V) = 6 := quot_card V 24 4 6 cS4 card_V rfl (by omega)
  have ginj : Function.Injective ((QuotientGroup.mk' V).comp f) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro σ hσ
    exact triv σ ((QuotientGroup.eq_one_iff _).mp hσ)
  have gbij : Function.Bijective ((QuotientGroup.mk' V).comp f) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨ginj, by rw [c3, cq]⟩
  have e3 : S4 ⧸ V ≃* Equiv.Perm (Fin 3) := (MulEquiv.ofBijective _ gbij).symm
  have range : f.range = MulAction.stabilizer S4 (3 : Fin 4) := by
    ext g
    rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
    revert g
    decide +kernel
  have e3' : Equiv.Perm (Fin 3) ≃* MulAction.stabilizer S4 (3 : Fin 4) :=
    (MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr range)
  have q2 : Nat.card (S4 ⧸ alternatingGroup (Fin 4)) = 2 := by
    obtain ⟨g⟩ := cert.2.2.2.2.1
    rw [Nat.card_congr g.toEquiv]; simp
  have c2 : Nat.card (zpowers (Equiv.swap (0 : Fin 4) 1)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  exact ⟨⟨QuotientGroup.quotientBot⟩, ⟨e3⟩, ⟨e3.trans e3'⟩, cert.2.2.2.2.1, two_iso q2 c2,
    quot_card ⊤ 24 24 1 cS4 (by rw [Subgroup.card_top]; exact cS4) rfl (by omega)⟩

/-- In a finite abelian group the quotients are, with multiplicity, the subgroups. -/
private lemma conjecture (A : Type*) [CommGroup A] [Finite A] :
    ∃ φ : Subgroup A ≃ Subgroup A, ∀ B : Subgroup A, Nonempty (A ⧸ B ≃* φ B) := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  let ann := CommGroup.subgroupOrderIsoSubgroupMonoidHom A ℂ
  refine ⟨(ann.toEquiv.trans OrderDual.ofDual).trans e.mapSubgroup.toEquiv, fun B => ?_⟩
  have : NeZero (Monoid.exponent (A ⧸ B)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨d⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (A ⧸ B) ℂ
  have k : (ann B).ofDual ≃* ((A ⧸ B) →* ℂˣ) := MonoidHom.domRestrictHomKerEquiv ℂˣ B
  exact ⟨(d.symm.trans k.symm).trans (e.subgroupMap (ann B).ofDual)⟩

/-- x.grp.cosets.quotient-group.17.solution -/
theorem sol17 :
    type_of% d4_part ∧ type_of% q8_part ∧ type_of% z12_part ∧ type_of% s4_part ∧
    (∀ (A : Type*) [CommGroup A] [Finite A],
      ∃ φ : Subgroup A ≃ Subgroup A, ∀ B : Subgroup A, Nonempty (A ⧸ B ≃* φ B)) :=
  ⟨d4_part, q8_part, z12_part, s4_part, fun A _ _ => conjecture A⟩

/-- x.grp.cosets.quotient-group.20.solution -/
theorem sol20 :
    ∃ Z : Subgroup D4, (Z : Set D4) = {.r 0, .r 2} ∧ ∃ _ : Z.Normal,
      let π : D4 →* D4 ⧸ Z := QuotientGroup.mk' Z
      (Nat.card (D4 ⧸ Z) = 4 ∧ (∀ x : D4 ⧸ Z, x ^ 2 = 1) ∧
        [π (.r 0), π (.r 1), π (.sr 0), π (.sr 3)].Nodup) ∧
      (∀ H : Subgroup D4, Z ≤ H ↔ ∃ S ∈ [({.r 0, .r 2} : Finset D4),
          {.r 0, .r 1, .r 2, .r 3}, {.r 0, .r 2, .sr 0, .sr 2}, {.r 0, .r 2, .sr 3, .sr 1},
          Finset.univ], (H : Set D4) = S) ∧
      (∀ H : Subgroup D4, ((H : Set D4) = {.r 0, .r 2} → (H.map π : Set (D4 ⧸ Z)) = {1}) ∧
        ((H : Set D4) = {.r 0, .r 1, .r 2, .r 3} →
          (H.map π : Set (D4 ⧸ Z)) = {1, π (.r 1)}) ∧
        ((H : Set D4) = {.r 0, .r 2, .sr 0, .sr 2} →
          (H.map π : Set (D4 ⧸ Z)) = {1, π (.sr 0)}) ∧
        ((H : Set D4) = {.r 0, .r 2, .sr 3, .sr 1} →
          (H.map π : Set (D4 ⧸ Z)) = {1, π (.r 1 * .sr 0)}) ∧
        (H = ⊤ → H.map π = ⊤)) ∧
      (∀ T : Subgroup (D4 ⧸ Z), Z ≤ T.comap π ∧ (T.comap π).map π = T) ∧
      (∀ H : Subgroup D4, Z ≤ H → (H.map π).comap π = H ∧
        Nat.card H = 2 * Nat.card (H.map π)) ∧
      (∀ S ∈ [({.r 0, .r 2} : Finset D4), {.r 0, .r 1, .r 2, .r 3}, {.r 0, .r 2, .sr 0, .sr 2},
          {.r 0, .r 2, .sr 3, .sr 1}, Finset.univ], ∃ H : Subgroup D4, (H : Set D4) = S) ∧
      (∀ S : Set (D4 ⧸ Z), (∃ T : Subgroup (D4 ⧸ Z), (T : Set (D4 ⧸ Z)) = S) ↔
        S = {1} ∨ S = {1, π (.r 1)} ∨ S = {1, π (.sr 0)} ∨ S = {1, π (.r 1 * .sr 0)} ∨
        S = Set.univ) ∧
      Nat.card {H : Subgroup D4 // Z ≤ H} = 5 ∧ Nat.card (Subgroup (D4 ⧸ Z)) = 5 := by
  obtain ⟨Z, hZ⟩ := realised dZ (d4_real dZ (by unfold dAll D4; decide +kernel))
  have hZ' : (Z : Set D4) = {.r 0, .r 2} := by rw [hZ]; simp [dZ]
  have normal : Z.Normal := (d4_normal_iff Z).mpr ⟨dZ, by unfold dNormal D4; decide +kernel, hZ⟩
  have memZ : ∀ x : D4, x ∈ Z ↔ x ∈ dZ := by
    intro x
    change x ∈ (Z : Set D4) ↔ _
    rw [hZ]; rfl
  have cG : Nat.card D4 = 8 := DihedralGroup.nat_card
  have cZ : Nat.card Z = 2 := by
    rw [card_of_coe Z dZ hZ]; unfold dZ D4; decide +kernel
  have cq : Nat.card (D4 ⧸ Z) = 4 := quot_card Z 8 2 4 cG cZ rfl (by omega)
  refine ⟨Z, hZ', normal, ?_⟩
  intro π
  have eqv : ∀ x y : D4, x⁻¹ * y ∈ dZ → π x = π y := by
    intro x y h
    exact QuotientGroup.eq.mpr ((memZ _).mpr h)
  have ne : ∀ x y : D4, x⁻¹ * y ∉ dZ → π x ≠ π y := by
    intro x y h h'
    exact h ((memZ _).mp (QuotientGroup.eq.mp h'))
  have m0 : π (.r 0) = 1 := map_one π
  have m2 : π (.r 2) = 1 := (eqv _ 1 (by unfold dZ D4; decide +kernel)).trans (map_one π)
  have m3 : π (.r 3) = π (.r 1) := eqv _ _ (by unfold dZ D4; decide +kernel)
  have s2 : π (.sr 2) = π (.sr 0) := eqv _ _ (by unfold dZ D4; decide +kernel)
  have s1 : π (.sr 1) = π (.sr 3) := eqv _ _ (by unfold dZ D4; decide +kernel)
  have rs : (.r 1 * .sr 0 : D4) = .sr 3 := by unfold D4; decide +kernel
  have surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have leiff : ∀ H : Subgroup D4, Z ≤ H ↔ ∀ x ∈ dZ, x ∈ (H : Set D4) := by
    intro H
    constructor
    · intro h x hx
      exact h ((memZ x).mpr hx)
    · intro h x hx
      exact h x ((memZ x).mp hx)
  have comapmap : ∀ H : Subgroup D4, Z ≤ H → (H.map π).comap π = H := by
    intro H h
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr h]
  have mapcomap : ∀ T : Subgroup (D4 ⧸ Z), (T.comap π).map π = T := fun T =>
    Subgroup.map_comap_eq_self_of_surjective surj T
  have zle : ∀ T : Subgroup (D4 ⧸ Z), Z ≤ T.comap π := by
    intro T
    have := Subgroup.ker_le_comap π T
    rwa [QuotientGroup.ker_mk'] at this
  have ex : ∀ S ∈ [dZ, dR, dA, dB, dTop], ∃ H : Subgroup D4, (H : Set D4) = S := by
    intro S hS
    have sub : ∀ S ∈ [dZ, dR, dA, dB, dTop], S ∈ dAll := by
      unfold dZ D4; decide +kernel
    exact realised S (d4_real S (sub S hS))
  have five : ∀ H : Subgroup D4, Z ≤ H ↔ ∃ S ∈ [dZ, dR, dA, dB, dTop], (H : Set D4) = S := by
    intro H
    have key : ∀ S ∈ dAll, ((∀ x ∈ dZ, x ∈ S) ↔ S ∈ [dZ, dR, dA, dB, dTop]) := by
      unfold dZ D4; decide +kernel
    rw [leiff]
    constructor
    · intro h
      obtain ⟨S, hS, e⟩ := listed dAll d4_all H
      exact ⟨S, (key S hS).mp (fun x hx => by have := h x hx; rwa [e] at this), e⟩
    · rintro ⟨S, hS, e⟩ x hx
      have sub : ∀ S ∈ [dZ, dR, dA, dB, dTop], ∀ x ∈ dZ, x ∈ S := by
        unfold dZ D4; decide +kernel
      rw [e]
      exact sub S hS x hx
  have img : ∀ H : Subgroup D4, ((H : Set D4) = dZ → (H.map π : Set (D4 ⧸ Z)) = {1}) ∧
      ((H : Set D4) = dR → (H.map π : Set (D4 ⧸ Z)) = {1, π (.r 1)}) ∧
      ((H : Set D4) = dA → (H.map π : Set (D4 ⧸ Z)) = {1, π (.sr 0)}) ∧
      ((H : Set D4) = dB → (H.map π : Set (D4 ⧸ Z)) = {1, π (.r 1 * .sr 0)}) ∧
      ((H : Set D4) = dTop → (H.map π : Set (D4 ⧸ Z)) = Set.univ) := by
    intro H
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e
      rw [Subgroup.coe_map, e]
      simp only [dZ, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, m0, m2, Set.insert_eq_of_mem, Set.mem_singleton_iff]
    · intro e
      rw [Subgroup.coe_map, e]
      simp only [dR, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, m0, m2, m3]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · intro e
      rw [Subgroup.coe_map, e]
      simp only [dA, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, m0, m2, s2]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · intro e
      rw [Subgroup.coe_map, e, rs]
      simp only [dB, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, m0, m2, s1]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · intro e
      rw [Subgroup.coe_map, e, dTop, Finset.coe_univ, Set.image_univ, surj.range_eq]
  have quot : ∀ S : Set (D4 ⧸ Z), (∃ T : Subgroup (D4 ⧸ Z), (T : Set (D4 ⧸ Z)) = S) ↔
      S = {1} ∨ S = {1, π (.r 1)} ∨ S = {1, π (.sr 0)} ∨ S = {1, π (.r 1 * .sr 0)} ∨
      S = Set.univ := by
    intro S
    constructor
    · rintro ⟨T, rfl⟩
      obtain ⟨U, hU, e⟩ := (five _).mp (zle T)
      rw [← mapcomap T]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ((img _).1 e)
      · exact Or.inr (Or.inl ((img _).2.1 e))
      · exact Or.inr (Or.inr (Or.inl ((img _).2.2.1 e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((img _).2.2.2.1 e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((img _).2.2.2.2 e))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨H, e⟩ := ex dZ (by simp)
        exact ⟨_, (img H).1 e⟩
      · obtain ⟨H, e⟩ := ex dR (by simp)
        exact ⟨_, (img H).2.1 e⟩
      · obtain ⟨H, e⟩ := ex dA (by simp)
        exact ⟨_, (img H).2.2.1 e⟩
      · obtain ⟨H, e⟩ := ex dB (by simp)
        exact ⟨_, (img H).2.2.2.1 e⟩
      · obtain ⟨H, e⟩ := ex dTop (by simp)
        exact ⟨_, (img H).2.2.2.2 e⟩
  have count : Nat.card {H : Subgroup D4 // Z ≤ H} = 5 := by
    have e : (fun H : Subgroup D4 => (H : Set D4)) '' {H | Z ≤ H} =
        (fun S : Finset D4 => (S : Set D4)) ''
          (([dZ, dR, dA, dB, dTop].toFinset : Finset (Finset D4)) : Set (Finset D4)) := by
      ext X
      constructor
      · rintro ⟨H, h, rfl⟩
        obtain ⟨S, hS, e⟩ := (five H).mp h
        exact ⟨S, List.mem_toFinset.mpr hS, e.symm⟩
      · rintro ⟨S, hS, rfl⟩
        obtain ⟨H, e⟩ := ex S (List.mem_toFinset.mp hS)
        exact ⟨H, (five H).mpr ⟨S, List.mem_toFinset.mp hS, e⟩, e⟩
    change Nat.card ({H : Subgroup D4 | Z ≤ H} : Set (Subgroup D4)) = 5
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ SetLike.coe_injective, e,
      Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    unfold dZ D4; decide +kernel
  have count' : Nat.card (Subgroup (D4 ⧸ Z)) = 5 :=
    (Nat.card_congr (QuotientGroup.comapMk'OrderIso Z).toEquiv).trans count
  refine ⟨⟨cq, ?_, ?_⟩, ?_, ?_, fun T => ⟨zle T, mapcomap T⟩, fun H h => ⟨comapmap H h, ?_⟩,
    ex, quot, count, count'⟩
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    have key : ∀ y : D4, y ^ 2 ∈ dZ := by unfold dZ D4; decide +kernel
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((memZ _).mpr (key y))
  · have h1 := ne (.r 0) (.r 1) (by unfold dZ D4; decide +kernel)
    have h2 := ne (.r 0) (.sr 0) (by unfold dZ D4; decide +kernel)
    have h3 := ne (.r 0) (.sr 3) (by unfold dZ D4; decide +kernel)
    have h4 := ne (.r 1) (.sr 0) (by unfold dZ D4; decide +kernel)
    have h5 := ne (.r 1) (.sr 3) (by unfold dZ D4; decide +kernel)
    have h6 := ne (.sr 0) (.sr 3) (by unfold dZ D4; decide +kernel)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
  · intro H
    have key : ∀ S ∈ dAll, ((∀ x ∈ dZ, x ∈ S) ↔ S ∈ [dZ, dR, dA, dB, dTop]) := by
      unfold dZ D4; decide +kernel
    change Z ≤ H ↔ ∃ S ∈ [dZ, dR, dA, dB, dTop], (H : Set D4) = S
    rw [leiff]
    constructor
    · intro h
      obtain ⟨S, hS, e⟩ := listed dAll d4_all H
      exact ⟨S, (key S hS).mp (fun x hx => by have := h x hx; rwa [e] at this), e⟩
    · rintro ⟨S, hS, e⟩ x hx
      have sub : ∀ S ∈ [dZ, dR, dA, dB, dTop], ∀ x ∈ dZ, x ∈ S := by
        unfold dZ D4; decide +kernel
      rw [e]
      exact sub S hS x hx
  · intro H
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e
      rw [Subgroup.coe_map, e]
      simp only [Set.image_insert_eq, Set.image_singleton, m0, m2, Set.insert_eq_of_mem,
        Set.mem_singleton_iff]
    · intro e
      rw [Subgroup.coe_map, e]
      simp only [Set.image_insert_eq, Set.image_singleton, m0, m2, m3]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · intro e
      rw [Subgroup.coe_map, e]
      simp only [Set.image_insert_eq, Set.image_singleton, m0, m2, s2]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · intro e
      rw [Subgroup.coe_map, e, rs]
      simp only [Set.image_insert_eq, Set.image_singleton, m0, m2, s1]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rintro rfl
      exact Subgroup.map_top_of_surjective π surj
  · have i := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf H)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv, cZ] at i
    have q : Nat.card (H ⧸ Z.subgroupOf H) = Nat.card (H.map π) := by
      let g : H →* D4 ⧸ Z := π.comp H.subtype
      have k : g.ker = Z.subgroupOf H := by
        ext x
        exact QuotientGroup.eq_one_iff (N := Z) (x : D4)
      have r : g.range = H.map π := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
      rw [← k, ← r]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
    rw [i, q, mul_comm]

/-! ### Problem 24 -/

/-- x.grp.cosets.quotient-group.24.solution -/
theorem sol24 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Finite N], N.index ≠ 0 →
      Nat.Coprime (Nat.card N) N.index →
      (Finite G ∧ Nat.card G = N.index * Nat.card N) ∧
      ∀ H : Subgroup G, Nat.card H = Nat.card N → H = N) ∧
    (∃ A B C : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ∀ H ∈ [A, B, C], H.Normal ∧ Nat.card H = 2 ∧ H.index = 2) := by
  constructor
  · intro G _ N _ _ hi cop
    have hc : Nat.card G = N.index * Nat.card N := by
      rw [mul_comm, N.card_mul_index]
    have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hc]; exact mul_ne_zero hi Nat.card_pos.ne')
    refine ⟨⟨this, hc⟩, fun H hH => ?_⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact Nat.card_pos.ne')
    have le : H ≤ N := by
      intro h hh
      have h1 : orderOf (h : G ⧸ N) ∣ Nat.card N := by
        have a : orderOf h ∣ Nat.card N := hH ▸ H.orderOf_dvd_natCard hh
        exact (orderOf_map_dvd (QuotientGroup.mk' N) h).trans a
      have h2 : orderOf (h : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
      have h3 : orderOf (h : G ⧸ N) = 1 :=
        Nat.eq_one_of_dvd_coprimes cop h1 h2
      exact (QuotientGroup.eq_one_iff h).mp (orderOf_eq_one_iff.mp h3)
    exact Subgroup.eq_of_le_of_card_ge le hH.ge
  · let a : Multiplicative (ZMod 2 × ZMod 2) := .ofAdd (1, 0)
    let b : Multiplicative (ZMod 2 × ZMod 2) := .ofAdd (0, 1)
    let c : Multiplicative (ZMod 2 × ZMod 2) := .ofAdd (1, 1)
    have two : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 →
        (zpowers x).Normal ∧ Nat.card (zpowers x) = 2 ∧ (zpowers x).index = 2 := by
      intro x hx
      have sq : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide
      have o : orderOf x = 2 := orderOf_eq_prime (sq x) hx
      have cd : Nat.card (zpowers x) = 2 := by rw [Nat.card_zpowers, o]
      have t : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
        rw [Nat.card_eq_fintype_card]; rfl
      have i := (zpowers x).card_mul_index
      rw [cd, t] at i
      exact ⟨inferInstance, cd, by omega⟩
    have ne : ∀ x y : Multiplicative (ZMod 2 × ZMod 2), y ≠ 1 → y ≠ x → zpowers x ≠ zpowers y := by
      intro x y h1 h2 h
      have sq : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide
      have : y ∈ zpowers x := h ▸ mem_zpowers y
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp this
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [zpow_mul, zpow_ofNat, sq, one_zpow] at hk
        exact h1 hk.symm
      · rw [zpow_add, zpow_mul, zpow_ofNat, sq, one_zpow, one_mul, zpow_one] at hk
        exact h2 hk.symm
    refine ⟨zpowers a, zpowers b, zpowers c, ne a b (by decide) (by decide),
      ne a c (by decide) (by decide), ne b c (by decide) (by decide), ?_⟩
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · exact two a (by decide)
    · exact two b (by decide)
    · exact two c (by decide)

end Arche.Lessons.Sol.L2.B1
