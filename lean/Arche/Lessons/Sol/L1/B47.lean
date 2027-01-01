import Mathlib

/-! Certificates for worked solutions and witnesses on quotient groups, subgroup lattices,
cyclic groups and element orders (lane 1, batch 47). -/

namespace Arche.Lessons.Sol.L1.B47

open Subgroup

/-- x.grp.cosets.quotient-group.04.solution -/
theorem quotientGroup04 :
    (∀ (G : Type*) [CommGroup G] (N : Subgroup G) (x y : G ⧸ N), x * y = y * x) ∧
    ((alternatingGroup (Fin 3)).Normal ∧
      (∀ x y : alternatingGroup (Fin 3), x * y = y * x) ∧
      (∀ x y : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3), x * y = y * x) ∧
      ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x) ∧
    (let N : AddSubgroup (ZMod 2 × ZMod 2) := AddSubgroup.zmultiples (1, 0);
      (N : Set (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0)} ∧ IsAddCyclic N ∧ Nat.card N = 2 ∧
      Nat.card ((ZMod 2 × ZMod 2) ⧸ N) = 2 ∧ IsAddCyclic ((ZMod 2 × ZMod 2) ⧸ N) ∧
      (∀ x : ZMod 2 × ZMod 2, addOrderOf x ≤ 2) ∧ ¬ IsAddCyclic (ZMod 2 × ZMod 2)) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Finite N] [Finite (G ⧸ N)],
      Finite G ∧ Nat.card G = Nat.card N * Nat.card (G ⧸ N)) := by
  refine ⟨fun G _ N x y => mul_comm x y, ?_, ?_, ?_⟩
  · have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm]; simp [Nat.factorial]
    have h2 : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
      have := (alternatingGroup (Fin 3)).card_eq_card_quotient_mul_card_subgroup
      rw [h3, h6] at this; omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨inferInstance, ?_, ?_, by decide⟩
    · have := isCyclic_of_prime_card h3
      exact fun x y => (IsCyclic.commGroup (α := alternatingGroup (Fin 3))).mul_comm x y
    · have := isCyclic_of_prime_card h2
      exact fun x y =>
        (IsCyclic.commGroup (α := Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))).mul_comm x y
  · intro N
    have hset : (N : Set (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0)} := by
      ext x
      simp only [N, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases this (k : ZMod 2) with h | h
        · left; ext <;> simp [h]
        · right; ext <;> simp [h]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [Prod.ext_iff]⟩
        · exact ⟨1, by simp⟩
    have hc : Nat.card N = 2 := by
      have e : addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact addOrderOf_eq_prime (by decide) (by decide)
      rw [show N = AddSubgroup.zmultiples (1, 0) from rfl, Nat.card_zmultiples, e]
    have hq : Nat.card ((ZMod 2 × ZMod 2) ⧸ N) = 2 := by
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N
      rw [hc, Nat.card_prod, Nat.card_zmod] at this
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : ∀ x : ZMod 2 × ZMod 2, addOrderOf x ≤ 2 := by
      intro x
      refine addOrderOf_le_of_nsmul_eq_zero two_pos ?_
      have t : ∀ c : ZMod 2, c + c = 0 := fun c => CharTwo.add_self_eq_zero c
      rw [two_nsmul]
      exact Prod.ext (t x.1) (t x.2)
    refine ⟨hset, ?_, hc, hq, isAddCyclic_of_prime_card hq, h2, ?_⟩
    · exact isAddCyclic_of_prime_card hc
    · intro h
      obtain ⟨g, hg⟩ := h.exists_generator
      have h4 := addOrderOf_eq_card_of_forall_mem_zmultiples hg
      rw [Nat.card_prod, Nat.card_zmod] at h4
      have := h2 g
      omega
  · intro G _ N _ _ _
    have : Finite G := Finite.of_subgroup_quotient N
    exact ⟨this, by rw [mul_comm]; exact N.card_eq_card_quotient_mul_card_subgroup⟩

/-- x.grp.cosets.quotient-group.09.solution -/
theorem quotientGroup09 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) →
      ∃ _ : H.Normal, ∀ x y : G ⧸ H, x * y = y * x) ∧
    (let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
      let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
      let u : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
      (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = {1, c, c⁻¹} ∧
      (alternatingGroup (Fin 3)).index = 2 ∧
      t * u * t⁻¹ * u⁻¹ = c ∧ zpowers c = alternatingGroup (Fin 3) ∧
      {x | ∃ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ = x} = {1, c, c⁻¹} ∧
      (∀ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ ∈ alternatingGroup (Fin 3)) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), (∀ a b, a * b * a⁻¹ * b⁻¹ ∈ H) →
        alternatingGroup (Fin 3) ≤ H)) ∧
    (let z : DihedralGroup 4 := DihedralGroup.r 2;
      {x | ∃ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ = x} = {1, z} ∧
      (zpowers z : Set (DihedralGroup 4)) = {1, z} ∧
      (∃ _ : (zpowers z).Normal, IsKleinFour (DihedralGroup 4 ⧸ zpowers z)) ∧
      (∀ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ ∈ zpowers z) ∧
      (∀ H : Subgroup (DihedralGroup 4), (∀ a b, a * b * a⁻¹ * b⁻¹ ∈ H) → zpowers z ≤ H)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H h
    have hn : H.Normal := ⟨fun x hx g => by
      have := H.mul_mem (h g x) hx
      simpa [mul_assoc] using this⟩
    refine ⟨hn, fun x y => ?_⟩
    induction x using QuotientGroup.induction_on with | _ a => ?_
    induction y using QuotientGroup.induction_on with | _ b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have := h b⁻¹ a⁻¹
    simpa [mul_assoc] using this
  · intro c t u
    have hA : (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = {1, c, c⁻¹} := by
      ext x
      simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, Set.mem_insert_iff,
        Set.mem_singleton_iff, c]
      revert x; decide
    have hcomm : t * u * t⁻¹ * u⁻¹ = c := by decide
    have hz : zpowers c = alternatingGroup (Fin 3) := by
      apply le_antisymm
      · rw [zpowers_le, Equiv.Perm.mem_alternatingGroup]; decide
      · intro x hx
        have : x ∈ ({1, c, c⁻¹} : Set _) := hA ▸ hx
        rcases this with rfl | rfl | h
        · exact one_mem _
        · exact mem_zpowers _
        · rw [Set.mem_singleton_iff] at h; subst h; exact inv_mem (mem_zpowers _)
    have hS : {x | ∃ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ = x} = {1, c, c⁻¹} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, c]
      revert x; decide
    have hi : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
    refine ⟨hA, hi, hcomm, hz, hS, ?_, ?_⟩
    · intro a b
      rw [Equiv.Perm.mem_alternatingGroup]
      revert a b; decide
    · intro H h
      rw [← hz, zpowers_le, ← hcomm]
      exact h t u
  · intro z
    have hS : {x | ∃ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ = x} = {1, z} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, z]
      revert x; decide
    have hz : (zpowers z : Set (DihedralGroup 4)) = {1, z} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hx
        have h2 : z ^ (2 : ℤ) = 1 := by
          simp only [z]; decide
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · left; rw [← hn, zpow_mul, h2, one_zpow]
        · right; rw [← hn, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    have hmem : ∀ x, x ∈ zpowers z ↔ x = 1 ∨ x = z := by
      intro x
      rw [← SetLike.mem_coe, hz]; rfl
    have hn : (zpowers z).Normal := ⟨fun x hx g => by
      rw [hmem] at hx ⊢
      rcases hx with rfl | rfl
      · left; group
      · right
        have : ∀ h : DihedralGroup 4, h * DihedralGroup.r 2 * h⁻¹ = DihedralGroup.r 2 := by
          decide
        exact this g⟩
    have hcz : Nat.card (zpowers z) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.card_zpowers]
      simp only [z]
      exact orderOf_eq_prime (by decide) (by decide)
    have hq : Nat.card (DihedralGroup 4 ⧸ zpowers z) = 4 := by
      have h := (zpowers z).card_eq_card_quotient_mul_card_subgroup
      rw [hcz, DihedralGroup.nat_card] at h
      omega
    have hsq : ∀ q : DihedralGroup 4 ⧸ zpowers z, q ^ 2 = 1 := by
      intro q
      induction q using QuotientGroup.induction_on with | _ a => ?_
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hmem]
      have : ∀ y : DihedralGroup 4, y ^ 2 = 1 ∨ y ^ 2 = DihedralGroup.r 2 := by decide
      exact this a
    have klein : IsKleinFour (DihedralGroup 4 ⧸ zpowers z) :=
      { card_four := hq
        exponent_two := by
          have hd : Monoid.exponent (DihedralGroup 4 ⧸ zpowers z) ∣ 2 :=
            Monoid.exponent_dvd_of_forall_pow_eq_one hsq
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
          · have : Subsingleton (DihedralGroup 4 ⧸ zpowers z) := Monoid.exp_eq_one_iff.mp h
            have := Nat.card_of_subsingleton (1 : DihedralGroup 4 ⧸ zpowers z)
            omega
          · exact h }
    refine ⟨hS, hz, ⟨hn, klein⟩, ?_, ?_⟩
    · intro a b
      have : a * b * a⁻¹ * b⁻¹ ∈ ({1, z} : Set _) := hS ▸ ⟨a, b, rfl⟩
      rw [← hz] at this; exact this
    · intro H h
      rw [zpowers_le]
      have : z ∈ ({x | ∃ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ = x} : Set _) := by
        rw [hS]; exact Or.inr rfl
      obtain ⟨a, b, e⟩ := this
      rw [← e]; exact h a b

/-- x.grp.cosets.quotient-group.10.solution -/
theorem quotientGroup10 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Finite N] (g : G) (k : ℕ), 0 < k →
      orderOf (g : G ⧸ N) = k → Nat.Coprime k (Nat.card N) →
      ∃ x : G, (x : G ⧸ N) = (g : G ⧸ N) ∧ orderOf x = k) ∧
    (let N : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples 2;
      (N : Set (ZMod 4)) = {0, 2} ∧ addOrderOf ((1 : ZMod 4) : ZMod 4 ⧸ N) = 2 ∧
      Nat.gcd 2 (Nat.card N) = 2 ∧
      (∀ x : ZMod 4, (x : ZMod 4 ⧸ N) = ((1 : ZMod 4) : ZMod 4 ⧸ N) ↔ x = 1 ∨ x = 3) ∧
      addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (3 : ZMod 4) = 4) := by
  constructor
  · intro G _ N _ _ g k _ hk hco
    have hgk : g ^ k ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hk, pow_orderOf_eq_one]
    have hm : g ^ (k * Nat.card N) = 1 := by
      rw [pow_mul]
      have : (⟨g ^ k, hgk⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
      exact congrArg Subtype.val this
    have hb : (k : ℤ) * Nat.gcdA k (Nat.card N) +
        (Nat.card N : ℤ) * Nat.gcdB k (Nat.card N) = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hco]; rfl
    generalize Nat.gcdA k (Nat.card N) = u at hb
    generalize Nat.gcdB k (Nat.card N) = v at hb
    set x := g ^ (v * (Nat.card N : ℤ)) with hx
    have hq : (g : G ⧸ N) ^ (k : ℤ) = 1 := by rw [zpow_natCast, ← hk, pow_orderOf_eq_one]
    have h1 : (x : G ⧸ N) = (g : G ⧸ N) := by
      rw [hx, QuotientGroup.mk_zpow]
      have : v * (Nat.card N : ℤ) = 1 + (k : ℤ) * (-u) := by
        rw [mul_comm v]; linarith
      rw [this, zpow_add, zpow_mul, hq, one_zpow, mul_one, zpow_one]
    have h2 : x ^ k = 1 := by
      rw [hx, ← zpow_natCast, ← zpow_mul]
      have : v * (Nat.card N : ℤ) * (k : ℤ) = ((k * Nat.card N : ℕ) : ℤ) * v := by
        push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hm, one_zpow]
    refine ⟨x, h1, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h2) ?_⟩
    rw [← hk, ← h1]
    exact orderOf_map_dvd (QuotientGroup.mk' N) x
  · intro N
    have hset : ∀ x : ZMod 4, x ∈ N ↔ x = 0 ∨ x = 2 := by
      intro x
      simp only [N, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨k, rfl⟩
        rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
        · left
          rw [mul_comm, mul_zsmul, show (2 : ℤ) • (2 : ZMod 4) = 0 by decide, zsmul_zero]
        · right
          rw [add_zsmul, mul_comm, mul_zsmul, show (2 : ℤ) • (2 : ZMod 4) = 0 by decide,
            zsmul_zero, zero_add, one_zsmul]
      · rintro (rfl | rfl)
        · exact ⟨0, zero_zsmul _⟩
        · exact ⟨1, one_zsmul _⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc : Nat.card N = 2 := by
      rw [show N = AddSubgroup.zmultiples 2 from rfl, Nat.card_zmultiples]
      exact addOrderOf_eq_prime (by decide) (by decide)
    refine ⟨?_, ?_, by rw [hc]; rfl, ?_, ?_, ?_⟩
    · ext x; simp [hset]
    · apply addOrderOf_eq_prime
      · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hset]; decide
      · rw [Ne, QuotientAddGroup.eq_zero_iff, hset]; decide
    · intro x
      rw [QuotientAddGroup.eq, hset]; revert x; decide
    · have : addOrderOf (1 : ZMod 4) = 2 ^ (1 + 1) :=
        addOrderOf_eq_prime_pow (by decide) (by decide)
      exact this
    · have : addOrderOf (3 : ZMod 4) = 2 ^ (1 + 1) :=
        addOrderOf_eq_prime_pow (by decide) (by decide)
      exact this

/-- The subgroup generated by the conjugates of the first generator is not finitely generated. -/
lemma conjugates_not_fg :
    ¬ (Subgroup.closure (Set.range fun n : ℤ =>
      (FreeGroup.of (1 : Fin 2)) ^ n * FreeGroup.of 0 * (FreeGroup.of 1 ^ n)⁻¹)).FG := by
  set w : ℤ → FreeGroup (Fin 2) := fun n =>
    (FreeGroup.of (1 : Fin 2)) ^ n * FreeGroup.of 0 * (FreeGroup.of 1 ^ n)⁻¹ with hw
  intro hfg
  -- permutations of ℤ × ℤ: the first generator moves level 0, the second changes level
  let A : Equiv.Perm (ℤ × ℤ) :=
    { toFun := fun p => (p.1, if p.1 = 0 then p.2 + 1 else p.2)
      invFun := fun p => (p.1, if p.1 = 0 then p.2 - 1 else p.2)
      left_inv := fun p => by
        rcases p with ⟨a, b⟩; by_cases h : a = 0 <;> simp [h]
      right_inv := fun p => by
        rcases p with ⟨a, b⟩; by_cases h : a = 0 <;> simp [h] }
  let B : Equiv.Perm (ℤ × ℤ) := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × ℤ) := FreeGroup.lift ![A, B]
  have hB : ∀ (n : ℤ) (p : ℤ × ℤ), (B ^ n) p = (p.1 + n, p.2) := by
    intro n
    have hs : ∀ p : ℤ × ℤ, B p = (p.1 + 1, p.2) := fun p => rfl
    have hi : ∀ p : ℤ × ℤ, B⁻¹ p = (p.1 - 1, p.2) := fun p => by
      change (p.1 + -1, p.2) = _
      rw [sub_eq_add_neg]
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro p
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hs]
      ext <;> simp; ring
    | pred k ih =>
      intro p
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hi]
      ext <;> simp; ring
  have himg : ∀ (n : ℤ) (p : ℤ × ℤ), φ (w n) p = (p.1, if p.1 = n then p.2 + 1 else p.2) := by
    intro n p
    have e : φ (w n) = B ^ n * A * (B ^ n)⁻¹ := by
      simp [hw, φ, map_mul, map_inv, map_zpow]
    rw [e, ← zpow_neg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hB (-n)]
    have : A (p.1 + -n, p.2) = (p.1 + -n, if p.1 + -n = 0 then p.2 + 1 else p.2) := rfl
    rw [this, hB]
    have h' : (p.1 + -n = 0) ↔ p.1 = n := by omega
    simp only [h']
    simp
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp hfg
  have key : ∀ x ∈ Subgroup.closure (Set.range w), ∃ F : Finset ℤ, x ∈ Subgroup.closure (w '' F) := by
    intro x hx
    induction hx using closure_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact ⟨{n}, subset_closure ⟨n, by simp, rfl⟩⟩
    | one => exact ⟨∅, one_mem _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨F, hF⟩ := hx
      obtain ⟨F', hF'⟩ := hy
      refine ⟨F ∪ F', mul_mem ?_ ?_⟩
      · exact closure_mono (Set.image_mono (by simp)) hF
      · exact closure_mono (Set.image_mono (by simp)) hF'
    | inv x _ hx =>
      obtain ⟨F, hF⟩ := hx
      exact ⟨F, inv_mem hF⟩
  have hTF : ∀ x ∈ T, ∃ F : Finset ℤ, x ∈ Subgroup.closure (w '' F) := by
    intro x hx
    apply key
    rw [← hT]; exact subset_closure hx
  choose F hF using hTF
  have := hTfin.fintype
  set U : Finset ℤ := T.toFinset.attach.biUnion
    (fun x => F x.1 (Set.mem_toFinset.mp x.2)) with hU
  obtain ⟨N, hN⟩ := U.exists_notMem
  have hle : Subgroup.closure (Set.range w) ≤ Subgroup.closure (w '' U) := by
    rw [← hT, closure_le]
    intro x hx
    refine closure_mono (Set.image_mono ?_) (hF x hx)
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨⟨x, Set.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, hn⟩
  have hfix : ∀ x ∈ Subgroup.closure (w '' U), φ x (N, 0) = (N, 0) := by
    intro x hx
    have : Subgroup.closure (w '' U) ≤
        (MulAction.stabilizer (Equiv.Perm (ℤ × ℤ)) ((N, 0) : ℤ × ℤ)).comap φ := by
      rw [closure_le]
      rintro _ ⟨n, hn, rfl⟩
      have : N ≠ n := fun h => hN (h ▸ hn)
      simp [MulAction.mem_stabilizer_iff, himg, this]
    exact this hx
  have := hfix (w N) (hle (subset_closure ⟨N, rfl⟩))
  rw [himg] at this
  simp at this

/-- x.grp.cosets.quotient-group.12.solution -/
theorem quotientGroup12 :
    let P : ∀ (G : Type) [Group G], Prop := fun G _ =>
      ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, s ^ 2 = 1;
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], P G → P (G ⧸ N)) ∧
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (s : G),
      orderOf (s : G ⧸ N) ∣ orderOf s) ∧
    ((let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
        let u : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
        Subgroup.closure {t, u} = ⊤ ∧ orderOf t = 2 ∧ orderOf u = 2) ∧
      P (Equiv.Perm (Fin 3)) ∧ ¬ P (alternatingGroup (Fin 3)) ∧
      (∀ x : alternatingGroup (Fin 3), x = 1 ∨ orderOf x = 3)) ∧
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], Group.FG G → Group.FG (G ⧸ N)) ∧
    (let a : FreeGroup (Fin 2) := FreeGroup.of 0;
      let b : FreeGroup (Fin 2) := FreeGroup.of 1;
      Subgroup.closure {a, b} = ⊤ ∧ Group.FG (FreeGroup (Fin 2)) ∧
      ¬ Group.FG (Subgroup.closure (Set.range fun n : ℤ => b ^ n * a * (b ^ n)⁻¹))) ∧
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Group.FG H) := by
  intro P
  have gen3 : Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 0 2} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    have key : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
    have ha : Equiv.swap 0 1 ∈ Subgroup.closure
        ({Equiv.swap 0 1, Equiv.swap 0 2} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inl rfl)
    have hb : Equiv.swap 0 2 ∈ Subgroup.closure
        ({Equiv.swap 0 1, Equiv.swap 0 2} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inr rfl)
    rcases key σ with h | h | h | h | h | h <;> rw [h]
    · exact one_mem _
    · exact ha
    · exact hb
    · exact mul_mem ha hb
    · exact mul_mem hb ha
    · exact mul_mem (mul_mem ha hb) ha
  refine ⟨?_, fun G _ N _ s => orderOf_map_dvd (QuotientGroup.mk' N) s, ?_, ?_, ?_, ?_⟩
  · intro G _ N _ ⟨S, hS, h2⟩
    refine ⟨QuotientGroup.mk' N '' S, ?_, ?_⟩
    · rw [← MonoidHom.map_closure, hS,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    · rintro _ ⟨s, hs, rfl⟩
      rw [← map_pow, h2 s hs, map_one]
  · have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    have hord : ∀ x : alternatingGroup (Fin 3), x = 1 ∨ orderOf x = 3 := by
      intro x
      have := h3 ▸ orderOf_dvd_natCard x
      rcases (Nat.dvd_prime Nat.prime_three).mp this with h | h
      · exact Or.inl (orderOf_eq_one_iff.mp h)
      · exact Or.inr h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have o1 : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
      orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self]) (by decide)
    have o2 : orderOf (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 2 :=
      orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self]) (by decide)
    refine ⟨⟨gen3, o1, o2⟩, ?_, ?_, hord⟩
    · refine ⟨{Equiv.swap 0 1, Equiv.swap 0 2}, gen3, ?_⟩
      rintro s (rfl | rfl) <;> rw [sq, Equiv.swap_mul_self]
    · rintro ⟨S, hS, h2⟩
      have hS1 : S ⊆ {1} := by
        intro s hs
        rcases hord s with h | h
        · exact h
        · have := orderOf_dvd_of_pow_eq_one (h2 s hs)
          rw [h] at this; omega
      have : (⊤ : Subgroup (alternatingGroup (Fin 3))) ≤ ⊥ := by
        rw [← hS, closure_le]; simpa using hS1
      have hb : Nat.card (⊥ : Subgroup (alternatingGroup (Fin 3))) = 3 := by
        rw [← le_bot_iff.mp this, Subgroup.card_top, h3]
      simp at hb
  · intro G _ N _ h
    infer_instance
  · intro a b
    refine ⟨?_, inferInstance, ?_⟩
    · have : ({a, b} : Set (FreeGroup (Fin 2))) = Set.range FreeGroup.of := by
        ext x
        constructor
        · rintro (rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [this, FreeGroup.closure_range_of]
    · rw [Group.fg_iff_subgroup_fg]
      exact conjugates_not_fg
  · intro G _ _ H
    infer_instance

/-- x.grp.cosets.quotient-group.13.solution -/
theorem quotientGroup13 :
    let P : ∀ (G : Type) [Group G], Prop := fun G _ =>
      ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x = y;
    let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2);
    let R : ∀ (G : Type) [Group G], Prop := fun G _ =>
      ¬ ∃ K : Subgroup G, Nonempty (K ≃* V);
    let T : ∀ (G : Type) [Group G], Prop := fun G _ =>
      ∃ K : Subgroup (QuaternionGroup 2), Nonempty (G ≃* K);
    let m : QuaternionGroup 2 := QuaternionGroup.a 2;
    let Z : Subgroup (QuaternionGroup 2) := zpowers m;
    (∀ (G : Type) [Group G] (H : Subgroup G), (P G → P H) ∧ (R G → R H) ∧ (T G → T H)) ∧
    (orderOf m = 2 ∧ (∀ x : QuaternionGroup 2, orderOf x = 2 → x = m) ∧ P (QuaternionGroup 2) ∧
      R (QuaternionGroup 2) ∧ T (QuaternionGroup 2) ∧
      (∃ _ : Z.Normal, (Z : Set (QuaternionGroup 2)) = {1, m} ∧
        Nonempty ((QuaternionGroup 2 ⧸ Z) ≃* V) ∧ ¬ P (QuaternionGroup 2 ⧸ Z) ∧
        ¬ R (QuaternionGroup 2 ⧸ Z) ∧ ¬ T (QuaternionGroup 2 ⧸ Z))) ∧
    (let E : AddSubgroup (ℤ × ℤ) :=
        (AddSubgroup.zmultiples (2 : ℤ)).prod (AddSubgroup.zmultiples (2 : ℤ));
      (∀ x : ℤ × ℤ, addOrderOf x ≠ 2) ∧ (∀ x : ℤ × ℤ, x ∈ E ↔ Even x.1 ∧ Even x.2) ∧
      Nonempty (((ℤ × ℤ) ⧸ E) ≃+ ZMod 2 × ZMod 2)) := by
  intro P V R T m Z
  have hm2 : orderOf m = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have huniq : ∀ x : QuaternionGroup 2, orderOf x = 2 → x = m := by
    intro x hx
    have h1 : x ^ 2 = 1 := by
      have := pow_orderOf_eq_one x; rwa [hx] at this
    have h2 : x ≠ 1 := by rintro rfl; simp at hx
    have : ∀ y : QuaternionGroup 2, y ^ 2 = 1 → y ≠ 1 → y = QuaternionGroup.a 2 := by decide
    exact this x h1 h2
  have hVsq : ∀ v : V, v ^ 2 = 1 := by
    change ∀ v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), v ^ 2 = 1
    decide
  have hVord : ∀ v : V, v ≠ 1 → orderOf v = 2 := by
    intro v hv
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (hVsq v) hv
  let v1 : V := (Multiplicative.ofAdd 1, 1)
  let v2 : V := (1, Multiplicative.ofAdd 1)
  have h12 : v1 ≠ v2 := by
    change ((Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ≠
      (1, Multiplicative.ofAdd 1))
    decide
  have hv1 : v1 ≠ 1 := by
    change ((Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ≠ 1)
    decide
  have hv2 : v2 ≠ 1 := by
    change (((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1)
    decide
  have hPV : ∀ (G : Type) [Group G] (f : V →* G), Function.Injective f → ¬ P G := by
    intro G _ f hf h
    apply h12
    apply hf
    apply h
    · rw [orderOf_injective f hf, hVord v1 hv1]
    · rw [orderOf_injective f hf, hVord v2 hv2]
  have hPQ : P (QuaternionGroup 2) := fun x y hx hy => by rw [huniq x hx, huniq y hy]
  have hRQ : R (QuaternionGroup 2) := by
    rintro ⟨K, ⟨e⟩⟩
    exact hPV _ (K.subtype.comp e.symm.toMonoidHom)
      (K.subtype_injective.comp e.symm.injective) hPQ
  have hTQ : T (QuaternionGroup 2) := ⟨⊤, ⟨Subgroup.topEquiv.symm⟩⟩
  have hZset : (Z : Set (QuaternionGroup 2)) = {1, m} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hx
      have h2 : m ^ (2 : ℤ) = 1 := by
        have := pow_orderOf_eq_one m; rw [hm2] at this
        rw [zpow_ofNat]; exact this
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [← hn, zpow_mul, h2, one_zpow]
      · right; rw [← hn, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have hZmem : ∀ x, x ∈ Z ↔ x = 1 ∨ x = m := by
    intro x
    rw [← SetLike.mem_coe, hZset]; rfl
  have hZn : Z.Normal := ⟨fun x hx g => by
    rw [hZmem] at hx ⊢
    rcases hx with rfl | rfl
    · left; group
    · right
      have : ∀ h : QuaternionGroup 2,
          h * QuaternionGroup.a 2 * h⁻¹ = QuaternionGroup.a 2 := by decide
      exact this g⟩
  have hcardZ : Nat.card Z = 2 := by rw [Nat.card_zpowers, hm2]
  have hcardQ : Nat.card (QuaternionGroup 2 ⧸ Z) = 4 := by
    have h := Z.card_eq_card_quotient_mul_card_subgroup
    rw [hcardZ, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
    omega
  have hsq : ∀ q : QuaternionGroup 2 ⧸ Z, q ^ 2 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with | _ a => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hZmem]
    have : ∀ y : QuaternionGroup 2, y ^ 2 = 1 ∨ y ^ 2 = QuaternionGroup.a 2 := by decide
    exact this a
  have hiso : Nonempty ((QuaternionGroup 2 ⧸ Z) ≃* V) := by
    have : Finite (QuaternionGroup 2 ⧸ Z) := Nat.finite_of_card_ne_zero (by omega)
    have k1 : IsKleinFour (QuaternionGroup 2 ⧸ Z) :=
      { card_four := hcardQ
        exponent_two := by
          have hd : Monoid.exponent (QuaternionGroup 2 ⧸ Z) ∣ 2 :=
            Monoid.exponent_dvd_of_forall_pow_eq_one hsq
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
          · have : Subsingleton (QuaternionGroup 2 ⧸ Z) := Monoid.exp_eq_one_iff.mp h
            have := Nat.card_of_subsingleton (1 : QuaternionGroup 2 ⧸ Z)
            omega
          · exact h }
    have k2 : IsKleinFour V :=
      { card_four := by
          change Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4
          rw [Nat.card_eq_fintype_card]; rfl
        exponent_two := by
          have hd : Monoid.exponent V ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hVsq
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
          · have : Subsingleton V := Monoid.exp_eq_one_iff.mp h
            exact absurd (Subsingleton.elim v1 1) hv1
          · exact h }
    exact IsKleinFour.nonempty_mulEquiv
  refine ⟨?_, ⟨hm2, huniq, hPQ, hRQ, hTQ, hZn, hZset, hiso, ?_, ?_, ?_⟩, ?_⟩
  · intro G _ H
    refine ⟨?_, ?_, ?_⟩
    · intro h x y hx hy
      apply Subtype.ext
      apply h
      · rwa [Subgroup.orderOf_coe]
      · rwa [Subgroup.orderOf_coe]
    · rintro h ⟨K, ⟨e⟩⟩
      exact h ⟨K.map H.subtype, ⟨(K.equivMapOfInjective _ H.subtype_injective).symm.trans e⟩⟩
    · rintro ⟨K, ⟨e⟩⟩
      let f : H →* QuaternionGroup 2 := K.subtype.comp (e.toMonoidHom.comp H.subtype)
      have hf : Function.Injective f :=
        K.subtype_injective.comp (e.injective.comp H.subtype_injective)
      exact ⟨f.range, ⟨MonoidHom.ofInjective hf⟩⟩
  · obtain ⟨e⟩ := hiso
    exact hPV _ e.symm.toMonoidHom e.symm.injective
  · obtain ⟨e⟩ := hiso
    intro h
    exact h ⟨⊤, ⟨Subgroup.topEquiv.trans e⟩⟩
  · obtain ⟨e⟩ := hiso
    rintro ⟨K, ⟨f⟩⟩
    exact hRQ ⟨K, ⟨f.symm.trans e⟩⟩
  · intro E
    have hE : ∀ x : ℤ × ℤ, x ∈ E ↔ Even x.1 ∧ Even x.2 := by
      intro x
      simp only [E, AddSubgroup.mem_prod, Int.mem_zmultiples_iff, even_iff_two_dvd]
    refine ⟨?_, hE, ?_⟩
    · intro x hx
      have h0 : (2 : ℕ) • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
      have : x = 0 := by
        simp only [two_nsmul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
          Prod.snd_zero] at h0
        ext <;> simp <;> omega
      rw [this, addOrderOf_zero] at hx
      omega
    · let f : ℤ × ℤ →+ ZMod 2 × ZMod 2 :=
        AddMonoidHom.prodMap (Int.castAddHom (ZMod 2)) (Int.castAddHom (ZMod 2))
      have hf : Function.Surjective f := by
        rintro ⟨a, b⟩
        obtain ⟨x, hx⟩ := ZMod.intCast_surjective a
        obtain ⟨y, hy⟩ := ZMod.intCast_surjective b
        exact ⟨(x, y), by simp [f, hx, hy]⟩
      have hk : f.ker = E := by
        ext x
        rw [AddMonoidHom.mem_ker, hE]
        simp only [f, AddMonoidHom.coe_prodMap, Prod.map, Int.coe_castAddHom, Prod.mk_eq_zero,
          ZMod.intCast_eq_zero_iff_even]
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

/-- The 2-power roots of unity in ℂ. -/
def mu2 : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ (2 ^ k) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [mul_pow]
    conv_lhs => arg 1; rw [pow_add, pow_mul, hi, one_pow]
    rw [pow_add, mul_comm (2 ^ i), pow_mul, hj, one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [inv_pow, hi, inv_one]⟩

/-- The `2^k`-th roots of unity inside `mu2`. -/
noncomputable def lvl (k : ℕ) : Subgroup mu2 := (rootsOfUnity (2 ^ k) ℂ).subgroupOf mu2

lemma mem_lvl {k : ℕ} {z : mu2} : z ∈ lvl k ↔ (z : ℂˣ) ^ (2 ^ k) = 1 := by
  rw [lvl, mem_subgroupOf, mem_rootsOfUnity]

lemma card_lvl (k : ℕ) : Nat.card (lvl k) = 2 ^ k := by
  have h : rootsOfUnity (2 ^ k) ℂ ≤ mu2 := fun z hz => ⟨k, (mem_rootsOfUnity _ _).mp hz⟩
  have : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
  rw [lvl, Nat.card_congr (subgroupOfEquivOfLe h).toEquiv, Complex.card_rootsOfUnity]

lemma zpowers_eq_lvl (z : mu2) (k : ℕ) (hz : orderOf z = 2 ^ k) : zpowers z = lvl k := by
  have : Finite (lvl k) := Nat.finite_of_card_ne_zero (by rw [card_lvl]; positivity)
  have hle : zpowers z ≤ lvl k := by
    rw [zpowers_le, mem_lvl, ← hz]
    exact_mod_cast congrArg Subtype.val (pow_orderOf_eq_one z)
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le hle _ (Set.toFinite _)
  change Nat.card (lvl k) ≤ Nat.card (zpowers z)
  rw [card_lvl, Nat.card_zpowers, hz]

lemma order_mu2 (z : mu2) : ∃ k : ℕ, orderOf z = 2 ^ k := by
  obtain ⟨n, hn⟩ := z.2
  have : z ^ 2 ^ n = 1 := Subtype.ext (by simpa using hn)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one this)
  exact ⟨k, hk⟩

/-- grp.foundations.false-chain-of-subgroups-implies-cyclic.witness -/
theorem chainNotCyclic :
    (∀ H : Subgroup mu2, H = ⊤ ∨ ∃ k, H = lvl k) ∧ (∀ k, lvl k < lvl (k + 1)) ∧
    (∀ k, Nat.card (lvl k) = 2 ^ k ∧ IsCyclic (lvl k)) ∧
    (∀ H K : Subgroup mu2, H ≤ K ∨ K ≤ H) ∧ Infinite mu2 ∧
    (∀ z : mu2, IsOfFinOrder z ∧ Finite (zpowers z)) ∧ ¬ IsCyclic mu2 ∧
    ¬ (∀ (G : Type) [Group G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) → IsCyclic G) ∧
    (IsAddCyclic ℤ ∧ ¬ AddSubgroup.zmultiples (2 : ℤ) ≤ AddSubgroup.zmultiples 3 ∧
      ¬ AddSubgroup.zmultiples (3 : ℤ) ≤ AddSubgroup.zmultiples 2) := by
  have hfin : ∀ k, Finite (lvl k) :=
    fun k => Nat.finite_of_card_ne_zero (by rw [card_lvl]; positivity)
  have hmono : ∀ i j, i ≤ j → lvl i ≤ lvl j := by
    intro i j h z hz
    rw [mem_lvl] at hz ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, pow_mul, hz, one_pow]
  have hlt : ∀ k, lvl k < lvl (k + 1) := by
    intro k
    refine lt_of_le_of_ne (hmono _ _ (by omega)) (fun h => ?_)
    have := card_lvl (k + 1)
    rw [← h, card_lvl, pow_succ] at this
    have : 0 < 2 ^ k := by positivity
    omega
  have hcyc : ∀ k, IsCyclic (lvl k) := by
    intro k
    have h : rootsOfUnity (2 ^ k) ℂ ≤ mu2 := fun z hz => ⟨k, (mem_rootsOfUnity _ _).mp hz⟩
    exact isCyclic_of_surjective (subgroupOfEquivOfLe h).symm
      (subgroupOfEquivOfLe h).symm.surjective
  have hsub : ∀ H : Subgroup mu2, H = ⊤ ∨ ∃ k, H = lvl k := by
    intro H
    have hin : ∀ z ∈ H, ∀ k, orderOf z = 2 ^ k → lvl k ≤ H := by
      intro z hz k hk
      rw [← zpowers_eq_lvl z k hk, zpowers_le]; exact hz
    by_cases hb : ∃ B, ∀ z ∈ H, z ∈ lvl B
    · right
      classical
      have hmin := Nat.find_spec hb
      refine ⟨Nat.find hb, le_antisymm hmin ?_⟩
      rcases h0 : Nat.find hb with _ | n
      · intro z hz
        rw [mem_lvl] at hz
        have : z = 1 := Subtype.ext (by simpa using hz)
        rw [this]; exact one_mem _
      · have := Nat.find_min hb (show n < Nat.find hb by omega)
        push Not at this
        obtain ⟨z, hz, hzn⟩ := this
        obtain ⟨k, hk⟩ := order_mu2 z
        have hk' : n + 1 ≤ k := by
          by_contra hc
          apply hzn
          apply hmono k n (by omega)
          rw [← zpowers_eq_lvl z k hk]; exact mem_zpowers _
        exact le_trans (hmono _ _ hk') (hin z hz k hk)
    · left
      rw [eq_top_iff]
      intro x _
      obtain ⟨j, hj⟩ := order_mu2 x
      push Not at hb
      obtain ⟨z, hz, hzj⟩ := hb j
      obtain ⟨k, hk⟩ := order_mu2 z
      have hjk : j ≤ k := by
        by_contra hc
        apply hzj
        apply hmono k j (by omega)
        rw [← zpowers_eq_lvl z k hk]; exact mem_zpowers _
      apply hin z hz k hk
      apply hmono j k hjk
      rw [← zpowers_eq_lvl x j hj]; exact mem_zpowers _
  have hchain : ∀ H K : Subgroup mu2, H ≤ K ∨ K ≤ H := by
    intro H K
    rcases hsub H with rfl | ⟨i, rfl⟩
    · exact Or.inr le_top
    rcases hsub K with rfl | ⟨j, rfl⟩
    · exact Or.inl le_top
    rcases le_total i j with h | h
    · exact Or.inl (hmono _ _ h)
    · exact Or.inr (hmono _ _ h)
  have hinf : Infinite mu2 := by
    rw [← not_finite_iff_infinite]
    intro _
    have h1 := Subgroup.card_le_card_group (lvl (Nat.card mu2))
    rw [card_lvl] at h1
    exact absurd h1 (not_le.mpr (Nat.lt_two_pow_self))
  have hfo : ∀ z : mu2, IsOfFinOrder z := by
    intro z
    obtain ⟨k, hk⟩ := order_mu2 z
    rw [← orderOf_pos_iff, hk]; positivity
  have hnc : ¬ IsCyclic mu2 := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have h0 := Infinite.orderOf_eq_zero_of_forall_mem_zpowers hg
    have := (hfo g).orderOf_pos
    omega
  refine ⟨hsub, hlt, fun k => ⟨card_lvl k, hcyc k⟩, hchain, hinf,
    fun z => ⟨hfo z, (hfo z).finite_zpowers⟩, hnc,
    fun h => hnc (h mu2 hchain), inferInstance, ?_, ?_⟩
  · intro h
    have := h (AddSubgroup.mem_zmultiples (2 : ℤ))
    rw [Int.mem_zmultiples_iff] at this
    omega
  · intro h
    have := h (AddSubgroup.mem_zmultiples (3 : ℤ))
    rw [Int.mem_zmultiples_iff] at this
    omega

/-- grp.foundations.false-join-of-finite-subgroups-finite.witness -/
theorem joinNotFinite :
    let σ : Equiv.Perm ℝ := Equiv.neg ℝ;
    let τ : Equiv.Perm ℝ := Equiv.subLeft 1;
    (∀ x, σ x = -x) ∧ (∀ x, τ x = 1 - x) ∧ σ⁻¹ = σ ∧ τ⁻¹ = τ ∧
    (zpowers σ : Set (Equiv.Perm ℝ)) = {1, σ} ∧ (zpowers τ : Set (Equiv.Perm ℝ)) = {1, τ} ∧
    Nat.card (zpowers σ) = 2 ∧ Nat.card (zpowers τ) = 2 ∧
    τ * σ ∈ zpowers σ ⊔ zpowers τ ∧ (∀ x, (τ * σ) x = 1 + x) ∧
    (∀ (n : ℤ) (x : ℝ), ((τ * σ) ^ n) x = x + n) ∧
    Function.Injective (fun n : ℤ => (τ * σ) ^ n) ∧
    Infinite (zpowers σ ⊔ zpowers τ : Subgroup (Equiv.Perm ℝ)) ∧
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G), Finite H → Finite K → Finite (H ⊔ K : Subgroup G)) := by
  intro σ τ
  have hσ : ∀ x, σ x = -x := fun x => rfl
  have hτ : ∀ x, τ x = 1 - x := fun x => rfl
  have hσ2 : σ * σ = 1 := by
    ext x; simp [Equiv.Perm.mul_apply, hσ]
  have hτ2 : τ * τ = 1 := by
    ext x; simp [Equiv.Perm.mul_apply, hτ]
  have key : ∀ g : Equiv.Perm ℝ, g * g = 1 → g ≠ 1 →
      (zpowers g : Set (Equiv.Perm ℝ)) = {1, g} ∧ Nat.card (zpowers g) = 2 := by
    intro g h2 h1
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ho : orderOf g = 2 := orderOf_eq_prime (by rw [sq, h2]) h1
    refine ⟨?_, by rw [Nat.card_zpowers, ho]⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hx
      have h2' : g ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, sq, h2]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [← hn, zpow_mul, h2', one_zpow]
      · right; rw [← hn, zpow_add, zpow_mul, h2', one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have hσ1 : σ ≠ 1 := by
    intro h
    have := congrArg (fun f : Equiv.Perm ℝ => f 1) h
    simp [hσ] at this
    norm_num at this
  have hτ1 : τ ≠ 1 := by
    intro h
    have := congrArg (fun f : Equiv.Perm ℝ => f 0) h
    simp [hτ] at this
  have hmem : τ * σ ∈ zpowers σ ⊔ zpowers τ :=
    mul_mem (Subgroup.mem_sup_right (mem_zpowers τ)) (Subgroup.mem_sup_left (mem_zpowers σ))
  have hst : ∀ x, (τ * σ) x = 1 + x := by
    intro x; rw [Equiv.Perm.mul_apply, hσ, hτ]; ring
  have hinv : ∀ x, (τ * σ)⁻¹ x = x - 1 := by
    intro x
    apply (τ * σ).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, hst]; simp
  have hpow : ∀ (n : ℤ) (x : ℝ), ((τ * σ) ^ n) x = x + n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hst]; push_cast; ring
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]; push_cast; ring
  have hinj : Function.Injective (fun n : ℤ => (τ * σ) ^ n) := by
    intro m n h
    have := congrArg (fun f : Equiv.Perm ℝ => f 0) h
    simpa [hpow] using this
  have hinf : Infinite (zpowers σ ⊔ zpowers τ : Subgroup (Equiv.Perm ℝ)) :=
    Infinite.of_injective (fun n : ℤ => ⟨(τ * σ) ^ n, zpow_mem hmem n⟩)
      (fun m n h => hinj (congrArg Subtype.val h))
  refine ⟨hσ, hτ, inv_eq_of_mul_eq_one_right hσ2, inv_eq_of_mul_eq_one_right hτ2,
    (key σ hσ2 hσ1).1, (key τ hτ2 hτ1).1, (key σ hσ2 hσ1).2, (key τ hτ2 hτ1).2,
    hmem, hst, hpow, hinj, hinf, ?_⟩
  intro h
  have h1 : Finite (zpowers σ) :=
    Nat.finite_of_card_ne_zero (by rw [(key σ hσ2 hσ1).2]; omega)
  have h2 : Finite (zpowers τ) :=
    Nat.finite_of_card_ne_zero (by rw [(key τ hτ2 hτ1).2]; omega)
  have h3 := h (Equiv.Perm ℝ) (zpowers σ) (zpowers τ) h1 h2
  exact not_finite (zpowers σ ⊔ zpowers τ : Subgroup (Equiv.Perm ℝ))

lemma coatom_of_prime_index {G : Type*} [Group G] (H : Subgroup G) (h : H.index.Prime) :
    IsCoatom H := by
  refine ⟨fun e => ?_, fun K hK => ?_⟩
  · rw [e, index_top] at h; exact Nat.not_prime_one h
  · have h1 := relIndex_mul_index hK.le
    rcases (Nat.dvd_prime h).mp ⟨H.relIndex K, by rw [mul_comm]; exact h1.symm⟩ with h2 | h2
    · exact index_eq_one.mp h2
    · rw [h2] at h1
      have : H.relIndex K = 1 := by
        have := h.pos
        exact Nat.eq_of_mul_eq_mul_right this (by rw [one_mul]; exact h1)
      exact absurd (relIndex_eq_one.mp this) (not_le_of_gt hK)

lemma small_coatoms (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6)
    (M : Subgroup G) (hM : IsCoatom M) :
    Nat.card M = if Nat.card G = 4 then 2 else 1 := by
  have hdvd := M.card_subgroup_dvd_card
  have hne : Nat.card M ≠ Nat.card G := fun e => hM.1 (M.eq_top_of_card_eq e)
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hMpos : 0 < Nat.card M := Nat.card_pos
  have hle : Nat.card M ≤ Nat.card G := Nat.le_of_dvd hpos hdvd
  split_ifs with h4
  · rw [h4] at hdvd hne hle
    have h1 : Nat.card M ≠ 1 := by
      intro h1
      have hbot : M = ⊥ := M.eq_bot_of_card_eq h1
      rw [hbot] at hM
      have hgen : ∀ x : G, x ≠ 1 → zpowers x = ⊤ := by
        intro x hx
        exact hM.2 _ (bot_lt_iff_ne_bot.mpr (by simpa using hx))
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have ho : orderOf g = 4 := by
        rw [← Nat.card_zpowers, hgen g hg, card_top, h4]
      have hg2 : g ^ 2 ≠ 1 := by
        intro e
        have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one e)
        omega
      have h5 := hgen _ hg2
      have : orderOf (g ^ 2) = 4 := by
        rw [← Nat.card_zpowers, h5, card_top, h4]
      rw [orderOf_pow' g two_ne_zero, ho] at this
      norm_num at this
    interval_cases hc : Nat.card M <;> omega
  · have : Nat.card G = 1 ∨ (Nat.card G).Prime := by
      interval_cases hc : Nat.card G
      · exact Or.inl rfl
      · exact Or.inr Nat.prime_two
      · exact Or.inr Nat.prime_three
      · exact absurd rfl h4
      · exact Or.inr Nat.prime_five
    rcases this with h1 | hp
    · omega
    · rcases (Nat.dvd_prime hp).mp hdvd with e | e
      · exact e
      · exact absurd e hne

/-- grp.foundations.false-maximal-subgroups-same-order.witness -/
theorem maximalSubgroupOrders :
    (let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
      let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
      (zpowers s : Set (Equiv.Perm (Fin 3))) = {1, s} ∧
      (zpowers c : Set (Equiv.Perm (Fin 3))) = {1, c, c⁻¹} ∧
      IsCoatom (zpowers s) ∧ IsCoatom (zpowers c) ∧
      Nat.card (zpowers s) = 2 ∧ Nat.card (zpowers c) = 3) ∧
    (let A : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples 3;
      let B : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples 2;
      IsCoatom A ∧ IsCoatom B ∧ Nat.card A = 2 ∧ Nat.card B = 3) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 →
      ∀ M M' : Subgroup G, IsCoatom M → IsCoatom M' → Nat.card M = Nat.card M') ∧
    (∀ (G : Type) [Group G] [Finite G], (Nat.card G).Prime → Nat.card G < 6 →
      ∀ M : Subgroup G, IsCoatom M ↔ M = ⊥) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = 4 →
      (∀ M : Subgroup G, IsCoatom M → Nat.card M = 2) ∧
      (IsCyclic G → ∃! M : Subgroup G, IsCoatom M)) ∧
    (∀ (G : Type) [Group G], Nat.card G = 1 → ∀ M : Subgroup G, ¬ IsCoatom M) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (M M' : Subgroup G), IsCoatom M → IsCoatom M' →
      Nat.card M = Nat.card M') := by
  have part1 : let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
      let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
      (zpowers s : Set (Equiv.Perm (Fin 3))) = {1, s} ∧
      (zpowers c : Set (Equiv.Perm (Fin 3))) = {1, c, c⁻¹} ∧
      IsCoatom (zpowers s) ∧ IsCoatom (zpowers c) ∧
      Nat.card (zpowers s) = 2 ∧ Nat.card (zpowers c) = 3 := by
    intro s c
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hs : orderOf s = 2 := orderOf_eq_prime (by decide) (by decide)
    have hc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm]; simp [Nat.factorial]
    have cs : Nat.card (zpowers s) = 2 := by rw [Nat.card_zpowers, hs]
    have cc : Nat.card (zpowers c) = 3 := by rw [Nat.card_zpowers, hc]
    have is : (zpowers s).index = 3 := by
      have := (zpowers s).card_mul_index; rw [cs, h6] at this; omega
    have ic : (zpowers c).index = 2 := by
      have := (zpowers c).card_mul_index; rw [cc, h6] at this; omega
    have memset : ∀ (g : Equiv.Perm (Fin 3)) (x), x ∈ zpowers g ↔ ∃ n < orderOf g, g ^ n = x := by
      intro g x
      rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf]
      simp
    refine ⟨?_, ?_, coatom_of_prime_index _ (by rw [is]; exact Nat.prime_three),
      coatom_of_prime_index _ (by rw [ic]; exact Nat.prime_two), cs, cc⟩
    · ext x
      rw [SetLike.mem_coe, memset, hs]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s]
      revert x; decide
    · ext x
      rw [SetLike.mem_coe, memset, hc]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, c]
      revert x; decide
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have ha : Nat.card A = 2 := by
      rw [show A = AddSubgroup.zmultiples 3 from rfl, Nat.card_zmultiples]
      exact addOrderOf_eq_prime (by decide) (by decide)
    have hb : Nat.card B = 3 := by
      rw [show B = AddSubgroup.zmultiples 2 from rfl, Nat.card_zmultiples]
      exact addOrderOf_eq_prime (by decide) (by decide)
    have key : ∀ H : AddSubgroup (ZMod 6), H.index.Prime → IsCoatom H := by
      intro H h
      refine ⟨fun e => ?_, fun K hK => ?_⟩
      · rw [e, AddSubgroup.index_top] at h; exact Nat.not_prime_one h
      · have h1 := AddSubgroup.relIndex_mul_index hK.le
        rcases (Nat.dvd_prime h).mp ⟨H.relIndex K, by rw [mul_comm]; exact h1.symm⟩ with h2 | h2
        · exact AddSubgroup.index_eq_one.mp h2
        · rw [h2] at h1
          have : H.relIndex K = 1 :=
            Nat.eq_of_mul_eq_mul_right h.pos (by rw [one_mul]; exact h1)
          exact absurd (AddSubgroup.relIndex_eq_one.mp this) (not_le_of_gt hK)
    have ia : A.index = 3 := by
      have := A.card_mul_index; rw [ha, Nat.card_zmod] at this; omega
    have ib : B.index = 2 := by
      have := B.card_mul_index; rw [hb, Nat.card_zmod] at this; omega
    exact ⟨key A (by rw [ia]; exact Nat.prime_three), key B (by rw [ib]; exact Nat.prime_two),
      ha, hb⟩
  · intro G _ _ h M M' hM hM'
    rw [small_coatoms G h M hM, small_coatoms G h M' hM']
  · intro G _ _ hp h M
    have h4 : Nat.card G ≠ 4 := by
      intro e; rw [e] at hp; revert hp; decide
    constructor
    · intro hM
      have := small_coatoms G h M hM
      rw [ite_eq_right h4] at this
      exact M.eq_bot_of_card_eq this
    · rintro rfl
      apply coatom_of_prime_index
      rwa [index_bot]
  · intro G _ _ h4
    have h2 : ∀ M : Subgroup G, IsCoatom M → Nat.card M = 2 := by
      intro M hM
      have := small_coatoms G (by omega) M hM
      rwa [ite_eq_left h4] at this
    refine ⟨h2, fun _ => ?_⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have ho : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, h4]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hg2 : orderOf (g ^ 2) = 2 := by
      rw [orderOf_pow' g two_ne_zero, ho]; rfl
    have c2 : Nat.card (zpowers (g ^ 2)) = 2 := by rw [Nat.card_zpowers, hg2]
    have i2 : (zpowers (g ^ 2)).index = 2 := by
      have := (zpowers (g ^ 2)).card_mul_index; rw [c2, h4] at this; omega
    refine ⟨zpowers (g ^ 2), coatom_of_prime_index _ (by rw [i2]; exact Nat.prime_two),
      fun M hM => ?_⟩
    have cM := h2 M hM
    have : IsCyclic M := inferInstance
    obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := M)
    have hle : M ≤ zpowers (g ^ 2) := by
      intro x hx
      have hx2 : x ^ 2 = 1 := by
        have : (⟨x, hx⟩ : M) ^ Nat.card M = 1 := pow_card_eq_one'
        rw [cM] at this
        simpa using congrArg Subtype.val this
      obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hg x)
      have : (orderOf g : ℤ) ∣ n * 2 := by
        rw [orderOf_dvd_iff_zpow_eq_one, zpow_mul, hn]
        exact_mod_cast hx2
      rw [ho] at this
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ n := by omega
      rw [mem_zpowers_iff]
      exact ⟨k, by rw [← hn, hk, zpow_mul, zpow_ofNat]⟩
    apply SetLike.coe_injective
    apply Set.eq_of_subset_of_ncard_le hle _ (Set.toFinite _)
    change Nat.card (zpowers (g ^ 2)) ≤ Nat.card M
    omega
  · intro G _ h1 M hM
    apply hM.1
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · intro h
    obtain ⟨_, _, hs, hc, cs, cc⟩ := part1
    have := h (Equiv.Perm (Fin 3)) _ _ hs hc
    omega

lemma two_of_order {G : Type*} [Group G] [Finite G] (h4 : Nat.card G ≤ 4) (x y : G)
    (hx : x ^ 2 ≠ 1) (hy : orderOf y = orderOf x) (hne : y ≠ x) : y = x⁻¹ := by
  classical
  have := Fintype.ofFinite G
  by_contra hc
  have hy2 : y ^ 2 ≠ 1 := by
    intro e
    apply hx
    rw [← orderOf_dvd_iff_pow_eq_one, ← hy, orderOf_dvd_iff_pow_eq_one]; exact e
  have inv_ne : ∀ z : G, z ^ 2 ≠ 1 → z⁻¹ ≠ z := by
    intro z hz e
    apply hz
    calc z ^ 2 = z * z := sq z
      _ = z⁻¹ * z := by rw [e]
      _ = 1 := inv_mul_cancel z
  have ne_one : ∀ z : G, z ^ 2 ≠ 1 → z ≠ 1 := fun z hz e => hz (by rw [e, one_pow])
  have hnd : [1, x, x⁻¹, y, y⁻¹].Nodup := by
    have h1 := ne_one x hx
    have h2 := ne_one y hy2
    have h3 := inv_ne x hx
    have h5 := inv_ne y hy2
    have h6 : y⁻¹ ≠ x := fun e => hc (by rw [← e, inv_inv])
    have h7 : y⁻¹ ≠ x⁻¹ := fun e => hne (inv_injective e)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨h1.symm, ?_, h2.symm, ?_⟩, ⟨h3.symm, hne.symm, h6.symm⟩,
      ⟨Ne.symm hc, h7.symm⟩, h5.symm⟩
    · exact fun e => h1 (inv_eq_one.mp e.symm)
    · exact fun e => h2 (inv_eq_one.mp e.symm)
  have := hnd.length_le_card
  rw [← Nat.card_eq_fintype_card] at this
  simp only [List.length_cons, List.length_nil] at this
  omega

lemma small_order_bij {G : Type*} [Group G] [Finite G] (h4 : Nat.card G ≤ 4) (f : G ≃ G)
    (hf : ∀ x, orderOf (f x) = orderOf x) (x y : G) : f (x * y) = f x * f y := by
  classical
  have := Fintype.ofFinite G
  have f1 : f 1 = 1 := by
    rw [← orderOf_eq_one_iff, hf, orderOf_one]
  have sq_iff : ∀ z : G, f z ^ 2 = 1 ↔ z ^ 2 = 1 := by
    intro z
    rw [← orderOf_dvd_iff_pow_eq_one, hf, orderOf_dvd_iff_pow_eq_one]
  have inv_sq : ∀ z : G, z ^ 2 = 1 → z⁻¹ = z := fun z hz =>
    inv_eq_of_mul_eq_one_right (by rw [← sq, hz])
  have finv : ∀ z : G, f z⁻¹ = (f z)⁻¹ := by
    intro z
    by_cases hz : z ^ 2 = 1
    · rw [inv_sq z hz, inv_sq _ ((sq_iff z).mpr hz)]
    · apply two_of_order h4 (f z) (f z⁻¹) (by rwa [Ne, sq_iff])
      · rw [hf, hf, orderOf_inv]
      · intro e
        apply hz
        have := f.injective e
        rw [sq]
        conv_lhs => arg 1; rw [← this]
        exact inv_mul_cancel z
  by_cases hx : x = 1
  · rw [hx, one_mul, f1, one_mul]
  by_cases hy : y = 1
  · rw [hy, mul_one, f1, mul_one]
  by_cases hxy : x * y = 1
  · have : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
    rw [hxy, f1, this, finv, mul_inv_cancel]
  by_cases heq : x = y
  · subst heq
    have hx2 : x ^ 2 ≠ 1 := by rwa [sq]
    rw [← sq, ← sq]
    by_cases h3 : x ^ 3 = 1
    · have e1 : x ^ 2 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h3)
      have h3' : f x ^ 3 = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hf, orderOf_dvd_iff_pow_eq_one]; exact h3
      have e2 : f x ^ 2 = (f x)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h3')
      rw [e1, e2, finv]
    · have hd := orderOf_dvd_natCard x
      have hle : orderOf x ≤ 4 := le_trans (Nat.le_of_dvd Nat.card_pos hd) h4
      have hpos := orderOf_pos x
      have ho : orderOf x = 4 := by
        have h2n : ¬ orderOf x ∣ 2 := fun h => hx2 (orderOf_dvd_iff_pow_eq_one.mp h)
        have h3n : ¬ orderOf x ∣ 3 := fun h => h3 (orderOf_dvd_iff_pow_eq_one.mp h)
        interval_cases h : orderOf x <;> simp_all
      have htop : zpowers x = ⊤ := by
        apply eq_top_of_card_eq
        have := Subgroup.card_le_card_group (zpowers x)
        rw [Nat.card_zpowers] at this ⊢
        omega
      have x4 : x ^ 4 = 1 := by rw [← ho]; exact pow_orderOf_eq_one x
      have uniq : ∀ z : G, orderOf z = 2 → z = x ^ 2 := by
        intro z hz
        have hzm : z ∈ Submonoid.powers x := by
          rw [mem_powers_iff_mem_zpowers, htop]; exact mem_top z
        rw [mem_powers_iff_mem_range_orderOf, ho] at hzm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzm
        rw [Finset.mem_range] at hn
        interval_cases n
        · simp at hz
        · rw [pow_one, ho] at hz; omega
        · rfl
        · have : orderOf (x ^ 3) = 4 := by
            have e : x ^ 3 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact x4)
            rw [e, orderOf_inv, ho]
          omega
      have h22 : orderOf (x ^ 2) = 2 := by
        rw [orderOf_pow' x two_ne_zero, ho]; rfl
      have a : f (x ^ 2) = x ^ 2 := uniq _ (by rw [hf, h22])
      have b : f x ^ 2 = x ^ 2 := uniq _ (by rw [orderOf_pow' (f x) two_ne_zero, hf, ho]; rfl)
      rw [a, b]
  · -- x, y, x * y are three distinct non-identity elements
    have nd : [1, x, y, x * y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨Ne.symm hx, Ne.symm hy, Ne.symm hxy⟩, ⟨heq, ?_⟩, ?_⟩
      · exact fun e => hy (left_eq_mul.mp e)
      · exact fun e => hx (right_eq_mul.mp e)
    have huniv : [1, x, y, x * y].toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      have h1 := nd.length_le_card
      rw [List.toFinset_card_of_nodup nd]
      rw [← Nat.card_eq_fintype_card] at h1 ⊢
      simp only [List.length_cons, List.length_nil] at h1 ⊢
      omega
    have mem : ∀ z : G, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
      intro z
      have : z ∈ [1, x, y, x * y].toFinset := by rw [huniv]; exact Finset.mem_univ z
      simpa using this
    obtain ⟨w, hw⟩ := f.surjective (f x * f y)
    have fxy : f x * f y ≠ 1 := by
      intro e
      have e' : f y = (f x)⁻¹ := eq_inv_of_mul_eq_one_right e
      rw [← finv] at e'
      apply hxy
      rw [f.injective e', mul_inv_cancel]
    rcases mem w with h | h | h | h
    · rw [h, f1] at hw; exact absurd hw.symm fxy
    · rw [h] at hw
      have : f y = 1 := left_eq_mul.mp hw
      rw [← f1] at this
      exact absurd (f.injective this) hy
    · rw [h] at hw
      have : f x = 1 := right_eq_mul.mp hw
      rw [← f1] at this
      exact absurd (f.injective this) hx
    · rw [h] at hw; exact hw

/-- grp.foundations.false-order-preserving-bijection-is-isomorphism.witness -/
theorem orderBijectionNotIso :
    (let f : ZMod 5 ≃ ZMod 5 := Equiv.swap 1 2;
      f 1 = 2 ∧ f 2 = 1 ∧ f 0 = 0 ∧ f 3 = 3 ∧ f 4 = 4 ∧
      (∀ x, addOrderOf (f x) = addOrderOf x) ∧ addOrderOf (0 : ZMod 5) = 1 ∧
      (∀ x : ZMod 5, x ≠ 0 → addOrderOf x = 5) ∧
      f (1 + 1) = 1 ∧ f 1 + f 1 = 4 ∧ f (1 + 1) ≠ f 1 + f 1) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 4 → ∀ f : G ≃ G,
      (∀ x, orderOf (f x) = orderOf x) → ∀ x y, f (x * y) = f x * f y) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] (f : G ≃ H), (∀ x, orderOf (f x) = orderOf x) →
      ∀ x y, f (x * y) = f x * f y) := by
  have part1 : let f : ZMod 5 ≃ ZMod 5 := Equiv.swap 1 2;
      f 1 = 2 ∧ f 2 = 1 ∧ f 0 = 0 ∧ f 3 = 3 ∧ f 4 = 4 ∧
      (∀ x, addOrderOf (f x) = addOrderOf x) ∧ addOrderOf (0 : ZMod 5) = 1 ∧
      (∀ x : ZMod 5, x ≠ 0 → addOrderOf x = 5) ∧
      f (1 + 1) = 1 ∧ f 1 + f 1 = 4 ∧ f (1 + 1) ≠ f 1 + f 1 := by
    intro f
    have d5 : ∀ x : ZMod 5, 5 • x = 0 := by decide
    have h0 : ∀ x : ZMod 5, f x = 0 ↔ x = 0 := by
      change ∀ x : ZMod 5, Equiv.swap (1 : ZMod 5) 2 x = 0 ↔ x = 0
      decide
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h5 : ∀ x : ZMod 5, x ≠ 0 → addOrderOf x = 5 := fun x hx =>
      addOrderOf_eq_prime (d5 x) hx
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, addOrderOf_zero, h5,
      by decide, by decide, by decide⟩
    intro x
    by_cases hx : x = 0
    · rw [hx, (h0 0).mpr rfl]
    · rw [h5 x hx, h5 _ (mt (h0 x).mp hx)]
  refine ⟨part1, fun G _ _ h f hf x y => small_order_bij h f hf x y, ?_⟩
  intro h
  obtain ⟨_, _, _, _, _, hord, _, _, _, _, hne⟩ := part1
  apply hne
  have := h (Multiplicative (ZMod 5)) (Multiplicative (ZMod 5))
    (Multiplicative.toAdd.trans ((Equiv.swap 1 2).trans Multiplicative.ofAdd))
    (fun x => by
      change orderOf (Multiplicative.ofAdd (Equiv.swap (1 : ZMod 5) 2 x.toAdd)) = orderOf x
      rw [orderOf_ofAdd_eq_addOrderOf, hord]; rfl)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  exact congrArg Multiplicative.toAdd this

/-- x.grp.foundations.binary-operations.13.solution -/
theorem binaryOperations13 :
    (∀ (M : Type*) [Monoid M] [Finite M] (a b : M), a * b = 1 → b * a = 1) ∧
    (let s : Function.End ℕ := fun n => n + 1;
      let t : Function.End ℕ := fun n => n - 1;
      Infinite (Function.End ℕ) ∧ t * s = 1 ∧ s * t ≠ 1 ∧
      Function.Injective (fun x : Function.End ℕ => s * x) ∧
      ¬ Function.Surjective (fun x : Function.End ℕ => s * x)) := by
  constructor
  · intro M _ _ a b hab
    have inj : Function.Injective (fun x : M => b * x) := by
      intro x y h
      have := congrArg (fun z => a * z) h
      simpa [← mul_assoc, hab] using this
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj 1
    have hac : a = c := by
      calc a = a * (b * c) := by rw [show b * c = 1 from hc, mul_one]
        _ = c := by rw [← mul_assoc, hab, one_mul]
    rw [hac]; exact hc
  · intro s t
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · exact Infinite.of_injective (fun n : ℕ => (Function.const ℕ n : Function.End ℕ))
        (fun a b h => congrFun h 0)
    · intro h
      have : s (t 0) = 0 := congrFun h 0
      simp [s, t] at this
    · intro x y h
      funext n
      have : x n + 1 = y n + 1 := congrFun h n
      omega
    · intro h
      obtain ⟨x, hx⟩ := h 1
      have : x 0 + 1 = 0 := congrFun hx 0
      omega

lemma order_pow_of {G : Type*} [Group G] (g : G) (n i : ℕ) (h : orderOf g = n) (hn : 0 < n) :
    orderOf (g ^ i) = n / Nat.gcd n i := by
  rw [(orderOf_pos_iff.mp (h ▸ hn)).orderOf_pow, h]

/-- x.grp.foundations.coprime-orders.02.solution -/
theorem coprimeOrders02 :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 12 →
      orderOf (g ^ 9) = 4 ∧ orderOf (g ^ 4) = 3 ∧ g ^ 9 * g ^ 4 = g ∧
      (∀ i j : ℕ, i < 12 → j < 12 → orderOf (g ^ i) = 4 → orderOf (g ^ j) = 3 →
        g ^ i * g ^ j = g → i = 9 ∧ j = 4) ∧
      orderOf (g ^ 3) = 4 ∧ g ^ 3 * g ^ 4 = g ^ 7 ∧ g ^ 3 * g ^ 4 ≠ g) ∧
    (orderOf (2 : ZMod 13) = 12 ∧ (2 : ZMod 13) ^ 9 = 5 ∧ (2 : ZMod 13) ^ 4 = 3 ∧
      (5 : ZMod 13) * 3 = 2 ∧ orderOf (5 : ZMod 13) = 4 ∧ orderOf (3 : ZMod 13) = 3) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 360 →
      orderOf (g ^ 225) = 8 ∧ orderOf (g ^ 280) = 9 ∧ orderOf (g ^ 216) = 5 ∧
      g ^ 225 * g ^ 280 * g ^ 216 = g ∧
      ∀ e1 e2 e3 : ℕ, e1 < 360 → e2 < 360 → e3 < 360 → orderOf (g ^ e1) = 8 →
        orderOf (g ^ e2) = 9 → orderOf (g ^ e3) = 5 → g ^ e1 * g ^ e2 * g ^ e3 = g →
        e1 = 225 ∧ e2 = 280 ∧ e3 = 216) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ g hg
    have o := fun i => order_pow_of g 12 i hg (by norm_num)
    have eq1 : ∀ k : ℕ, g ^ k = g ↔ k % 12 = 1 := by
      intro k
      conv_lhs => rhs; rw [← pow_one g]
      rw [pow_eq_pow_iff_modEq, hg]; rfl
    refine ⟨by rw [o]; rfl, by rw [o]; rfl, ?_, ?_, by rw [o]; rfl, (pow_add g 3 4).symm, ?_⟩
    · rw [← pow_add, eq1]
    · intro i j hi hj h1 h2 h3
      rw [o] at h1 h2
      rw [← pow_add, eq1] at h3
      have : ∀ i j : Fin 12, 12 / Nat.gcd 12 i.val = 4 → 12 / Nat.gcd 12 j.val = 3 →
          (i.val + j.val) % 12 = 1 → i.val = 9 ∧ j.val = 4 := by decide
      exact this ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3
    · rw [← pow_add, Ne, eq1]; decide
  · have ord : ∀ (x : ZMod 13) (n : ℕ), 0 < n → x ^ n = 1 → (∀ m < n, 0 < m → x ^ m ≠ 1) →
        orderOf x = n := fun x n h1 h2 h3 => (orderOf_eq_iff h1).mpr ⟨h2, h3⟩
    exact ⟨ord _ _ (by norm_num) (by decide) (by decide), by decide, by decide, by decide,
      ord _ _ (by norm_num) (by decide) (by decide), ord _ _ (by norm_num) (by decide) (by decide)⟩
  · intro G _ g hg
    have o := fun i => order_pow_of g 360 i hg (by norm_num)
    have eq1 : ∀ k : ℕ, g ^ k = g ↔ k % 360 = 1 := by
      intro k
      conv_lhs => rhs; rw [← pow_one g]
      rw [pow_eq_pow_iff_modEq, hg]; rfl
    refine ⟨by rw [o]; rfl, by rw [o]; rfl, by rw [o]; rfl, ?_, ?_⟩
    · rw [← pow_add, ← pow_add, eq1]
    · intro e1 e2 e3 h1 h2 h3 o1 o2 o3 h
      rw [o] at o1 o2 o3
      rw [← pow_add, ← pow_add, eq1] at h
      have s1 : (Finset.range 360).filter (fun i => 360 / Nat.gcd 360 i = 8) =
          {45, 135, 225, 315} := by decide +kernel
      have s2 : (Finset.range 360).filter (fun i => 360 / Nat.gcd 360 i = 9) =
          {40, 80, 160, 200, 280, 320} := by decide +kernel
      have s3 : (Finset.range 360).filter (fun i => 360 / Nat.gcd 360 i = 5) =
          {72, 144, 216, 288} := by decide +kernel
      have m1 : e1 ∈ (Finset.range 360).filter (fun i => 360 / Nat.gcd 360 i = 8) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, o1⟩
      have m2 : e2 ∈ (Finset.range 360).filter (fun i => 360 / Nat.gcd 360 i = 9) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, o2⟩
      have m3 : e3 ∈ (Finset.range 360).filter (fun i => 360 / Nat.gcd 360 i = 5) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h3, o3⟩
      rw [s1] at m1
      rw [s2] at m2
      rw [s3] at m3
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
      omega

/-- x.grp.foundations.coprime-orders.05.solution -/
theorem coprimeOrders05 (G : Type*) [Group G] (g : G) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.Coprime m n) (hg : orderOf g = m * n) :
    (orderOf (g ^ n) = m ∧ orderOf (g ^ m) = n) ∧
    (Commute (g ^ n) (g ^ m) ∧ orderOf (g ^ n * g ^ m) = m * n) ∧
    (zpowers (g ^ n * g ^ m) = zpowers g ∧ g ^ n * g ^ m = g ^ (m + n)) ∧
    Nat.card {h : zpowers g // orderOf h = m * n} = Nat.totient (m * n) ∧
    (g ^ n * g ^ m = g ↔ m = 1 ∨ n = 1) ∧
    (∀ u v : ℤ, u * m + v * n = 1 →
      g ^ (v * n) * g ^ (u * m) = g ∧ orderOf (g ^ (v * n)) = m ∧ orderOf (g ^ (u * m)) = n ∧
      zpowers (g ^ (v * n)) = zpowers (g ^ n) ∧ zpowers (g ^ (u * m)) = zpowers (g ^ m) ∧
      (2 ≤ m → 2 ≤ n → g ^ (v * n) ≠ g ^ n ∨ g ^ (u * m) ≠ g ^ m)) ∧
    (m = 4 → n = 3 → g ^ n * g ^ m = g ^ 7 ∧ zpowers (g ^ 7) = zpowers g ∧ g ^ 7 ≠ g ∧
      1 < Nat.totient (m * n)) := by
  have hfo : IsOfFinOrder g := orderOf_pos_iff.mp (hg ▸ Nat.mul_pos hm hn)
  have o1 : orderOf (g ^ n) = m := by
    rw [orderOf_pow_of_dvd hn.ne' (hg ▸ dvd_mul_left n m), hg, Nat.mul_div_cancel _ hn]
  have o2 : orderOf (g ^ m) = n := by
    rw [orderOf_pow_of_dvd hm.ne' (hg ▸ dvd_mul_right m n), hg, Nat.mul_div_cancel_left _ hm]
  have hc : Commute (g ^ n) (g ^ m) := (Commute.refl g).pow_pow _ _
  have o3 : orderOf (g ^ n * g ^ m) = m * n := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [o1, o2]; exact hco), o1, o2]
  have gen : ∀ x : G, x ∈ zpowers g → orderOf x = m * n → zpowers x = zpowers g := by
    intro x hx ho
    have : Finite (zpowers g) := hfo.finite_zpowers
    have hle : zpowers x ≤ zpowers g := zpowers_le.mpr hx
    apply SetLike.coe_injective
    apply Set.eq_of_subset_of_ncard_le hle _ (Set.toFinite _)
    change Nat.card (zpowers g) ≤ Nat.card (zpowers x)
    rw [Nat.card_zpowers, Nat.card_zpowers, ho, hg]
  have e5 : g ^ n * g ^ m = g ^ (m + n) := by rw [← pow_add, add_comm]
  have o4 : zpowers (g ^ n * g ^ m) = zpowers g :=
    gen _ (mul_mem (pow_mem (mem_zpowers g) _) (pow_mem (mem_zpowers g) _)) o3
  have iff : g ^ n * g ^ m = g ↔ m = 1 ∨ n = 1 := by
    rw [e5]
    have : g ^ (m + n) = g ↔ (m + n) ≡ 1 [MOD m * n] := by
      conv_lhs => rhs; rw [← pow_one g]
      rw [pow_eq_pow_iff_modEq, hg]
    rw [this]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      have h2m : 2 ≤ m := by omega
      have h2n : 2 ≤ n := by omega
      have hd : m * n ∣ m + n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
      have hlt : m + n - 1 < m * n := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h2m
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2n
        have : (2 + a) * (2 + b) = 4 + 2 * a + 2 * b + a * b := by ring
        omega
      have := Nat.le_of_dvd (by omega) hd
      omega
    · rintro (rfl | rfl)
      · rw [one_mul, add_comm]; exact Nat.add_modEq_left
      · rw [mul_one]; exact Nat.add_modEq_left
  refine ⟨⟨o1, o2⟩, ⟨hc, o3⟩, ⟨o4, e5⟩, ?_, iff, ?_, ?_⟩
  · have : Finite (zpowers g) := hfo.finite_zpowers
    have := Fintype.ofFinite (zpowers g)
    classical
    have hcard : Fintype.card (zpowers g) = m * n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient (dvd_of_eq hcard.symm)
  · intro u v huv
    have z1 : g ^ ((m : ℤ) * n) = 1 := by
      rw [← Nat.cast_mul, zpow_natCast, ← hg, pow_orderOf_eq_one]
    have key : g ^ (v * n) * g ^ (u * m) = g := by
      rw [← zpow_add, add_comm, huv, zpow_one]
    have cop : ∀ (a : ℤ) (k l : ℕ) (x : G), orderOf x = k → IsCoprime a (k : ℤ) →
        orderOf (x ^ a) = k ∧ zpowers (x ^ a) = zpowers x := by
      intro a k l x hx ⟨p, q, hpq⟩
      have back : (x ^ a) ^ p = x := by
        rw [← zpow_mul]
        have : a * p = 1 + (k : ℤ) * (-q) := by linear_combination hpq
        rw [this, zpow_add, zpow_one, zpow_mul, zpow_natCast, ← hx, pow_orderOf_eq_one,
          one_zpow, mul_one]
      have hz : zpowers (x ^ a) = zpowers x := by
        apply le_antisymm
        · exact zpowers_le.mpr (zpow_mem (mem_zpowers x) _)
        · rw [zpowers_le]
          exact mem_zpowers_iff.mpr ⟨p, back⟩
      exact ⟨by rw [← Nat.card_zpowers, hz, Nat.card_zpowers, hx], hz⟩
    have cv : IsCoprime v (m : ℤ) := ⟨n, u, by linear_combination huv⟩
    have cu : IsCoprime u (n : ℤ) := ⟨m, v, by linear_combination huv⟩
    have a1 := cop v m 0 (g ^ n) o1 cv
    have a2 := cop u n 0 (g ^ m) o2 cu
    have p1 : g ^ (v * n) = (g ^ n) ^ v := by rw [mul_comm, zpow_mul, zpow_natCast]
    have p2 : g ^ (u * m) = (g ^ m) ^ u := by rw [mul_comm, zpow_mul, zpow_natCast]
    refine ⟨key, by rw [p1]; exact a1.1, by rw [p2]; exact a2.1, by rw [p1]; exact a1.2,
      by rw [p2]; exact a2.2, ?_⟩
    intro h2m h2n
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2, iff] at key
    omega
  · rintro rfl rfl
    have e7 : g ^ 3 * g ^ 4 = g ^ 7 := by rw [← pow_add]
    refine ⟨e7, e7 ▸ o4, ?_, by decide⟩
    rw [← e7, Ne, iff]; omega

/-- x.grp.foundations.coprime-orders.08.solution -/
theorem coprimeOrders08 :
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → orderOf a = 12 → orderOf b = 18 →
      orderOf (a ^ 3) = 4 ∧ orderOf (b ^ 2) = 9 ∧ Commute (a ^ 3) (b ^ 2) ∧
      orderOf (a ^ 3 * b ^ 2) = 36 ∧ orderOf (a ^ 9 * b ^ 14) = 36 ∧
      (a * b) ^ 12 = b ^ 12 ∧ orderOf (b ^ 12) = 3 ∧ (a * b) ^ 18 = a ^ 18 ∧ a ^ 18 = a ^ 6 ∧
      orderOf (a ^ 6) = 2 ∧ orderOf (a * b) = 36) ∧
    Nat.lcm 12 18 = 36 ∧
    (addOrderOf (3 : ZMod 36) = 12 ∧ addOrderOf (2 : ZMod 36) = 18 ∧
      3 • (3 : ZMod 36) + 2 • (2 : ZMod 36) = 13 ∧ addOrderOf (13 : ZMod 36) = 36 ∧
      (3 : ZMod 36) + 2 = 5 ∧ addOrderOf (5 : ZMod 36) = 36) ∧
    (orderOf (6 : ZMod 31) = 6 ∧ orderOf (29 : ZMod 31) = 10 ∧ (6 : ZMod 31) * 29 = 19 ∧
      orderOf (19 : ZMod 31) = 15 ∧ Nat.lcm 6 10 = 30 ∧
      (6 : ZMod 31) * 29 ^ 2 = 24 ∧ orderOf (24 : ZMod 31) = 30 ∧
      orderOf ((29 : ZMod 31) ^ 2) = 5 ∧
      (6 : ZMod 31) ^ 2 * 29 = 21 ∧ orderOf (21 : ZMod 31) = 30) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro G _ a b hc ha hb
    have oa : ∀ i, orderOf (a ^ i) = 12 / Nat.gcd 12 i := fun i => by
      rw [(orderOf_pos_iff.mp (by omega : 0 < orderOf a)).orderOf_pow, ha]
    have ob : ∀ i, orderOf (b ^ i) = 18 / Nat.gcd 18 i := fun i => by
      rw [(orderOf_pos_iff.mp (by omega : 0 < orderOf b)).orderOf_pow, hb]
    have comb : ∀ i j : ℕ, 12 / Nat.gcd 12 i = 4 → 18 / Nat.gcd 18 j = 9 →
        orderOf (a ^ i * b ^ j) = 36 := by
      intro i j hi hj
      rw [(hc.pow_pow i j).orderOf_mul_eq_mul_orderOf_of_coprime (by
        rw [oa, ob, hi, hj]; decide), oa, ob, hi, hj]
    have e12 : (a * b) ^ 12 = b ^ 12 := by
      rw [hc.mul_pow, ← ha, pow_orderOf_eq_one, one_mul]
    have e18 : (a * b) ^ 18 = a ^ 18 := by
      rw [hc.mul_pow, ← hb, pow_orderOf_eq_one, mul_one]
    have e6 : a ^ 18 = a ^ 6 := by
      rw [show 18 = 12 + 6 from rfl, pow_add, ← ha, pow_orderOf_eq_one, one_mul]
    have o3 : orderOf (b ^ 12) = 3 := by rw [ob]; rfl
    have o2 : orderOf (a ^ 6) = 2 := by rw [oa]; rfl
    have oab : orderOf (a * b) = 36 := by
      have hd : orderOf (a * b) ∣ 36 := by
        have := hc.orderOf_mul_dvd_lcm
        rw [ha, hb] at this
        exact this
      have h12 : ¬ orderOf (a * b) ∣ 12 := by
        intro h
        have : b ^ 12 = 1 := by rw [← e12]; exact orderOf_dvd_iff_pow_eq_one.mp h
        rw [this, orderOf_one] at o3; omega
      have h18 : ¬ orderOf (a * b) ∣ 18 := by
        intro h
        have : a ^ 6 = 1 := by rw [← e6, ← e18]; exact orderOf_dvd_iff_pow_eq_one.mp h
        rw [this, orderOf_one] at o2; omega
      have hmem : orderOf (a * b) ∈ Nat.divisors 36 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
      have key : ∀ d ∈ Nat.divisors 36, ¬ d ∣ 12 → ¬ d ∣ 18 → d = 36 := by decide
      exact key _ hmem h12 h18
    exact ⟨by rw [oa]; rfl, by rw [ob]; rfl, hc.pow_pow _ _, comb 3 2 rfl rfl, comb 9 14 rfl rfl,
      e12, o3, e18, e6, o2, oab⟩
  · have ord : ∀ (x : ZMod 36) (n : ℕ), 0 < n → n • x = 0 → (∀ m < n, 0 < m → m • x ≠ 0) →
        addOrderOf x = n := fun x n h1 h2 h3 => (addOrderOf_eq_iff h1).mpr ⟨h2, h3⟩
    exact ⟨ord _ _ (by norm_num) (by decide) (by decide),
      ord _ _ (by norm_num) (by decide) (by decide), by decide,
      ord _ _ (by norm_num) (by decide) (by decide), by decide,
      ord _ _ (by norm_num) (by decide) (by decide)⟩
  · have ord : ∀ (x : ZMod 31) (n : ℕ), 0 < n → x ^ n = 1 → (∀ m < n, 0 < m → x ^ m ≠ 1) →
        orderOf x = n := fun x n h1 h2 h3 => (orderOf_eq_iff h1).mpr ⟨h2, h3⟩
    exact ⟨ord _ _ (by norm_num) (by decide) (by decide),
      ord _ _ (by norm_num) (by decide) (by decide), by decide,
      ord _ _ (by norm_num) (by decide) (by decide), by decide, by decide,
      ord _ _ (by norm_num) (by decide) (by decide),
      ord _ _ (by norm_num) (by decide) (by decide), by decide,
      ord _ _ (by norm_num) (by decide) (by decide)⟩

/-- x.grp.foundations.coprime-orders.12.solution -/
theorem coprimeOrders12 :
    (∀ (G : Type*) [CommGroup G], Monoid.ExponentExists G →
      ∃ h : G, orderOf h = Monoid.exponent G ∧ (∀ x : G, orderOf x ≤ orderOf h) ∧
        ∀ x : G, orderOf x ∣ orderOf h) ∧
    ((∀ x : Equiv.Perm (Fin 3), orderOf x ≤ 3) ∧ (∃ x : Equiv.Perm (Fin 3), orderOf x = 3) ∧
      (∃ x : Equiv.Perm (Fin 3), orderOf x = 2) ∧ ¬ 2 ∣ 3) := by
  constructor
  · intro G _ hG
    obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent hG
    have hd : ∀ x : G, orderOf x ∣ orderOf g := fun x => hg ▸ Monoid.order_dvd_exponent x
    have hpos : 0 < orderOf g := by
      rw [hg]; exact Nat.pos_of_ne_zero hG.exponent_ne_zero
    exact ⟨g, hg, fun x => Nat.le_of_dvd hpos (hd x), hd⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨?_, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, orderOf_eq_prime (by decide) (by decide)⟩,
      ⟨Equiv.swap 0 1, orderOf_eq_prime (by decide) (by decide)⟩, by decide⟩
    intro x
    have : ∀ y : Equiv.Perm (Fin 3), y ^ 2 = 1 ∨ y ^ 3 = 1 := by decide
    rcases this x with h | h
    · exact le_trans (orderOf_le_of_pow_eq_one two_pos h) (by omega)
    · exact orderOf_le_of_pow_eq_one (by omega) h

end Arche.Lessons.Sol.L1.B47
