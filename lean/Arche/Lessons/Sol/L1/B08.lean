import Mathlib

/-!
Certificates for witnesses of refuted claims in the foundations cluster.
-/

namespace Arche.Lessons.Sol.L1.B08

/-! ### Squares of a product -/

/-- `grp.foundations.false-square-of-product.witness`. -/
theorem squareOfProduct :
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     (a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
      ((a * b) ^ 2) 0 = 2 ∧ ((a * b) ^ 2) 1 = 0 ∧ ((a * b) ^ 2) 2 = 1 ∧
      (a * b) ^ 2 = (a * b)⁻¹ ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a ^ 2 * b ^ 2 = 1 ∧
       (a * b) ^ 2 ≠ a ^ 2 * b ^ 2) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ b * a = a * b) ∧
    ¬ (∀ (G : Type) [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2) := by
  have key : ((Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2) ^ 2 ≠
      (Equiv.swap (0 : Fin 3) 1) ^ 2 * (Equiv.swap 1 2) ^ 2 := by decide
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, key⟩, ?_, ?_⟩
  · intro G _ a b
    rw [pow_two, pow_two, pow_two]
    constructor
    · intro h
      have h' : a * (b * a) * b = a * (a * b) * b := by
        simpa only [mul_assoc] using h
      exact mul_left_cancel (mul_right_cancel h')
    · intro h
      calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
        _ = a * a * (b * b) := by rw [h]; simp only [mul_assoc]
  · intro h
    exact key (h (Equiv.Perm (Fin 3)) _ _)

/-! ### Same order, not isomorphic -/

theorem cyclic_of_card_le_three (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 3) :
    IsCyclic G := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  rcases this with h1 | h2 | h3
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card h2
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card h3

/-- `grp.foundations.false-same-order-isomorphic.witness`. -/
theorem sameOrderNotIsomorphic :
    Nat.card (Multiplicative (ZMod 4)) = 4 ∧
    Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 ∧
    orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 ∧
    (∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), orderOf x ≠ 4) ∧
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      Nat.card G = Nat.card H → Nat.card G ≤ 3 → Nonempty (G ≃* H)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H], Nat.card G = Nat.card H → Nonempty (G ≃* H)) := by
  have h4 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hsq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
  have hne : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), orderOf x ≠ 4 := by
    intro x hx
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (hsq x))
    omega
  have hiso : ¬ Nonempty (Multiplicative (ZMod 4) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
    rintro ⟨e⟩
    exact hne (e (Multiplicative.ofAdd 1)) (by rw [e.orderOf_eq, h4])
  have c1 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have c2 : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨c1, c2, h4, hne, hiso, ?_, ?_, ?_⟩
  · intro hc
    obtain ⟨g, hg⟩ := hc.exists_ofOrder_eq_natCard
    exact hne g (by rw [hg, c2])
  · intro G H _ _ _ _ h h3
    have := cyclic_of_card_le_three G h3
    have := cyclic_of_card_le_three H (h ▸ h3)
    exact ⟨mulEquivOfCyclicCardEq h⟩
  · intro h
    exact hiso (h _ _ (c1.trans c2.symm))

/-! ### A product-respecting map need not keep orders -/

/-- `grp.foundations.false-product-respecting-map-keeps-orders.witness`. -/
theorem productRespectingMapOrders :
    (∃ f : Multiplicative ℤ →* Multiplicative (ZMod 2),
      (∀ k : ℤ, f (Multiplicative.ofAdd k) = Multiplicative.ofAdd (k : ZMod 2)) ∧
      orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 ∧
      orderOf (f (Multiplicative.ofAdd 1)) = 2 ∧
      f (Multiplicative.ofAdd 2) = f (Multiplicative.ofAdd 0) ∧
      ¬ Function.Injective f) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H) (x : G), orderOf (f x) ∣ orderOf x) ∧
    (∀ e : Multiplicative (ZMod 4) ≃ Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 ∧
      orderOf (e (Multiplicative.ofAdd 1)) ≤ 2) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] (f : G → H),
      (∀ a b, f (a * b) = f a * f b) → ∀ x, orderOf (f x) = orderOf x) := by
  let f : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))
  have hf : ∀ k : ℤ, f (Multiplicative.ofAdd k) = Multiplicative.ofAdd (k : ZMod 2) :=
    fun _ => rfl
  have h1 : orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 := by
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_zero_iff']
    intro n hn h
    simp at h
    omega
  have h2 : orderOf (f (Multiplicative.ofAdd 1)) = 2 := by
    rw [hf, orderOf_ofAdd_eq_addOrderOf, Int.cast_one, ZMod.addOrderOf_one]
  have h3 : f (Multiplicative.ofAdd 2) = f (Multiplicative.ofAdd 0) := by
    rw [hf, hf]; decide
  refine ⟨⟨f, hf, h1, h2, h3, ?_⟩, ?_, ?_, ?_⟩
  · intro hinj
    have := Multiplicative.ofAdd.injective (hinj h3)
    omega
  · intro G H _ _ g x
    exact orderOf_map_dvd g x
  · intro e
    refine ⟨by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one], ?_⟩
    have hsq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (hsq _))
  · intro h
    have := h _ _ f (map_mul f) (Multiplicative.ofAdd 1)
    rw [h1, h2] at this
    exact absurd this (by norm_num)

/-! ### Counting solutions of x ^ m = 1 -/

/-- `grp.foundations.false-solutions-of-x-to-the-m-count-gcd.witness`. -/
theorem solutionsCountGcd :
    (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 ∧
      (∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1) ∧
      Nat.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // x ^ 2 = 1} = 4 ∧
      Nat.gcd 2 4 = 2) ∧
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 ↔
        x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨ x = Equiv.swap 1 2) ∧
      Nat.card {x : Equiv.Perm (Fin 3) // x ^ 2 = 1} = 4 ∧
      Nat.gcd 2 6 = 2) ∧
    Nat.gcd 2 4 ∣ 4 ∧ Nat.gcd 2 6 ∣ 4 ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (m : ℕ),
      Nat.card {x : G // x ^ m = 1} = Nat.gcd m (Nat.card G)) := by
  have c1 : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have c2 : Nat.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // x ^ 2 = 1} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card {x : Equiv.Perm (Fin 3) // x ^ 2 = 1} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨c1, by decide, c2, by decide⟩, ⟨?_, by decide, c3, by decide⟩,
    by decide, by decide, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro h
    have := h (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2
    rw [c2, c1] at this
    exact absurd this (by decide)

/-! ### Totient of a power -/

theorem totient_pow_general (n k : ℕ) (hk : 1 ≤ k) :
    Nat.totient (n ^ k) = n ^ (k - 1) * Nat.totient n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow (by omega : k ≠ 0)]
  have hP : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.eq_of_mul_eq_mul_right hP
  have h1 := Nat.totient_mul_prod_primeFactors (n ^ k)
  rw [Nat.primeFactors_pow n (by omega : k ≠ 0)] at h1
  rw [h1, mul_assoc, Nat.totient_mul_prod_primeFactors n, ← mul_assoc, ← pow_succ]
  congr 2
  omega

/-- `grp.foundations.false-prime-power-formula-for-any-base.witness`. -/
theorem primePowerFormulaAnyBase :
    (Nat.totient (1 ^ 1) = 1 ∧ 1 ^ 1 - 1 ^ (1 - 1) = 0) ∧
    (Nat.totient (4 ^ 1) = 2 ∧ 4 ^ 1 - 4 ^ (1 - 1) = 3) ∧
    (Nat.totient (6 ^ 2) = 12 ∧ 6 ^ 2 - 6 ^ (2 - 1) = 30) ∧
    (Finset.Icc 1 4).filter (fun a => ¬ Nat.Coprime a 4) = {2, 4} ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → Nat.totient (n ^ k) = n ^ (k - 1) * Nat.totient n) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → Nat.totient (p ^ k) = p ^ k - p ^ (k - 1)) ∧
    ¬ (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → Nat.totient (n ^ k) = n ^ k - n ^ (k - 1)) := by
  refine ⟨by decide, by decide, by decide, by decide,
    fun n k _ hk => totient_pow_general n k hk, ?_, ?_⟩
  · intro p k hp hk
    rw [Nat.totient_prime_pow hp (by omega), Nat.mul_sub, mul_one, ← pow_succ]
    congr 2
    omega
  · intro h
    exact absurd (h 1 1 le_rfl le_rfl) (by decide)

/-! ### Same order, not equal or inverse -/

theorem totient_le_two_iff (d : ℕ) (hd : 1 ≤ d) :
    Nat.totient d ≤ 2 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
  constructor
  · intro h
    have key : d ∣ 12 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have h1 : Nat.totient (p ^ k) ≤ 2 :=
        le_trans (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd hpk)) h
      rw [Nat.totient_prime_pow hp hk] at h1
      have hp2 := hp.two_le
      have hp3 : p ≤ 3 := by
        have : 1 * (p - 1) ≤ p ^ (k - 1) * (p - 1) :=
          Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp.pos)
        omega
      have : p = 2 ∨ p = 3 := by omega
      rcases this with rfl | rfl
      · have : k ≤ 2 := by
          by_contra hc
          have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k <;> norm_num
      · have : k ≤ 1 := by
          by_contra hc
          have : 3 ^ 1 ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k
        norm_num
    have hle : d ≤ 12 := Nat.le_of_dvd (by norm_num) key
    interval_cases d <;> revert h <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- `grp.foundations.false-same-order-same-power.witness`. -/
theorem sameOrderSamePower :
    (let g : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
     orderOf (g ^ (1 : ℤ)) = 5 ∧ orderOf (g ^ (2 : ℤ)) = 5 ∧
       g ^ (1 : ℤ) ≠ g ^ (2 : ℤ) ∧ g ^ (1 : ℤ) ≠ g ^ (-2 : ℤ) ∧
       g ^ (2 : ℤ) = Multiplicative.ofAdd 2 ∧ (-1 : ZMod 5) = 4 ∧ (2 : ZMod 5) ≠ 4) ∧
    (∀ (G : Type*) [Group G] (x y : G), 0 < orderOf x → y ∈ Subgroup.zpowers x →
      orderOf y = orderOf x → Subgroup.zpowers y = Subgroup.zpowers x) ∧
    (∀ (G : Type*) [Group G] (g : G) (j k : ℤ), 0 < orderOf g →
      orderOf (g ^ j) = orderOf (g ^ k) →
      Subgroup.zpowers (g ^ j) = Subgroup.zpowers (g ^ k)) ∧
    (∀ (G : Type*) [Group G] (g : G), 0 < orderOf g →
      Nat.card {x : G // x ∈ Subgroup.zpowers g ∧ orderOf x = orderOf g} =
        Nat.totient (orderOf g)) ∧
    (∀ d : ℕ, 1 ≤ d → (Nat.totient d ≤ 2 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)) ∧
    (let a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
     let b : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
     orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = 2 ∧
       Subgroup.zpowers a ≠ Subgroup.zpowers b ∧
       Subgroup.zpowers a ≠ Subgroup.zpowers (a * b) ∧
       Subgroup.zpowers b ≠ Subgroup.zpowers (a * b)) ∧
    ¬ (∀ (G : Type) [Group G] (g : G) (j k : ℤ), orderOf (g ^ j) = orderOf (g ^ k) →
      g ^ j = g ^ k ∨ g ^ j = g ^ (-k)) := by
  have o5 : ∀ x : Multiplicative (ZMod 5), x ^ 5 = 1 → x ≠ 1 → orderOf x = 5 :=
    fun x h h' => by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime h h'
  have h1 : orderOf ((Multiplicative.ofAdd (1 : ZMod 5)) ^ (1 : ℤ)) = 5 :=
    o5 _ (by decide) (by decide)
  have h2 : orderOf ((Multiplicative.ofAdd (1 : ZMod 5)) ^ (2 : ℤ)) = 5 :=
    o5 _ (by decide) (by decide)
  refine ⟨⟨h1, h2, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_,
    totient_le_two_iff, ?_, ?_⟩
  · intro G _ x y hx hy h
    have : Finite (Subgroup.zpowers x) := (orderOf_pos_iff.1 hx).finite_zpowers
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le.2 hy
    · rw [Nat.card_zpowers, Nat.card_zpowers, h]
  · intro G _ g j k hg h
    have : Finite (Subgroup.zpowers g) := (orderOf_pos_iff.1 hg).finite_zpowers
    have : Fintype (Subgroup.zpowers g) := Fintype.ofFinite _
    classical
    let x : Subgroup.zpowers g := ⟨g ^ j, Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) j⟩
    let y : Subgroup.zpowers g := ⟨g ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) k⟩
    have hxy : orderOf x = orderOf y := by
      rw [← Subgroup.orderOf_coe x, ← Subgroup.orderOf_coe y]; exact h
    have hd : 0 < orderOf x := orderOf_pos x
    have hsub : (Subgroup.zpowers x : Set (Subgroup.zpowers g)).toFinset ⊆
        Finset.univ.filter (fun a => a ^ orderOf x = 1) := by
      intro a ha
      rw [Set.mem_toFinset] at ha
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_of_mem_zpowers ha)⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Set.toFinset_card]
      simp only [SetLike.coe_sort_coe, Fintype.card_zpowers]
      exact IsCyclic.card_pow_eq_one_le hd)
    have hy : y ∈ Subgroup.zpowers x := by
      have : y ∈ Finset.univ.filter (fun a : Subgroup.zpowers g => a ^ orderOf x = 1) := by
        rw [Finset.mem_filter, hxy]
        exact ⟨Finset.mem_univ _, pow_orderOf_eq_one y⟩
      rw [← heq, Set.mem_toFinset] at this
      exact this
    have hmem : g ^ k ∈ Subgroup.zpowers (g ^ j) := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hy
      exact Subgroup.mem_zpowers_iff.2 ⟨m, congrArg Subtype.val hm⟩
    have : Finite (Subgroup.zpowers (g ^ j)) :=
      ((orderOf_pos_iff.1 hg).zpow).finite_zpowers
    refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hmem) ?_).symm
    rw [Nat.card_zpowers, Nat.card_zpowers, h]
  · intro G _ g hg
    have hfin : IsOfFinOrder g := orderOf_pos_iff.1 hg
    have : Finite (Subgroup.zpowers g) := hfin.finite_zpowers
    have : Fintype (Subgroup.zpowers g) := Fintype.ofFinite _
    classical
    have hc : Fintype.card (Subgroup.zpowers g) = orderOf g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    have := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers g)
      (d := orderOf g) (by rw [hc])
    rw [← this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x => x ∈ Subgroup.zpowers g) (fun x => orderOf x = orderOf g)).symm.trans
      (Equiv.subtypeEquivRight fun x => ?_))
    exact (Subgroup.orderOf_coe x) ▸ Iff.rfl
  · intro a b
    have o2 : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ≠ 1 → orderOf x = 2 := by
      intro x hx
      have hsq : ∀ y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), y ^ 2 = 1 := by decide
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (hsq x) hx
    have ne : ∀ x y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 →
        y ≠ 1 → y ≠ x → Subgroup.zpowers x ≠ Subgroup.zpowers y := by
      intro x y hx h1 h2 h
      have hy : y ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_zpowers y
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hy
      have hx2 : x ^ (2 : ℤ) = 1 := by exact_mod_cast hx
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, zpow_mul, hx2, one_zpow] at hn
        exact h1 hn.symm
      · rw [zpow_add, zpow_mul, hx2, one_zpow, one_mul, zpow_one] at hn
        exact h2 hn.symm
    exact ⟨o2 a (by decide), o2 b (by decide), o2 (a * b) (by decide),
      ne a b (by decide) (by decide) (by decide),
      ne a (a * b) (by decide) (by decide) (by decide),
      ne b (a * b) (by decide) (by decide) (by decide)⟩
  · intro h
    have := h (Multiplicative (ZMod 5)) (Multiplicative.ofAdd 1) 1 2 (h1.trans h2.symm)
    revert this
    decide

/-! ### Prime exponents do not suffice for cyclicity -/

theorem cyclic_of_card_lt_eight (G : Type*) [Group G] [Finite G] (h : Nat.card G < 8)
    (H : ∀ p : ℕ, p.Prime → Nat.card {x : G // x ^ p = 1} ≤ p) : IsCyclic G := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G ≤ 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 ∨ Nat.card G = 6 ∨
      Nat.card G = 7 := by omega
  rcases this with h3 | h4 | h5 | h6 | h7
  · exact cyclic_of_card_le_three G h3
  · by_contra hc
    have hsq : ∀ x : G, x ^ 2 = 1 := by
      intro x
      have hd : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x
        rwa [h4] at this
      obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      apply orderOf_dvd_iff_pow_eq_one.1
      have hk2 : k ≠ 2 := by
        rintro rfl
        exact hc (isCyclic_of_orderOf_eq_card x (by rw [hk', h4]; rfl))
      rw [hk']
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    have := H 2 Nat.prime_two
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hsq), h4] at this
    omega
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact isCyclic_of_prime_card h5
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h6]; norm_num)
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; norm_num)
    have ht2 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
    have ht1 : t ≠ 1 := by
      intro h
      rw [h, orderOf_one] at ht
      omega
    have hconj : (a * t * a⁻¹) = t := by
      by_contra hne
      have hc2 : (a * t * a⁻¹) ^ 2 = 1 := by rw [conj_pow, ht2]; group
      have hc1 : a * t * a⁻¹ ≠ 1 := by
        intro h
        exact ht1 (conj_eq_one_iff.1 h)
      let f : Fin 3 → {x : G // x ^ 2 = 1} :=
        ![⟨1, one_pow 2⟩, ⟨t, ht2⟩, ⟨a * t * a⁻¹, hc2⟩]
      have hf : Function.Injective f := by
        intro i j hij
        have := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd this.symm ht1
          | exact absurd this ht1
          | exact absurd this.symm hc1
          | exact absurd this hc1
          | exact absurd this.symm hne
          | exact absurd this hne
      have := Nat.card_le_card_of_injective f hf
      rw [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at this
      have := H 2 Nat.prime_two
      omega
    have hcomm : Commute a t := by
      have := congrArg (· * a) hconj
      simpa [mul_assoc, Commute, SemiconjBy] using this
    have ho : orderOf (a * t) = 6 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, ht]; decide), ha, ht]
    exact isCyclic_of_orderOf_eq_card (a * t) (by rw [ho, h6])
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact isCyclic_of_prime_card h7

/-- `grp.foundations.false-prime-exponents-suffice.witness`. -/
theorem primeExponentsSuffice :
    (Nat.card (QuaternionGroup 2) = 8 ∧
      (∀ x : QuaternionGroup 2, x ^ 2 = 1 ↔ x = 1 ∨ x = QuaternionGroup.a 2) ∧
      Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} = 2 ∧
      (∀ p : ℕ, p.Prime → Odd p → ∀ x : QuaternionGroup 2, x ^ p = 1 → x = 1) ∧
      (∀ x : QuaternionGroup 2, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4) ∧
      (∀ p : ℕ, p.Prime → Nat.card {x : QuaternionGroup 2 // x ^ p = 1} ≤ p) ∧
      Nat.card {x : QuaternionGroup 2 // x ^ 4 = 1} = 8 ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧
      Nat.card {x : QuaternionGroup 2 // orderOf x = 4} = 6 ∧ Nat.totient 4 = 2 ∧
      (∀ x : QuaternionGroup 2, x ^ (8 / 2) = 1) ∧
      (∃! H : Subgroup (QuaternionGroup 2), Nat.card H = 2) ∧
      (∀ p : ℕ, p.Prime → ∀ H K : Subgroup (QuaternionGroup 2),
        Nat.card H = p → Nat.card K = p → H = K) ∧
      (∃ H K L : Subgroup (QuaternionGroup 2), H ≠ K ∧ H ≠ L ∧ K ≠ L ∧
        ∀ M : Subgroup (QuaternionGroup 2), Nat.card M = 4 ↔ M = H ∨ M = K ∨ M = L)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 →
      (∀ p : ℕ, p.Prime → Nat.card {x : G // x ^ p = 1} ≤ p) → IsCyclic G) ∧
    Nat.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // x ^ 2 = 1} = 4 ∧
    Nat.card {x : Equiv.Perm (Fin 3) // x ^ 2 = 1} = 4 ∧
    Nat.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 4) // x ^ 2 = 1} = 4 ∧
    Nat.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) //
      x ^ 2 = 1} = 8 ∧
    Nat.card {x : DihedralGroup 4 // x ^ 2 = 1} = 6 ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
      (∀ p : ℕ, p.Prime → Nat.card {x : G // x ^ p = 1} ≤ p) → IsCyclic G) := by
  have c8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have s2 : ∀ x : QuaternionGroup 2, x ^ 2 = 1 ↔ x = 1 ∨ x = QuaternionGroup.a 2 := by decide
  have c2 : Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have s4 : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
  have sodd : ∀ p : ℕ, p.Prime → Odd p → ∀ x : QuaternionGroup 2, x ^ p = 1 → x = 1 := by
    intro p _ hp x hx
    obtain ⟨m, rfl⟩ := hp
    have h2 : x ^ (4 * m) = 1 := by rw [pow_mul, s4, one_pow]
    have h4 : (x ^ (2 * m + 1)) ^ 2 = x ^ 2 := by
      rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring, pow_add, h2, one_mul]
    rw [hx, one_pow] at h4
    have h5 : x ^ (2 * m) = 1 := by rw [pow_mul, ← h4, one_pow]
    rwa [pow_succ, h5, one_mul] at hx
  have ords : ∀ x : QuaternionGroup 2, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 := by
    intro x
    have hd : orderOf x ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (s4 x)
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    rw [hk']
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have prop : ∀ p : ℕ, p.Prime → Nat.card {x : QuaternionGroup 2 // x ^ p = 1} ≤ p := by
    intro p hp
    rcases hp.eq_two_or_odd' with rfl | h
    · exact c2.le
    · have : Subsingleton {x : QuaternionGroup 2 // x ^ p = 1} :=
        ⟨fun x y => Subtype.ext ((sodd p hp h _ x.2).trans (sodd p hp h _ y.2).symm)⟩
      exact le_trans (Finite.card_le_one_iff_subsingleton.2 this) hp.one_lt.le
  have c4 : Nat.card {x : QuaternionGroup 2 // x ^ 4 = 1} = 8 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv s4), c8]
  have nc : ¬ IsCyclic (QuaternionGroup 2) := by
    intro hc
    obtain ⟨g, hg⟩ := hc.exists_ofOrder_eq_natCard
    rcases ords g with h | h | h <;> omega
  have o4 : ∀ x : QuaternionGroup 2, x ^ 2 ≠ 1 → orderOf x = 4 := by
    intro x hx
    rcases ords x with h | h | h
    · rw [orderOf_eq_one_iff] at h
      exact absurd (by rw [h, one_pow]) hx
    · have h2 := pow_orderOf_eq_one x
      rw [h] at h2
      exact absurd h2 hx
    · exact h
  have o4' : ∀ x : QuaternionGroup 2, orderOf x = 4 ↔ x ^ 2 ≠ 1 := by
    intro x
    refine ⟨fun h h2 => ?_, o4 x⟩
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
    omega
  have c6 : Nat.card {x : QuaternionGroup 2 // orderOf x = 4} = 6 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight o4'), Nat.card_eq_fintype_card]
    decide
  have sub2 : ∃! H : Subgroup (QuaternionGroup 2), Nat.card H = 2 := by
    have key : ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 2 →
        H = Subgroup.zpowers (QuaternionGroup.a 2) := by
      intro H hH
      have hle : H ≤ Subgroup.zpowers (QuaternionGroup.a 2) := by
        intro x hx
        have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
        rw [hH] at h1
        have h2 : x ^ 2 = 1 := by simpa using congrArg Subtype.val h1
        rcases (s2 x).1 h2 with rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [Nat.card_zpowers, hH]
      exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (by decide))
    refine ⟨Subgroup.zpowers (QuaternionGroup.a 2), ?_, key⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change Nat.card (Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) = 2
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have sub4 : ∃ H K L : Subgroup (QuaternionGroup 2), H ≠ K ∧ H ≠ L ∧ K ≠ L ∧
      ∀ M : Subgroup (QuaternionGroup 2), Nat.card M = 4 ↔ M = H ∨ M = K ∨ M = L := by
    have mem : ∀ x y : QuaternionGroup 2, y ∈ Subgroup.zpowers x →
        y = 1 ∨ y = x ∨ y = x ^ 2 ∨ y = x ^ 3 := by
      intro x y hy
      have hf : IsOfFinOrder x := isOfFinOrder_of_finite x
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (hf.mem_zpowers_iff_mem_range_orderOf.1 hy)
      rw [Finset.mem_range] at hn
      have : orderOf x ≤ 4 := by rcases ords x with h | h | h <;> omega
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl (pow_zero x)
      · exact Or.inr (Or.inl (pow_one x))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have ne : ∀ x y : QuaternionGroup 2, y ≠ 1 → y ≠ x → y ≠ x ^ 2 → y ≠ x ^ 3 →
        Subgroup.zpowers x ≠ Subgroup.zpowers y := by
      intro x y h1 h2 h3 h4 h
      rcases mem x y (h ▸ Subgroup.mem_zpowers y) with h' | h' | h' | h'
      exacts [h1 h', h2 h', h3 h', h4 h']
    have card4 : ∀ x : QuaternionGroup 2, x ^ 2 ≠ 1 → Nat.card (Subgroup.zpowers x) = 4 := by
      intro x hx
      rw [Nat.card_zpowers]
      exact o4 x hx
    refine ⟨Subgroup.zpowers (QuaternionGroup.a 1), Subgroup.zpowers (QuaternionGroup.xa 0),
      Subgroup.zpowers (QuaternionGroup.xa 1),
      ne _ _ (by decide) (by decide) (by decide) (by decide),
      ne _ _ (by decide) (by decide) (by decide) (by decide),
      ne _ _ (by decide) (by decide) (by decide) (by decide), fun M => ⟨?_, ?_⟩⟩
    · intro hM
      have : ∃ x ∈ M, x ^ 2 ≠ 1 := by
        by_contra hc
        push Not at hc
        have hf : Function.Injective (fun x : M => (⟨x.1, hc x.1 x.2⟩ :
            {x : QuaternionGroup 2 // x ^ 2 = 1})) := by
          intro u v huv
          exact Subtype.ext (Subtype.mk.inj huv)
        have := Nat.card_le_card_of_injective _ hf
        omega
      obtain ⟨x, hxM, hx⟩ := this
      have hM' : M = Subgroup.zpowers x := by
        symm
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hxM)
        rw [card4 x hx, hM]
      have cl : ∀ x : QuaternionGroup 2, x ^ 2 ≠ 1 →
          (x = .a 1 ∨ x = (.a 1)⁻¹) ∨ (x = .xa 0 ∨ x = (.xa 0)⁻¹) ∨
            (x = .xa 1 ∨ x = (.xa 1)⁻¹) := by decide
      rcases cl x hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
        (try simp only [Subgroup.zpowers_inv] at hM') <;> simp [hM']
    · rintro (rfl | rfl | rfl) <;> exact card4 _ (by decide)
  have subp : ∀ p : ℕ, p.Prime → ∀ H K : Subgroup (QuaternionGroup 2),
      Nat.card H = p → Nat.card K = p → H = K := by
    intro p hp H K hH hK
    have hd : p ∣ 2 ^ 3 := by
      have := H.card_subgroup_dvd_card
      rwa [hH, c8] at this
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd)
    rw [h2] at hH hK
    exact sub2.unique hH hK
  refine ⟨⟨c8, s2, c2, sodd, ords, prop, c4, nc, c6, by decide, fun x => s4 x, sub2, subp, sub4⟩,
    fun G _ _ h H => cyclic_of_card_lt_eight G h H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · intro h
    exact nc (h _ prop)

/-! ### Squares need not form a subgroup -/

/-- Every group of order less than 12 has its squares forming a subgroup. -/
theorem squares_subgroup_of_card_lt_twelve (G : Type*) [Group G] [Finite G]
    (h : Nat.card G < 12) : ∃ H : Subgroup G, (H : Set G) = {x | ∃ y, y ^ 2 = x} := by
  have ofComm : (∀ a b : G, a * b = b * a) →
      ∃ H : Subgroup G, (H : Set G) = {x | ∃ y, y ^ 2 = x} := by
    intro hc
    exact ⟨{ carrier := {x | ∃ y, y ^ 2 = x}
             one_mem' := ⟨1, one_pow 2⟩
             mul_mem' := by
               rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
               exact ⟨a * b, (show Commute a b from hc a b).mul_pow 2⟩
             inv_mem' := by
               rintro _ ⟨a, rfl⟩
               exact ⟨a⁻¹, inv_pow a 2⟩ }, rfl⟩
  have ofCyc : IsCyclic G → ∃ H : Subgroup G, (H : Set G) = {x | ∃ y, y ^ 2 = x} := by
    intro _
    exact ofComm (fun a b => (IsCyclic.commGroup (α := G)).mul_comm a b)
  have ofSq : ∀ p : ℕ, p.Prime → Nat.card G = p ^ 2 →
      ∃ H : Subgroup G, (H : Set G) = {x | ∃ y, y ^ 2 = x} := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hc
    exact ofComm (fun a b => this.is_comm.comm a b)
  have ofTwo : ∀ p : ℕ, p.Prime → Odd p → Nat.card G = 2 * p →
      ∃ H : Subgroup G, (H : Set G) = {x | ∃ y, y ^ 2 = x} := by
    intro p hp hodd hc
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hc]; exact dvd_mul_left p 2)
    have hi : (Subgroup.zpowers a).index = 2 := by
      have := (Subgroup.zpowers a).card_mul_index
      rw [Nat.card_zpowers, ha, hc, mul_comm 2 p] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    refine ⟨Subgroup.zpowers a, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      obtain ⟨m, hm⟩ := hodd
      refine ⟨a ^ (n * (m + 1)), ?_⟩
      have h1 : a ^ (p : ℤ) = 1 := by rw [zpow_natCast, ← ha, pow_orderOf_eq_one]
      rw [← zpow_natCast, ← zpow_mul,
        show n * ((m : ℤ) + 1) * ((2 : ℕ) : ℤ) = n + (p : ℤ) * n by rw [hm]; push_cast; ring,
        zpow_add, zpow_mul a (p : ℤ) n, h1, one_zpow, mul_one]
    · rintro _ ⟨y, rfl⟩
      exact Subgroup.sq_mem_of_index_two hi y
  have h0 : 0 < Nat.card G := Nat.card_pos
  have cyc1 : Nat.card G ≤ 3 → IsCyclic G := cyclic_of_card_le_three G
  have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → IsCyclic G := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    exact isCyclic_of_prime_card hc
  have : Nat.card G ≤ 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 ∨ Nat.card G = 6 ∨
      Nat.card G = 7 ∨ Nat.card G = 8 ∨ Nat.card G = 9 ∨ Nat.card G = 10 ∨
      Nat.card G = 11 := by omega
  rcases this with h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact ofCyc (cyc1 h3)
  · exact ofSq 2 Nat.prime_two h4
  · exact ofCyc (prime 5 (by norm_num) h5)
  · exact ofTwo 3 Nat.prime_three (by decide) h6
  · exact ofCyc (prime 7 (by norm_num) h7)
  · by_cases hc : ∀ a b : G, a * b = b * a
    · exact ofComm hc
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hG : IsPGroup 2 G := IsPGroup.of_card (n := 3) h8
    have : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).1 (by omega)
    have hZ := hG.center_nontrivial
    have hZ1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.2 hZ
    have hmul := (Subgroup.center G).card_mul_index
    have hidx : (Subgroup.center G).index = Nat.card (G ⧸ Subgroup.center G) := rfl
    have hnc : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
      intro _
      exact hc (fun a b => (commGroupOfCyclicCenterQuotient
        (QuotientGroup.mk' (Subgroup.center G))
        (by rw [QuotientGroup.ker_mk'])).mul_comm a b)
    have hq4 : Nat.card (G ⧸ Subgroup.center G) = 4 := by
      have hd : Nat.card (Subgroup.center G) ∣ 2 ^ 3 := by
        have := (Subgroup.center G).card_subgroup_dvd_card
        rwa [h8] at this
      obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      rw [hk', h8, hidx] at hmul
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact absurd (isCyclic_of_prime_card (p := 2) (by omega)) hnc
      · have : Nat.card (G ⧸ Subgroup.center G) = 1 := by omega
        have : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.1 this).1
        exact absurd (isCyclic_of_subsingleton (α := G ⧸ Subgroup.center G)) hnc
    have hZ2 : Nat.card (Subgroup.center G) = 2 := by
      rw [← hidx] at hq4
      rw [hq4, h8] at hmul
      omega
    have hsqZ : ∀ x : G, x ^ 2 ∈ Subgroup.center G := by
      intro x
      have hd : orderOf (QuotientGroup.mk' (Subgroup.center G) x) ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard (QuotientGroup.mk' (Subgroup.center G) x)
        rwa [hq4] at this
      obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      have hk2 : k ≠ 2 := by
        rintro rfl
        exact hnc (isCyclic_of_orderOf_eq_card _ (by rw [hk', hq4]; rfl))
      have : (QuotientGroup.mk' (Subgroup.center G) x) ^ 2 = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.1
        rw [hk']
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      rw [← map_pow] at this
      exact (QuotientGroup.eq_one_iff _).1 this
    by_cases hs : ∀ x : G, x ^ 2 = 1
    · refine ⟨⊥, Set.Subset.antisymm ?_ ?_⟩
      · intro x hx
        rw [Subgroup.coe_bot, Set.mem_singleton_iff] at hx
        exact ⟨1, by rw [one_pow, hx]⟩
      · rintro _ ⟨y, rfl⟩
        simp [hs y]
    push Not at hs
    obtain ⟨s, hs⟩ := hs
    refine ⟨Subgroup.center G, Set.Subset.antisymm ?_ ?_⟩
    · intro z hz
      by_cases h1 : z = 1
      · exact ⟨1, by rw [one_pow, h1]⟩
      have huniq : ∀ u v : Subgroup.center G, u ≠ 1 → v ≠ 1 → u = v := by
        intro u v hu hv
        obtain ⟨w, hw, hw'⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center G)).1 hZ2
        exact (hw' u hu).trans (hw' v hv).symm
      have := huniq ⟨z, hz⟩ ⟨s ^ 2, hsqZ s⟩ (fun h => h1 (congrArg Subtype.val h))
        (fun h => hs (congrArg Subtype.val h))
      exact ⟨s, (congrArg Subtype.val this).symm⟩
    · rintro _ ⟨y, rfl⟩
      exact hsqZ y
  · exact ofSq 3 Nat.prime_three h9
  · exact ofTwo 5 (by norm_num) (by decide) h10
  · exact ofCyc (prime 11 (by norm_num) h11)

/-- `grp.foundations.false-squares-form-subgroup.witness`. -/
theorem squaresFormSubgroup :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ x : alternatingGroup (Fin 4), (∃ y, y ^ 2 = x) ↔ x ^ 3 = 1) ∧
      (∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → (x⁻¹) ^ 2 = x) ∧
      (∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1) ∧
      Nat.card {x : alternatingGroup (Fin 4) // x ^ 2 = 1} = 4 ∧
      Nat.card {x : alternatingGroup (Fin 4) // ∃ y, y ^ 2 = x} = 9 ∧
      (c[(0 : Fin 4), 1, 2] * c[0, 1, 3] = Equiv.swap 0 2 * Equiv.swap 1 3) ∧
      (¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), (H : Set (alternatingGroup (Fin 4))) = {x | ∃ y, y ^ 2 = x}) ∧
      ¬ (9 ∣ 12) ∧
      (c[(0 : Fin 4), 2, 1] ^ 2 = c[0, 1, 2] ∧ c[(0 : Fin 4), 3, 1] ^ 2 = c[0, 1, 3] ∧
        c[(0 : Fin 4), 2, 1] * c[0, 3, 1] = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
        (c[(0 : Fin 4), 2, 1] * c[0, 3, 1]) ^ 2 = 1 ∧
        ¬ ∃ y ∈ alternatingGroup (Fin 4),
          y ^ 2 = c[(0 : Fin 4), 2, 1] ^ 2 * c[0, 3, 1] ^ 2)) ∧
    (let a : QuaternionGroup 3 := .a 1
     let x : QuaternionGroup 3 := .xa 0
     Nat.card (QuaternionGroup 3) = 12 ∧ orderOf a = 6 ∧ x ^ 2 = a ^ 3 ∧
       x * a * x⁻¹ = a⁻¹ ∧
       (∀ z : QuaternionGroup 3, ∃ k : Fin 6, z = a ^ (k : ℕ) ∨ z = a ^ (k : ℕ) * x) ∧
       (∀ z : QuaternionGroup 3, (∃ y, y ^ 2 = z) ↔
         z = 1 ∨ z = a ^ 2 ∨ z = a ^ 3 ∨ z = a ^ 4) ∧
       Nat.card {z : QuaternionGroup 3 // ∃ y, y ^ 2 = z} = 4 ∧ 4 ∣ 12 ∧
       a ^ 2 * a ^ 3 = a ^ 5 ∧ (¬ ∃ y, y ^ 2 = a ^ 5) ∧
       ¬ ∃ H : Subgroup (QuaternionGroup 3), (H : Set (QuaternionGroup 3)) = {z | ∃ y, y ^ 2 = z}) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 12 →
      ∃ H : Subgroup G, (H : Set G) = {x : G | ∃ y : G, y ^ 2 = x}) ∧
    (∀ z : Equiv.Perm (Fin 3), (∃ y, y ^ 2 = z) ↔
      z = 1 ∨ z = c[0, 1, 2] ∨ z = c[0, 2, 1]) ∧
    (∀ z : DihedralGroup 4, (∃ y, y ^ 2 = z) ↔ z = 1 ∨ z = .r 2) ∧
    (∀ z : QuaternionGroup 2, (∃ y, y ^ 2 = z) ↔ z = 1 ∨ z = .a 2) ∧
    (∀ z : DihedralGroup 5, (∃ y, y ^ 2 = z) ↔ ∃ k : ZMod 5, z = .r k) ∧
    ¬ (∀ (G : Type) [Group G], ∃ H : Subgroup G, (H : Set G) = {x : G | ∃ y : G, y ^ 2 = x}) := by
  have c12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have sq : ∀ x : alternatingGroup (Fin 4), (∃ y, y ^ 2 = x) ↔ x ^ 3 = 1 := by decide
  have c9 : Nat.card {x : alternatingGroup (Fin 4) // ∃ y, y ^ 2 = x} = 9 := by
    rw [Nat.card_eq_fintype_card]; decide
  have nA : ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)),
      (H : Set (alternatingGroup (Fin 4))) = {x | ∃ y, y ^ 2 = x} := by
    rintro ⟨H, hH⟩
    have h9 : Nat.card H = 9 := by
      rw [← c9]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [← SetLike.mem_coe, hH]; rfl)
    have := H.card_subgroup_dvd_card
    rw [h9, c12] at this
    exact absurd this (by decide)
  have sqD : ∀ z : QuaternionGroup 3, (∃ y, y ^ 2 = z) ↔
      z = 1 ∨ z = (QuaternionGroup.a 1) ^ 2 ∨ z = (QuaternionGroup.a 1) ^ 3 ∨
        z = (QuaternionGroup.a 1) ^ 4 := by decide
  have n5 : ¬ ∃ y : QuaternionGroup 3, y ^ 2 = (QuaternionGroup.a 1) ^ 5 := by decide
  have m5 : (QuaternionGroup.a 1 : QuaternionGroup 3) ^ 2 * (QuaternionGroup.a 1) ^ 3 =
      (QuaternionGroup.a 1) ^ 5 := by decide
  refine ⟨⟨c12, sq, by decide, by decide, ?_, c9, by decide, nA, by decide,
      by decide, by decide, by decide, by decide, ?_⟩,
    ⟨?_, ?_, by decide, by decide, by decide, sqD, ?_, by decide, m5, n5, ?_⟩,
    fun G _ _ h => squares_subgroup_of_card_lt_twelve G h,
    by decide, by decide, by decide, by decide, fun h => nA (h _)⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · have key : ∀ y : Equiv.Perm (Fin 4), Equiv.Perm.sign y = 1 →
        y ^ 2 ≠ c[(0 : Fin 4), 2, 1] ^ 2 * c[0, 3, 1] ^ 2 := by decide
    rintro ⟨y, hy, h⟩
    exact key y (Equiv.Perm.mem_alternatingGroup.1 hy) h
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · exact QuaternionGroup.orderOf_a_one
  · rw [Nat.card_eq_fintype_card]; decide
  · rintro ⟨H, hH⟩
    have mem : ∀ z, z ∈ H ↔ ∃ y, y ^ 2 = z := fun z => by rw [← SetLike.mem_coe, hH]; rfl
    have h2 := (mem _).2 ((sqD _).2 (Or.inr (Or.inl rfl)))
    have h3 := (mem _).2 ((sqD _).2 (Or.inr (Or.inr (Or.inl rfl))))
    have := H.mul_mem h2 h3
    rw [m5, mem] at this
    exact n5 this

/-! ### Subgroups of finitely generated groups -/

/-- `grp.foundations.false-subgroups-of-finitely-generated-are-finitely-generated.witness`. -/
theorem subgroupsOfFinitelyGenerated :
    (let t : Equiv.Perm ℤ := Equiv.addRight 1
     let s : Equiv.Perm ℤ := Equiv.swap 0 1
     let τ : ℤ → Equiv.Perm ℤ := fun k => Equiv.swap k (k + 1)
     let G : Subgroup (Equiv.Perm ℤ) := Subgroup.closure {s, t}
     let N : Subgroup (Equiv.Perm ℤ) := Subgroup.closure (Set.range τ)
     (∀ n, t n = n + 1) ∧ Group.FG G ∧ (∀ k : ℤ, t ^ k * s * t ^ (-k) = τ k) ∧
       N ≤ G ∧ ¬ Subgroup.FG N ∧ s = τ 0 ∧ s ∈ N ∧ t ∉ N ∧ (∀ n, t n ≠ n) ∧
       (∀ f ∈ N, {n | f n ≠ n}.Finite) ∧ (N.subgroupOf G).index = 0) ∧
    ¬ (∀ (G : Type) [Group G] [Group.FG G] (H : Subgroup G), Subgroup.FG H) := by
  have hconj : ∀ k : ℤ, (Equiv.addRight (1 : ℤ)) ^ k * Equiv.swap (0 : ℤ) 1 *
      (Equiv.addRight (1 : ℤ)) ^ (-k) = Equiv.swap k (k + 1) := by
    intro k
    have hp : ∀ m n : ℤ, ((Equiv.addRight (1 : ℤ)) ^ m) n = n + m := by
      intro m n
      rw [Equiv.zsmul_addRight]
      simp
    ext n
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp, hp]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  let t : Equiv.Perm ℤ := Equiv.addRight 1
  let s : Equiv.Perm ℤ := Equiv.swap 0 1
  let τ : ℤ → Equiv.Perm ℤ := fun k => Equiv.swap k (k + 1)
  let G : Subgroup (Equiv.Perm ℤ) := Subgroup.closure {s, t}
  let N : Subgroup (Equiv.Perm ℤ) := Subgroup.closure (Set.range τ)
  have hsG : s ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have htG : t ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hNG : N ≤ G := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨k, rfl⟩
    change Equiv.swap k (k + 1) ∈ G
    rw [← hconj k]
    exact mul_mem (mul_mem (zpow_mem htG k) hsG) (zpow_mem htG (-k))
  have hτN : ∀ k, τ k ∈ N := fun k => Subgroup.subset_closure ⟨k, rfl⟩
  let P : ℕ → Subgroup (Equiv.Perm ℤ) := fun M =>
    { carrier := {f | ∀ n : ℤ, (M : ℤ) < |n| → f n = n}
      one_mem' := fun n _ => rfl
      mul_mem' := fun {f g} hf hg n hn => by
        rw [Equiv.Perm.mul_apply, hg n hn, hf n hn]
      inv_mem' := fun {f} hf n hn => by
        rw [Equiv.Perm.inv_eq_iff_eq, hf n hn] }
  have hPmono : Monotone P := by
    intro a b hab f hf n hn
    exact hf n (lt_of_le_of_lt (by exact_mod_cast hab) hn)
  have hτP : ∀ k : ℤ, τ k ∈ P (k.natAbs + 1) := by
    intro k n hn
    push_cast at hn
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> subst h <;> revert hn <;>
      simp only [abs_eq_max_neg] <;> omega
  have hNP : ∀ f ∈ N, ∃ M, f ∈ P M := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact ⟨_, hτP k⟩
    | one => exact ⟨0, one_mem _⟩
    | mul f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨max a b, mul_mem (hPmono (le_max_left a b) ha) (hPmono (le_max_right a b) hb)⟩
    | inv f _ hf =>
      obtain ⟨a, ha⟩ := hf
      exact ⟨a, inv_mem ha⟩
  have hfin : ∀ f ∈ N, {n | f n ≠ n}.Finite := by
    intro f hf
    obtain ⟨M, hM⟩ := hNP f hf
    refine (Set.finite_Icc (-(M : ℤ)) M).subset ?_
    intro n hn
    by_contra hc
    refine hn (hM n ?_)
    rw [Set.mem_Icc, ← abs_le] at hc
    exact not_le.1 hc
  have hmove : ∀ m : ℤ, m ≠ 0 → t ^ m ∉ N := by
    intro m hm h
    have hall : {n : ℤ | (t ^ m) n ≠ n} = Set.univ := by
      refine Set.eq_univ_of_forall fun n => ?_
      change ((Equiv.addRight (1 : ℤ)) ^ m) n ≠ n
      rw [Equiv.zsmul_addRight]
      simpa using hm
    have := hfin _ h
    rw [hall] at this
    exact Set.infinite_univ this
  have hFG : ¬ Subgroup.FG N := by
    intro hfg
    obtain ⟨S, hF, hS⟩ := (Subgroup.fg_iff N).1 hfg
    obtain ⟨F, rfl⟩ := hS.exists_finset_coe
    have hF' : ∀ F' : Finset (Equiv.Perm ℤ), (∀ f ∈ F', f ∈ N) → ∃ M, ∀ f ∈ F', f ∈ P M := by
      intro F'
      classical
      induction F' using Finset.induction with
      | empty => exact fun _ => ⟨0, by simp⟩
      | insert a F' _ ih =>
        intro h
        obtain ⟨M, hM⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
        obtain ⟨K, hK⟩ := hNP a (h a (Finset.mem_insert_self _ _))
        refine ⟨max M K, fun f hf => ?_⟩
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hPmono (le_max_right M K) hK
        · exact hPmono (le_max_left M K) (hM f hf)
    obtain ⟨M, hM⟩ := hF' F (fun f hf => hF ▸ Subgroup.subset_closure hf)
    have hle : N ≤ P M := hF ▸ (Subgroup.closure_le _).2 hM
    have h1 := hle (hτN ((M : ℤ) + 1)) ((M : ℤ) + 1)
      (by rw [abs_of_nonneg (by positivity)]; omega)
    change Equiv.swap ((M : ℤ) + 1) ((M : ℤ) + 1 + 1) ((M : ℤ) + 1) = (M : ℤ) + 1 at h1
    rw [Equiv.swap_apply_left] at h1
    omega
  have hGfg : Group.FG G := by
    exact (Group.fg_iff_subgroup_fg G).2
      ((Subgroup.fg_iff G).2 ⟨{s, t}, rfl, Set.toFinite _⟩)
  have hidx : (N.subgroupOf G).index = 0 := by
    have : Infinite (G ⧸ N.subgroupOf G) := by
      refine Infinite.of_injective (fun m : ℤ => ((⟨t ^ m, zpow_mem htG m⟩ : G) :
        G ⧸ N.subgroupOf G)) ?_
      intro a b hab
      rw [QuotientGroup.eq] at hab
      have h' : (t ^ a)⁻¹ * t ^ b ∈ N := hab
      rw [← zpow_neg, ← zpow_add] at h'
      by_contra hne
      exact hmove (-a + b) (by omega) h'
    exact Nat.card_eq_zero_of_infinite
  refine ⟨⟨fun n => rfl, hGfg, hconj, hNG, hFG, rfl, hτN 0, ?_, ?_, hfin, hidx⟩, ?_⟩
  · simpa using hmove 1 one_ne_zero
  · intro n
    change n + 1 ≠ n
    omega
  · intro h
    have := h G (N.subgroupOf G)
    have h2 := (Group.fg_iff_subgroup_fg _).2 this
    have h3 : Group.FG N := Group.fg_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe hNG).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hNG).surjective
    exact hFG ((Group.fg_iff_subgroup_fg N).1 h3)

/-! ### Subgroups of the rationals -/

/-- `grp.foundations.false-subgroups-of-q-are-multiples.witness`. -/
theorem subgroupsOfRationals :
    (∀ r : ℚ, (⊤ : AddSubgroup ℚ) ≠ AddSubgroup.zmultiples r) ∧
    (∃ D : AddSubgroup ℚ, (∀ x : ℚ, x ∈ D ↔ ∃ (m : ℤ) (j : ℕ), x = m / 2 ^ j) ∧ D ≠ ⊤ ∧
      (∀ r : ℚ, D ≠ AddSubgroup.zmultiples r) ∧
      (∀ x ∈ D, 0 < x → x / 2 ∈ D ∧ 0 < x / 2 ∧ x / 2 < x) ∧ ¬ AddSubgroup.FG D) ∧
    (∀ H : AddSubgroup ℚ, AddSubgroup.FG H → ∃ r : ℚ, 0 ≤ r ∧ H = AddSubgroup.zmultiples r) ∧
    ¬ (AddGroup.FG ℚ) ∧
    ¬ (∀ H : AddSubgroup ℚ, ∃ r : ℚ, 0 ≤ r ∧ H = AddSubgroup.zmultiples r) := by
  have half : ∀ (H : AddSubgroup ℚ) (r : ℚ), H = AddSubgroup.zmultiples r → r ≠ 0 →
      r / 2 ∉ H := by
    intro H r hH hr h
    rw [hH, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul] at hk
    have h2 : (2 * k : ℚ) = 1 := by
      apply mul_right_cancel₀ hr
      linear_combination 2 * hk
    have : 2 * k = 1 := by exact_mod_cast h2
    omega
  have top : ∀ r : ℚ, (⊤ : AddSubgroup ℚ) ≠ AddSubgroup.zmultiples r := by
    intro r h
    have hr : r ≠ 0 := by
      rintro rfl
      rw [AddSubgroup.zmultiples_zero_eq_bot] at h
      have : (1 : ℚ) ∈ (⊥ : AddSubgroup ℚ) := h ▸ AddSubgroup.mem_top _
      simp at this
    exact half _ r h hr (AddSubgroup.mem_top _)
  let D : AddSubgroup ℚ :=
    { carrier := {x | ∃ (m : ℤ) (j : ℕ), x = m / 2 ^ j}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨m, j, rfl⟩ ⟨m', j', rfl⟩
        refine ⟨m * 2 ^ j' + m' * 2 ^ j, j + j', ?_⟩
        push_cast
        rw [pow_add]
        field_simp
      neg_mem' := by
        rintro _ ⟨m, j, rfl⟩
        exact ⟨-m, j, by push_cast; ring⟩ }
  have hD : ∀ x : ℚ, x ∈ D ↔ ∃ (m : ℤ) (j : ℕ), x = m / 2 ^ j := fun x => Iff.rfl
  have halfD : ∀ x ∈ D, x / 2 ∈ D := by
    intro x hx
    obtain ⟨m, j, rfl⟩ := (hD _).1 hx
    exact (hD _).2 ⟨m, j + 1, by rw [pow_succ]; ring⟩
  have oneD : (1 : ℚ) ∈ D := (hD _).2 ⟨1, 0, by simp⟩
  have Dne : ∀ r : ℚ, D ≠ AddSubgroup.zmultiples r := by
    intro r h
    have hr : r ≠ 0 := by
      rintro rfl
      rw [AddSubgroup.zmultiples_zero_eq_bot] at h
      have : (1 : ℚ) ∈ (⊥ : AddSubgroup ℚ) := h ▸ oneD
      simp at this
    exact half D r h hr (halfD r (h ▸ AddSubgroup.mem_zmultiples r))
  have Dtop : D ≠ ⊤ := by
    intro h
    have h3 : (1 / 3 : ℚ) ∈ D := h ▸ AddSubgroup.mem_top _
    obtain ⟨m, j, hm⟩ := (hD _).1 h3
    rw [div_eq_div_iff (by norm_num) (by positivity), one_mul] at hm
    have : (2 : ℤ) ^ j = m * 3 := by exact_mod_cast hm
    have h3' : (3 : ℤ) ∣ 2 ^ j := ⟨m, by rw [this, mul_comm]⟩
    have := Int.Prime.dvd_pow' Nat.prime_three h3'
    omega
  have fg : ∀ H : AddSubgroup ℚ, AddSubgroup.FG H → ∃ r : ℚ, 0 ≤ r ∧ H = AddSubgroup.zmultiples r := by
    intro H hfg
    obtain ⟨S, hF, hS⟩ := (AddSubgroup.fg_iff H).1 hfg
    obtain ⟨F, rfl⟩ := hS.exists_finset_coe
    let q : ℕ := ∏ x ∈ F, x.den
    have hq : (q : ℚ) ≠ 0 := by
      have : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => x.den_nz
      exact_mod_cast this
    let φ : ℤ →+ ℚ := (AddMonoidHom.mulRight (q : ℚ)⁻¹).comp (Int.castAddHom ℚ)
    have hφ : ∀ n : ℤ, φ n = n * (q : ℚ)⁻¹ := fun n => rfl
    have hle : H ≤ φ.range := by
      rw [← hF, AddSubgroup.closure_le]
      intro x hx
      obtain ⟨c, hc⟩ : x.den ∣ q := Finset.dvd_prod_of_mem _ hx
      refine ⟨x.num * c, ?_⟩
      rw [hφ]
      have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      rw [← div_eq_mul_inv, div_eq_iff hq]
      conv_rhs => rw [← Rat.num_div_den x, hc]
      push_cast
      field_simp
    obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).1
      (inferInstance : IsAddCyclic (H.comap φ))
    have hH : H = AddSubgroup.zmultiples (φ a) := by
      rw [← AddMonoidHom.map_zmultiples, ha, AddSubgroup.map_comap_eq_self hle]
    refine ⟨|φ a|, abs_nonneg _, ?_⟩
    rcases abs_choice (φ a) with h | h
    · rw [h]; exact hH
    · rw [h, AddSubgroup.zmultiples_neg]; exact hH
  refine ⟨top, ⟨D, hD, Dtop, Dne, ?_, ?_⟩, fg, ?_, ?_⟩
  · intro x hx h0
    exact ⟨halfD x hx, by linarith, by linarith⟩
  · intro h
    obtain ⟨r, _, hr⟩ := fg D h
    exact Dne r hr
  · intro h
    have htop : AddSubgroup.FG (⊤ : AddSubgroup ℚ) := AddGroup.fg_def.1 h
    obtain ⟨r, _, hr⟩ := fg ⊤ htop
    exact top r hr
  · intro h
    obtain ⟨r, _, hr⟩ := h ⊤
    exact top r hr

end Arche.Lessons.Sol.L1.B08
