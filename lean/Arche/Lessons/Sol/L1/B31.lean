import Mathlib

/-! Certificates for witnesses of false claims about cosets (lane 1, batch 31). -/

namespace Arche.Lessons.Sol.L1.B31

open Equiv

/-- An element of the cyclic subgroup of an involution is `1` or the involution. -/
theorem mem_zpowers_inv {G : Type*} [Group G] {s x : G} (hs : s * s = 1) :
    x ∈ Subgroup.zpowers s ↔ x = 1 ∨ x = s := by
  constructor
  · intro hx
    have h : Subgroup.zpowers s ≤
        { carrier := {y | y = 1 ∨ y = s}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hs]
          inv_mem' := by
            rintro a (rfl | rfl)
            · simp
            · right; exact inv_eq_of_mul_eq_one_left hs } := by
      rw [Subgroup.zpowers_le]; exact Or.inr rfl
    exact h hx
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

theorem card_zpowers_inv {G : Type*} [Group G] {s : G} (hs : s * s = 1) (h1 : s ≠ 1) :
    Nat.card (Subgroup.zpowers s) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact hs) h1

theorem card_s3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem index_s3 {s : Perm (Fin 3)} (hs : s * s = 1) (h1 : s ≠ 1) :
    (Subgroup.zpowers s).index = 3 := by
  have h := Subgroup.card_mul_index (Subgroup.zpowers s)
  rw [card_zpowers_inv hs h1, card_s3] at h
  omega

/-- A group of order at most five is commutative. -/
theorem comm_of_card_le_five {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 5) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G → a * b = b * a := by
    intro hc
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  rcases (show Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 by omega) with h1 | h1 | h1 | h1 | h1
  · have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h1]; rfl)
    exact mul_comm' a b
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact cyc (isCyclic_of_prime_card h1)

/-- `grp.cosets.false-element-of-each-divisor-order.witness` -/
theorem elementOfEachDivisorOrder :
    let a : Perm (Fin 4) := swap 0 1 * swap 2 3;
    let b : Perm (Fin 4) := swap 0 2 * swap 1 3;
    let c : Perm (Fin 4) := swap 0 3 * swap 1 2;
    (∃ V : Subgroup (Perm (Fin 4)), (∀ x, x ∈ V ↔ x = 1 ∨ x = a ∨ x = b ∨ x = c) ∧
      Nat.card V = 4 ∧ (∀ x : V, x ≠ 1 → orderOf x = 2) ∧ (∀ x : V, orderOf x ≠ 4) ∧
      ¬ IsCyclic V) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G → ∃ g : G, orderOf g = d) := by
  intro a b c
  have key : ∃ V : Subgroup (Perm (Fin 4)), (∀ x, x ∈ V ↔ x = 1 ∨ x = a ∨ x = b ∨ x = c) ∧
      Nat.card V = 4 ∧ (∀ x : V, x ≠ 1 → orderOf x = 2) ∧ (∀ x : V, orderOf x ≠ 4) ∧
      ¬ IsCyclic V := by
    let V : Subgroup (Perm (Fin 4)) :=
      { carrier := {x | x = 1 ∨ x = a ∨ x = b ∨ x = c}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq] <;> decide
        inv_mem' := by
          rintro x (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide }
    have hmem : ∀ x, x ∈ V ↔ x = 1 ∨ x = a ∨ x = b ∨ x = c := fun x => Iff.rfl
    have hcard : Nat.card V = 4 := by
      have : (V : Set (Perm (Fin 4))) = (({1, a, b, c} : Finset (Perm (Fin 4))) : Set _) := by
        ext x; simp [V]
      change Nat.card (V : Set (Perm (Fin 4))) = 4
      rw [this, Nat.card_eq_fintype_card]
      simp only [Finset.coe_sort_coe, Fintype.card_coe]
      decide
    have hsq : ∀ x : V, x ^ 2 = 1 := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change x ^ 2 = 1
      rcases (hmem x).1 hx with rfl | rfl | rfl | rfl <;> decide
    have h2 : ∀ x : V, x ≠ 1 → orderOf x = 2 := fun x hx => orderOf_eq_prime (hsq x) hx
    have h4 : ∀ x : V, orderOf x ≠ 4 := by
      intro x h
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (hsq x))
      omega
    refine ⟨V, hmem, hcard, h2, h4, ?_⟩
    intro hc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
    exact h4 g (hg.trans hcard)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨V, _, hcard, _, h4, _⟩ := key
  obtain ⟨g, hg⟩ := h V 4 (by rw [hcard])
  exact h4 g hg

/-- `grp.cosets.false-euler-without-coprime.witness` -/
theorem eulerWithoutCoprime :
    (Nat.totient 4 = 2 ∧ 2 ^ 2 = 4 ∧ 4 ≡ 0 [MOD 4] ∧ (∀ k, 2 ≤ k → 2 ^ k ≡ 0 [MOD 4]) ∧
      (∀ k, 0 < k → ¬ 2 ^ k ≡ 1 [MOD 4])) ∧
    (Nat.totient 6 = 2 ∧ ¬ 2 ^ 2 ≡ 1 [MOD 6]) ∧
    ((∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1) ∧ ¬ IsUnit (2 : ZMod 4) ∧ (2 : ZMod 4) * 1 = 2 ∧
      (2 : ZMod 4) * 3 = 2) ∧
    ¬ (∀ (n a : ℕ), ¬ n ∣ a → a ^ Nat.totient n ≡ 1 [MOD n]) := by
  have h0 : ∀ k, 2 ≤ k → 2 ^ k ≡ 0 [MOD 4] := by
    intro k hk
    exact Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 hk)
  have t4 : Nat.totient 4 = 2 := by decide
  refine ⟨⟨t4, rfl, by decide, h0, ?_⟩, ⟨by decide, by decide⟩,
    ⟨by decide, ?_, by decide, by decide⟩, ?_⟩
  · intro k hk h
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h2
    · exact absurd h (by decide)
    · exact absurd ((h0 k h2).symm.trans h) (by decide)
  · rw [isUnit_iff_exists_inv]; decide
  · intro h
    have := h 4 2 (by decide)
    rw [t4] at this
    exact absurd this (by decide)

/-- `grp.cosets.false-even-order-has-index-two.witness` -/
theorem evenOrderHasIndexTwo :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ H : Subgroup (alternatingGroup (Fin 4)), H.index = 2 →
        Nat.card H = 6 ∧ ∀ x, x ^ 2 ∈ H) ∧
      (Finset.univ.filter (fun x : alternatingGroup (Fin 4) => orderOf (x : Perm (Fin 4)) = 3)).card
        = 8 ∧
      (∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x = (x⁻¹) ^ 2) ∧
      (∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2)) ∧
    (∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → Nat.card G < 12 →
      ∃ H : Subgroup G, H.index = 2) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → ∃ H : Subgroup G, H.index = 2) := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h6 : ∀ H : Subgroup (alternatingGroup (Fin 4)), H.index = 2 →
      Nat.card H = 6 ∧ ∀ x, x ^ 2 ∈ H := by
    intro H hH
    refine ⟨?_, fun x => Subgroup.sq_mem_of_index_two hH x⟩
    have := Subgroup.card_mul_index H
    rw [hH, h12] at this
    omega
  have h3 : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x = (x⁻¹) ^ 2 := by
    intro x hx
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ']; exact hx)
  have hno : ∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2 := by
    intro H hH
    classical
    have hsub : (Finset.univ.image (fun x : alternatingGroup (Fin 4) => x ^ 2)) ⊆
        Finset.univ.filter (· ∈ H) := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h6 H hH).2 x⟩
    have h9 : (Finset.univ.image (fun x : alternatingGroup (Fin 4) => x ^ 2)).card = 9 := by decide
    have := Finset.card_le_card hsub
    rw [h9, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, (h6 H hH).1] at this
    omega
  have hsmall : ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → Nat.card G < 12 →
      ∃ H : Subgroup G, H.index = 2 := by
    intro G _ _ he hlt
    have hpos : 0 < Nat.card G := Nat.card_pos
    have key : ∀ m, Nat.card G = 2 * m → (∃ H : Subgroup G, Nat.card H = m) → 0 < m →
        ∃ H : Subgroup G, H.index = 2 := by
      rintro m hm ⟨H, hH⟩ hm0
      refine ⟨H, ?_⟩
      have := Subgroup.card_mul_index H
      rw [hH, hm, mul_comm 2 m] at this
      exact Nat.eq_of_mul_eq_mul_left hm0 this
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have cauchy : ∀ p : ℕ, [Fact p.Prime] → p ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = p := by
      intro p _ hp
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hp
      exact ⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, hg]⟩
    obtain ⟨k, hk⟩ := he
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl
    · exact key 1 (by omega) ⟨⊥, Subgroup.card_bot⟩ one_pos
    · exact key 2 (by omega) (cauchy 2 (by omega)) two_pos
    · exact key 3 (by omega) (cauchy 3 (by omega)) (by norm_num)
    · refine key 4 (by omega) ?_ (by norm_num)
      obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 2) (by omega)
      exact ⟨H, by rw [hH]; rfl⟩
    · exact key 5 (by omega) (cauchy 5 (by omega)) (by norm_num)
  refine ⟨⟨h12, h6, ?_, h3, hno⟩, hsmall, fun h => ?_⟩
  · have e : (Finset.univ.filter
        (fun x : alternatingGroup (Fin 4) => orderOf (x : Perm (Fin 4)) = 3))
        = Finset.univ.filter (fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1) := by
      apply Finset.filter_congr
      intro x _
      rw [Subgroup.orderOf_coe]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime_iff
    rw [e]; decide
  · obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) (by rw [h12]; decide)
    exact hno H hH

/-- `grp.cosets.false-every-subgroup-normal.witness` -/
theorem everySubgroupNormal :
    let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
    (∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1) ∧
    swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ = (swap 2 1 : Perm (Fin 3)) ∧
    (swap 1 2 : Perm (Fin 3)) ∉ H ∧ ¬ H.Normal ∧
    H.map (MulAut.conj (swap (0 : Fin 3) 2)).toMonoidHom = Subgroup.zpowers (swap 1 2) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ K : Subgroup G, K.Normal) ∧
    ¬ (∀ (G : Type) [Group G] (K : Subgroup G), K.Normal) := by
  intro H
  have hm : ∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have hc : swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ = (swap 2 1 : Perm (Fin 3)) := by decide
  have hn : (swap 1 2 : Perm (Fin 3)) ∉ H := by rw [hm]; decide
  have hN : ¬ H.Normal := by
    intro h
    have := h.conj_mem (swap 0 1) ((hm _).2 (Or.inr rfl)) (swap 0 2)
    rw [hc, swap_comm] at this
    exact hn this
  refine ⟨hm, hc, hn, hN, ?_, ?_, fun h => hN (h _ H)⟩
  · have e : (MulAut.conj (swap (0 : Fin 3) 2)).toMonoidHom (swap 0 1) = swap 1 2 := by
      change swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ = (swap 1 2 : Perm (Fin 3))
      rw [hc, swap_comm]
    rw [MonoidHom.map_zpowers, e]
  · intro G _ _ h K
    refine ⟨fun n hn g => ?_⟩
    rw [comm_of_card_le_five h g n, mul_inv_cancel_right]
    exact hn

/-- `grp.cosets.false-factorisation-needs-normal-factor.witness` -/
theorem factorisationNeedsNormalFactor :
    let D : Subgroup (Perm (Fin 4)) := Subgroup.closure {finRotate 4, swap 0 2};
    let S : Subgroup (Perm (Fin 4)) := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4);
    (∀ g : Perm (Fin 4), ∃ d ∈ D, ∃ s ∈ S, g = d * s) ∧
    S.map (MulAut.conj (swap (2 : Fin 4) 3)).toMonoidHom
      = MulAction.stabilizer (Perm (Fin 4)) (2 : Fin 4) ∧
    MulAction.stabilizer (Perm (Fin 4)) (2 : Fin 4) ≠ S ∧ ¬ S.Normal ∧
    swap 0 2 ∈ D ∧ swap 0 1 * swap 0 2 * (swap 0 1)⁻¹ = (swap 1 2 : Perm (Fin 4)) ∧
    (swap 1 2 : Perm (Fin 4)) ∉ D ∧ ¬ D.Normal ∧
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G), (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) →
      H.Normal ∨ K.Normal) := by
  intro D S
  have hr : finRotate 4 ∈ D := Subgroup.subset_closure (by simp)
  have ht : swap 0 2 ∈ D := Subgroup.subset_closure (by simp)
  have hS : ∀ x : Perm (Fin 4), x ∈ S ↔ x 3 = 3 := fun x => Iff.rfl
  have hcov : ∀ g : Perm (Fin 4), ∃ d ∈ D, ∃ s ∈ S, g = d * s := by
    have dec : ∀ g : Perm (Fin 4), ∃ k : Fin 4, ∃ j : Fin 2,
        (((finRotate 4) ^ (k : ℕ) * (swap 0 2) ^ (j : ℕ))⁻¹ * g : Perm (Fin 4)) 3 = 3 := by decide
    intro g
    obtain ⟨k, j, h⟩ := dec g
    refine ⟨_, mul_mem (pow_mem hr (k : ℕ)) (pow_mem ht (j : ℕ)), _, (hS _).2 h, ?_⟩
    exact (mul_inv_cancel_left _ _).symm
  have hmap : S.map (MulAut.conj (swap (2 : Fin 4) 3)).toMonoidHom
      = MulAction.stabilizer (Perm (Fin 4)) (2 : Fin 4) := by
    have dec : ∀ x : Perm (Fin 4), x 2 = 2 →
        ((swap 2 3)⁻¹ * x * swap 2 3 : Perm (Fin 4)) 3 = 3 := by decide
    have dec2 : ∀ y : Perm (Fin 4), y 3 = 3 →
        (swap 2 3 * y * (swap 2 3)⁻¹ : Perm (Fin 4)) 2 = 2 := by decide
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact dec2 y hy
    · intro hx
      refine ⟨(swap 2 3)⁻¹ * x * swap 2 3, dec x hx, ?_⟩
      change swap 2 3 * ((swap 2 3)⁻¹ * x * swap 2 3) * (swap 2 3)⁻¹ = x
      group
  have hne : MulAction.stabilizer (Perm (Fin 4)) (2 : Fin 4) ≠ S := by
    intro h
    have h1 : (swap 0 3 : Perm (Fin 4)) ∈ MulAction.stabilizer (Perm (Fin 4)) (2 : Fin 4) := by
      change (swap 0 3 : Perm (Fin 4)) 2 = 2
      decide
    rw [h, hS] at h1
    exact absurd h1 (by decide)
  have hSn : ¬ S.Normal := by
    intro h
    apply hne
    rw [← hmap]
    apply le_antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact h.conj_mem y hy _
    · intro x hx
      refine ⟨(swap 2 3)⁻¹ * x * swap 2 3, ?_, ?_⟩
      · have := h.conj_mem x hx (swap 2 3)⁻¹
        rwa [inv_inv] at this
      · change swap 2 3 * ((swap 2 3)⁻¹ * x * swap 2 3) * (swap 2 3)⁻¹ = x
        group
  have hc : swap 0 1 * swap 0 2 * (swap 0 1)⁻¹ = (swap 1 2 : Perm (Fin 4)) := by decide
  have hD : (swap 1 2 : Perm (Fin 4)) ∉ D := by
    intro h
    have hle : D ≤ Subgroup.centralizer {(swap 0 2 * swap 1 3 : Perm (Fin 4))} := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      have d1 : finRotate 4 * (swap 0 2 * swap 1 3) =
          (swap 0 2 * swap 1 3 : Perm (Fin 4)) * finRotate 4 := by decide
      have d2 : swap 0 2 * (swap 0 2 * swap 1 3) =
          (swap 0 2 * swap 1 3 : Perm (Fin 4)) * swap 0 2 := by decide
      rcases hx with rfl | rfl
      exacts [d1, d2]
    have := Subgroup.mem_centralizer_singleton_iff.1 (hle h)
    have d3 : ¬ swap 1 2 * (swap 0 2 * swap 1 3) =
        (swap 0 2 * swap 1 3 : Perm (Fin 4)) * swap 1 2 := by decide
    exact d3 this
  have hDn : ¬ D.Normal := by
    intro h
    have := h.conj_mem _ ht (swap 0 1)
    rw [hc] at this
    exact hD this
  refine ⟨hcov, hmap, hne, hSn, ht, hc, hD, hDn, fun h => ?_⟩
  rcases h _ D S hcov with h' | h'
  exacts [hDn h', hSn h']

/-- The doubling map of `ℚ`. -/
def dbl : Perm ℚ where
  toFun q := 2 * q
  invFun q := q / 2
  left_inv q := by ring
  right_inv q := by ring

/-- A subgroup has index zero if the powers of one element of `G` lie in different cosets. -/
theorem index_zero_of_powers {Γ : Type*} [Group Γ] (G N : Subgroup Γ) (t : Γ) (ht : t ∈ G)
    (h : ∀ m : ℤ, t ^ m ∈ N → m = 0) : (N.subgroupOf G).index = 0 := by
  let f : ℤ → G ⧸ N.subgroupOf G := fun m => QuotientGroup.mk (⟨t, ht⟩ ^ m)
  have inj : Function.Injective f := by
    intro m n e
    have := QuotientGroup.eq.1 e
    rw [Subgroup.mem_subgroupOf] at this
    have e2 : t ^ (-m + n) ∈ N := by
      rw [zpow_add, zpow_neg]
      simpa using this
    have := h _ e2
    omega
  have : Infinite (G ⧸ N.subgroupOf G) := Infinite.of_injective f inj
  exact Subgroup.index_eq_zero_iff_infinite.2 this

/-- `grp.cosets.false-generator-test-without-inverses.witness` -/
theorem generatorTestWithoutInverses :
    (let a : Perm ℚ := dbl;
     let b : Perm ℚ := Equiv.addRight 1;
     let G : Subgroup (Perm ℚ) := Subgroup.closure {a, b};
     let N : Subgroup (Perm ℚ) := Subgroup.zpowers b;
     (∀ q, a q = 2 * q) ∧ (∀ q, b q = q + 1) ∧ N ≤ G ∧
     (∀ q, (a * b * a⁻¹ : Perm ℚ) q = q + 2) ∧ a * b * a⁻¹ = b ^ 2 ∧ a * b * a⁻¹ ∈ N ∧
     b * b * b⁻¹ = b ∧ b ∈ N ∧ (∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧
     (∀ q, (a⁻¹ * b * a : Perm ℚ) q = q + 1 / 2) ∧ a⁻¹ * b * a ∉ N ∧
     ¬ (N.subgroupOf G).Normal ∧ (N : Set (Perm ℚ)).Infinite ∧ (N.subgroupOf G).index = 0 ∧
     a⁻¹ ∉ Submonoid.closure ({a, b} : Set (Perm ℚ))) ∧
    (let σ : Perm ℤ := Equiv.addRight 1;
     let S : Set (Perm ℤ) := {x | ∃ i : ℤ, 0 ≤ i ∧ x = swap i (i + 1)};
     let N : Subgroup (Perm ℤ) := Subgroup.closure S;
     let T : Set (Perm ℤ) := S ∪ {σ};
     let G : Subgroup (Perm ℤ) := Subgroup.closure T;
     (∀ s ∈ S, orderOf s = 2) ∧ N ≤ G ∧ (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N) ∧
     σ⁻¹ * swap 0 1 * σ = swap (-1) 0 ∧ σ⁻¹ * swap 0 1 * σ ∉ N ∧ ¬ (N.subgroupOf G).Normal ∧
     S.Infinite ∧ (N : Set (Perm ℤ)).Infinite ∧ (N.subgroupOf G).index = 0 ∧
     σ⁻¹ ∉ Submonoid.closure T) ∧
    ¬ (∀ (Γ : Type) [Group Γ] (S T : Set Γ),
      (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ Subgroup.closure S) → S ⊆ Subgroup.closure T →
      ((Subgroup.closure S).subgroupOf (Subgroup.closure T)).Normal) := by
  have first :
    (let a : Perm ℚ := dbl;
     let b : Perm ℚ := Equiv.addRight 1;
     let G : Subgroup (Perm ℚ) := Subgroup.closure {a, b};
     let N : Subgroup (Perm ℚ) := Subgroup.zpowers b;
     (∀ q, a q = 2 * q) ∧ (∀ q, b q = q + 1) ∧ N ≤ G ∧
     (∀ q, (a * b * a⁻¹ : Perm ℚ) q = q + 2) ∧ a * b * a⁻¹ = b ^ 2 ∧ a * b * a⁻¹ ∈ N ∧
     b * b * b⁻¹ = b ∧ b ∈ N ∧ (∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧
     (∀ q, (a⁻¹ * b * a : Perm ℚ) q = q + 1 / 2) ∧ a⁻¹ * b * a ∉ N ∧
     ¬ (N.subgroupOf G).Normal ∧ (N : Set (Perm ℚ)).Infinite ∧ (N.subgroupOf G).index = 0 ∧
     a⁻¹ ∉ Submonoid.closure ({a, b} : Set (Perm ℚ))) := by
    intro a b G N
    have haG : a ∈ G := Subgroup.subset_closure (by simp)
    have hbG : b ∈ G := Subgroup.subset_closure (by simp)
    have hbN : b ∈ N := Subgroup.mem_zpowers b
    have hNG : N ≤ G := Subgroup.zpowers_le.2 hbG
    have ha : ∀ q, a q = 2 * q := fun _ => rfl
    have hai : ∀ q, a⁻¹ q = q / 2 := fun _ => rfl
    have hb : ∀ q, b q = q + 1 := fun _ => rfl
    have hbi : ∀ q, b⁻¹ q = q - 1 := fun q => by
      rw [Perm.inv_eq_iff_eq, hb]; ring
    have hbm : ∀ (m : ℤ) (q : ℚ), (b ^ m) q = q + m := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        intro q
        rw [zpow_add_one, Perm.mul_apply, ih, hb]
        push_cast; ring
      | pred n ih =>
        intro q
        rw [zpow_sub_one, Perm.mul_apply, ih, hbi]
        push_cast; ring
    have c1 : ∀ q, (a * b * a⁻¹ : Perm ℚ) q = q + 2 := by
      intro q
      rw [Perm.mul_apply, Perm.mul_apply, hai, hb, ha]; ring
    have c2 : a * b * a⁻¹ = b ^ 2 := by
      ext q
      rw [c1, pow_two, Perm.mul_apply, hb, hb]; ring
    have c3 : a * b * a⁻¹ ∈ N := by rw [c2]; exact pow_mem hbN 2
    have c4 : ∀ q, (a⁻¹ * b * a : Perm ℚ) q = q + 1 / 2 := by
      intro q
      rw [Perm.mul_apply, Perm.mul_apply, ha, hb, hai]; ring
    have c5 : a⁻¹ * b * a ∉ N := by
      intro h
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
      have := congrArg (fun f : Perm ℚ => f 0) hm
      simp only [hbm, c4, zero_add] at this
      have h2 : ((2 * m : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
      have := Int.cast_injective h2
      omega
    have inf : (N : Set (Perm ℚ)).Infinite := by
      have inj : Function.Injective (fun m : ℤ => b ^ m) := by
        intro m n e
        have := congrArg (fun f : Perm ℚ => f 0) e
        simpa [hbm] using this
      exact (Set.infinite_range_of_injective inj).mono (by
        rintro x ⟨m, rfl⟩; exact zpow_mem hbN m)
    have ham : ∀ (m : ℤ) (q : ℚ), (a ^ m) q = 2 ^ m * q := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        intro q
        rw [zpow_add_one, Perm.mul_apply, ih, ha, zpow_add_one₀ two_ne_zero]; ring
      | pred n ih =>
        intro q
        rw [zpow_sub_one, Perm.mul_apply, ih, hai, zpow_sub_one₀ two_ne_zero]; ring
    have idx : (N.subgroupOf G).index = 0 := by
      refine index_zero_of_powers G N a haG fun m hm => ?_
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
      have h0 := congrArg (fun f : Perm ℚ => f 0) hk
      have h1 := congrArg (fun f : Perm ℚ => f 1) hk
      simp only [hbm, ham, mul_zero, zero_add, mul_one] at h0 h1
      rw [h0, add_zero] at h1
      exact (zpow_eq_one_iff_right₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)).1 h1.symm
    have nm : a⁻¹ ∉ Submonoid.closure ({a, b} : Set (Perm ℚ)) := by
      intro h
      have form : ∀ f ∈ Submonoid.closure ({a, b} : Set (Perm ℚ)),
          ∃ (m : ℕ) (β : ℚ), ∀ q, f q = 2 ^ m * q + β := by
        intro f hf
        induction hf using Submonoid.closure_induction with
        | mem x hx =>
          rcases hx with rfl | rfl
          · exact ⟨1, 0, fun q => by rw [ha]; ring⟩
          · exact ⟨0, 1, fun q => by rw [hb]; ring⟩
        | one => exact ⟨0, 0, fun q => by simp⟩
        | mul x y _ _ hx hy =>
          obtain ⟨m, β, hx⟩ := hx
          obtain ⟨n, γ, hy⟩ := hy
          refine ⟨m + n, 2 ^ m * γ + β, fun q => ?_⟩
          rw [Perm.mul_apply, hy, hx, pow_add]; ring
      obtain ⟨m, β, hf⟩ := form _ h
      have h0 := hf 0
      have h1 := hf 1
      rw [hai] at h0 h1
      have : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have e0 : β = 0 := by linarith
      rw [e0] at h1
      linarith
    refine ⟨ha, hb, hNG, c1, c2, c3, mul_inv_cancel_right _ _, hbN, ?_, c4, c5, ?_, inf, idx, nm⟩
    · intro n hn
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      rw [← conj_zpow]; exact zpow_mem c3 m
    · intro h
      have := h.conj_mem ⟨b, hbG⟩ (Subgroup.mem_subgroupOf.2 hbN) ⟨a, haG⟩⁻¹
      rw [Subgroup.mem_subgroupOf] at this
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at this
      exact c5 this
  have second :
    (let σ : Perm ℤ := Equiv.addRight 1;
     let S : Set (Perm ℤ) := {x | ∃ i : ℤ, 0 ≤ i ∧ x = swap i (i + 1)};
     let N : Subgroup (Perm ℤ) := Subgroup.closure S;
     let T : Set (Perm ℤ) := S ∪ {σ};
     let G : Subgroup (Perm ℤ) := Subgroup.closure T;
     (∀ s ∈ S, orderOf s = 2) ∧ N ≤ G ∧ (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N) ∧
     σ⁻¹ * swap 0 1 * σ = swap (-1) 0 ∧ σ⁻¹ * swap 0 1 * σ ∉ N ∧ ¬ (N.subgroupOf G).Normal ∧
     S.Infinite ∧ (N : Set (Perm ℤ)).Infinite ∧ (N.subgroupOf G).index = 0 ∧
     σ⁻¹ ∉ Submonoid.closure T) := by
    intro σ S N T G
    have hσ : ∀ n, σ n = n + 1 := fun _ => rfl
    have hσi : ∀ n, σ⁻¹ n = n - 1 := fun n => by
      rw [Perm.inv_eq_iff_eq, hσ]; ring
    have h01 : swap (0 : ℤ) 1 ∈ S := ⟨0, le_rfl, by simp⟩
    have hSN : S ⊆ N := Subgroup.subset_closure
    have hNG : N ≤ G := Subgroup.closure_mono Set.subset_union_left
    have hσG : σ ∈ G := Subgroup.subset_closure (Or.inr rfl)
    have o2 : ∀ s ∈ S, orderOf s = 2 := by
      rintro s ⟨i, _, rfl⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime (by rw [pow_two]; exact swap_mul_self _ _) ?_
      intro h
      have := congrArg (fun f : Perm ℤ => f i) h
      simp only [swap_apply_left, Perm.one_apply] at this
      omega
    have hyp : ∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N := by
      rintro t (ht | ht) s hs
      · exact mul_mem (mul_mem (hSN ht) (hSN hs)) (inv_mem (hSN ht))
      · rw [Set.mem_singleton_iff] at ht
        subst ht
        obtain ⟨i, hi, rfl⟩ := hs
        rw [← swap_apply_apply]
        exact hSN ⟨i + 1, by omega, by rw [hσ, hσ]⟩
    have ec : σ⁻¹ * swap 0 1 * σ = swap (-1) 0 := by
      have := swap_apply_apply σ⁻¹ (0 : ℤ) 1
      rw [inv_inv, hσi, hσi] at this
      rw [← this]; rfl
    have fixN : ∀ f ∈ N, ∀ n : ℤ, n < 0 → f n = n := by
      intro f hf
      induction hf using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        intro n hn
        exact swap_apply_of_ne_of_ne (by omega) (by omega)
      | one => intro n _; rfl
      | mul x y _ _ hx hy =>
        intro n hn
        rw [Perm.mul_apply, hy n hn, hx n hn]
      | inv x _ hx =>
        intro n hn
        rw [Perm.inv_eq_iff_eq, hx n hn]
    have nc : σ⁻¹ * swap 0 1 * σ ∉ N := by
      intro h
      have := fixN _ h (-1) (by norm_num)
      rw [ec, swap_apply_left] at this
      omega
    have Sinf : S.Infinite := by
      have inj : Function.Injective (fun i : ℕ => swap (i : ℤ) ((i : ℤ) + 1)) := by
        intro i j e
        have h := congrArg (fun f : Perm ℤ => f i) e
        simp only [swap_apply_left] at h
        by_contra hij
        rcases eq_or_ne (i : ℤ) ((j : ℤ) + 1) with h' | h'
        · rw [h', swap_apply_right] at h
          omega
        · rw [swap_apply_of_ne_of_ne (by omega) h'] at h
          omega
      exact (Set.infinite_range_of_injective inj).mono (by
        rintro x ⟨i, rfl⟩; exact ⟨i, Int.natCast_nonneg i, rfl⟩)
    have hσm : ∀ (m : ℤ) (n : ℤ), (σ ^ m) n = n + m := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        intro n
        rw [zpow_add_one, Perm.mul_apply, ih, hσ]; ring
      | pred k ih =>
        intro n
        rw [zpow_sub_one, Perm.mul_apply, ih, hσi]; ring
    have idx : (N.subgroupOf G).index = 0 := by
      refine index_zero_of_powers G N σ hσG fun m hm => ?_
      have := fixN _ hm (-1) (by norm_num)
      rw [hσm] at this
      omega
    have nm : σ⁻¹ ∉ Submonoid.closure T := by
      intro h
      have pos : ∀ f ∈ Submonoid.closure T, ∀ n : ℤ, 0 ≤ n → 0 ≤ f n := by
        intro f hf
        induction hf using Submonoid.closure_induction with
        | mem x hx =>
          intro n hn
          rcases hx with ⟨i, hi, rfl⟩ | hx
          · rw [swap_apply_def]; split_ifs <;> omega
          · rw [Set.mem_singleton_iff] at hx
            rw [hx, hσ]; omega
        | one => intro n hn; exact hn
        | mul x y _ _ hx hy =>
          intro n hn
          exact hx _ (hy n hn)
      have := pos _ h 0 le_rfl
      rw [hσi] at this
      omega
    refine ⟨o2, hNG, hyp, ec, nc, ?_, Sinf, Sinf.mono hSN, idx, nm⟩
    intro h
    have := h.conj_mem ⟨swap 0 1, hNG (hSN h01)⟩ (Subgroup.mem_subgroupOf.2 (hSN h01))
      ⟨σ, hσG⟩⁻¹
    rw [Subgroup.mem_subgroupOf] at this
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at this
    exact nc this
  refine ⟨first, second, fun h => ?_⟩
  obtain ⟨_, hNG, hyp, _, _, nn, _⟩ := second
  exact nn (h _ _ _ hyp (fun x hx => hNG (Subgroup.subset_closure hx)))

/-- `grp.cosets.false-gh-to-hg-well-defined.witness` -/
theorem ghToHgWellDefined :
    let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
    let p : Perm (Fin 3) := swap 0 2;
    let q : Perm (Fin 3) := swap 0 2 * swap 0 1;
    let L : Perm (Fin 3) → Set (Perm (Fin 3)) := fun g => (fun h => g * h) '' (H : Set _);
    let R : Perm (Fin 3) → Set (Perm (Fin 3)) := fun g => (fun h => h * g) '' (H : Set _);
    q = swap 0 1 * swap 1 2 ∧ L p = {p, q} ∧ L q = {p, q} ∧
    R p = {p, swap 0 1 * swap 0 2} ∧ R q = {q, swap 1 2} ∧ R p ≠ R q ∧
    p⁻¹ * q = swap 0 1 ∧ p⁻¹ * q ∈ H ∧ p * q⁻¹ = swap 1 2 ∧ p * q⁻¹ ∉ H ∧
    ¬ ∃ f : Set (Perm (Fin 3)) → Set (Perm (Fin 3)), ∀ g, f (L g) = R g := by
  intro H p q L R
  have hm : ∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have hset : (H : Set (Perm (Fin 3))) = {1, swap 0 1} := by
    ext x; simp [hm]
  have hL : ∀ g, L g = {g, g * swap 0 1} := by
    intro g; simp only [L, hset, Set.image_pair, mul_one]
  have hR : ∀ g, R g = {g, swap 0 1 * g} := by
    intro g; simp only [R, hset, Set.image_pair, one_mul]
  have e1 : p * swap 0 1 = q := rfl
  have e2 : q * swap 0 1 = p := by decide
  have h1 : L p = {p, q} := by rw [hL, e1]
  have h2 : L q = {p, q} := by rw [hL, e2, Set.pair_comm]
  have h4 : R q = {q, swap 1 2} := by
    rw [hR, show swap 0 1 * q = swap 1 2 by decide]
  have hne : R p ≠ R q := by
    intro h
    have : p ∈ R q := by rw [← h, hR]; exact Set.mem_insert _ _
    rw [h4] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact absurd this (by decide)
  have e3 : p⁻¹ * q = swap 0 1 := by decide
  have e4 : p * q⁻¹ = swap 1 2 := by decide
  refine ⟨by decide, h1, h2, hR p, h4, hne, e3, ?_, e4, ?_, ?_⟩
  · rw [e3, hm]; exact Or.inr rfl
  · rw [e4, hm]; decide
  · rintro ⟨f, hf⟩
    apply hne
    rw [← hf p, ← hf q, h1, h2]

/-- `grp.cosets.false-index-of-intersection-is-lcm.witness` -/
theorem indexOfIntersectionIsLcm :
    let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
    let K : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 2);
    H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6 ∧ Nat.lcm 3 3 = 3 ∧
    (∀ x, (∃ h ∈ H, ∃ k ∈ K, x = h * k) ↔
      x = 1 ∨ x = swap 0 1 ∨ x = swap 0 2 ∨ x = swap 0 1 * swap 0 2) ∧
    ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Finset (Perm (Fin 3))).card = 4 ∧
    (¬ ∃ M : Subgroup (Perm (Fin 3)), ∀ x, x ∈ M ↔ ∃ h ∈ H, ∃ k ∈ K, x = h * k) ∧
    (∃ A B : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), A ≠ B ∧ Nat.card A = 2 ∧
      Nat.card B = 2 ∧ (∀ x, ∃ a ∈ A, ∃ b ∈ B, x = a * b) ∧ A.index = 2 ∧ B.index = 2 ∧
      (A ⊓ B).index = 4 ∧ Nat.lcm 2 2 = 2) ∧
    ¬ (∀ (G : Type) [Group G] (A B : Subgroup G), A.index ≠ 0 → B.index ≠ 0 →
      (A ⊓ B).index = Nat.lcm A.index B.index) := by
  intro H K
  have hH : ∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have hK : ∀ x, x ∈ K ↔ x = 1 ∨ x = swap 0 2 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have hbot : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
    rw [hH] at h1; rw [hK] at h2
    rw [Subgroup.mem_bot]
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2
      · rw [h1] at h2; exact absurd h2 (by decide)
  have i1 : H.index = 3 := index_s3 (swap_mul_self _ _) (by decide)
  have i2 : K.index = 3 := index_s3 (swap_mul_self _ _) (by decide)
  have i3 : (H ⊓ K).index = 6 := by rw [hbot, Subgroup.index_bot, card_s3]
  have hHK : ∀ x, (∃ h ∈ H, ∃ k ∈ K, x = h * k) ↔
      x = 1 ∨ x = swap 0 1 ∨ x = swap 0 2 ∨ x = swap 0 1 * swap 0 2 := by
    intro x
    simp only [hH, hK]
    constructor
    · rintro ⟨h, (rfl | rfl), k, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
      · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, by simp⟩
      · exact ⟨1, Or.inl rfl, _, Or.inr rfl, by simp⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩
  have hnot : ¬ ∃ M : Subgroup (Perm (Fin 3)), ∀ x, x ∈ M ↔ ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
    rintro ⟨M, hM⟩
    have a : swap 0 1 ∈ M := (hM _).2 ((hHK _).2 (by simp))
    have b : swap 0 2 ∈ M := (hM _).2 ((hHK _).2 (by simp))
    have := (hHK _).1 ((hM _).1 (mul_mem b a))
    exact absurd this (by decide)
  have v4 : ∃ A B : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), A ≠ B ∧ Nat.card A = 2 ∧
      Nat.card B = 2 ∧ (∀ x, ∃ a ∈ A, ∃ b ∈ B, x = a * b) ∧ A.index = 2 ∧ B.index = 2 ∧
      (A ⊓ B).index = 4 ∧ Nat.lcm 2 2 = 2 := by
    let u : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let v : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    have hu : u * u = 1 := by decide
    have hv : v * v = 1 := by decide
    have hu1 : u ≠ 1 := by decide
    have hv1 : v ≠ 1 := by decide
    have c4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have cu := card_zpowers_inv hu hu1
    have cv := card_zpowers_inv hv hv1
    have iu : (Subgroup.zpowers u).index = 2 := by
      have := Subgroup.card_mul_index (Subgroup.zpowers u)
      rw [cu, c4] at this; omega
    have iv : (Subgroup.zpowers v).index = 2 := by
      have := Subgroup.card_mul_index (Subgroup.zpowers v)
      rw [cv, c4] at this; omega
    have inf : Subgroup.zpowers u ⊓ Subgroup.zpowers v = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
      rw [mem_zpowers_inv hu] at h1
      rw [mem_zpowers_inv hv] at h2
      rw [Subgroup.mem_bot]
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact h2
        · rw [h1] at h2; exact absurd h2 (by decide)
    refine ⟨Subgroup.zpowers u, Subgroup.zpowers v, ?_, cu, cv, ?_, iu, iv, ?_, rfl⟩
    · intro h
      have : u ∈ Subgroup.zpowers v := h ▸ Subgroup.mem_zpowers u
      rw [mem_zpowers_inv hv] at this
      exact absurd this (by decide)
    · have dec : ∀ x : Multiplicative (ZMod 2 × ZMod 2),
          x = 1 * 1 ∨ x = u * 1 ∨ x = 1 * v ∨ x = u * v := by decide
      intro x
      rcases dec x with h | h | h | h
      · exact ⟨1, one_mem _, 1, one_mem _, h⟩
      · exact ⟨u, Subgroup.mem_zpowers _, 1, one_mem _, h⟩
      · exact ⟨1, one_mem _, v, Subgroup.mem_zpowers _, h⟩
      · exact ⟨u, Subgroup.mem_zpowers _, v, Subgroup.mem_zpowers _, h⟩
    · rw [inf, Subgroup.index_bot, c4]
  refine ⟨hbot, i1, i2, i3, by decide, hHK, by decide, hnot, v4, fun h => ?_⟩
  have := h _ H K (by omega) (by omega)
  rw [i1, i2, i3] at this
  exact absurd this (by decide)

/-- `grp.cosets.false-index-of-intersection-is-product.witness` -/
theorem indexOfIntersectionIsProduct :
    let n : ℤ → AddSubgroup ℤ := AddSubgroup.zmultiples;
    ((n 2 ⊓ n 2).index = 2 ∧ (n 2).index * (n 2).index = 4) ∧
    (n 4 ≠ n 6 ∧ (n 4).index = 4 ∧ (n 6).index = 6 ∧ n 4 ⊓ n 6 = n 12 ∧ (n 4 ⊓ n 6).index = 12 ∧
      (12 : ℕ) < 24) ∧
    (n 2 ⊔ n 2 = n 2 ∧ n 2 ≠ ⊤) ∧
    ¬ (∀ (G : Type) [AddGroup G] (A B : AddSubgroup G), A.index ≠ 0 → B.index ≠ 0 →
      (A ⊓ B).index = A.index * B.index) := by
  intro n
  have idx : ∀ m : ℤ, (n m).index = m.natAbs := fun m => Int.index_zmultiples m
  have i22 : (n 2 ⊓ n 2).index = 2 := by rw [inf_idem, idx]; rfl
  have i46 : n 4 ⊓ n 6 = n 12 := by
    ext x
    simp only [n, AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
    omega
  refine ⟨⟨i22, by rw [idx]; rfl⟩, ⟨?_, by rw [idx]; rfl, by rw [idx]; rfl, i46,
    by rw [i46, idx]; rfl, by norm_num⟩, ⟨sup_idem _, ?_⟩, fun h => ?_⟩
  · intro h
    have := congrArg AddSubgroup.index h
    rw [idx, idx] at this
    exact absurd this (by decide)
  · intro h
    have := congrArg AddSubgroup.index h
    rw [idx, AddSubgroup.index_top] at this
    exact absurd this (by decide)
  · have h2 : (n 2).index = 2 := by rw [idx]; rfl
    have := h ℤ (n 2) (n 2) (by omega) (by omega)
    rw [i22, h2] at this
    omega

/-- `grp.cosets.false-index-power-lands.witness` -/
theorem indexPowerLands :
    let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
    let g : Perm (Fin 3) := swap 0 2;
    H.index = 3 ∧ g ^ 3 = g ∧ g ^ 3 ∉ H ∧ g ^ 2 ∈ H ∧ ¬ 2 ∣ 3 ∧
    (∀ k : ℕ, g ^ k ∈ H ↔ 2 ∣ k) ∧
    Set.ncard (Set.range fun j : ℕ => (fun h => g ^ j * h) '' (H : Set (Perm (Fin 3)))) = 2 ∧
    ¬ (∀ (G : Type) [Group G] (K : Subgroup G) (n : ℕ), 0 < n → K.index = n →
      ∀ x : G, x ^ n ∈ K) := by
  intro H g
  have hm : ∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have i3 : H.index = 3 := index_s3 (swap_mul_self _ _) (by decide)
  have g2 : g ^ 2 = 1 := by decide
  have gmod : ∀ k : ℕ, g ^ k = g ^ (k % 2) := fun k => pow_eq_pow_mod k g2
  have g3 : g ^ 3 = g := by rw [gmod]; exact pow_one g
  have hg : g ∉ H := by rw [hm]; decide
  have g3n : g ^ 3 ∉ H := by rw [g3]; exact hg
  have hk : ∀ k : ℕ, g ^ k ∈ H ↔ 2 ∣ k := by
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [gmod, h, pow_zero]
      exact ⟨fun _ => by omega, fun _ => one_mem _⟩
    · rw [gmod, h, pow_one]
      exact ⟨fun x => absurd x hg, fun _ => by omega⟩
  have hcos : Set.ncard (Set.range fun j : ℕ =>
      (fun h => g ^ j * h) '' (H : Set (Perm (Fin 3)))) = 2 := by
    set f := fun j : ℕ => (fun h => g ^ j * h) '' (H : Set (Perm (Fin 3))) with hf
    have fm : ∀ j, f j = f (j % 2) := fun j => by
      change (fun h => g ^ j * h) '' (H : Set (Perm (Fin 3))) = _
      rw [gmod j]
    have hr : Set.range f = {f 0, f 1} := by
      ext s
      constructor
      · rintro ⟨j, rfl⟩
        rcases Nat.mod_two_eq_zero_or_one j with h | h
        · left; rw [fm, h]
        · right; rw [fm j, h]; rfl
      · rintro (rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    rw [hr, Set.ncard_pair]
    intro h
    have : (1 : Perm (Fin 3)) ∈ f 0 := ⟨1, one_mem _, by simp⟩
    rw [h] at this
    obtain ⟨x, hx, e⟩ := this
    rw [pow_one] at e
    have : x = g⁻¹ := eq_inv_of_mul_eq_one_right e
    rw [this] at hx
    exact hg (inv_mem_iff.1 hx)
  refine ⟨i3, g3, g3n, by rw [g2]; exact one_mem _, by omega, hk, hcos, fun h => ?_⟩
  exact g3n (h _ H 3 (by omega) i3 g)

/-- `grp.cosets.false-index-three-meets-subgroup.witness` -/
theorem indexThreeMeetsSubgroup :
    let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
    let K : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 2);
    H.index = 3 ∧ ¬ K ≤ H ∧ K ⊓ H = ⊥ ∧ (K ⊓ H).relIndex K = 2 ∧
    ¬ (∀ (G : Type) [Group G] (A : Subgroup G), A.index = 3 → ∀ B : Subgroup G,
      B ≤ A ∨ (B ⊓ A).relIndex B = 3) := by
  intro H K
  have hH : ∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have hK : ∀ x, x ∈ K ↔ x = 1 ∨ x = swap 0 2 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have i3 : H.index = 3 := index_s3 (swap_mul_self _ _) (by decide)
  have hnle : ¬ K ≤ H := by
    intro h
    have := h (Subgroup.mem_zpowers (swap 0 2))
    rw [hH] at this
    exact absurd this (by decide)
  have hbot : K ⊓ H = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
    rw [hK] at h1; rw [hH] at h2
    rw [Subgroup.mem_bot]
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2
      · rw [h1] at h2; exact absurd h2 (by decide)
  have r2 : (K ⊓ H).relIndex K = 2 := by
    rw [hbot, Subgroup.relIndex_bot_left]
    exact card_zpowers_inv (swap_mul_self _ _) (by decide)
  refine ⟨i3, hnle, hbot, r2, fun h => ?_⟩
  rcases h _ H i3 K with h' | h'
  · exact hnle h'
  · omega

/-- `grp.cosets.false-index-three-normal.witness` -/
theorem indexThreeNormal :
    let K : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1);
    let g : Perm (Fin 3) := swap 0 2;
    let gK : Set (Perm (Fin 3)) := (fun h => g * h) '' (K : Set _);
    let Kg : Set (Perm (Fin 3)) := (fun h => h * g) '' (K : Set _);
    K.index = 3 ∧ gK = {g, g * swap 0 1} ∧ Kg = {g, swap 0 1 * g} ∧
    g * swap 0 1 ≠ swap 0 1 * g ∧
    g * swap 0 1 * g⁻¹ = swap 1 2 ∧ g * swap 0 1 * g⁻¹ ∉ K ∧ ¬ K.Normal ∧
    ((K : Set (Perm (Fin 3)))ᶜ.ncard = 4 ∧
      (∃ x y : Perm (Fin 3), Disjoint ((fun h => x * h) '' (K : Set _))
          ((fun h => y * h) '' (K : Set _)) ∧
        (K : Set (Perm (Fin 3)))ᶜ = (fun h => x * h) '' (K : Set _) ∪
          (fun h => y * h) '' (K : Set _)) ∧
      (∃ x y : Perm (Fin 3), Disjoint ((fun h => h * x) '' (K : Set _))
          ((fun h => h * y) '' (K : Set _)) ∧
        (K : Set (Perm (Fin 3)))ᶜ = (fun h => h * x) '' (K : Set _) ∪
          (fun h => h * y) '' (K : Set _)) ∧
      gK ⊆ (K : Set (Perm (Fin 3)))ᶜ ∧ Kg ⊆ (K : Set (Perm (Fin 3)))ᶜ ∧
      gK.ncard = 2 ∧ Kg.ncard = 2 ∧ gK ≠ Kg) ∧
    g ^ 3 = g ∧ g ^ 3 ∉ K ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ A : Subgroup G, A.Normal) ∧
    ¬ (∀ (G : Type) [Group G] (A : Subgroup G), A.index = 3 → A.Normal) := by
  intro K g gK Kg
  have hm : ∀ x, x ∈ K ↔ x = 1 ∨ x = swap 0 1 := fun x => mem_zpowers_inv (swap_mul_self _ _)
  have hset : (K : Set (Perm (Fin 3))) = {1, swap 0 1} := by
    ext x; simp [hm]
  have i3 : K.index = 3 := index_s3 (swap_mul_self _ _) (by decide)
  have h1 : gK = {g, g * swap 0 1} := by simp only [gK, hset, Set.image_pair, mul_one]
  have h2 : Kg = {g, swap 0 1 * g} := by simp only [Kg, hset, Set.image_pair, one_mul]
  have hne : g * swap 0 1 ≠ swap 0 1 * g := by decide
  have hc : g * swap 0 1 * g⁻¹ = swap 1 2 := by decide
  have hn : g * swap 0 1 * g⁻¹ ∉ K := by rw [hc, hm]; decide
  have hN : ¬ K.Normal := fun h => hn (h.conj_mem _ ((hm _).2 (Or.inr rfl)) g)
  have g3 : g ^ 3 = g := by decide
  have hg : g ∉ K := by rw [hm]; decide
  have part : (K : Set (Perm (Fin 3)))ᶜ.ncard = 4 ∧
      (∃ x y : Perm (Fin 3), Disjoint ((fun h => x * h) '' (K : Set _))
          ((fun h => y * h) '' (K : Set _)) ∧
        (K : Set (Perm (Fin 3)))ᶜ = (fun h => x * h) '' (K : Set _) ∪
          (fun h => y * h) '' (K : Set _)) ∧
      (∃ x y : Perm (Fin 3), Disjoint ((fun h => h * x) '' (K : Set _))
          ((fun h => h * y) '' (K : Set _)) ∧
        (K : Set (Perm (Fin 3)))ᶜ = (fun h => h * x) '' (K : Set _) ∪
          (fun h => h * y) '' (K : Set _)) ∧
      gK ⊆ (K : Set (Perm (Fin 3)))ᶜ ∧ Kg ⊆ (K : Set (Perm (Fin 3)))ᶜ ∧
      gK.ncard = 2 ∧ Kg.ncard = 2 ∧ gK ≠ Kg := by
    have hcompl : (K : Set (Perm (Fin 3)))ᶜ
        = (({1, swap 0 1}ᶜ : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
      rw [hset, Finset.coe_compl, Finset.coe_pair]
    have cl : ∀ x : Perm (Fin 3), (fun h => x * h) '' (K : Set _)
        = (({x, x * swap 0 1} : Finset (Perm (Fin 3))) : Set _) := by
      intro x; simp only [hset, Set.image_pair, mul_one, Finset.coe_pair]
    have cr : ∀ x : Perm (Fin 3), (fun h => h * x) '' (K : Set _)
        = (({x, swap 0 1 * x} : Finset (Perm (Fin 3))) : Set _) := by
      intro x; simp only [hset, Set.image_pair, one_mul, Finset.coe_pair]
    have g1 : gK = (({g, g * swap 0 1} : Finset (Perm (Fin 3))) : Set _) := by
      rw [h1, Finset.coe_pair]
    have g2 : Kg = (({g, swap 0 1 * g} : Finset (Perm (Fin 3))) : Set _) := by
      rw [h2, Finset.coe_pair]
    refine ⟨?_, ⟨swap 0 2, swap 1 2, ?_, ?_⟩, ⟨swap 0 2, swap 1 2, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcompl, Set.ncard_coe_finset]; decide
    · rw [cl, cl, Finset.disjoint_coe]; decide
    · rw [hcompl, cl, cl, ← Finset.coe_union, Finset.coe_inj]; decide
    · rw [cr, cr, Finset.disjoint_coe]; decide
    · rw [hcompl, cr, cr, ← Finset.coe_union, Finset.coe_inj]; decide
    · rw [hcompl, g1, Finset.coe_subset]; decide
    · rw [hcompl, g2, Finset.coe_subset]; decide
    · rw [g1, Set.ncard_coe_finset]; decide
    · rw [g2, Set.ncard_coe_finset]; decide
    · rw [g1, g2, Ne, Finset.coe_inj]; decide
  refine ⟨i3, h1, h2, hne, hc, hn, hN, part, g3, by rw [g3]; exact hg, ?_,
    fun h => hN (h _ K i3)⟩
  intro G _ _ h A
  refine ⟨fun n hn x => ?_⟩
  rw [comm_of_card_le_five (by omega) x n, mul_inv_cancel_right]
  exact hn

/-- `grp.cosets.false-index-two-splits-off.witness` -/
theorem indexTwoSplitsOff :
    let C4 := Multiplicative (ZMod 4);
    let C2 := Multiplicative (ZMod 2);
    (∃ H : Subgroup (Multiplicative (ZMod 4)),
      (∀ x, x ∈ H ↔ x = 1 ∨ x = Multiplicative.ofAdd 2) ∧ H.index = 2 ∧
      (∀ x, x ∉ H ↔ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3) ∧
      (∀ x, x ∉ H → orderOf x = 4) ∧ Nat.card (H × C2) = 4 ∧ (∀ y : H × C2, y ^ 2 = 1) ∧
      ¬ Nonempty (C4 ≃* H × C2)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 → ∀ H : Subgroup G, H.index = 2 →
      Nat.card G = 2 ∧ (∀ g, g ∉ H → orderOf g = 2) ∧ Nonempty (G ≃* H × C2)) ∧
    ((alternatingGroup (Fin 3)).index = 2 ∧
      (∃ g : Perm (Fin 3), g ∉ alternatingGroup (Fin 3) ∧ orderOf g = 2) ∧
      (∀ x y : alternatingGroup (Fin 3) × C2, x * y = y * x) ∧
      (¬ ∀ x y : Perm (Fin 3), x * y = y * x) ∧
      ¬ Nonempty (Perm (Fin 3) ≃* alternatingGroup (Fin 3) × C2)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H.index = 2 →
      (∃ g, g ∉ H ∧ orderOf g = 2) ∧ Nonempty (G ≃* H × C2)) := by
  intro C4 C2
  have c2 : Nat.card C2 = 2 := by
    change Nat.card (Multiplicative (ZMod 2)) = 2
    rw [Nat.card_eq_fintype_card]; rfl
  let t : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  have ht : t * t = 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hm : ∀ x, x ∈ Subgroup.zpowers t ↔ x = 1 ∨ x = t := fun x => mem_zpowers_inv ht
  have cH := card_zpowers_inv ht ht1
  have iH : (Subgroup.zpowers t).index = 2 := by
    have := Subgroup.card_mul_index (Subgroup.zpowers t)
    rw [cH, c4] at this; omega
  have hout : ∀ x, x ∉ Subgroup.zpowers t ↔
      x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3 := by
    intro x
    rw [hm]
    revert x
    decide
  have o4 : ∀ x, x ∉ Subgroup.zpowers t → orderOf x = 4 := by
    intro x hx
    have dec : ∀ x : Multiplicative (ZMod 4),
        x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3 → x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by
      decide
    obtain ⟨a, b⟩ := dec x ((hout x).1 hx)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) a b
  have sqH : ∀ y : Subgroup.zpowers t × C2, y ^ 2 = 1 := by
    rintro ⟨⟨a, ha⟩, b⟩
    have h2 : ∀ b : Multiplicative (ZMod 2), b ^ 2 = 1 := by decide
    refine Prod.ext (Subtype.ext ?_) (h2 b)
    change a ^ 2 = 1
    rcases (hm a).1 ha with rfl | rfl
    · simp
    · rw [pow_two]; exact ht
  have niso : ¬ Nonempty (C4 ≃* Subgroup.zpowers t × C2) := by
    rintro ⟨e⟩
    let x : C4 := Multiplicative.ofAdd (1 : ZMod 4)
    have h1 : e (x ^ 2) = e 1 := by rw [map_pow, map_one]; exact sqH _
    have h2 := e.injective h1
    have dec : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 := by decide
    exact dec h2
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 → ∀ H : Subgroup G,
      H.index = 2 → Nat.card G = 2 ∧ (∀ g, g ∉ H → orderOf g = 2) ∧ Nonempty (G ≃* H × C2) := by
    intro G _ _ hlt H hH
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hmul := Subgroup.card_mul_index H
    rw [hH] at hmul
    have hG : Nat.card G = 2 := by omega
    have hH1 : H = ⊥ := Subgroup.eq_bot_of_card_eq H (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ord : ∀ g, g ∉ H → orderOf g = 2 := by
      intro g hg
      refine orderOf_eq_prime (by rw [← hG]; exact pow_card_eq_one') ?_
      rintro rfl
      exact hg (one_mem _)
    refine ⟨hG, ord, ?_⟩
    have cycG : IsCyclic G := isCyclic_of_prime_card hG
    have cycC : IsCyclic C2 := isCyclic_of_prime_card c2
    have e : G ≃* C2 := mulEquivOfCyclicCardEq (hG.trans c2.symm)
    have : Unique H := by
      rw [hH1]; infer_instance
    exact ⟨e.trans MulEquiv.uniqueProd.symm⟩
  have a3 : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have ex3 : ∃ g : Perm (Fin 3), g ∉ alternatingGroup (Fin 3) ∧ orderOf g = 2 := by
    refine ⟨swap 0 1, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup]; decide
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by decide) (by decide)
  have com : ∀ x y : alternatingGroup (Fin 3) × C2, x * y = y * x := by
    have dec : ∀ a b : Perm (Fin 3), Perm.sign a = 1 → Perm.sign b = 1 → a * b = b * a := by decide
    rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨c, hc⟩, d⟩
    have h2 : ∀ b d : Multiplicative (ZMod 2), b * d = d * b := by decide
    exact Prod.ext (Subtype.ext (dec a c (Perm.mem_alternatingGroup.1 ha)
      (Perm.mem_alternatingGroup.1 hc))) (h2 b d)
  have nc : ¬ ∀ x y : Perm (Fin 3), x * y = y * x := by decide
  have niso3 : ¬ Nonempty (Perm (Fin 3) ≃* alternatingGroup (Fin 3) × C2) := by
    rintro ⟨e⟩
    exact nc fun x y => e.injective (by rw [map_mul, map_mul]; exact com _ _)
  refine ⟨⟨Subgroup.zpowers t, hm, iH, hout, o4, by rw [Nat.card_prod, cH, c2], sqH, niso⟩,
    small, ⟨a3, ex3, com, nc, niso3⟩, fun h => ?_⟩
  exact niso3 (h _ _ a3).2

/-- `grp.cosets.false-index-two-unique.witness` -/
theorem indexTwoUnique :
    {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) | H.index = 2}.ncard = 3 ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 →
      {H : Subgroup G | H.index = 2}.Subsingleton) ∧
    ¬ (∀ (G : Type) [Group G], {H : Subgroup G | H.index = 2}.Subsingleton) := by
  let V := Multiplicative (ZMod 2 × ZMod 2)
  have c4 : Nat.card V = 4 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
    rw [Nat.card_eq_fintype_card]; rfl
  let u : V := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
  let v : V := Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)
  let w : V := Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)
  have all : ∀ x : V, x = 1 ∨ x = u ∨ x = v ∨ x = w := by
    change ∀ x : Multiplicative (ZMod 2 × ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd (1, 0) ∨
      x = Multiplicative.ofAdd (0, 1) ∨ x = Multiplicative.ofAdd (1, 1)
    decide
  have sq : ∀ x : V, x * x = 1 := by
    change ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1
    decide
  have ne : u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    change (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ≠ 1 ∧
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) ≠ 1 ∧
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) ≠ 1 ∧
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ≠ Multiplicative.ofAdd (0, 1) ∧
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ≠ Multiplicative.ofAdd (1, 1) ∧
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) ≠ Multiplicative.ofAdd (1, 1)
    decide
  obtain ⟨u1, v1, w1, uv, uw, vw⟩ := ne
  have idx : ∀ x : V, x ≠ 1 → (Subgroup.zpowers x).index = 2 := by
    intro x hx
    have := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [card_zpowers_inv (sq x) hx, c4] at this
    omega
  have diff : ∀ x y : V, y ≠ 1 → y ≠ x → Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x y hy hyx h
    have : y ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_zpowers y
    rcases (mem_zpowers_inv (sq x)).1 this with h' | h'
    exacts [hy h', hyx h']
  have three : {H : Subgroup V | H.index = 2} =
      {Subgroup.zpowers u, Subgroup.zpowers v, Subgroup.zpowers w} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hc := Subgroup.card_mul_index H
      rw [h, c4] at hc
      have h2 : Nat.card H = 2 := by omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : H ≠ ⊥ := by
        intro hb
        rw [hb, Subgroup.card_bot] at h2
        omega
      obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 this
      have x1' : (x : V) ≠ 1 := fun e => hx (Subtype.ext e)
      have e : Subgroup.zpowers (x : V) = H := by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 x.2)
        rw [card_zpowers_inv (sq _) x1', h2]
      rcases all (x : V) with hx' | hx' | hx' | hx'
      · exact absurd hx' x1'
      · left; rw [← e, hx']
      · right; left; rw [← e, hx']
      · right; right; rw [← e, hx']
    · rintro (rfl | rfl | rfl)
      exacts [idx _ u1, idx _ v1, idx _ w1]
  have card3 : {H : Subgroup V | H.index = 2}.ncard = 3 := by
    rw [three, Set.ncard_insert_of_notMem, Set.ncard_pair (diff v w w1 vw.symm)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨diff u v v1 uv.symm, diff u w w1 uw.symm⟩
  refine ⟨card3, ?_, fun h => ?_⟩
  · intro G _ _ hlt A hA B hB
    have hpos : 0 < Nat.card G := Nat.card_pos
    have a := Subgroup.card_mul_index A
    have b := Subgroup.card_mul_index B
    rw [show A.index = 2 from hA] at a
    rw [show B.index = 2 from hB] at b
    have a1 : A = ⊥ := Subgroup.eq_bot_of_card_eq A (by omega)
    have b1 : B = ⊥ := Subgroup.eq_bot_of_card_eq B (by omega)
    rw [a1, b1]
  · have := Set.ncard_le_one_iff_subsingleton.2 (h V)
    omega

end Arche.Lessons.Sol.L1.B31
