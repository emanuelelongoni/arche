import Mathlib

/-! Worked solutions of the exercises on Lagrange's theorem (`x.grp.cosets.lagrange.02` to `.15`). -/

namespace Arche.Lessons.Sol.L1.B41

open Equiv

universe u

/-- `x.grp.cosets.lagrange.02.solution` -/
theorem powers_modulo :
    (Nat.Prime 13 ∧ ¬ 13 ∣ 5 ∧ 5 ^ 12 % 13 = 1 ∧ 5 ^ 2026 % 13 = 5 ^ 10 % 13 ∧
      5 ^ 2 % 13 = 12 ∧ 5 ^ 2026 % 13 = 12) ∧
    (Nat.gcd 3 10 = 1 ∧ Nat.totient 10 = 4 ∧ 3 ^ 4 % 10 = 1 ∧ 3 ^ 2026 % 10 = 9) ∧
    (Nat.gcd 7 40 = 1 ∧ Nat.totient 40 = 16 ∧ 7 ^ 16 % 40 = 1 ∧ (7 * 7 ^ 15) % 40 = 1 ∧
      7 ^ 4 % 40 = 1 ∧ 7 ^ 15 % 40 = 23 ∧ 7 * 23 = 4 * 40 + 1 ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ 39 → ((7 * x) % 40 = 1 ↔ x = 23)) ∧
      (∀ m : ℕ, 7 ^ (4 * m + 3) % 40 = 23) ∧
      (∀ k < 3, 7 ^ k % 40 ≠ 23) ∧ Nat.totient 40 - 1 = 15) := by
  have t10 : Nat.totient 10 = 4 := by decide
  have t40 : Nat.totient 40 = 16 := by decide
  refine ⟨⟨by norm_num, by decide, by norm_num, by decide +kernel, by norm_num, by decide +kernel⟩,
    ⟨by decide, t10, by norm_num, by decide +kernel⟩,
    ⟨by norm_num, t40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
      ?_, by rw [t40]⟩⟩
  · intro x h1 h2
    constructor
    · intro h; omega
    · rintro rfl; rfl
  · intro m
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · intro k hk
    interval_cases k <;> norm_num

/-- `x.grp.cosets.lagrange.03.solution` -/
theorem missing_step {G : Type u} [Group G] (p : ℕ) (hp : p.Prime) (g : G)
    (hg : orderOf g = p ^ 2) :
    (g ^ p) ^ p = 1 ∧ g ^ p ≠ 1 ∧ orderOf (g ^ p) = p ∧
      Nat.card (Subgroup.zpowers (g ^ p)) = p := by
  have h1 : (g ^ p) ^ p = 1 := by
    rw [← pow_mul, ← sq, ← hg, pow_orderOf_eq_one]
  have h2 : g ^ p ≠ 1 := by
    refine pow_ne_one_of_lt_orderOf hp.ne_zero ?_
    rw [hg, sq]
    exact lt_mul_left hp.pos hp.one_lt
  have : Fact p.Prime := ⟨hp⟩
  have h3 : orderOf (g ^ p) = p := orderOf_eq_prime h1 h2
  exact ⟨h1, h2, h3, by rw [Nat.card_zpowers, h3]⟩

theorem meet_prime {G : Type u} [Group G] {p : ℕ} (hp : p.Prime) (P Q : Subgroup G)
    (hP : Nat.card P = p) (hQ : Nat.card Q = p) (hne : P ≠ Q) : P ⊓ Q = ⊥ := by
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; exact hp.ne_zero)
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact hp.ne_zero)
  have hd : Nat.card (P ⊓ Q : Subgroup G) ∣ p := hP ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · exact Subgroup.card_eq_one.1 h
  · have e1 : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hP])
    have e2 : P ⊓ Q = Q := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, hQ])
    exact absurd (e1.symm.trans e2) hne

theorem gen_of_mem {G : Type u} [Group G] {p : ℕ} (hp : p.Prime) (P : Subgroup G)
    (hP : Nat.card P = p) (x : G) (hx : x ∈ P) (h1 : x ≠ 1) :
    Subgroup.zpowers x = P ∧ orderOf x = p := by
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; exact hp.ne_zero)
  have hle : Subgroup.zpowers x ≤ P := Subgroup.zpowers_le.2 hx
  have hd : orderOf x ∣ p := by
    rw [← Nat.card_zpowers, ← hP]; exact Subgroup.card_dvd_of_le hle
  have ho : orderOf x = p := by
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) h1
    · exact h
  exact ⟨Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, ho, hP]), ho⟩

theorem count_prime_order {G : Type u} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card {x : G // orderOf x = p} = (p - 1) * Nat.card {P : Subgroup G // Nat.card P = p} := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Subgroup G)
  let f : {x : G // orderOf x = p} → {P : Subgroup G // Nat.card P = p} :=
    fun x => ⟨Subgroup.zpowers x.1, by rw [Nat.card_zpowers, x.2]⟩
  have fib : ∀ P, Fintype.card {x // f x = P} = p - 1 := by
    intro P
    have e : {x // f x = P} ≃ {y : P.1 // y ≠ 1} :=
      { toFun := fun x => ⟨⟨x.1.1, by
            have h : Subgroup.zpowers x.1.1 = P.1 := congrArg Subtype.val x.2
            rw [← h]; exact Subgroup.mem_zpowers _⟩, by
            intro h
            have h' : x.1.1 = 1 := congrArg Subtype.val h
            have := x.1.2
            rw [h', orderOf_one] at this
            exact hp.one_lt.ne this⟩
        invFun := fun y =>
          have hy : (y.1 : G) ≠ 1 := fun h => y.2 (Subtype.ext h)
          have k := gen_of_mem hp P.1 P.2 y.1.1 y.1.2 hy
          ⟨⟨y.1.1, k.2⟩, Subtype.ext k.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, P.2]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
  simp only [fib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The square with corners `0..3` (the corners `1..4` of the text): rotation and reflection. -/
def r4 : Perm (Fin 4) := finRotate 4
def s4 : Perm (Fin 4) := swap 1 3

def R : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = r4 ∨ x = r4 ^ 2 ∨ x = r4 ^ 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have key : ∀ a b : Perm (Fin 4), (a = 1 ∨ a = r4 ∨ a = r4 ^ 2 ∨ a = r4 ^ 3) →
        (b = 1 ∨ b = r4 ∨ b = r4 ^ 2 ∨ b = r4 ^ 3) →
        (a * b = 1 ∨ a * b = r4 ∨ a * b = r4 ^ 2 ∨ a * b = r4 ^ 3) := by decide
    exact fun {a b} ha hb => key a b ha hb
  inv_mem' := by
    have key : ∀ a : Perm (Fin 4), (a = 1 ∨ a = r4 ∨ a = r4 ^ 2 ∨ a = r4 ^ 3) →
        (a⁻¹ = 1 ∨ a⁻¹ = r4 ∨ a⁻¹ = r4 ^ 2 ∨ a⁻¹ = r4 ^ 3) := by decide
    exact fun {a} ha => key a ha

def W : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = r4 ^ 2 ∨ x = s4 ∨ x = r4 ^ 2 * s4}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have key : ∀ a b : Perm (Fin 4), (a = 1 ∨ a = r4 ^ 2 ∨ a = s4 ∨ a = r4 ^ 2 * s4) →
        (b = 1 ∨ b = r4 ^ 2 ∨ b = s4 ∨ b = r4 ^ 2 * s4) →
        (a * b = 1 ∨ a * b = r4 ^ 2 ∨ a * b = s4 ∨ a * b = r4 ^ 2 * s4) := by decide
    exact fun {a b} ha hb => key a b ha hb
  inv_mem' := by
    have key : ∀ a : Perm (Fin 4), (a = 1 ∨ a = r4 ^ 2 ∨ a = s4 ∨ a = r4 ^ 2 * s4) →
        (a⁻¹ = 1 ∨ a⁻¹ = r4 ^ 2 ∨ a⁻¹ = s4 ∨ a⁻¹ = r4 ^ 2 * s4) := by decide
    exact fun {a} ha => key a ha

instance : DecidablePred (· ∈ R) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = r4 ∨ x = r4 ^ 2 ∨ x = r4 ^ 3))
instance : DecidablePred (· ∈ W) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = r4 ^ 2 ∨ x = s4 ∨ x = r4 ^ 2 * s4))

/-- `x.grp.cosets.lagrange.04.solution` -/
theorem true_or_false_orders :
    (Nat.card (Perm (Fin 3)) = 6 ∧
      Nat.card {x : Perm (Fin 3) // x = 1} = 1 ∧
      Nat.card {x : Perm (Fin 3) // x.IsSwap} = 3 ∧ (∀ x : Perm (Fin 3), x.IsSwap → orderOf x = 2) ∧
      Nat.card {x : Perm (Fin 3) // x.IsThreeCycle} = 2 ∧
      (∀ x : Perm (Fin 3), x.IsThreeCycle → orderOf x = 3) ∧
      (∀ x : Perm (Fin 3), x = 1 ∨ x.IsSwap ∨ x.IsThreeCycle) ∧
      (∀ x : Perm (Fin 3), orderOf x ≠ 6) ∧
      ¬ ∀ (G : Type) [Group G], Nat.card G = 6 → ∃ g : G, orderOf g = 6) ∧
    (R = Subgroup.zpowers r4 ∧ R ≤ Subgroup.closure {r4, s4} ∧ W ≤ Subgroup.closure {r4, s4} ∧
      (∀ x, x ∈ R ↔ x = 1 ∨ x = r4 ∨ x = r4 ^ 2 ∨ x = r4 ^ 3) ∧
      (∀ x, x ∈ W ↔ x = 1 ∨ x = r4 ^ 2 ∨ x = s4 ∨ x = r4 ^ 2 * s4) ∧
      r4 ^ 2 = swap 0 2 * swap 1 3 ∧ s4 * r4 ^ 2 = swap 0 2 ∧ r4 ^ 2 * s4 = swap 0 2 ∧
      (∀ x ∈ W, x ^ 2 = 1) ∧
      Nat.card R = 4 ∧ Nat.card W = 4 ∧ (∃ x ∈ R, orderOf x = 4) ∧
      (∀ x ∈ W, orderOf x = 1 ∨ orderOf x = 2) ∧ IsEmpty (R ≃* W) ∧
      ¬ ∀ (G : Type) [Group G] (H K : Subgroup G), Nat.card H = Nat.card K → Nonempty (H ≃* K)) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 9 →
      Nat.card {P : Subgroup G // Nat.card P = 3} ≤ 4) := by
  have o2 : ∀ x : Perm (Fin 3), x.IsSwap → orderOf x = 2 := by
    intro x hx
    have h : ∀ y : Perm (Fin 3), (∃ a b, a ≠ b ∧ y = swap a b) → y ^ 2 = 1 ∧ y ≠ 1 := by decide
    exact orderOf_eq_prime (h x hx).1 (h x hx).2
  have o3 : ∀ x : Perm (Fin 3), x.IsThreeCycle → orderOf x = 3 := fun x hx => hx.orderOf
  have cl : ∀ x : Perm (Fin 3), x = 1 ∨ x.IsSwap ∨ x.IsThreeCycle := by
    intro x
    simp only [← Perm.card_supportFinset_eq_two, ← card_supportFinset_eq_three_iff]
    revert x; decide
  have no6 : ∀ x : Perm (Fin 3), orderOf x ≠ 6 := by
    intro x h
    rcases cl x with rfl | hx | hx
    · simp at h
    · rw [o2 x hx] at h; omega
    · rw [o3 x hx] at h; omega
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  have cR : Nat.card R = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have cW : Nat.card W = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have sqW : ∀ x ∈ W, x ^ 2 = 1 := by
    have : ∀ x : Perm (Fin 4), x ∈ W → x ^ 2 = 1 := by decide
    exact this
  have oW : ∀ x ∈ W, orderOf x = 1 ∨ orderOf x = 2 := by
    intro x hx
    have := orderOf_dvd_of_pow_eq_one (sqW x hx)
    exact (Nat.dvd_prime Nat.prime_two).1 this
  have o4 : orderOf r4 = 4 := by
    have : orderOf r4 = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by decide) (by decide)
    simpa using this
  have r4R : r4 ∈ R := Or.inr (Or.inl rfl)
  have niso : IsEmpty (R ≃* W) := by
    constructor
    intro e
    have h1 : orderOf (e ⟨r4, r4R⟩) = 4 := by
      rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk, o4]
    have h2 := oW _ (e ⟨r4, r4R⟩).2
    rw [Subgroup.orderOf_coe, h1] at h2
    omega
  have hr : r4 ∈ Subgroup.closure {r4, s4} := Subgroup.subset_closure (by simp)
  have hs : s4 ∈ Subgroup.closure {r4, s4} := Subgroup.subset_closure (by simp)
  refine ⟨⟨c3, ?_, ?_, o2, ?_, o3, cl, no6, ?_⟩,
    ⟨?_, ?_, ?_, fun _ => Iff.rfl, fun _ => Iff.rfl, by decide, by decide, by decide, sqW,
      cR, cW, ⟨r4, r4R, o4⟩, oW, niso, ?_⟩, ?_⟩
  · simp
  · have : Nat.card {x : Perm (Fin 3) // x.IsSwap} =
        Nat.card {x : Perm (Fin 3) // x.supportFinset.card = 2} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => Perm.card_supportFinset_eq_two.symm)
    rw [this, Nat.card_eq_fintype_card]; decide
  · have : Nat.card {x : Perm (Fin 3) // x.IsThreeCycle} =
        Nat.card {x : Perm (Fin 3) // x.supportFinset.card = 3} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => card_supportFinset_eq_three_iff.symm)
    rw [this, Nat.card_eq_fintype_card]; decide
  · intro h
    obtain ⟨g, hg⟩ := h (Perm (Fin 3)) c3
    exact no6 g hg
  · apply le_antisymm
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact pow_mem (Subgroup.mem_zpowers _) _
      · exact pow_mem (Subgroup.mem_zpowers _) _
    · exact Subgroup.zpowers_le.2 r4R
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hr
    · exact pow_mem hr _
    · exact pow_mem hr _
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact pow_mem hr _
    · exact hs
    · exact mul_mem (pow_mem hr _) hs
  · intro h
    obtain ⟨e⟩ := h (Perm (Fin 4)) R W (by rw [cR, cW])
    exact niso.false e
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h := count_prime_order (G := G) Nat.prime_three
    have hlt : Nat.card {x : G // orderOf x = 3} < Nat.card G :=
      Finite.card_subtype_lt (x := (1 : G)) (by simp)
    omega

/-- `x.grp.cosets.lagrange.05.solution` -/
theorem ordered_lines :
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      ∃ (m : ℕ) (g : Fin m → G),
        Function.Injective (fun i => (QuotientGroup.mk (g i) : G ⧸ H)) ∧
        Function.Surjective (fun i => (QuotientGroup.mk (g i) : G ⧸ H)) ∧
        Pairwise (fun i j => Disjoint ((fun h => g i * h) '' (H : Set G))
          ((fun h => g j * h) '' (H : Set G))) ∧
        (⋃ i, (fun h => g i * h) '' (H : Set G)) = Set.univ ∧
        Nat.card G = ∑ i, Nat.card ((fun h => g i * h) '' (H : Set G)) ∧
        (∀ i, Set.BijOn (fun h => g i * h) H ((fun h => g i * h) '' (H : Set G))) ∧
        (∀ i, Nat.card ((fun h => g i * h) '' (H : Set G)) = Nat.card H) ∧
        Nat.card G = m * Nat.card H ∧ m = Nat.card (G ⧸ H)) ∧
    (∃ H : Subgroup (Perm (Fin 3)), (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧ ¬ H.Normal ∧
      (fun h => swap 0 2 * h) '' (H : Set (Perm (Fin 3))) ≠
        (fun h => h * swap 0 2) '' (H : Set (Perm (Fin 3)))) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G) (g : G), g ∉ H →
      (1 : G) ∉ (fun h => g * h) '' (H : Set G) ∧
      ¬ ∃ K : Subgroup G, (K : Set G) = (fun h => g * h) '' (H : Set G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ H
    classical
    have := Fintype.ofFinite (G ⧸ H)
    let e := (Fintype.equivFin (G ⧸ H)).symm
    let g : Fin (Fintype.card (G ⧸ H)) → G := fun i => (e i).out
    have hg : (fun i => (QuotientGroup.mk (g i) : G ⧸ H)) = e := by
      funext i; exact QuotientGroup.out_eq' _
    have mem : ∀ i x, x ∈ (fun h => g i * h) '' (H : Set G) ↔ (QuotientGroup.mk x : G ⧸ H) = e i := by
      intro i x
      rw [← congrFun hg i, eq_comm, QuotientGroup.eq]
      constructor
      · rintro ⟨h, hh, rfl⟩; simpa using hh
      · intro hx; exact ⟨_, hx, by simp⟩
    have disj : Pairwise (fun i j => Disjoint ((fun h => g i * h) '' (H : Set G))
          ((fun h => g j * h) '' (H : Set G))) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      exact hij (e.injective (((mem i x).1 hi).symm.trans ((mem j x).1 hj)))
    have un : (⋃ i, (fun h => g i * h) '' (H : Set G)) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      rw [Set.mem_iUnion]
      exact ⟨e.symm x, (mem _ _).2 (by simp)⟩
    have sz : ∀ i, Nat.card ((fun h => g i * h) '' (H : Set G)) = Nat.card H := by
      intro i
      exact Nat.card_image_of_injective (mul_right_injective (g i)) _
    have total : Nat.card G = Fintype.card (G ⧸ H) * Nat.card H := by
      rw [← Nat.card_eq_fintype_card]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup H
    refine ⟨_, g, ?_, ?_, disj, un, ?_, ?_, sz, total, Nat.card_eq_fintype_card.symm⟩
    · rw [hg]; exact e.injective
    · rw [hg]; exact e.surjective
    · simp only [sz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact total
    · intro i
      exact (mul_right_injective (g i)).injOn.bijOn_image
  · let H : Subgroup (Perm (Fin 3)) :=
      { carrier := {1, swap 0 1}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have key : ∀ a b : Perm (Fin 3), (a = 1 ∨ a = swap 0 1) → (b = 1 ∨ b = swap 0 1) →
              (a * b = 1 ∨ a * b = swap 0 1) := by decide
          exact fun {a b} ha hb => key a b ha hb
        inv_mem' := by
          have key : ∀ a : Perm (Fin 3), (a = 1 ∨ a = swap 0 1) →
              (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1) := by decide
          exact fun {a} ha => key a ha }
    have ne : (fun h => swap (0 : Fin 3) 2 * h) '' (H : Set (Perm (Fin 3))) ≠
        (fun h => h * swap 0 2) '' (H : Set (Perm (Fin 3))) := by
      change (fun h => swap (0 : Fin 3) 2 * h) '' {1, swap 0 1} ≠
        (fun h => h * swap (0 : Fin 3) 2) '' {1, swap 0 1}
      rw [Set.image_pair, Set.image_pair]
      intro h
      have := h ▸ (Set.mem_insert_of_mem (swap (0 : Fin 3) 2 * 1)
        (Set.mem_singleton (swap (0 : Fin 3) 2 * swap 0 1)))
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      revert this; decide
    refine ⟨H, rfl, ?_, ne⟩
    intro hn
    apply ne
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨swap 0 2 * h * (swap 0 2)⁻¹, hn.conj_mem h hh _, by simp⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(swap 0 2)⁻¹ * h * swap 0 2, by simpa using hn.conj_mem h hh (swap 0 2)⁻¹,
        by simp [mul_assoc]⟩
  · intro G _ H g hg
    have one : (1 : G) ∉ (fun h => g * h) '' (H : Set G) := by
      rintro ⟨h, hh, e⟩
      have : g = h⁻¹ := eq_inv_of_mul_eq_one_left e
      exact hg (this ▸ H.inv_mem hh)
    refine ⟨one, ?_⟩
    rintro ⟨K, hK⟩
    exact one (hK ▸ K.one_mem)

/-- The group `V₄` of permutations. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
    x = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have key : ∀ a b : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (b = 1 ∨ b = swap 0 1 * swap 2 3 ∨ b = swap 0 2 * swap 1 3 ∨ b = swap 0 3 * swap 1 2) →
        (a * b = 1 ∨ a * b = swap 0 1 * swap 2 3 ∨ a * b = swap 0 2 * swap 1 3 ∨
          a * b = swap 0 3 * swap 1 2) := by decide
    exact fun {a b} ha hb => key a b ha hb
  inv_mem' := by
    have key : ∀ a : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1 * swap 2 3 ∨ a⁻¹ = swap 0 2 * swap 1 3 ∨
          a⁻¹ = swap 0 3 * swap 1 2) := by decide
    exact fun {a} ha => key a ha

instance : DecidablePred (· ∈ V) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
    x = swap 0 3 * swap 1 2))

theorem V_card : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide

theorem V_order (x : V) : orderOf x ≠ 4 := by
  have h : ∀ y : Perm (Fin 4), y ∈ V → y ^ 2 = 1 := by decide
  have : x ^ 2 = 1 := Subtype.ext (h x.1 x.2)
  have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one this)
  omega

/-- `x.grp.cosets.lagrange.06.solution` -/
theorem smallest_order_without_element :
    (Nat.card V = 4 ∧ 4 ∣ Nat.card V ∧ (∃ H : Subgroup V, Nat.card H = 4) ∧
      (∀ x : V, orderOf x ≠ 4)) ∧
    (∀ (G : Type u) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G →
      (∃ H : Subgroup G, Nat.card H = d) → (∀ g : G, orderOf g ≠ d) →
      d ≠ 1 ∧ ¬ d.Prime ∧ 4 ≤ d ∧ 4 ≤ Nat.card G) ∧
    (Nat.card (Perm (Fin 3)) = 6 ∧ (∃ H : Subgroup (Perm (Fin 3)), Nat.card H = 6) ∧
      (∀ x : Perm (Fin 3), orderOf x ≠ 6)) ∧
    (∀ (G : Type u) [Group G] [Finite G], (∀ d, d ∣ Nat.card G → ∃ g : G, orderOf g = d) →
      IsCyclic G) := by
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨V_card, by rw [V_card], ⟨⊤, by rw [Subgroup.card_top, V_card]⟩, V_order⟩, ?_,
    ⟨c3, ⟨⊤, by rw [Subgroup.card_top, c3]⟩, true_or_false_orders.{0}.1.2.2.2.2.2.2.2.1⟩, ?_⟩
  · intro G _ _ d hd ⟨H, hH⟩ hno
    have h1 : d ≠ 1 := fun h => hno 1 (by rw [orderOf_one, h])
    have h2 : ¬ d.Prime := by
      intro hp
      have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by rw [hH]; exact hp.one_lt)
      obtain ⟨x, hx⟩ := exists_ne (1 : H)
      have hx' : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
      exact hno x (gen_of_mem hp H hH x.1 x.2 hx').2
    have h0 : d ≠ 0 := by
      rw [← hH]; exact Nat.card_pos.ne'
    have h4 : 4 ≤ d := by
      by_contra h
      have : d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl
      · exact h2 Nat.prime_two
      · exact h2 Nat.prime_three
    exact ⟨h1, h2, h4, h4.trans (Nat.le_of_dvd Nat.card_pos hd)⟩
  · intro G _ _ h
    obtain ⟨g, hg⟩ := h _ dvd_rfl
    exact isCyclic_of_orderOf_eq_card g hg

/-- The pentagon with corners `0..4` (the corners `1..5` of the text). -/
def r5 : Perm (Fin 5) := finRotate 5
def s5 : Perm (Fin 5) := swap 1 4 * swap 2 3

def D : Subgroup (Perm (Fin 5)) := Subgroup.closure {r5, s5}

theorem D_mem (x : Perm (Fin 5)) :
    x ∈ D ↔ (∃ k : Fin 5, x = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, x = r5 ^ (k : ℕ) * s5) := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Or.inl ⟨1, by decide⟩
      · exact Or.inr ⟨0, by simp⟩
    | one => exact Or.inl ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      have key : ∀ a b : Perm (Fin 5),
          ((∃ k : Fin 5, a = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, a = r5 ^ (k : ℕ) * s5)) →
          ((∃ k : Fin 5, b = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, b = r5 ^ (k : ℕ) * s5)) →
          ((∃ k : Fin 5, a * b = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, a * b = r5 ^ (k : ℕ) * s5)) := by
        rintro a b (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> revert i j <;> decide
      exact key a b ha hb
    | inv a _ ha =>
      have key : ∀ a : Perm (Fin 5),
          ((∃ k : Fin 5, a = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, a = r5 ^ (k : ℕ) * s5)) →
          ((∃ k : Fin 5, a⁻¹ = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, a⁻¹ = r5 ^ (k : ℕ) * s5)) := by
        rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> revert i <;> decide
      exact key a ha
  · have hr : r5 ∈ D := Subgroup.subset_closure (by simp)
    have hs : s5 ∈ D := Subgroup.subset_closure (by simp)
    rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact pow_mem hr _
    · exact mul_mem (pow_mem hr _) hs

/-- `x.grp.cosets.lagrange.07.solution` -/
theorem subgroups_of_D5 :
    Nat.card D = 10 ∧ s5 * r5 * s5 = r5⁻¹ ∧ s5 ^ 2 = 1 ∧
    (∀ k : Fin 5, s5 * r5 ^ (k : ℕ) * s5 = (r5 ^ (k : ℕ))⁻¹) ∧
    (∀ k : Fin 5, orderOf (r5 ^ (k : ℕ) * s5) = 2) ∧
    (∀ k : Fin 5, k ≠ 0 → orderOf (r5 ^ (k : ℕ)) = 5) ∧
    Nat.card (Subgroup.zpowers r5) = 5 ∧
    (∀ k : Fin 5, (Subgroup.zpowers (r5 ^ (k : ℕ) * s5) : Set (Perm (Fin 5))) =
      {1, r5 ^ (k : ℕ) * s5}) ∧
    {H : Subgroup (Perm (Fin 5)) | H ≤ D} =
      {⊥, Subgroup.zpowers r5, D} ∪
        Set.range (fun k : Fin 5 => Subgroup.zpowers (r5 ^ (k : ℕ) * s5)) ∧
    Nat.card {H : Subgroup (Perm (Fin 5)) // H ≤ D} = 8 := by
  have c10 : Nat.card D = 10 := by
    have e : Nat.card D = Nat.card {x : Perm (Fin 5) //
        (∃ k : Fin 5, x = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, x = r5 ^ (k : ℕ) * s5)} :=
      Nat.card_congr (Equiv.subtypeEquivRight D_mem)
    rw [e, Nat.card_eq_fintype_card]; decide
  have o2 : ∀ k : Fin 5, orderOf (r5 ^ (k : ℕ) * s5) = 2 := by
    intro k
    have h : ∀ k : Fin 5, (r5 ^ (k : ℕ) * s5) ^ 2 = 1 ∧ r5 ^ (k : ℕ) * s5 ≠ 1 := by decide
    exact orderOf_eq_prime (h k).1 (h k).2
  have o5 : ∀ k : Fin 5, k ≠ 0 → orderOf (r5 ^ (k : ℕ)) = 5 := by
    intro k hk
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h : ∀ k : Fin 5, k ≠ 0 → (r5 ^ (k : ℕ)) ^ 5 = 1 ∧ r5 ^ (k : ℕ) ≠ 1 := by decide
    exact orderOf_eq_prime (h k hk).1 (h k hk).2
  have cr : Nat.card (Subgroup.zpowers r5) = 5 := by
    have h1 : orderOf (r5 ^ 1) = 5 := o5 1 (by decide)
    rw [pow_one] at h1
    rw [Nat.card_zpowers, h1]
  have pair : ∀ k : Fin 5, (Subgroup.zpowers (r5 ^ (k : ℕ) * s5) : Set (Perm (Fin 5))) =
      {1, r5 ^ (k : ℕ) * s5} := by
    intro k
    ext x
    rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, o2 k]
    simp [Finset.range_add_one, or_comm, eq_comm]
  have rD : r5 ∈ D := Subgroup.subset_closure (by simp)
  have sD : s5 ∈ D := Subgroup.subset_closure (by simp)
  have eqset : {H : Subgroup (Perm (Fin 5)) | H ≤ D} =
      {⊥, Subgroup.zpowers r5, D} ∪
        Set.range (fun k : Fin 5 => Subgroup.zpowers (r5 ^ (k : ℕ) * s5)) := by
    ext H
    constructor
    · intro (hH : H ≤ D)
      have hd : Nat.card H ∣ 10 := c10 ▸ Subgroup.card_dvd_of_le hH
      have hmem : Nat.card H ∈ Nat.divisors 10 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
      rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have ex : 1 < Nat.card H → ∃ x ∈ H, x ≠ 1 := by
        intro h
        have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 h
        obtain ⟨x, hx⟩ := exists_ne (1 : H)
        exact ⟨x.1, x.2, fun h => hx (Subtype.ext h)⟩
      rcases hmem with h | h | h | h
      · exact Or.inl (Or.inl (Subgroup.card_eq_one.1 h))
      · obtain ⟨x, hx, x1⟩ := ex (by omega)
        have g := gen_of_mem Nat.prime_two H h x hx x1
        have key : ∀ y : Perm (Fin 5),
            ((∃ k : Fin 5, y = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, y = r5 ^ (k : ℕ) * s5)) →
            y ^ 2 = 1 → y ≠ 1 → ∃ k : Fin 5, y = r5 ^ (k : ℕ) * s5 := by
          rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩) h1 h2
          · exact absurd h1 (by
              have : ∀ i : Fin 5, r5 ^ (i : ℕ) ≠ 1 → (r5 ^ (i : ℕ)) ^ 2 ≠ 1 := by decide
              exact this i h2)
          · exact ⟨i, rfl⟩
        obtain ⟨k, hk⟩ := key x ((D_mem x).1 (hH hx)) (by have h := pow_orderOf_eq_one x; rwa [g.2] at h) x1
        exact Or.inr ⟨k, by simp only [← hk, g.1]⟩
      · obtain ⟨x, hx, x1⟩ := ex (by omega)
        have g := gen_of_mem (by norm_num : Nat.Prime 5) H h x hx x1
        have key : ∀ y : Perm (Fin 5),
            ((∃ k : Fin 5, y = r5 ^ (k : ℕ)) ∨ (∃ k : Fin 5, y = r5 ^ (k : ℕ) * s5)) →
            y ^ 5 = 1 → ∃ k : Fin 5, y = r5 ^ (k : ℕ) := by
          rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩) h1
          · exact ⟨i, rfl⟩
          · exact absurd h1 (by
              have : ∀ i : Fin 5, (r5 ^ (i : ℕ) * s5) ^ 5 ≠ 1 := by decide +kernel
              exact this i)
        obtain ⟨k, hk⟩ := key x ((D_mem x).1 (hH hx)) (by have h := pow_orderOf_eq_one x; rwa [g.2] at h)
        refine Or.inl (Or.inr (Or.inl ?_))
        refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [cr, h])
        rw [← g.1, Subgroup.zpowers_le, hk]
        exact pow_mem (Subgroup.mem_zpowers _) _
      · exact Or.inl (Or.inr (Or.inr
          (Subgroup.eq_of_le_of_card_ge hH (by rw [c10, h]))))
    · rintro ((rfl | rfl | rfl) | ⟨k, rfl⟩) <;> refine (?_ : _ ≤ D)
      · exact bot_le
      · exact Subgroup.zpowers_le.2 rD
      · exact le_refl D
      · exact Subgroup.zpowers_le.2 (mul_mem (pow_mem rD _) sD)
  refine ⟨c10, by decide, by decide, by decide, o2, o5, cr, pair, eqset, ?_⟩
  have inj : Function.Injective (fun k : Fin 5 => Subgroup.zpowers (r5 ^ (k : ℕ) * s5)) := by
    intro i j h
    have h' := congrArg (fun K : Subgroup (Perm (Fin 5)) => (K : Set (Perm (Fin 5)))) h
    simp only [pair] at h'
    have hm : r5 ^ (i : ℕ) * s5 ∈ ({1, r5 ^ (j : ℕ) * s5} : Set (Perm (Fin 5))) :=
      h' ▸ Set.mem_insert_of_mem _ rfl
    have key : ∀ i j : Fin 5, r5 ^ (i : ℕ) * s5 = 1 ∨ r5 ^ (i : ℕ) * s5 = r5 ^ (j : ℕ) * s5 →
        i = j := by decide
    exact key i j hm
  have card2 : ∀ k : Fin 5, Nat.card (Subgroup.zpowers (r5 ^ (k : ℕ) * s5)) = 2 := fun k => by
    rw [Nat.card_zpowers, o2]
  have n1 : (⊥ : Subgroup (Perm (Fin 5))) ≠ Subgroup.zpowers r5 := by
    intro h; rw [← h, Subgroup.card_bot] at cr; omega
  have n2 : (⊥ : Subgroup (Perm (Fin 5))) ≠ D := by
    intro h; rw [← h, Subgroup.card_bot] at c10; omega
  have n3 : Subgroup.zpowers r5 ≠ D := by
    intro h; rw [h] at cr; omega
  have disj : Disjoint ({⊥, Subgroup.zpowers r5, D} : Set (Subgroup (Perm (Fin 5))))
      (Set.range (fun k : Fin 5 => Subgroup.zpowers (r5 ^ (k : ℕ) * s5))) := by
    rw [Set.disjoint_right]
    rintro H ⟨k, rfl⟩ h
    have c := card2 k
    rcases h with h | h | h
    all_goals simp only [Set.mem_singleton_iff] at h; rw [h] at c
    · rw [Subgroup.card_bot] at c; omega
    · omega
    · omega
  change Nat.card ({H : Subgroup (Perm (Fin 5)) | H ≤ D} : Set _) = 8
  rw [Nat.card_coe_set_eq, eqset, Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective inj, Set.ncard_insert_of_notMem (by simp [n1, n2]),
    Set.ncard_pair n3, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem A4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem A4_no6 (H : Subgroup (alternatingGroup (Fin 4))) : Nat.card H ≠ 6 := by
  intro h
  classical
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [h, A4_card] at this
    omega
  have sub : (Finset.univ.image fun x : alternatingGroup (Fin 4) => x ^ 2) ⊆
      Finset.univ.filter (· ∈ H) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    simpa using Subgroup.sq_mem_of_index_two hi x
  have le := Finset.card_le_card sub
  have nine : (Finset.univ.image fun x : alternatingGroup (Fin 4) => x ^ 2).card = 9 := by decide
  rw [nine, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at le
  have : Nat.card {x // x ∈ H} = Nat.card H := rfl
  omega

/-- `x.grp.cosets.lagrange.08.solution` -/
theorem flawed_converse :
    (∀ (G : Type u) [Group G] [Finite G], (∃ g : G, orderOf g = Nat.card G) ↔ IsCyclic G) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧ ∀ g : alternatingGroup (Fin 4), orderOf g ≠ 12) ∧
    (Nat.card V = 4 ∧ ∀ g : V, orderOf g ≠ 4) ∧
    (∀ (G : Type u) [Group G] [Finite G] (g : G) (d : ℕ), orderOf g = Nat.card G →
      d ∣ Nat.card G → Nat.card G / d ∣ Nat.card G ∧
        Nat.gcd (Nat.card G) (Nat.card G / d) = Nat.card G / d ∧
        orderOf (g ^ (Nat.card G / d)) = d ∧
        Nat.card (Subgroup.zpowers (g ^ (Nat.card G / d))) = d) ∧
    (∀ (G : Type u) [Group G] [Finite G] [IsCyclic G] (d : ℕ), d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d) ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d) := by
  have step : ∀ (G : Type u) [Group G] [Finite G] (g : G) (d : ℕ), orderOf g = Nat.card G →
      d ∣ Nat.card G → Nat.card G / d ∣ Nat.card G ∧
        Nat.gcd (Nat.card G) (Nat.card G / d) = Nat.card G / d ∧
        orderOf (g ^ (Nat.card G / d)) = d ∧
        Nat.card (Subgroup.zpowers (g ^ (Nat.card G / d))) = d := by
    intro G _ _ g d hg hd
    have h1 : Nat.card G / d ∣ Nat.card G := Nat.div_dvd_of_dvd hd
    have h0 : Nat.card G / d ≠ 0 := by
      intro h
      rw [h, zero_dvd_iff] at h1
      exact Nat.card_pos.ne' h1
    have h3 : orderOf (g ^ (Nat.card G / d)) = d := by
      rw [orderOf_pow_of_dvd h0 (hg ▸ h1), hg, Nat.div_div_self hd Nat.card_pos.ne']
    exact ⟨h1, Nat.gcd_eq_right h1, h3, by rw [Nat.card_zpowers, h3]⟩
  refine ⟨?_, ⟨A4_card, ?_⟩, ⟨V_card, V_order⟩, fun G _ _ g d => step G g d, ?_, A4_no6, ?_⟩
  · intro G _ _
    constructor
    · rintro ⟨g, hg⟩; exact isCyclic_of_orderOf_eq_card g hg
    · intro _; exact IsCyclic.exists_ofOrder_eq_natCard
  · intro g
    have h : ∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide
    intro hg
    rcases h g with h | h
    all_goals
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)
      omega
  · intro G _ _ _ d hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    exact ⟨_, (step G g d hg hd).2.2.2⟩
  · intro h
    obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) 6 (by rw [A4_card]; norm_num)
    exact A4_no6 H hH

def H9 : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have key : ∀ a b : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 ∨ a = swap 2 3 ∨ a = swap 0 1 * swap 2 3) →
        (b = 1 ∨ b = swap 0 1 ∨ b = swap 2 3 ∨ b = swap 0 1 * swap 2 3) →
        (a * b = 1 ∨ a * b = swap 0 1 ∨ a * b = swap 2 3 ∨ a * b = swap 0 1 * swap 2 3) := by
      decide
    exact fun {a b} ha hb => key a b ha hb
  inv_mem' := by
    have key : ∀ a : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 ∨ a = swap 2 3 ∨ a = swap 0 1 * swap 2 3) →
        (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1 ∨ a⁻¹ = swap 2 3 ∨ a⁻¹ = swap 0 1 * swap 2 3) := by decide
    exact fun {a} ha => key a ha

instance : DecidablePred (· ∈ H9) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3))

/-- `x.grp.cosets.lagrange.09.solution` -/
theorem intersections :
    (∀ (G : Type u) [Group G] (H K : Subgroup G), Nat.card H = 6 → Nat.card K = 10 →
      Nat.card (H ⊓ K : Subgroup G) = 1 ∨ Nat.card (H ⊓ K : Subgroup G) = 2) ∧
    (Nat.card (Perm (Fin 4)) = 24 ∧ Nat.gcd 4 6 = 2 ∧
      (∃ H K : Subgroup (Perm (Fin 4)),
        (∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3) ∧
        (∀ x, x ∈ K ↔ x 3 = 3) ∧ Nat.card H = 4 ∧ Nat.card K = 6 ∧
        ((H ⊓ K : Subgroup _) : Set (Perm (Fin 4))) = {1, swap 0 1} ∧
        Nat.card (H ⊓ K : Subgroup _) = 2 ∧ H ⊓ K ≠ ⊥) ∧
      ¬ ∀ (G : Type) [Group G] (H K : Subgroup G), Nat.card G = 24 → Nat.card H = 4 →
        Nat.card K = 6 → H ⊓ K = ⊥) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G), Nat.card H = 4 → Nat.card K = 3 →
      H ⊓ K = ⊥) := by
  have dv : ∀ (G : Type u) [Group G] (H K : Subgroup G),
      Nat.card (H ⊓ K : Subgroup G) ∣ Nat.gcd (Nat.card H) (Nat.card K) := fun G _ H K =>
    Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
  have c24 : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨?_, ⟨c24, by decide, ?_⟩, ?_⟩
  · intro G _ H K hH hK
    have h := dv G H K
    rw [hH, hK, show Nat.gcd 6 10 = 2 by decide] at h
    exact (Nat.dvd_prime Nat.prime_two).1 h
  · let K := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)
    have hK : ∀ x, x ∈ K ↔ x 3 = 3 := fun x => Iff.rfl
    have cH : Nat.card H9 = 4 := by rw [Nat.card_eq_fintype_card]; decide
    have cK : Nat.card K = 6 := by
      have e : Nat.card K = Nat.card {x : Perm (Fin 4) // x 3 = 3} :=
        Nat.card_congr (Equiv.subtypeEquivRight hK)
      rw [e, Nat.card_eq_fintype_card]; decide
    have meet : ((H9 ⊓ K : Subgroup _) : Set (Perm (Fin 4))) = {1, swap 0 1} := by
      ext x
      have key : ∀ x : Perm (Fin 4), (x ∈ H9 ∧ x 3 = 3) ↔ (x = 1 ∨ x = swap 0 1) := by decide
      exact key x
    have c2 : Nat.card (H9 ⊓ K : Subgroup _) = 2 := by
      have e : Nat.card (H9 ⊓ K : Subgroup _) =
          Nat.card {x : Perm (Fin 4) // x = 1 ∨ x = swap 0 1} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x => Set.ext_iff.1 meet x)
      rw [e, Nat.card_eq_fintype_card]; decide
    have ne : H9 ⊓ K ≠ ⊥ := by
      intro h; rw [h, Subgroup.card_bot] at c2; omega
    refine ⟨⟨H9, K, fun _ => Iff.rfl, hK, cH, cK, meet, c2, ne⟩, ?_⟩
    intro h
    exact ne (h (Perm (Fin 4)) H9 K c24 cH cK)
  · intro G _ H K hH hK
    have h := dv G H K
    rw [hH, hK, show Nat.gcd 4 3 = 1 by decide, Nat.dvd_one] at h
    exact Subgroup.card_eq_one.1 h

/-- `x.grp.cosets.lagrange.10.solution` -/
theorem order_at_most_five (G : Type u) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    ∀ a b : G, a * b = b * a := by
  intro a b
  have cyc : IsCyclic G → a * b = b * a := by
    intro _
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  rcases this with h1 | h2 | h3 | h4 | h5
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact cyc (isCyclic_of_prime_card (p := 2) h2)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact cyc (isCyclic_of_prime_card (p := 3) h3)
  · by_cases hx : ∃ g : G, orderOf g = 4
    · obtain ⟨g, hg⟩ := hx
      exact cyc (isCyclic_of_orderOf_eq_card g (by rw [hg, h4]))
    · have sq : ∀ g : G, g ^ 2 = 1 := by
        intro g
        have hd : orderOf g ∣ 2 ^ 2 := by
          have := orderOf_dvd_natCard g
          rwa [h4] at this
        obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
        have : k ≠ 2 := fun hk2 => hx ⟨g, by rw [e, hk2]; norm_num⟩
        apply orderOf_dvd_iff_pow_eq_one.1
        rw [e]
        exact (pow_dvd_pow 2 (by omega : k ≤ 1)).trans (by norm_num)
      have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (by rw [← _root_.sq, sq])
      calc a * b = (a * b)⁻¹ := (inv _).symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev _ _
        _ = b * a := by rw [inv, inv]
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card (p := 5) h5)

/-- `x.grp.cosets.lagrange.11.solution` -/
theorem elements_of_prime_order :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      (∀ P Q : Subgroup G, Nat.card P = p → Nat.card Q = p → P ≠ Q → P ⊓ Q = ⊥) ∧
      (∀ x : G, orderOf x = p → ∃! P : Subgroup G, Nat.card P = p ∧ x ∈ P) ∧
      (∀ P : Subgroup G, Nat.card P = p → ∀ x ∈ P, x ≠ 1 →
        Subgroup.zpowers x = P ∧ orderOf x = p) ∧
      Nat.card {x : G // orderOf x = p} =
        (p - 1) * Nat.card {P : Subgroup G // Nat.card P = p}) ∧
    (∀ (G : Type u) [Group G] [Finite G], Even (Nat.card {x : G // orderOf x = 3})) ∧
    ((∀ x : alternatingGroup (Fin 4), orderOf x = 3 ↔ (x : Perm (Fin 4)).IsThreeCycle) ∧
      Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 ∧
      Nat.card {P : Subgroup (alternatingGroup (Fin 4)) // Nat.card P = 3} = 4) := by
  have part : ∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      Nat.card {x : G // orderOf x = p} =
        (p - 1) * Nat.card {P : Subgroup G // Nat.card P = p} :=
    fun G _ _ p hp => count_prime_order hp
  have o3 : ∀ x : alternatingGroup (Fin 4), orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
    intro x
    constructor
    · intro h
      refine ⟨h ▸ pow_orderOf_eq_one x, fun e => ?_⟩
      rw [e, orderOf_one] at h
      omega
    · intro h; exact orderOf_eq_prime h.1 h.2
  have c8 : Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight o3), Nat.card_eq_fintype_card]; decide
  refine ⟨?_, ?_, ?_, c8, ?_⟩
  · intro G _ _ p hp
    refine ⟨fun P Q => meet_prime hp P Q, ?_, fun P hP x hx h1 => gen_of_mem hp P hP x hx h1,
      part G p hp⟩
    intro x hx
    refine ⟨Subgroup.zpowers x, ⟨by rw [Nat.card_zpowers, hx], Subgroup.mem_zpowers x⟩, ?_⟩
    rintro P ⟨hP, hxP⟩
    have x1 : x ≠ 1 := by
      intro h; rw [h, orderOf_one] at hx; exact hp.one_lt.ne hx
    exact (gen_of_mem hp P hP x hxP x1).1.symm
  · intro G _ _
    rw [part G 3 Nat.prime_three]
    exact even_two_mul _
  · intro x
    have key : ∀ y : alternatingGroup (Fin 4),
        (y ^ 3 = 1 ∧ y ≠ 1) ↔ (y : Perm (Fin 4)).supportFinset.card = 3 := by decide
    rw [o3, key, card_supportFinset_eq_three_iff]
  · have := count_prime_order (G := alternatingGroup (Fin 4)) Nat.prime_three
    omega

/-- `x.grp.cosets.lagrange.12.solution` -/
theorem coprime_roots :
    (∀ (G : Type u) [Group G] [Finite G] (k : ℤ), Int.gcd k (Nat.card G) = 1 →
      (∃ u v : ℤ, u * k + v * Nat.card G = 1 ∧ ∀ x : G, x = (x ^ k) ^ u) ∧
      Function.Bijective (fun x : G => x ^ k) ∧ ∀ y : G, ∃! x : G, x ^ k = y) ∧
    (Nat.card (Perm (Fin 3)) = 6 ∧ Nat.gcd 5 6 = 1 ∧ (∀ x : Perm (Fin 3), x ^ 6 = 1) ∧
      (∀ x : Perm (Fin 3), x ^ 5 = x⁻¹) ∧
      Function.Involutive (fun x : Perm (Fin 3) => x⁻¹) ∧
      Function.Bijective (fun x : Perm (Fin 3) => x ^ 5) ∧
      (¬ ∀ x y : Perm (Fin 3), (x * y) ^ 5 = x ^ 5 * y ^ 5)) ∧
    ((∀ x : Perm (Fin 3), x = 1 ∨ x.IsSwap → x ^ 2 = 1) ∧
      Nat.card {x : Perm (Fin 3) // x ^ 2 = 1} = 4 ∧
      ¬ Function.Injective (fun x : Perm (Fin 3) => x ^ 2) ∧
      Set.range (fun x : Perm (Fin 3) => x ^ 2) =
        {1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1}) := by
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  have h5 : ∀ x : Perm (Fin 3), x ^ 5 = x⁻¹ := by decide
  refine ⟨?_, ⟨c3, by decide, by decide, h5, inv_involutive, ?_, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro G _ _ k hk
    have bez := Int.gcd_eq_gcd_ab k (Nat.card G)
    rw [hk] at bez
    set u := Int.gcdA k (Nat.card G)
    set v := Int.gcdB k (Nat.card G)
    have e : u * k + v * Nat.card G = 1 := by
      rw [mul_comm u, mul_comm v]; exact_mod_cast bez.symm
    have key : ∀ x : G, x = (x ^ k) ^ u := by
      intro x
      have h1 : x ^ (v * (Nat.card G : ℤ)) = 1 := by
        rw [mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
      calc x = x ^ (u * k + v * (Nat.card G : ℤ)) := by rw [e, zpow_one]
        _ = (x ^ k) ^ u := by rw [zpow_add, h1, mul_one, mul_comm, zpow_mul]
    have inj : Function.Injective (fun x : G => x ^ k) := by
      intro x y h
      calc x = (x ^ k) ^ u := key x
        _ = (y ^ k) ^ u := congrArg (· ^ u) h
        _ = y := (key y).symm
    have bij : Function.Bijective (fun x : G => x ^ k) := ⟨inj, Finite.surjective_of_injective inj⟩
    exact ⟨⟨u, v, e, key⟩, bij, fun y => bij.existsUnique y⟩
  · simp only [h5]; exact inv_involutive.bijective
  · intro x hx
    have : ∀ y : Perm (Fin 3), y = 1 ∨ (∃ a b, a ≠ b ∧ y = swap a b) → y ^ 2 = 1 := by decide
    exact this x hx
  · rw [Nat.card_eq_fintype_card]; decide
  · intro h
    have := @h 1 (swap 0 1) (by decide)
    revert this; decide
  · ext y
    have : ∀ y : Perm (Fin 3), (∃ x : Perm (Fin 3), x ^ 2 = y) ↔
        (y = 1 ∨ y = swap 0 1 * swap 1 2 ∨ y = swap 1 2 * swap 0 1) := by decide
    exact this y

/-- `x.grp.cosets.lagrange.13.solution` -/
theorem fermat_by_induction (p : ℕ) (hp : p.Prime) :
    (∀ j, 0 < j → j < p → p ∣ p.choose j) ∧
    (∀ a : ℤ, a ^ p ≡ a [ZMOD p]) ∧
    (∀ a : ℤ, ¬ (p : ℤ) ∣ a → a ^ (p - 1) ≡ 1 [ZMOD p]) := by
  have binom : ∀ j, 0 < j → j < p → p ∣ p.choose j := fun j h1 h2 =>
    hp.dvd_choose_self (by omega) h2
  have nat : ∀ a : ℕ, ((a : ℤ)) ^ p ≡ a [ZMOD p] := by
    intro a
    induction a with
    | zero => simp [hp.ne_zero]
    | succ a ih =>
      have mid : (((a : ℤ)) + 1) ^ p ≡ (a : ℤ) ^ p + 1 [ZMOD p] := by
        rw [Int.modEq_comm, Int.modEq_iff_dvd, add_pow, Finset.sum_range_succ]
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
        have e : (∑ m ∈ Finset.range p, (a : ℤ) ^ m * 1 ^ (p - m) * (p.choose m))
            = (∑ m ∈ Finset.range q, (a : ℤ) ^ (m + 1) * (p.choose (m + 1))) + 1 := by
          conv_lhs => arg 1; rw [hq]
          rw [Finset.sum_range_succ']
          simp [← hq]
        rw [e, Nat.choose_self]
        have : (p : ℤ) ∣ ∑ m ∈ Finset.range q, (a : ℤ) ^ (m + 1) * (p.choose (m + 1)) := by
          refine Finset.dvd_sum fun m hm => Dvd.dvd.mul_left ?_ _
          have := Finset.mem_range.1 hm
          exact_mod_cast binom (m + 1) (by omega) (by omega)
        convert this using 1
        push_cast; ring
      push_cast
      exact mid.trans (ih.add_right 1)
  have all : ∀ a : ℤ, a ^ p ≡ a [ZMOD p] := by
    intro a
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) ≡ a [ZMOD p] := by
      refine ⟨(a % p).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')]
      exact Int.mod_modEq _ _
    exact ((hb.symm.pow p).trans (nat b)).trans hb
  refine ⟨binom, all, fun a ha => ?_⟩
  have hd : (p : ℤ) ∣ a * (a ^ (p - 1) - 1) := by
    have h := (all a).symm.dvd
    have e : a * (a ^ (p - 1) - 1) = a ^ p - a := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rwa [e]
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hd with h | h
  · exact absurd h ha
  · exact (Int.modEq_iff_dvd.2 h).symm

/-- `x.grp.cosets.lagrange.14.solution` -/
theorem base_341 :
    (341 = 11 * 31 ∧ ¬ Nat.Prime 341 ∧ 2 ^ 10 = 3 * 341 + 1 ∧ 2 ^ 340 % 341 = 1) ∧
    (3 ^ 340 % 11 = 1 ∧ 3 ^ 340 % 31 = 3 ^ 10 % 31 ∧ 3 ^ 10 % 31 = 25 ∧
      3 ^ 340 % 341 = 56) ∧
    (Nat.card (ZMod 31)ˣ = 30 ∧ IsCyclic (ZMod 31)ˣ ∧
      (∀ a : (ZMod 31)ˣ, a ^ 340 = 1 ↔ a ^ 10 = 1) ∧
      (∀ g : (ZMod 31)ˣ, orderOf g = 30 → ∀ j : ℕ, (g ^ j) ^ 10 = 1 ↔ 3 ∣ j) ∧
      Nat.card {a : (ZMod 31)ˣ // a ^ 10 = 1} = 10 ∧
      ((Finset.Icc 1 340).filter (fun a => Nat.gcd a 341 = 1 ∧ a ^ 340 % 341 = 1)).card = 100 ∧
      ((Finset.Icc 1 340).filter (fun a => Nat.gcd a 341 = 1)).card = 300 ∧
      Nat.totient 341 = 300) := by
  have c30 : Nat.card (ZMod 31)ˣ = 30 := by
    have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have cyc : IsCyclic (ZMod 31)ˣ := by
    have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    infer_instance
  have iff : ∀ a : (ZMod 31)ˣ, a ^ 340 = 1 ↔ a ^ 10 = 1 := by
    intro a
    have h30 : a ^ 30 = 1 := c30 ▸ pow_card_eq_one'
    have : a ^ 340 = a ^ 10 := by
      rw [show 340 = 30 * 11 + 10 by rfl, pow_add, pow_mul, h30, one_pow, one_mul]
    rw [this]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    c30, cyc, iff, ?_, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro g hg j
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg]
    omega
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [show 341 = 11 * 31 by rfl, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

/-- `x.grp.cosets.lagrange.15.solution` -/
theorem order_two_p :
    (∀ (G : Type u) [Group G] (a b : G), (∀ x : G, x ^ 2 = 1) → a ≠ 1 → b ≠ 1 → b ≠ a →
      ∃ W : Subgroup G, (W : Set G) = {1, a, b, a * b} ∧ Nat.card W = 4) ∧
    (∀ (G : Type u) [Group G] (p : ℕ), p.Prime → Odd p → Nat.card G = 2 * p →
      (∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = p ∨ orderOf g = 2 * p) ∧
      (∀ g : G, orderOf g = 2 * p → orderOf (g ^ 2) = p) ∧
      ∃ g : G, orderOf g = p) := by
  have four : ∀ (G : Type u) [Group G] (a b : G), (∀ x : G, x ^ 2 = 1) → a ≠ 1 → b ≠ 1 → b ≠ a →
      ∃ W : Subgroup G, (W : Set G) = {1, a, b, a * b} ∧ Nat.card W = 4 := by
    intro G _ a b sq ha hb hab
    classical
    have mm : ∀ x : G, x * x = 1 := fun x => by rw [← _root_.sq, sq]
    have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (mm x)
    have comm : ∀ x y : G, x * y = y * x := fun x y => by
      calc x * y = (x * y)⁻¹ := (inv _).symm
        _ = y * x := by rw [mul_inv_rev, inv, inv]
    have c1 : ∀ x y : G, x * (x * y) = y := fun x y => by rw [← mul_assoc, mm, one_mul]
    have c2 : b * (a * b) = a := by rw [comm a b, c1]
    have c3 : a * b * a = b := by rw [comm (a * b), c1]
    have c4 : a * b * b = a := by rw [mul_assoc, mm, mul_one]
    have c5 : b * a = a * b := comm b a
    let W : Subgroup G :=
      { carrier := {1, a, b, a * b}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro x y hx hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
          rcases hx with h | h | h | h <;> rcases hy with k | k | k | k <;> rw [h, k] <;>
            simp only [one_mul, mul_one, mm, c1, c2, c3, c4, c5, true_or, or_true]
        inv_mem' := by
          intro x hx
          rwa [inv] }
    refine ⟨W, rfl, ?_⟩
    have e : Nat.card W = Set.ncard ({1, a, b, a * b} : Set G) := Nat.card_coe_set_eq _
    have n1 : a * b ≠ 1 := fun h => hab (by
      have := eq_inv_of_mul_eq_one_right h
      rwa [inv] at this)
    have n2 : a * b ≠ a := fun h => hb (mul_left_cancel (h.trans (mul_one a).symm))
    have n3 : a * b ≠ b := fun h => ha (mul_right_cancel (h.trans (one_mul b).symm))
    rw [e, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair n3.symm]
    · simp [hab.symm, n2.symm]
    · simp [ha.symm, hb.symm, n1.symm]
  refine ⟨four, ?_⟩
  intro G _ p hp hodd hG
  have : Finite G := Nat.finite_of_card_ne_zero (by have := hp.pos; omega)
  have ords : ∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = p ∨ orderOf g = 2 * p := by
    intro g
    have hd : orderOf g ∣ 2 * p := hG ▸ orderOf_dvd_natCard g
    obtain ⟨x, y, hx, hy, e⟩ := Nat.dvd_mul.1 hd
    rcases (Nat.dvd_prime Nat.prime_two).1 hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).1 hy with rfl | rfl <;> omega
  have sq2 : ∀ g : G, orderOf g = 2 * p → orderOf (g ^ 2) = p := by
    intro g hg
    rw [orderOf_pow_of_dvd two_ne_zero (hg ▸ dvd_mul_right 2 p), hg]
    omega
  refine ⟨ords, sq2, ?_⟩
  by_contra hno
  have sq : ∀ x : G, x ^ 2 = 1 := by
    intro x
    apply orderOf_dvd_iff_pow_eq_one.1
    rcases ords x with h | h | h | h
    · rw [h]; exact one_dvd _
    · rw [h]
    · exact absurd ⟨x, h⟩ hno
    · exact absurd ⟨_, sq2 x h⟩ hno
  have h2 := hp.two_le
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨b, hb, hba⟩ : ∃ b : G, b ≠ 1 ∧ b ≠ a := by
    by_contra h
    have : (Set.univ : Set G) ⊆ {1, a} := by
      intro x _
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr (by_contra fun h2 => h ⟨x, h1, h2⟩)
    have le := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_univ, Set.ncard_pair ha.symm] at le
    omega
  obtain ⟨W, -, hW⟩ := four G a b sq ha hb hba
  have hd := Subgroup.card_subgroup_dvd_card W
  rw [hW, hG] at hd
  obtain ⟨k, hk⟩ := hd
  obtain ⟨m, hm⟩ := hodd
  omega

end Arche.Lessons.Sol.L1.B41
