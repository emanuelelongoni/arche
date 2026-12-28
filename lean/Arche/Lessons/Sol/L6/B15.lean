import Mathlib

/-!
Certificates for three witnesses of false claims on central series and five worked solutions of
exercises on central series.
-/

namespace Arche.Lessons.Sol.L6.B15

open Subgroup Group
open scoped commutatorElement

/-! ### Shared lemmas -/

theorem lower_stall {G : Type*} [Group G] {n : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries (n + 1) = (⊤ : Subgroup G).lowerCentralSeries n)
    (k : ℕ) (hk : n ≤ k) :
    (⊤ : Subgroup G).lowerCentralSeries k = (⊤ : Subgroup G).lowerCentralSeries n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [← h]
    rw [Subgroup.lowerCentralSeries_succ, ih,
      ← Subgroup.lowerCentralSeries_succ]

theorem upper_stall {G : Type*} [Group G] {n : ℕ}
    (h : upperCentralSeries G (n + 1) = upperCentralSeries G n) (k : ℕ) (hk : n ≤ k) :
    upperCentralSeries G k = upperCentralSeries G n :=
  (upperCentralSeries.eq_ge_of_eq_succ hk h.symm).symm

theorem comm_of_cyclic_mod_center {G : Type*} [Group G] [IsCyclic (G ⧸ center G)] (a b : G) :
    a * b = b * a := by
  have := (QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [QuotientGroup.ker_mk'])
  exact this.is_comm.comm a b

theorem card_center_mul {G : Type*} [Group G] :
    Nat.card (center G) * Nat.card (G ⧸ center G) = Nat.card G := by
  rw [mul_comm]; exact (card_eq_card_quotient_mul_card_subgroup (center G)).symm

theorem two_le_card_center {G : Type*} [Group G] [Finite G] (h : center G ≠ ⊥) :
    2 ≤ Nat.card (center G) := by
  have := (one_lt_card_iff_ne_bot (center G)).2 h
  omega

/-! ### Witness: upper equals lower -/

/-- A finite nilpotent group of order below 16 other than 8 is commutative. -/
theorem comm_of_small {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (h16 : Nat.card G < 16) (h8 : Nat.card G ≠ 8) (a b : G) : a * b = b * a := by
  have h5 : Nonempty
      ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (↑P : Subgroup G)) ≃* G) :=
    (Group.isNilpotent_of_finite_tfae.out 1 5).1 ‹_›
  obtain ⟨e⟩ := h5
  have key : ∀ x y : (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (↑P : Subgroup G)),
      x * y = y * x := by
    intro x y
    funext p P
    have hp : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hcard := P.card_eq_multiplicity
    have hk : (Nat.card G).factorization p ≤ 2 := by
      by_contra hc
      have h3 : (p : ℕ) ^ 3 ∣ Nat.card G :=
        (pow_dvd_pow _ (by omega : 3 ≤ (Nat.card G).factorization p)).trans
          (Nat.ordProj_dvd _ _)
      have hpos : 0 < Nat.card G := Nat.card_pos
      have hle := Nat.le_of_dvd hpos h3
      have h2 := hp.out.two_le
      have : (p : ℕ) < 3 := by
        by_contra hc3
        have := Nat.pow_le_pow_left (by omega : 3 ≤ (p : ℕ)) 3
        omega
      have hp2 : (p : ℕ) = 2 := by omega
      rw [hp2] at h3
      obtain ⟨m, hm⟩ := h3
      omega
    have hcomm : ∀ s t : (↑P : Subgroup G), s * t = t * s := by
      intro s t
      rcases (by omega : (Nat.card G).factorization p = 0 ∨ (Nat.card G).factorization p = 1 ∨
          (Nat.card G).factorization p = 2) with h0 | h1 | h2
      · rw [h0, pow_zero] at hcard
        have := (Nat.card_eq_one_iff_unique.1 hcard).1
        exact Subsingleton.elim _ _
      · rw [h1, pow_one] at hcard
        have := isCyclic_of_prime_card hcard
        exact (IsCyclic.commGroup (α := (↑P : Subgroup G))).mul_comm s t
      · rw [h2] at hcard
        exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard).is_comm.comm s t
    exact hcomm _ _
  have := congrArg e (key (e.symm a) (e.symm b))
  simpa using this

theorem interior_of_small {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (h16 : Nat.card G < 16) (i : ℕ) (hi0 : 0 < i) (hic : i < Group.nilpotencyClass G) :
    upperCentralSeries G i =
      (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass G - i) := by
  have hnc : ¬ ∀ a b : G, a * b = b * a := by
    intro h
    have : (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥ := by
      rw [Subgroup.top_lowerCentralSeries_one, eq_bot_iff, _root_.commutator_def, commutator_le]
      intro a _ b _
      rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact h a b
    have := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 this
    omega
  have h8 : Nat.card G = 8 := by
    by_contra h8
    exact hnc (comm_of_small h16 h8)
  have hZne : center G ≠ ⊥ := by
    have : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).1 (by omega)
    exact (IsPGroup.of_card (p := 2) (n := 3) h8).bot_lt_center.ne'
  have h2 := two_le_card_center hZne
  have hmul := card_center_mul (G := G)
  have hdvd : Nat.card (center G) ∣ 2 ^ 3 := by
    have := card_subgroup_dvd_card (center G)
    rwa [h8] at this
  have hZ : Nat.card (center G) = 2 := by
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · omega
    · simpa using hk'
    · exfalso
      rw [hk', h8] at hmul
      have hq : Nat.card (G ⧸ center G) = 2 := by omega
      have := isCyclic_of_prime_card hq
      exact hnc comm_of_cyclic_mod_center
    · exfalso
      apply hnc
      have : center G = ⊤ := eq_top_of_card_eq _ (by rw [hk', h8]; norm_num)
      intro a b
      exact (mem_center_iff.1 (this ▸ mem_top b : b ∈ center G)) a
  have hQ : Nat.card (G ⧸ center G) = 2 ^ 2 := by
    rw [hZ, h8] at hmul; omega
  have hQc := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hQ
  have hle : commutator G ≤ center G :=
    Normal.quotient_commutative_iff_commutator_le.1 hQc
  have h3 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one, eq_bot_iff, commutator_le]
    intro a ha b _
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.1 (hle ha) b).symm
  have hc := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h3
  have hi : i = 1 := by omega
  have hc2 : Group.nilpotencyClass G - i = 1 := by omega
  rw [hc2, hi, upperCentralSeries_one, Subgroup.top_lowerCentralSeries_one]
  symm
  have hne : commutator G ≠ ⊥ := by
    intro h
    apply hnc
    intro a b
    have : ⁅a, b⁆ ∈ commutator G := commutator_mem_commutator (mem_top a) (mem_top b)
    rw [h, mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  refine eq_of_le_of_card_ge hle ?_
  have := (one_lt_card_iff_ne_bot (commutator G)).2 hne
  omega

abbrev C2D4 := Multiplicative (ZMod 2) × DihedralGroup 4

theorem c2d4_center (x : C2D4) : x ∈ center C2D4 ↔ x.2 = 1 ∨ x.2 = DihedralGroup.r 2 := by
  rw [mem_center_iff]
  revert x
  decide

/-- `grp.nilpotent.false-upper-equals-lower.witness`. -/
theorem upper_equals_lower :
    Nat.card C2D4 = 16 ∧
    (∀ x : C2D4, x ∈ upperCentralSeries C2D4 1 ↔ x.2 = 1 ∨ x.2 = DihedralGroup.r 2) ∧
    Nat.card (upperCentralSeries C2D4 1) = 4 ∧
    upperCentralSeries C2D4 2 = ⊤ ∧
    (∀ x : C2D4, x ∈ (⊤ : Subgroup C2D4).lowerCentralSeries 1 ↔
      x = 1 ∨ x = (1, DihedralGroup.r 2)) ∧
    Nat.card ((⊤ : Subgroup C2D4).lowerCentralSeries 1) = 2 ∧
    (⊤ : Subgroup C2D4).lowerCentralSeries 2 = ⊥ ∧
    upperCentralSeries C2D4 1 ≠ (⊤ : Subgroup C2D4).lowerCentralSeries 1 ∧
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G], Nat.card G < 16 →
      ∀ i ≤ Group.nilpotencyClass G, upperCentralSeries G i =
        (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass G - i)) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] (c : ℕ), upperCentralSeries G c = ⊤ →
      (∀ k < c, upperCentralSeries G k ≠ ⊤) →
      ∀ i ≤ c, upperCentralSeries G i = (⊤ : Subgroup G).lowerCentralSeries (c - i) := by
  have hZ1 : ∀ x : C2D4, x ∈ upperCentralSeries C2D4 1 ↔ x.2 = 1 ∨ x.2 = DihedralGroup.r 2 := by
    intro x; rw [upperCentralSeries_one]; exact c2d4_center x
  have hcard1 : Nat.card (upperCentralSeries C2D4 1) = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hZ1), Nat.card_eq_fintype_card]
    decide
  have hZ2 : upperCentralSeries C2D4 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    rw [hZ1]
    have key : ∀ x y : C2D4, (x * y * x⁻¹ * y⁻¹).2 = 1 ∨
        (x * y * x⁻¹ * y⁻¹).2 = DihedralGroup.r 2 := by decide
    exact key x y
  have hmem : ∀ x : C2D4, x ∈ (⊤ : Subgroup C2D4).lowerCentralSeries 1 ↔
      x = 1 ∨ x = (1, DihedralGroup.r 2) := by
    intro x
    rw [Subgroup.top_lowerCentralSeries_one]
    constructor
    · intro hx
      let K : Subgroup C2D4 :=
        { carrier := {x | x = 1 ∨ x = (1, DihedralGroup.r 2)}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide
          inv_mem' := by
            rintro a (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide }
      have : commutator C2D4 ≤ K := by
        have key : ∀ a b : C2D4, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = (1, DihedralGroup.r 2) := by decide
        rw [_root_.commutator_def, commutator_le]
        exact fun a _ b _ => key a b
      exact this hx
    · rintro (rfl | rfl)
      · exact one_mem _
      · have : ((1, DihedralGroup.r 2) : C2D4) =
            ⁅((1, DihedralGroup.r 1) : C2D4), (1, DihedralGroup.sr 0)⁆ := by decide
        rw [this]
        exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hcard2 : Nat.card ((⊤ : Subgroup C2D4).lowerCentralSeries 1) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card]
    decide
  have h3 : (⊤ : Subgroup C2D4).lowerCentralSeries 2 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha b _
    rw [hmem] at ha
    rw [mem_bot]
    rcases ha with rfl | rfl
    · simp
    · have key : ∀ b : C2D4, ⁅((1, DihedralGroup.r 2) : C2D4), b⁆ = 1 := by decide
      exact key b
  have hne : upperCentralSeries C2D4 1 ≠ (⊤ : Subgroup C2D4).lowerCentralSeries 1 := by
    intro h
    have := hcard1
    rw [h, hcard2] at this
    exact absurd this (by norm_num)
  refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, hZ1, hcard1, hZ2, hmem, hcard2, h3, hne, ?_, ?_⟩
  · intro G _ _ _ h16 i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Nat.sub_zero, lowerCentralSeries_nilpotencyClass, upperCentralSeries_zero]
    rcases eq_or_lt_of_le hi with rfl | hic
    · rw [Nat.sub_self, upperCentralSeries_nilpotencyClass, Subgroup.lowerCentralSeries_zero]
    exact interior_of_small h16 i hi0 hic
  · intro h
    refine hne (h C2D4 2 hZ2 ?_ 1 (by norm_num))
    intro k hk htop
    have h1 : upperCentralSeries C2D4 1 = ⊤ := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact top_le_iff.1 (htop ▸ upperCentralSeries_mono C2D4 (Nat.zero_le 1))
      · exact htop
    rw [h1, card_top, Nat.card_eq_fintype_card] at hcard1
    exact absurd hcard1 (by decide)

/-! ### Witness: the upper series stops at 1 or at G -/

theorem nilpotent_of_small_center {G : Type*} [Group G] [Finite G] (h12 : Nat.card G < 12)
    (hZ : center G ≠ ⊥) : Group.IsNilpotent G := by
  have h2 := two_le_card_center hZ
  have hmul := card_center_mul (G := G)
  have hq5 : Nat.card (G ⧸ center G) ≤ 5 := by
    by_contra hc
    have := Nat.mul_le_mul h2 (by omega : 6 ≤ Nat.card (G ⧸ center G))
    omega
  have hq0 : 0 < Nat.card (G ⧸ center G) := Nat.card_pos
  have of_cyc : IsCyclic (G ⧸ center G) → Group.IsNilpotent G := by
    intro _
    let : CommGroup G :=
      { (inferInstance : Group G) with mul_comm := comm_of_cyclic_mod_center }
    exact CommGroup.isNilpotent
  rcases (by omega : Nat.card (G ⧸ center G) = 1 ∨ Nat.card (G ⧸ center G) = 2 ∨
      Nat.card (G ⧸ center G) = 3 ∨ Nat.card (G ⧸ center G) = 4 ∨
      Nat.card (G ⧸ center G) = 5) with h | h | h | h | h
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    exact of_cyc inferInstance
  · exact of_cyc (isCyclic_of_prime_card h)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact of_cyc (isCyclic_of_prime_card h)
  · have h8 : Nat.card G = 2 ^ 3 := by
      rw [h] at hmul
      have : Nat.card (center G) = 2 := by omega
      omega
    exact (IsPGroup.of_card h8).isNilpotent
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact of_cyc (isCyclic_of_prime_card h)

theorem d6_center (x : DihedralGroup 6) :
    x ∈ center (DihedralGroup 6) ↔ x = 1 ∨ x = DihedralGroup.r 3 := by
  rw [mem_center_iff]; revert x; decide

theorem dic3_center (x : QuaternionGroup 3) :
    x ∈ center (QuaternionGroup 3) ↔ x = 1 ∨ x = QuaternionGroup.a 3 := by
  rw [mem_center_iff]; revert x; decide

theorem two_eq_one_of_center {G : Type*} [Group G] [Fintype G] [DecidableEq G] (z : G)
    (hc : ∀ x, x ∈ center G ↔ x = 1 ∨ x = z) (hz : z ≠ 1)
    (h2 : ∀ x : G, (∀ y, x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = z) → x = 1 ∨ x = z)
    (hbig : ∃ x : G, ¬ (x = 1 ∨ x = z)) :
    (∀ i, 1 ≤ i → upperCentralSeries G i = center G) ∧ Nat.card (center G) = 2 ∧
      center G ≠ ⊥ ∧ center G ≠ ⊤ := by
  have h21 : upperCentralSeries G 2 = upperCentralSeries G 1 := by
    refine le_antisymm (fun x hx => ?_) (upperCentralSeries_mono G (by norm_num))
    rw [mem_upperCentralSeries_succ_iff] at hx
    rw [upperCentralSeries_one] at hx ⊢
    exact (hc x).2 (h2 x fun y => (hc _).1 (hx y))
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [upper_stall h21 i hi, upperCentralSeries_one]
  · rw [Nat.card_congr (Equiv.subtypeEquivRight hc), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have : (Finset.univ.filter fun x : G => x = 1 ∨ x = z) = {1, z} := by
      ext x; simp
    rw [this, Finset.card_pair (Ne.symm hz)]
  · intro h
    have : z ∈ center G := (hc z).2 (Or.inr rfl)
    rw [h, mem_bot] at this
    exact hz this
  · intro h
    obtain ⟨x, hx⟩ := hbig
    exact hx ((hc x).1 (h ▸ mem_top x))

/-- `grp.nilpotent.false-upper-series-reaches-1-or-g.witness`. -/
theorem upper_reaches_one_or_top :
    Nat.card (DihedralGroup 6) = 12 ∧
    center (DihedralGroup 6) = zpowers (DihedralGroup.r 3) ∧
    (∀ i, 1 ≤ i → upperCentralSeries (DihedralGroup 6) i = center (DihedralGroup 6)) ∧
    Nat.card (center (DihedralGroup 6)) = 2 ∧
    center (DihedralGroup 6) ≠ ⊥ ∧ center (DihedralGroup 6) ≠ ⊤ ∧
    Nonempty (DihedralGroup 6 ≃* Multiplicative (ZMod 2) × DihedralGroup 3) ∧
    Nat.card (QuaternionGroup 3) = 12 ∧
    (∀ i, 1 ≤ i → upperCentralSeries (QuaternionGroup 3) i = center (QuaternionGroup 3)) ∧
    center (QuaternionGroup 3) ≠ ⊥ ∧ center (QuaternionGroup 3) ≠ ⊤ ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 →
      (∀ i, upperCentralSeries G i = ⊥) ∨ ∃ n, upperCentralSeries G n = ⊤) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
      upperCentralSeries G (n + 1) = upperCentralSeries G n →
      upperCentralSeries G n = ⊥ ∨ upperCentralSeries G n = ⊤ := by
  obtain ⟨d1, d2, d3, d4⟩ := two_eq_one_of_center (DihedralGroup.r 3 : DihedralGroup 6)
    d6_center (by decide) (by decide) ⟨DihedralGroup.r 1, by decide⟩
  obtain ⟨q1, _, q3, q4⟩ := two_eq_one_of_center (QuaternionGroup.a 3 : QuaternionGroup 3)
    dic3_center (by decide) (by decide) ⟨QuaternionGroup.a 1, by decide⟩
  have hz : center (DihedralGroup 6) = zpowers (DihedralGroup.r 3) := by
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ((d6_center _).2 (Or.inr rfl)))
    rcases (d6_center x).1 hx with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  have hiso : Nonempty (DihedralGroup 6 ≃* Multiplicative (ZMod 2) × DihedralGroup 3) := by
    -- r ↦ (z, r^2) of order 6, s ↦ (1, s)
    let f : DihedralGroup 6 → Multiplicative (ZMod 2) × DihedralGroup 3 := fun x =>
      match x with
      | .r i => (Multiplicative.ofAdd (i.val : ZMod 2), DihedralGroup.r (i.val : ZMod 3))
      | .sr i => (Multiplicative.ofAdd (i.val : ZMod 2), DihedralGroup.sr (i.val : ZMod 3))
    have hm : ∀ x y, f (x * y) = f x * f y := by decide
    have hb : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨by decide, by decide⟩
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hm) hb⟩
  refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, hz, d1, d2, d3, d4, hiso,
    by rw [Nat.card_eq_fintype_card]; rfl, q1, q3, q4, ?_, ?_⟩
  · intro G _ _ h12
    by_cases hZ : center G = ⊥
    · left
      intro i
      have h10 : upperCentralSeries G (0 + 1) = upperCentralSeries G 0 := by
        rw [upperCentralSeries_zero]; rw [zero_add, upperCentralSeries_one, hZ]
      rw [upper_stall h10 i (Nat.zero_le _), upperCentralSeries_zero]
    · right
      have := nilpotent_of_small_center h12 hZ
      exact IsNilpotent.nilpotent G
  · intro h
    have := h (DihedralGroup 6) 1 (by rw [d1 1 le_rfl, d1 2 (by norm_num)])
    rw [d1 1 le_rfl] at this
    exact this.elim d3 d4

/-! ### Witness: upper terms have order p^i -/

theorem q8_center (x : QuaternionGroup 2) :
    x ∈ center (QuaternionGroup 2) ↔ x = 1 ∨ x = QuaternionGroup.a 2 := by
  rw [mem_center_iff]; revert x; decide

/-- `grp.nilpotent.false-upper-terms-have-order-p-to-the-i.witness`. -/
theorem upper_terms_order :
    Nat.card (QuaternionGroup 2) = 2 ^ 3 ∧
    (∀ x : QuaternionGroup 2, x ∈ upperCentralSeries (QuaternionGroup 2) 1 ↔
      x = 1 ∨ x = QuaternionGroup.a 2) ∧
    Nat.card (upperCentralSeries (QuaternionGroup 2) 1) = 2 ∧
    upperCentralSeries (QuaternionGroup 2) 2 = ⊤ ∧
    Nat.card (upperCentralSeries (QuaternionGroup 2) 2) = 8 ∧
    (∀ (p : ℕ) (G : Type*) [CommGroup G], p.Prime → Nat.card G = p ^ 2 →
      Nat.card (upperCentralSeries G 1) = p ^ 2) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (p n i : ℕ), p.Prime →
      Nat.card G = p ^ n → i ≤ n → i ≤ Group.nilpotencyClass G →
      Nat.card (upperCentralSeries G i) = p ^ i := by
  have hc : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have hZ1 : ∀ x : QuaternionGroup 2, x ∈ upperCentralSeries (QuaternionGroup 2) 1 ↔
      x = 1 ∨ x = QuaternionGroup.a 2 := by
    intro x; rw [upperCentralSeries_one]; exact q8_center x
  have hcard1 : Nat.card (upperCentralSeries (QuaternionGroup 2) 1) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hZ1), Nat.card_eq_fintype_card]
    decide
  have hZ2 : upperCentralSeries (QuaternionGroup 2) 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    rw [hZ1]
    have key : ∀ x y : QuaternionGroup 2, x * y * x⁻¹ * y⁻¹ = 1 ∨
        x * y * x⁻¹ * y⁻¹ = QuaternionGroup.a 2 := by decide
    exact key x y
  have hcard2 : Nat.card (upperCentralSeries (QuaternionGroup 2) 2) = 8 := by
    rw [hZ2, card_top, hc]; norm_num
  refine ⟨hc, hZ1, hcard1, hZ2, hcard2, ?_, ?_⟩
  · intro p G _ _ h
    rw [upperCentralSeries_one, CommGroup.center_eq_top, card_top, h]
  · intro h
    have : Group.IsNilpotent (QuaternionGroup 2) :=
      (IsPGroup.of_card (p := 2) hc).isNilpotent
    have hcl : 2 ≤ Group.nilpotencyClass (QuaternionGroup 2) := by
      by_contra hcl
      have := upperCentralSeries_eq_top_iff_nilpotencyClass_le.2
        (show Group.nilpotencyClass (QuaternionGroup 2) ≤ 1 by omega)
      rw [this, card_top, hc] at hcard1
      exact absurd hcard1 (by norm_num)
    have := h (QuaternionGroup 2) 2 3 2 Nat.prime_two hc (by norm_num) hcl
    rw [hcard2] at this
    exact absurd this (by norm_num)

/-! ### Solution 01: a group of order 12 inside `S_7` -/

set_option maxRecDepth 100000

def permA : Equiv.Perm (Fin 7) := c[0, 1, 2]

def permB : Equiv.Perm (Fin 7) := c[1, 2] * c[3, 4, 5, 6]

/-- `a b²`, an element of order 6. -/
def permU : Equiv.Perm (Fin 7) := permA * permB ^ 2

theorem U6 : permU ^ 6 = 1 := by decide

theorem V2 : permB * permB = permU ^ 3 := by decide

theorem UV : permU * permB = permB * permU ^ 5 := by decide

theorem U_pow_mod (n : ℕ) : permU ^ (n % 6) = permU ^ n := (pow_eq_pow_mod n U6).symm

theorem U_add (i j : ZMod 6) : permU ^ (i + j).val = permU ^ i.val * permU ^ j.val := by
  rw [ZMod.val_add, U_pow_mod, pow_add]

theorem U_past (i : ZMod 6) : permU ^ i.val * permB = permB * permU ^ (-i).val := by
  have h : ∀ n : ℕ, permU ^ n * permB = permB * permU ^ (5 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, UV, ← mul_assoc, ih, mul_assoc, ← pow_add, mul_add, mul_one]
  have h5 : (-i).val = (5 * i.val) % 6 := by revert i; decide
  rw [h, h5, U_pow_mod]

/-- The embedding of the dicyclic group of order 12. -/
def fQ : QuaternionGroup 3 →* Equiv.Perm (Fin 7) :=
  MonoidHom.mk' (fun x => match x with
    | .a i => permU ^ (show ZMod 6 from i).val
    | .xa i => permB * permU ^ (show ZMod 6 from i).val) (by
    have hsub : ∀ i j : ZMod 6, permU ^ (-i).val * permU ^ j.val = permU ^ (j - i).val := by
      intro i j; rw [← U_add, neg_add_eq_sub]
    rintro (i | i) (j | j)
    · exact U_add i j
    · show permB * permU ^ (show ZMod 6 from j - i).val =
        permU ^ (show ZMod 6 from i).val * (permB * permU ^ (show ZMod 6 from j).val)
      rw [← mul_assoc, U_past, mul_assoc, hsub]
    · show permB * permU ^ (show ZMod 6 from i + j).val =
        permB * permU ^ (show ZMod 6 from i).val * permU ^ (show ZMod 6 from j).val
      rw [mul_assoc, ← U_add]
    · show permU ^ (show ZMod 6 from 3 + j - i).val =
        permB * permU ^ (show ZMod 6 from i).val * (permB * permU ^ (show ZMod 6 from j).val)
      rw [mul_assoc, ← mul_assoc (permU ^ _) permB, U_past, mul_assoc, hsub, ← mul_assoc, V2]
      have e : (3 : ZMod 6).val = 3 := rfl
      rw [show (3 : ZMod (2 * 3)) + j - i = (3 : ZMod 6) + (j - i) from add_sub_assoc _ _ _,
        U_add, e])

theorem fQ_injective : Function.Injective fQ := by
  rw [injective_iff_map_eq_one]
  decide

theorem fQ_a : fQ (.a 4) = permA := by decide

theorem fQ_b : fQ (.xa 0) = permB := by decide

theorem fQ_range : fQ.range = Subgroup.closure {permA, permB} := by
  have hA : permA ∈ Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 7))) :=
    subset_closure (by simp)
  have hB : permB ∈ Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 7))) :=
    subset_closure (by simp)
  have hU : permU ∈ Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 7))) :=
    mul_mem hA (pow_mem hB _)
  refine le_antisymm ?_ ((closure_le _).2 ?_)
  · rintro _ ⟨(i | i), rfl⟩
    · exact pow_mem hU _
    · exact mul_mem hB (pow_mem hU _)
  · rintro x (rfl | rfl)
    · exact ⟨_, fQ_a⟩
    · exact ⟨_, fQ_b⟩

theorem Q3_series :
    (∀ i, 1 ≤ i → upperCentralSeries (QuaternionGroup 3) i = center (QuaternionGroup 3)) ∧
    (∀ i, 1 ≤ i → (⊤ : Subgroup (QuaternionGroup 3)).lowerCentralSeries i =
      zpowers (QuaternionGroup.a 4)) := by
  refine ⟨(two_eq_one_of_center (QuaternionGroup.a 3 : QuaternionGroup 3) dic3_center
    (by decide) (by decide) ⟨QuaternionGroup.a 1, by decide⟩).1, ?_⟩
  let A : QuaternionGroup 3 := .a 4
  let B : QuaternionGroup 3 := .xa 0
  have hA3 : A ^ 3 = 1 := by decide
  have hmem : ∀ x : QuaternionGroup 3, x = 1 ∨ x = A ∨ x = A ^ 2 → x ∈ zpowers A := by
    rintro x (rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
    · exact pow_mem (mem_zpowers _) 2
  have hle1 : commutator (QuaternionGroup 3) ≤ zpowers A := by
    have key : ∀ a b : QuaternionGroup 3, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = A ∨ ⁅a, b⁆ = A ^ 2 := by
      decide
    rw [_root_.commutator_def, commutator_le]
    exact fun a _ b _ => hmem _ (key a b)
  have hA1 : A = ⁅A⁻¹, B⁻¹⁆ := by decide
  have hA2 : A = ⁅A ^ 2, B⁆ := by decide
  have h1 : (⊤ : Subgroup (QuaternionGroup 3)).lowerCentralSeries 1 = zpowers A := by
    rw [Subgroup.top_lowerCentralSeries_one]
    refine le_antisymm hle1 (zpowers_le.2 ?_)
    have := commutator_mem_commutator (mem_top A⁻¹) (mem_top B⁻¹)
    rwa [← hA1] at this
  have h2 : (⊤ : Subgroup (QuaternionGroup 3)).lowerCentralSeries 2 =
      (⊤ : Subgroup (QuaternionGroup 3)).lowerCentralSeries 1 := by
    refine le_antisymm (Subgroup.lowerCentralSeries_antitone ⊤ (by norm_num)) ?_
    conv_rhs => rw [Subgroup.lowerCentralSeries_succ, h1]
    rw [h1]
    refine zpowers_le.2 ?_
    have := commutator_mem_commutator (pow_mem (mem_zpowers A) 2) (mem_top B)
    rwa [← hA2] at this
  intro i hi
  rw [lower_stall h2 i hi, h1]

/-- `x.grp.nilpotent.central-series.01.solution`. -/
theorem central_series_01 :
    let G := Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 7)))
    let a : G := ⟨permA, subset_closure (by simp)⟩
    let b : G := ⟨permB, subset_closure (by simp)⟩
    permB⁻¹ * permA * permB = permA⁻¹ ∧ Nat.card G = 12 ∧
    (∀ i, 1 ≤ i → ∀ x : G, x ∈ upperCentralSeries G i ↔ x = 1 ∨ x = b ^ 2) ∧
    b ^ 2 ≠ 1 ∧
    (∀ i, 1 ≤ i → (⊤ : Subgroup G).lowerCentralSeries i = zpowers a) ∧
    orderOf a = 3 ∧ (∀ x : G, ∃ i : Fin 3, ∃ j : Fin 4, x = a ^ i.val * b ^ j.val) := by
  intro G a b
  let e : QuaternionGroup 3 ≃* G :=
    (MonoidHom.ofInjective fQ_injective).trans (MulEquiv.subgroupCongr fQ_range)
  have ea : e (.a 4) = a := Subtype.ext fQ_a
  have eb : e (.xa 0) = b := Subtype.ext fQ_b
  have eb2 : e (.a 3) = b ^ 2 := by
    rw [← eb, ← map_pow]; congr 1
  have hinv : ∀ x : G, ∀ q : QuaternionGroup 3, e.symm x = q ↔ x = e q :=
    fun x q => e.symm_apply_eq
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; rfl
  · intro i hi x
    have h := comap_upperCentralSeries (G := G) e i
    have : x ∈ upperCentralSeries G i ↔ e.symm x ∈ upperCentralSeries (QuaternionGroup 3) i := by
      rw [← h, mem_comap]; simp
    rw [this, Q3_series.1 i hi, dic3_center, hinv, hinv, map_one, eb2]
  · rw [← eb2, Ne, ← map_one e, e.injective.eq_iff]; decide
  · intro i hi
    have h := Subgroup.map_lowerCentralSeries (⊤ : Subgroup (QuaternionGroup 3))
      (e : QuaternionGroup 3 →* G) i
    rw [map_top_of_surjective _ (show Function.Surjective (e : QuaternionGroup 3 →* G) from
      e.surjective), Q3_series.2 i hi, MonoidHom.map_zpowers] at h
    rw [← h]; exact congrArg zpowers ea
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [← ea, MulEquiv.orderOf_eq]
    exact orderOf_eq_prime (by decide) (by decide)
  · intro x
    have key : ∀ q : QuaternionGroup 3, ∃ i : Fin 3, ∃ j : Fin 4,
        q = (.a 4) ^ i.val * (.xa 0) ^ j.val := by decide
    obtain ⟨i, j, h⟩ := key (e.symm x)
    refine ⟨i, j, ?_⟩
    rw [← ea, ← eb, ← map_pow, ← map_pow, ← map_mul, ← h, e.apply_symm_apply]

/-! ### Solution 02: which chains are central series -/

/-- The chain with the listed terms, followed by the whole group. -/
def chain {G : Type*} [Group G] (l : List (Subgroup G)) : ℕ → Subgroup G := fun n => l.getD n ⊤

open DihedralGroup QuaternionGroup

def Z4 : Subgroup (DihedralGroup 4) := zpowers (r 2)
def R4 : Subgroup (DihedralGroup 4) := zpowers (r 1)
def S4' : Subgroup (DihedralGroup 4) := zpowers (sr 0)
def K4 : Subgroup (DihedralGroup 4) := Subgroup.closure {r 2, sr 0}
def I8 : Subgroup (QuaternionGroup 2) := zpowers (a 1)
def M8 : Subgroup (QuaternionGroup 2) := zpowers (a 2)

def v4elts : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

def V4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x ∈ v4elts}
  one_mem' := by show (1 : Equiv.Perm (Fin 4)) ∈ v4elts; decide
  mul_mem' := fun {a b} ha hb => by
    have : ∀ a ∈ v4elts, ∀ b ∈ v4elts, a * b ∈ v4elts := by decide
    exact this a ha b hb
  inv_mem' := fun {a} ha => by
    have : ∀ a ∈ v4elts, a⁻¹ ∈ v4elts := by decide
    exact this a ha

instance : DecidablePred (· ∈ V4) := fun x => inferInstanceAs (Decidable (x ∈ v4elts))

theorem K4_mem {x : DihedralGroup 4} (hx : x ∈ K4) :
    x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := by
  let K : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq] <;> decide
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide }
  have : K4 ≤ K := by
    refine (closure_le _).2 ?_
    rintro y (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  exact this hx

theorem d4_comm_mem (x g : DihedralGroup 4) : x * g * x⁻¹ * g⁻¹ ∈ Z4 := by
  have h : x * g * x⁻¹ * g⁻¹ = 1 ∨ x * g * x⁻¹ * g⁻¹ = r 2 := by revert x g; decide
  rcases h with h | h <;> rw [h]
  · exact one_mem _
  · exact mem_zpowers _

theorem Z4_mem {x : DihedralGroup 4} (hx : x ∈ Z4) : x = 1 ∨ x = r 2 := by
  have : x ∈ center (DihedralGroup 4) ∧ (x = 1 ∨ x = r 2) := by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    have hk : (r 2 : DihedralGroup 4) ^ k = r 2 ^ (k % 2) :=
      zpow_eq_zpow_emod' k (show (r 2 : DihedralGroup 4) ^ 2 = 1 by decide)
    have h0 := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [hk, h]
    · exact ⟨one_mem _, Or.inl rfl⟩
    · rw [zpow_one]
      exact ⟨mem_center_iff.2 (by decide), Or.inr rfl⟩
  exact this.2

theorem q8_comm_mem (x g : QuaternionGroup 2) : x * g * x⁻¹ * g⁻¹ ∈ M8 := by
  have h : x * g * x⁻¹ * g⁻¹ = 1 ∨ x * g * x⁻¹ * g⁻¹ = a 2 := by revert x g; decide
  rcases h with h | h <;> rw [h]
  · exact one_mem _
  · exact mem_zpowers _

theorem M8_le_center : M8 ≤ center (QuaternionGroup 2) :=
  zpowers_le.2 ((q8_center _).2 (Or.inr rfl))

theorem step_central {G : Type*} [Group G] {x : G} (hx : x ∈ center G) (g : G) :
    x * g * x⁻¹ * g⁻¹ = 1 := by
  rw [← mem_center_iff.1 hx g]; group

/-- `x.grp.nilpotent.central-series.02.solution`. -/
theorem central_series_02 :
    -- (a)
    ¬ IsAscendingCentralSeries (chain [⊥, R4]) ∧
    -- (b)
    (IsAscendingCentralSeries (chain [⊥, Z4, K4]) ∧ Monotone (chain [⊥, Z4, K4]) ∧
      Z4 ≠ ⊥ ∧ Z4 ≠ K4 ∧ K4 ≠ ⊤ ∧
      upperCentralSeries (DihedralGroup 4) 1 ≠ ⊤ ∧ upperCentralSeries (DihedralGroup 4) 2 = ⊤) ∧
    -- (c)
    (¬ IsAscendingCentralSeries (chain [⊥, S4', K4]) ∧ ¬ S4'.Normal) ∧
    -- (d)
    ¬ IsAscendingCentralSeries (chain [⊥, I8]) ∧
    -- (e)
    (IsAscendingCentralSeries (chain [⊥, M8, I8]) ∧ Monotone (chain [⊥, M8, I8])) ∧
    -- (f)
    (¬ IsAscendingCentralSeries (chain [⊥, V4, alternatingGroup (Fin 4)]) ∧
      V4.Normal ∧ (alternatingGroup (Fin 4)).Normal ∧ V4 ≤ alternatingGroup (Fin 4) ∧
      (∀ x y : Equiv.Perm (Fin 4), x ∈ V4 → y ∈ V4 → x * y = y * x) ∧
      Nat.card V4 = 4 ∧ V4.relIndex (alternatingGroup (Fin 4)) = 3 ∧
      (alternatingGroup (Fin 4)).index = 2) := by
  have hr1 : (r 1 : DihedralGroup 4) ∈ R4 := mem_zpowers _
  have hs : (sr 0 : DihedralGroup 4) ∈ S4' := mem_zpowers _
  have ha1 : (a 1 : QuaternionGroup 2) ∈ I8 := mem_zpowers _
  have hZK : Z4 ≤ K4 := zpowers_le.2 (subset_closure (by simp))
  have hMI : M8 ≤ I8 := zpowers_le.2 (by
    have : (a 2 : QuaternionGroup 2) = a 1 ^ 2 := by decide
    rw [this]; exact pow_mem ha1 2)
  refine ⟨?_, ⟨⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨⟨rfl, ?_⟩, ?_⟩,
    ?_, ?_, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, h⟩
    have : (r 1 * sr 0 * (r 1)⁻¹ * (sr 0)⁻¹ : DihedralGroup 4) ∈ (⊥ : Subgroup _) :=
      h (r 1) 0 hr1 (sr 0)
    rw [mem_bot] at this
    revert this; decide
  · intro x n hx g
    match n, hx with
    | 0, hx =>
      have h : x = 1 ∨ x = r 2 := Z4_mem hx
      show _ ∈ (⊥ : Subgroup (DihedralGroup 4))
      rw [mem_bot]
      rcases h with rfl | rfl <;> revert g <;> decide
    | 1, hx =>
      show _ ∈ Z4
      exact d4_comm_mem _ _
    | 2, _ =>
      show _ ∈ K4
      exact hZK (d4_comm_mem _ _)
    | n + 3, _ => exact mem_top _
  · refine monotone_nat_of_le_succ fun n => ?_
    match n with
    | 0 => exact bot_le
    | 1 => exact hZK
    | 2 => exact le_top
    | n + 3 => exact le_rfl
  · intro h
    have : (r 2 : DihedralGroup 4) ∈ Z4 := mem_zpowers _
    rw [h, mem_bot] at this
    revert this; decide
  · intro h
    have : (sr 0 : DihedralGroup 4) ∈ K4 := subset_closure (by simp)
    rw [← h] at this
    exact absurd (Z4_mem this) (by decide)
  · intro h
    have : (r 1 : DihedralGroup 4) ∈ K4 := h ▸ mem_top _
    exact absurd (K4_mem this) (by decide)
  · rw [upperCentralSeries_one]
    intro h
    have : (r 1 : DihedralGroup 4) ∈ center (DihedralGroup 4) := h ▸ mem_top _
    have := mem_center_iff.1 this (sr 0)
    revert this; decide
  · rw [eq_top_iff]
    intro x _
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    rw [upperCentralSeries_one]
    have hZc : Z4 ≤ center (DihedralGroup 4) := zpowers_le.2 (mem_center_iff.2 (by decide))
    exact hZc (d4_comm_mem _ _)
  · rintro ⟨_, h⟩
    have : (sr 0 * r 1 * (sr 0)⁻¹ * (r 1)⁻¹ : DihedralGroup 4) ∈ (⊥ : Subgroup _) :=
      h (sr 0) 0 hs (r 1)
    rw [mem_bot] at this
    revert this; decide
  · intro h
    have h1 := h.conj_mem _ hs (r 1)
    have h2 : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 2 := by decide
    rw [h2] at h1
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h1
    have hk' : (sr 0 : DihedralGroup 4) ^ k = sr 0 ^ (k % 2) :=
      zpow_eq_zpow_emod' k (show (sr 0 : DihedralGroup 4) ^ 2 = 1 by decide)
    have h0 := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [hk', h] at hk
    · rw [zpow_zero] at hk; revert hk; decide
    · rw [zpow_one] at hk; revert hk; decide
  · rintro ⟨_, h⟩
    have : (a 1 * xa 0 * (a 1)⁻¹ * (xa 0)⁻¹ : QuaternionGroup 2) ∈ (⊥ : Subgroup _) :=
      h (a 1) 0 ha1 (xa 0)
    rw [mem_bot] at this
    revert this; decide
  · intro x n hx g
    match n, hx with
    | 0, hx =>
      show _ ∈ (⊥ : Subgroup (QuaternionGroup 2))
      rw [mem_bot]
      exact step_central (M8_le_center hx) g
    | 1, _ =>
      show _ ∈ M8
      exact q8_comm_mem _ _
    | 2, _ =>
      show _ ∈ I8
      exact hMI (q8_comm_mem _ _)
    | n + 3, _ => exact mem_top _
  · refine monotone_nat_of_le_succ fun n => ?_
    match n with
    | 0 => exact bot_le
    | 1 => exact hMI
    | 2 => exact le_top
    | n + 3 => exact le_rfl
  · rintro ⟨_, h⟩
    have hx : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) ∈ V4 := by decide
    have := h _ 0 hx (c[0, 1, 2])
    change _ ∈ (⊥ : Subgroup (Equiv.Perm (Fin 4))) at this
    rw [mem_bot] at this
    revert this; decide
  · refine ⟨fun n hn g => ?_⟩
    have : ∀ n ∈ v4elts, ∀ g : Equiv.Perm (Fin 4), g * n * g⁻¹ ∈ v4elts := by decide
    exact this n hn g
  · intro x hx
    have : ∀ x ∈ v4elts, Equiv.Perm.sign x = 1 := by decide
    exact Equiv.Perm.mem_alternatingGroup.2 (this x hx)
  · intro x y hx hy
    have : ∀ x ∈ v4elts, ∀ y ∈ v4elts, x * y = y * x := by decide
    exact this x hx y hy
  · rw [Nat.card_eq_fintype_card]; decide
  · have hA : (alternatingGroup (Fin 4)).index = 2 := alternatingGroup.index_eq_two
    have hV : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
    have hle : V4 ≤ alternatingGroup (Fin 4) := by
      intro x hx
      have : ∀ x ∈ v4elts, Equiv.Perm.sign x = 1 := by decide
      exact Equiv.Perm.mem_alternatingGroup.2 (this x hx)
    have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; rfl
    have h1 := (alternatingGroup (Fin 4)).card_mul_index
    rw [hA, h24] at h1
    have h2 := relIndex_mul_index hle
    have h3 := V4.card_mul_index
    rw [hV, h24] at h3
    rw [hA] at h2
    omega
  · exact alternatingGroup.index_eq_two

/-! ### Solution 03: true or false -/

theorem upper_of_center_bot {G : Type*} [Group G] (h : center G = ⊥) (i : ℕ) :
    upperCentralSeries G i = ⊥ := by
  have h10 : upperCentralSeries G (0 + 1) = upperCentralSeries G 0 := by
    rw [upperCentralSeries_zero]; rw [zero_add, upperCentralSeries_one, h]
  rw [upper_stall h10 i (Nat.zero_le _), upperCentralSeries_zero]

/-- `x.grp.nilpotent.central-series.03.solution`. -/
theorem central_series_03 :
    (∀ (G : Type u) [Group G], center G = ⊥ → ∀ i, upperCentralSeries G i = ⊥) ∧
    (∀ (G : Type v) [Group G], commutator G = ⊤ →
      ∀ i, (⊤ : Subgroup G).lowerCentralSeries i = ⊤) ∧
    (∀ (G : Type w) [Group G], upperCentralSeries G 2 = upperCentralSeries G 1 →
      ∀ i, 1 ≤ i → upperCentralSeries G i = upperCentralSeries G 1) ∧
    (center (Equiv.Perm (Fin 3)) = ⊥ ∧ commutator (Equiv.Perm (Fin 3)) ≠ ⊤ ∧
      ¬ ∀ (G : Type) [Group G], center G = ⊥ → commutator G = ⊤) ∧
    (∀ (G : Type z) [Group G] [Nontrivial G] (c : ℕ), upperCentralSeries G c = ⊤ →
      center G ≠ ⊥) := by
  have hc : center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_center_iff] at hx
    rw [mem_bot]
    revert x
    decide
  have hd : commutator (Equiv.Perm (Fin 3)) ≠ ⊤ := by
    intro h
    have hle : commutator (Equiv.Perm (Fin 3)) ≤ alternatingGroup (Fin 3) := by
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv]
      rw [mul_comm (Equiv.Perm.sign a), mul_inv_cancel_right, mul_inv_cancel]
    rw [h, top_le_iff] at hle
    have : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := hle ▸ mem_top _
    rw [Equiv.Perm.mem_alternatingGroup] at this
    revert this; decide
  refine ⟨fun G _ => upper_of_center_bot, ?_, ?_, ⟨hc, hd, fun h => hd (h _ hc)⟩, ?_⟩
  · intro G _ h i
    have h1 : (⊤ : Subgroup G).lowerCentralSeries (0 + 1) =
        (⊤ : Subgroup G).lowerCentralSeries 0 := by
      rw [zero_add, Subgroup.top_lowerCentralSeries_one, Subgroup.lowerCentralSeries_zero, h]
    rw [lower_stall h1 i (Nat.zero_le _), Subgroup.lowerCentralSeries_zero]
  · intro G _ h i hi
    exact upper_stall h i hi
  · intro G _ _ c h hZ
    rw [upper_of_center_bot hZ c] at h
    exact bot_ne_top h

/-! ### Solution 04: the image of the centre in a quotient -/

theorem center_image_le {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (center G).map (QuotientGroup.mk' N) ≤ center (G ⧸ N) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_center_iff]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [← map_mul, ← map_mul, mem_center_iff.1 hx g]

theorem comm_image {G : Type*} [CommGroup G] (N : Subgroup G) :
    (center G).map (QuotientGroup.mk' N) = center (G ⧸ N) := by
  rw [CommGroup.center_eq_top, map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
    CommGroup.center_eq_top]

/-- `x.grp.nilpotent.central-series.04.solution`. -/
theorem central_series_04 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      (center G).map (QuotientGroup.mk' N) ≤ center (G ⧸ N)) ∧
    (∀ (G : Type*) [CommGroup G] (N : Subgroup G),
      (center G).map (QuotientGroup.mk' N) = center (G ⧸ N)) ∧
    ((alternatingGroup (Fin 3)).index = 2 ∧ center (Equiv.Perm (Fin 3)) = ⊥ ∧
      (center (Equiv.Perm (Fin 3))).map (QuotientGroup.mk' (alternatingGroup (Fin 3))) <
        center (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      center (DihedralGroup 4) = zpowers (DihedralGroup.r 2) ∧
      ∀ [(center (DihedralGroup 4)).Normal],
        Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 4 ∧
        (center (DihedralGroup 4)).map (QuotientGroup.mk' (center (DihedralGroup 4))) <
          center (DihedralGroup 4 ⧸ center (DihedralGroup 4))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ (N : Subgroup G) [N.Normal],
      N ≤ center G → (center G).map (QuotientGroup.mk' N) = center (G ⧸ N)) := by
  have hc3 : center (Equiv.Perm (Fin 3)) = ⊥ :=
    central_series_03.{0, 0, 0, 0}.2.2.2.1.1
  have hA : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  refine ⟨fun G _ N _ => center_image_le N, fun G _ N => comm_image N, ⟨hA, hc3, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hc3, Subgroup.map_bot, bot_lt_iff_ne_bot]
    have h2 : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := hA
    have := isCyclic_of_prime_card h2
    have htop : center (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_center_iff]
      intro y
      exact (IsCyclic.commGroup (α := Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))).mul_comm y x
    rw [htop]
    intro h
    have := congrArg (fun K : Subgroup (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) =>
      Nat.card K) h
    simp only [card_top, card_bot] at this
    omega
  · rw [Nat.card_eq_fintype_card]; rfl
  · have hmem : ∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = r 2 := by
      intro x; rw [mem_center_iff]; revert x; decide
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 ((hmem _).2 (Or.inr rfl)))
    rcases (hmem x).1 hx with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  · intro _
    have hmem : ∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = r 2 := by
      intro x; rw [mem_center_iff]; revert x; decide
    have hz : Nat.card (center (DihedralGroup 4)) = 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card]
      decide
    have hD : Nat.card (DihedralGroup 4) = 8 := by rw [Nat.card_eq_fintype_card]; rfl
    have hq : Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 2 ^ 2 := by
      have := card_center_mul (G := DihedralGroup 4)
      rw [hz, hD] at this; omega
    refine ⟨hq, ?_⟩
    rw [QuotientGroup.map_mk'_self, bot_lt_iff_ne_bot]
    have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hq
    have htop : center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_center_iff]
      intro y
      exact hcomm.is_comm.comm y x
    rw [htop]
    intro h
    have := congrArg (fun K : Subgroup (DihedralGroup 4 ⧸ center (DihedralGroup 4)) =>
      Nat.card K) h
    simp only [card_top, card_bot, hq] at this
    omega
  · intro G _ _ h8 N _ hN
    by_cases hZ : center G = ⊥
    · have hNb : N = ⊥ := le_bot_iff.1 (hZ ▸ hN)
      refine le_antisymm (center_image_le N) fun q hq => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      refine ⟨x, ?_, rfl⟩
      show x ∈ center G
      rw [mem_center_iff]
      intro g
      have h1 := mem_center_iff.1 hq (QuotientGroup.mk' N g)
      rw [← map_mul, ← map_mul] at h1
      have h2 : (g * x)⁻¹ * (x * g) ∈ N := QuotientGroup.eq.1 h1
      rw [hNb, mem_bot, inv_mul_eq_one] at h2
      exact h2
    · have h2 := two_le_card_center hZ
      have hmul := card_center_mul (G := G)
      have hq3 : Nat.card (G ⧸ center G) ≤ 3 := by
        by_contra hc
        have := Nat.mul_le_mul h2 (by omega : 4 ≤ Nat.card (G ⧸ center G))
        omega
      have hq0 : 0 < Nat.card (G ⧸ center G) := Nat.card_pos
      have hcyc : IsCyclic (G ⧸ center G) := by
        rcases (by omega : Nat.card (G ⧸ center G) = 1 ∨ Nat.card (G ⧸ center G) = 2 ∨
            Nat.card (G ⧸ center G) = 3) with h | h | h
        · have := (Nat.card_eq_one_iff_unique.1 h).1
          infer_instance
        · exact isCyclic_of_prime_card h
        · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
          exact isCyclic_of_prime_card h
      let : CommGroup G :=
        { (inferInstance : Group G) with mul_comm := comm_of_cyclic_mod_center }
      exact comm_image N

/-! ### Solution 05: a step in Grün's lemma -/

/-- `x.grp.nilpotent.central-series.05.solution`. -/
theorem central_series_05 {G : Type*} [Group G] (x g h : G) (hx : x ∈ upperCentralSeries G 2) :
    let c : G → G → G := fun a b => a⁻¹ * b⁻¹ * a * b
    c x g ∈ center G ∧ c x h ∈ center G ∧
    c x (g * h) = c x h * (h⁻¹ * c x g * h) ∧
    c x h * (h⁻¹ * c x g * h) = x⁻¹ * h⁻¹ * g⁻¹ * x * g * h ∧
    c x h * (h⁻¹ * c x g * h) = c x h * c x g ∧
    c x h * c x g = c x g * c x h ∧
    c x h * (h⁻¹ * c x g * h) = (h⁻¹ * c x g * h) * c x h := by
  intro c
  have hcent : ∀ y, c x y ∈ center G := by
    intro y
    have h1 := (mem_upperCentralSeries_succ_iff.1 (inv_mem hx)) y⁻¹
    rw [upperCentralSeries_one] at h1
    have e : c x y = x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹ := by simp only [c, inv_inv]
    rw [e]; exact h1
  have hconj : h⁻¹ * c x g * h = c x g := by
    rw [mul_assoc, ← mem_center_iff.1 (hcent g) h, inv_mul_cancel_left]
  have hcomm : c x h * c x g = c x g * c x h := (mem_center_iff.1 (hcent g) (c x h))
  refine ⟨hcent g, hcent h, ?_, ?_, ?_, hcomm, ?_⟩
  · simp only [c]; group
  · simp only [c]; group
  · rw [hconj]
  · rw [hconj, hcomm]

end Arche.Lessons.Sol.L6.B15
