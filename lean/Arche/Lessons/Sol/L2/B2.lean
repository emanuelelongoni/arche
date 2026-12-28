import Mathlib
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer

/-! Witnesses of false claims about posets and subgroup lattices (cluster `order`). -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L2.B2

open scoped Pointwise

/-! ### The Klein four-group -/

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)
def vab : V4 := va * vb

def two' (x : V4) (hx : x * x = 1) : Subgroup V4 where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro p q (rfl | rfl) (rfl | rfl) <;> simp [hx]
  inv_mem' := by
    rintro p (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left hx)

def HA : Subgroup V4 := two' va (by decide)
def HB : Subgroup V4 := two' vb (by decide)
def HC : Subgroup V4 := two' vab (by decide)

theorem mem_HA (y : V4) : y ∈ HA ↔ y = 1 ∨ y = va := Iff.rfl
theorem mem_HB (y : V4) : y ∈ HB ↔ y = 1 ∨ y = vb := Iff.rfl
theorem mem_HC (y : V4) : y ∈ HC ↔ y = 1 ∨ y = vab := Iff.rfl

theorem v4_cases (y : V4) : y = 1 ∨ y = va ∨ y = vb ∨ y = vab := by
  revert y; decide

theorem va_mul_vb : va * vb = vab := rfl
theorem va_mul_vab : va * vab = vb := by decide
theorem vb_mul_vab : vb * vab = va := by decide

theorem va_ne : va ≠ 1 ∧ va ≠ vb ∧ va ≠ vab := by decide
theorem vb_ne : vb ≠ 1 ∧ vb ≠ va ∧ vb ≠ vab := by decide
theorem vab_ne : vab ≠ 1 ∧ vab ≠ va ∧ vab ≠ vb := by decide

theorem v4_subgroups (H : Subgroup V4) : H = ⊥ ∨ H = HA ∨ H = HB ∨ H = HC ∨ H = ⊤ := by
  have big : ∀ p q : V4, p ∈ H → q ∈ H → p * q = va ∨ p * q = vb ∨ p * q = vab →
      p ∈ H := fun _ _ h _ _ => h
  have full : va ∈ H → vb ∈ H → H = ⊤ := by
    intro h1 h2
    rw [eq_top_iff]
    intro y _
    rcases v4_cases y with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact h1
    · exact h2
    · exact mul_mem h1 h2
  by_cases h1 : va ∈ H <;> by_cases h2 : vb ∈ H <;> by_cases h3 : vab ∈ H
  all_goals try (exact Or.inr (Or.inr (Or.inr (Or.inr (full h1 h2)))))
  · exact absurd (va_mul_vab ▸ mul_mem h1 h3) h2
  · refine Or.inr (Or.inl ?_)
    ext y
    rw [mem_HA]
    rcases v4_cases y with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, va_ne, vb_ne, vab_ne, one_mem]
  · exact absurd (vb_mul_vab ▸ mul_mem h2 h3) h1
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext y
    rw [mem_HB]
    rcases v4_cases y with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, va_ne, vb_ne, vab_ne, one_mem]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    ext y
    rw [mem_HC]
    rcases v4_cases y with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, va_ne, vb_ne, vab_ne, one_mem]
  · refine Or.inl ?_
    rw [eq_bot_iff]
    intro y hy
    rw [Subgroup.mem_bot]
    rcases v4_cases y with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hy h1
    · exact absurd hy h2
    · exact absurd hy h3

theorem two_inf (x y : V4) (hx : x * x = 1) (hy : y * y = 1) (h : x ≠ y) :
    two' x hx ⊓ two' y hy = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨h1 | h1, h2 | h2⟩
  · exact Subgroup.mem_bot.mpr h1
  · exact Subgroup.mem_bot.mpr h1
  · exact Subgroup.mem_bot.mpr h2
  · exact absurd (h1.symm.trans h2) h

theorem AB : HA ⊓ HB = ⊥ := two_inf _ _ _ _ va_ne.2.1
theorem AC : HA ⊓ HC = ⊥ := two_inf _ _ _ _ va_ne.2.2
theorem BC : HB ⊓ HC = ⊥ := two_inf _ _ _ _ vb_ne.2.2

theorem sup_top (H K : Subgroup V4) (h : ∀ y : V4, ∃ p ∈ H, ∃ q ∈ K, p * q = y) : H ⊔ K = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨p, hp, q, hq, rfl⟩ := h y
  exact Subgroup.mul_mem_sup hp hq

theorem prod_AB : ∀ y : V4, ∃ p ∈ HA, ∃ q ∈ HB, p * q = y := by
  simp only [mem_HA, mem_HB]; decide
theorem prod_AC : ∀ y : V4, ∃ p ∈ HA, ∃ q ∈ HC, p * q = y := by
  simp only [mem_HA, mem_HC]; decide
theorem prod_BC : ∀ y : V4, ∃ p ∈ HB, ∃ q ∈ HC, p * q = y := by
  simp only [mem_HB, mem_HC]; decide

theorem HA_ne_bot : HA ≠ ⊥ := fun h => va_ne.1 (Subgroup.mem_bot.mp (h ▸ Or.inr rfl : va ∈ (⊥ : Subgroup V4)))

theorem HB_ne_HC : HB ≠ HC := by
  intro h
  have : vb ∈ HC := h ▸ Or.inr rfl
  rcases this with h1 | h1
  · exact vb_ne.1 h1
  · exact vb_ne.2.2 h1

/-! ### Small groups -/

theorem chain_of_card_lt_four {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 4)
    (H K : Subgroup G) : H ≤ K ∨ K ≤ H := by
  have key : ∀ L : Subgroup G, L = ⊥ ∨ L = ⊤ := by
    intro L
    have hd := L.card_subgroup_dvd_card
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hle : Nat.card L ≤ Nat.card G := Nat.le_of_dvd hpos hd
    have hL : 0 < Nat.card L := Nat.card_pos
    have : Nat.card L = 1 ∨ Nat.card L = Nat.card G := by
      have h4 : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
      rcases h4 with h | h | h
      · omega
      · rw [h] at hd ⊢; exact (Nat.dvd_prime Nat.prime_two).mp hd
      · rw [h] at hd ⊢; exact (Nat.dvd_prime Nat.prime_three).mp hd
    rcases this with h | h
    · exact Or.inl (Subgroup.eq_bot_of_card_eq _ h)
    · exact Or.inr (Subgroup.eq_top_of_card_eq _ h)
  rcases key H with h | h
  · exact Or.inl (h ▸ bot_le)
  · exact Or.inr (h ▸ le_top)

theorem chain_of_cyclic_four {G : Type*} [Group G] [IsCyclic G] (hG : Nat.card G = 4)
    (H K : Subgroup G) : H ≤ K ∨ K ≤ H := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have ho : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hG]
  have h4 : g ^ 4 = 1 := ho ▸ pow_orderOf_eq_one g
  have pw : ∀ x : G, x = 1 ∨ x = g ∨ x = g ^ 2 ∨ x = g ^ 3 := by
    intro x
    have hx : x ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg x)
    obtain ⟨n, rfl⟩ := hx
    change g ^ n = 1 ∨ g ^ n = g ∨ g ^ n = g ^ 2 ∨ g ^ n = g ^ 3
    rw [← pow_mod_orderOf, ho]
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have key : ∀ L : Subgroup G, L ≠ ⊤ → ∀ x ∈ L, x = 1 ∨ x = g ^ 2 := by
    intro L hL x hx
    have gen : g ∈ L → False := fun h => hL (by
      rw [eq_top_iff]
      intro y _
      exact (Subgroup.zpowers_le.mpr h) (hg y))
    rcases pw x with h | h | h | h
    · exact Or.inl h
    · exact (gen (h ▸ hx)).elim
    · exact Or.inr h
    · refine (gen ?_).elim
      have h9 : (g ^ 3) ^ 3 = g := by
        rw [← pow_mul, show 3 * 3 = 4 + 4 + 1 by norm_num, pow_add, pow_add, h4]; simp
      exact h9 ▸ pow_mem (h ▸ hx) 3
  by_cases hH : H = ⊤
  · exact Or.inr (hH ▸ le_top)
  by_cases hK : K = ⊤
  · exact Or.inl (hK ▸ le_top)
  by_cases h2 : g ^ 2 ∈ K
  · left
    intro x hx
    rcases key H hH x hx with h | h
    · exact h ▸ one_mem _
    · exact h ▸ h2
  · right
    intro x hx
    rcases key K hK x hx with h | h
    · exact h ▸ one_mem _
    · exact absurd (h ▸ hx) h2

theorem distrib_of_chain {α : Type*} [Lattice α] (h : ∀ a b : α, a ≤ b ∨ b ≤ a) (x y z : α) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  rcases h y z with h' | h'
  · rw [sup_eq_right.mpr h', sup_eq_right.mpr (inf_le_inf_left x h')]
  · rw [sup_eq_left.mpr h', sup_eq_left.mpr (inf_le_inf_left x h')]

theorem two_eq_zpowers (x : V4) (hx : x * x = 1) : two' x hx = Subgroup.zpowers x := by
  apply le_antisymm
  · rintro y (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le]; exact Or.inr rfl

theorem zp3 : HA = Subgroup.zpowers va ∧ HB = Subgroup.zpowers vb ∧ HC = Subgroup.zpowers vab :=
  ⟨two_eq_zpowers _ _, two_eq_zpowers _ _, two_eq_zpowers _ _⟩

/-- Certifies `grp.order.false-abelian-subgroup-lattice-distributive.witness`. -/
theorem abelianSubgroupLatticeNotDistributive :
    ((∀ H : Subgroup V4, H = ⊥ ∨ H = HA ∨ H = HB ∨ H = HC ∨ H = ⊤) ∧
      [⊥, HA, HB, HC, ⊤].Nodup ∧
      HA ⊓ HB = ⊥ ∧ HA ⊓ HC = ⊥ ∧ HB ⊓ HC = ⊥ ∧ HA ⊔ HB = ⊤ ∧ HA ⊔ HC = ⊤ ∧ HB ⊔ HC = ⊤) ∧
    (HA = Subgroup.zpowers va ∧ HB = Subgroup.zpowers vb ∧ HC = Subgroup.zpowers vab) ∧
    (HA ⊓ (HB ⊔ HC) = HA ∧ (HA ⊓ HB) ⊔ (HA ⊓ HC) = ⊥ ∧ HA ≠ ⊥) ∧
    ((HA : Set V4) * ((HB ⊓ HC : Subgroup V4) : Set V4) ≠
      ((HA : Set V4) * (HB : Set V4)) ∩ ((HA : Set V4) * (HC : Set V4))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧
      ∀ H K L : Subgroup G, H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → IsCyclic G ∨ Nonempty (G ≃* V4)) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 4 → (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧
      ∀ H K L : Subgroup G, H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) ∧
    ¬ (∀ (G : Type) [CommGroup G] (H K L : Subgroup G), H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) := by
  have hBC : HB ⊔ HC = ⊤ := sup_top _ _ prod_BC
  have w : HA ⊓ (HB ⊔ HC) = HA ∧ (HA ⊓ HB) ⊔ (HA ⊓ HC) = ⊥ ∧ HA ≠ ⊥ :=
    ⟨by rw [hBC, inf_top_eq], by rw [AB, AC, sup_idem], HA_ne_bot⟩
  refine ⟨⟨v4_subgroups, ?_, AB, AC, BC, sup_top _ _ prod_AB, sup_top _ _ prod_AC, hBC⟩,
    zp3, w, ?_, ?_, ?_, ?_, ?_⟩
  · have mA : va ∈ HA := Or.inr rfl
    have mB : vb ∈ HB := Or.inr rfl
    have mC : vab ∈ HC := Or.inr rfl
    have nm : ∀ {H K : Subgroup V4} (x : V4), x ∈ H → x ∉ K → H ≠ K := fun x h n e => n (e ▸ h)
    have nb : ∀ x : V4, x ≠ 1 → x ∉ (⊥ : Subgroup V4) := fun x h m => h (Subgroup.mem_bot.mp m)
    have nA : ∀ x : V4, x ≠ 1 → x ≠ va → x ∉ HA := fun x h h' m => m.elim h h'
    have nB : ∀ x : V4, x ≠ 1 → x ≠ vb → x ∉ HB := fun x h h' m => m.elim h h'
    have nC : ∀ x : V4, x ≠ 1 → x ≠ vab → x ∉ HC := fun x h h' m => m.elim h h'
    have tA : vb ∉ HA := nA _ vb_ne.1 vb_ne.2.1
    have tB : va ∉ HB := nB _ va_ne.1 va_ne.2.1
    have tC : va ∉ HC := nC _ va_ne.1 va_ne.2.2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (nm va mA (nb _ va_ne.1)).symm
    · exact (nm vb mB (nb _ vb_ne.1)).symm
    · exact (nm vab mC (nb _ vab_ne.1)).symm
    · exact (nm va (Subgroup.mem_top _) (nb _ va_ne.1)).symm
    · exact nm va mA tB
    · exact nm va mA tC
    · exact (nm vb (Subgroup.mem_top _) tA).symm
    · exact HB_ne_HC
    · exact (nm va (Subgroup.mem_top _) tB).symm
    · exact (nm va (Subgroup.mem_top _) tC).symm
  · intro h
    have m : va ∈ ((HA : Set V4) * (HB : Set V4)) ∩ ((HA : Set V4) * (HC : Set V4)) :=
      ⟨⟨va, Or.inr rfl, 1, one_mem _, mul_one _⟩, ⟨va, Or.inr rfl, 1, one_mem _, mul_one _⟩⟩
    have n : vb ∈ ((HA : Set V4) * (HB : Set V4)) ∩ ((HA : Set V4) * (HC : Set V4)) :=
      ⟨⟨1, one_mem _, vb, Or.inr rfl, one_mul _⟩, ⟨va, Or.inr rfl, vab, Or.inr rfl, va_mul_vab⟩⟩
    rw [← h, BC] at n
    obtain ⟨p, hp, q, hq, e⟩ := n
    have hq1 : q = 1 := Subgroup.mem_bot.mp hq
    change p * q = vb at e
    rw [hq1, mul_one] at e
    rcases hp with h1 | h1
    · exact vb_ne.1 (e.symm.trans h1)
    · exact vb_ne.2.1 (e.symm.trans h1)
  · intro G _ _ hG
    exact ⟨chain_of_card_lt_four hG, distrib_of_chain (chain_of_card_lt_four hG)⟩
  · intro G _ hG
    by_cases hc : IsCyclic G
    · exact Or.inl hc
    right
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : IsKleinFour G := by
      refine ⟨hG, ?_⟩
      have hsq : ∀ x : G, x ^ 2 = 1 := by
        intro x
        have hd : orderOf x ∣ 2 ^ 2 := by
          have := orderOf_dvd_natCard x
          rwa [hG] at this
        obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
        have : k ≠ 2 := fun h => hc (isCyclic_of_orderOf_eq_card x (by rw [e, h, hG]; rfl))
        exact orderOf_dvd_iff_pow_eq_one.mp (e ▸ pow_dvd_pow 2 (by omega : k ≤ 1))
      have hd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
      · have : Subsingleton G := Monoid.exp_eq_one_iff.mp h
        rw [Nat.card_of_subsingleton (1 : G)] at hG
        omega
      · exact h
    have : IsKleinFour V4 := by
      refine ⟨by simp [Nat.card_eq_fintype_card], ?_⟩
      rw [Monoid.exponent_multiplicative, AddMonoid.exponent_prod, ZMod.exponent]
      rfl
    exact IsKleinFour.nonempty_mulEquiv
  · intro G _ _ hG
    exact ⟨chain_of_cyclic_four hG, distrib_of_chain (chain_of_cyclic_four hG)⟩
  · intro h
    have := h V4 HA HB HC
    rw [w.1, w.2.1] at this
    exact w.2.2 this

/-! ### Cancellation -/

/-- Certifies `grp.order.false-cancellation-without-comparability.witness`. -/
theorem cancellationWithoutComparability :
    (HA = Subgroup.zpowers va ∧ HB = Subgroup.zpowers vb ∧ HC = Subgroup.zpowers vab) ∧
    (HA ⊓ HB = ⊥ ∧ HA ⊓ HC = ⊥ ∧ (HA : Set V4) * (HB : Set V4) = Set.univ ∧
      (HA : Set V4) * (HC : Set V4) = Set.univ ∧ HB ≠ HC) ∧
    (HA ⊔ HB = ⊤ ∧ HA ⊔ HC = ⊤) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), K ≤ L → H ⊓ K = H ⊓ L →
      (H : Set G) * (K : Set G) = (H : Set G) * (L : Set G) → K = L) ∧
    ¬ (∀ (G : Type) [Group G] (H K L : Subgroup G), H ⊓ K = H ⊓ L →
      (H : Set G) * (K : Set G) = (H : Set G) * (L : Set G) → K = L) := by
  have univ : ∀ (H K : Subgroup V4), (∀ y : V4, ∃ p ∈ H, ∃ q ∈ K, p * q = y) →
      (H : Set V4) * (K : Set V4) = Set.univ := by
    intro H K h
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨p, hp, q, hq, e⟩ := h y
    exact ⟨p, hp, q, hq, e⟩
  have pAB := univ _ _ prod_AB
  have pAC := univ _ _ prod_AC
  refine ⟨zp3, ⟨AB, AC, pAB, pAC, HB_ne_HC⟩, ⟨sup_top _ _ prod_AB, sup_top _ _ prod_AC⟩, ?_, ?_⟩
  · intro G _ H K L hKL hi hp
    refine le_antisymm hKL fun l hl => ?_
    have : l ∈ (H : Set G) * (K : Set G) := hp ▸ ⟨1, one_mem _, l, hl, one_mul _⟩
    obtain ⟨h, hh, k, hk, e⟩ := this
    change h * k = l at e
    have hL : h ∈ L := by
      have : h = l * k⁻¹ := by rw [← e]; group
      exact this ▸ mul_mem hl (inv_mem (hKL hk))
    have : h ∈ H ⊓ K := hi ▸ ⟨hh, hL⟩
    exact e ▸ mul_mem this.2 hk
  · intro h
    exact HB_ne_HC (h V4 HA HB HC (AB.trans AC.symm) (pAB.trans pAC.symm))

/-! ### Chain conditions -/

/-- Certifies `grp.order.false-acc-implies-dcc.witness`. -/
theorem accDoesNotImplyDcc :
    (WellFoundedGT (AddSubgroup ℤ) ∧ ¬ WellFoundedLT (AddSubgroup ℤ)) ∧
    (WellFoundedLT (AddSubgroup Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.D) ∧
      ¬ WellFoundedGT (AddSubgroup Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.D)) ∧
    (WellFoundedLT ℕ ∧ ¬ WellFoundedGT ℕ) ∧
    (∃ e : ℕ ≃ AddSubgroup ℤ, (∀ n, e n = AddSubgroup.zmultiples (n : ℤ)) ∧
      (∀ m n, e n ≤ e m ↔ m ∣ n) ∧ e 0 = ⊥ ∧ ∀ m : ℕ, m ∣ 0) ∧
    WellFounded (fun a b : ℕ => a ∣ b ∧ ¬ b ∣ a) ∧
    ¬ (∀ (P : Type) [PartialOrder P], WellFoundedGT P → WellFoundedLT P) ∧
    ¬ (∀ (P : Type) [PartialOrder P], WellFoundedLT P → WellFoundedGT P) := by
  open Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer in
  have natGT : ¬ WellFoundedGT ℕ := by
    intro h
    obtain ⟨m, _, hm⟩ := h.has_min Set.univ ⟨0, trivial⟩
    exact hm (m + 1) trivial (Nat.lt_succ_self m)
  have zACC : WellFoundedGT (AddSubgroup ℤ) := by
    have w : WellFounded (fun a b : Submodule ℤ ℤ => a > b) := wellFounded_gt
    exact Subrelation.wf (fun {a b} (h : a > b) =>
      (AddSubgroup.toIntSubmodule : AddSubgroup ℤ ≃o _).strictMono h)
      (InvImage.wf (AddSubgroup.toIntSubmodule : AddSubgroup ℤ ≃o _) w)
  have le_iff : ∀ m n : ℕ, AddSubgroup.zmultiples (n : ℤ) ≤ AddSubgroup.zmultiples (m : ℤ) ↔ m ∣ n := by
    intro m n
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
  have zDCC : ¬ WellFoundedLT (AddSubgroup ℤ) := by
    intro h
    obtain ⟨H, ⟨k, hk⟩, hm⟩ := h.has_min
      (Set.range fun k : ℕ => AddSubgroup.zmultiples ((2 ^ k : ℕ) : ℤ)) ⟨_, 0, rfl⟩
    refine hm _ ⟨k + 1, rfl⟩ (hk ▸ lt_of_le_not_ge ?_ ?_)
    · exact (le_iff _ _).mpr (pow_dvd_pow 2 (Nat.le_succ k))
    · intro c
      have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp ((le_iff _ _).mp c)
      omega
  have pDCC : WellFoundedLT (AddSubgroup Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.D) := by
    refine (RelEmbedding.wellFounded_iff_isEmpty).mpr ⟨fun f => ?_⟩
    exact Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.no_descent f
      (fun _ _ h => f.map_rel_iff.mpr h)
  have pACC : ¬ WellFoundedGT (AddSubgroup Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.D) := by
    intro h
    obtain ⟨H, ⟨k, hk⟩, hm⟩ := h.has_min
      (Set.range (Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.P
        Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.two)) ⟨_, 0, rfl⟩
    exact hm _ ⟨k + 1, rfl⟩ (hk ▸
      Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer.P_strictMono (Nat.lt_succ_self k))
  have dual : ∃ e : ℕ ≃ AddSubgroup ℤ, (∀ n, e n = AddSubgroup.zmultiples (n : ℤ)) ∧
      (∀ m n, e n ≤ e m ↔ m ∣ n) ∧ e 0 = ⊥ ∧ ∀ m : ℕ, m ∣ 0 := by
    have inj : Function.Injective fun n : ℕ => AddSubgroup.zmultiples (n : ℤ) := by
      intro m n h
      exact Nat.dvd_antisymm ((le_iff _ _).mp (le_of_eq h.symm)) ((le_iff _ _).mp (le_of_eq h))
    have surj : Function.Surjective fun n : ℕ => AddSubgroup.zmultiples (n : ℤ) := by
      intro H
      obtain ⟨a, ha⟩ :=
        (IsPrincipalIdealRing.principal (AddSubgroup.toIntSubmodule H : Ideal ℤ)).principal
      refine ⟨a.natAbs, ?_⟩
      change AddSubgroup.zmultiples (a.natAbs : ℤ) = H
      rw [Int.zmultiples_natAbs]
      ext x
      change x ∈ AddSubgroup.zmultiples a ↔ x ∈ (AddSubgroup.toIntSubmodule H : Ideal ℤ)
      rw [ha, AddSubgroup.mem_zmultiples_iff, Submodule.mem_span_singleton]
    exact ⟨Equiv.ofBijective _ ⟨inj, surj⟩, fun _ => rfl, le_iff,
      by simp [Equiv.ofBijective], fun m => dvd_zero m⟩
  have dvdwf : WellFounded (fun a b : ℕ => a ∣ b ∧ ¬ b ∣ a) := by
    refine Subrelation.wf (fun {a b} h => ?_) (wellFounded_dvdNotUnit (α := ℕ))
    refine dvdNotUnit_of_dvd_of_not_dvd h.1 h.2
  have natLT : WellFoundedLT ℕ := inferInstance
  refine ⟨⟨zACC, zDCC⟩, ⟨pDCC, pACC⟩, ⟨natLT, natGT⟩, dual, dvdwf, ?_, ?_⟩
  · intro h
    exact zDCC (h _ zACC)
  · intro h
    exact pACC (h _ pDCC)

/-! ### Both chain conditions without finite height -/

/-- The disjoint sum of chains with `1, 2, 3, …` elements. -/
abbrev SumOfChains : Type := Σ n : ℕ, Fin (n + 1)

theorem sum_lt {x y : SumOfChains} (h : x < y) : x.1 = y.1 ∧ x.2.val < y.2.val := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  obtain ⟨n, i, j, hij⟩ := hle
  refine ⟨rfl, lt_of_le_of_ne hij fun e => hne ?_⟩
  have : i = j := Fin.ext e
  rw [this]

/-- Certifies `grp.order.false-both-conditions-finite-height.witness`. -/
theorem bothConditionsNotFiniteHeight :
    (∀ x y : SumOfChains, x.1 ≠ y.1 → ¬ x ≤ y ∧ ¬ y ≤ x) ∧
    (∀ c : Set SumOfChains, IsChain (· ≤ ·) c → c.Nonempty →
      (∃ n, ∀ x ∈ c, x.1 = n) ∧ c.Finite) ∧
    WellFoundedLT SumOfChains ∧ WellFoundedGT SumOfChains ∧
    (∀ n : ℕ, ∃ c : Set SumOfChains, IsChain (· ≤ ·) c ∧ (∀ x ∈ c, x.1 = n) ∧
      c.ncard = n + 1) ∧
    (¬ ∃ N : ℕ, ∀ c : Set SumOfChains, IsChain (· ≤ ·) c → c.encard ≤ N) ∧
    ¬ (∀ (P : Type) [PartialOrder P], WellFoundedLT P → WellFoundedGT P →
      ∃ N : ℕ, ∀ c : Set P, IsChain (· ≤ ·) c → c.encard ≤ N) := by
  have inc : ∀ x y : SumOfChains, x ≤ y → x.1 = y.1 := by
    intro x y h
    obtain ⟨n, i, j, _⟩ := h
    rfl
  have wfl : WellFoundedLT SumOfChains :=
    Subrelation.wf (fun {a b} (h : a < b) => (sum_lt h).2)
      (InvImage.wf (fun x : SumOfChains => x.2.val) wellFounded_lt)
  have wfg : WellFoundedGT SumOfChains := by
    refine Subrelation.wf (fun {a b} (h : a > b) => ?_)
      (InvImage.wf (fun x : SumOfChains => x.1 - x.2.val) wellFounded_lt)
    have h' := sum_lt h
    have := a.2.isLt
    change a.1 - a.2.val < b.1 - b.2.val
    omega
  have big : ∀ n : ℕ, ∃ c : Set SumOfChains, IsChain (· ≤ ·) c ∧ (∀ x ∈ c, x.1 = n) ∧
      c.ncard = n + 1 := by
    intro n
    have mono : ∀ i j : Fin (n + 1), i ≤ j → (⟨n, i⟩ : SumOfChains) ≤ ⟨n, j⟩ :=
      fun i j h => Sigma.mk_le_mk_iff.mpr h
    refine ⟨Set.range fun i : Fin (n + 1) => (⟨n, i⟩ : SumOfChains), ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact (le_total i j).imp (mono i j) (mono j i)
    · rintro _ ⟨i, rfl⟩; rfl
    · rw [Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
      intro i j h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have nobound : ¬ ∃ N : ℕ, ∀ c : Set SumOfChains, IsChain (· ≤ ·) c → c.encard ≤ N := by
    rintro ⟨N, hN⟩
    obtain ⟨c, hc, _, hcard⟩ := big N
    have hf : c.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have := hN c hc
    rw [← hf.cast_ncard_eq, hcard] at this
    have : N + 1 ≤ N := by exact_mod_cast this
    omega
  refine ⟨fun x y h => ⟨fun c => h (inc _ _ c), fun c => h (inc _ _ c).symm⟩, ?_, wfl, wfg, big,
    nobound, fun h => nobound (h SumOfChains wfl wfg)⟩
  intro c hc ⟨x₀, hx₀⟩
  have same : ∀ x ∈ c, x.1 = x₀.1 := by
    intro x hx
    by_cases e : x = x₀
    · rw [e]
    rcases hc hx hx₀ e with h | h
    · exact inc _ _ h
    · exact (inc _ _ h).symm
  refine ⟨⟨x₀.1, same⟩, ?_⟩
  refine (Set.finite_range fun i : Fin (x₀.1 + 1) => (⟨x₀.1, i⟩ : SumOfChains)).subset ?_
  intro x hx
  have := same x hx
  obtain ⟨n, i⟩ := x
  subst this
  exact ⟨i, rfl⟩

/-! ### Bounded lattices that are not complete -/

abbrev FinCofin : Type := {s : Set ℕ // s.Finite ∨ sᶜ.Finite}

theorem fc_union {s t : Set ℕ} (hs : s.Finite ∨ sᶜ.Finite) (ht : t.Finite ∨ tᶜ.Finite) :
    (s ∪ t).Finite ∨ (s ∪ t)ᶜ.Finite := by
  rcases hs with hs | hs
  · rcases ht with ht | ht
    · exact Or.inl (hs.union ht)
    · exact Or.inr (ht.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
  · exact Or.inr (hs.subset (Set.compl_subset_compl.mpr Set.subset_union_left))

theorem fc_inter {s t : Set ℕ} (hs : s.Finite ∨ sᶜ.Finite) (ht : t.Finite ∨ tᶜ.Finite) :
    (s ∩ t).Finite ∨ (s ∩ t)ᶜ.Finite := by
  rcases hs with hs | hs
  · exact Or.inl (hs.subset Set.inter_subset_left)
  rcases ht with ht | ht
  · exact Or.inl (ht.subset Set.inter_subset_right)
  · exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)

instance : Lattice FinCofin :=
  Subtype.lattice (fun _ _ hs ht => fc_union hs ht) (fun _ _ hs ht => fc_inter hs ht)

instance : BoundedOrder FinCofin where
  top := ⟨Set.univ, Or.inr (by simp)⟩
  le_top a := Set.subset_univ a.1
  bot := ⟨∅, Or.inl Set.finite_empty⟩
  bot_le a := Set.empty_subset a.1

def evenSingletons : Set FinCofin := {x | ∃ k : ℕ, x.1 = {2 * k}}

theorem no_sup_fincofin (u : FinCofin) : ¬ IsLUB evenSingletons u := by
  intro hu
  have ev : ∀ k, 2 * k ∈ u.1 := by
    intro k
    have m : (⟨{2 * k}, Or.inl (Set.finite_singleton _)⟩ : FinCofin) ∈ evenSingletons := ⟨k, rfl⟩
    exact (hu.1 m : ({2 * k} : Set ℕ) ⊆ u.1) rfl
  have inf : u.1.Infinite :=
    (Set.infinite_range_of_injective (f := fun k : ℕ => 2 * k) (fun a b h => by
      change 2 * a = 2 * b at h; omega)).mono (by rintro _ ⟨k, rfl⟩; exact ev k)
  have cof : u.1ᶜ.Finite := u.2.resolve_left inf
  have odd : ∃ m, m ∈ u.1 ∧ m % 2 = 1 := by
    by_contra h
    push Not at h
    have : (Set.range fun k : ℕ => 2 * k + 1).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by change 2 * a + 1 = 2 * b + 1 at h; omega)
    refine this (cof.subset ?_)
    rintro _ ⟨k, rfl⟩ hk
    exact h _ hk (show (2 * k + 1) % 2 = 1 by omega)
  obtain ⟨m, hm, hodd⟩ := odd
  have hv : (u.1 \ {m}).Finite ∨ (u.1 \ {m})ᶜ.Finite := by
    refine Or.inr ((cof.union (Set.finite_singleton m)).subset fun x hx => ?_)
    by_cases h : x ∈ u.1
    · exact Or.inr (by
        by_contra c
        exact hx ⟨h, c⟩)
    · exact Or.inl h
  have ub : (⟨u.1 \ {m}, hv⟩ : FinCofin) ∈ upperBounds evenSingletons := by
    rintro x ⟨k, hk⟩
    change x.1 ⊆ u.1 \ {m}
    rw [hk]
    rintro y rfl
    refine ⟨ev k, fun c => ?_⟩
    have : 2 * k = m := c
    omega
  exact ((hu.2 ub : u.1 ⊆ u.1 \ {m}) hm).2 rfl

abbrev UnitRat : Type := Set.Icc (0 : ℚ) 1

instance : Fact ((0 : ℚ) ≤ 1) := ⟨by norm_num⟩

theorem no_sup_rat (u : UnitRat) : ¬ IsLUB {q : UnitRat | q.1 ^ 2 < 1 / 2} u := by
  intro hu
  have u0 : 0 ≤ u.1 := u.2.1
  have u1 : u.1 ≤ 1 := u.2.2
  have irr : u.1 ^ 2 ≠ 1 / 2 := by
    intro h
    have h2 : IsSquare (2 : ℚ) := by
      refine ⟨2 * u.1, ?_⟩
      linear_combination (-4 : ℚ) * h
    have : IsSquare (2 : ℕ) := Rat.isSquare_natCast_iff.mp (by exact_mod_cast h2)
    exact Nat.prime_two.not_isSquare this
  rcases lt_or_gt_of_ne irr with h | h
  · obtain ⟨d, hd⟩ : ∃ d, d = 1 / 2 - u.1 ^ 2 := ⟨_, rfl⟩
    have d0 : 0 < d := by linarith
    have d1 : d ≤ 1 / 2 := by nlinarith
    have ult : u.1 < 3 / 4 := by nlinarith
    have q0 : 0 ≤ u.1 + d / 4 := by linarith
    have q1 : u.1 + d / 4 ≤ 1 := by linarith
    have : (⟨u.1 + d / 4, q0, q1⟩ : UnitRat) ∈ {q : UnitRat | q.1 ^ 2 < 1 / 2} := by
      change (u.1 + d / 4) ^ 2 < 1 / 2
      nlinarith
    have : u.1 + d / 4 ≤ u.1 := hu.1 this
    linarith
  · obtain ⟨d, hd⟩ : ∃ d, d = u.1 ^ 2 - 1 / 2 := ⟨_, rfl⟩
    have d0 : 0 < d := by linarith
    have d1 : d ≤ 1 / 2 := by nlinarith
    have ugt : 1 / 2 < u.1 := by nlinarith
    have v0 : 0 ≤ u.1 - d / 4 := by linarith
    have v1 : u.1 - d / 4 ≤ 1 := by linarith
    have vsq : 1 / 2 < (u.1 - d / 4) ^ 2 := by nlinarith
    have ub : (⟨u.1 - d / 4, v0, v1⟩ : UnitRat) ∈ upperBounds {q : UnitRat | q.1 ^ 2 < 1 / 2} := by
      intro q (hq : q.1 ^ 2 < 1 / 2)
      change q.1 ≤ u.1 - d / 4
      have := q.2.1
      nlinarith
    have : u.1 ≤ u.1 - d / 4 := hu.2 ub
    linarith

/-- Certifies `grp.order.false-bounded-lattice-is-complete.witness`. -/
theorem boundedLatticeNotComplete :
    (∀ s t : FinCofin, (s ⊔ t).1 = s.1 ∪ t.1 ∧ (s ⊓ t).1 = s.1 ∩ t.1) ∧
    ((⊥ : FinCofin).1 = ∅ ∧ (⊤ : FinCofin).1 = Set.univ) ∧
    (∀ u : FinCofin, ¬ IsLUB evenSingletons u) ∧
    (∀ u : UnitRat, ¬ IsLUB {q : UnitRat | q.1 ^ 2 < 1 / 2} u) ∧
    ¬ (∀ (L : Type) [Lattice L] [BoundedOrder L] (S : Set L), ∃ u, IsLUB S u) := by
  refine ⟨fun s t => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, no_sup_fincofin, no_sup_rat, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h FinCofin evenSingletons
  exact no_sup_fincofin u hu

/-! ### A pair with upper bounds and no supremum -/

structure Bowtie where
  v : Fin 4
  deriving DecidableEq

instance : PartialOrder Bowtie where
  le x y := x.v = y.v ∨ (x.v.val < 2 ∧ 2 ≤ y.v.val)
  le_refl x := Or.inl rfl
  le_trans x y z := by
    rintro (h | h) (k | k)
    · exact Or.inl (h.trans k)
    · exact Or.inr ⟨h ▸ k.1, k.2⟩
    · exact Or.inr ⟨h.1, k ▸ h.2⟩
    · omega
  le_antisymm x y := by
    rintro (h | h) (k | k)
    · cases x; cases y; simp_all
    · cases x; cases y; simp_all
    · cases x; cases y; simp_all
    · omega

theorem bow_le (i j : Fin 4) : (⟨i⟩ : Bowtie) ≤ ⟨j⟩ ↔ i = j ∨ (i.val < 2 ∧ 2 ≤ j.val) := Iff.rfl

theorem bow_upper (z : Bowtie) : z ∈ upperBounds ({⟨0⟩, ⟨1⟩} : Set Bowtie) ↔ z = ⟨2⟩ ∨ z = ⟨3⟩ := by
  obtain ⟨j⟩ := z
  simp only [upperBounds_insert, upperBounds_singleton, Set.mem_inter_iff, Set.mem_Ici, bow_le,
    Bowtie.mk.injEq]
  revert j; decide

theorem pair_lub_of_small {P : Type*} [PartialOrder P] [Finite P] (hP : Nat.card P < 4) (x y : P)
    (h : BddAbove ({x, y} : Set P)) : ∃ s, IsLUB ({x, y} : Set P) s := by
  classical
  have := Fintype.ofFinite P
  by_cases hxy : x ≤ y
  · exact ⟨y, by simp [hxy], fun z hz => hz (Or.inr rfl)⟩
  by_cases hyx : y ≤ x
  · exact ⟨x, by simp [hyx], fun z hz => hz (Or.inl rfl)⟩
  obtain ⟨u, hu⟩ := h
  refine ⟨u, hu, fun w hw => ?_⟩
  have ux : x ≤ u := hu (Or.inl rfl)
  have uy : y ≤ u := hu (Or.inr rfl)
  have wx : x ≤ w := hw (Or.inl rfl)
  have wy : y ≤ w := hw (Or.inr rfl)
  by_cases e : u = w
  · exact e ▸ le_rfl
  exfalso
  have : ({x, y, u, w} : Finset P).card = 4 := by
    have h1 : x ≠ y := fun e => hxy e.le
    have h2 : x ≠ u := fun e => hyx (e ▸ uy)
    have h3 : x ≠ w := fun e => hyx (e ▸ wy)
    have h4 : y ≠ u := fun e => hxy (e ▸ ux)
    have h5 : y ≠ w := fun e => hxy (e ▸ wx)
    simp [h1, h2, h3, h4, h5, e]
  have := Finset.card_le_univ ({x, y, u, w} : Finset P)
  rw [Nat.card_eq_fintype_card] at hP
  omega

/-- Certifies `grp.order.false-bounded-pairs-have-suprema.witness`. -/
theorem boundedPairsNeedNotHaveSuprema :
    (∀ z : Bowtie, z ∈ upperBounds ({⟨0⟩, ⟨1⟩} : Set Bowtie) ↔ z = ⟨2⟩ ∨ z = ⟨3⟩) ∧
    (¬ (⟨2⟩ : Bowtie) ≤ ⟨3⟩ ∧ ¬ (⟨3⟩ : Bowtie) ≤ ⟨2⟩) ∧
    (¬ ∃ s, IsLUB ({⟨0⟩, ⟨1⟩} : Set Bowtie) s) ∧
    Nat.card Bowtie = 4 ∧
    (∀ (P : Type*) [PartialOrder P] [Finite P], Nat.card P < 4 → ∀ x y : P,
      BddAbove ({x, y} : Set P) → ∃ s, IsLUB ({x, y} : Set P) s) ∧
    (∀ (P : Type*) [PartialOrder P] (s : Set P) (a b : P), Minimal (· ∈ s) a → Minimal (· ∈ s) b →
      a ≠ b → ¬ ∃ m, IsLeast s m) ∧
    (Minimal (· ∈ upperBounds ({⟨0⟩, ⟨1⟩} : Set Bowtie)) (⟨2⟩ : Bowtie) ∧
      ¬ IsLeast (upperBounds ({⟨0⟩, ⟨1⟩} : Set Bowtie)) (⟨2⟩ : Bowtie)) ∧
    ¬ (∀ (P : Type) [PartialOrder P] (x y : P),
      BddAbove ({x, y} : Set P) → ∃ s, IsLUB ({x, y} : Set P) s) := by
  have n23 : ¬ (⟨2⟩ : Bowtie) ≤ ⟨3⟩ := by rw [bow_le]; decide
  have n32 : ¬ (⟨3⟩ : Bowtie) ≤ ⟨2⟩ := by rw [bow_le]; decide
  have nolub : ¬ ∃ s, IsLUB ({⟨0⟩, ⟨1⟩} : Set Bowtie) s := by
    rintro ⟨s, hs⟩
    have h2 := hs.2 ((bow_upper _).mpr (Or.inl rfl))
    have h3 := hs.2 ((bow_upper _).mpr (Or.inr rfl))
    rcases (bow_upper s).mp hs.1 with rfl | rfl
    · exact n23 h3
    · exact n32 h2
  have card : Nat.card Bowtie = 4 := by
    have e : Bowtie ≃ Fin 4 := ⟨Bowtie.v, Bowtie.mk, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨bow_upper, ⟨n23, n32⟩, nolub, card,
    fun P _ _ hP x y h => pair_lub_of_small hP x y h, ?_, ?_, ?_⟩
  · intro P _ s a b ha hb hab ⟨m, hm⟩
    have h1 : a = m := le_antisymm (ha.2 hm.1 (hm.2 ha.1)) (hm.2 ha.1)
    have h2 : b = m := le_antisymm (hb.2 hm.1 (hm.2 hb.1)) (hm.2 hb.1)
    exact hab (h1.trans h2.symm)
  · refine ⟨⟨(bow_upper _).mpr (Or.inl rfl), fun z hz hle => ?_⟩, fun h => ?_⟩
    · rcases (bow_upper z).mp hz with rfl | rfl
      · exact le_rfl
      · exact absurd hle n32
    · exact n23 (h.2 ((bow_upper _).mpr (Or.inr rfl)))
  · intro h
    exact nolub (h Bowtie ⟨0⟩ ⟨1⟩ ⟨⟨2⟩, (bow_upper _).mpr (Or.inl rfl)⟩)

/-! ### Closed under unions of chains, but not of finite character -/

/-- `F` has finite character: a set belongs exactly when all its finite subsets do. -/
def FiniteCharacter {X : Type*} (F : Set (Set X)) : Prop :=
  ∀ S : Set X, S ∈ F ↔ ∀ T ⊆ S, T.Finite → T ∈ F

/-- `F` contains the union of each of its chains (chains are non-empty). -/
def ChainUnionClosed {X : Type*} (F : Set (Set X)) : Prop :=
  ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ⋃₀ c ∈ F

abbrev C2 : Type := Multiplicative (ZMod 2)

def gen : C2 := Multiplicative.ofAdd 1

def subgroupsC2 : Set (Set C2) := {s | ∃ H : Subgroup C2, (H : Set C2) = s}

theorem c2_cases (H : Subgroup C2) : H = ⊥ ∨ H = ⊤ := by
  have two : ∀ y : C2, y = 1 ∨ y = gen := by decide
  by_cases h : gen ∈ H
  · refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
    rcases two y with rfl | rfl
    exacts [one_mem _, h]
  · refine Or.inl ((Subgroup.eq_bot_iff_forall _).mpr fun y hy => ?_)
    rcases two y with h1 | h1
    exacts [h1, absurd (h1 ▸ hy) h]

theorem finiteCharacter_subset {X : Type*} {F : Set (Set X)} (hF : FiniteCharacter F)
    {S T : Set X} (hS : S ∈ F) (h : T ⊆ S) : T ∈ F :=
  (hF T).mpr fun U hU hf => (hF S).mp hS U (hU.trans h) hf

/-- The subgroups containing `A` and avoiding `g`. -/
def avoiding {G : Type*} [Group G] (A : Subgroup G) (g : G) : Set (Set G) :=
  {s | ∃ H : Subgroup G, (H : Set G) = s ∧ A ≤ H ∧ g ∉ H}

theorem avoiding_closed {G : Type*} [Group G] (A : Subgroup G) (g : G) :
    ChainUnionClosed (avoiding A g) := by
  intro c hc hchain ⟨s₀, hs₀⟩
  have one : ∀ s ∈ c, (1 : G) ∈ s := fun s hs => by
    obtain ⟨H, rfl, _⟩ := hc hs
    exact one_mem H
  let U : Subgroup G :=
    { carrier := ⋃₀ c
      one_mem' := ⟨s₀, hs₀, one s₀ hs₀⟩
      mul_mem' := by
        rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
        have : s ⊆ t ∨ t ⊆ s := by
          by_cases e : s = t
          · exact Or.inl e.le
          exact hchain hs ht e
        rcases this with h | h
        · obtain ⟨H, rfl, _⟩ := hc ht
          exact ⟨_, ht, H.mul_mem (h ha) hb⟩
        · obtain ⟨H, rfl, _⟩ := hc hs
          exact ⟨_, hs, H.mul_mem ha (h hb)⟩
      inv_mem' := by
        rintro a ⟨s, hs, ha⟩
        refine ⟨s, hs, ?_⟩
        obtain ⟨H, rfl, _⟩ := hc hs
        exact H.inv_mem ha }
  refine ⟨U, rfl, ?_, ?_⟩
  · intro a ha
    obtain ⟨H, e, hA, _⟩ := hc hs₀
    exact ⟨s₀, hs₀, e ▸ hA ha⟩
  · rintro ⟨s, hs, hg⟩
    obtain ⟨H, rfl, _, hn⟩ := hc hs
    exact hn hg

/-- Certifies `grp.order.false-chain-unions-give-finite-character.witness`. -/
theorem chainUnionsDoNotGiveFiniteCharacter :
    (subgroupsC2 = {({1} : Set C2), Set.univ}) ∧
    ChainUnionClosed subgroupsC2 ∧
    (({gen} : Set C2) ⊆ Set.univ ∧ Set.univ ∈ subgroupsC2 ∧ ({gen} : Set C2) ∉ subgroupsC2) ∧
    ¬ FiniteCharacter subgroupsC2 ∧
    (∀ (X : Type*) (F : Set (Set X)), FiniteCharacter F → ∀ S ∈ F, ∀ T ⊆ S, T ∈ F) ∧
    (∀ (G : Type*) [Group G] (A : Subgroup G) (g : G), g ∉ A →
      (avoiding A g).Nonempty ∧ ChainUnionClosed (avoiding A g) ∧
      ¬ FiniteCharacter (avoiding A g) ∧
      ∃ M ∈ avoiding A g, (A : Set G) ⊆ M ∧ ∀ N ∈ avoiding A g, M ⊆ N → M = N) ∧
    ¬ (∀ (X : Type) (F : Set (Set X)), ChainUnionClosed F → FiniteCharacter F) := by
  have eq : subgroupsC2 = {({1} : Set C2), Set.univ} := by
    ext s
    constructor
    · rintro ⟨H, rfl⟩
      rcases c2_cases H with rfl | rfl
      · exact Or.inl Subgroup.coe_bot
      · exact Or.inr Subgroup.coe_top
    · rintro (rfl | rfl)
      · exact ⟨⊥, Subgroup.coe_bot⟩
      · exact ⟨⊤, Subgroup.coe_top⟩
  have closed : ChainUnionClosed subgroupsC2 := by
    intro c hc _ ⟨s₀, hs₀⟩
    by_cases h : Set.univ ∈ c
    · have : ⋃₀ c = Set.univ := Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem h)
      exact this ▸ ⟨⊤, Subgroup.coe_top⟩
    · have all : ∀ s ∈ c, s = {1} := by
        intro s hs
        have := hc hs
        rw [eq] at this
        rcases this with e | e
        · exact e
        · exact absurd (e ▸ hs) h
      have : ⋃₀ c = {1} := by
        apply Set.Subset.antisymm
        · exact Set.sUnion_subset fun s hs => (all s hs).le
        · exact all s₀ hs₀ ▸ Set.subset_sUnion_of_mem hs₀
      exact this ▸ ⟨⊥, Subgroup.coe_bot⟩
  have nm : ({gen} : Set C2) ∉ subgroupsC2 := by
    rintro ⟨H, e⟩
    have : (1 : C2) ∈ ({gen} : Set C2) := e ▸ H.one_mem
    exact absurd (Set.mem_singleton_iff.mp this) (by decide)
  have um : Set.univ ∈ subgroupsC2 := ⟨⊤, Subgroup.coe_top⟩
  have nfc : ¬ FiniteCharacter subgroupsC2 := fun h =>
    nm (finiteCharacter_subset h um (Set.subset_univ _))
  refine ⟨eq, closed, ⟨Set.subset_univ _, um, nm⟩, nfc,
    fun X F h S hS T hT => finiteCharacter_subset h hS hT, ?_,
    fun h => nfc (h C2 subgroupsC2 closed)⟩
  intro G _ A g hg
  have mem : (A : Set G) ∈ avoiding A g := ⟨A, rfl, le_rfl, hg⟩
  refine ⟨⟨_, mem⟩, avoiding_closed A g, ?_, ?_⟩
  · intro h
    obtain ⟨H, e, _⟩ := finiteCharacter_subset h mem (Set.empty_subset _)
    have : (1 : G) ∈ (∅ : Set G) := e ▸ H.one_mem
    exact this
  · obtain ⟨M, hAM, hM⟩ := zorn_subset_nonempty (avoiding A g)
      (fun c hc hchain hne => ⟨⋃₀ c, avoiding_closed A g c hc hchain hne,
        fun s hs => Set.subset_sUnion_of_mem hs⟩) _ mem
    exact ⟨M, hM.prop, hAM, fun N hN h => Set.Subset.antisymm h (hM.le_of_ge hN h)⟩

/-! ### Maximal chains of different lengths -/

open ArithmeticFunction in
theorem cover_prime {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 12) {H K : Subgroup G}
    (h : H ⋖ K) : cardFactors (Nat.card K) = cardFactors (Nat.card H) + 1 := by
  have hlt : H < K := h.lt
  have dHK : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hlt.le
  have H0 : 0 < Nat.card H := Nat.card_pos
  have K0 : 0 < Nat.card K := Nat.card_pos
  have hne : Nat.card H ≠ Nat.card K := fun e =>
    hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le e.ge)
  have K12 : Nat.card K < 12 :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card) hG
  suffices ∃ p, p.Prime ∧ Nat.card K = Nat.card H * p by
    obtain ⟨p, hp, e⟩ := this
    rw [e, cardFactors_mul H0.ne' hp.ne_zero, cardFactors_apply_prime hp]
  have pcase : ∀ p n : ℕ, p.Prime → Nat.card K = p ^ n →
      ∃ q, q.Prime ∧ Nat.card K = Nat.card H * q := by
    intro p n hp hK
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, hm, hH⟩ := (Nat.dvd_prime_pow hp).mp (hK ▸ dHK)
    have hmn : m < n := lt_of_le_of_ne hm fun e => hne (by rw [hH, hK, e])
    by_cases hn : n = m + 1
    · exact ⟨p, hp, by rw [hK, hH, hn, pow_succ]⟩
    exfalso
    have cH' : Nat.card (H.subgroupOf K) = p ^ m := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hlt.le).toEquiv, hH]
    obtain ⟨L, hL, hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := K) (p := p) (n := m)
      (hK ▸ pow_dvd_pow p (by omega)) (H := H.subgroupOf K) cH'
    have cL : Nat.card (L.map K.subtype) = p ^ (m + 1) := by
      rw [Subgroup.card_map_of_injective K.subtype_injective, hL]
    have le1 : H ≤ L.map K.subtype := by
      intro x hx
      exact ⟨⟨x, hlt.le hx⟩, hle hx, rfl⟩
    have le2 : L.map K.subtype ≤ K := Subgroup.map_subtype_le L
    refine h.2 (c := L.map K.subtype) (lt_of_le_of_ne le1 fun e => ?_)
      (lt_of_le_of_ne le2 fun e => ?_)
    · rw [← e, hH] at cL
      exact absurd (Nat.pow_right_injective hp.two_le cL) (by omega)
    · rw [e, hK] at cL
      exact hn (Nat.pow_right_injective hp.two_le cL)
  have two_p : ∀ p : ℕ, p.Prime → Nat.card K = 2 * p →
      ∃ q, q.Prime ∧ Nat.card K = Nat.card H * q := by
    intro p hp hK
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd : Nat.card H ∣ 2 * p := hK ▸ dHK
    obtain ⟨a, b, ha, hb, e⟩ := (Nat.dvd_mul).mp hd
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hb with hb' | hb' <;> rw [hb'] at e
    · exfalso
      have hH1 : H = ⊥ := Subgroup.eq_bot_of_card_eq _ (by omega)
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (hK ▸ dvd_mul_right 2 p)
      have cx : Nat.card (Subgroup.zpowers (x : G)) = 2 := by
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
      refine h.2 (c := Subgroup.zpowers (x : G)) (lt_of_le_of_ne (hH1 ▸ bot_le) fun c => ?_)
        (lt_of_le_of_ne (Subgroup.zpowers_le.mpr x.2) fun c => ?_)
      · rw [← c, hH1, Subgroup.card_bot] at cx
        omega
      · rw [c, hK] at cx
        have := hp.two_le
        omega
    · exact ⟨2, Nat.prime_two, by rw [hK, ← e]; ring⟩
    · exact ⟨p, hp, by rw [hK, ← e]⟩
    · exact absurd (hK ▸ e.symm ▸ rfl : Nat.card H = Nat.card K) hne
  have : Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 3 ∨ Nat.card K = 4 ∨ Nat.card K = 5 ∨
      Nat.card K = 6 ∨ Nat.card K = 7 ∨ Nat.card K = 8 ∨ Nat.card K = 9 ∨ Nat.card K = 10 ∨
      Nat.card K = 11 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e | e
  · exact pcase 2 0 Nat.prime_two (by simpa using e)
  · exact pcase 2 1 Nat.prime_two (by simpa using e)
  · exact pcase 3 1 Nat.prime_three (by simpa using e)
  · exact pcase 2 2 Nat.prime_two (by simpa using e)
  · exact pcase 5 1 Nat.prime_five (by simpa using e)
  · exact two_p 3 Nat.prime_three (by omega)
  · exact pcase 7 1 (by norm_num) (by simpa using e)
  · exact pcase 2 3 Nat.prime_two (by simpa using e)
  · exact pcase 3 2 Nat.prime_three (by simpa using e)
  · exact two_p 5 Nat.prime_five (by omega)
  · exact pcase 11 1 (by norm_num) (by simpa using e)

open ArithmeticFunction in
theorem maxChain_ncard {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 12)
    (C : Set (Subgroup G)) (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = cardFactors (Nat.card G) + 1 := by
  set f : Subgroup G → ℕ := fun H => cardFactors (Nat.card H) with hf
  have comp : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a := by
    intro a ha b hb
    by_cases e : a = b
    · exact Or.inl e.le
    exact hC.1 ha hb e
  have mono : ∀ a b : Subgroup G, a < b → f a < f b := by
    intro a b hab
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hab.le
    have a0 : 0 < Nat.card a := Nat.card_pos
    have b0 : 0 < Nat.card b := Nat.card_pos
    have k1 : k ≠ 1 := fun e =>
      hab.ne (Subgroup.eq_of_le_of_card_ge hab.le (by rw [hk, e, mul_one]))
    have k0 : k ≠ 0 := fun e => by rw [e, mul_zero] at hk; omega
    have : 0 < cardFactors k := cardFactors_pos_iff_one_lt.mpr (by omega)
    simp only [hf, hk, cardFactors_mul a0.ne' k0]
    omega
  have mem_of : ∀ L : Subgroup G, (∀ c ∈ C, c ≤ L ∨ L ≤ c) → L ∈ C := by
    intro L hL
    have : IsChain (· ≤ ·) (insert L C) := hC.1.insert fun b hb _ => (hL b hb).symm
    rw [hC.2 this (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  have bot : ⊥ ∈ C := mem_of _ fun _ _ => Or.inr bot_le
  have top : ⊤ ∈ C := mem_of _ fun _ _ => Or.inl le_top
  have f0 : f ⊥ = 0 := by simp [hf]
  have ftop : f ⊤ = cardFactors (Nat.card G) := by simp [hf]
  have img : f '' C = Set.Iic (cardFactors (Nat.card G)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a, _, rfl⟩
      rcases (le_top : a ≤ ⊤).lt_or_eq with h | h
      · exact ftop ▸ (mono _ _ h).le
      · rw [h, ftop]; exact Set.mem_Iic.mpr le_rfl
    · intro k hk
      by_contra hno
      have ne : ∀ a ∈ C, f a ≠ k := fun a ha e => hno ⟨a, ha, e⟩
      have k0 : f ⊥ < k := by
        have := ne ⊥ bot
        omega
      have kt : k < f ⊤ := by
        have h1 := ne ⊤ top
        have h2 : k ≤ cardFactors (Nat.card G) := hk
        omega
      obtain ⟨H, hHm, hHmax⟩ := Set.exists_max_image {a | a ∈ C ∧ f a < k} f
        (Set.toFinite _) ⟨⊥, bot, k0⟩
      obtain ⟨K, hKm, hKmin⟩ := Set.exists_min_image {a | a ∈ C ∧ k < f a} f
        (Set.toFinite _) ⟨⊤, top, kt⟩
      have below : ∀ c ∈ C, f c < k → c ≤ H := by
        intro c hc h
        rcases comp c hc H hHm.1 with h' | h'
        · exact h'
        rcases h'.lt_or_eq with h'' | h''
        · have := mono _ _ h''
          have := hHmax c ⟨hc, h⟩
          omega
        · exact h''.ge
      have above : ∀ c ∈ C, k < f c → K ≤ c := by
        intro c hc h
        rcases comp K hKm.1 c hc with h' | h'
        · exact h'
        rcases h'.lt_or_eq with h'' | h''
        · have := mono _ _ h''
          have := hKmin c ⟨hc, h⟩
          omega
        · exact h''.ge
      have HK : H < K := by
        rcases comp H hHm.1 K hKm.1 with h | h
        · refine lt_of_le_of_ne h fun e => ?_
          have h1 := hHm.2
          have h2 := hKm.2
          rw [← e] at h2
          omega
        · have h1 := hHm.2
          have h2 := hKm.2
          rcases h.lt_or_eq with h' | h'
          · have := mono _ _ h'; omega
          · rw [h'] at h2; omega
      have cov : H ⋖ K := by
        refine ⟨HK, fun L h1 h2 => ?_⟩
        have LC : L ∈ C := by
          refine mem_of L fun c hc => ?_
          rcases lt_or_gt_of_ne (ne c hc) with h | h
          · exact Or.inl ((below c hc h).trans h1.le)
          · exact Or.inr (h2.le.trans (above c hc h))
        rcases lt_or_gt_of_ne (ne L LC) with h | h
        · exact absurd (below L LC h) (not_le_of_gt h1)
        · exact absurd (above L LC h) (not_le_of_gt h2)
      have := cover_prime hG cov
      have h1 : f H < k := hHm.2
      have h2 : k < f K := hKm.2
      simp only [hf] at h1 h2
      omega
  have inj : Set.InjOn f C := by
    intro a ha b hb e
    rcases comp a ha b hb with h | h
    · rcases h.lt_or_eq with h' | h'
      · exact absurd e (mono _ _ h').ne
      · exact h'
    · rcases h.lt_or_eq with h' | h'
      · exact absurd e.symm (mono _ _ h').ne
      · exact h'.symm
  rw [← inj.ncard_image, img, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]

theorem cover_of_relIndex {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H ≤ K)
    (hp : (H.relIndex K).Prime) : H ⋖ K := by
  refine ⟨lt_of_le_of_ne h fun e => ?_, fun L h1 h2 => ?_⟩
  · rw [e, Subgroup.relIndex_self] at hp
    exact Nat.not_prime_one hp
  have m := Subgroup.relIndex_mul_relIndex H L K h1.le h2.le
  rw [← m] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, e⟩ | ⟨_, e⟩
  · exact h2.not_ge (Subgroup.relIndex_eq_one.mp e)
  · exact h1.not_ge (Subgroup.relIndex_eq_one.mp e)

theorem relIndex_of_card {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H ≤ K) (a p : ℕ)
    (hH : Nat.card H = a) (hK : Nat.card K = a * p) : H.relIndex K = p := by
  have m := Subgroup.relIndex_mul_relIndex ⊥ H K bot_le h
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hH, hK] at m
  have : 0 < a := hH ▸ Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left this m

theorem isMaxChain_three {α : Type*} [PartialOrder α] [BoundedOrder α] {a : α}
    (h1 : ⊥ ⋖ a) (h2 : a ⋖ ⊤) : IsMaxChain (· ≤ ·) ({⊥, a, ⊤} : Set α) := by
  refine ⟨?_, fun t ht hsub => Set.Subset.antisymm hsub fun x hx => ?_⟩
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) _ <;> simp
  have cmp : ∀ y ∈ ({⊥, a, ⊤} : Set α), x ≤ y ∨ y ≤ x := by
    intro y hy
    by_cases e : x = y
    · exact Or.inl e.le
    exact ht hx (hsub hy) e
  by_contra hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  rcases cmp a (Or.inr (Or.inl rfl)) with h | h
  · exact h1.2 (bot_lt_iff_ne_bot.mpr hn.1) (lt_of_le_of_ne h hn.2.1)
  · exact h2.2 (lt_of_le_of_ne h (Ne.symm hn.2.1)) (lt_top_iff_ne_top.mpr hn.2.2)

theorem isMaxChain_four {α : Type*} [PartialOrder α] [BoundedOrder α] {a b : α}
    (h1 : ⊥ ⋖ a) (h2 : a ⋖ b) (h3 : b ⋖ ⊤) : IsMaxChain (· ≤ ·) ({⊥, a, b, ⊤} : Set α) := by
  have ab := h2.lt.le
  refine ⟨?_, fun t ht hsub => Set.Subset.antisymm hsub fun x hx => ?_⟩
  · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) _ <;> simp [ab]
  have cmp : ∀ y ∈ ({⊥, a, b, ⊤} : Set α), x ≤ y ∨ y ≤ x := by
    intro y hy
    by_cases e : x = y
    · exact Or.inl e.le
    exact ht hx (hsub hy) e
  by_contra hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  rcases cmp a (Or.inr (Or.inl rfl)) with h | h
  · exact h1.2 (bot_lt_iff_ne_bot.mpr hn.1) (lt_of_le_of_ne h hn.2.1)
  rcases cmp b (Or.inr (Or.inr (Or.inl rfl))) with h' | h'
  · exact h2.2 (lt_of_le_of_ne h (Ne.symm hn.2.1)) (lt_of_le_of_ne h' hn.2.2.1)
  · exact h3.2 (lt_of_le_of_ne h' (Ne.symm hn.2.2.1)) (lt_top_iff_ne_top.mpr hn.2.2.2)

abbrev A4 := alternatingGroup (Fin 4)

open Equiv

def c3 : A4 := ⟨swap 0 2 * swap 0 1, Perm.mem_alternatingGroup.mpr (by decide)⟩
def d2 : A4 := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
def e2 : A4 := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.mpr (by decide)⟩

def klein : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = d2 ∨ x = e2 ∨ x = d2 * e2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have : ∀ a b : A4, (a = 1 ∨ a = d2 ∨ a = e2 ∨ a = d2 * e2) →
        (b = 1 ∨ b = d2 ∨ b = e2 ∨ b = d2 * e2) →
        (a * b = 1 ∨ a * b = d2 ∨ a * b = e2 ∨ a * b = d2 * e2) := by
      rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    exact fun {a b} ha hb => this a b ha hb
  inv_mem' := by
    have : ∀ a : A4, (a = 1 ∨ a = d2 ∨ a = e2 ∨ a = d2 * e2) →
        (a⁻¹ = 1 ∨ a⁻¹ = d2 ∨ a⁻¹ = e2 ∨ a⁻¹ = d2 * e2) := by
      rintro a (rfl | rfl | rfl | rfl) <;> decide
    exact fun {a} ha => this a ha

theorem card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_klein : Nat.card klein = 4 := by
  have e : (klein : Set A4) = (({1, d2, e2, d2 * e2} : Finset A4) : Set A4) := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rfl
  change Nat.card (klein : Set A4) = 4
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

theorem no_six (H : Subgroup A4) : Nat.card H ≠ 6 := by
  classical
  intro h
  have hi : H.index = 2 := by
    have := H.index_mul_card
    rw [card_A4, h] at this
    omega
  have sq : (Finset.univ.image fun g : A4 => g * g).card = 9 := by decide
  have sub : (Finset.univ.image fun g : A4 => g * g) ⊆ (H : Set A4).toFinset := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Set.mem_toFinset]
    exact Subgroup.mul_self_mem_of_index_two hi g
  have := Finset.card_le_card sub
  rw [sq, Set.toFinset_card, ← Nat.card_eq_fintype_card] at this
  change 9 ≤ Nat.card H at this
  omega

/-- Certifies `grp.order.false-all-maximal-chains-same-length.witness`. -/
theorem maximalChainsOfDifferentLengths :
    (Nat.card A4 = 12 ∧ IsMaxChain (· ≤ ·) ({⊥, Subgroup.zpowers c3, ⊤} : Set (Subgroup A4)) ∧
      ({⊥, Subgroup.zpowers c3, ⊤} : Set (Subgroup A4)).ncard = 3 ∧
      (Subgroup.zpowers c3).index = 4) ∧
    (IsMaxChain (· ≤ ·) ({⊥, Subgroup.zpowers d2, klein, ⊤} : Set (Subgroup A4)) ∧
      ({⊥, Subgroup.zpowers d2, klein, ⊤} : Set (Subgroup A4)).ncard = 4 ∧
      Nat.card klein = 4) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ C : Set (Subgroup G),
      IsMaxChain (· ≤ ·) C → C.ncard = ArithmeticFunction.cardFactors (Nat.card G) + 1) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], ∀ C D : Set (Subgroup G),
      IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D → C.ncard = D.ncard) := by
  have oc : orderOf c3 = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have od : orderOf d2 = 2 := orderOf_eq_prime (by decide) (by decide)
  have cc : Nat.card (Subgroup.zpowers c3) = 3 := by rw [Nat.card_zpowers, oc]
  have cd : Nat.card (Subgroup.zpowers d2) = 2 := by rw [Nat.card_zpowers, od]
  have ck := card_klein
  have ic : (Subgroup.zpowers c3).index = 4 := by
    have := (Subgroup.zpowers c3).index_mul_card
    rw [card_A4, cc] at this
    omega
  have dk : Subgroup.zpowers d2 ≤ klein := Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl))
  have c1 : (⊥ : Subgroup A4) ⋖ Subgroup.zpowers c3 := by
    refine cover_of_relIndex bot_le ?_
    rw [Subgroup.relIndex_bot_left, cc]; exact Nat.prime_three
  have d1 : (⊥ : Subgroup A4) ⋖ Subgroup.zpowers d2 := by
    refine cover_of_relIndex bot_le ?_
    rw [Subgroup.relIndex_bot_left, cd]; exact Nat.prime_two
  have d2' : Subgroup.zpowers d2 ⋖ klein := by
    refine cover_of_relIndex dk ?_
    rw [relIndex_of_card dk 2 2 cd ck]; exact Nat.prime_two
  have d3 : klein ⋖ ⊤ := by
    refine cover_of_relIndex le_top ?_
    rw [relIndex_of_card le_top 4 3 ck (by rw [Subgroup.card_top, card_A4])]
    exact Nat.prime_three
  have c2 : Subgroup.zpowers c3 ⋖ ⊤ := by
    refine ⟨lt_top_iff_ne_top.mpr fun e => ?_, fun L h1 h2 => ?_⟩
    · rw [e, Subgroup.card_top, card_A4] at cc
      omega
    have a : 3 ∣ Nat.card L := cc ▸ Subgroup.card_dvd_of_le h1.le
    have b : Nat.card L ∣ 12 := card_A4 ▸ L.card_subgroup_dvd_card
    have n3 : Nat.card L ≠ 3 := fun e =>
      h1.ne (Subgroup.eq_of_le_of_card_ge h1.le (by rw [e, cc]))
    have n12 : Nat.card L ≠ 12 := fun e =>
      h2.ne (Subgroup.eq_top_of_card_eq L (e.trans card_A4.symm))
    have n6 := no_six L
    have le : Nat.card L ≤ 12 := Nat.le_of_dvd (by norm_num) b
    obtain ⟨k, hk⟩ := a
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · rw [hk] at b; omega
    · omega
    · omega
    · rw [hk] at b; omega
    · omega
  have ne : ∀ (H K : Subgroup A4) (m n : ℕ), Nat.card H = m → Nat.card K = n → m ≠ n → H ≠ K := by
    rintro H K m n rfl rfl h rfl
    exact h rfl
  have cb : Nat.card (⊥ : Subgroup A4) = 1 := Subgroup.card_bot
  have ct : Nat.card (⊤ : Subgroup A4) = 12 := by rw [Subgroup.card_top, card_A4]
  have M3 := isMaxChain_three c1 c2
  have M4 := isMaxChain_four d1 d2' d3
  have n3 : ({⊥, Subgroup.zpowers c3, ⊤} : Set (Subgroup A4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (ne _ _ _ _ cc ct (by decide))]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne _ _ _ _ cb cc (by decide), ne _ _ _ _ cb ct (by decide)⟩
  have n4 : ({⊥, Subgroup.zpowers d2, klein, ⊤} : Set (Subgroup A4)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair (ne _ _ _ _ ck ct (by decide))]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ _ _ cd ck (by decide), ne _ _ _ _ cd ct (by decide)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ _ _ cb cd (by decide), ne _ _ _ _ cb ck (by decide),
        ne _ _ _ _ cb ct (by decide)⟩
  refine ⟨⟨card_A4, M3, n3, ic⟩, ⟨M4, n4, ck⟩, fun G _ _ h C hC => maxChain_ncard h C hC, ?_⟩
  intro h
  have := h A4 _ _ M3 M4
  omega

end Arche.Lessons.Sol.L2.B2
