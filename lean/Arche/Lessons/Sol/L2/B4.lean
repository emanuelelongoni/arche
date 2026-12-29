import Mathlib

/-!
Witnesses of false claims about order, lattices and closure operators.
-/

namespace Arche.Lessons.Sol.L2.B4

open scoped Ordinal Cardinal
open Set

universe u

/-! ### Countable chains do not suffice -/

/-- The set of countable ordinals. -/
abbrev W1 : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

/-- The successor map on the countable ordinals. -/
noncomputable def succW (a : W1) : W1 :=
  ⟨Order.succ a.1, (Cardinal.isSuccLimit_omega 1).succ_lt a.2⟩

theorem w1_countable_sup (c : Set W1) (hc : c.Countable) : ∃ s : W1, IsLUB c s := by
  have : Countable c := hc.to_subtype
  have h : (⨆ x : c, (x.1.1 : Ordinal.{0})) < ω₁ :=
    Ordinal.iSup_lt_omega_one (fun x : c => x.1.2)
  have hbdd : BddAbove (Set.range fun x : c => (x.1.1 : Ordinal.{0})) :=
    Ordinal.bddAbove_of_small
  refine ⟨⟨_, h⟩, ?_, ?_⟩
  · intro x hx
    exact le_ciSup hbdd (⟨x, hx⟩ : c)
  · intro b hb
    exact Ordinal.iSup_le fun x => hb x.2

/-- grp.order.false-countable-chains-suffice.witness -/
theorem countable_chains_witness :
    WellFoundedLT W1 ∧ Nonempty W1 ∧
    (∀ a : W1, a < succW a) ∧ (∀ a : W1, a ≤ succW a) ∧ (∀ a : W1, succW a ≠ a) ∧
    (∀ c : Set W1, c.Countable → IsChain (· ≤ ·) c → ∃ s, IsLUB c s) ∧
    (¬ ∀ (P : Type 1) [PartialOrder P] (f : P → P),
      (∀ c : Set P, c.Nonempty → c.Countable → IsChain (· ≤ ·) c → ∃ s, IsLUB c s) →
      (∀ x, x ≤ f x) → ∀ a : P, ∃ m, a ≤ m ∧ f m = m) ∧
    -- finite chains do not suffice
    ((∀ c : Set ℕ, c.Finite → c.Nonempty → IsChain (· ≤ ·) c → ∃ s ∈ c, IsLUB c s) ∧
      (∀ c : Set ℕ, c.Finite → IsChain (· ≤ ·) c → ∃ s, IsLUB c s) ∧
      (∀ n : ℕ, n ≤ n + 1 ∧ n + 1 ≠ n) ∧
      (Set.univ : Set ℕ).Countable ∧ IsChain (· ≤ ·) (Set.univ : Set ℕ) ∧
      ¬ ∃ s : ℕ, IsLUB (Set.univ : Set ℕ) s) := by
  have hlt : ∀ a : W1, a < succW a := fun a => by
    show a.1 < Order.succ a.1
    exact Order.lt_succ a.1
  have hne : Nonempty W1 := ⟨⟨0, Ordinal.omega_pos 1⟩⟩
  have hfin : ∀ c : Set ℕ, c.Finite → c.Nonempty → IsChain (· ≤ ·) c → ∃ s ∈ c, IsLUB c s := by
    intro c hc hne _
    obtain ⟨s, hs, hmax⟩ := hc.exists_maximalFor id c hne
    have hg : ∀ x ∈ c, x ≤ s := by
      intro x hx
      rcases le_total x s with h | h
      · exact h
      · exact hmax hx h
    exact ⟨s, hs, hg, fun b hb => hb hs⟩
  refine ⟨inferInstance, hne, hlt, fun a => (hlt a).le, fun a => (hlt a).ne',
    fun c hc _ => w1_countable_sup c hc, ?_, hfin, ?_, fun n => ⟨by omega, by omega⟩,
    Set.to_countable _, fun x _ y _ _ => le_total x y, ?_⟩
  · intro h
    obtain ⟨a⟩ := hne
    obtain ⟨m, _, hm⟩ := h W1 succW (fun c _ hc _ => w1_countable_sup c hc)
      (fun x => (hlt x).le) a
    exact (hlt m).ne' hm
  · intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨0, by simp [IsLUB, IsLeast, lowerBounds]⟩
    · obtain ⟨s, _, hs⟩ := hfin c hc hne' hch
      exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have : s + 1 ≤ s := hs.1 (Set.mem_univ (s + 1))
    omega

/-! ### Divisibility on the integers -/

/-- grp.order.false-divisibility-on-integers.witness -/
theorem divisibility_witness :
    ((1 : ℤ) ∣ -1 ∧ (-1 : ℤ) ∣ 1 ∧ (1 : ℤ) ≠ -1) ∧
    (¬ IsPartialOrder ℤ (· ∣ ·)) ∧
    IsPreorder ℤ (· ∣ ·) ∧
    (∀ a b : ℤ, (a ∣ b ∧ b ∣ a) ↔ (a = b ∨ a = -b)) ∧
    (∀ a b : ℤ, a ∣ b ↔ AddSubgroup.zmultiples b ≤ AddSubgroup.zmultiples a) := by
  have h1 : (1 : ℤ) ∣ -1 := ⟨-1, by norm_num⟩
  have h2 : (-1 : ℤ) ∣ 1 := ⟨-1, by norm_num⟩
  refine ⟨⟨h1, h2, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (h.antisymm 1 (-1) h1 h2) (by decide)
  · exact { refl := fun a => dvd_refl a, trans := fun _ _ _ => dvd_trans }
  · intro a b
    constructor
    · rintro ⟨hab, hba⟩
      exact Int.natAbs_eq_natAbs_iff.mp
        (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hab) (Int.natAbs_dvd_natAbs.mpr hba))
    · rintro (rfl | rfl)
      · exact ⟨dvd_refl _, dvd_refl _⟩
      · exact ⟨neg_dvd.mpr (dvd_refl _), dvd_neg.mpr (dvd_refl _)⟩
  · intro a b
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]

/-! ### The double centraliser -/

theorem le_centralizer_centralizer' {G : Type*} [Group G] (H : Subgroup G) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  exact ((Subgroup.mem_centralizer_iff.mp hg) h hh).symm

theorem centralizer_triple {G : Type u} [Group G] (A : Set G) :
    Subgroup.centralizer (Subgroup.centralizer (Subgroup.centralizer A : Set G) : Set G)
      = Subgroup.centralizer A := by
  refine le_antisymm ?_ (le_centralizer_centralizer' _)
  apply Subgroup.centralizer_le
  intro a ha
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro g hg
  exact ((Subgroup.mem_centralizer_iff.mp hg) a ha).symm

/-- grp.order.false-double-centraliser.witness -/
theorem double_centraliser_witness :
    (Subgroup.centralizer ((⊥ : Subgroup (Multiplicative (ZMod 2))) : Set (Multiplicative (ZMod 2)))
        = ⊤) ∧
    (Subgroup.centralizer ((⊤ : Subgroup (Multiplicative (ZMod 2))) : Set (Multiplicative (ZMod 2)))
        = ⊤) ∧
    ((⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊥) ∧
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G),
      Subgroup.centralizer (Subgroup.centralizer (H : Set G) : Set G) = H) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      (∃ A : Set G, Subgroup.centralizer A = H) ↔
        Subgroup.centralizer (Subgroup.centralizer (H : Set G) : Set G) = H) ∧
    (∀ (G : Type u) [CommGroup G] (A : Set G), Subgroup.centralizer A = ⊤) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set G) : Set G) ∧
      Subgroup.centralizer (Subgroup.centralizer
          (Subgroup.centralizer (H : Set G) : Set G) : Set G)
        = Subgroup.centralizer (H : Set G)) := by
  have hcomm : ∀ (G : Type) [CommGroup G] (A : Set G), Subgroup.centralizer A = ⊤ := by
    intro G _ A
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact mul_comm y x
  have hne : (⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊥ := top_ne_bot
  refine ⟨hcomm _ _, hcomm _ _, hne, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h (Multiplicative (ZMod 2)) ⊥
    rw [hcomm _ _] at this
    exact hne this
  · intro G _ H
    constructor
    · rintro ⟨A, rfl⟩
      exact centralizer_triple A
    · intro h
      exact ⟨_, h⟩
  · intro G _ A
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact mul_comm y x
  · intro G _ H
    exact ⟨le_centralizer_centralizer' H, centralizer_triple _⟩

/-! ### Equal chain lengths in Sub(D4) -/

theorem maximal_chain_pgroup {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) (c : Set (Subgroup G)) (hc : IsMaxChain (· ≤ ·) c) :
    c.ncard = n + 1 := by
  have hp : p.Prime := Fact.out
  have hfin : c.Finite := Set.toFinite c
  have hpow : ∀ H : Subgroup G, ∃ i ≤ n, Nat.card H = p ^ i := by
    intro H
    have : Nat.card H ∣ p ^ n := hG ▸ Subgroup.card_subgroup_dvd_card H
    exact (Nat.dvd_prime_pow hp).mp this
  have hbot : (⊥ : Subgroup G) ∈ c := hc.bot_mem
  have htop : (⊤ : Subgroup G) ∈ c := hc.top_mem
  have himg : (fun H : Subgroup G => Nat.card H) '' c =
      (fun i => p ^ i) '' (Set.Iic n) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨H, _, rfl⟩
      obtain ⟨i, hi, h⟩ := hpow H
      exact ⟨i, hi, h.symm⟩
    · rintro _ ⟨m, hm, rfl⟩
      by_contra hcon
      have hne : ∀ x ∈ c, Nat.card x ≠ p ^ m := fun x hx h => hcon ⟨x, hx, h⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hne ⊥ hbot (by simp)
      have hmn : m ≠ n := by
        rintro rfl
        exact hne ⊤ htop (by rw [Subgroup.card_top, hG])
      have hmlt : m < n := lt_of_le_of_ne hm hmn
      have hbotlt : Nat.card (⊥ : Subgroup G) < p ^ m := by
        rw [Subgroup.card_bot]
        exact Nat.one_lt_pow hm0 hp.one_lt
      have htopgt : p ^ m < Nat.card (⊤ : Subgroup G) := by
        rw [Subgroup.card_top, hG]
        exact Nat.pow_lt_pow_right hp.one_lt hmlt
      obtain ⟨K, ⟨hKc, hKlt⟩, hKmax⟩ :=
        (hfin.subset (Set.sep_subset c (fun x => Nat.card x < p ^ m))).exists_maximalFor
          (fun x : Subgroup G => Nat.card x) _ ⟨⊥, hbot, hbotlt⟩
      obtain ⟨H, ⟨hHc, hHgt⟩, hHmin⟩ :=
        (hfin.subset (Set.sep_subset c (fun x => p ^ m < Nat.card x))).exists_minimalFor
          (fun x : Subgroup G => Nat.card x) _ ⟨⊤, htop, htopgt⟩
      have card_le : ∀ {A B : Subgroup G}, A ≤ B → Nat.card A ≤ Nat.card B :=
        fun h => Subgroup.card_le_of_le h
      have eq_of : ∀ {A B : Subgroup G}, A ≤ B → Nat.card B ≤ Nat.card A → A = B :=
        fun h h' => Subgroup.eq_of_le_of_card_ge h h'
      have hKH : K ≤ H := by
        rcases hc.isChain.total hKc hHc with h | h
        · exact h
        · have := card_le h
          omega
      have hbelow : ∀ x ∈ c, Nat.card x < p ^ m → x ≤ K := by
        intro x hx hlt
        rcases hc.isChain.total hx hKc with h | h
        · exact h
        · have h' := hKmax ⟨hx, hlt⟩ (card_le h)
          exact (eq_of h h').ge
      have habove : ∀ x ∈ c, p ^ m < Nat.card x → H ≤ x := by
        intro x hx hlt
        rcases hc.isChain.total hHc hx with h | h
        · exact h
        · have h' := hHmin ⟨hx, hlt⟩ (card_le h)
          exact (eq_of h h').ge
      obtain ⟨i, _, hKi⟩ := hpow K
      obtain ⟨j, _, hHj⟩ := hpow H
      have him : i ≤ m := by
        rw [hKi] at hKlt
        exact ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hKlt).le
      have hmj : m ≤ j := by
        rw [hHj] at hHgt
        exact ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hHgt).le
      obtain ⟨L, hLcard, hKL, hLH⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (G := G) hp
        (n := m) (H := K) (L := H) (by rw [hKi]; exact pow_dvd_pow p him)
        (by rw [hHj]; exact pow_dvd_pow p hmj) hKH
      have hLc : L ∉ c := fun h => hne L h hLcard
      have hchain : IsChain (· ≤ ·) (insert L c) := by
        apply hc.isChain.insert
        intro x hx _
        rcases lt_trichotomy (Nat.card x) (p ^ m) with h | h | h
        · exact Or.inr ((hbelow x hx h).trans hKL)
        · exact absurd h (hne x hx)
        · exact Or.inl (hLH.trans (habove x hx h))
      have := hc.2 hchain (Set.subset_insert _ _)
      exact hLc (this ▸ Set.mem_insert L c)
  have hinj : Set.InjOn (fun H : Subgroup G => Nat.card H) c := by
    intro A hA B hB h
    simp only at h
    rcases hc.isChain.total hA hB with h' | h'
    · exact Subgroup.eq_of_le_of_card_ge h' h.ge
    · exact (Subgroup.eq_of_le_of_card_ge h' h.le).symm
  rw [← hinj.ncard_image, himg,
    Set.ncard_image_of_injective _ (Nat.pow_right_injective hp.two_le),
    ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]

open DihedralGroup in
/-- grp.order.false-equal-chain-lengths-imply-modular.witness -/
theorem equal_chain_lengths_witness :
    (∀ c : Set (Subgroup (DihedralGroup 4)), IsMaxChain (· ≤ ·) c → c.ncard = 4) ∧
    (∃ A K1 B K2 : Subgroup (DihedralGroup 4),
      A = Subgroup.zpowers (sr 0) ∧ B = Subgroup.zpowers (r 1 * sr 0) ∧
      ⊥ < A ∧ A < K1 ∧ K1 < ⊤ ∧ ⊥ < B ∧ B < ⊤ ∧
      A ⊓ B = ⊥ ∧ K1 ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧ K1 ⊔ B = ⊤ ∧
      B < K2 ∧ K2 < ⊤) ∧
    (¬ IsModularLattice (Subgroup (DihedralGroup 4))) ∧
    (¬ ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L],
      (∀ c d : Set L, IsMaxChain (· ≤ ·) c → IsMaxChain (· ≤ ·) d → c.ncard = d.ncard) →
      IsModularLattice L) := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]; rfl
  have hchain : ∀ c : Set (Subgroup (DihedralGroup 4)), IsMaxChain (· ≤ ·) c → c.ncard = 4 :=
    fun c hc => maximal_chain_pgroup hcard c hc
  -- the two Klein subgroups
  let K1 : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at *
        rcases ha with rfl | rfl | rfl | rfl <;> decide }
  let K2 : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = r 0 ∨ x = r 2 ∨ x = sr 1 ∨ x = sr 3}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at *
        rcases ha with rfl | rfl | rfl | rfl <;> decide }
  have mem1 : ∀ x, x ∈ K1 ↔ x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := fun _ => Iff.rfl
  have mem2 : ∀ x, x ∈ K2 ↔ x = r 0 ∨ x = r 2 ∨ x = sr 1 ∨ x = sr 3 := fun _ => Iff.rfl
  have hz : ∀ g : DihedralGroup 4, g * g = 1 → ∀ x, x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
    intro g hg x
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hg]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left
        simp only [zpow_mul, h2, one_zpow]
      · right
        simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  set A := Subgroup.zpowers (sr 0 : DihedralGroup 4) with hA
  set B := Subgroup.zpowers (r 1 * sr 0 : DihedralGroup 4) with hB
  have hb : (r 1 * sr 0 : DihedralGroup 4) = sr 3 := by decide
  have memA : ∀ x, x ∈ A ↔ x = 1 ∨ x = sr 0 := hz _ (by decide)
  have memB : ∀ x, x ∈ B ↔ x = 1 ∨ x = sr 3 := by
    intro x
    rw [hB, hb]
    exact hz _ (by decide) x
  have hbotA : ⊥ < A := by
    rw [bot_lt_iff_ne_bot, Ne, hA, Subgroup.zpowers_eq_bot]; decide
  have hbotB : ⊥ < B := by
    rw [bot_lt_iff_ne_bot, Ne, hB, Subgroup.zpowers_eq_bot]; decide
  have hAK : A < K1 := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [hA, Subgroup.zpowers_le, mem1]; decide
    · intro h
      have : (r 2 : DihedralGroup 4) ∈ A := by rw [h, mem1]; decide
      rw [memA] at this
      revert this; decide
  have hKtop : K1 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have : (r 1 : DihedralGroup 4) ∈ K1 := h ▸ Subgroup.mem_top _
    rw [mem1] at this
    revert this; decide
  have hBK2 : B < K2 := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [hB, Subgroup.zpowers_le, mem2]; decide
    · intro h
      have : (r 2 : DihedralGroup 4) ∈ B := by rw [h, mem2]; decide
      rw [memB] at this
      revert this; decide
  have hK2top : K2 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have : (r 1 : DihedralGroup 4) ∈ K2 := h ▸ Subgroup.mem_top _
    rw [mem2] at this
    revert this; decide
  have hBtop : B < ⊤ := hBK2.trans hK2top
  have hKB : K1 ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hx
    rw [Subgroup.mem_bot]
    rcases (memB x).mp h2 with rfl | rfl
    · rfl
    · rw [mem1] at h1
      revert h1; decide
  have hAB : A ⊓ B = ⊥ := le_bot_iff.mp (hKB ▸ inf_le_inf_right B hAK.le)
  have hsup : A ⊔ B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have ha : (sr 0 : DihedralGroup 4) ∈ A ⊔ B :=
      Subgroup.mem_sup_left ((memA _).mpr (Or.inr rfl))
    have hb' : (sr 3 : DihedralGroup 4) ∈ A ⊔ B :=
      Subgroup.mem_sup_right ((memB _).mpr (Or.inr rfl))
    have h1 : (r 1 : DihedralGroup 4) ∈ A ⊔ B := by
      have := mul_mem hb' ha
      have e : (sr 3 * sr 0 : DihedralGroup 4) = r 1 := by decide
      rwa [e] at this
    have hr : ∀ i : ZMod 4, (r i : DihedralGroup 4) ∈ A ⊔ B := by
      intro i
      have := pow_mem h1 i.val
      rwa [r_one_pow, ZMod.natCast_zmod_val] at this
    cases x with
    | r i => exact hr i
    | sr i =>
      have := mul_mem ha (hr i)
      rwa [sr_mul_r, zero_add] at this
  have hsupK : K1 ⊔ B = ⊤ := top_le_iff.mp (hsup ▸ sup_le_sup_right hAK.le B)
  have hnm : ¬ IsModularLattice (Subgroup (DihedralGroup 4)) := by
    intro hm
    have h := sup_inf_assoc_of_le B (z := K1) hAK.le
    rw [hsup, top_inf_eq, inf_comm B K1, hKB, sup_bot_eq] at h
    exact not_le_of_gt hAK h.le
  refine ⟨hchain, ⟨A, K1, B, K2, rfl, rfl, hbotA, hAK, hKtop, hbotB, hBtop, hAB, hKB, hsup,
    hsupK, hBK2, hK2top⟩, hnm, ?_⟩
  intro h
  exact hnm (h (Subgroup (DihedralGroup 4)) fun c d hc hd => by rw [hchain c hc, hchain d hd])

/-! ### The rationals have no basis -/

/-- grp.order.false-every-abelian-group-has-a-basis.witness -/
theorem rationals_no_basis :
    (∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 → a ≠ 0 → c ≠ 0 →
      c * b ≠ 0 ∧ a * d ≠ 0 ∧
      (c * b) • ((a : ℚ) / b) - (a * d) • ((c : ℚ) / d) = 0) ∧
    (∀ s : Set ℚ, LinearIndependent ℤ ((↑) : s → ℚ) → s.Subsingleton) ∧
    (∀ q : ℚ, AddSubgroup.zmultiples q ≠ ⊤) ∧
    (Submodule.span ℤ (∅ : Set ℚ) = ⊥ ∧ (⊥ : Submodule ℤ ℚ) ≠ ⊤) ∧
    (∀ s : Set ℚ, LinearIndependent ℤ ((↑) : s → ℚ) → Submodule.span ℤ s ≠ ⊤) ∧
    (∀ ι : Type u, IsEmpty (Module.Basis ι ℤ ℚ)) ∧
    (¬ ∀ (A : Type) [AddCommGroup A], ∃ (ι : Type), Nonempty (Module.Basis ι ℤ A)) ∧
    (LinearIndependent ℤ ((↑) : ({1} : Set ℚ) → ℚ) ∧
      (1/2 : ℚ) ∉ Submodule.span ℤ ({1} : Set ℚ) ∧
      (1 : ℤ) • (1 : ℚ) - (2 : ℤ) • (1/2 : ℚ) = 0 ∧
      ¬ LinearIndependent ℤ ((↑) : ({1, 1/2} : Set ℚ) → ℚ)) := by
  have hrel : ∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 →
      (c * b) • ((a : ℚ) / b) - (a * d) • ((c : ℚ) / d) = 0 := by
    intro a b c d hb hd
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    simp only [zsmul_eq_mul, Int.cast_mul]
    field_simp
    ring
  have hsub : ∀ s : Set ℚ, LinearIndependent ℤ ((↑) : s → ℚ) → s.Subsingleton := by
    intro s hs x hx y hy
    by_contra hxy
    have h0 : ∀ z ∈ s, z ≠ 0 := fun z hz => hs.ne_zero ⟨z, hz⟩
    have hpair : LinearIndependent ℤ ![x, y] := by
      have hinj : Function.Injective (![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → s) := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp [Subtype.ext_iff] at h ⊢
        · exact hxy h
        · exact hxy h.symm
      have := hs.comp _ hinj
      convert this using 1
      funext i
      fin_cases i <;> rfl
    have hnum : y.num * x.den ≠ 0 :=
      mul_ne_zero (Rat.num_ne_zero.mpr (h0 y hy)) (by exact_mod_cast x.den_nz)
    have h := hrel x.num x.den y.num y.den (by exact_mod_cast x.den_nz)
      (by exact_mod_cast y.den_nz)
    simp only [Int.cast_natCast, Rat.num_div_den] at h
    rw [sub_eq_add_neg, ← neg_smul] at h
    exact hnum (LinearIndependent.pair_iff.mp hpair _ _ h).1
  have hz : ∀ q : ℚ, AddSubgroup.zmultiples q ≠ ⊤ := by
    intro q h
    have hmem : q / 2 ∈ AddSubgroup.zmultiples q := h ▸ AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rcases eq_or_ne q 0 with rfl | hq
    · have h1 : (1:ℚ) ∈ AddSubgroup.zmultiples (0:ℚ) := h ▸ AddSubgroup.mem_top _
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
      simp at hm
    · rw [zsmul_eq_mul] at hk
      have h2 : ((2 * k : ℤ) : ℚ) = ((1:ℤ) : ℚ) := by
        have : ((2 * k : ℤ) : ℚ) * q = 1 * q := by
          push_cast; linear_combination 2 * hk
        simpa using mul_right_cancel₀ hq this
      have : 2 * k = 1 := by exact_mod_cast h2
      omega
  have hbt : (⊥ : Submodule ℤ ℚ) ≠ ⊤ := by
    intro h
    have : (1:ℚ) ∈ (⊥ : Submodule ℤ ℚ) := h ▸ Submodule.mem_top
    simp at this
  have hspan : ∀ s : Set ℚ, LinearIndependent ℤ ((↑) : s → ℚ) → Submodule.span ℤ s ≠ ⊤ := by
    intro s hs h
    rcases (hsub s hs).eq_empty_or_singleton with rfl | ⟨q, rfl⟩
    · rw [Submodule.span_empty] at h
      exact hbt h
    · apply hz q
      rw [eq_top_iff]
      intro x _
      have : x ∈ Submodule.span ℤ ({q} : Set ℚ) := h ▸ Submodule.mem_top
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp this
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hk⟩
  have hbasis : ∀ ι : Type u, IsEmpty (Module.Basis ι ℤ ℚ) := by
    intro ι
    refine ⟨fun b => ?_⟩
    have hli : LinearIndependent ℤ ((↑) : Set.range b → ℚ) := b.linearIndependent.linearIndepOn_id
    exact hspan _ hli b.span_eq
  have hbasis0 : ∀ ι : Type, IsEmpty (Module.Basis ι ℤ ℚ) := by
    intro ι
    refine ⟨fun b => ?_⟩
    have hli : LinearIndependent ℤ ((↑) : Set.range b → ℚ) := b.linearIndependent.linearIndepOn_id
    exact hspan _ hli b.span_eq
  have h12 : (1 : ℤ) • (1 : ℚ) - (2 : ℤ) • (1/2 : ℚ) = 0 := by norm_num
  refine ⟨fun a b c d hb hd ha hc => ⟨mul_ne_zero hc hb, mul_ne_zero ha hd, hrel a b c d hb hd⟩,
    hsub, hz, ⟨Submodule.span_empty, hbt⟩, hspan, hbasis, ?_, ?_, ?_, h12, ?_⟩
  · intro h
    obtain ⟨ι, ⟨b⟩⟩ := h ℚ
    have e : (AddCommGroup.toIntModule ℚ) = (inferInstance : Module ℤ ℚ) :=
      Subsingleton.elim _ _
    exact (hbasis0 ι).false (e ▸ b)
  · exact LinearIndepOn.singleton (v := id) one_ne_zero
  · intro h
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
    rw [zsmul_eq_mul, mul_one] at hk
    have : ((2 * k : ℤ) : ℚ) = ((1:ℤ) : ℚ) := by push_cast; rw [hk]; norm_num
    have : 2 * k = 1 := by exact_mod_cast this
    omega
  · intro h
    have := hsub _ h (Set.mem_insert (1:ℚ) _) (Set.mem_insert_of_mem _ rfl)
    norm_num at this

/-! ### A closure operator that is not finitary -/

open Classical in
/-- The closed sets are the finite sets and ℕ. -/
noncomputable def finCl : ClosureOperator (Set ℕ) :=
  ClosureOperator.mk' (fun s => if s.Finite then s else univ)
    (by
      intro s t h
      by_cases ht : t.Finite
      · have hs := ht.subset h
        simp only [ite_eq_left hs, ite_eq_left ht]
        exact h
      · simp only [ite_eq_right ht]
        exact subset_univ _)
    (fun s => by
      by_cases h : s.Finite
      · simp [h]
      · simp [h])
    (fun s => by
      by_cases h : s.Finite
      · simp [h]
      · simp [h, Set.infinite_univ])

/-- The n-th topology of the second witness. -/
def Tn (n : ℕ) : Set (Set ℕ) := {s | s ⊆ Iio n ∨ s = univ}

theorem Tn_top (n : ℕ) : ∃ t : TopologicalSpace ℕ, {s | t.IsOpen s} = Tn n := by
  refine ⟨
    { IsOpen := fun s => s ∈ Tn n
      isOpen_univ := Or.inr rfl
      isOpen_inter := ?_
      isOpen_sUnion := ?_ }, rfl⟩
  · rintro s t (hs | rfl) ht
    · exact Or.inl (inter_subset_left.trans hs)
    · rwa [univ_inter]
  · intro S hS
    by_cases h : univ ∈ S
    · exact Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem h))
    · refine Or.inl (sUnion_subset fun s hs => ?_)
      rcases hS s hs with h' | rfl
      · exact h'
      · exact absurd hs h

/-- "The topology generated by", as a closure operator on families of subsets. -/
def genCl : ClosureOperator (Set (Set ℕ)) :=
  ClosureOperator.mk' (fun S => {s | TopologicalSpace.GenerateOpen S s})
    (by
      intro S T h s hs
      induction hs with
      | basic u hu => exact .basic u (h hu)
      | univ => exact .univ
      | inter u v _ _ hu hv => exact .inter u v hu hv
      | sUnion K _ hK => exact .sUnion K hK)
    (fun S s hs => .basic s hs)
    (by
      intro S s hs
      change TopologicalSpace.GenerateOpen {s | TopologicalSpace.GenerateOpen S s} s at hs
      induction hs with
      | basic u hu => exact hu
      | univ => exact .univ
      | inter u v _ _ hu hv => exact .inter u v hu hv
      | sUnion K _ hK => exact .sUnion K hK)

theorem genCl_closed_of_top (S : Set (Set ℕ)) (t : TopologicalSpace ℕ)
    (h : {s | t.IsOpen s} = S) : genCl S = S := by
  refine le_antisymm ?_ (genCl.le_closure S)
  intro s hs
  change TopologicalSpace.GenerateOpen S s at hs
  subst h
  induction hs with
  | basic u hu => exact hu
  | univ => exact t.isOpen_univ
  | inter u v _ _ hu hv => exact t.isOpen_inter u v hu hv
  | sUnion K _ hK => exact t.isOpen_sUnion K hK

/-- grp.order.false-every-closure-is-finitary.witness -/
theorem closure_not_finitary_witness :
    (∀ F : Set (Set ℕ), (∀ s ∈ F, s.Finite ∨ s = univ) → (⋂₀ F).Finite ∨ ⋂₀ F = univ) ∧
    (∀ s : Set ℕ, finCl s = s ↔ s.Finite ∨ s = univ) ∧
    (∀ s : Set ℕ, (s.Finite → finCl s = s) ∧ (s.Infinite → finCl s = univ)) ∧
    (∃ C : ℕ → Set ℕ, (∀ n, C n = (fun k => 2 * k) '' Iic n) ∧ Monotone C ∧
      (∀ n, finCl (C n) = C n) ∧ (⋃ n, C n) = {m | Even m} ∧
      (⋃ n, C n).Infinite ∧ (⋃ n, C n) ≠ univ ∧ finCl (⋃ n, C n) ≠ ⋃ n, C n ∧
      finCl (⋃ n, C n) = univ) ∧
    (¬ ∀ (X : Type) (c : ClosureOperator (Set X)) (F : Set (Set X)),
      IsChain (· ⊆ ·) F → (∀ s ∈ F, c s = s) → c (⋃₀ F) = ⋃₀ F) ∧
    -- the second witness
    ((∀ n, 1 ≤ n → ∃ t : TopologicalSpace ℕ, {s | t.IsOpen s} = Tn n) ∧
      (∀ n, Tn n ⊆ Tn (n + 1)) ∧
      (⋃ n ∈ Ici 1, Tn n) = {s : Set ℕ | s.Finite ∨ s = univ} ∧
      (∀ k : ℕ, {2 * k} ∈ ⋃ n ∈ Ici 1, Tn n) ∧
      ((⋃ k : ℕ, ({2 * k} : Set ℕ)) ∉ ⋃ n ∈ Ici 1, Tn n) ∧
      (¬ ∃ t : TopologicalSpace ℕ, {s | t.IsOpen s} = ⋃ n ∈ Ici 1, Tn n) ∧
      (∀ n, genCl (Tn n) = Tn n) ∧
      genCl (⋃ n ∈ Ici 1, Tn n) ≠ ⋃ n ∈ Ici 1, Tn n) := by
  have hfin : ∀ s : Set ℕ, s.Finite → finCl s = s := by
    classical
    intro s h
    show (if s.Finite then s else univ) = s
    simp [h]
  have hinf : ∀ s : Set ℕ, s.Infinite → finCl s = univ := by
    classical
    intro s h
    have h' : ¬ s.Finite := h
    show (if s.Finite then s else univ) = univ
    simp [h']
  have hcl : ∀ s : Set ℕ, finCl s = s ↔ s.Finite ∨ s = univ := by
    intro s
    by_cases h : s.Finite
    · simp [hfin s h, h]
    · rw [hinf s h]
      simp [h, eq_comm]
  have heven : (⋃ n, (fun k => 2 * k) '' Iic n) = {m : ℕ | Even m} := by
    ext m
    simp only [mem_iUnion, mem_image, mem_Iic, mem_ofPred_eq]
    constructor
    · rintro ⟨n, k, _, rfl⟩
      exact even_two_mul k
    · rintro ⟨k, rfl⟩
      exact ⟨k, k, le_rfl, by omega⟩
  have hinfE : {m : ℕ | Even m}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k) ?_ ?_
    · intro a b h
      simp at h
      omega
    · exact fun k => even_two_mul k
  have hneE : {m : ℕ | Even m} ≠ univ := by
    intro h
    have : (1:ℕ) ∈ {m : ℕ | Even m} := h ▸ mem_univ _
    simp at this
  have hmono : Monotone (fun n : ℕ => (fun k => 2 * k) '' Iic n) :=
    fun a b h => image_mono (Iic_subset_Iic.mpr h)
  have hC : ∀ n : ℕ, finCl ((fun k => 2 * k) '' Iic n) = (fun k => 2 * k) '' Iic n :=
    fun n => hfin _ ((finite_Iic n).image _)
  have hunion : (⋃ n ∈ Ici 1, Tn n) = {s : Set ℕ | s.Finite ∨ s = univ} := by
    ext s
    simp only [mem_iUnion, mem_Ici, mem_ofPred_eq, Tn, exists_prop]
    constructor
    · rintro ⟨n, _, h | h⟩
      · exact Or.inl ((finite_Iio n).subset h)
      · exact Or.inr h
    · rintro (h | h)
      · obtain ⟨b, hb⟩ := h.bddAbove
        exact ⟨b + 1, by omega, Or.inl fun x hx => Nat.lt_succ_of_le (hb hx)⟩
      · exact ⟨1, le_rfl, Or.inr h⟩
  have hsing : ∀ k : ℕ, {2 * k} ∈ ⋃ n ∈ Ici 1, Tn n := by
    intro k
    rw [hunion]
    exact Or.inl (finite_singleton _)
  have hU : (⋃ k : ℕ, ({2 * k} : Set ℕ)) = {m : ℕ | Even m} := by
    ext m
    simp only [mem_iUnion, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact even_two_mul k
    · rintro ⟨k, rfl⟩
      exact ⟨k, by omega⟩
  have hnot : (⋃ k : ℕ, ({2 * k} : Set ℕ)) ∉ ⋃ n ∈ Ici 1, Tn n := by
    rw [hunion, hU]
    rintro (h | h)
    · exact hinfE h
    · exact hneE h
  have hnt : ¬ ∃ t : TopologicalSpace ℕ, {s | t.IsOpen s} = ⋃ n ∈ Ici 1, Tn n := by
    rintro ⟨t, ht⟩
    apply hnot
    rw [← ht]
    exact isOpen_iUnion fun k => (ht.symm ▸ hsing k : {2 * k} ∈ {s | t.IsOpen s})
  refine ⟨?_, hcl, fun s => ⟨hfin s, hinf s⟩,
    ⟨_, fun _ => rfl, hmono, hC, heven, heven ▸ hinfE, heven ▸ hneE, ?_, ?_⟩, ?_,
    fun n _ => Tn_top n, ?_, hunion, hsing, hnot, hnt,
    fun n => (let ⟨t, ht⟩ := Tn_top n; genCl_closed_of_top _ t ht), ?_⟩
  · intro F hF
    by_cases h : ∃ s ∈ F, s.Finite
    · obtain ⟨s, hs, hsf⟩ := h
      exact Or.inl (hsf.subset (sInter_subset_of_mem hs))
    · refine Or.inr (sInter_eq_univ.mpr fun s hs => ?_)
      rcases hF s hs with h' | h'
      · exact absurd ⟨s, hs, h'⟩ h
      · exact h'
  · rw [heven, hinf _ hinfE]
    exact hneE.symm
  · rw [heven, hinf _ hinfE]
  · intro h
    have := h ℕ finCl (range fun n : ℕ => (fun k => 2 * k) '' Iic n)
      hmono.isChain_range (by
        rintro s ⟨n, rfl⟩
        exact hC n)
    rw [sUnion_range, heven, hinf _ hinfE] at this
    exact hneE this.symm
  · rintro n s (h | h)
    · exact Or.inl (h.trans (Iio_subset_Iio (Nat.le_succ n)))
    · exact Or.inr h
  · intro h
    apply hnot
    rw [← h]
    exact TopologicalSpace.GenerateOpen.sUnion _ (by
      rintro s ⟨k, rfl⟩
      exact .basic _ (hsing k))

/-! ### Groups without maximal subgroups -/

theorem no_coatom_of_divisible {A : Type*} [AddCommGroup A]
    (hd : ∀ n : ℕ, n ≠ 0 → ∀ a : A, ∃ b : A, n • b = a) (H : AddSubgroup A) : ¬ IsCoatom H := by
  intro hH
  have : IsSimpleAddGroup (A ⧸ H) := by
    have : IsSimpleOrder (AddSubgroup (A ⧸ H)) := by
      have h1 : IsSimpleOrder (Set.Ici H) := Set.isSimpleOrder_Ici_iff_isCoatom.mpr hH
      have e : AddSubgroup (A ⧸ H) ≃o Set.Ici H := QuotientAddGroup.comapMk'OrderIso H
      exact e.isSimpleOrder
    have : Nontrivial (A ⧸ H) := by
      obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
        by_contra h
        push Not at h
        exact hH.1 (eq_top_iff.mpr fun x _ => h x)
      exact ⟨⟨(x : A ⧸ H), 0, fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)⟩⟩
    exact ⟨fun K _ => eq_bot_or_eq_top K⟩
  have hp : (Nat.card (A ⧸ H)).Prime := IsSimpleAddGroup.prime_card
  apply hH.1
  rw [eq_top_iff]
  intro a _
  obtain ⟨b, hb⟩ := hd _ hp.ne_zero a
  have : ((a : A) : A ⧸ H) = 0 := by
    rw [← hb, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  exact (QuotientAddGroup.eq_zero_iff a).mp this

/-- The Prüfer 2-group. -/
def Prufer : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ n : ℕ, 2 ^ n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have h1 : 2 ^ (m + n) • x = 0 := by rw [pow_add, mul_comm, mul_smul, hm, smul_zero]
    have h2 : 2 ^ (m + n) • y = 0 := by rw [pow_add, mul_smul, hn, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- The class of 1/2^n. -/
def gen (n : ℕ) : Prufer :=
  ⟨(((1:ℚ) / 2 ^ n : ℚ) : AddCircle (1:ℚ)), n, by
    rw [← AddCircle.coe_nsmul]
    have : (2 ^ n : ℕ) • ((1:ℚ) / 2 ^ n) = 1 := by
      rw [nsmul_eq_mul]
      push_cast
      field_simp
    rw [this]
    exact AddCircle.coe_period 1⟩

/-- The subgroup of elements killed by 2^n. -/
def Pn (n : ℕ) : AddSubgroup Prufer where
  carrier := {x | 2 ^ n • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, hx, neg_zero]

theorem mem_Pn (n : ℕ) (x : Prufer) : x ∈ Pn n ↔ 2 ^ n • x = 0 := Iff.rfl

theorem addOrderOf_gen (n : ℕ) : addOrderOf (gen n) = 2 ^ n := by
  rw [← AddSubgroup.addOrderOf_coe]
  have := AddCircle.addOrderOf_period_div (p := (1:ℚ)) (n := 2 ^ n) (pow_pos (by norm_num) n)
  push_cast at this
  exact this

theorem gen_mem (n : ℕ) : gen n ∈ Pn n := by
  rw [mem_Pn, ← addOrderOf_gen n]
  exact addOrderOf_nsmul_eq_zero _

theorem Pn_mono : Monotone Pn := by
  intro m n h x hx
  rw [mem_Pn] at *
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, hx, smul_zero]

theorem Pn_lt_succ (n : ℕ) : Pn n < Pn (n + 1) := by
  refine lt_of_le_of_ne (Pn_mono (Nat.le_succ n)) fun h => ?_
  have h1 : gen (n + 1) ∈ Pn n := h ▸ gen_mem (n + 1)
  rw [mem_Pn, ← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_gen,
    Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h1
  omega

/-- An element of order 2^n generates Pn n. -/
theorem Pn_le_zmultiples (x : Prufer) (n : ℕ) (hx : addOrderOf x = 2 ^ n) :
    Pn n ≤ AddSubgroup.zmultiples x := by
  intro y hy
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  -- every element killed by 2^n is a multiple of gen n
  have key : ∀ z : Prufer, 2 ^ n • z = 0 → z ∈ AddSubgroup.zmultiples (gen n) := by
    intro z hz
    have hz' : 2 ^ n • (z : AddCircle (1:ℚ)) = 0 := by
      rw [← AddSubgroup.coe_nsmul, hz, AddSubgroup.coe_zero]
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1:ℚ)) hpos).mp hz'
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(m : ℤ), ?_⟩
    apply Subtype.ext
    rw [natCast_zsmul, AddSubgroup.coe_nsmul, ← hm]
    show m • (((1:ℚ) / 2 ^ n : ℚ) : AddCircle (1:ℚ)) = _
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hxmem : x ∈ AddSubgroup.zmultiples (gen n) := key x (hx ▸ addOrderOf_nsmul_eq_zero x)
  have hle : AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples (gen n) :=
    AddSubgroup.zmultiples_le.mpr hxmem
  have hfin : Finite (AddSubgroup.zmultiples (gen n)) := by
    apply Nat.finite_of_card_ne_zero
    rw [Nat.card_zmultiples, addOrderOf_gen]
    exact hpos.ne'
  have heq : AddSubgroup.zmultiples x = AddSubgroup.zmultiples (gen n) := by
    refine AddSubgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zmultiples, Nat.card_zmultiples, addOrderOf_gen, hx]
  rw [heq]
  exact key y hy

theorem prufer_order (x : Prufer) : ∃ n, addOrderOf x = 2 ^ n := by
  obtain ⟨n, hn⟩ := x.2
  have : 2 ^ n • x = 0 := Subtype.ext (by rw [AddSubgroup.coe_nsmul, hn, AddSubgroup.coe_zero])
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_of_nsmul_eq_zero this)
  exact ⟨k, hk⟩

theorem prufer_proper (H : AddSubgroup Prufer) (hH : H ≠ ⊤) : ∃ n, H = Pn n := by
  have hmem : ∀ x : Prufer, ∀ n, addOrderOf x = 2 ^ n → x ∈ Pn n := by
    intro x n h
    rw [mem_Pn, ← h]
    exact addOrderOf_nsmul_eq_zero x
  have hPle : ∀ x ∈ H, ∀ n, addOrderOf x = 2 ^ n → Pn n ≤ H := by
    intro x hx n h
    exact (Pn_le_zmultiples x n h).trans (AddSubgroup.zmultiples_le.mpr hx)
  have hbdd : ∃ N, ∀ n, (∃ x ∈ H, addOrderOf x = 2 ^ n) → n ≤ N := by
    by_contra h
    push Not at h
    apply hH
    rw [eq_top_iff]
    intro y _
    obtain ⟨m, hm⟩ := prufer_order y
    obtain ⟨n, ⟨x, hx, hxo⟩, hmn⟩ := h m
    exact hPle x hx n hxo (Pn_mono hmn.le (hmem y m hm))
  obtain ⟨N, hN⟩ := hbdd
  classical
  let S := (Finset.range (N + 1)).filter fun n => ∃ x ∈ H, addOrderOf x = 2 ^ n
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, 0, H.zero_mem, by simp⟩
  have hM := S.max'_mem ⟨0, h0⟩
  obtain ⟨_, x, hx, hxo⟩ := Finset.mem_filter.mp hM
  refine ⟨S.max' ⟨0, h0⟩, le_antisymm ?_ (hPle x hx _ hxo)⟩
  intro y hy
  obtain ⟨m, hm⟩ := prufer_order y
  have hmS : m ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, y, hy, hm⟩
    exact Nat.lt_succ_of_le (hN m ⟨y, hy, hm⟩)
  exact Pn_mono (S.le_max' m hmS) (hmem y m hm)

/-- grp.order.false-every-group-has-maximal-subgroup.witness -/
theorem no_maximal_subgroup_witness :
    Nontrivial Prufer ∧
    (∀ n, Pn n < Pn (n + 1)) ∧ (∀ n, Pn n ≠ ⊤) ∧
    (∀ H : AddSubgroup Prufer, H ≠ ⊤ → ∃ n, H = Pn n) ∧
    (⨆ n, Pn n) = ⊤ ∧
    (¬ ∃ U : AddSubgroup Prufer, U ≠ ⊤ ∧ ∀ n, Pn n ≤ U) ∧
    (∀ H : AddSubgroup Prufer, ¬ IsCoatom H) ∧
    (∀ H : AddSubgroup ℚ, ¬ IsCoatom H) ∧
    (∀ H : AddSubgroup (AddCircle (1 : ℚ)), ¬ IsCoatom H) ∧
    (∀ H : AddSubgroup ℝ, ¬ IsCoatom H) ∧
    ¬ AddGroup.FG Prufer ∧
    (¬ ∀ (G : Type) [Group G] [Nontrivial G], ∃ H : Subgroup G, IsCoatom H) := by
  have hne : ∀ n, Pn n ≠ ⊤ := fun n h =>
    absurd (h ▸ Pn_lt_succ n) not_top_lt
  have hsup : (⨆ n, Pn n) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨n, hn⟩ := prufer_order x
    refine AddSubgroup.mem_iSup_of_mem n ?_
    rw [mem_Pn, ← hn]
    exact addOrderOf_nsmul_eq_zero x
  have hP : ∀ H : AddSubgroup Prufer, ¬ IsCoatom H := by
    intro H hH
    obtain ⟨n, rfl⟩ := prufer_proper H hH.1
    exact hne (n + 1) (hH.2 _ (Pn_lt_succ n))
  have hnt : Nontrivial Prufer := by
    refine ⟨⟨gen 1, 0, fun h => ?_⟩⟩
    have := addOrderOf_gen 1
    rw [h, addOrderOf_zero] at this
    norm_num at this
  have hQ : ∀ H : AddSubgroup ℚ, ¬ IsCoatom H := by
    refine no_coatom_of_divisible fun n hn a => ⟨a / n, ?_⟩
    have : (n:ℚ) ≠ 0 := by exact_mod_cast hn
    rw [nsmul_eq_mul]
    field_simp
  have hQZ : ∀ H : AddSubgroup (AddCircle (1 : ℚ)), ¬ IsCoatom H := by
    refine no_coatom_of_divisible fun n hn a => ?_
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨((q / n : ℚ) : AddCircle (1:ℚ)), ?_⟩
    rw [← AddCircle.coe_nsmul]
    have : (n:ℚ) ≠ 0 := by exact_mod_cast hn
    congr 1
    rw [nsmul_eq_mul]
    field_simp
  have hR : ∀ H : AddSubgroup ℝ, ¬ IsCoatom H := by
    refine no_coatom_of_divisible fun n hn a => ⟨a / n, ?_⟩
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [nsmul_eq_mul]
    field_simp
  have hfg : ¬ AddGroup.FG Prufer := by
    intro h
    obtain ⟨S, hS, hSfin⟩ := AddGroup.fg_iff.mp h
    have hb : ∀ x : Prufer, ∃ n, x ∈ Pn n := fun x => by
      obtain ⟨n, hn⟩ := prufer_order x
      exact ⟨n, by rw [mem_Pn, ← hn]; exact addOrderOf_nsmul_eq_zero x⟩
    choose f hf using hb
    have : AddSubgroup.closure S ≤ Pn (hSfin.toFinset.sup f) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      exact Pn_mono (Finset.le_sup (hSfin.mem_toFinset.mpr hx)) (hf x)
    rw [hS] at this
    exact hne _ (top_le_iff.mp this)
  refine ⟨hnt, Pn_lt_succ, hne, prufer_proper, hsup, ?_, hP, hQ, hQZ, hR, hfg, ?_⟩
  · rintro ⟨U, hU, h⟩
    exact hU (top_le_iff.mp (hsup ▸ iSup_le h))
  · intro h
    obtain ⟨H, hH⟩ := h (Multiplicative ℚ)
    exact hQ (Subgroup.toAddSubgroup' H)
      ((Subgroup.toAddSubgroup'.isCoatom_iff H).mpr hH)

/-! ### The pentagon is not a subgroup lattice -/

/-- The five elements of the pentagon: 0 < a < c < 1 and 0 < b < 1. -/
inductive N5 | o | a | c | b | i
  deriving DecidableEq

namespace N5

instance : Fintype N5 :=
  ⟨{o, a, c, b, i}, fun x => by cases x <;> decide⟩

def le : N5 → N5 → Bool
  | o, _ => true
  | _, i => true
  | a, a => true
  | a, c => true
  | c, c => true
  | b, b => true
  | _, _ => false

def sup : N5 → N5 → N5
  | x, y => if le x y then y else if le y x then x else i

def inf : N5 → N5 → N5
  | x, y => if le x y then x else if le y x then y else o

instance : LE N5 := ⟨fun x y => le x y = true⟩
instance : LT N5 := ⟨fun x y => le x y = true ∧ ¬ le y x = true⟩
instance : DecidableRel (α := N5) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y = true))
instance : DecidableRel (α := N5) (· < ·) := fun x y =>
  inferInstanceAs (Decidable (le x y = true ∧ ¬ le y x = true))

instance : Lattice N5 where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := by intro x; cases x <;> decide
  le_trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by
    intro x y
    cases x <;> cases y <;> decide
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  sup := sup
  inf := inf
  le_sup_left := by intro x y; cases x <;> cases y <;> decide
  le_sup_right := by intro x y; cases x <;> cases y <;> decide
  sup_le := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  inf_le_left := by intro x y; cases x <;> cases y <;> decide
  inf_le_right := by intro x y; cases x <;> cases y <;> decide
  le_inf := by intro x y z; cases x <;> cases y <;> cases z <;> decide

instance : OrderTop N5 where
  top := i
  le_top := by intro x; cases x <;> decide

end N5

theorem exists_notMem_of_ne_top {G : Type*} [Group G] (H K : Subgroup G) (hH : H ≠ ⊤)
    (hK : K ≠ ⊤) : ∃ g : G, g ∉ H ∧ g ∉ K := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra h
    push Not at h
    exact hH (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra h
    push Not at h
    exact hK (eq_top_iff.mpr fun x _ => h x)
  by_cases hxK : x ∈ K
  · by_cases hyH : y ∈ H
    · exact ⟨x * y, fun h => hx ((Subgroup.mul_mem_cancel_right _ hyH).mp h),
        fun h => hy ((Subgroup.mul_mem_cancel_left _ hxK).mp h)⟩
    · exact ⟨y, hyH, hy⟩
  · exact ⟨x, hx, hxK⟩

theorem zpowers_ne_top_of_not_isCyclic {G : Type*} [Group G] (h : ¬ IsCyclic G) (g : G) :
    Subgroup.zpowers g ≠ ⊤ :=
  fun htop => h ⟨g, fun x => show x ∈ Subgroup.zpowers g from htop ▸ Subgroup.mem_top x⟩

theorem three_subgroups_of_not_isCyclic {G : Type*} [Group G] (h : ¬ IsCyclic G) :
    ∃ A B C : Subgroup G, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      (A ≠ ⊥ ∧ A ≠ ⊤) ∧ (B ≠ ⊥ ∧ B ≠ ⊤) ∧ (C ≠ ⊥ ∧ C ≠ ⊤) := by
  have hz := zpowers_ne_top_of_not_isCyclic h
  have nb : ∀ (g : G) (H : Subgroup G), g ∉ H → Subgroup.zpowers g ≠ ⊥ := by
    intro g H hg hb
    rw [Subgroup.zpowers_eq_bot] at hb
    exact hg (hb ▸ H.one_mem)
  have ne : ∀ (g : G) (H : Subgroup G), g ∉ H → H ≠ Subgroup.zpowers g :=
    fun g H hg e => hg (e ▸ Subgroup.mem_zpowers g)
  obtain ⟨a, ha⟩ : ∃ a : G, a ∉ (⊥ : Subgroup G) := by
    by_contra h'
    push Not at h'
    exact hz 1 (eq_top_iff.mpr fun x _ => by
      rw [Subgroup.mem_bot.mp (h' x)]
      exact one_mem _)
  obtain ⟨b, hb, -⟩ := exists_notMem_of_ne_top _ _ (hz a) (hz a)
  obtain ⟨c, hca, hcb⟩ := exists_notMem_of_ne_top _ _ (hz a) (hz b)
  exact ⟨_, _, _, ne b _ hb, ne c _ hca, ne c _ hcb, ⟨nb a _ ha, hz a⟩,
    ⟨nb b _ hb, hz b⟩, ⟨nb c _ hca, hz c⟩⟩

theorem isEmpty_orderIso_N5 (G : Type u) [Group G] : IsEmpty (Subgroup G ≃o N5) := by
  refine ⟨fun e => ?_⟩
  by_cases hcyc : IsCyclic G
  · let : CommGroup G := hcyc.commGroup
    have h1 : e.symm N5.a ≤ e.symm N5.c := e.symm.monotone (by decide)
    have h := sup_inf_assoc_of_le (e.symm N5.b) h1
    have h' := congrArg e h
    simp only [e.map_inf, e.map_sup, OrderIso.apply_symm_apply] at h'
    revert h'
    decide
  · have hcover : ∀ g : G, g ∈ e.symm N5.b ∨ g ∈ e.symm N5.c := by
      intro g
      have hg : e (Subgroup.zpowers g) ≠ N5.i := by
        intro h
        apply hcyc
        have htop : Subgroup.zpowers g = ⊤ := by
          apply e.injective
          rw [h, e.map_top]
          rfl
        exact ⟨g, fun x => show x ∈ Subgroup.zpowers g from htop ▸ Subgroup.mem_top x⟩
      have h2 : ∀ x : N5, x ≠ N5.i → x ≤ N5.b ∨ x ≤ N5.c := by
        intro x
        cases x <;> decide
      have hm := Subgroup.mem_zpowers g
      rcases h2 _ hg with h | h
      · exact Or.inl ((e.le_symm_apply.mpr h) hm)
      · exact Or.inr ((e.le_symm_apply.mpr h) hm)
    have hne : ∀ x : N5, x ≠ N5.i → e.symm x ≠ ⊤ := by
      intro x hx h
      apply hx
      have := congrArg e h
      rw [e.apply_symm_apply, e.map_top] at this
      exact this
    obtain ⟨x, hx⟩ : ∃ x, x ∉ e.symm N5.b := by
      by_contra h
      push Not at h
      exact hne N5.b (by decide) (eq_top_iff.mpr fun x _ => h x)
    obtain ⟨y, hy⟩ : ∃ y, y ∉ e.symm N5.c := by
      by_contra h
      push Not at h
      exact hne N5.c (by decide) (eq_top_iff.mpr fun x _ => h x)
    have hxc := (hcover x).resolve_left hx
    have hyb := (hcover y).resolve_right hy
    rcases hcover (x * y) with h | h
    · exact hx ((Subgroup.mul_mem_cancel_right _ hyb).mp h)
    · exact hy ((Subgroup.mul_mem_cancel_left _ hxc).mp h)

/-- grp.order.false-every-lattice-is-a-subgroup-lattice.witness -/
theorem pentagon_not_subgroup_lattice :
    (Nat.card N5 = 5 ∧ N5.o < N5.a ∧ N5.a < N5.c ∧ N5.c < N5.i ∧ N5.o < N5.b ∧ N5.b < N5.i ∧
      ¬ N5.a ≤ N5.b ∧ ¬ N5.b ≤ N5.a ∧ ¬ N5.c ≤ N5.b ∧ ¬ N5.b ≤ N5.c) ∧
    (∀ (G : Type u) [Group G], IsEmpty (Subgroup G ≃o N5)) ∧
    (¬ ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L],
      ∃ (G : Type) (_ : Group G), Nonempty (Subgroup G ≃o L)) ∧
    -- where the argument fails
    (∀ (G : Type u) [Group G], ¬ IsCyclic G →
      (∀ g : G, Subgroup.zpowers g ≠ ⊤) ∧ (⋃ g : G, (Subgroup.zpowers g : Set G)) = univ) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H ≠ ⊤ → K ≠ ⊤ →
      (H : Set G) ∪ (K : Set G) ≠ univ) ∧
    (∀ (G : Type u) [Group G], ¬ IsCyclic G →
      ∃ A B C : Subgroup G, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
        (A ≠ ⊥ ∧ A ≠ ⊤) ∧ (B ≠ ⊥ ∧ B ≠ ⊤) ∧ (C ≠ ⊥ ∧ C ≠ ⊤)) := by
  refine ⟨⟨by rw [Nat.card_eq_fintype_card]; rfl, by decide⟩, fun G _ => isEmpty_orderIso_N5 G, ?_,
    fun G _ h => ⟨zpowers_ne_top_of_not_isCyclic h,
      eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, Subgroup.mem_zpowers x⟩⟩, ?_,
    fun G _ h => three_subgroups_of_not_isCyclic h⟩
  swap
  · intro G _ H K hH hK hU
    obtain ⟨g, h1, h2⟩ := exists_notMem_of_ne_top H K hH hK
    have : g ∈ (H : Set G) ∪ (K : Set G) := hU ▸ mem_univ g
    exact this.elim h1 h2
  intro h
  have : Nonempty N5 := ⟨N5.o⟩
  obtain ⟨G, _, ⟨e⟩⟩ := h N5
  exact (isEmpty_orderIso_N5 G).false e

end Arche.Lessons.Sol.L2.B4
