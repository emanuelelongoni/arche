import Mathlib

/-!
Witnesses for false claims in the cluster `order`.
-/

namespace Arche.Lessons.Sol.L2.B8

universe u v

open Equiv Subgroup
open scoped Pointwise

/-! ### The normaliser is not monotone -/

abbrev S3 := Perm (Fin 3)

private lemma normalizer_zpowers_swap (g : S3) :
    g ∈ normalizer ((zpowers (swap 0 1 : S3) : Subgroup S3) : Set S3) ↔
      g ∈ zpowers (swap 0 1 : S3) := by
  have hz : ∀ x : S3, x ∈ zpowers (swap 0 1 : S3) ↔ x = 1 ∨ x = swap 0 1 := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : (swap 0 1 : S3) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; simp only [zpow_mul, h2, one_zpow]
      · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  rw [mem_normalizer_iff]
  simp only [hz]
  constructor
  · intro h
    have h1 := (h (swap 0 1)).1 (Or.inr rfl)
    have : ∀ g : S3, (g * swap 0 1 * g⁻¹ = 1 ∨ g * swap 0 1 * g⁻¹ = swap 0 1) →
        g = 1 ∨ g = swap 0 1 := by decide
    exact this g h1
  · rintro (rfl | rfl) n
    · simp
    · have : ∀ n : S3, (n = 1 ∨ n = swap 0 1) ↔
          (swap 0 1 * n * (swap 0 1)⁻¹ = 1 ∨ swap 0 1 * n * (swap 0 1)⁻¹ = swap 0 1) := by
        decide
      exact this n

/-- grp.order.false-normaliser-is-monotone.witness -/
theorem normaliser_not_monotone :
    (⊥ : Subgroup S3) ≤ zpowers (swap 0 1) ∧
    normalizer ((⊥ : Subgroup S3) : Set S3) = ⊤ ∧
    normalizer ((zpowers (swap 0 1 : S3) : Subgroup S3) : Set S3) = zpowers (swap 0 1) ∧
    zpowers (swap 0 1 : S3) ≤ ⊤ ∧
    normalizer ((⊤ : Subgroup S3) : Set S3) = ⊤ ∧
    ¬ Monotone (fun H : Subgroup S3 => normalizer (H : Set S3)) ∧
    ¬ Antitone (fun H : Subgroup S3 => normalizer (H : Set S3)) := by
  have hbot : normalizer ((⊥ : Subgroup S3) : Set S3) = ⊤ := normalizer_eq_top _
  have htop : normalizer ((⊤ : Subgroup S3) : Set S3) = ⊤ := normalizer_eq_top _
  have hmid : normalizer ((zpowers (swap 0 1 : S3) : Subgroup S3) : Set S3) = zpowers (swap 0 1) :=
    SetLike.ext normalizer_zpowers_swap
  have hne : ¬ (⊤ : Subgroup S3) ≤ zpowers (swap 0 1) := by
    intro h
    have h1 := (normalizer_zpowers_swap (swap 1 2)).2 (h (mem_top _))
    rw [hmid] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 : (swap 0 1 : S3) ^ (2 : ℤ) = 1 := by decide
    have h3 : (swap 1 2 : S3) ≠ 1 := by decide
    have h4 : (swap 1 2 : S3) ≠ swap 0 1 := by decide
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · apply h3; rw [← hk]; simp only [zpow_mul, h2, one_zpow]
    · apply h4; rw [← hk]; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  refine ⟨bot_le, hbot, hmid, le_top, htop, ?_, ?_⟩
  · intro h
    have := h (bot_le : (⊥ : Subgroup S3) ≤ zpowers (swap 0 1))
    simp only [hbot, hmid] at this
    exact hne this
  · intro h
    have := h (le_top : zpowers (swap 0 1 : S3) ≤ ⊤)
    simp only [htop, hmid] at this
    exact hne this

/-! ### Exactly one maximal subgroup, not cyclic -/

abbrev Q2 := ℚ × ZMod 2

def Qzero : AddSubgroup Q2 := AddSubgroup.prod ⊤ ⊥

private lemma mem_Qzero (x : Q2) : x ∈ Qzero ↔ x.2 = 0 := by
  simp [Qzero, AddSubgroup.mem_prod]

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma eq_top_of_Qzero_le (L : AddSubgroup Q2) (h : Qzero ≤ L) (x : Q2) (hx : x ∈ L)
    (hx2 : x.2 ≠ 0) : L = ⊤ := by
  have hx1 : x.2 = 1 := (zmod2_cases x.2).resolve_left hx2
  have h01 : ((0, 1) : Q2) ∈ L := by
    have h0 : ((x.1, 0) : Q2) ∈ L := h ((mem_Qzero _).2 rfl)
    have := L.sub_mem hx h0
    have e : x - (x.1, 0) = ((0, 1) : Q2) := by
      ext <;> simp [hx1]
    rwa [e] at this
  rw [eq_top_iff]
  rintro ⟨q, c⟩ -
  have h0 : ((q, 0) : Q2) ∈ L := h ((mem_Qzero _).2 rfl)
  rcases zmod2_cases c with rfl | rfl
  · exact h0
  · have := L.add_mem h0 h01
    simpa using this

private lemma Qzero_coatom : IsCoatom Qzero := by
  constructor
  · intro h
    have : ((0, 1) : Q2) ∈ Qzero := h ▸ AddSubgroup.mem_top _
    rw [mem_Qzero] at this
    exact one_ne_zero this
  · intro L hL
    obtain ⟨x, hx, hxn⟩ := (lt_iff_le_and_exists_mem_notMem.1 hL).2
    exact eq_top_of_Qzero_le L hL.le x hx (fun h => hxn ((mem_Qzero _).2 h))

private lemma coatom_eq_Qzero (M : AddSubgroup Q2) (hM : IsCoatom M) : M = Qzero := by
  have hs : IsSimpleAddGroup (Q2 ⧸ M) := by
    have : IsSimpleOrder (AddSubgroup (Q2 ⧸ M)) := by
      have h1 : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.2 hM
      exact (QuotientAddGroup.comapMk'OrderIso M).isSimpleOrder
    have : Nontrivial (Q2 ⧸ M) := by
      rw [QuotientAddGroup.nontrivial_iff]; exact hM.1
    exact ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
  have hp : (Nat.card (Q2 ⧸ M)).Prime :=
    AddCommGroup.is_simple_iff_prime_card.1 hs
  set p := Nat.card (Q2 ⧸ M) with hpdef
  have hpm : ∀ y : Q2, p • y ∈ M := by
    intro y
    have h : p • (QuotientAddGroup.mk y : Q2 ⧸ M) = 0 := card_nsmul_eq_zero'
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact h
    exfalso
    apply hM.1
    rw [eq_top_iff]
    rintro ⟨q, c⟩ -
    have e : p • ((q / p, c) : Q2) = (q, c) := by
      have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have hpz : (p : ZMod 2) = 1 := by
        obtain ⟨k, hk⟩ := h
        rw [hk]; push_cast
        have : (2 : ZMod 2) = 0 := by decide
        rw [this, zero_mul, zero_add]
      ext
      · simp [nsmul_eq_mul, mul_div_cancel₀ _ hpne]
      · simp [nsmul_eq_mul, hpz]
    rw [← e]; exact hpm _
  have hle : Qzero ≤ M := by
    rintro ⟨q, c⟩ hx
    have hc : c = 0 := (mem_Qzero _).1 hx
    have e : p • ((q / 2, 0) : Q2) = (q, c) := by
      rw [hp2, hc]
      ext
      · show (2 : ℕ) • (q / 2) = q
        rw [nsmul_eq_mul]; push_cast; ring
      · simp
    rw [← e]; exact hpm _
  rcases hle.lt_or_eq with h | h
  · exact absurd (Qzero_coatom.2 M h) hM.1
  · exact h.symm

/-- grp.order.false-one-maximal-subgroup-infinite.witness -/
theorem one_maximal_subgroup_infinite :
    (∀ M : AddSubgroup Q2, IsCoatom M ↔ M = Qzero) ∧
    Infinite Q2 ∧ addOrderOf ((0, 1) : Q2) = 2 ∧
    ¬ IsAddCyclic Q2 ∧
    -- the same in multiplicative notation: the false claim fails
    ((∃! M : Subgroup (Multiplicative Q2), IsCoatom M) ∧
      ¬ (IsCyclic (Multiplicative Q2) ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card (Multiplicative Q2) = p ^ k)) ∧
    -- where the argument fails
    (∀ x : Q2, x = (0, 1) ∨ x = (1, 1) → AddSubgroup.zmultiples x ≠ ⊤ ∧
      ∀ M : AddSubgroup Q2, IsCoatom M → ¬ AddSubgroup.zmultiples x ≤ M) ∧
    -- no greatest proper subgroup, and the lattice is not a chain
    (AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) ≠ ⊤ ∧
      ¬ AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) ≤ Qzero ∧
      (¬ ∃ N : AddSubgroup Q2, N ≠ ⊤ ∧ ∀ L : AddSubgroup Q2, L ≠ ⊤ → L ≤ N) ∧
      ¬ ∀ A B : AddSubgroup Q2, A ≤ B ∨ B ≤ A) := by
  have huniq : ∀ M : AddSubgroup Q2, IsCoatom M ↔ M = Qzero :=
    fun M => ⟨coatom_eq_Qzero M, fun h => h ▸ Qzero_coatom⟩
  have hord : addOrderOf ((0, 1) : Q2) = 2 := by
    apply addOrderOf_eq_prime
    · ext
      · simp
      · show (2 : ℕ) • (1 : ZMod 2) = 0
        decide
    · intro h
      exact one_ne_zero (congrArg Prod.snd h)
  have hcyc : ¬ IsAddCyclic Q2 := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ((g.1 / 2, 0) : Q2))
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ((1, 0) : Q2))
    have hk1 : (k : ℚ) * g.1 = g.1 / 2 := by
      have := congrArg Prod.fst hk
      simpa using this
    have hm1 : (m : ℚ) * g.1 = 1 := by
      have := congrArg Prod.fst hm
      simpa using this
    have hg1 : g.1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hm1; exact zero_ne_one hm1
    have h2 : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      have : (2 * (k : ℚ)) * g.1 = 1 * g.1 := by
        rw [mul_assoc, hk1]; ring
      have := mul_right_cancel₀ hg1 this
      push_cast; exact this
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega
  have hinf : Infinite Q2 := inferInstance
  have hB : AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) ≠ ⊤ := by
    intro h
    have : ((1, 0) : Q2) ∈ AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) :=
      h ▸ AddSubgroup.mem_top _
    simp [AddSubgroup.mem_prod] at this
  have h01B : ((0, 1) : Q2) ∈ AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) := by
    simp [AddSubgroup.mem_prod]
  have h01 : ((0, 1) : Q2) ∉ Qzero := by
    rw [mem_Qzero]; exact one_ne_zero
  have hcop : ∀ M : Subgroup (Multiplicative Q2),
      IsCoatom M ↔ M = AddSubgroup.toSubgroup Qzero := by
    intro M
    obtain ⟨N, rfl⟩ := (AddSubgroup.toSubgroup (A := Q2)).surjective M
    rw [OrderIso.isCoatom_iff, huniq]
    exact (AddSubgroup.toSubgroup (A := Q2)).injective.eq_iff.symm
  refine ⟨huniq, hinf, hord, hcyc, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨_, (hcop _).2 rfl, fun y hy => (hcop y).1 hy⟩
  · rintro ⟨h, -⟩
    exact hcyc (isCyclic_multiplicative_iff.1 h)
  · intro x hx
    have hx2 : x.2 = 1 := by rcases hx with rfl | rfl <;> rfl
    have hxn : x ∉ Qzero := by
      rw [mem_Qzero, hx2]; exact one_ne_zero
    refine ⟨?_, ?_⟩
    · intro h
      exact hcyc ⟨⟨x, fun y => by
        have : y ∈ AddSubgroup.zmultiples x := h ▸ AddSubgroup.mem_top _
        exact this⟩⟩
    · intro M hM hle
      rw [(huniq M).1 hM] at hle
      exact hxn (hle (AddSubgroup.mem_zmultiples x))
  · refine ⟨hB, fun h => h01 (h h01B), ?_, ?_⟩
    · rintro ⟨N, hN, hall⟩
      have h1 : Qzero ≤ N := hall _ Qzero_coatom.1
      have h2 : ((0, 1) : Q2) ∈ N := hall _ hB h01B
      exact hN (eq_top_of_Qzero_le N h1 _ h2 one_ne_zero)
    · intro h
      rcases h (AddSubgroup.prod ⊥ ⊤) Qzero with h' | h'
      · exact h01 (h' h01B)
      · have : ((1, 0) : Q2) ∈ AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) :=
          h' ((mem_Qzero _).2 rfl)
        simp [AddSubgroup.mem_prod] at this

/-! ### Compatibility on one side -/

/-- grp.order.false-one-sided-compatibility.witness -/
theorem one_sided_compatibility :
    let H : Subgroup S3 := zpowers (swap 0 1)
    let r : S3 → S3 → Prop := fun x y => x⁻¹ * y ∈ H
    Equivalence r ∧ (∀ z x y, r x y → r (z * x) (z * y)) ∧
    (H : Set S3) = {1, swap 0 1} ∧
    r (swap 0 2) (swap 0 1 * swap 1 2) ∧
    swap 0 2 * swap 0 2 = (1 : S3) ∧ (swap 0 1 * swap 1 2) * swap 0 2 = (swap 1 2 : S3) ∧
    ¬ r (swap 0 2 * swap 0 2) ((swap 0 1 * swap 1 2) * swap 0 2) ∧
    ¬ (∀ z x y, r x y → r (x * z) (y * z)) := by
  intro H r
  have hz : ∀ x : S3, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : (swap 0 1 : S3) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; simp only [zpow_mul, h2, one_zpow]
      · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have h1 : r (swap 0 2) (swap 0 1 * swap 1 2) := by
    show _ ∈ H
    rw [hz]; decide
  have h2 : swap 0 2 * swap 0 2 = (1 : S3) := by decide
  have h3 : (swap 0 1 * swap 1 2) * swap 0 2 = (swap 1 2 : S3) := by decide
  have h4 : ¬ r (swap 0 2 * swap 0 2) ((swap 0 1 * swap 1 2) * swap 0 2) := by
    show _ ∉ H
    rw [hz]; decide
  refine ⟨⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩, ?_, ?_, h1, h2, h3, h4,
    fun h => h4 (h _ _ _ h1)⟩
  · show x⁻¹ * x ∈ H
    rw [inv_mul_cancel]; exact one_mem _
  · have := H.inv_mem h
    rwa [mul_inv_rev, inv_inv] at this
  · have := H.mul_mem h h'
    show x⁻¹ * z ∈ H
    rwa [mul_assoc, mul_inv_cancel_left] at this
  · intro z x y h
    show (z * x)⁻¹ * (z * y) ∈ H
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact h
  · ext x
    rw [SetLike.mem_coe, hz]
    simp

/-! ### One stage is not enough -/

def stage {G : Type*} [Group G] (A : Set G) : Set G := A ∪ A⁻¹ ∪ A * A

abbrev C3 := Multiplicative (ZMod 3)

private lemma not_subgroup_of_card_four (S : Set S3) (hS : Nat.card S = 4) (K : Subgroup S3) :
    (K : Set S3) ≠ S := by
  intro h
  have h1 := Subgroup.card_subgroup_dvd_card K
  have h2 : Nat.card K = 4 := by rw [← hS, ← h]; rfl
  have h3 : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h2, h3] at h1
  omega

/-- grp.order.false-one-stage-is-enough.witness -/
theorem one_stage_is_not_enough :
    -- not idempotent in C_3, so not a closure operator
    (let g : C3 := Multiplicative.ofAdd 1;
      (∀ x : C3, x ∈ zpowers g) ∧
      stage ({g} : Set C3) = {g, g ^ 2} ∧ stage (stage ({g} : Set C3)) = Set.univ ∧
      ({g, g ^ 2, 1} : Set C3) = Set.univ ∧
      (¬ ∃ c : ClosureOperator (Set C3), ∀ A, c A = stage A)) ∧
    -- the product HK
    (let H : Subgroup S3 := zpowers (swap 0 1);
     let K : Subgroup S3 := zpowers (swap 0 2);
      (H : Set S3) * (K : Set S3) = {1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} ∧
      Nat.card ((H : Set S3) * (K : Set S3) : Set S3) = 4 ∧
      (∀ L : Subgroup S3, (L : Set S3) ≠ (H : Set S3) * (K : Set S3)) ∧
      ((H ⊔ K : Subgroup S3) : Set S3) ≠ (H : Set S3) * (K : Set S3)) ∧
    -- the union of the conjugates
    (let H : Subgroup S3 := zpowers (swap 0 1);
     let U : Set S3 := ⋃ g : S3, (fun h => g * h * g⁻¹) '' (H : Set S3);
      U = {1, swap 0 1, swap 0 2, swap 1 2} ∧ Nat.card U = 4 ∧
      (∀ L : Subgroup S3, (L : Set S3) ≠ U) ∧
      (normalClosure (H : Set S3) : Set S3) ≠ U) := by
  have hzp : ∀ s : S3, s * s = 1 → (zpowers s : Set S3) = {1, s} := by
    intro s hs
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : s ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, hs]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; simp only [zpow_mul, h2, one_zpow]
      · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have card4 : ∀ a b c d : S3, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Nat.card ({a, b, c, d} : Set S3) = 4 := by
    intro a b c d h1 h2 h3 h4 h5 h6
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [h1, h2, h3]),
      Set.ncard_insert_of_notMem (by simp [h4, h5]), Set.ncard_pair h6]
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have e1 : stage ({g} : Set C3) = {g, g ^ 2} := by
      unfold stage
      rw [Set.inv_singleton, Set.singleton_mul_singleton]
      have hi : g⁻¹ = g ^ 2 := by decide
      rw [hi, ← pow_two]
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have e3 : ({g, g ^ 2, 1} : Set C3) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      have : ∀ x : C3, x = g ∨ x = g ^ 2 ∨ x = 1 := by decide
      exact this x
    have e2 : stage (stage ({g} : Set C3)) = Set.univ := by
      rw [e1]
      apply Set.eq_univ_of_forall
      intro x
      have : ∀ x : C3, x = g ∨ x = g ^ 2 ∨ x = 1 := by decide
      rcases this x with h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inr ⟨g, Or.inl rfl, g ^ 2, Or.inr rfl, ?_⟩
        rw [h]; decide
    refine ⟨?_, e1, e2, e3, ?_⟩
    · intro x
      have : ∀ x : C3, x = g ∨ x = g ^ 2 ∨ x = 1 := by decide
      rcases this x with rfl | rfl | rfl
      · exact mem_zpowers _
      · exact pow_mem (mem_zpowers _) _
      · exact one_mem _
    · rintro ⟨c, hc⟩
      have h := c.idempotent ({g} : Set C3)
      rw [hc, hc, e2, e1] at h
      have h1 : (1 : C3) ∈ ({g, g ^ 2} : Set C3) := h ▸ Set.mem_univ _
      have h2 : (1 : C3) ≠ g := by decide
      have h3 : (1 : C3) ≠ g ^ 2 := by decide
      rcases h1 with h1 | h1
      · exact h2 h1
      · exact h3 h1
  · intro H K
    have e : (H : Set S3) * (K : Set S3) = {1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} := by
      rw [show (H : Set S3) = {1, swap 0 1} from hzp _ (by decide),
        show (K : Set S3) = {1, swap 0 2} from hzp _ (by decide)]
      ext x
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one]
      constructor
      · rintro ((h | h) | (h | h)) <;> subst h <;> simp
      · rintro (h | h | h | h) <;> subst h <;> simp
    have c : Nat.card ((H : Set S3) * (K : Set S3) : Set S3) = 4 := by
      rw [e]
      exact card4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨e, c, not_subgroup_of_card_four _ c, not_subgroup_of_card_four _ c _⟩
  · intro H U
    have e : U = {1, swap 0 1, swap 0 2, swap 1 2} := by
      have hH : (H : Set S3) = {1, swap 0 1} := hzp _ (by decide)
      ext x
      simp only [U, hH, Set.mem_iUnion, Set.image_insert_eq, Set.image_singleton, mul_one,
        mul_inv_cancel, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x
      decide
    have c : Nat.card U = 4 := by
      rw [e]
      exact card4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨e, c, not_subgroup_of_card_four _ c, not_subgroup_of_card_four _ c _⟩

/-! ### The order of a coset -/

/-- grp.order.false-order-of-a-coset.witness -/
theorem order_of_a_coset :
    -- G = H = C_2
    (let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1;
      orderOf (1 : Multiplicative (ZMod 2)) = 1 ∧ orderOf g = 2 ∧
      ¬ ∃ f : Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 2))) → ℕ,
        ∀ x : Multiplicative (ZMod 2), f x = orderOf x) ∧
    -- a proper coset in Z/4
    (let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2;
     let H := zpowers a;
      (H : Set (Multiplicative (ZMod 4))) = {1, a} ∧ H ≠ ⊤ ∧ orderOf (1 : Multiplicative (ZMod 4)) = 1 ∧
      orderOf a = 2 ∧
      ¬ ∃ f : Multiplicative (ZMod 4) ⧸ H → ℕ, ∀ x : Multiplicative (ZMod 4), f x = orderOf x) ∧
    -- for normal H, the least k with g^k in H is the order in the quotient
    (∀ (G : Type u) [Group G] (H : Subgroup G) [H.Normal] (g : G),
      (∀ k : ℕ, (g : G ⧸ H) ^ k = 1 ↔ g ^ k ∈ H) ∧
      (0 < orderOf (g : G ⧸ H) → IsLeast {k : ℕ | 0 < k ∧ g ^ k ∈ H} (orderOf (g : G ⧸ H)))) ∧
    -- H not normal in S_3
    (let H : Subgroup S3 := zpowers (swap 0 1);
     let s : S3 := swap 0 2;
     let c : S3 := swap 0 1 * swap 1 2;
      ¬ H.Normal ∧ s • (H : Set S3) = {s, c} ∧ (s : S3 ⧸ H) = (c : S3 ⧸ H) ∧
      IsLeast {k : ℕ | 0 < k ∧ s ^ k ∈ H} 2 ∧ IsLeast {k : ℕ | 0 < k ∧ c ^ k ∈ H} 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    have h2 : orderOf g = 2 := orderOf_eq_prime (by decide) (by decide)
    refine ⟨orderOf_one, h2, ?_⟩
    rintro ⟨f, hf⟩
    have e : ((1 : Multiplicative (ZMod 2)) :
        Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 2)))) = g :=
      QuotientGroup.eq.2 (mem_top _)
    have := hf 1
    rw [e, hf g, h2, orderOf_one] at this
    omega
  · intro a H
    have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
    have hset : (H : Set (Multiplicative (ZMod 4))) = {1, a} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : a ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left; simp only [zpow_mul, h2, one_zpow]
        · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    refine ⟨hset, ?_, orderOf_one, ha, ?_⟩
    · intro h
      have : (Multiplicative.ofAdd (1 : ZMod 4)) ∈ (H : Set (Multiplicative (ZMod 4))) := by
        rw [h]; exact mem_top _
      rw [hset] at this
      revert this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · rintro ⟨f, hf⟩
      have e : ((1 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ H) = a :=
        QuotientGroup.eq.2 (by rw [inv_one, one_mul]; exact mem_zpowers _)
      have := hf 1
      rw [e, hf a, ha, orderOf_one] at this
      omega
  · intro G _ H _ g
    have h : ∀ k : ℕ, (g : G ⧸ H) ^ k = 1 ↔ g ^ k ∈ H := by
      intro k
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨h, fun hpos => ⟨⟨hpos, (h _).1 (pow_orderOf_eq_one _)⟩, ?_⟩⟩
    rintro k ⟨hk, hm⟩
    exact orderOf_le_of_pow_eq_one hk ((h k).2 hm)
  · intro H s c
    have hz : ∀ x : S3, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := by
      intro x
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : (swap 0 1 : S3) ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left; simp only [zpow_mul, h2, one_zpow]
        · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hn
      have := hn.conj_mem (swap 0 1) (mem_zpowers _) (swap 0 2)
      rw [hz] at this
      revert this; decide
    · have hH : (H : Set S3) = {1, swap 0 1} := by
        ext x; rw [SetLike.mem_coe, hz]; simp
      rw [hH, Set.smul_set_insert, Set.smul_set_singleton]
      have e : s • swap 0 1 = c := by decide
      rw [e, smul_eq_mul, mul_one]
    · apply QuotientGroup.eq.2
      rw [hz]; decide
    · refine ⟨⟨by omega, by rw [hz]; decide⟩, ?_⟩
      rintro k ⟨hk, hm⟩
      by_contra hlt
      have : k = 1 := by omega
      subst this
      rw [hz] at hm
      revert hm; decide
    · refine ⟨⟨by omega, by rw [hz]; decide⟩, ?_⟩
      rintro k ⟨hk, hm⟩
      by_contra hlt
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;>
      · rw [hz] at hm
        revert hm; decide

/-! ### The pentagon as a subposet of D(12) -/

def D12 := {n : Fin 13 // n.val ∣ 12}

instance : DecidableEq D12 := inferInstanceAs (DecidableEq {n : Fin 13 // n.val ∣ 12})
instance : Fintype D12 := inferInstanceAs (Fintype {n : Fin 13 // n.val ∣ 12})

private def d (n : Fin 13) (h : n.val ∣ 12 := by decide) : D12 := ⟨n, h⟩

private lemma lcm12 (a b : D12) : Nat.lcm a.1.val b.1.val ∣ 12 := Nat.lcm_dvd a.2 b.2

private lemma gcd12 (a b : D12) : Nat.gcd a.1.val b.1.val ∣ 12 :=
  (Nat.gcd_dvd_left _ _).trans a.2

instance : Lattice D12 where
  le a b := a.1.val ∣ b.1.val
  le_refl a := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm a b h h' := Subtype.ext (Fin.ext (Nat.dvd_antisymm h h'))
  sup a b := ⟨⟨Nat.lcm a.1.val b.1.val, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (lcm12 a b))⟩,
    lcm12 a b⟩
  inf a b := ⟨⟨Nat.gcd a.1.val b.1.val, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (gcd12 a b))⟩,
    gcd12 a b⟩
  le_sup_left a b := Nat.dvd_lcm_left _ _
  le_sup_right a b := Nat.dvd_lcm_right _ _
  sup_le _ _ _ h h' := Nat.lcm_dvd h h'
  inf_le_left a b := Nat.gcd_dvd_left _ _
  inf_le_right a b := Nat.gcd_dvd_right _ _
  le_inf _ _ _ h h' := Nat.dvd_gcd h h'

instance : DecidableRel (α := D12) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (a.1.val ∣ b.1.val))

/-- The order of the five elements `1, 2, 4, 3, 12`, as that of the pentagon `N_5`. -/
def N5le (i j : Fin 5) : Prop := i = j ∨ i = 0 ∨ j = 4 ∨ (i = 1 ∧ j = 2)

instance : DecidableRel N5le := fun i j => by unfold N5le; infer_instance

private def five : Fin 5 → D12 := ![d 1, d 2, d 4, d 3, d 12]

/-- A lattice of at most five elements containing five elements ordered like `N_5` is not modular. -/
private lemma not_modular_of_card_le (L : Type*) [Lattice L] [Fintype L] (hL : Fintype.card L ≤ 5)
    (f : Fin 5 → L) (hf : ∀ i j, f i ≤ f j ↔ N5le i j) : ¬ IsModularLattice L := by
  intro hm
  have hinj : Function.Injective f := by
    intro i j h
    have h1 : N5le i j := (hf i j).1 h.le
    have h2 : N5le j i := (hf j i).1 h.ge
    have : ∀ i j : Fin 5, N5le i j → N5le j i → i = j := by decide
    exact this i j h1 h2
  have hsurj : Function.Surjective f := by
    have h5 : Fintype.card L = Fintype.card (Fin 5) := by
      have := Fintype.card_le_of_injective f hinj
      simp at this ⊢; omega
    exact ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, h5.symm⟩).2
  have h12 : f 1 ≤ f 2 := (hf 1 2).2 (by decide)
  have htop : f 1 ⊔ f 3 = f 4 := by
    obtain ⟨k, hk⟩ := hsurj (f 1 ⊔ f 3)
    have a : N5le 1 k := (hf 1 k).1 (hk ▸ le_sup_left)
    have b : N5le 3 k := (hf 3 k).1 (hk ▸ le_sup_right)
    have : ∀ k : Fin 5, N5le 1 k → N5le 3 k → k = 4 := by decide
    rw [← hk, this k a b]
  have hbot : f 3 ⊓ f 2 = f 0 := by
    obtain ⟨k, hk⟩ := hsurj (f 3 ⊓ f 2)
    have a : N5le k 3 := (hf k 3).1 (hk ▸ inf_le_left)
    have b : N5le k 2 := (hf k 2).1 (hk ▸ inf_le_right)
    have : ∀ k : Fin 5, N5le k 3 → N5le k 2 → k = 0 := by decide
    rw [← hk, this k a b]
  have h := sup_inf_assoc_of_le (f 3) h12
  rw [htop, hbot] at h
  have e1 : f 4 ⊓ f 2 = f 2 := inf_eq_right.2 ((hf 2 4).2 (by decide))
  have e2 : f 1 ⊔ f 0 = f 1 := sup_eq_left.2 ((hf 0 1).2 (by decide))
  rw [e1, e2] at h
  have := hinj h
  exact absurd this (by decide)

/-- grp.order.false-pentagon-as-subposet.witness -/
theorem pentagon_as_subposet :
    (∀ x y z : D12, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ∧ IsModularLattice D12 ∧
    (∃ f : Fin 5 → D12, (∀ i, (f i).1.val = (![1, 2, 4, 3, 12] : Fin 5 → ℕ) i) ∧
      (∀ i j, f i ≤ f j ↔ N5le i j) ∧
      f 1 ⊔ f 3 ∉ Set.range f ∧ (f 1 ⊔ f 3).1.val = 6 ∧
      -- in the induced order the five elements form a lattice, where the join of 2 and 3 is 12
      (∀ i j : Fin 5, (∃ k, N5le i k ∧ N5le j k ∧ ∀ l, N5le i l → N5le j l → N5le k l) ∧
        (∃ k, N5le k i ∧ N5le k j ∧ ∀ l, N5le l i → N5le l j → N5le l k)) ∧
      (N5le 1 4 ∧ N5le 3 4 ∧ ∀ l, N5le 1 l → N5le 3 l → N5le 4 l)) ∧
    Fintype.card D12 = 6 ∧
    (∀ (L : Type v) [Lattice L] [Fintype L], Fintype.card L ≤ 5 →
      ∀ f : Fin 5 → L, (∀ i j, f i ≤ f j ↔ N5le i j) → ¬ IsModularLattice L) := by
  have hd : ∀ x y z : D12, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by decide
  refine ⟨hd, ?_, ⟨five, by decide, by decide, ?_, by decide, by decide, by decide⟩, by decide,
    fun L _ _ h f hf => not_modular_of_card_le L h f hf⟩
  · let _ : DistribLattice D12 := DistribLattice.ofInfSupLe (fun x y z => (hd x y z).le)
    infer_instance
  · rintro ⟨i, hi⟩
    have : ∀ i, five i ≠ five 1 ⊔ five 3 := by decide
    exact this i hi

/-! ### Permuting subgroups need not normalise one another -/

abbrev S4 := Perm (Fin 4)

private def a4 : S4 := finRotate 4
private def b4 : S4 := swap 0 2
private def t4 : S4 := swap 0 1 * swap 1 2

private def E : Finset S4 :=
  (Finset.univ : Finset (Fin 4 × Fin 2)).image fun p => a4 ^ p.1.val * b4 ^ p.2.val

private def F : Finset S4 := {1, t4, t4 * t4}

private def HE : Subgroup S4 where
  carrier := E
  one_mem' := by
    show (1 : S4) ∈ E
    decide
  mul_mem' := by
    intro x y hx hy
    have : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E := by decide +kernel
    exact this x hx y hy
  inv_mem' := by
    intro x hx
    have : ∀ x ∈ E, x⁻¹ ∈ E := by decide +kernel
    exact this x hx

private lemma closure_eq_HE : closure {a4, b4} = HE := by
  apply le_antisymm
  · rw [closure_le]
    rintro x (rfl | rfl)
    · show a4 ∈ E
      decide
    · show b4 ∈ E
      decide
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (show x ∈ E from hx)
    exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
      (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

private lemma zpowers_t4 : (zpowers t4 : Set S4) = F := by
  have h3 : t4 ^ (3 : ℤ) = 1 := by decide
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    have e : t4 ^ k = t4 ^ (k % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    show t4 ^ k ∈ F
    rw [e]
    rcases this with h | h | h <;> rw [h] <;> decide
  · intro hx
    have hx' : x = 1 ∨ x = t4 ∨ x = t4 * t4 := by simpa [F] using hx
    rcases hx' with rfl | rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
    · exact mul_mem (mem_zpowers _) (mem_zpowers _)

private lemma mul_eq_univ_of_card {G : Type*} [Group G] [Finite G] (A B : Subgroup G)
    (hc : Nat.card A * Nat.card B = Nat.card G) (hi : A ⊓ B = ⊥) :
    (A : Set G) * (B : Set G) = Set.univ := by
  let f : A × B → G := fun p => p.1 * p.2
  have inj : Function.Injective f :=
    Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hi)
  have bij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, by rw [Nat.card_prod, hc]⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨⟨a, b⟩, e⟩ := bij.2 x
  exact ⟨a, a.2, b, b.2, e⟩

/-- grp.order.false-permuting-subgroups-normalise.witness -/
theorem permuting_subgroups_need_not_normalise :
    let H : Subgroup S4 := closure {a4, b4}
    let K : Subgroup S4 := zpowers t4
    Nat.card H = 8 ∧ Nat.card K = 3 ∧ H ⊓ K = ⊥ ∧
    (H : Set S4) * (K : Set S4) = Set.univ ∧ (K : Set S4) * (H : Set S4) = Set.univ ∧
    (H : Set S4) * (K : Set S4) = (K : Set S4) * (H : Set S4) ∧
    ⇑(t4 * a4 * t4⁻¹) = ![3, 2, 0, 1] ∧ ⇑(a4 * t4 * a4⁻¹) = ![0, 2, 3, 1] ∧
    t4 * a4 * t4⁻¹ ∉ H ∧ (∀ x ∈ H, orderOf x = 4 → x = a4 ∨ x = a4⁻¹) ∧
    a4 * t4 * a4⁻¹ ∉ K ∧
    ¬ (K ≤ normalizer (H : Set S4)) ∧ ¬ (H ≤ normalizer (K : Set S4)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (A B : Subgroup G),
      Nat.card A * Nat.card B = Nat.card G → A ⊓ B = ⊥ →
      (A : Set G) * (B : Set G) = Set.univ ∧ (B : Set G) * (A : Set G) = Set.univ) := by
  intro H K
  have hH : H = HE := closure_eq_HE
  have hmH : ∀ x, x ∈ H ↔ x ∈ E := fun x => by rw [hH]; rfl
  have hmK : ∀ x, x ∈ K ↔ x ∈ F := fun x => by
    show x ∈ (zpowers t4 : Set S4) ↔ _
    rw [zpowers_t4]; rfl
  have cH : Nat.card H = 8 := by
    have e : Nat.card H = Nat.card E := Nat.card_congr (Equiv.subtypeEquivRight hmH)
    rw [e, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have cK : Nat.card K = 3 := by
    have e : Nat.card K = Nat.card F := Nat.card_congr (Equiv.subtypeEquivRight hmK)
    rw [e, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have hinf : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inf.1 hx
    have : ∀ x ∈ E, x ∈ F → x = 1 := by decide
    exact mem_bot.2 (this x ((hmH x).1 h1) ((hmK x).1 h2))
  have hHK : (H : Set S4) * (K : Set S4) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have : ∀ x : S4, ∃ h ∈ E, ∃ k ∈ F, h * k = x := by decide +kernel
    obtain ⟨h, hh, k, hk, e⟩ := this x
    exact ⟨h, (hmH h).2 hh, k, (hmK k).2 hk, e⟩
  have hKH : (K : Set S4) * (H : Set S4) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have : ∀ x : S4, ∃ k ∈ F, ∃ h ∈ E, k * h = x := by decide +kernel
    obtain ⟨k, hk, h, hh, e⟩ := this x
    exact ⟨k, (hmK k).2 hk, h, (hmH h).2 hh, e⟩
  have h1 : t4 * a4 * t4⁻¹ ∉ H := by
    rw [hmH]; decide
  have h2 : a4 * t4 * a4⁻¹ ∉ K := by
    rw [hmK]; decide
  have h3 : ∀ x ∈ H, orderOf x = 4 → x = a4 ∨ x = a4⁻¹ := by
    intro x hx ho
    have hx2 : x ^ 2 ≠ 1 := by
      intro h
      have := orderOf_le_of_pow_eq_one (by omega : 0 < 2) h
      omega
    have : ∀ x ∈ E, x ^ 2 ≠ 1 → x = a4 ∨ x = a4⁻¹ := by decide
    exact this x ((hmH x).1 hx) hx2
  refine ⟨cH, cK, hinf, hHK, hKH, hHK.trans hKH.symm, by decide, by decide, h1, h3, h2, ?_, ?_, ?_⟩
  · intro h
    have ht := mem_normalizer_iff.1 (h (show t4 ∈ K from mem_zpowers _)) a4
    exact h1 (ht.1 (subset_closure (Set.mem_insert _ _)))
  · intro h
    have ha := mem_normalizer_iff.1 (h (show a4 ∈ H from subset_closure (Set.mem_insert _ _))) t4
    exact h2 (ha.1 (mem_zpowers _))
  · intro G _ _ A B hc hi
    exact ⟨mul_eq_univ_of_card A B hc hi,
      mul_eq_univ_of_card B A (by rw [mul_comm, hc]) (by rw [inf_comm, hi])⟩

/-! ### Subgroups of a product -/

private def closedSets (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  Finset.univ.powerset.filter fun s => (1 : G) ∈ s ∧ ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s

private lemma card_subgroup_eq (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup G) = (closedSets G).card := by
  classical
  have e : Subgroup G ≃ {s : Finset G // s ∈ closedSets G} :=
    { toFun := fun H => ⟨(H : Set G).toFinset, by
        simp only [closedSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and, Set.mem_toFinset, SetLike.mem_coe]
        exact ⟨H.one_mem, fun _ hx _ hy => H.mul_mem hx hy⟩⟩
      invFun := fun s =>
        have hs := (Finset.mem_filter.1 s.2).2
        { carrier := s.1
          one_mem' := hs.1
          mul_mem' := fun hx hy => hs.2 _ hx _ hy
          inv_mem' := fun {x} hx => by
            have hp : ∀ n : ℕ, x ^ n ∈ s.1 := by
              intro n
              induction n with
              | zero => rw [pow_zero]; exact hs.1
              | succ n ih => rw [pow_succ]; exact hs.2 _ ih _ hx
            have h1 : x ^ (orderOf x - 1) = x⁻¹ := by
              apply eq_inv_of_mul_eq_one_left
              rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
            exact h1 ▸ hp _ }
      left_inv := fun H => by ext x; simp
      right_inv := fun s => by
        apply Subtype.ext
        ext x; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

abbrev C2 := Multiplicative (ZMod 2)

private lemma prod_injective (G H : Type*) [Group G] [Group H] :
    Function.Injective fun p : Subgroup G × Subgroup H => p.1.prod p.2 := by
  rintro ⟨A, B⟩ ⟨A', B'⟩ h
  have h' : ∀ x y, (x ∈ A ∧ y ∈ B) ↔ (x ∈ A' ∧ y ∈ B') := fun x y => by
    have := SetLike.ext_iff.1 h (x, y)
    simpa only [mem_prod] using this
  have hA : A = A' := by
    ext x
    have := h' x 1
    simpa [one_mem] using this
  have hB : B = B' := by
    ext y
    have := h' 1 y
    simpa [one_mem] using this
  rw [hA, hB]

/-- grp.order.false-product-of-subgroup-lattices.witness -/
theorem product_of_subgroup_lattices :
    -- C_2 × C_2
    (let Δ : Subgroup (C2 × C2) := (MonoidHom.id C2 |>.prod (MonoidHom.id C2)).range;
      Nat.card (Subgroup (C2 × C2)) = 5 ∧ Nat.card (Subgroup C2 × Subgroup C2) = 4 ∧
      [⊥, (⊤ : Subgroup C2).prod ⊥, (⊥ : Subgroup C2).prod ⊤, Δ, ⊤].Nodup ∧
      (∀ A B : Subgroup C2, A.prod B ≠ Δ) ∧
      IsEmpty (Subgroup (C2 × C2) ≃o Subgroup C2 × Subgroup C2)) ∧
    -- S_3 × C_2
    (Nat.card (Subgroup (S3 × C2)) = 16 ∧ Nat.card (Subgroup S3) = 6 ∧ Nat.card (Subgroup C2) = 2 ∧
      Nat.card (Set.range fun p : Subgroup S3 × Subgroup C2 => p.1.prod p.2) = 12) := by
  have c2 : Nat.card (Subgroup C2) = 2 := by
    rw [card_subgroup_eq]; decide +kernel
  have s3 : Nat.card (Subgroup S3) = 6 := by
    rw [card_subgroup_eq]; decide +kernel
  have v4 : Nat.card (Subgroup (C2 × C2)) = 5 := by
    rw [card_subgroup_eq]; decide +kernel
  have big : Nat.card (Subgroup (S3 × C2)) = 16 := by
    rw [card_subgroup_eq]; decide +kernel
  have p4 : Nat.card (Subgroup C2 × Subgroup C2) = 4 := by
    rw [Nat.card_prod, c2]
  refine ⟨?_, big, s3, c2, ?_⟩
  · intro Δ
    have ha : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    set a : C2 := Multiplicative.ofAdd (1 : ZMod 2)
    have hΔ : ∀ x y : C2, (x, y) ∈ Δ ↔ x = y := by
      intro x y
      constructor
      · rintro ⟨z, hz⟩
        simp only [MonoidHom.prod_apply, MonoidHom.id_apply, Prod.mk.injEq] at hz
        rw [← hz.1, ← hz.2]
      · rintro rfl
        exact ⟨x, rfl⟩
    have hne : ∀ A B : Subgroup C2, A.prod B ≠ Δ := by
      intro A B h
      have haa : (a, a) ∈ A.prod B := h ▸ (hΔ a a).2 rfl
      rw [mem_prod] at haa
      have : (a, (1 : C2)) ∈ Δ := h ▸ mem_prod.2 ⟨haa.1, one_mem B⟩
      exact ha ((hΔ _ _).1 this)
    refine ⟨v4, p4, ?_, hne, ⟨fun e => ?_⟩⟩
    · have m : ∀ (x y : C2) (A B : Subgroup (C2 × C2)), (x, y) ∈ A → (x, y) ∉ B → A ≠ B :=
        fun x y A B h1 h2 h => h2 (h ▸ h1)
      have hat : a ∈ (⊤ : Subgroup C2) := mem_top _
      have hab : a ∉ (⊥ : Subgroup C2) := by rw [mem_bot]; exact ha
      have h1b : (1 : C2) ∈ (⊥ : Subgroup C2) := one_mem _
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact (m a 1 _ _ (mem_prod.2 ⟨hat, h1b⟩) (by
          rw [mem_bot, Prod.mk_eq_one]; exact fun h => ha h.1)).symm
      · exact (m 1 a _ _ (mem_prod.2 ⟨h1b, mem_top _⟩) (by
          rw [mem_bot, Prod.mk_eq_one]; exact fun h => ha h.2)).symm
      · exact (m a a _ _ ((hΔ _ _).2 rfl) (by
          rw [mem_bot, Prod.mk_eq_one]; exact fun h => ha h.1)).symm
      · exact (m a a _ _ (mem_top _) (by
          rw [mem_bot, Prod.mk_eq_one]; exact fun h => ha h.1)).symm
      · exact m a 1 _ _ (mem_prod.2 ⟨hat, h1b⟩) (fun h => hab (mem_prod.1 h).1)
      · exact hne _ _
      · exact (m 1 a _ _ (mem_top _) (fun h => hab (mem_prod.1 h).2)).symm
      · exact hne _ _
      · exact (m a 1 _ _ (mem_top _) (fun h => hab (mem_prod.1 h).1)).symm
      · exact (m a 1 _ _ (mem_top _) (fun h => ha ((hΔ _ _).1 h))).symm
    · have := Nat.card_congr e.toEquiv
      rw [v4, p4] at this
      omega
  · rw [Nat.card_range_of_injective (prod_injective S3 C2), Nat.card_prod, s3, c2]

end Arche.Lessons.Sol.L2.B8
