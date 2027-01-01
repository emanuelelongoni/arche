import Mathlib

/-!
Certificates for worked solutions on cyclic and dicyclic groups.
-/

namespace Arche.Lessons.Sol.L8.B13

/-- x.grp.zoo.cyclic-groups-and-integers.12.solution -/
theorem only_trivial_subgroups (G : Type*) [Group G] :
    (∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) ↔
      (Subsingleton G ∨ (IsCyclic G ∧ (Nat.card G).Prime)) := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial G with hs | hn
    · exact Or.inl hs
    · obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have htop : Subgroup.zpowers g = ⊤ :=
        (h _).resolve_left (Subgroup.zpowers_ne_bot.2 hg)
      have hc : IsCyclic G := ⟨⟨g, (Subgroup.eq_top_iff' _).1 htop⟩⟩
      let := IsCyclic.commGroup (α := G)
      have : IsSimpleGroup G := { eq_bot_or_eq_top_of_normal := fun H _ => h H }
      exact Or.inr ⟨hc, IsSimpleGroup.prime_card⟩
  · rintro (hs | ⟨_, hp⟩) H
    · left
      exact Subsingleton.elim _ _
    · have : Fact (Nat.card G).Prime := ⟨hp⟩
      exact H.eq_bot_or_eq_top_of_prime_card

/-- x.grp.zoo.cyclic-groups-and-integers.13.solution -/
theorem aut_cyclic :
    (∀ n : ℕ, 1 ≤ n → n ≤ 20 →
      (IsAddCyclic (AddAut (ZMod n)) ↔ n ∉ ({8, 12, 15, 16, 20} : Finset ℕ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (IsAddCyclic (AddAut (ZMod n)) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ (p k : ℕ), p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k))) ∧
    ¬ IsAddCyclic (AddAut (ZMod 21)) := by
  have key : ∀ n : ℕ, IsAddCyclic (AddAut (ZMod n)) ↔ IsCyclic (ZMod n)ˣ := by
    intro n
    rw [(ZMod.AddAutEquivUnits n).isAddCyclic, isAddCyclic_additive_iff]
  have gen : ∀ n : ℕ, 1 ≤ n →
      (IsAddCyclic (AddAut (ZMod n)) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ (p k : ℕ), p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)) := by
    intro n hn
    rw [key, ZMod.isCyclic_units_iff]
    have : n ≠ 0 := by omega
    simp [this]
  have bad : ∀ (n : ℕ) [NeZero n],
      2 < (Finset.univ.filter fun u : (ZMod n)ˣ => u ^ 2 = 1).card →
      ¬ IsCyclic (ZMod n)ˣ := by
    intro n _ h hc
    have := IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (n := 2) (by norm_num)
    omega
  have n21 : ¬ IsAddCyclic (AddAut (ZMod 21)) := by
    rw [key]; exact bad 21 (by decide)
  refine ⟨?_, gen, n21⟩
  intro n h1 h20
  have pp : ∀ (m p k : ℕ), p.Prime → Odd p → 1 ≤ k → (m = p ^ k ∨ m = 2 * p ^ k) → 1 ≤ m →
      IsAddCyclic (AddAut (ZMod m)) := by
    intro m p k a b c d e
    exact (gen m e).2 (Or.inr (Or.inr (Or.inr ⟨p, k, a, b, c, d⟩)))
  have no : ∀ (m : ℕ) [NeZero m],
      2 < (Finset.univ.filter fun u : (ZMod m)ˣ => u ^ 2 = 1).card →
      ¬ IsAddCyclic (AddAut (ZMod m)) := by
    intro m _ h; rw [key]; exact bad m h
  have o3 : Odd 3 := by decide
  have o5 : Odd 5 := by decide
  have o7 : Odd 7 := by decide
  have o11 : Odd 11 := by decide
  have o13 : Odd 13 := by decide
  have o17 : Odd 17 := by decide
  have o19 : Odd 19 := by decide
  interval_cases n
  · exact iff_of_true ((gen 1 le_rfl).2 (Or.inl rfl)) (by decide)
  · exact iff_of_true ((gen 2 (by norm_num)).2 (Or.inr (Or.inl rfl))) (by decide)
  · exact iff_of_true (pp 3 3 1 Nat.prime_three o3 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true ((gen 4 (by norm_num)).2 (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
  · exact iff_of_true (pp 5 5 1 Nat.prime_five o5 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 6 3 1 Nat.prime_three o3 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 7 7 1 (by norm_num) o7 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_false (no 8 (by decide)) (by decide)
  · exact iff_of_true (pp 9 3 2 Nat.prime_three o3 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 10 5 1 Nat.prime_five o5 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 11 11 1 (by norm_num) o11 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_false (no 12 (by decide)) (by decide)
  · exact iff_of_true (pp 13 13 1 (by norm_num) o13 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 14 7 1 (by norm_num) o7 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_false (no 15 (by decide)) (by decide)
  · exact iff_of_false (no 16 (by decide)) (by decide)
  · exact iff_of_true (pp 17 17 1 (by norm_num) o17 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 18 3 2 Nat.prime_three o3 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_true (pp 19 19 1 (by norm_num) o19 le_rfl (by norm_num) (by norm_num)) (by decide)
  · exact iff_of_false (no 20 (by decide)) (by decide)

/-- x.grp.zoo.cyclic-groups-and-integers.14.solution -/
theorem int_prod_not_cyclic :
    ¬ IsAddCyclic (ℤ × ℤ) ∧ Infinite (ℤ × ℤ) ∧ IsEmpty (ℤ × ℤ ≃+ ℤ) ∧
      (∀ (A : Type*) [AddGroup A], (IsAddCyclic A ∧ Infinite A) ↔ Nonempty (A ≃+ ℤ)) := by
  have nc : ¬ IsAddCyclic (ℤ × ℤ) := by
    rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨k, hk⟩ := h (1, 0)
    obtain ⟨l, hl⟩ := h (0, 1)
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk hl
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hb : b = 0 := (mul_eq_zero.1 hk.2).resolve_left hk0
    simp [hb] at hl
  refine ⟨nc, inferInstance, ⟨fun e => nc ?_⟩, ?_⟩
  · exact e.symm.isAddCyclic.1 inferInstance
  · intro A _
    constructor
    · rintro ⟨hc, hi⟩
      have h0 : Nat.card A = 0 := Nat.card_eq_zero_of_infinite
      have e := zmodAddCyclicAddEquiv hc
      rw [h0] at e
      exact ⟨e.symm⟩
    · rintro ⟨e⟩
      exact ⟨e.symm.isAddCyclic.1 inferInstance, Infinite.of_injective e.symm e.symm.injective⟩

theorem subgroup_eq_of_card {G : Type*} [Group G] [IsCyclic G] [Finite G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G, Nat.card L = Nat.card H →
      (L : Set G) = {x : G | x ^ Nat.card H = 1} := by
    intro L hL
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro x hx
      have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
      rw [hL] at this
      exact congrArg Subtype.val this
    · have hpos : 0 < Nat.card H := Nat.card_pos
      have := IsCyclic.card_pow_eq_one_le (α := G) hpos
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      refine this.trans (le_of_eq ?_)
      rw [← hL]
      exact Nat.card_coe_set_eq (L : Set G)
  exact SetLike.coe_injective ((key H rfl).trans (key K h.symm).symm)

/-- x.grp.zoo.cyclic-groups-and-integers.15.solution -/
theorem quotients_and_subgroups :
    (∀ (G : Type*) [Group G] [IsCyclic G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal],
      (Nonempty (G ⧸ H ≃* G ⧸ K) → H = K ∧ Nonempty (H ≃* K)) ∧
      (Nonempty (H ≃* K) → H = K ∧ Nonempty (G ⧸ H ≃* G ⧸ K))) ∧
    (∀ H K : AddSubgroup ℤ, Nonempty (ℤ ⧸ H ≃+ ℤ ⧸ K) → H = K) ∧
    (Nonempty (AddSubgroup.zmultiples (2 : ℤ) ≃+ AddSubgroup.zmultiples (3 : ℤ)) ∧
      IsEmpty (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ) ≃+ ℤ ⧸ AddSubgroup.zmultiples (3 : ℤ))) := by
  have card_quot : ∀ m : ℕ, Nat.card (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) = m := by
    intro m
    rw [Nat.card_congr (Int.quotientZMultiplesNatEquivZMod m).toEquiv, Nat.card_zmod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ H K _ _
    constructor
    · rintro ⟨e⟩
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
      rw [Nat.card_congr e.toEquiv] at h1
      have h : H = K := subgroup_eq_of_card H K
        (Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.symm.trans h2))
      subst h
      exact ⟨rfl, ⟨MulEquiv.refl _⟩⟩
    · rintro ⟨e⟩
      have h : H = K := subgroup_eq_of_card H K (Nat.card_congr e.toEquiv)
      subst h
      exact ⟨rfl, ⟨MulEquiv.refl _⟩⟩
  · intro H K ⟨e⟩
    have gen : ∀ L : AddSubgroup ℤ, ∃ m : ℕ, L = AddSubgroup.zmultiples (m : ℤ) := by
      intro L
      obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq L).1 inferInstance
      refine ⟨a.natAbs, ?_⟩
      rw [Int.zmultiples_natAbs]
      exact ha.symm
    obtain ⟨m, rfl⟩ := gen H
    obtain ⟨n, rfl⟩ := gen K
    have := Nat.card_congr e.toEquiv
    rw [card_quot, card_quot] at this
    rw [this]
  · have f : ∀ a : ℤ, a ≠ 0 → Nonempty (ℤ ≃+ AddSubgroup.zmultiples a) := by
      intro a ha
      refine ⟨AddEquiv.ofBijective
        ((zmultiplesHom ℤ a).codRestrict (AddSubgroup.zmultiples a)
          (fun k => ⟨k, rfl⟩)) ⟨?_, ?_⟩⟩
      · intro x y h
        have h' : x • a = y • a := congrArg Subtype.val h
        simpa [ha] using h'
      · rintro ⟨x, k, hk⟩
        exact ⟨k, Subtype.ext hk⟩
    obtain ⟨e2⟩ := f 2 (by norm_num)
    obtain ⟨e3⟩ := f 3 (by norm_num)
    exact ⟨e2.symm.trans e3⟩
  · refine ⟨fun e => ?_⟩
    have := Nat.card_congr e.toEquiv
    have h2 := card_quot 2
    have h3 := card_quot 3
    push_cast at h2 h3
    omega

open Complex in
/-- x.grp.zoo.cyclic-groups-and-integers.16.solution -/
theorem isos_to_mu4 :
    (∀ z : ℂ, z ^ 4 = 1 ↔ z = 1 ∨ z = I ∨ z = -1 ∨ z = -I) ∧
    (orderOf (1 : ℂ) = 1 ∧ orderOf (-1 : ℂ) = 2 ∧ orderOf I = 4 ∧ orderOf (-I) = 4) ∧
    ∃ f g : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ,
      (∀ k : ZMod 4, (((f (Multiplicative.ofAdd k)) : ℂˣ) : ℂ) = I ^ k.val) ∧
      (∀ k : ZMod 4, (((g (Multiplicative.ofAdd k)) : ℂˣ) : ℂ) = (-I) ^ k.val) ∧
      f ≠ g ∧ (∀ h : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ, h = f ∨ h = g) ∧
      Nat.totient 4 = 2 ∧ Nat.card (AddAut (ZMod 4)) = 2 ∧
      (∀ h : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ,
        ∃ σ : AddAut (ZMod 4), ∀ k, h (Multiplicative.ofAdd k) = f (Multiplicative.ofAdd (σ k))) := by
  have roots : ∀ z : ℂ, z ^ 4 = 1 ↔ z = 1 ∨ z = I ∨ z = -1 ∨ z = -I := by
    intro z
    constructor
    · intro h
      have : (z - 1) * (z - I) * (z - -1) * (z - -I) = 0 := by
        have e : (z - 1) * (z - I) * (z - -1) * (z - -I) = z ^ 4 - 1 := by
          ring_nf; rw [I_sq]; ring
        rw [e, h, sub_self]
      simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using this
    · rintro (rfl | rfl | rfl | rfl)
      · simp
      · exact I_pow_four
      · norm_num
      · rw [neg_pow, I_pow_four]; norm_num
  have ne1 : I ≠ 1 := by
    intro h; simpa using congrArg Complex.im h
  have nem1 : (-1 : ℂ) ≠ 1 := by norm_num
  have oI : ∀ w : ℂ, w ^ 2 = -1 → orderOf w = 4 := by
    intro w hw
    have : orderOf w = 2 ^ (1 + 1) := by
      apply orderOf_eq_prime_pow
      · rw [pow_one, hw]; exact nem1
      · rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 from rfl, pow_mul, hw]; norm_num
    simpa using this
  have o1 : orderOf I = 4 := oI I I_sq
  have o2 : orderOf (-I) = 4 := oI (-I) (by rw [neg_sq, I_sq])
  have om : orderOf (-1 : ℂ) = 2 := by
    apply orderOf_eq_prime
    · norm_num
    · exact nem1
  refine ⟨roots, ⟨orderOf_one, om, o1, o2⟩, ?_⟩
  have mk : ∀ w : ℂ, orderOf w = 4 → ∃ f : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ,
      ∀ k : ZMod 4, (((f (Multiplicative.ofAdd k)) : ℂˣ) : ℂ) = w ^ k.val := by
    intro w hw
    have h4 : w ^ 4 = 1 := hw ▸ pow_orderOf_eq_one w
    let u : rootsOfUnity 4 ℂ := rootsOfUnity.mkOfPowEq w h4
    have hu : ∀ n : ℕ, (((u ^ n : rootsOfUnity 4 ℂ) : ℂˣ) : ℂ) = w ^ n := by
      intro n; simp [u]
    let φ : Multiplicative (ZMod 4) →* rootsOfUnity 4 ℂ :=
      { toFun := fun k => u ^ (Multiplicative.toAdd k).val
        map_one' := by simp
        map_mul' := by
          intro a b
          apply Subtype.ext; apply Units.ext
          simp only [hu, toAdd_mul, ← pow_add, ZMod.val_add]
          exact (pow_eq_pow_mod _ h4).symm }
    have hinj : Function.Injective φ := by
      intro a b h
      have h' := congrArg (fun v : rootsOfUnity 4 ℂ => ((v : ℂˣ) : ℂ)) h
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, hu] at h'
      have := pow_injOn_Iio_orderOf (x := w)
        (show (Multiplicative.toAdd a).val ∈ Set.Iio (orderOf w) by rw [hw]; exact ZMod.val_lt _)
        (show (Multiplicative.toAdd b).val ∈ Set.Iio (orderOf w) by rw [hw]; exact ZMod.val_lt _) h'
      exact Multiplicative.toAdd.injective (ZMod.val_injective 4 this)
    have hcard : Nat.card (Multiplicative (ZMod 4)) = Nat.card (rootsOfUnity 4 ℂ) := by
      rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ 4]
      exact Nat.card_zmod 4
    have hbij : Function.Bijective φ :=
      (Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩
    refine ⟨MulEquiv.ofBijective φ hbij, fun k => ?_⟩
    exact hu _
  obtain ⟨f, hf⟩ := mk I o1
  obtain ⟨g, hg⟩ := mk (-I) o2
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have ext1 : ∀ a b : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ,
      a (Multiplicative.ofAdd 1) = b (Multiplicative.ofAdd 1) → a = b := by
    intro a b h
    apply MulEquiv.ext
    intro x
    have hx : x = (Multiplicative.ofAdd (1 : ZMod 4)) ^ (Multiplicative.toAdd x).val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]
    rw [hx, map_pow, map_pow, h]
  have two : ∀ h : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ, h = f ∨ h = g := by
    intro h
    set z : ℂ := (((h (Multiplicative.ofAdd 1)) : ℂˣ) : ℂ) with hz
    have hz4 : z ^ 4 = 1 := by
      have := (mem_rootsOfUnity' 4 _).1 (h (Multiplicative.ofAdd 1)).2
      exact this
    have hzo : orderOf z = 4 := by
      rw [hz, orderOf_units, Subgroup.orderOf_coe, MulEquiv.orderOf_eq,
        orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have eqz : ∀ a : Multiplicative (ZMod 4) ≃* rootsOfUnity 4 ℂ, ∀ w : ℂ,
        (∀ k : ZMod 4, (((a (Multiplicative.ofAdd k)) : ℂˣ) : ℂ) = w ^ k.val) → z = w → h = a := by
      intro a w ha e
      apply ext1
      apply Subtype.ext; apply Units.ext
      rw [← hz, ha, v1, pow_one, e]
    rcases (roots z).1 hz4 with e | e | e | e
    · rw [e, orderOf_one] at hzo; omega
    · exact Or.inl (eqz f I hf e)
    · rw [e, om] at hzo; omega
    · exact Or.inr (eqz g (-I) hg e)
  have fg : f ≠ g := by
    intro h
    have h1 := hf 1
    rw [h, hg 1, v1, pow_one, pow_one] at h1
    have := congrArg Complex.im h1
    norm_num at this
  have caut : Nat.card (AddAut (ZMod 4)) = 2 := by
    rw [Nat.card_congr ((ZMod.AddAutEquivUnits 4).toEquiv.trans Additive.toMul),
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  refine ⟨f, g, hf, hg, fg, two, by decide, caut, ?_⟩
  intro h
  let τ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 4) := h.trans f.symm
  refine ⟨AddEquiv.toMultiplicative.symm τ, fun k => ?_⟩
  show h (Multiplicative.ofAdd k) = f (f.symm (h (Multiplicative.ofAdd k)))
  rw [f.apply_symm_apply]

open QuaternionGroup

/-- x.grp.zoo.dicyclic-groups.01.solution -/
theorem dic3_orders :
    let A : QuaternionGroup 3 := a 1
    let B : QuaternionGroup 3 := xa 0
    (orderOf (A ^ 0) = 1 ∧ orderOf (A ^ 1) = 6 ∧ orderOf (A ^ 2) = 3 ∧ orderOf (A ^ 3) = 2 ∧
      orderOf (A ^ 4) = 3 ∧ orderOf (A ^ 5) = 6) ∧
    (∀ i < 6, orderOf (A ^ i * B) = 4 ∧ (A ^ i * B) ^ 2 = A ^ 3) ∧
    (∀ k : ℕ, orderOf (A ^ k) = 6 / Nat.gcd 6 k) ∧
    Function.Bijective (fun p : Fin 6 × Fin 2 => A ^ p.1.val * B ^ p.2.val) ∧
    (∀ g : QuaternionGroup 3, orderOf g = 2 ↔ g = A ^ 3) := by
  intro A B
  have hA : orderOf A = 6 := orderOf_a_one
  have pw : ∀ k : ℕ, orderOf (A ^ k) = 6 / Nat.gcd 6 k := by
    intro k
    rw [orderOf_pow, hA]
  have xo : ∀ i < 6, orderOf (A ^ i * B) = 4 ∧ (A ^ i * B) ^ 2 = A ^ 3 := by
    intro i _
    have : A ^ i * B = xa (0 - (i : ZMod (2 * 3))) := by
      simp only [A, B, a_one_pow, a_mul_xa]
    rw [this]
    refine ⟨orderOf_xa _, ?_⟩
    rw [xa_sq]
    simp only [A, a_one_pow]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, xo, pw, ?_, ?_⟩
  iterate 6 rw [pw]; rfl
  · have : ∀ p q : Fin 6 × Fin 2,
        A ^ p.1.val * B ^ p.2.val = A ^ q.1.val * B ^ q.2.val → p = q := by
      simp only [A, B]; decide
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q h => this p q h, ?_⟩
    rw [QuaternionGroup.card]; rfl
  · intro g
    cases g with
    | a i =>
      have : a i = A ^ i.val := by
        simp only [A, a_one_pow, ZMod.natCast_zmod_val]
      rw [this, pw]
      have hi : i.val < 6 := ZMod.val_lt i
      have h3 : A ^ 3 = a 3 := by simp only [A, a_one_pow]; rfl
      rw [← this, h3, a.injEq]
      have : i = 3 ↔ i.val = 3 := by
        constructor
        · rintro rfl; rfl
        · intro h; exact ZMod.val_injective (2 * 3) (h.trans rfl)
      rw [this]
      generalize i.val = m at hi ⊢
      interval_cases m <;> decide
    | xa i =>
      rw [orderOf_xa]
      refine iff_of_false (by decide) ?_
      simp only [A, a_one_pow]
      intro h; cases h

/-- x.grp.zoo.dicyclic-groups.02.solution -/
theorem dic5_products :
    let A : QuaternionGroup 5 := a 1
    let B : QuaternionGroup 5 := xa 0
    orderOf A = 10 ∧ B ^ 2 = A ^ 5 ∧ (∀ k < 10, B * A ^ k = (A ^ k)⁻¹ * B) ∧
    (A ^ 3 * B) * (A ^ 7 * B) = A ∧
    (A ^ 7 * B)⁻¹ = A ^ 2 * B ∧
    (∀ k < 10, (A ^ 7 * B) * (A ^ k * B) = 1 ↔ k = 2) ∧
    B * A ^ 4 * B⁻¹ = A ^ 6 ∧
    A ^ 4 * B * A ^ 7 * B ^ 3 = A ^ 7 := by
  intro A B
  refine ⟨orderOf_a_one, ?_⟩
  simp only [A, B]
  decide

/-- x.grp.zoo.dicyclic-groups.03.solution -/
theorem dic_order_four :
    ¬ (∀ n : ℕ, 2 ≤ n → Nat.card {g : QuaternionGroup n // orderOf g = 4} = 2 * n) ∧
    Nat.card {g : QuaternionGroup 2 // orderOf g = 4} = 6 ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ i : ZMod (2 * n), orderOf (xa i : QuaternionGroup n) = 4) ∧
      (Odd n → Nat.card {g : QuaternionGroup n // orderOf g = 4} = 2 * n) ∧
      (Even n → orderOf ((a 1 : QuaternionGroup n) ^ (n / 2)) = 4 ∧
        orderOf ((a 1 : QuaternionGroup n) ^ (3 * n / 2)) = 4 ∧
        Nat.card {g : QuaternionGroup n // orderOf g = 4} = 2 * n + 2)) ∧
    (∃ f : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective f ∧
      Set.range f =
        {1, -1, !![Complex.I, 0; 0, -Complex.I], -!![Complex.I, 0; 0, -Complex.I],
          !![0, 1; -1, 0], -!![0, 1; -1, 0],
          !![0, Complex.I; Complex.I, 0], -!![0, Complex.I; Complex.I, 0]}) := by
  have count : ∀ n : ℕ, [NeZero n] →
      Nat.card {g : QuaternionGroup n // orderOf g = 4} =
        Nat.card {i : ZMod (2 * n) // addOrderOf i = 4} + 2 * n := by
    intro n _
    have ha : ∀ i : ZMod (2 * n), orderOf (a i : QuaternionGroup n) = addOrderOf i := by
      intro i
      rw [orderOf_a, ← ZMod.addOrderOf_coe i.val (by have := NeZero.ne n; omega),
        ZMod.natCast_zmod_val]
    let e : {g : QuaternionGroup n // orderOf g = 4} ≃
        {i : ZMod (2 * n) // addOrderOf i = 4} ⊕ ZMod (2 * n) :=
      { toFun := fun g => match g with
          | ⟨a i, h⟩ => Sum.inl ⟨i, (ha i).symm.trans h⟩
          | ⟨xa i, _⟩ => Sum.inr i
        invFun := fun s => match s with
          | Sum.inl i => ⟨a i.1, (ha _).trans i.2⟩
          | Sum.inr i => ⟨xa i, orderOf_xa i⟩
        left_inv := by rintro ⟨(i | i), h⟩ <;> rfl
        right_inv := by rintro (i | i) <;> rfl }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_zmod]
  have cyc : ∀ n : ℕ, [NeZero n] →
      Nat.card {i : ZMod (2 * n) // addOrderOf i = 4} = if Even n then 2 else 0 := by
    intro n _
    have : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    split_ifs with h
    · have h4 : 4 ∣ Fintype.card (ZMod (2 * n)) := by
        rw [ZMod.card]; obtain ⟨m, hm⟩ := h; exact ⟨m, by omega⟩
      rw [IsAddCyclic.card_addOrderOf_eq_totient h4]
      decide
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have := addOrderOf_dvd_card (x := i)
      rw [hi, ZMod.card] at this
      exact h (Nat.even_iff.2 (by omega))
  have two : Nat.card {g : QuaternionGroup 2 // orderOf g = 4} = 6 := by
    rw [count 2, cyc 2, ite_eq_left (by decide)]
  refine ⟨?_, two, ?_, ?_⟩
  · intro h
    have := h 2 le_rfl
    omega
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    refine ⟨fun i => orderOf_xa i, fun ho => ?_, fun he => ?_⟩
    · rw [count n, cyc n, ite_eq_right (Nat.not_even_iff_odd.2 ho), zero_add]
    · have hA : orderOf (a 1 : QuaternionGroup n) = 2 * n := orderOf_a_one
      obtain ⟨m, hm⟩ := he
      have hm0 : m ≠ 0 := by omega
      have e1 : n / 2 = m := by omega
      have e3 : 3 * n / 2 = 3 * m := by omega
      have h2n : 2 * n = 4 * m := by omega
      have o1 : orderOf ((a 1 : QuaternionGroup n) ^ m) = 4 := by
        rw [orderOf_pow, hA, h2n, Nat.gcd_eq_right (dvd_mul_left m 4),
          Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
      have o3 : orderOf ((a 1 : QuaternionGroup n) ^ (3 * m)) = 4 := by
        rw [orderOf_pow, hA, h2n, Nat.gcd_mul_right, show Nat.gcd 4 3 = 1 from rfl, one_mul,
          Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
      refine ⟨e1 ▸ o1, e3 ▸ o3, ?_⟩
      rw [count n, cyc n, ite_eq_left ⟨m, hm⟩, add_comm]
  · let M : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let F : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) ℂ := fun g => match g with
      | a i => M ^ i.val
      | xa i => N * M ^ i.val
    have M2 : M ^ 2 = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have N2 : N * N = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    have M4 : M ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, M2]; simp
    have M3 : M ^ 3 = -M := by rw [pow_succ, M2, neg_one_mul]
    have NM : N * M = !![0, -Complex.I; -Complex.I, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    have comm : M * N = -(N * M) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    have c4 : (2 * 2 : ℕ) = 4 := rfl
    have v0 : (0 : ZMod (2 * 2)).val = 0 := rfl
    have v1 : (1 : ZMod (2 * 2)).val = 1 := rfl
    have v2 : (2 : ZMod (2 * 2)).val = 2 := rfl
    have v3 : (3 : ZMod (2 * 2)).val = 3 := rfl
    have all : ∀ i : ZMod (2 * 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have addv : ∀ i j : ZMod (2 * 2), M ^ (i + j).val = M ^ i.val * M ^ j.val := by
      intro i j
      rw [← pow_add, ZMod.val_add]
      exact (pow_eq_pow_mod _ M4).symm
    have past : ∀ k : ℕ, M ^ k * N = N * M ^ (3 * k) := by
      intro k
      have h1 : M * N = N * M ^ 3 := by rw [comm, M3, mul_neg]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_add]
        congr 2
    have sub : ∀ i j : ZMod (2 * 2), M ^ (j - i).val = M ^ (3 * i.val) * M ^ j.val := by
      intro i j
      rw [← pow_add, pow_eq_pow_mod (3 * i.val + j.val) M4]
      congr 1
      exact (show ∀ i j : ZMod (2 * 2), (j - i).val = (3 * i.val + j.val) % 4 by decide) i j
    have two' : ∀ i j : ZMod (2 * 2),
        M ^ ((2 : ZMod (2 * 2)) + j - i).val = -(M ^ (3 * i.val) * M ^ j.val) := by
      intro i j
      have : -(M ^ (3 * i.val) * M ^ j.val) = M ^ (2 + 3 * i.val + j.val) := by
        rw [pow_add, pow_add, M2, neg_one_mul, neg_mul]
      rw [this, pow_eq_pow_mod (2 + 3 * i.val + j.val) M4]
      congr 1
      exact (show ∀ i j : ZMod (2 * 2), ((2 : ZMod (2 * 2)) + j - i).val =
        (2 + 3 * i.val + j.val) % 4 by decide) i j
    have mul : ∀ x y, F (x * y) = F x * F y := by
      rintro (i | i) (j | j)
      · exact addv i j
      · show N * M ^ (j - i).val = M ^ i.val * (N * M ^ j.val)
        rw [sub, ← mul_assoc (M ^ i.val), past, mul_assoc]
      · show N * M ^ (i + j).val = N * M ^ i.val * M ^ j.val
        rw [addv, mul_assoc]
      · show M ^ (((2 : ℕ) : ZMod (2 * 2)) + j - i).val = N * M ^ i.val * (N * M ^ j.val)
        rw [Nat.cast_ofNat, two', mul_assoc N, ← mul_assoc (M ^ i.val), past, mul_assoc N,
          ← mul_assoc N, N2, neg_one_mul]
    let f : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := F
        map_one' := by
          show M ^ (0 : ZMod (2 * 2)).val = 1
          rw [v0, pow_zero]
        map_mul' := mul }
    have val : (∀ i : ZMod (2 * 2), f (a i) = M ^ i.val) ∧
        (∀ i : ZMod (2 * 2), f (xa i) = N * M ^ i.val) := ⟨fun _ => rfl, fun _ => rfl⟩
    have ker : ∀ g, f g = 1 → g = 1 := by
      rintro (i | i) h
      · rcases all i with rfl | rfl | rfl | rfl
        · rfl
        all_goals
          exfalso
          have h00 := congrFun (congrFun h 0) 0
          rw [val.1] at h00
          simp only [v1, v2, v3, pow_one, M2, M3] at h00
          norm_num [M, Complex.ext_iff] at h00
      · exfalso
        have h00 := congrFun (congrFun h 0) 0
        rw [val.2] at h00
        rcases all i with rfl | rfl | rfl | rfl <;>
          simp only [v0, v1, v2, v3, pow_zero, pow_one, M2, M3, mul_one, mul_neg, NM] at h00 <;>
          simp [N] at h00
    refine ⟨f, ?_, ?_⟩
    · intro x y h
      have : f (x⁻¹ * y) = 1 := by
        rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]
      exact inv_mul_eq_one.1 (ker _ this)
    · have NM' : !![0, Complex.I; Complex.I, 0] = -(N * M) := by
        rw [NM]; ext i j; fin_cases i <;> fin_cases j <;> simp
      show Set.range f = {1, -1, M, -M, N, -N, _, -_}
      rw [NM', neg_neg]
      apply Set.Subset.antisymm
      · rintro _ ⟨(i | i), rfl⟩
        · rw [val.1]
          rcases all i with rfl | rfl | rfl | rfl <;> simp [v0, v1, v2, v3, M2, M3]
        · rw [val.2]
          rcases all i with rfl | rfl | rfl | rfl <;> simp [v0, v1, v2, v3, M2, M3]
      · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_range]
        refine ⟨⟨a 0, ?_⟩, ⟨a 2, ?_⟩, ⟨a 1, ?_⟩, ⟨a 3, ?_⟩, ⟨xa 0, ?_⟩, ⟨xa 2, ?_⟩,
          ⟨xa 3, ?_⟩, ⟨xa 1, ?_⟩⟩ <;>
          simp only [val.1, val.2, v0, v1, v2, v3, pow_zero, pow_one, M2, M3, mul_one, mul_neg]

end Arche.Lessons.Sol.L8.B13
