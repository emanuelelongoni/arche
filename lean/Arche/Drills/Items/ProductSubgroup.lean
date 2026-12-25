import Arche.Drills.Claims.ProductSubgroup

/-! Certificates for the fixed drills of `grp.cosets.product-is-subgroup`. Points `1, 2, 3, 4` are
`0, 1, 2, 3`, and permutations are composed from right to left. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.ProductSubgroup

open Arche.Drills.Claims.ProductSubgroup

/-! ### What does `HK = KH` say? -/

/-- The powers of `(1 2 3)` in `S₃`. -/
abbrev C3 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c[0, 1, 2]

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
abbrev T3 : Subgroup (Equiv.Perm (Fin 3)) := pair (Equiv.swap 0 1) (by decide)

theorem T3_mul_C3 : (T3 : Set (Equiv.Perm (Fin 3))) * (C3 : Set (Equiv.Perm (Fin 3))) =
    Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  have : ∀ g : Equiv.Perm (Fin 3), ∃ i : Fin 3,
      g * ((c[0, 1, 2] : Equiv.Perm (Fin 3)) ^ (i : ℕ))⁻¹ = 1 ∨
      g * ((c[0, 1, 2] : Equiv.Perm (Fin 3)) ^ (i : ℕ))⁻¹ = Equiv.swap 0 1 := by decide +kernel
  obtain ⟨i, hi⟩ := this g
  exact ⟨_, hi, _, Subgroup.npow_mem_zpowers _ (i : ℕ), by simp⟩

theorem T3_comm_C3 : (T3 : Set (Equiv.Perm (Fin 3))) * (C3 : Set (Equiv.Perm (Fin 3))) =
    (C3 : Set (Equiv.Perm (Fin 3))) * (T3 : Set (Equiv.Perm (Fin 3))) := by
  rw [← inv_product T3 C3, T3_mul_C3, Set.inv_univ]

/-- `grp.cosets.product-is-subgroup/meaning`: `HK` is a subgroup exactly when each `kh` is some
`h'k'`. Commuting element by element, and normality of `H` or of `K`, suffice; the examples of the
notes show that neither is necessary. -/
theorem meaning :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ((∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
        ∀ h ∈ H, ∀ k ∈ K, ∃ h' ∈ H, ∃ k' ∈ K, k * h = h' * k') ∧
      ((∀ h ∈ H, ∀ k ∈ K, h * k = k * h) →
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
      (H.Normal ∨ K.Normal → ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G))) ∧
    ((T3 : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      (T3 : Set (Equiv.Perm (Fin 3))) * (C3 : Set (Equiv.Perm (Fin 3))) =
        ((⊤ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ∧
      Equiv.swap 0 1 * c[0, 1, 2] ≠ c[0, 1, 2] * (Equiv.swap 0 1 : Equiv.Perm (Fin 3))) ∧
    ((∀ g : Equiv.Perm (Fin 4), g ∈ fix4 ↔ g 3 = 3) ∧
      (fix4 : Set (Equiv.Perm (Fin 4))) * (C4 : Set (Equiv.Perm (Fin 4))) =
        ((⊤ : Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) ∧
      ¬ fix4.Normal ∧ ¬ C4.Normal) := by
  have crit : ∀ (G : Type _) [Group G] (H K : Subgroup G),
      (∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
        ∀ h ∈ H, ∀ k ∈ K, ∃ h' ∈ H, ∃ k' ∈ K, k * h = h' * k' := by
    intro G _ H K
    rw [criterion]
    constructor
    · intro inc h hh k hk
      obtain ⟨h', hh', k', hk', e⟩ := inc (Set.mul_mem_mul hk hh)
      exact ⟨h', hh', k', hk', e.symm⟩
    · rintro all _ ⟨k, hk, h, hh, rfl⟩
      obtain ⟨h', hh', k', hk', e⟩ := all h hh k hk
      exact ⟨h', hh', k', hk', e.symm⟩
  refine ⟨fun G _ H K => ⟨crit G H K, fun c => (crit G H K).mpr fun h hh k hk =>
      ⟨h, hh, k, hk, (c h hh k hk).symm⟩, fun n => (crit G H K).mpr fun h hh k hk => ?_⟩,
    ⟨rfl, by rw [T3_mul_C3, Subgroup.coe_top], by decide⟩,
    ⟨mem_fix4, by rw [fix4_mul_C4, Subgroup.coe_top], fun n => ?_, fun n => ?_⟩⟩
  · rcases n with n | n
    · exact ⟨k * h * k⁻¹, n.conj_mem h hh k, k, hk, by group⟩
    · exact ⟨h, hh, h⁻¹ * k * h, by simpa using n.conj_mem k hk h⁻¹, by group⟩
  · exact conj_fix4.2 (n.conj_mem _ conj_fix4.1 _)
  · exact conj_C4 (n.conj_mem _ (Subgroup.mem_zpowers _) _)

/-- `grp.cosets.product-is-subgroup/other-order`: `KH` is the set of inverses of `HK`; a subgroup is
its own set of inverses; so if `HK` is a subgroup, `KH` is the same one. -/
theorem other_order {G : Type*} [Group G] (H K : Subgroup G) :
    (K : Set G) * (H : Set G) = ((H : Set G) * (K : Set G))⁻¹ ∧
    ∀ L : Subgroup G, (L : Set G)⁻¹ = L ∧
      ((L : Set G) = (H : Set G) * (K : Set G) → (L : Set G) = (K : Set G) * (H : Set G)) := by
  refine ⟨(inv_product H K).symm, fun L => ⟨inv_coe_set, fun e => ?_⟩⟩
  rw [← inv_product H K, ← e, inv_coe_set]

/-- `grp.cosets.product-is-subgroup/one-inclusion`: `KH ⊆ HK` alone gives `HK ⊆ KH`, by inverting,
and so equality, in every group. The hypothesis can hold with `H` and `K` both infinite, so no
finiteness is hidden in it. -/
theorem one_inclusion :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ((K : Set G) * (H : Set G))⁻¹ = (H : Set G) * (K : Set G) ∧
      ((H : Set G) * (K : Set G))⁻¹ = (K : Set G) * (H : Set G) ∧
      ((K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G) →
        (H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G) ∧
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))) ∧
    (∃ H K : Subgroup (Multiplicative ℤ), Infinite H ∧ Infinite K ∧
      (K : Set (Multiplicative ℤ)) * (H : Set (Multiplicative ℤ)) ⊆
        (H : Set (Multiplicative ℤ)) * (K : Set (Multiplicative ℤ))) := by
  refine ⟨fun G _ H K => ⟨inv_product K H, inv_product H K, fun h => ⟨flip h, (flip h).antisymm h⟩⟩,
    ⊤, ⊤, ?_, ?_, subset_rfl⟩ <;>
  exact Infinite.of_injective (fun n : Multiplicative ℤ => ⟨n, Subgroup.mem_top n⟩)
    fun _ _ h => Subtype.ext_iff.mp h

/-! ### Test it -/

/-- `|HK| · |H ∩ K| = |H| · |K|`: `HK` is a union of left cosets of `K`, one for each left coset of
`H ∩ K` in `H`. -/
theorem size {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card ((H : Set G) * (K : Set G) : Set G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have e : ((H : Set G) * (K : Set G) : Set G) =
      QuotientGroup.mk (s := K) ⁻¹' (Set.range fun h : H => (QuotientGroup.mk (h : G) : G ⧸ K)) := by
    ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨⟨h, hh⟩, QuotientGroup.eq.mpr (by simpa using hk)⟩
    · rintro ⟨⟨h, hh⟩, hx⟩
      exact ⟨h, hh, h⁻¹ * x, QuotientGroup.eq.mp hx, by simp⟩
  have c : Nat.card (Set.range fun h : H => (QuotientGroup.mk (h : G) : G ⧸ K)) =
      K.relIndex H := by
    refine (Nat.card_congr (Equiv.ofBijective (fun q : H ⧸ K.subgroupOf H =>
      (⟨Quotient.liftOn' q (fun h : H => (QuotientGroup.mk (h : G) : G ⧸ K)) fun a b h =>
        QuotientGroup.eq.mpr (by
          simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp h), ?_⟩ :
        Set.range fun h : H => (QuotientGroup.mk (h : G) : G ⧸ K))) ⟨?_, ?_⟩)).symm
    · induction q using QuotientGroup.induction_on with
      | H h => exact ⟨h, rfl⟩
    · intro p q h
      induction p using QuotientGroup.induction_on with
      | H a =>
        induction q using QuotientGroup.induction_on with
        | H b =>
          have h' : (QuotientGroup.mk (a : G) : G ⧸ K) = QuotientGroup.mk (b : G) :=
            Subtype.ext_iff.mp h
          exact QuotientGroup.eq.mpr (by
            simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp h')
    · rintro ⟨_, h, rfl⟩
      exact ⟨QuotientGroup.mk h, rfl⟩
  rw [e, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K _), Nat.card_prod, c,
    ← K.relIndex_mul_card H, inf_comm H K]
  ring

/-- Membership in two subgroups of the symmetry group of the regular 20-gon, with 40 elements. -/
def mem (b : Bool) : DihedralGroup 20 → Bool
  | .r i => if b then i.val % 5 == 0 else i.val % 10 == 0
  | .sr i => if b then i.val % 5 == 0 else i.val % 10 == 1

/-- For `true` a subgroup with 8 elements, for `false` one with 4. -/
def D (b : Bool) : Subgroup (DihedralGroup 20) where
  carrier := {x | mem b x = true}
  one_mem' := by revert b; decide +kernel
  mul_mem' := by
    have : ∀ b x, mem b x = true → ∀ y, mem b y = true → mem b (x * y) = true := by
      decide +kernel
    exact fun {x y} hx hy => this b x hx y hy
  inv_mem' := by
    have : ∀ b x, mem b x = true → mem b x⁻¹ = true := by decide +kernel
    exact fun {x} => this b x

theorem card_of (S : Set (DihedralGroup 20)) (p : DihedralGroup 20 → Bool)
    (h : ∀ x, x ∈ S ↔ p x = true) : Nat.card S = (Finset.univ.filter fun x => p x = true).card := by
  have : S = ↑(Finset.univ.filter fun x => p x = true) := by ext x; simp [h]
  rw [← Set.ncard_coe_finset, ← this]; rfl

/-- `grp.cosets.product-is-subgroup/size-says-no`: with these sizes `HK` has 16 elements, 16 does not
divide 40, and `HK` is no subgroup. Such `G`, `H` and `K` exist. -/
theorem size_says_no :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card G = 40 → Nat.card H = 8 →
      Nat.card K = 4 → Nat.card (H ⊓ K : Subgroup G) = 2 →
      Nat.card ((H : Set G) * (K : Set G) : Set G) = 16 ∧
      ¬ ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧ ¬ 16 ∣ 40 ∧
    (∃ H K : Subgroup (DihedralGroup 20), Nat.card (DihedralGroup 20) = 40 ∧ Nat.card H = 8 ∧
      Nat.card K = 4 ∧ Nat.card (H ⊓ K : Subgroup (DihedralGroup 20)) = 2) := by
  refine ⟨fun G _ H K hG hH hK hI => ?_, by decide, D true, D false, by
    rw [DihedralGroup.nat_card], ?_, ?_, ?_⟩
  · have s := size H K
    rw [hH, hK, hI] at s
    have c : Nat.card ((H : Set G) * (K : Set G) : Set G) = 16 := by omega
    refine ⟨c, ?_⟩
    rintro ⟨L, hL⟩
    have d := L.card_subgroup_dvd_card
    have cL : Nat.card L = 16 := by rw [← c, ← hL]; rfl
    rw [cL, hG] at d
    revert d; decide
  · exact (card_of (D true) (mem true) fun _ => Iff.rfl).trans (by decide +kernel)
  · exact (card_of (D false) (mem false) fun _ => Iff.rfl).trans (by decide +kernel)
  · refine (card_of (D true ⊓ D false : Subgroup (DihedralGroup 20))
      (fun x => mem true x && mem false x) fun x => ?_).trans (by decide +kernel)
    rw [Bool.and_eq_true]; exact Iff.rfl

/-- No subgroup with 4 elements contains an element of order 3. -/
theorem no_order_three {G : Type*} [Group G] (L : Subgroup G) (c : Nat.card L = 4) (x : G)
    (hx : x ∈ L) : orderOf x ≠ 3 := by
  intro o
  have := L.orderOf_dvd_natCard hx
  rw [c, o] at this
  revert this; decide

/-- `grp.cosets.product-is-subgroup/size-says-yes`: in `S₄` the product of `{e, (1 2)}` and
`{e, (1 3)}` has 4 elements and `4 ∣ 24`, but it contains the 3-cycle `(1 2)(1 3)`, and no subgroup
with 4 elements, of any group, contains an element of order 3. -/
theorem size_says_yes :
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card ((H : Set G) * (K : Set G) : Set G) ∣ Nat.card G →
      ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 4)),
      (H : Set (Equiv.Perm (Fin 4))) = {1, Equiv.swap 0 1} ∧
      (K : Set (Equiv.Perm (Fin 4))) = {1, Equiv.swap 0 2} ∧
      Nat.card ((H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4))) = 4 ∧
      Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ 4 ∣ 24 ∧
      Equiv.swap 0 1 * Equiv.swap 0 2 ∈
        (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) ∧
      ¬ ∃ L : Subgroup (Equiv.Perm (Fin 4)), (L : Set (Equiv.Perm (Fin 4))) =
        (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4)))) ∧
    (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) = c[0, 2, 1] ∧
    orderOf (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) = 3 ∧
    (∀ (G : Type*) [Group G] (L : Subgroup G), Nat.card L = 4 → ∀ x ∈ L, orderOf x ≠ 3) := by
  have ord : orderOf (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have s4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  let H := pair (Equiv.swap (0 : Fin 4) 1) (by decide)
  let K := pair (Equiv.swap (0 : Fin 4) 2) (by decide)
  have hH : (H : Set (Equiv.Perm (Fin 4))) = {1, Equiv.swap 0 1} := rfl
  have hK : (K : Set (Equiv.Perm (Fin 4))) = {1, Equiv.swap 0 2} := rfl
  have four : Nat.card ((H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) :
      Set (Equiv.Perm (Fin 4))) = 4 := by
    have e : ((H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4)))) =
        ((({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 4))) * {1, Equiv.swap 0 2} :
          Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) := by
      rw [hH, hK]; push_cast; rfl
    rw [e]
    change Set.ncard _ = 4
    rw [Set.ncard_coe_finset]; decide +kernel
  have mem : Equiv.swap 0 1 * Equiv.swap 0 2 ∈
      (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) :=
    Set.mul_mem_mul (Or.inr rfl) (Or.inr rfl)
  have not : ¬ ∃ L : Subgroup (Equiv.Perm (Fin 4)), (L : Set (Equiv.Perm (Fin 4))) =
      (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) := by
    rintro ⟨L, hL⟩
    have c : Nat.card L = 4 := by
      refine Eq.trans ?_ four
      rw [← hL]; rfl
    exact no_order_three L c _ (by rw [← SetLike.mem_coe, hL]; exact mem) ord
  refine ⟨fun h => not (h _ H K ?_), ⟨H, K, hH, hK, four, s4, by decide, mem, not⟩, by decide, ord,
    fun G _ L => no_order_three L⟩
  rw [four, s4]; decide

/-- `grp.cosets.product-is-subgroup/fault-same-letters`: the first line holds; the second does not
follow, by `H = {e, (1 2)}` and the powers of `(1 2 3)` in `S₃`, where the third fails as well; the
third follows from the second, and the last holds. With other letters `h''`, `k''` the proof is
saved. -/
theorem fault_same_letters :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) →
      ∀ h ∈ H, ∀ k ∈ K, ∀ h' ∈ H, ∀ k' ∈ K,
        (h * k) * (h' * k') = h * (k * h') * k' ∧
        (k * h' = h' * k → (h * k) * (h' * k') = h * (h' * k) * k' ∧
          h * (h' * k) * k' = (h * h') * (k * k')) ∧
        (h * h' ∈ H ∧ k * k' ∈ K ∧ (h * h') * (k * k') ∈ (H : Set G) * (K : Set G)) ∧
        (∃ h'' ∈ H, ∃ k'' ∈ K, k * h' = h'' * k'' ∧
          (h * k) * (h' * k') = (h * h'') * (k'' * k')) ∧
        (h * k) * (h' * k') ∈ (H : Set G) * (K : Set G)) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) =
        (K : Set (Equiv.Perm (Fin 3))) * (H : Set (Equiv.Perm (Fin 3))) ∧
      ∃ h ∈ H, ∃ k ∈ K, ∃ h' ∈ H, ∃ k' ∈ K, k * h' ≠ h' * k ∧
        (h * k) * (h' * k') ≠ (h * h') * (k * k')) := by
  refine ⟨fun G _ H K e h hh k hk h' hh' k' hk' => ?_, T3, C3, T3_comm_C3, 1, T3.one_mem,
    c[0, 1, 2], Subgroup.mem_zpowers _, Equiv.swap 0 1, Or.inr rfl, 1, C3.one_mem,
    by decide, by decide⟩
  obtain ⟨h'', hh'', k'', hk'', e'⟩ := e.symm ▸ Set.mul_mem_mul hk hh'
  simp only at e'
  have key : (h * k) * (h' * k') = (h * h'') * (k'' * k') := by
    calc (h * k) * (h' * k') = h * (k * h') * k' := by group
      _ = (h * h'') * (k'' * k') := by rw [← e']; group
  refine ⟨by group, fun c => ⟨?_, by group⟩, ⟨H.mul_mem hh hh', K.mul_mem hk hk',
    Set.mul_mem_mul (H.mul_mem hh hh') (K.mul_mem hk hk')⟩, ⟨h'', hh'', k'', hk'', e'.symm, key⟩, ?_⟩
  · rw [← c]; group
  · rw [key]; exact Set.mul_mem_mul (H.mul_mem hh hh'') (K.mul_mem hk'' hk')

end Arche.Drills.Items.ProductSubgroup
