import Arche.Lessons.Sylow.WielandtCounting
import Mathlib.Tactic.NormNum

/-!
# The number of subgroups of a given prime power order, read in a cyclic group

`G` translates its subsets with `q = p ^ k` elements. Their number depends only on `N = |G|`, and it
determines the number of subgroups of order `q` modulo `p`. So this number is the same, modulo `p`,
for `G` and for a cyclic group with `N` elements. The binomial coefficient is never computed.
-/

namespace Arche.Lessons.Sylow.SameCountAsCyclic
open MulAction Set
open Arche.Lessons.Sylow.WielandtCounting (right size inside cosetStab subsetLemma stab divides product)
open scoped Pointwise Classical

/-- `s_q(G)`: for finite `G` the number of subgroups of `G` with `q` elements. -/
noncomputable def count (G : Type*) [Group G] (q : ℕ) : ℕ := Nat.card {H : Subgroup G // Nat.card H = q}

variable {G : Type*} [Group G] [Finite G] {p k q : ℕ}

/-- Step 1. The order of the stabiliser divides `q`. It is `q` exactly if the subset is a right coset
of a subgroup of order `q`, and that subgroup is then the stabiliser. -/
lemma stabiliserOrder (hq : 0 < q) (S : powersetCard G q) :
    Nat.card (stabilizer G S) ∣ q ∧
    (Nat.card (stabilizer G S) = q ↔
      ∃ (L : Subgroup G) (s : G), Nat.card L = q ∧ (S : Set G) = right L s) ∧
    ∀ (L : Subgroup G) (s : G), (S : Set G) = right L s → L = stabilizer G S := by
  have lem := subsetLemma (S : Set G) (toFinite _) (powersetCard.coe_nonempty_iff.mpr hq)
  have same : ∀ (L : Subgroup G) (s : G), (S : Set G) = right L s → L = stabilizer G S := by
    rw [stab]
    exact lem.2.2.2.2.2.1
  refine ⟨divides S hq, ⟨fun h => ?_, ?_⟩, same⟩
  · obtain ⟨L, s, e⟩ := lem.2.2.2.2.1.mp (by rw [← stab, h, powersetCard.ncard_eq])
    exact ⟨L, s, by rw [same L s e, h], e⟩
  · rintro ⟨L, s, hL, e⟩
    rw [← same L s e, hL]

/-- A subgroup `H` of order `q` has `N / q` right cosets, and they are the subsets with stabiliser
`H`. -/
lemma cosetsOf (hq : 0 < q) (H : Subgroup G) (hH : Nat.card H = q) :
    Nat.card {S : powersetCard G q // stabilizer G S = H} = Nat.card G / q := by
  let := Fintype.ofFinite G
  -- the coset `Hs` as a subset with `q` elements
  let c (s : G) : powersetCard G q := ⟨(right H s).toFinset, by
    rw [powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card', size, hH]⟩
  have hc (s : G) : (c s : Set G) = right H s := Set.coe_toFinset _
  let f : Quotient (QuotientGroup.rightRel H) → {S : powersetCard G q // stabilizer G S = H} :=
    Quotient.lift (fun s => ⟨c s, ((stabiliserOrder hq (c s)).2.2 H s (hc s)).symm⟩) (by
      intro a b hab
      have m : b * a⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp hab
      apply Subtype.ext
      apply SetLike.coe_injective
      change (c a : Set G) = c b
      rw [hc, hc]
      exact (WielandtCounting.blocks H ⟨b * a⁻¹, m, by simp⟩).symm)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ a
      induction y using Quotient.inductionOn with | _ b
      intro h
      have e : right H a = right H b := by
        rw [← hc, ← hc]
        exact congrArg (fun T : {S : powersetCard G q // stabilizer G S = H} => (T.1 : Set G)) h
      obtain ⟨g, hg, eg⟩ : b ∈ right H a := e ▸ ⟨1, H.one_mem, one_mul b⟩
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      have : g = b * a⁻¹ := by rw [← eg]; simp
      exact this ▸ hg
    · rintro ⟨S, hS⟩
      obtain ⟨L, s, -, e⟩ := (stabiliserOrder hq S).2.1.mp (by rw [hS, hH])
      have hL : L = H := ((stabiliserOrder hq S).2.2 L s e).trans hS
      refine ⟨Quotient.mk _ s, Subtype.ext (SetLike.coe_injective ?_)⟩
      change (c s : Set G) = S
      rw [hc, e, hL]
  rw [← Nat.card_congr (Equiv.ofBijective f bij),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H), ← hH]
  exact (Nat.div_eq_of_eq_mul_left Nat.card_pos H.card_eq_card_quotient_mul_card_subgroup).symm

/-- Step 2. Exactly `N / q * s_q(G)` subsets with `q` elements have a stabiliser of order `q`:
sort them by their stabiliser. -/
lemma good (hq : 0 < q) :
    Nat.card {S : powersetCard G q // Nat.card (stabilizer G S) = q} =
      Nat.card G / q * count G q := by
  let e : {S : powersetCard G q // Nat.card (stabilizer G S) = q} ≃
      Σ H : {H : Subgroup G // Nat.card H = q}, {S : powersetCard G q // stabilizer G S = H.1} :=
    { toFun := fun S => ⟨⟨stabilizer G S.1, S.2⟩, ⟨S.1, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨H, hH⟩, ⟨S, hS⟩⟩
        dsimp only at hS
        subst hS
        rfl }
  have : Finite (Subgroup G) := Finite.of_injective _ (SetLike.coe_injective (A := Subgroup G))
  let := Fintype.ofFinite {H : Subgroup G // Nat.card H = q}
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun H _ => cosetsOf hq H.1 H.2,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, count,
    Nat.card_eq_fintype_card (α := {H : Subgroup G // Nat.card H = q})]

/-- Step 3. Every other orbit has a size that `p * (N / q)` divides. -/
lemma otherOrbit (hp : p.Prime) (hd : p ^ k ∣ Nat.card G) (S : powersetCard G (p ^ k))
    (hS : Nat.card (stabilizer G S) ≠ p ^ k) :
    p * (Nat.card G / p ^ k) ∣ Nat.card (orbit G S) := by
  obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp (stabiliserOrder (pow_pos hp.pos k) S).1
  have lt : j < k := lt_of_le_of_ne hj fun h => hS (h ▸ e)
  obtain ⟨m, hm⟩ := hd
  have orb : Nat.card (orbit G S) = p ^ (k - j) * m := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j)
    rw [← e, product, hm, e, mul_right_comm, ← pow_add, Nat.sub_add_cancel hj]
  rw [orb, hm, Nat.mul_div_cancel_left m (pow_pos hp.pos k)]
  exact Nat.mul_dvd_mul_right (dvd_pow_self p (by omega)) m

/-- Step 3, added up: the subsets whose stabiliser does not have order `p ^ k` fill whole orbits, so
their number is a multiple of `p * (N / p ^ k)`. -/
lemma others (hp : p.Prime) (hd : p ^ k ∣ Nat.card G) :
    p * (Nat.card G / p ^ k) ∣
      Nat.card {S : powersetCard G (p ^ k) // ¬ Nat.card (stabilizer G S) = p ^ k} := by
  let := Fintype.ofFinite (powersetCard G (p ^ k))
  let Q := orbitRel.Quotient G (powersetCard G (p ^ k))
  let B := Finset.univ.filter fun S : powersetCard G (p ^ k) => ¬ Nat.card (stabilizer G S) = p ^ k
  rw [Nat.card_eq_fintype_card (α := {S : powersetCard G (p ^ k) // _}), Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun S => (Quotient.mk'' S : Q)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  apply Finset.dvd_sum
  intro w _
  by_cases hw : ∃ S ∈ B, (Quotient.mk'' S : Q) = w
  · obtain ⟨S, hS, rfl⟩ := hw
    have bad := (Finset.mem_filter.mp hS).2
    convert otherOrbit hp hd S bad using 1
    rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
    congr 1
    ext T
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact orbitRel_apply.mp (Quotient.eq''.mp h)
    · intro h
      refine ⟨fun full => bad ?_, Quotient.eq''.mpr (orbitRel_apply.mpr h)⟩
      -- the order of the stabiliser is the same along an orbit
      have a := product (G := G) T
      rw [orbit_eq_iff.mpr h, ← product (G := G) S] at a
      have : Nonempty (orbit G S) := ⟨⟨S, mem_orbit_self S⟩⟩
      have pos : 0 < Nat.card (orbit G S) := Nat.card_pos
      exact (Nat.eq_of_mul_eq_mul_left pos a).symm.trans full
  · rw [Finset.card_eq_zero.mpr]
    · exact dvd_zero _
    · exact Finset.filter_eq_empty_iff.mpr fun S hS h => hw ⟨S, hS, h⟩

/-- Step 4. One congruence for all groups with `N` elements. -/
theorem oneCongruence (G : Type*) [Group G] [Finite G] (hp : p.Prime) (hd : p ^ k ∣ Nat.card G) :
    (Nat.card G).choose (p ^ k) ≡
      Nat.card G / p ^ k * count G (p ^ k) [MOD p * (Nat.card G / p ^ k)] := by
  have total : (Nat.card G).choose (p ^ k) =
      Nat.card {S : powersetCard G (p ^ k) // Nat.card (stabilizer G S) = p ^ k} +
      Nat.card {S : powersetCard G (p ^ k) // ¬ Nat.card (stabilizer G S) = p ^ k} := by
    rw [← powersetCard.card G (p ^ k), ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  rw [total, good (pow_pos hp.pos k)]
  exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (others hp hd))

/-- What the cyclic group says: it has exactly one subgroup of each order that divides its order. -/
lemma inCyclic (C : Type*) [Group C] [Finite C] [IsCyclic C] (h : q ∣ Nat.card C) :
    count C q = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have hl : Nat.card (Subgroup.zpowers (g ^ (orderOf g / q))) = q := by
    rw [Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (hg.symm ▸ Nat.card_pos.ne') (hg.symm ▸ h)
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨_, hl⟩⟩⟩
  exact IsCyclic.subgroup_eq_iff_card_eq.mpr (A.2.trans B.2.symm)

/-- Certifies `grp.sylow.subgroups-of-prime-power-order-modulo-p.proof-same-count-as-in-a-cyclic-group`.
If `p ^ k` divides the order of the finite group `G`, the number of subgroups of order `p ^ k` is
`1` modulo `p`, and so there is one. -/
theorem sameCountAsCyclic (G : Type*) [Group G] [Finite G] (hp : p.Prime)
    (hd : p ^ k ∣ Nat.card G) :
    Nat.card {H : Subgroup G // Nat.card H = p ^ k} ≡ 1 [MOD p] ∧
    ∃ H : Subgroup G, Nat.card H = p ^ k := by
  -- Step 5: the same left side for a cyclic group with as many elements
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let C := Multiplicative (ZMod (Nat.card G))
  have hC : Nat.card C = Nat.card G := Nat.card_zmod _
  have inC := oneCongruence C hp (hC.symm ▸ hd)
  rw [hC] at inC
  have both := (oneCongruence G hp hd).symm.trans inC
  have pos : Nat.card G / p ^ k ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) (pow_pos hp.pos k)).ne'
  rw [mul_comm p] at both
  have main : count G (p ^ k) ≡ count C (p ^ k) [MOD p] := Nat.ModEq.mul_left_cancel' pos both
  rw [inCyclic C (hC.symm ▸ hd)] at main
  refine ⟨main, ?_⟩
  by_contra none
  have zero : count G (p ^ k) = 0 := by
    have : IsEmpty {H : Subgroup G // Nat.card H = p ^ k} := ⟨fun H => none ⟨H.1, H.2⟩⟩
    exact Nat.card_of_isEmpty
  rw [zero] at main
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.modEq_zero_iff_dvd).mp main.symm))

/-- The last remark, first half: the cyclic group with four elements has one subgroup of order 2. -/
theorem cyclicFour : count (Multiplicative (ZMod 4)) 2 = 1 :=
  inCyclic _ (by rw [show Nat.card (Multiplicative (ZMod 4)) = 4 from Nat.card_zmod 4]; norm_num)

/-- Subgroups of order 2 correspond to elements of order 2, each to its one member other than the identity. -/
lemma countTwo (G : Type*) [Group G] [Finite G] :
    count G 2 = Nat.card {g : G // orderOf g = 2} := by
  symm
  let f : {g : G // orderOf g = 2} → {H : Subgroup G // Nat.card H = 2} :=
    fun g => ⟨Subgroup.zpowers g.1, by rw [Nat.card_zpowers, g.2]⟩
  have two (H : Subgroup G) (hH : Nat.card H = 2) (a b : G) (ha : a ∈ H) (hb : b ∈ H)
      (a1 : a ≠ 1) (b1 : b ≠ 1) : a = b := by
    obtain ⟨x, -, hx⟩ := (Nat.card_eq_two_iff' (1 : H)).mp hH
    have ea := hx ⟨a, ha⟩ (fun h => a1 (congrArg Subtype.val h))
    have eb := hx ⟨b, hb⟩ (fun h => b1 (congrArg Subtype.val h))
    exact congrArg Subtype.val (ea.trans eb.symm)
  have ne (g : G) (h : orderOf g = 2) : g ≠ 1 := by
    rintro rfl
    simp at h
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun a b h => Subtype.ext ?_, fun H => ?_⟩)
  · have e : Subgroup.zpowers a.1 = Subgroup.zpowers b.1 := congrArg Subtype.val h
    exact two _ (f b).2 a.1 b.1 (e.le (Subgroup.mem_zpowers a.1)) (Subgroup.mem_zpowers b.1)
      (ne _ a.2) (ne _ b.2)
  · obtain ⟨x, hx, -⟩ := (Nat.card_eq_two_iff' (1 : H.1)).mp H.2
    have x1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
    have sq : (x : G) ^ 2 = 1 := by
      have : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans H.2.dvd)
      exact congrArg Subtype.val this
    have ox : orderOf (x : G) = 2 := orderOf_eq_prime sq x1
    refine ⟨⟨x, ox⟩, Subtype.ext ?_⟩
    apply SetLike.coe_injective
    apply eq_of_subset_of_ncard_le _ _ (toFinite _)
    · exact Subgroup.zpowers_le.mpr x.2
    · exact (H.2.trans (f ⟨x, ox⟩).2.symm).le

/-- The last remark, second half: the group `C₂ × C₂` has three. So the number of subgroups is not
determined by the order of the group modulo `p ^ 2 = 4`. -/
theorem fourGroup : count (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 = 3 ∧
    ¬ count (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 ≡
      count (Multiplicative (ZMod 4)) 2 [MOD 2 ^ 2] := by
  have three : count (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 = 3 := by
    have h (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
        orderOf g = 2 ↔ g ≠ 1 := by
      constructor
      · rintro h rfl
        simp at h
      · intro h
        exact orderOf_eq_prime (by revert g; decide) h
    rw [countTwo, Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rfl
  refine ⟨three, ?_⟩
  rw [three, cyclicFour]
  decide

end Arche.Lessons.Sylow.SameCountAsCyclic
