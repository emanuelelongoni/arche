import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Finite order, the finite subgroup test, and groups with finitely many subgroups
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Foundations.FiniteOrderTests

/-- `grp.foundations.finite-group-is-torsion.proof-two-powers-coincide`. Among `g^0, …, g^N` two
powers agree; multiplying by `g^(-j)` gives a positive exponent `i - j ≤ N` of `g`. -/
theorem finite_group_two_powers_coincide {G : Type*} [Group G] [Finite G] (g : G) :
    IsOfFinOrder g ∧ 0 < orderOf g ∧ orderOf g ≤ Nat.card G := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  obtain ⟨p, q, hne, hpq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card G + 1) => g ^ i.val) (by simp)
  have key : ∀ i j : ℕ, j < i → i ≤ Fintype.card G → g ^ i = g ^ j →
      IsOfFinOrder g ∧ 0 < orderOf g ∧ orderOf g ≤ Fintype.card G := by
    intro i j hji hi h
    have h1 : g ^ (i - j) = 1 := by
      rw [pow_sub g hji.le, h, mul_inv_cancel]
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.2 ⟨i - j, by omega, h1⟩
    exact ⟨hfin, hfin.orderOf_pos,
      (orderOf_le_of_pow_eq_one (by omega) h1).trans (by omega)⟩
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : p.val ≠ q.val) with h | h
  · exact key _ _ h (by omega) hpq.symm
  · exact key _ _ h (by omega) hpq

/-- `grp.foundations.finite-subgroup-test.proof-inverse-is-a-power`. Positive powers of `a ∈ H` stay
in `H`; with `n` the order of `a`, `e = a^n` and `a⁻¹ = a^(n-1)` (or `a = e`) lie in `H`. The second
part is the case of a finite `H`, where two positive powers of `a` agree and cancellation gives the
finite order. -/
theorem torsion_test_inverse_is_a_power {G : Type*} [Group G] (H : Set G) (hne : H.Nonempty)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) :
    ((∀ a ∈ H, IsOfFinOrder a) → ∃ K : Subgroup G, (K : Set G) = H) ∧
      (H.Finite → ∃ K : Subgroup G, (K : Set G) = H) := by
  have hpow : ∀ a ∈ H, ∀ k : ℕ, a ^ (k + 1) ∈ H := by
    intro a ha k
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ ha
  have main : (∀ a ∈ H, IsOfFinOrder a) → ∃ K : Subgroup G, (K : Set G) = H := by
    intro hfin
    have hone : ∀ a ∈ H, (1 : G) ∈ H := by
      intro a ha
      have h := hpow a ha (orderOf a - 1)
      rwa [Nat.sub_add_cancel (hfin a ha).orderOf_pos, pow_orderOf_eq_one] at h
    have hinv : ∀ a ∈ H, a⁻¹ ∈ H := by
      intro a ha
      have hn := (hfin a ha).orderOf_pos
      rcases Nat.lt_or_ge (orderOf a) 2 with h | h
      · have ha1 : a = 1 := orderOf_eq_one_iff.1 (by omega)
        rw [ha1, inv_one]
        exact hone a ha
      · have hleft : a ^ (orderOf a - 1) * a = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hn, pow_orderOf_eq_one]
        rw [← eq_inv_of_mul_eq_one_left hleft]
        have h' := hpow a ha (orderOf a - 2)
        rwa [show orderOf a - 2 + 1 = orderOf a - 1 by omega] at h'
    obtain ⟨a, ha⟩ := hne
    exact ⟨{ carrier := H
             mul_mem' := fun {x y} hx hy => hmul x hx y hy
             one_mem' := hone a ha
             inv_mem' := fun {x} hx => hinv x hx }, rfl⟩
  refine ⟨main, fun hH => main fun a ha => ?_⟩
  have := hH.to_subtype
  obtain ⟨p, q, hlt, hpq⟩ : ∃ p q : ℕ, p < q ∧ a ^ (p + 1) = a ^ (q + 1) := by
    obtain ⟨p, q, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨a ^ (k + 1), hpow a ha k⟩ : H))
    have h : a ^ (p + 1) = a ^ (q + 1) := congrArg Subtype.val h
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨p, q, hl, h⟩
    · exact ⟨q, p, hl, h.symm⟩
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨q - p, by omega, ?_⟩
  apply mul_left_cancel (a := a ^ (p + 1))
  rw [← pow_add, mul_one, hpq]
  congr 1
  omega

/-- `grp.foundations.finite-subgroup-test.proof-translation-injective-on-subset`. For `a ∈ H` the map
`x ↦ ax` of the finite set `H` into itself is injective, hence onto; a preimage of `a` is `e` and a
preimage of `e` is `a⁻¹`. -/
theorem finite_test_translation_injective {G : Type*} [Group G] (H : Set G) (hne : H.Nonempty)
    (hfin : H.Finite) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) :
    ∃ K : Subgroup G, (K : Set G) = H := by
  have := hfin.to_subtype
  have honto : ∀ a ∈ H, ∀ y ∈ H, ∃ x ∈ H, a * x = y := by
    intro a ha y hy
    let f : H → H := fun x => ⟨a * x.1, hmul a ha x.1 x.2⟩
    have hf : Function.Injective f := fun x z h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h : a * x.1 = a * z.1))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  have hone : ∀ a ∈ H, (1 : G) ∈ H := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := honto a ha a ha
    have hx1 : x = 1 := mul_left_cancel (hax.trans (mul_one a).symm)
    exact hx1 ▸ hx
  have hinv : ∀ a ∈ H, a⁻¹ ∈ H := by
    intro a ha
    obtain ⟨y, hy, hay⟩ := honto a ha 1 (hone a ha)
    exact eq_inv_of_mul_eq_one_right hay ▸ hy
  obtain ⟨a, ha⟩ := hne
  exact ⟨{ carrier := H
           mul_mem' := fun {x y} hx hy => hmul x hx y hy
           one_mem' := hone a ha
           inv_mem' := fun {x} hx => hinv x hx }, rfl⟩

/-- `grp.foundations.finitely-many-subgroups.proof-union-of-cyclic-subgroups`. If `g` had infinite
order, the subgroups `⟨g^m⟩` with `m ≥ 1` would be pairwise different. So every `⟨g⟩` is finite, and
`G` is the union of the finitely many subgroups that occur among them. -/
theorem finitely_many_subgroups_union_of_cyclic {G : Type*} [Group G] :
    (Finite (Subgroup G) → Finite G) ∧ (Infinite G → Infinite (Subgroup G)) := by
  have main : Finite (Subgroup G) → Finite G := by
    intro hS
    have hord : ∀ g : G, IsOfFinOrder g := by
      intro g
      by_contra hg
      have hinj := injective_zpow_iff_not_isOfFinOrder.2 hg
      have hdiff : ∀ m m' : ℕ, 1 ≤ m → m < m' →
          Subgroup.zpowers (g ^ m) ≠ Subgroup.zpowers (g ^ m') := by
        intro m m' hm hmm' h
        have hmem : g ^ m ∈ Subgroup.zpowers (g ^ m') := h ▸ Subgroup.mem_zpowers (g ^ m)
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
        have hk' : (m' : ℤ) * k = m := by
          apply hinj
          change g ^ ((m' : ℤ) * k) = g ^ (m : ℤ)
          rw [zpow_mul, zpow_natCast, zpow_natCast, hk]
        have hdvd : m' ∣ m := Int.natCast_dvd_natCast.1 ⟨k, hk'.symm⟩
        exact absurd (Nat.le_of_dvd hm hdvd) (by omega)
      have hinj' : Function.Injective fun m : ℕ => Subgroup.zpowers (g ^ (m + 1)) := by
        intro m n h
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact hdiff _ _ (by omega) (by omega : m + 1 < n + 1) h
        · exact hdiff _ _ (by omega) (by omega : n + 1 < m + 1) h.symm
      exact not_finite_iff_infinite.2 (Infinite.of_injective _ hinj') hS
    have hcyc : ∀ g : G, (Subgroup.zpowers g : Set G).Finite := fun g =>
      Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero
        ((Nat.card_zpowers g).trans_ne (hord g).orderOf_pos.ne'))
    have hunion : (Set.univ : Set G) =
        ⋃ K ∈ Set.range (Subgroup.zpowers : G → Subgroup G), (K : Set G) := by
      ext g
      simp only [Set.mem_univ, true_iff, Set.mem_iUnion]
      exact ⟨_, ⟨g, rfl⟩, Subgroup.mem_zpowers g⟩
    apply Set.finite_univ_iff.1
    rw [hunion]
    refine (Set.toFinite _).biUnion ?_
    rintro _ ⟨g, rfl⟩
    exact hcyc g
  refine ⟨main, fun hG => ?_⟩
  by_contra h
  exact not_finite_iff_infinite.2 hG (main (not_infinite_iff_finite.1 h))

end Arche.Lessons.GroupProofs.Foundations.FiniteOrderTests
