import Mathlib

namespace Arche.Lessons.Foundations.MixedSheet

open Finset Subgroup
open scoped BigOperators symmDiff

noncomputable section

variable {G : Type*}

private theorem selfInverseOfSquare [Group G] {x : G} (hx : x ^ 2 = 1) : x⁻¹ = x := by
  rwa [pow_two, mul_eq_one_iff_inv_eq] at hx

private theorem commutativeOfSquares [Group G] (square : ∀ x : G, x ^ 2 = 1) (a b : G) :
    a * b = b * a := by
  calc
    a * b = (a * b)⁻¹ := (selfInverseOfSquare (square (a * b))).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev _ _
    _ = b * a := by rw [selfInverseOfSquare (square b), selfInverseOfSquare (square a)]

private def squareSubgroup [CommGroup G] : Subgroup G where
  carrier := {x | x ^ 2 = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change (x * y) ^ 2 = 1
    rw [mul_pow, show x ^ 2 = 1 from hx, show y ^ 2 = 1 from hy, one_mul]
  inv_mem' {x} hx := by
    change (x⁻¹) ^ 2 = 1
    rw [selfInverseOfSquare hx]
    exact hx

private theorem cancelInversePairs [CommGroup G] [Fintype G] :
    (∏ x : G, x) = (by classical exact ∏ x : G, if x ^ 2 = 1 then x else 1) := by
  classical
  let T := (univ : Finset G).filter (fun x => x ^ 2 = 1)
  let rest := (univ : Finset G).filter (fun x => ¬x ^ 2 = 1)
  have cancels : (∏ x ∈ rest, x) = 1 := by
    refine Finset.prod_involution (fun a _ => a⁻¹) ?_ ?_ ?_ ?_
    · simp
    · intro a ha _ eq
      apply (Finset.mem_filter.mp ha).2
      calc
        a ^ 2 = a * a⁻¹ := by rw [eq, pow_two]
        _ = 1 := mul_inv_cancel _
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_filter.mp ha).2 (by rwa [inv_pow, inv_eq_one] at h)⟩
    · simp
  have split : (univ : Finset G) = T ∪ rest := by
    ext x
    simp [T, rest, or_not]
  have disjoint : Disjoint T rest := by
    rw [Finset.disjoint_left]
    intro a ha hr
    exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp ha).2
  rw [← Finset.prod_filter]
  exact ((congrArg (fun s : Finset G => ∏ x ∈ s, x) split).trans
    (Finset.prod_union disjoint)).trans (by rw [cancels, mul_one])

private theorem productOfSquares [CommGroup G] [Fintype G] [Fintype (squareSubgroup : Subgroup G)] :
    (∏ x : G, x) = ∏ t : (squareSubgroup : Subgroup G), (t : G) := by
  classical
  rw [cancelInversePairs, ← Finset.prod_filter]
  symm
  apply Finset.prod_nbij (fun x : (squareSubgroup : Subgroup G) => x.val)
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

private theorem pairedProduct {α M : Type*} [CommMonoid M] (s : Finset α)
    (f : α → M) (τ : α → α) (c : M)
    (closed : ∀ x ∈ s, τ x ∈ s) (inv : ∀ x ∈ s, τ (τ x) = x)
    (free : ∀ x ∈ s, τ x ≠ x) (pair : ∀ x ∈ s, f x * f (τ x) = c) :
    ∃ m, s.card = 2 * m ∧ ∏ x ∈ s, f x = c ^ m := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    obtain es | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · exact ⟨0, by simp [es]⟩
    · let orbit : Finset α := {a, τ a}
      have horbit : orbit ⊆ s := by simp [orbit, Finset.insert_subset_iff, ha, closed a ha]
      have different := free a ha
      have orbitCard : orbit.card = 2 := by simp [orbit, Ne.symm different]
      have orbitProd : (∏ x ∈ orbit, f x) = c := by
        simpa [orbit, Ne.symm different] using pair a ha
      let smaller := s \ orbit
      have smallerSub : smaller ⊆ s := Finset.sdiff_subset
      have strict : smaller ⊂ s := (Finset.ssubset_iff_subset_ne).mpr
        ⟨smallerSub, fun he => (Finset.mem_sdiff.mp (he.symm ▸ ha)).2 (by simp [orbit])⟩
      have closedSmaller (x : α) (hx : x ∈ smaller) : τ x ∈ smaller := by
        obtain ⟨hxs, hxNo⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨closed x hxs, ?_⟩
        intro h
        have h' : τ x = a ∨ τ x = τ a := by simpa [orbit] using h
        rcases h' with eq | eq
        · have e : x = τ a := (inv x hxs).symm.trans (congrArg τ eq)
          exact hxNo (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e)))
        · have e : x = a := ((inv x hxs).symm.trans (congrArg τ eq)).trans (inv a ha)
          exact hxNo (Finset.mem_insert.mpr (Or.inl e))
      obtain ⟨m, hm, hp⟩ := ih smaller strict closedSmaller
        (fun x hx => inv x (smallerSub hx)) (fun x hx => free x (smallerSub hx))
        (fun x hx => pair x (smallerSub hx))
      have count : smaller.card + orbit.card = s.card := Finset.card_sdiff_add_card_eq_card horbit
      have prod : (∏ x ∈ smaller, f x) * (∏ x ∈ orbit, f x) = ∏ x ∈ s, f x :=
        Finset.prod_sdiff horbit
      refine ⟨m + 1, by omega, ?_⟩
      rw [← prod, hp, orbitProd, pow_succ]

private theorem twoTorsionTranslation [CommGroup G] [Fintype G]
    [Fintype (squareSubgroup : Subgroup G)] (a : (squareSubgroup : Subgroup G)) (ha : a ≠ 1) :
    (∏ t : (squareSubgroup : Subgroup G), (t : G)) =
      (a : G) ^ (Fintype.card (squareSubgroup : Subgroup G) / 2) := by
  let T : Subgroup G := squareSubgroup
  have hsq (x : T) : x ^ 2 = 1 := Subtype.ext x.property
  obtain ⟨m, hm, hp⟩ := pairedProduct (univ : Finset T) (fun x => (x : G)) (fun x => a * x)
    (a : G) (fun _ _ => Finset.mem_univ _)
    (fun x _ => by rw [← mul_assoc, ← pow_two, hsq a, one_mul])
    (fun x _ h => ha (mul_right_cancel (h.trans (one_mul x).symm)))
    (fun x _ => by
      change (x : G) * ((a : G) * (x : G)) = (a : G)
      rw [mul_left_comm, ← pow_two, show (x : G) ^ 2 = 1 from x.property, mul_one])
  rw [Finset.card_univ] at hm
  rwa [hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem powByParity [Group G] (a : G) (h : a ^ 2 = 1) (m : ℕ) :
    a ^ m = if m % 2 = 0 then 1 else a := by
  conv_lhs => rw [← Nat.mod_add_div m 2]
  rw [pow_add, pow_mul, h, one_pow, mul_one]
  have hm := Nat.mod_lt m (by decide : 0 < 2)
  split_ifs with even
  · rw [even, pow_zero]
  · have odd : m % 2 = 1 := by omega
    rw [odd, pow_one]

-- grp.foundations.product-of-all-elements.proof-pair-with-inverse-then-pair-by-translation
theorem productByInversesAndTranslation [CommGroup G] [Fintype G] :
    (∀ t : G, t ≠ 1 → t ^ 2 = 1 → (∀ a : G, a ^ 2 = 1 → a = 1 ∨ a = t) →
      (∏ x : G, x) = t) ∧
    ((¬∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 ∧ (∀ a : G, a ^ 2 = 1 → a = 1 ∨ a = t)) →
      (∏ x : G, x) = 1) ∧
    (∏ x : G, x) ^ 2 = 1 := by
  classical
  let T : Subgroup G := squareSubgroup
  let : Fintype T := Fintype.ofFinite T
  have reduced : (∏ x : G, x) = ∏ t : T, (t : G) := productOfSquares
  have single (t : G) (ht : t ≠ 1) (hs : t ^ 2 = 1)
      (only : ∀ a : G, a ^ 2 = 1 → a = 1 ∨ a = t) : (∏ x : G, x) = t := by
    let u : T := ⟨t, hs⟩
    have hu : u ≠ 1 := fun e => ht (congrArg Subtype.val e)
    have all : (univ : Finset T) = {1, u} := by
      ext z
      have hz := only z.val z.property
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hz.imp (Subtype.ext ·) (Subtype.ext ·)
    rw [reduced, all, Finset.prod_insert (by simpa using hu.symm), Finset.prod_singleton]
    simp [u]
  have other : (¬∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 ∧ (∀ a : G, a ^ 2 = 1 → a = 1 ∨ a = t)) →
      (∏ x : G, x) = 1 := by
    intro hn
    by_cases nontriv : ∃ t : T, t ≠ 1
    · obtain ⟨a, ha⟩ := nontriv
      have hane : (a : G) ≠ 1 := fun e => ha (Subtype.ext e)
      have different : ∃ b : T, b ≠ 1 ∧ b ≠ a := by
        by_contra! h
        refine hn ⟨a.val, hane, a.property, fun x hx => ?_⟩
        by_cases identity : x = 1
        · exact Or.inl identity
        · exact Or.inr (congrArg Subtype.val (h ⟨x, hx⟩ (fun e => identity (congrArg Subtype.val e))))
      obtain ⟨b, hb, hab⟩ := different
      let m := Fintype.card T / 2
      have first : (∏ t : T, (t : G)) = (a : G) ^ m := twoTorsionTranslation a ha
      have second : (∏ t : T, (t : G)) = (b : G) ^ m := twoTorsionTranslation b hb
      rw [powByParity _ a.property] at first
      rw [powByParity _ b.property] at second
      by_cases even : m % 2 = 0
      · simpa [reduced, even] using first
      · exact False.elim (hab (Subtype.ext (by simpa [even] using second.symm.trans first)))
    · have all : (univ : Finset T) = {1} := by
        ext t
        have ht : t = 1 := by by_contra ne; exact nontriv ⟨t, ne⟩
        simp [ht]
      rw [reduced, all, Finset.prod_singleton]
      rfl
  refine ⟨single, other, ?_⟩
  by_cases unique : ∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 ∧ (∀ a : G, a ^ 2 = 1 → a = 1 ∨ a = t)
  · obtain ⟨t, ht, hs, hu⟩ := unique
    rw [single t ht hs hu, hs]
  · rw [other unique, one_pow]

private theorem factorialAsProductOfUnits (p : ℕ) [Fact p.Prime] :
    ((p - 1).factorial : ZMod p) = ∏ x : (ZMod p)ˣ, (x : ZMod p) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hs : (p - 1).succ = p := by omega
  calc
    ((p - 1).factorial : ZMod p) =
        ∏ a ∈ Ico 1 ((p - 1).succ), (a : ZMod p) := by
      rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod]
    _ = ∏ x : (ZMod p)ˣ, (x : ZMod p) := by
      symm
      refine Finset.prod_nbij (fun a : (ZMod p)ˣ => (a : ZMod p).val) ?_ ?_ ?_ ?_
      · intro a _
        rw [Finset.mem_Ico, hs]
        refine ⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩
        intro h
        exact a.ne_zero (ZMod.val_injective p (h.trans ZMod.val_zero.symm))
      · intro a _ b _ h
        exact Units.ext (ZMod.val_injective p h)
      · intro b hb
        obtain ⟨bpos, blt⟩ := Finset.mem_Ico.mp hb
        rw [hs] at blt
        have nz : (b : ZMod p) ≠ 0 := by
          intro h
          have e := congrArg ZMod.val h
          rw [ZMod.val_cast_of_lt blt, ZMod.val_zero] at e
          omega
        exact ⟨Units.mk0 b nz, Finset.mem_univ _, ZMod.val_cast_of_lt blt⟩
      · intro a _
        simp [ZMod.natCast_val, ZMod.cast_id]

private theorem twoRootCasesInField {F : Type*} [Field F] {x : F} (h : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have zero : (x - 1) * (x + 1) = 0 := by
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [h, sub_self]
  exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

private theorem negOneDistinct {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (-1 : (ZMod p)ˣ) ≠ 1 := by
  intro h
  have he := congrArg Units.val h
  have two : (2 : ZMod p) = 0 := by
    simpa [Units.val_neg, one_add_one_eq_two] using congrArg (fun x : ZMod p => x + 1) he.symm
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 2)
    ((ZMod.natCast_eq_zero_iff 2 p).mp two))

private theorem wilsonAtTwo : ((2 - 1).factorial : ZMod 2) = -1 := by decide

-- grp.foundations.wilson-theorem.proof-pair-residues-with-inverses
theorem wilsonByInversePairs (p : ℕ) [Fact p.Prime] :
    ((p - 1).factorial : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  by_cases htwo : p = 2
  · subst p
    exact wilsonAtTwo
  · have gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm htwo)
    have prod : (∏ x : (ZMod p)ˣ, x) = -1 :=
      productByInversesAndTranslation.1 (-1) (negOneDistinct gt) (by simp)
        (fun x hx => by
          have hx' : (x : ZMod p) ^ 2 = 1 := by exact congrArg Units.val hx
          exact (twoRootCasesInField hx').imp (Units.ext ·) (Units.ext ·))
    rw [factorialAsProductOfUnits p]
    change (∏ x : (ZMod p)ˣ, (Units.coeHom (ZMod p)) x) = -1
    rw [← map_prod, prod]
    rfl

-- grp.foundations.wilson-theorem.proof-powers-of-a-generator
theorem wilsonByGeneratorPowers (p : ℕ) [Fact p.Prime] :
    ((p - 1).factorial : ZMod p) = -1 := by
  classical
  have hp : p.Prime := Fact.out
  by_cases ht : p = 2
  · subst p
    exact wilsonAtTwo
  · have gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm ht)
    let U := (ZMod p)ˣ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
    have size : Fintype.card U = p - 1 :=
      (ZMod.card_units_eq_totient p).trans (Nat.totient_prime hp)
    let n := p - 1
    have gn : orderOf g = n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, size]
    have image : (range n).image (fun i => g ^ i) = univ := by
      rw [← gn, IsCyclic.image_range_orderOf hg]
    have inj : Set.InjOn (fun i : ℕ => g ^ i) (range n : Set ℕ) := by
      intro i hi j hj eq
      have hmod := pow_eq_pow_iff_modEq.mp eq
      rw [gn] at hmod
      exact hmod.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    have even : Even n := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two ht
      exact ⟨k, by omega⟩
    have n_eq : 2 * (n / 2) = n := by obtain ⟨j, hj⟩ := even; omega
    have positive : 0 < n / 2 := by omega
    let h := g ^ (n / 2)
    have hsq : h ^ 2 = 1 := by
      change (g ^ (n / 2)) ^ 2 = 1
      rw [← pow_mul, Nat.mul_comm, n_eq, ← gn, pow_orderOf_eq_one]
    have hne : h ≠ 1 := by
      intro e
      have hle := orderOf_le_of_pow_eq_one positive e
      rw [gn] at hle
      omega
    have hneg : h = -1 := by
      have hsq' : (h : ZMod p) ^ 2 = 1 := congrArg Units.val hsq
      rcases twoRootCasesInField hsq' with e | e
      · exact False.elim (hne (Units.ext e))
      · exact Units.ext e
    have sum : (∑ i ∈ range n, i) = (n / 2) * (n - 1) := by
      rw [Finset.sum_range_id]
      have eq : n * (n - 1) = 2 * ((n / 2) * (n - 1)) := by
        nth_rw 1 [← n_eq]
        ring
      rw [eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have odd : (n - 1) % 2 ≠ 0 := by omega
    have prod : (∏ x : U, x) = -1 := by
      rw [← image, Finset.prod_image inj, Finset.prod_pow_eq_pow_sum, sum, pow_mul]
      change h ^ (n - 1) = -1
      rw [powByParity h hsq, ite_eq_right odd, hneg]
    rw [factorialAsProductOfUnits p]
    change (∏ x : U, (Units.coeHom (ZMod p)) x) = -1
    rw [← map_prod, prod]
    rfl

-- grp.foundations.infinite-cyclic-by-subgroups.proof-look-at-one-cyclic-subgroup
theorem infiniteCyclicBySubgroups [Group G] [Infinite G] :
    IsCyclic G ↔ ∀ H : Subgroup G, H ≠ ⊥ → Nonempty (H ≃* G) := by
  constructor
  · intro hc H hn
    let : IsCyclic G := hc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
    have infinite : Infinite H := IsCyclic.infinite_of_ne_bot hn
    obtain ⟨i, hi⟩ := H.exists_zpowers_eq_of_zpowers_eq_top hg
    let a : H := ⟨g ^ i, hi ▸ mem_zpowers (g ^ i)⟩
    have top : zpowers a = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : G) ∈ zpowers (g ^ i) := by rw [hi]; exact x.property
      obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hx
      exact mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
    exact ⟨(intEquivOfZPowersEqTop a top).symm.trans (intEquivOfZPowersEqTop g hg)⟩
  · intro h
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    have nontriv : zpowers a ≠ ⊥ := by simpa [Subgroup.zpowers_eq_bot] using ha
    obtain ⟨f⟩ := h (zpowers a) nontriv
    have cyclic : IsCyclic (zpowers a) := by infer_instance
    exact f.isCyclic.mp cyclic

section Doubling

variable [CommGroup G]

private def extendSquareSubgroup (H : Subgroup G) (a : G) (ha : a ^ 2 = 1) : Subgroup G where
  carrier := (H : Set G) ∪ ((fun h => a * h) '' (H : Set G))
  one_mem' := Or.inl H.one_mem
  mul_mem' {x y} hx hy := by
    change x ∈ H ∨ (∃ h ∈ H, a * h = x) at hx
    change y ∈ H ∨ (∃ h ∈ H, a * h = y) at hy
    change x * y ∈ H ∨ (∃ h ∈ H, a * h = x * y)
    rcases hx with hx | ⟨u, hu, rfl⟩ <;> rcases hy with hy | ⟨v, hv, rfl⟩
    · exact Or.inl (H.mul_mem hx hy)
    · exact Or.inr ⟨x * v, H.mul_mem hx hv, by ac_rfl⟩
    · exact Or.inr ⟨u * y, H.mul_mem hu hy, by ac_rfl⟩
    · apply Or.inl
      have e : (a * u) * (a * v) = a ^ 2 * (u * v) := by rw [pow_two]; ac_rfl
      rw [e, ha, one_mul]
      exact H.mul_mem hu hv
  inv_mem' {x} hx := by
    change x ∈ H ∨ (∃ h ∈ H, a * h = x) at hx
    change x⁻¹ ∈ H ∨ (∃ h ∈ H, a * h = x⁻¹)
    rcases hx with hx | ⟨u, hu, rfl⟩
    · exact Or.inl (H.inv_mem hx)
    · exact Or.inr ⟨u⁻¹, H.inv_mem hu, by
        rw [mul_inv_rev, selfInverseOfSquare ha, mul_comm]⟩

private theorem cosetOutside (H : Subgroup G) {a h : G} (ha : a ∉ H) (hh : h ∈ H) :
    a * h ∉ H := by
  intro ah
  have hc := H.mul_mem ah (H.inv_mem hh)
  rw [mul_assoc, mul_inv_cancel, mul_one] at hc
  exact ha hc

-- grp.foundations.exponent-two-order.proof-each-new-generator-doubles, doubling step
theorem adjoiningDoublesCard [Finite G] (H : Subgroup G) (a : G) (ha : a ^ 2 = 1) (out : a ∉ H) :
    H < extendSquareSubgroup H a ha ∧ Nat.card (extendSquareSubgroup H a ha) = 2 * Nat.card H := by
  have proper : H < extendSquareSubgroup H a ha := by
    refine lt_of_le_of_ne (fun _ hx => Or.inl hx) ?_
    intro eq
    have mem : a ∈ extendSquareSubgroup H a ha :=
      Or.inr ⟨1, H.one_mem, mul_one a⟩
    exact out (eq.symm ▸ mem)
  have disjoint : Disjoint (H : Set G) ((fun h => a * h) '' (H : Set G)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨u, hu, rfl⟩
    exact cosetOutside H out hu h
  refine ⟨proper, ?_⟩
  change ((H : Set G) ∪ ((fun h => a * h) '' (H : Set G))).ncard = 2 * (H : Set G).ncard
  rw [Set.ncard_union_eq disjoint, Set.ncard_image_of_injective _ (fun _ _ => mul_left_cancel), two_mul]

private def subsetProduct (s : Finset G) : G := ∏ x ∈ s, x

private def subsetBasis (H : Subgroup G) (s : Finset G) : Prop :=
  (∀ a ∈ s, a ∈ H) ∧ Set.BijOn subsetProduct (s.powerset : Set (Finset G)) (H : Set G)

private theorem subsetBasisExtend [DecidableEq G] (H : Subgroup G) {s : Finset G} (hs : subsetBasis H s)
    {a : G} (ha : a ^ 2 = 1) (out : a ∉ H) :
    subsetBasis (extendSquareSubgroup H a ha) (insert a s) := by
  classical
  have hna : a ∉ s := fun h => out (hs.1 a h)
  let K := extendSquareSubgroup H a ha
  have h₀ : H ≤ K := fun _ h => Or.inl h
  have h₁ : a ∈ K := Or.inr ⟨1, H.one_mem, mul_one _⟩
  have all (x : G) (hx : x ∈ insert a s) : x ∈ K := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₁
    · exact h₀ (hs.1 _ hx)
  have old {I : Finset G} (hI : I ⊆ insert a s) (hIa : a ∉ I) : I ⊆ s :=
    fun x hx => (Finset.mem_insert.mp (hI hx)).resolve_left (fun e => hIa (e ▸ hx))
  have erase {I : Finset G} (hI : I ⊆ insert a s) : I.erase a ⊆ s :=
    fun x hx => (Finset.mem_insert.mp (hI (Finset.mem_of_mem_erase hx))).resolve_left
      (Finset.ne_of_mem_erase hx)
  have newProd {I : Finset G} (hI : a ∈ I) :
      subsetProduct I = a * subsetProduct (I.erase a) := by
    simp only [subsetProduct]
    rw [mul_comm, Finset.prod_erase_mul _ _ hI]
  refine ⟨all, ⟨?_, ?_, ?_⟩⟩
  · intro I hI
    exact K.prod_mem (fun x hx => all x (Finset.mem_powerset.mp hI hx))
  · intro I hI J hJ e
    have hIs := Finset.mem_powerset.mp hI
    have hJs := Finset.mem_powerset.mp hJ
    by_cases hIa : a ∈ I <;> by_cases hJa : a ∈ J
    · rw [newProd hIa, newProd hJa] at e
      have h := hs.2.2.1 (Finset.mem_powerset.mpr (erase hIs)) (Finset.mem_powerset.mpr (erase hJs))
        (mul_left_cancel e)
      rw [← Finset.insert_erase hIa, ← Finset.insert_erase hJa, h]
    · exfalso
      rw [newProd hIa] at e
      exact cosetOutside H out (hs.2.1 (Finset.mem_powerset.mpr (erase hIs)))
        (e.symm ▸ hs.2.1 (Finset.mem_powerset.mpr (old hJs hJa)))
    · exfalso
      rw [newProd hJa] at e
      exact cosetOutside H out (hs.2.1 (Finset.mem_powerset.mpr (erase hJs)))
        (e ▸ hs.2.1 (Finset.mem_powerset.mpr (old hIs hIa)))
    · exact hs.2.2.1 (Finset.mem_powerset.mpr (old hIs hIa)) (Finset.mem_powerset.mpr (old hJs hJa)) e
  · intro x hx
    change x ∈ H ∨ (∃ y ∈ H, a * y = x) at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · obtain ⟨I, hI, e⟩ := hs.2.2.2 hx
      exact ⟨I, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hI).trans (Finset.subset_insert _ _)), e⟩
    · obtain ⟨I, hI, e⟩ := hs.2.2.2 hy
      have hIn : a ∉ I := fun h => hna (Finset.mem_powerset.mp hI h)
      have hnew : insert a I ⊆ insert a s := by
        intro z hz
        exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hz).imp id (fun hz' => Finset.mem_powerset.mp hI hz'))
      refine ⟨insert a I, Finset.mem_powerset.mpr hnew, ?_⟩
      change ∏ x ∈ insert a I, x = a * y
      rw [Finset.prod_insert hIn, ← e]
      rfl

private theorem subsetBasisCard {H : Subgroup G} {s : Finset G} (hs : subsetBasis H s) :
    Nat.card H = 2 ^ s.card := by
  classical
  have count := hs.2.ncard_eq
  rw [Set.ncard_coe_finset, Finset.card_powerset] at count
  exact count.symm

private theorem extendToTopByDoubling [Fintype G] (square : ∀ x : G, x ^ 2 = 1) :
    ∃ s : Finset G, subsetBasis (⊤ : Subgroup G) s := by
  classical
  have reach (n : ℕ) : ∀ (H : Subgroup G) (s : Finset G), subsetBasis H s →
      Nat.card G - Nat.card H = n → ∃ t : Finset G, subsetBasis (⊤ : Subgroup G) t := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H s hs deficit
      by_cases endHere : H = ⊤
      · exact ⟨s, endHere ▸ hs⟩
      · have existsOutside : ∃ a : G, a ∉ H := by
          by_contra! h
          exact endHere (eq_top_iff.mpr (fun x _ => h x))
        obtain ⟨a, ha⟩ := existsOutside
        let K := extendSquareSubgroup H a (square a)
        have hk : H < K := (adjoiningDoublesCard H a (square a) ha).1
        have hcard := Subgroup.card_lt_of_lt hk
        have hK : Nat.card K ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.val_injective
        have less : Nat.card G - Nat.card K < n := by omega
        exact ih _ less K (insert a s) (subsetBasisExtend H hs (square a) ha) rfl
  have emptyBasis : subsetBasis (⊥ : Subgroup G) ∅ := by
    simp only [subsetBasis, Finset.notMem_empty, false_implies, implies_true, true_and,
      Finset.powerset_empty, Finset.coe_singleton, Subgroup.coe_bot]
    refine ⟨?_, ?_, ?_⟩
    · intro I hi
      have he := Set.mem_singleton_iff.mp hi
      simp [he, subsetProduct]
    · intro I hi J hj _
      exact (Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm
    · intro x hx
      exact ⟨∅, rfl, by simpa [subsetProduct] using (Set.mem_singleton_iff.mp hx).symm⟩
  exact reach _ ⊥ ∅ emptyBasis rfl

@[instance_reducible] private def commGroupFromSquares {A : Type*} [Group A] (square : ∀ x : A, x ^ 2 = 1) :
    CommGroup A :=
  { ‹Group A› with mul_comm := commutativeOfSquares square }

-- grp.foundations.exponent-two-order.proof-each-new-generator-doubles, Parts 1–3
theorem finiteSquareGroupSubsetBasis {A : Type*} [Group A] [Fintype A]
    (square : ∀ x : A, x ^ 2 = 1) :
    ∃ s : Finset A, Nat.card A = 2 ^ s.card ∧
      Set.BijOn (@subsetProduct A (commGroupFromSquares square))
        (s.powerset : Set (Finset A)) Set.univ := by
  let : CommGroup A := commGroupFromSquares square
  obtain ⟨s, hs⟩ := extendToTopByDoubling square
  refine ⟨s, ?_, ?_⟩
  · have card := subsetBasisCard hs
    rwa [Subgroup.card_top] at card
  · simpa only [Subgroup.coe_top] using hs.2

-- grp.foundations.exponent-two-order.proof-each-new-generator-doubles, Part 4
theorem multiplySubsetProductsBySymmetricDifference [DecidableEq G] (square : ∀ x : G, x ^ 2 = 1)
    (I J : Finset G) :
    subsetProduct I * subsetProduct J = subsetProduct (I ∆ J) := by
  classical
  have first := Finset.prod_inter_mul_prod_sdiff I J (fun x : G => x)
  have second := Finset.prod_inter_mul_prod_sdiff J I (fun x : G => x)
  rw [Finset.inter_comm J I] at second
  simp only [subsetProduct]
  rw [← first, ← second, Finset.symmDiff_def, Finset.prod_union]
  · have interSq : (∏ x ∈ I ∩ J, x) * (∏ x ∈ I ∩ J, x) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun x _ => by rw [← pow_two, square x])
    calc
      _ = ((∏ x ∈ I ∩ J, x) * (∏ x ∈ I ∩ J, x)) *
          ((∏ x ∈ I \ J, x) * (∏ x ∈ J \ I, x)) := by ac_rfl
      _ = _ := by rw [interSq, one_mul]
  · rw [Finset.disjoint_left]
    intro x hI hJ
    exact (Finset.mem_sdiff.mp hI).2 (Finset.mem_sdiff.mp hJ).1

-- grp.foundations.product-of-all-elements.proof-count-the-subsets-containing-a-generator
omit [CommGroup G] in
private theorem countSubsetsContaining [DecidableEq G] (s : Finset G) {a : G} (ha : a ∈ s) :
    #(s.powerset.filter (a ∈ ·)) = 2 ^ (s.card - 1) := by
  classical
  have count : #((s.erase a).powerset) = #(s.powerset.filter (a ∈ ·)) := by
    apply Finset.card_bij (fun I _ => insert a I)
    · intro I hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self _ _⟩
      exact Finset.insert_subset_iff.mpr
        ⟨ha, (Finset.mem_powerset.mp hI).trans (Finset.erase_subset _ _)⟩
    · intro I hI J hJ e
      have hi : a ∉ I := fun hz => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hI hz)
      have hj : a ∉ J := fun hz => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hJ hz)
      simpa [Finset.erase_insert hi, Finset.erase_insert hj] using congrArg (fun u => u.erase a) e
    · intro I hI
      obtain ⟨hIs, hIa⟩ := Finset.mem_filter.mp hI
      refine ⟨I.erase a, Finset.mem_powerset.mpr ?_, Finset.insert_erase hIa⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_powerset.mp hIs (Finset.mem_of_mem_erase hx)⟩
  rw [← count, Finset.card_powerset, Finset.card_erase_of_mem ha]

private theorem productThroughSubsets [Fintype G] {s : Finset G}
    (hs : subsetBasis (⊤ : Subgroup G) s) :
    (∏ x : G, x) = ∏ a ∈ s, a ^ (2 ^ (s.card - 1)) := by
  classical
  have reindex : (∏ I ∈ s.powerset, subsetProduct I) = ∏ x : G, x := by
    refine Finset.prod_nbij subsetProduct (fun _ _ => Finset.mem_univ _)
      hs.2.2.1 (fun _ _ => hs.2.2.2 (by simp)) (fun _ _ => rfl)
  rw [← reindex]
  calc
    (∏ I ∈ s.powerset, subsetProduct I) =
        ∏ I ∈ s.powerset, ∏ a ∈ s, if a ∈ I then a else 1 := by
      refine Finset.prod_congr rfl fun I hI => ?_
      rw [← Finset.prod_filter]
      congr
      ext a
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hI h, h⟩,
        fun h => (Finset.mem_filter.mp h).2⟩
    _ = ∏ a ∈ s, ∏ I ∈ s.powerset, if a ∈ I then a else 1 := Finset.prod_comm
    _ = _ := by
      refine Finset.prod_congr rfl fun a ha => ?_
      rw [← Finset.prod_filter, Finset.prod_const, countSubsetsContaining s ha]

theorem productByCountingSubsets [Fintype G] (square : ∀ x : G, x ^ 2 = 1) :
    ∃ s : Finset G, subsetBasis (⊤ : Subgroup G) s ∧
      Nat.card G = 2 ^ s.card ∧
      ((s.card = 0 ∨ 2 ≤ s.card) → (∏ x : G, x) = 1) ∧
      (∀ a : G, s = {a} → (∏ x : G, x) = a) := by
  classical
  obtain ⟨s, hs⟩ := extendToTopByDoubling square
  have size := subsetBasisCard hs
  rw [Subgroup.card_top] at size
  refine ⟨s, hs, size, ?_, ?_⟩
  · rintro (zero | ge)
    · rw [productThroughSubsets hs, Finset.card_eq_zero.mp zero, Finset.prod_empty]
    · rw [productThroughSubsets hs]
      refine Finset.prod_eq_one fun a _ => ?_
      have e : s.card - 1 = (s.card - 2) + 1 := by omega
      rw [e, pow_succ', pow_mul, square a, one_pow]
  · intro a ha
    rw [productThroughSubsets hs, ha]
    simp

end Doubling

private def relabelSubset {A B : Type*} [DecidableEq A] (s : Finset A) (t : Finset B)
    (e : s ≃ t) (I : Finset A) : Finset B :=
  (s.attach.filter fun a => a.val ∈ I).map
    (e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)

private theorem memRelabelSubset {A B : Type*} [DecidableEq A] {s : Finset A} {t : Finset B}
    (e : s ≃ t) (I : Finset A) (b : B) :
    b ∈ relabelSubset s t e I ↔ ∃ hb : b ∈ t, (e.symm ⟨b, hb⟩).val ∈ I := by
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨(e a).property, by simpa using (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨hb, ha⟩
    exact Finset.mem_map.mpr ⟨e.symm ⟨b, hb⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, ha⟩, by simp⟩

private theorem relabelSubsetOf {A B : Type*} [DecidableEq A] {s : Finset A} {t : Finset B}
    (e : s ≃ t) (I : Finset A) :
    relabelSubset s t e I ⊆ t :=
  fun b hb => ((memRelabelSubset e I b).mp hb).choose

private theorem relabelSubsetBack {A B : Type*} [DecidableEq A] [DecidableEq B]
    {s : Finset A} {t : Finset B} (e : s ≃ t) {I : Finset A} (hI : I ⊆ s) :
    relabelSubset t s e.symm (relabelSubset s t e I) = I := by
  ext a
  constructor
  · intro ha
    obtain ⟨hs, ht⟩ := (memRelabelSubset e.symm _ _).mp ha
    obtain ⟨_, hi⟩ := (memRelabelSubset e I _).mp ht
    simpa using hi
  · intro ha
    have hs := hI ha
    exact (memRelabelSubset e.symm _ _).mpr ⟨hs, (memRelabelSubset e I _).mpr
      ⟨(e ⟨a, hs⟩).property, by simpa using ha⟩⟩

private theorem relabelSubsetSymmDiff {A B : Type*} [DecidableEq A] [DecidableEq B]
    {s : Finset A} {t : Finset B} (e : s ≃ t) (I J : Finset A) :
    relabelSubset s t e (I ∆ J) = relabelSubset s t e I ∆ relabelSubset s t e J := by
  ext b
  simp only [memRelabelSubset, Finset.mem_symmDiff]
  by_cases hb : b ∈ t <;> simp [hb]

-- grp.foundations.exponent-two-order.proof-each-new-generator-doubles, isomorphism by matching names
theorem finiteSquareGroupsIsomorphicIffSameSize {A B : Type*}
    [Group A] [Group B] [Fintype A] [Fintype B]
    (squareA : ∀ a : A, a ^ 2 = 1) (squareB : ∀ b : B, b ^ 2 = 1) :
    Nonempty (A ≃* B) ↔ Nat.card A = Nat.card B := by
  classical
  constructor
  · rintro ⟨e⟩
    exact Nat.card_congr e.toEquiv
  · intro same
    let : CommGroup A := commGroupFromSquares squareA
    let : CommGroup B := commGroupFromSquares squareB
    obtain ⟨s, sizeA, basisA⟩ := finiteSquareGroupSubsetBasis squareA
    obtain ⟨t, sizeB, basisB⟩ := finiteSquareGroupSubsetBasis squareB
    have cards : s.card = t.card := by
      have eq := sizeA.symm.trans (same.trans sizeB)
      exact (pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1)) eq
    let e := Finset.equivOfCardEq cards
    let namedA := basisA.equiv.trans (Equiv.Set.univ A)
    let namedB := basisB.equiv.trans (Equiv.Set.univ B)
    let relabel : s.powerset ≃ t.powerset :=
      { toFun := fun I => ⟨relabelSubset s t e I.val, Finset.mem_powerset.mpr (relabelSubsetOf e I.val)⟩
        invFun := fun J => ⟨relabelSubset t s e.symm J.val, Finset.mem_powerset.mpr (relabelSubsetOf e.symm J.val)⟩
        left_inv := fun I => Subtype.ext (relabelSubsetBack e (Finset.mem_powerset.mp I.property))
        right_inv := fun J => Subtype.ext (relabelSubsetBack e.symm (Finset.mem_powerset.mp J.property)) }
    let fn := (namedA.symm.trans relabel).trans namedB
    refine ⟨{ toEquiv := fn, map_mul' := ?_ }⟩
    intro x y
    obtain ⟨I, rfl⟩ := namedA.surjective x
    obtain ⟨J, rfl⟩ := namedA.surjective y
    let IJ : s.powerset := ⟨I.val ∆ J.val, Finset.mem_powerset.mpr
      ((Finset.symmDiff_subset_union : I.val ∆ J.val ⊆ I.val ∪ J.val).trans (Finset.union_subset
        (Finset.mem_powerset.mp I.property) (Finset.mem_powerset.mp J.property)))⟩
    have eq : namedA I * namedA J = namedA IJ := multiplySubsetProductsBySymmetricDifference squareA I.val J.val
    rw [eq]
    change fn (namedA IJ) = fn (namedA I) * fn (namedA J)
    have applyName (K : s.powerset) :
        fn (namedA K) = subsetProduct (relabelSubset s t e K.val) := by
      change namedB (relabel (namedA.symm (namedA K))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    simp_rw [applyName]
    change subsetProduct (relabelSubset s t e (I.val ∆ J.val)) =
      subsetProduct (relabelSubset s t e I.val) * subsetProduct (relabelSubset s t e J.val)
    rw [relabelSubsetSymmDiff, multiplySubsetProductsBySymmetricDifference squareB]

-- grp.foundations.product-of-all-elements.proof-count-the-subsets-containing-a-generator
theorem productByCountingInvolutionSubsets [CommGroup G] [Fintype G] :
    ∃ k : ℕ, Nat.card (squareSubgroup : Subgroup G) = 2 ^ k ∧
      (k = 0 ∨ 2 ≤ k → (∏ x : G, x) = 1) ∧
      (k = 1 → ∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 ∧
        (∀ x : G, x ^ 2 = 1 → x = 1 ∨ x = t) ∧ (∏ x : G, x) = t) := by
  classical
  let T : Subgroup G := squareSubgroup
  let : Fintype T := Fintype.ofFinite T
  have square (x : T) : x ^ 2 = 1 := Subtype.ext x.property
  obtain ⟨s, hs, size, other, single⟩ := productByCountingSubsets square
  have reduced : (∏ x : G, x) = ∏ t : T, (t : G) := productOfSquares
  have mapped : (∏ t : T, (t : G)) = T.subtype (∏ t : T, t) := by
    rw [map_prod]
    rfl
  refine ⟨s.card, size, ?_, ?_⟩
  · intro h
    rw [reduced, mapped, other h]
    rfl
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have he : a ≠ 1 := by
      intro one
      have h_empty : (∅ : Finset T) ∈ (s.powerset : Set (Finset T)) :=
        Finset.mem_powerset.mpr (Finset.empty_subset _)
      have h_single : ({a} : Finset T) ∈ (s.powerset : Set (Finset T)) :=
        Finset.mem_powerset.mpr (by rw [ha])
      have eq : subsetProduct (∅ : Finset T) = subsetProduct ({a} : Finset T) := by
        simp [subsetProduct, one]
      have empty := hs.2.2.1 h_empty h_single eq
      exact Finset.notMem_empty a (empty.symm ▸ Finset.mem_singleton_self a)
    refine ⟨a.val, fun e => he (Subtype.ext e), a.property, ?_, ?_⟩
    · intro x hx
      let x' : T := ⟨x, hx⟩
      obtain ⟨I, hi, he⟩ := hs.2.2.2 (Subgroup.mem_top x')
      have sub : I ⊆ {a} := ha ▸ Finset.mem_powerset.mp hi
      have which : I = ∅ ∨ I = {a} := by
        by_cases hIa : a ∈ I
        · exact Or.inr (Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hIa))
        · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
            (fun b hb => hIa (by rwa [← Finset.mem_singleton.mp (sub hb)])))
      rcases which with rfl | rfl
      · exact Or.inl (by simpa [subsetProduct, x'] using (congrArg Subtype.val he).symm)
      · exact Or.inr (by simpa [subsetProduct, x'] using (congrArg Subtype.val he).symm)
    · rw [reduced, mapped, single a ha]
      rfl

-- grp.foundations.eg-products-of-all-elements
theorem productsInFourGroups :
    (∑ x : ZMod 6, x) = 3 ∧
    (∏ x : Multiplicative (ZMod 2 × ZMod 2), x) = 1 ∧
    (1 * 3 * 5 * 7 : ZMod 8) = 1 ∧
    (∏ i ∈ Ico (1 : ℕ) 7, (i : ZMod 7)) = 6 ∧
    (2 * 4 : ZMod 7) = 1 ∧ (3 * 5 : ZMod 7) = 1 := by decide

private def adjoining (a : ZMod 24) (s : Finset (ZMod 24)) : Finset (ZMod 24) :=
  s ∪ (s.image (a * ·))

-- grp.foundations.eg-exponent-two-group-of-order-eight
theorem unitSubgroupsModuloTwentyFour :
    let H₀ : Finset (ZMod 24) := {1}
    let H₁ := adjoining 5 H₀
    let H₂ := adjoining 7 H₁
    let H₃ := adjoining 13 H₂
    H₁ = {1, 5} ∧ H₂ = {1, 5, 7, 11} ∧ H₃ = {1, 5, 7, 11, 13, 17, 19, 23} ∧
    (∀ x ∈ H₃, x ^ 2 = 1) ∧ (∏ x ∈ H₃, x) = (5 * 7 * 13 : ZMod 24) ^ 4 ∧
    (5 * 7 * 13 : ZMod 24) ^ 4 = 1 := by decide

private def s3Cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def s3Factors : List (Equiv.Perm (Fin 3)) :=
  [1, s3Cycle, s3Cycle ^ 2, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]

-- grp.foundations.eg-product-in-s3-depends-on-the-order, products in the two displayed orders
theorem productsInS3DependOnOrder :
    s3Factors.prod = Equiv.swap 0 2 ∧
    ([1, s3Cycle, s3Cycle ^ 2, Equiv.swap 0 2, Equiv.swap 0 1, Equiv.swap 1 2] :
      List (Equiv.Perm (Fin 3))).prod = Equiv.swap 0 1 := by
  constructor <;> ext x <;> fin_cases x <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem s3ProductDistribution :
    let products := s3Factors.permutations'.map List.prod
    products.length = 720 ∧
    (products.filter (· == Equiv.swap 0 1)).length = 240 ∧
    (products.filter (· == Equiv.swap 0 2)).length = 240 ∧
    (products.filter (· == Equiv.swap 1 2)).length = 240 := by
  decide

-- grp.foundations.false-wilson-for-composite
theorem compositeWilsonWitnesses :
    ((4 - 1).factorial : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ -1 ∧
    ((6 - 1).factorial : ZMod 6) = 0 ∧ (0 : ZMod 6) ≠ -1 := by decide

theorem compositeFactorialFailsWilson (n : ℕ) (hn : 2 ≤ n) (notPrime : ¬n.Prime) :
    ((n - 1).factorial : ZMod n) ≠ -1 := by
  have hn1 : n ≠ 1 := by omega
  obtain ⟨p, hp, pdvd⟩ := Nat.exists_prime_and_dvd hn1
  have less : p ≤ n - 1 := by
    have le := Nat.le_of_dvd (by omega : 0 < n) pdvd
    have ne : p ≠ n := fun h => notPrime (h ▸ hp)
    omega
  let : NeZero n := ⟨by omega⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let reduce : ZMod n →+* ZMod p := ZMod.castHom pdvd (ZMod p)
  intro h
  have red := congrArg reduce h
  have fac : p ∣ (n - 1).factorial := Nat.dvd_factorial hp.pos less
  have zero : ((n - 1).factorial : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr fac
  rw [map_natCast, map_neg, map_one, zero] at red
  let : Fact p.Prime := ⟨hp⟩
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) red.symm

private def unitriangular (x y z : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![1, x, z; 0, 1, y; 0, 0, 1]

-- grp.foundations.false-exponent-three-abelian
theorem unitriangularMultiplication (x y z x' y' z' : ZMod 3) :
    unitriangular x y z * unitriangular x' y' z' =
      unitriangular (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitriangular, Matrix.mul_apply, Fin.sum_univ_three, add_comm, add_assoc]

theorem unitriangularAllCubesOne (x y z : ZMod 3) : unitriangular x y z ^ 3 = 1 := by
  change unitriangular x y z ^ (2 + 1) = 1
  rw [pow_succ, pow_two, unitriangularMultiplication, unitriangularMultiplication]
  have hchar : (3 : ZMod 3) = 0 := by decide
  have hx : x + x + x = 0 := by linear_combination x * hchar
  have hy : y + y + y = 0 := by linear_combination y * hchar
  have hz : z + z + x * y + z + (x + x) * y = 0 := by
    linear_combination (z + x * y) * hchar
  rw [hx, hy, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitriangular]

theorem unitriangularNoncommuting :
    unitriangular 1 0 0 * unitriangular 0 1 0 ≠ unitriangular 0 1 0 * unitriangular 1 0 0 := by
  simp only [unitriangularMultiplication]
  intro e
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 3) => M 0 2) e
  exact (by decide : (1 : ZMod 3) ≠ 0) h

-- grp.foundations.false-exponent-four-abelian
theorem dihedralAndQuaternionFourthPowerWitnesses :
    (∀ x : DihedralGroup 4, x ^ 4 = 1) ∧
    (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 ∧
    (∀ x : QuaternionGroup 2, x ^ 4 = 1) ∧
    (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
  decide

theorem fourthPowerWitnessMinimality {A : Type*} [Group A] [Fintype A]
    (squareSquare : ∀ a : A, a ^ 4 = 1) (small : Nat.card A < 8) :
    ∀ x y : A, x * y = y * x := by
  by_cases hasFour : ∃ a : A, orderOf a = 4
  · obtain ⟨a, ha⟩ := hasFour
    have d : 4 ∣ Nat.card A := ha ▸ orderOf_dvd_natCard a
    have size : Nat.card A = 4 := by
      obtain ⟨k, hk⟩ := d
      have positive : 0 < Nat.card A := Nat.card_pos
      omega
    let : IsCyclic A := isCyclic_of_orderOf_eq_card a (ha.trans size.symm)
    exact (IsCyclic.commGroup (α := A)).mul_comm
  · have divisor (k : ℕ) (hk : k ∣ 4) (hne : k ≠ 4) : k ∣ 2 := by
      have table : ∀ c : Fin 5, (c.val ∣ 4) → c.val ≠ 4 → c.val ∣ 2 := by decide
      exact table ⟨k, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 4) hk)⟩ hk hne
    refine commutativeOfSquares fun x => ?_
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact divisor _ (orderOf_dvd_of_pow_eq_one (squareSquare x)) (fun h => hasFour ⟨x, h⟩)

theorem unitriangularCount :
    (Set.range (fun t : ZMod 3 × ZMod 3 × ZMod 3 => unitriangular t.1 t.2.1 t.2.2)).ncard = 27 := by
  let f (t : ZMod 3 × ZMod 3 × ZMod 3) := unitriangular t.1 t.2.1 t.2.2
  have inj : Function.Injective f := by
    intro x y he
    exact Prod.ext (congrArg (fun M => M 0 1) he)
      (Prod.ext (congrArg (fun M => M 1 2) he) (congrArg (fun M => M 0 2) he))
  change (Set.range f).ncard = 27
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, ZMod.card]

theorem cubicWitnessMinimality {A : Type*} [Group A] [Fintype A]
    (cube : ∀ a : A, a ^ 3 = 1) (small : Nat.card A < 27) :
    ∀ x y : A, x * y = y * x := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have pgroup : IsPGroup 3 A := fun x => ⟨1, by simpa using cube x⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp pgroup
  have kle : k ≤ 2 := by
    by_contra! h
    have le : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [← hk] at le
    omega
  interval_cases k
  · have size : Nat.card A = 1 := by simpa using hk
    have le : Nat.card A ≤ orderOf (1 : A) := by rw [size, orderOf_one]
    have cyclic := isCyclic_of_card_le_orderOf (1 : A) le
    let : IsCyclic A := cyclic
    exact (IsCyclic.commGroup (α := A)).mul_comm
  · have size : Nat.card A = 3 := by simpa using hk
    have hd : 3 ∣ Nat.card A := by rw [size]
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 hd
    let : IsCyclic A := isCyclic_of_orderOf_eq_card x (hx.trans size.symm)
    exact (IsCyclic.commGroup (α := A)).mul_comm
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq hk).is_comm.comm

end
section ExerciseChecks

section

open Finset Subgroup

private def exerciseTable : Fin 8 → Fin 8 → Fin 8 :=
  ![![1, 3, 0, 2, 5, 6, 7, 4], ![3, 2, 1, 0, 6, 7, 4, 5], ![0, 1, 2, 3, 4, 5, 6, 7],
    ![2, 0, 3, 1, 7, 4, 5, 6], ![5, 6, 4, 7, 2, 0, 1, 3], ![6, 7, 5, 4, 0, 1, 3, 2],
    ![7, 4, 6, 5, 1, 3, 2, 0], ![4, 5, 7, 6, 3, 2, 0, 1]]

private def exerciseTablePow (a : Fin 8) : ℕ → Fin 8
  | 0 => 2
  | n + 1 => exerciseTable (exerciseTablePow a n) a

private def exerciseTableResidues : Fin 8 → ℕ := ![7, 4, 1, 13, 11, 2, 14, 8]

private def exerciseTableUnit (a : Fin 8) : (ZMod 15)ˣ :=
  ZMod.unitOfCoprime (exerciseTableResidues a) ((by decide : ∀ i : Fin 8,
    (exerciseTableResidues i).Coprime 15) a)

-- x.grp.foundations.mixed-sheet.01, the table is indexed by p,q,r,s,t,u,v,w.
theorem exerciseIdentityInversesAndCommutativity :
    (∀ a : Fin 8, exerciseTable a 2 = a ∧ exerciseTable 2 a = a) ∧
    (∀ a : Fin 8, exerciseTable a (![3, 1, 2, 0, 4, 7, 6, 5] a) = 2) ∧
    (∀ a b : Fin 8, exerciseTable a b = exerciseTable b a) := by decide

private def exerciseExpectedOrder : Fin 8 → ℕ := ![4, 2, 1, 4, 2, 4, 2, 4]

theorem exerciseTableOrders {G : Type*} [Group G] (label : Fin 8 ≃ G)
    (table : ∀ a b, label a * label b = label (exerciseTable a b)) :
    ∀ a, orderOf (label a) = exerciseExpectedOrder a := by
  have one : label 2 = 1 := by
    apply mul_right_cancel (b := label 2)
    rw [one_mul, table, show exerciseTable 2 2 = 2 by decide]
  have power (i : Fin 8) (n : ℕ) : label i ^ n = label (exerciseTablePow i n) := by
    induction n with
    | zero => rw [pow_zero]; exact one.symm
    | succ n ih => rw [pow_succ, ih, table]; rfl
  have positive : ∀ a, 0 < exerciseExpectedOrder a := by decide
  have main : ∀ a, exerciseTablePow a (exerciseExpectedOrder a) = 2 := by decide
  have noEarlier : ∀ (a : Fin 8) (k : Fin 4),
      k.val < exerciseExpectedOrder a → 0 < k.val → exerciseTablePow a k.val ≠ 2 := by decide
  intro i
  apply (orderOf_eq_iff (positive i)).mpr
  constructor
  · rw [power, main i, one]
  · intro j hj hj0 eq
    rw [power, ← one] at eq
    have le : ∀ a, exerciseExpectedOrder a ≤ 4 := by decide
    exact noEarlier i ⟨j, hj.trans_le (le i)⟩ hj hj0 (label.injective eq)

theorem exercisePairedPowersDescribeBothTables :
    (([(1, 0), (2, 0), (0, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1)] :
      List (ℕ × ℕ)).map (fun (i, j) => exerciseTable (exerciseTablePow 0 i) (exerciseTablePow 4 j))) =
        [0, 1, 2, 3, 4, 5, 6, 7] ∧
    (([(1, 0), (2, 0), (0, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1)] :
      List (ℕ × ℕ)).map (fun (i, j) => ((7 : ZMod 15) ^ i) * (11 ^ j))) =
        [7, 4, 1, 13, 11, 2, 14, 8] := by decide

noncomputable def exerciseTableUnitIsomorphism {G : Type*} [Group G] (label : Fin 8 ≃ G)
    (table : ∀ a b, label a * label b = label (exerciseTable a b)) : G ≃* (ZMod 15)ˣ := by
  let f := exerciseTableUnit ∘ label.symm
  have injResidue : Function.Injective exerciseTableResidues := by decide
  have inj : Function.Injective exerciseTableUnit := by
    intro a b same
    have values := congrArg (fun x : (ZMod 15)ˣ => (x.val : ZMod 15).val) same
    have small : ∀ a, exerciseTableResidues a < 15 := by decide
    simp [exerciseTableUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (small _)] at values
    exact injResidue values
  have count : Fintype.card (Fin 8) = Fintype.card (ZMod 15)ˣ := by
    rw [ZMod.card_units_eq_totient, Fintype.card_fin]
    decide
  have bij : Function.Bijective f :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, count⟩).comp label.symm.bijective
  refine { Equiv.ofBijective f bij with map_mul' := ?_ }
  intro x y
  obtain ⟨i, rfl⟩ := label.surjective x
  obtain ⟨j, rfl⟩ := label.surjective y
  change exerciseTableUnit (label.symm (label i * label j)) =
    exerciseTableUnit (label.symm (label i)) * exerciseTableUnit (label.symm (label j))
  rw [table, label.symm_apply_apply, label.symm_apply_apply, label.symm_apply_apply]
  have preserves : ∀ i j, exerciseTableUnit (exerciseTable i j) =
    exerciseTableUnit i * exerciseTableUnit j := by decide
  exact preserves i j

-- x.grp.foundations.mixed-sheet.02(a,b,c,f)
theorem exerciseSquaresGiveCommutativity {M : Type*} [Monoid M] (squares : ∀ x : M, x * x = 1)
    (a b : M) : a * b = b * a := by
  calc
    a * b = a * ((a * b) * (a * b)) * b := by rw [squares, mul_one]
    _ = (a * a) * (b * a) * (b * b) := by simp [mul_assoc]
    _ = b * a := by rw [squares a, squares b, one_mul, mul_one]

theorem exerciseOrderEightPower {G : Type*} [Group G] (g : G) (hg : orderOf g = 20) :
    orderOf (g ^ 8) = 5 := by
  have finite : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
  rw [IsOfFinOrder.orderOf_pow _ _ finite, hg]
  decide

theorem exerciseUnionOfIntegerMultiples :
    (4 : ℤ) ∣ 4 ∧ (6 : ℤ) ∣ 6 ∧ ¬ (((4 : ℤ) ∣ 4 + 6) ∨ (6 : ℤ) ∣ 4 + 6) := by decide

theorem exerciseCyclicUnitPowerTables :
    (List.range 6).map (fun k => (3 : ZMod 7) ^ (k + 1)) = [3, 2, 6, 4, 5, 1] ∧
    (List.range 6).map (fun k => (2 : ZMod 9) ^ (k + 1)) = [2, 4, 8, 7, 5, 1] := by decide

-- x.grp.foundations.mixed-sheet.02(d), embed both generators in a common cyclic subgroup.
theorem exerciseTwoRationalGenerators (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    IsAddCyclic (AddSubgroup.closure ({(a : ℚ) / b, (c : ℚ) / d} : Set ℚ)) := by
  let z : ℚ := 1 / ((b : ℚ) * d)
  let H := AddSubgroup.zmultiples z
  let : IsAddCyclic H := AddSubgroup.isAddCyclic_zmultiples z
  apply AddSubgroup.isAddCyclic_of_le (H' := H)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [AddSubgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨a * d, ?_⟩
    change (a * d : ℤ) • (1 / ((b : ℚ) * d)) = (a : ℚ) / b
    rw [zsmul_eq_mul]
    push_cast
    field_simp
  · apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨c * b, ?_⟩
    change (c * b : ℤ) • (1 / ((b : ℚ) * d)) = (c : ℚ) / d
    rw [zsmul_eq_mul]
    push_cast
    field_simp

-- x.grp.foundations.mixed-sheet.02(g), all proper subgroup cardinalities of S3.
theorem exerciseProperSubgroupsOfS3 (H : Subgroup (Equiv.Perm (Fin 3))) (proper : H ≠ ⊤) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
  have full : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have divide := Subgroup.card_subgroup_dvd_card H
  rw [full] at divide
  have ne : Nat.card H ≠ 6 := fun h => proper (Subgroup.eq_top_of_card_eq H (h.trans full.symm))
  have bound : Nat.card H ≤ 6 := Nat.le_of_dvd (by decide) divide
  have positive : 0 < Nat.card H := Nat.card_pos
  interval_cases h : Nat.card H <;> first | decide | contradiction

-- x.grp.foundations.mixed-sheet.02(i), two reflections compose to a translation.
private def exerciseIntegerReflection (c : ℤ) : Equiv.Perm ℤ where
  toFun x := c - x
  invFun x := c - x
  left_inv := by intro x; change c - (c - x) = x; omega
  right_inv := by intro x; change c - (c - x) = x; omega

private theorem exerciseReflectionsOrderTwo (c : ℤ) : orderOf (exerciseIntegerReflection c) = 2 := by
  apply (orderOf_eq_iff (by decide)).mpr
  constructor
  · ext x
    change _ = x
    rw [pow_two, Equiv.Perm.mul_apply]
    change c - (c - x) = x
    omega
  · intro j hj hp eq
    have j1 : j = 1 := by omega
    rw [j1, pow_one] at eq
    have eq1 : c - 0 = 0 := congrArg (fun f : Equiv.Perm ℤ => f 0) eq
    have eq2 : c - 1 = 1 := congrArg (fun f : Equiv.Perm ℤ => f 1) eq
    omega

theorem exerciseProductOfReflectionsInfinite :
    let a := exerciseIntegerReflection 0
    let b := exerciseIntegerReflection 1
    orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = 0 := by
  dsimp only
  refine ⟨exerciseReflectionsOrderTwo 0, exerciseReflectionsOrderTwo 1, ?_⟩
  let t := exerciseIntegerReflection 0 * exerciseIntegerReflection 1
  have action (n : ℕ) (x : ℤ) : (t ^ n) x = x - n := by
    induction n generalizing x with
    | zero => rw [pow_zero]; simp
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      change 0 - (1 - x) - n = x - (n + 1 : ℕ)
      omega
  apply orderOf_eq_zero_iff'.mpr
  intro n hn eq
  have fixed : (t ^ n) 0 = (0 : ℤ) := congrArg (fun f : Equiv.Perm ℤ => f 0) eq
  rw [action] at fixed
  omega

-- x.grp.foundations.mixed-sheet.02(h), all nonzero representatives count exactly at primes.
theorem exerciseTotientCountsAllNonzero (n : ℕ) (hn : 2 ≤ n) :
    n.totient = n - 1 ↔ n.Prime := by
  let full := (range n).erase 0
  let selected := (range n).filter (n.Coprime ·)
  have fsize : full.card = n - 1 :=
    (Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))).trans (by rw [Finset.card_range])
  have ssize : selected.card = n.totient := (Nat.totient_eq_card_coprime n).symm
  have sub : selected ⊆ full := by
    intro k hk
    have ⟨bound, cp⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_erase.mpr ⟨?_, bound⟩
    rintro rfl
    simp at cp
    omega
  constructor
  · intro eq
    have same : selected = full := Finset.eq_of_subset_of_card_le sub (by rw [fsize, ssize, eq])
    apply Nat.prime_def_lt.mpr
    refine ⟨hn, ?_⟩
    intro d bound dvd
    have pos := Nat.pos_of_dvd_of_pos dvd (show 0 < n by omega)
    have mem : d ∈ selected := same.symm ▸
      Finset.mem_erase.mpr ⟨pos.ne', Finset.mem_range.mpr bound⟩
    have cop : n.gcd d = 1 := (Finset.mem_filter.mp mem).2
    exact (Nat.gcd_eq_right dvd).symm.trans cop
  · intro pn
    have same : selected = full := le_antisymm sub (by
      intro k hk
      obtain ⟨neq, bound⟩ := Finset.mem_erase.mp hk
      refine Finset.mem_filter.mpr ⟨bound, pn.coprime_iff_not_dvd.mpr ?_⟩
      intro dv
      exact (not_le_of_gt (Finset.mem_range.mp bound)) (Nat.le_of_dvd (Nat.pos_of_ne_zero neq) dv))
    rw [← ssize, same, fsize]

-- x.grp.foundations.mixed-sheet.02(j), match the divisor labels by the two exponents.
private def exerciseDivisorLabel (p : ℕ) (i : Fin 3 × Fin 2) : ℕ :=
  p ^ (i.1 : ℕ) * 5 ^ (i.2 : ℕ)

theorem exerciseDivisorPosetsTwentyAndFortyFive :
    ((univ : Finset (Fin 3 × Fin 2)).image (exerciseDivisorLabel 2) = (20 : ℕ).divisors) ∧
    ((univ : Finset (Fin 3 × Fin 2)).image (exerciseDivisorLabel 3) = (45 : ℕ).divisors) ∧
    Function.Injective (exerciseDivisorLabel 2) ∧ Function.Injective (exerciseDivisorLabel 3) ∧
    (∀ i j : Fin 3 × Fin 2,
      (exerciseDivisorLabel 2 i ∣ exerciseDivisorLabel 2 j) ↔ i.1 ≤ j.1 ∧ i.2 ≤ j.2) ∧
    (∀ i j : Fin 3 × Fin 2,
      (exerciseDivisorLabel 3 i ∣ exerciseDivisorLabel 3 j) ↔ i.1 ≤ j.1 ∧ i.2 ≤ j.2) := by
  decide

-- x.grp.foundations.mixed-sheet.02(e), the numerical obstruction from the cyclic-subgroup count.
theorem exerciseThreeIsNotATotientMultiple : ¬ (4 : ℕ).totient ∣ 3 := by decide

-- x.grp.foundations.mixed-sheet.03
theorem exerciseCommonRootsTen {G : Type*} [Group G] (x : G) :
    x ^ 50 = 1 ∧ x ^ 20 = 1 ↔ x ^ 10 = 1 := by
  constructor
  · rintro ⟨fifty, twenty⟩
    have forty : x ^ 40 = 1 := by
      rw [show (40 : ℕ) = 20 * 2 by decide, pow_mul, twenty, one_pow]
    have eq : x ^ 10 * x ^ 40 = 1 := by rwa [← pow_add]
    rwa [forty, mul_one] at eq
  · intro ten
    refine ⟨?_, ?_⟩
    · rw [show (50 : ℕ) = 10 * 5 by decide, pow_mul, ten, one_pow]
    · rw [show (20 : ℕ) = 10 * 2 by decide, pow_mul, ten, one_pow]

set_option maxRecDepth 8192 in
theorem exerciseCountsInCyclicThousand :
    Nat.gcd 50 1000 - Nat.gcd 10 1000 = 40 ∧
    (25 : ℕ).totient + (50 : ℕ).totient = 40 ∧
    Nat.totient 40 = Nat.totient 8 * Nat.totient 5 ∧ Nat.totient 40 = 16 ∧
    (1000 : ℕ).divisors.card = 16 ∧ 1000 / Nat.gcd 1000 48 = 125 ∧
    (1000 : ℕ).divisors.filter (fun d => 125 ∣ d) = {125, 250, 500, 1000} := by decide

-- x.grp.foundations.mixed-sheet.04
theorem exerciseConjugateAfterCancelling {G : Type*} [Group G] (a b c : G) (eq : a * b = c * a) :
    b = a⁻¹ * c * a ∧ (b = c ↔ a * c = c * a) := by
  have h : b = a⁻¹ * c * a := calc
    b = a⁻¹ * (a * b) := by simp
    _ = a⁻¹ * c * a := by rw [eq, mul_assoc]
  refine ⟨h, ?_⟩
  constructor
  · intro bc
    rwa [bc] at eq
  · intro commute
    exact mul_left_cancel (eq.trans commute.symm)

theorem exerciseConjugateWitness :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c := b⁻¹
    a * b = c * a ∧ b ≠ c ∧ a * b * a⁻¹ = c := by decide

-- x.grp.foundations.mixed-sheet.05(a), the four-element multiplication table.
theorem exerciseUniqueFourElementSubgroup {G : Type*} [Group G]
    (squares : ∀ x : G, x * x = 1) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    ∃! H : Subgroup G, Nat.card H = 4 ∧ a ∈ H ∧ b ∈ H := by
  let S : Set G := {a * b, b, a, 1}
  have abOne : a * b ≠ 1 := by
    intro eq
    exact hab (mul_left_cancel ((squares a).trans eq.symm))
  have abA : a * b ≠ a := by
    intro eq
    exact hb (mul_left_cancel (eq.trans (mul_one a).symm))
  have abB : a * b ≠ b := by
    intro eq
    exact ha (mul_right_cancel (eq.trans (one_mul b).symm))
  have swap : b * a = a * b := (exerciseSquaresGiveCommutativity squares a b).symm
  have aAB : a * (a * b) = b := by rw [← mul_assoc, squares, one_mul]
  have ABa : a * b * a = b := by rw [mul_assoc, swap, aAB]
  have ABb : a * b * b = a := by rw [mul_assoc, squares, mul_one]
  have bAB : b * (a * b) = a := by rw [← mul_assoc, swap, ABb]
  have closed (x y : G) (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [squares, ABa, ABb, bAB, aAB, swap]
  let H : Subgroup G :=
    { carrier := S
      one_mem' := by simp [S]
      mul_mem' := closed _ _
      inv_mem' := fun {x} hx => by
        have same : x⁻¹ = x := by
          apply mul_left_cancel (a := x)
          simp [squares]
        rwa [same] }
  have card : Nat.card H = 4 := by
    have d1 : a ∉ ({1} : Set G) := by simpa using ha
    have d2 : b ∉ ({a, 1} : Set G) := by simp [hab.symm, hb]
    have d3 : a * b ∉ ({b, a, 1} : Set G) := by simp [abB, abA, abOne]
    change S.ncard = 4
    rw [show S = insert (a * b) (insert b (insert a ({1} : Set G))) by rfl,
      Set.ncard_insert_of_notMem d3 (by toFinite_tac),
      Set.ncard_insert_of_notMem d2 (by toFinite_tac),
      Set.ncard_insert_of_notMem d1 (by toFinite_tac), Set.ncard_singleton]
  refine ⟨H, ⟨card, by simp [H, S], by simp [H, S]⟩, ?_⟩
  rintro K ⟨size, ka, kb⟩
  have sub : (H : Set G) ⊆ K := by
    intro x hx
    change x ∈ S at hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact K.mul_mem ka kb
    · exact kb
    · exact ka
    · exact K.one_mem
  have fK : (K : Set G).Finite := by
    let : Finite K := Nat.finite_of_card_ne_zero (size.symm ▸ (by decide : (4 : ℕ) ≠ 0))
    exact Set.toFinite _
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le sub
    (by change Nat.card K ≤ Nat.card H; rw [card, size]) fK).symm

-- x.grp.foundations.mixed-sheet.05(b), the numbers in the two counts.
theorem exerciseFourElementDoubleCountArithmetic (n : ℕ) (fibres : Nat.choose 15 2 = 3 * n) :
    n = 35 := by
  rw [show Nat.choose 15 2 = 105 by decide] at fibres
  omega

-- x.grp.foundations.mixed-sheet.06, verify the displayed intermediate residues.
theorem exerciseProductsAndSums :
    (28 : ZMod 29) * 27 = 2 ∧
    (Nat.factorial 28 : ZMod 29) = -1 ∧ (Nat.factorial 26 : ZMod 29) = 14 ∧
    ([1, 5, 7, 11, 13, 17] : List (ZMod 18)).map (· ^ 2) = [1, 7, 13, 13, 7, 1] ∧
    ([1, 5, 7, 11, 13, 17] : List (ZMod 18)).prod = 17 ∧
    ([1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] : List (ZMod 21)).filter (· ^ 2 = 1) =
      [1, 8, 13, 20] ∧
    ([1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] : List (ZMod 21)).prod = 1 ∧
    ((List.range 10).map (fun k => (k : ZMod 10))).sum = 5 ∧
    ((List.range 15).map (fun k => (k : ZMod 15))).sum = 0 ∧
    (((Finset.Icc 1 12 : Finset ℕ)).image (fun k : ℕ => (k : ZMod 13) ^ 2)) = {1, 3, 4, 9, 10, 12} ∧
    (3 : ZMod 13) * 9 = 1 ∧ (4 : ZMod 13) * 10 = 1 := by decide

-- x.grp.foundations.mixed-sheet.05(b), count incidences of unordered pairs with four-element subgroups.
theorem exerciseThirtyFiveSubgroups {G : Type*} [Group G] [Fintype G]
    (squares : ∀ x : G, x * x = 1) (size : Fintype.card G = 16) :
    (by classical
        let : Fintype (Subgroup G) := Fintype.ofFinite _
        exact (univ.filter (fun H : Subgroup G => Nat.card H = 4)).card) = 35 := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let elems := (univ : Finset G).erase 1
  let X := elems.powersetCard 2
  let C := (univ : Finset (Subgroup G)).filter (fun H : Subgroup G => Nat.card H = 4)
  let I : Finset (Finset G × Subgroup G) :=
    (X ×ˢ C).filter (fun (s, H) => (s : Set G) ⊆ (H : Set G))
  have projectX : Set.MapsTo Prod.fst (I : Set (Finset G × Subgroup G)) (X : Set (Finset G)) := by
    intro x h
    exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1).1
  have projectC : Set.MapsTo Prod.snd (I : Set (Finset G × Subgroup G)) (C : Set (Subgroup G)) := by
    intro x h
    exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1).2
  have fibreX (s : Finset G) (hs : s ∈ X) :
      (I.filter (fun item => item.1 = s)).card = 1 := by
    have ⟨inc, hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨a, b, ne, hr⟩ := Finset.card_eq_two.mp hcard
    have ma : a ∈ s := by simp [hr]
    have mb : b ∈ s := by simp [hr]
    have hneA := (Finset.mem_erase.mp (inc ma)).1
    have hneB := (Finset.mem_erase.mp (inc mb)).1
    obtain ⟨H, hH, only⟩ := exerciseUniqueFourElementSubgroup squares hneA hneB ne
    rw [Finset.card_eq_one]
    refine ⟨(s, H), ?_⟩
    ext item
    rcases item with ⟨u, J⟩
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, jC⟩, sub⟩, rfl⟩
      have j4 : Nat.card J = 4 := (Finset.mem_filter.mp jC).2
      have aJ : a ∈ J := sub (by simp [hr])
      have bJ : b ∈ J := sub (by simp [hr])
      exact ⟨rfl, only J ⟨j4, aJ, bJ⟩⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨⟨hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH.1⟩⟩, ?_⟩, rfl⟩
      rw [hr]
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
        using hH.2
  have fibreC (H : Subgroup G) (hH : H ∈ C) :
      (I.filter (fun item => item.2 = H)).card = 3 := by
    let W := (univ.filter (fun x : G => x ∈ H)).erase 1
    have WH : W.card = 3 := by
      have sizeH : Nat.card H = 4 := (Finset.mem_filter.mp hH).2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at sizeH
      rw [Finset.card_erase_of_mem (by simp [H.one_mem]), sizeH]
    have eq : I.filter (fun item => item.2 = H) =
        (W.powersetCard 2).image (fun s => (s, H)) := by
      ext item
      rcases item with ⟨s, K⟩
      simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hs, _⟩, sub⟩, rfl⟩
        have ⟨inc, hcard⟩ := Finset.mem_powersetCard.mp hs
        refine ⟨s, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, rfl, rfl⟩
        intro x hx
        refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (inc hx)).1, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub hx⟩
      · rintro ⟨u, hu, rfl, rfl⟩
        have ⟨inc, hcard⟩ := Finset.mem_powersetCard.mp hu
        refine ⟨⟨⟨Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, hH⟩, ?_⟩, rfl⟩
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (inc hx)).1, Finset.mem_univ _⟩
        · intro x hx
          exact (Finset.mem_filter.mp (Finset.mem_erase.mp (inc hx)).2).2
    rw [eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_powersetCard, WH]
    decide
  have xCard : X.card = Nat.choose 15 2 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, size]
  have first : I.card = Nat.choose 15 2 := by
    rw [Finset.card_eq_sum_card_fiberwise projectX, ← xCard]
    calc
      _ = ∑ _ ∈ X, (1 : ℕ) := Finset.sum_congr rfl fibreX
      _ = _ := by simp
  have second : I.card = 3 * C.card := by
    rw [Finset.card_eq_sum_card_fiberwise projectC]
    calc
      _ = ∑ _ ∈ C, (3 : ℕ) := Finset.sum_congr rfl fibreC
      _ = _ := by simp [Nat.mul_comm]
  exact exerciseFourElementDoubleCountArithmetic C.card (first.symm.trans second)

end

section

-- x.grp.foundations.mixed-sheet.06(a), remove the last two factors from Wilson's congruence.
theorem exerciseFactorialTwentySixByWilson : (Nat.factorial 26 : ZMod 29) = 14 := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have split : (Nat.factorial 28 : ZMod 29) =
      (28 : ZMod 29) * 27 * (Nat.factorial 26 : ZMod 29) := by
    have factors : Nat.factorial 28 = 28 * (27 * Nat.factorial 26) := by
      exact (Nat.factorial_succ 27).trans (congrArg (28 * ·) (Nat.factorial_succ 26))
    rw [factors]
    push_cast
    ring
  have tail : (28 : ZMod 29) * 27 = 2 := by decide
  have total : (Nat.factorial 28 : ZMod 29) = -1 := wilsonByInversePairs 29
  rw [split, tail] at total
  apply mul_left_cancel₀ (a := (2 : ZMod 29)) (by decide)
  exact total.trans (by decide : (2 : ZMod 29) * 14 = -1).symm

-- x.grp.foundations.mixed-sheet.06(b), locate the involutions and apply the product theorem.
theorem exerciseUnitProductsEighteenAndTwentyOne :
    (∏ x : (ZMod 18)ˣ, x) = -1 ∧ (∏ x : (ZMod 21)ˣ, x) = 1 := by
  have eig : ∀ a : ZMod 18, a ^ 2 = 1 → a = 1 ∨ a = -1 := by decide
  constructor
  · apply productByInversesAndTranslation.1 (-1) (by decide) (by simp)
    intro a ha
    have h : (a : ZMod 18) ^ 2 = 1 := congrArg Units.val ha
    exact (eig (a : ZMod 18) h).imp Units.ext Units.ext
  · apply productByInversesAndTranslation.2.1
    rintro ⟨t, _, _, unique⟩
    let x : (ZMod 21)ˣ := ZMod.unitOfCoprime 8 (by decide)
    have xSq : x ^ 2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      decide
    have left := (unique x xSq).resolve_left (by decide)
    have right := (unique (-1) (by simp)).resolve_left (by decide)
    have ne : x ≠ -1 := by decide
    exact ne (left.trans right.symm)

end

section

open Finset Subgroup
open AddSubgroup
open scoped BigOperators

-- x.grp.foundations.mixed-sheet.07
theorem ninetySubgroupsByDivisibility :
    let A := zmultiples (12 : ZMod 90)
    let B := zmultiples (50 : ZMod 90)
    Nat.card A = 15 ∧ Nat.card B = 9 ∧
    A ⊔ B = zmultiples (2 : ZMod 90) ∧ Nat.card (A ⊔ B : AddSubgroup (ZMod 90)) = 45 ∧
    A ⊓ B = zmultiples (30 : ZMod 90) ∧ Nat.card (A ⊓ B : AddSubgroup (ZMod 90)) = 3 := by
  intro A B
  let J := zmultiples (2 : ZMod 90)
  let I := zmultiples (30 : ZMod 90)
  have size (a : ℕ) : Nat.card (zmultiples (a : ZMod 90)) = 90 / (90 : ℕ).gcd a := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe a (by decide)]
  have ha : Nat.card A = 15 := size 12
  have hb : Nat.card B = 9 := size 50
  have hj : Nat.card J = 45 := size 2
  have hi : Nat.card I = 3 := size 30
  have j : A ⊔ B = J := by
    apply le_antisymm
    · apply sup_le
      · rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, ha, hj]; decide
      · rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, hb, hj]; decide
    · rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, hj]
      have da : 15 ∣ Nat.card (A ⊔ B : AddSubgroup (ZMod 90)) :=
        ha ▸ (IsAddCyclic.addSubgroup_le_iff_card_dvd.mp (le_sup_left : A ≤ A ⊔ B))
      have db : 9 ∣ Nat.card (A ⊔ B : AddSubgroup (ZMod 90)) :=
        hb ▸ (IsAddCyclic.addSubgroup_le_iff_card_dvd.mp (le_sup_right : B ≤ A ⊔ B))
      exact Nat.lcm_dvd da db
  have i : A ⊓ B = I := by
    apply le_antisymm
    · rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, hi]
      have da : Nat.card (A ⊓ B : AddSubgroup (ZMod 90)) ∣ 15 :=
        ha ▸ (IsAddCyclic.addSubgroup_le_iff_card_dvd.mp (inf_le_left : A ⊓ B ≤ A))
      have db : Nat.card (A ⊓ B : AddSubgroup (ZMod 90)) ∣ 9 :=
        hb ▸ (IsAddCyclic.addSubgroup_le_iff_card_dvd.mp (inf_le_right : A ⊓ B ≤ B))
      exact Nat.dvd_gcd da db
    · apply le_inf
      · rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, hi, ha]; decide
      · rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, hi, hb]; decide
  exact ⟨ha, hb, j, j.symm ▸ hj, i, i.symm ▸ hi⟩

theorem ninetyDivisorAndMaximalSubgroupLists :
    (90 : ℕ).divisors.card = 12 ∧
    ((90 : ℕ).divisors.filter (fun d => 3 ∣ d)) = {3, 6, 9, 15, 18, 30, 45, 90} ∧
    ((90 : ℕ).divisors.filter (fun d => Nat.Prime (90 / d))) = {18, 30, 45} := by
  decide

-- x.grp.foundations.mixed-sheet.08
structure MixedParityInt where
  val : ℤ
  deriving DecidableEq

private def mixedParitySign (a : ℤ) : ℤ := if a % 2 = 0 then 1 else -1

private theorem mixedParitySignProduct (a b : ℤ) :
    mixedParitySign (a + mixedParitySign a * b) = mixedParitySign a * mixedParitySign b := by
  unfold mixedParitySign
  by_cases a0 : a % 2 = 0 <;> by_cases b0 : b % 2 = 0 <;> simp [a0, b0] <;> omega

private theorem mixedParityInverseParity (a : ℤ) :
    mixedParitySign (-(mixedParitySign a * a)) = mixedParitySign a := by
  unfold mixedParitySign
  by_cases h : a % 2 = 0 <;> simp [h]

instance : Group MixedParityInt where
  mul a b := ⟨a.val + mixedParitySign a.val * b.val⟩
  one := ⟨0⟩
  inv a := ⟨-(mixedParitySign a.val * a.val)⟩
  mul_assoc a b c := by
    apply congrArg MixedParityInt.mk
    change a.val + mixedParitySign a.val * b.val +
        mixedParitySign (a.val + mixedParitySign a.val * b.val) * c.val =
      a.val + mixedParitySign a.val * (b.val + mixedParitySign b.val * c.val)
    rw [mixedParitySignProduct]
    ring
  one_mul a := by
    apply congrArg MixedParityInt.mk
    change 0 + mixedParitySign 0 * a.val = a.val
    simp [mixedParitySign]
  mul_one a := by
    apply congrArg MixedParityInt.mk
    change a.val + mixedParitySign a.val * 0 = a.val
    ring
  inv_mul_cancel a := by
    apply congrArg MixedParityInt.mk
    change -(mixedParitySign a.val * a.val) +
        mixedParitySign (-(mixedParitySign a.val * a.val)) * a.val = 0
    rw [mixedParityInverseParity]
    ring

private theorem mixedParityEvenInverse (a : MixedParityInt) (h : a.val % 2 = 0) :
    a⁻¹ = ⟨-a.val⟩ := by
  apply congrArg MixedParityInt.mk
  simp [mixedParitySign, h]

private theorem mixedParityOddSquare (a : MixedParityInt) (h : a.val % 2 ≠ 0) :
    a * a = 1 := by
  apply congrArg MixedParityInt.mk
  simp [mixedParitySign, h]

private theorem mixedParityEvenPowers (a : MixedParityInt) (h : a.val % 2 = 0) :
    ∀ k : ℕ, a ^ k = ⟨(k : ℤ) * a.val⟩ := by
  intro k
  induction k with
  | zero => change (⟨0⟩ : MixedParityInt) = ⟨(0 : ℤ) * _⟩; rw [zero_mul]
  | succ k ih =>
    rw [pow_succ', ih]
    apply congrArg MixedParityInt.mk
    change a.val + mixedParitySign a.val * ((k : ℤ) * a.val) = ((k + 1 : ℕ) : ℤ) * a.val
    simp [mixedParitySign, h]
    ring

theorem mixedParityLawIsNotAbelian : (⟨1⟩ : MixedParityInt) * ⟨2⟩ ≠ ⟨2⟩ * ⟨1⟩ := by decide

theorem mixedParityElementOrders (a : MixedParityInt) :
    (a.val = 0 → orderOf a = 1) ∧
      (a.val % 2 ≠ 0 → orderOf a = 2) ∧
      (a.val ≠ 0 ∧ a.val % 2 = 0 → orderOf a = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases a with ⟨a⟩
    change a = 0 → _
    rintro rfl
    exact orderOf_one
  · intro h
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have nonid : a ≠ 1 := by
      intro he
      apply h
      rw [he]
      decide
    exact orderOf_eq_prime (by rw [pow_two, mixedParityOddSquare a h]) nonid
  · rintro ⟨h0, hh⟩
    apply orderOf_eq_zero_iff.mpr
    intro finite
    obtain ⟨k, kp, hz⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
    rw [mixedParityEvenPowers a hh] at hz
    have he := congrArg MixedParityInt.val hz
    change (k : ℤ) * a.val = 0 at he
    rcases mul_eq_zero.mp he with hz | hz
    · exact kp.ne' (by exact_mod_cast hz)
    · exact h0 hz

theorem mixedParityTorsionNotClosed : IsOfFinOrder (⟨1⟩ : MixedParityInt) ∧
    IsOfFinOrder (⟨3⟩ : MixedParityInt) ∧ ¬ IsOfFinOrder ((⟨1⟩ : MixedParityInt) * ⟨3⟩) := by
  rw [← orderOf_pos_iff, ← orderOf_pos_iff, ← orderOf_pos_iff]
  rw [(mixedParityElementOrders ⟨1⟩).2.1 (by decide), (mixedParityElementOrders ⟨3⟩).2.1 (by decide)]
  have e : (⟨1⟩ : MixedParityInt) * ⟨3⟩ = ⟨-2⟩ := by decide
  rw [e, (mixedParityElementOrders ⟨-2⟩).2.2 (by decide)]
  decide

theorem mixedParityGeneratedByOneAndThree :
    Subgroup.closure ({⟨1⟩, ⟨3⟩} : Set MixedParityInt) = ⊤ := by
  apply top_le_iff.mp
  intro a _
  let H := Subgroup.closure ({⟨1⟩, ⟨3⟩} : Set MixedParityInt)
  have one : (⟨1⟩ : MixedParityInt) ∈ H := Subgroup.subset_closure (by simp)
  have three : (⟨3⟩ : MixedParityInt) ∈ H := Subgroup.subset_closure (by simp)
  have two : (⟨2⟩ : MixedParityInt) ∈ H := by
    have e : (⟨3⟩ : MixedParityInt) * ⟨1⟩ = ⟨2⟩ := by decide
    exact e ▸ H.mul_mem three one
  have allEven (k : ℤ) : (⟨k * 2⟩ : MixedParityInt) ∈ H := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact (mixedParityEvenPowers ⟨2⟩ (by decide) n) ▸ H.pow_mem two n
    · have hpos : (⟨(n : ℤ) * 2⟩ : MixedParityInt) ∈ H :=
        (mixedParityEvenPowers ⟨2⟩ (by decide) n) ▸ H.pow_mem two n
      have e := mixedParityEvenInverse ⟨(n : ℤ) * 2⟩ (by change ((n : ℤ) * 2) % 2 = 0; omega)
      have := e ▸ H.inv_mem hpos
      simpa only [neg_mul] using this
  rcases a with ⟨a⟩
  by_cases he : a % 2 = 0
  · have eq : a / 2 * 2 = a := by omega
    exact eq ▸ allEven (a / 2)
  · have eq : a / 2 * 2 = a - 1 := by omega
    have oddStep : (⟨a - 1⟩ : MixedParityInt) * ⟨1⟩ = ⟨a⟩ := by
      apply congrArg MixedParityInt.mk
      change a - 1 + mixedParitySign (a - 1) * 1 = a
      rw [mixedParitySign, ite_eq_left (by omega)]
      omega
    exact oddStep ▸ H.mul_mem (eq ▸ allEven (a / 2)) one

-- x.grp.foundations.mixed-sheet.11
theorem orderTwelveByExcludingProperDivisors {G : Type*} [Group G] {a b : G}
    (commute : Commute a b) (ha : orderOf a = 4) (hb : orderOf b = 6) :
    orderOf (a * b) = 12 := by
  have period (x : G) {n : ℕ} (h : orderOf x ∣ n) : x ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp h
  have h4 : (a * b) ^ 4 ≠ 1 := by
    intro he
    rw [commute.mul_pow, period a (by rw [ha]), one_mul] at he
    have d := orderOf_dvd_of_pow_eq_one he
    rw [hb] at d
    exact (by decide : ¬ (6 : ℕ) ∣ 4) d
  have h6 : (a * b) ^ 6 ≠ 1 := by
    intro he
    rw [commute.mul_pow, period b (by rw [hb]), mul_one] at he
    have d := orderOf_dvd_of_pow_eq_one he
    rw [ha] at d
    exact (by decide : ¬ (4 : ℕ) ∣ 6) d
  have hd : orderOf (a * b) ∣ 12 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [commute.mul_pow, period a (by rw [ha]; decide), period b (by rw [hb]; decide), mul_one]
  have proper (k : Fin 13) : (k : ℕ) ∣ 12 → (k : ℕ) = 12 ∨ (k : ℕ) ∣ 4 ∨ (k : ℕ) ∣ 6 := by
    revert k
    decide
  have bounds := proper ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
  rcases bounds with h | h | h
  · exact h
  · exact (h4 (period _ h)).elim
  · exact (h6 (period _ h)).elim

theorem orderFourAndSixCanShareANonzeroPower :
    addOrderOf (3 : ZMod 12) = 4 ∧ addOrderOf (2 : ZMod 12) = 6 ∧
    (2 : ℕ) • (3 : ZMod 12) = 3 • (2 : ZMod 12) ∧
    (2 : ℕ) • (3 : ZMod 12) ≠ 0 := by
  change addOrderOf ((3 : ℕ) : ZMod 12) = 4 ∧ addOrderOf ((2 : ℕ) : ZMod 12) = 6 ∧ _
  rw [ZMod.addOrderOf_coe _ (by decide), ZMod.addOrderOf_coe _ (by decide)]
  decide

end

section

open Finset Subgroup
open scoped BigOperators

-- x.grp.foundations.mixed-sheet.09
private theorem mixedSubgroupOrderCount {G : Type*} [Group G] [Fintype G]
    {H : Subgroup G} (hc : IsCyclic H) {d : ℕ} (cardH : Nat.card H = d) :
    (by classical exact #{x : G | x ∈ H ∧ orderOf x = d}) = d.totient := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let : IsCyclic H := hc
  have hd : Fintype.card H = d := by rw [← Nat.card_eq_fintype_card, cardH]
  have count := IsCyclic.card_orderOf_eq_totient (α := H) (show d ∣ Fintype.card H from hd.symm ▸ dvd_rfl)
  rw [← count]
  symm
  apply Finset.card_bij (fun h _ => h.val)
  · intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.property,
      (Subgroup.orderOf_coe h).trans (Finset.mem_filter.mp hh).2⟩
  · intro x _ y _ heq
    exact Subtype.ext heq
  · intro x hx
    obtain ⟨hxH, hxord⟩ := (Finset.mem_filter.mp hx).2
    let xH : H := ⟨x, hxH⟩
    exact ⟨xH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Subgroup.orderOf_coe xH).symm.trans hxord⟩, rfl⟩

theorem mixedUniqueSubgroupOrderBySorting {G : Type*} [Group G] [Fintype G]
    (unique : ∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K) :
    ∃ g : G, zpowers g = ⊤ := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let n := Fintype.card G
  let N (d : ℕ) := #{x : G | orderOf x = d}
  let C (d : ℕ) := (univ : Finset (Subgroup G)).filter (fun H : Subgroup G => Nat.card H = d ∧ IsCyclic H)
  have byGenerator (d : ℕ) : N d = d.totient * (C d).card := by
    have maps : Set.MapsTo zpowers (↑(univ.filter fun x : G => orderOf x = d)) (↑(C d) : Set (Subgroup G)) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, isCyclic_zpowers x⟩
      rw [Nat.card_zpowers]
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have fibre (H : Subgroup G) (hH : H ∈ C d) :
        #{x : G | orderOf x = d ∧ zpowers x = H} = d.totient := by
      have ⟨hd, hc⟩ := (Finset.mem_filter.mp hH).2
      have same : (univ.filter (fun x : G => orderOf x = d ∧ zpowers x = H)) =
          univ.filter (fun x : G => x ∈ H ∧ orderOf x = d) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨dx, eq⟩
          exact ⟨eq ▸ mem_zpowers x, dx⟩
        · rintro ⟨xh, dx⟩
          exact ⟨dx, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr xh) (by rw [Nat.card_zpowers, dx, hd])⟩
      rw [same]
      exact mixedSubgroupOrderCount hc hd
    change #(univ.filter fun x : G => orderOf x = d) = _
    rw [Finset.card_eq_sum_card_fiberwise maps]
    simp only [Finset.filter_filter]
    calc
      _ = ∑ _H ∈ C d, d.totient := Finset.sum_congr rfl fibre
      _ = _ := by simp [Nat.mul_comm]
  have bound (d : ℕ) : N d ≤ d.totient := by
    have atMostOne : (C d).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro H hH K hK
      exact unique H K ((Finset.mem_filter.mp hH).2.1.trans (Finset.mem_filter.mp hK).2.1.symm)
    rw [byGenerator]
    simpa using Nat.mul_le_mul_left d.totient atMostOne
  have hn : 0 < n := Fintype.card_pos
  have partition : n = ∑ d ∈ n.divisors, N d := by
    simpa [n, N] using
      Finset.card_eq_sum_card_fiberwise (f := orderOf) (s := (univ : Finset G)) (t := n.divisors)
        (fun _ _ => Nat.mem_divisors.mpr ⟨orderOf_dvd_card, hn.ne'⟩)
  have count (d : ℕ) (hd : d ∈ n.divisors) : N d = d.totient := by
    by_contra neq
    have strict := Finset.sum_lt_sum (s := n.divisors) (fun d _ => bound d)
      ⟨d, hd, lt_of_le_of_ne (bound d) neq⟩
    rw [← partition, Nat.sum_totient] at strict
    exact Nat.lt_irrefl n strict
  have pos : 0 < N n := by
    rw [count n (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)]
    exact Nat.totient_pos.mpr hn
  obtain ⟨a, ha⟩ := Finset.card_pos.mp pos
  use a
  apply (Subgroup.card_eq_iff_eq_top (H := zpowers a)).mp
  rw [Nat.card_zpowers, Nat.card_eq_fintype_card]
  exact (Finset.mem_filter.mp ha).2

-- x.grp.foundations.mixed-sheet.10
theorem mixedProductPairFibreCount {G : Type*} [Group G] [Finite G] (d : ℕ) :
    Nat.card {p : G × G // orderOf (p.1 * p.2) = d} =
      Nat.card G * Nat.card {z : G // orderOf z = d} := by
  let pairs : {p : G × G // orderOf (p.1 * p.2) = d} ≃ G × {z : G // orderOf z = d} :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.1 * p.val.2, p.property⟩⟩
      invFun := fun p => ⟨(p.1, p.1⁻¹ * p.2.val), by simpa using p.2.property⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (by simp))
      right_inv := fun p => Prod.ext rfl (Subtype.ext (by simp)) }
  rw [Nat.card_congr pairs, Nat.card_prod]

theorem mixedCyclicProductPairFibreCount {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    (d : ℕ) (hd : d ∣ Fintype.card G) :
    Nat.card {p : G × G // orderOf (p.1 * p.2) = d} = Fintype.card G * d.totient := by
  classical
  rw [mixedProductPairFibreCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient hd]

theorem mixedCyclicGeneratorPowerCriterion {G : Type*} [Group G] [Finite G] (g : G)
    (hg : zpowers g = ⊤) (k : ℕ) : zpowers (g ^ k) = ⊤ ↔ (orderOf g).Coprime k := by
  have hn : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ← orderOf_eq_card_of_zpowers_eq_top hg, orderOf_pow]
  change orderOf g / (orderOf g).gcd k = orderOf g ↔ (orderOf g).gcd k = 1
  constructor
  · intro he
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf g) k)
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_left hn (h.trans (Nat.mul_one _).symm)
  · intro h
    rw [h, Nat.div_one]

private def mixedGoodGeneratorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p =>
    n.Coprime p.1 ∧ n.Coprime p.2 ∧ n.Coprime (p.1 + p.2))

theorem mixedGeneratorPairsConcreteCounts :
    (mixedGoodGeneratorPairs 7).card = 30 ∧ (mixedGoodGeneratorPairs 12).card = 0 ∧
    (mixedGoodGeneratorPairs 3) = {(1, 1), (2, 2)} ∧
    (mixedGoodGeneratorPairs 5).card = 12 ∧ (mixedGoodGeneratorPairs 15).card = 24 := by
  decide

theorem mixedGeneratorResiduePairsExistIffOdd (n : ℕ) :
    (∃ u v : ℕ, n.Coprime u ∧ n.Coprime v ∧ n.Coprime (u + v)) ↔ Odd n := by
  constructor
  · rintro ⟨u, v, hu, hv, hsum⟩
    by_contra h
    have even : Even n := Nat.not_odd_iff_even.mp h
    have two : 2 ∣ n := even_iff_two_dvd.mp even
    have uodd : Odd u := Nat.coprime_two_left.mp (hu.coprime_dvd_left two)
    have vodd : Odd v := Nat.coprime_two_left.mp (hv.coprime_dvd_left two)
    have sumodd : Odd (u + v) := Nat.coprime_two_left.mp (hsum.coprime_dvd_left two)
    exact (Nat.not_odd_iff_even.mpr (uodd.add_odd vodd)) sumodd
  · intro h
    exact ⟨1, 1, Nat.coprime_one_right n, Nat.coprime_one_right n, Nat.coprime_two_right.mpr h⟩

-- x.grp.foundations.mixed-sheet.12 (a)
theorem mixedInfiniteExponentFourWitness :
    Infinite (ℕ → DihedralGroup 4) ∧ (∀ x : ℕ → DihedralGroup 4, x ^ 4 = 1) ∧
    (∃ x y : ℕ → DihedralGroup 4, x * y ≠ y * x) := by
  let r : DihedralGroup 4 := DihedralGroup.r 1
  let s : DihedralGroup 4 := DihedralGroup.sr 0
  have unequal : r ≠ 1 := by decide
  have injection : Function.Injective (fun n (i : ℕ) => if i = n then r else 1) := by
    intro n m h
    by_contra different
    have eq := congrFun h n
    simp [different] at eq
    exact unequal eq
  refine ⟨Infinite.of_injective _ injection, ?_, ?_⟩
  · have each : ∀ g : DihedralGroup 4, g ^ 4 = 1 := by decide
    intro x
    funext i
    exact each (x i)
  · refine ⟨fun _ => r, fun _ => s, ?_⟩
    intro equal
    have h : r * s = s * r := congrFun equal 0
    exact (by decide : r * s ≠ s * r) h

private abbrev MixedElementaryNine := ZMod 3 × ZMod 3

private theorem mixedElementaryNineThreeSmul (x : MixedElementaryNine) : (3 : ℕ) • x = 0 := by
  revert x
  decide

private theorem mixedElementaryNineIndependentPair (x y : MixedElementaryNine) (hx : x ≠ 0)
    (hy : ∀ t : ZMod 3, t • x ≠ y) :
    Function.Injective (fun p : ZMod 3 × ZMod 3 => p.1 • x + p.2 • y) := by
  intro ⟨i, j⟩ ⟨i', j'⟩ eq
  change i • x + j • y = i' • x + j' • y at eq
  have move : (j - j') • y = (i' - i) • x := by
    simp only [sub_smul]
    abel_nf
    exact (by
      have := congrArg (fun z : MixedElementaryNine => z - i • x - j' • y) eq
      abel_nf at this
      abel_nf
      simpa only [add_comm] using this)
  have jj : j = j' := by
    by_contra neq
    have nonzero : j - j' ≠ 0 := sub_ne_zero.mpr neq
    have h := congrArg (fun z : MixedElementaryNine => (j - j')⁻¹ • z) move
    change (j - j')⁻¹ • ((j - j') • y) = (j - j')⁻¹ • ((i' - i) • x) at h
    rw [smul_smul, smul_smul, inv_mul_cancel₀ nonzero, one_smul] at h
    exact hy _ h.symm
  have ii : i = i' := by
    have ii' : i • x = i' • x := add_right_cancel (by simpa only [jj] using eq)
    have hz : (i - i') • x = 0 := by rw [sub_smul, ii', sub_self]
    have hi := (smul_eq_zero.mp hz).resolve_right hx
    exact sub_eq_zero.mp hi
  exact Prod.ext ii jj

private theorem mixedScalarMultiplesAreInt (x : MixedElementaryNine) (t : ZMod 3) :
    t • x = (t.val : ℤ) • x := by
  apply Prod.ext
  · simp [zsmul_eq_mul, smul_eq_mul]
  · simp [zsmul_eq_mul, smul_eq_mul]

theorem mixedElementaryNineAllProperSubgroupsCyclic (H : AddSubgroup MixedElementaryNine)
    (proper : H ≠ ⊤) : IsAddCyclic H := by
  classical
  by_cases zero : ∀ x : MixedElementaryNine, x ∈ H → x = 0
  · have eq : H = ⊥ := le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (zero x hx)) bot_le
    rw [eq]
    infer_instance
  · push Not at zero
    obtain ⟨x, hx, hnz⟩ := zero
    have all (y : MixedElementaryNine) (hy : y ∈ H) : ∃ t : ZMod 3, t • x = y := by
      by_contra none
      push Not at none
      let f (p : MixedElementaryNine) := p.1 • x + p.2 • y
      have injective : Function.Injective f := mixedElementaryNineIndependentPair x y hnz none
      have onto := (Finite.injective_iff_surjective (f := f)).mp injective
      apply proper
      apply top_le_iff.mp
      intro z _
      obtain ⟨⟨a, b⟩, rfl⟩ := onto z
      change a • x + b • y ∈ H
      rw [mixedScalarMultiplesAreInt, mixedScalarMultiplesAreInt]
      exact H.add_mem (H.zsmul_mem hx _) (H.zsmul_mem hy _)
    have eq : H = AddSubgroup.zmultiples x := by
      refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr hx)
      intro y hy
      obtain ⟨t, rfl⟩ := all y hy
      rw [mixedScalarMultiplesAreInt]
      exact (AddSubgroup.zmultiples x).zsmul_mem (AddSubgroup.mem_zmultiples x) _
    rw [eq]
    infer_instance

theorem mixedElementaryNineOrders :
    Fintype.card MixedElementaryNine = 9 ∧
    (∀ x : MixedElementaryNine, x ≠ 0 → addOrderOf x = 3) ∧ ¬ IsAddCyclic MixedElementaryNine := by
  have cardinal : Fintype.card MixedElementaryNine = 9 := by decide
  refine ⟨cardinal, ?_, ?_⟩
  · intro x hx
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact addOrderOf_eq_prime (mixedElementaryNineThreeSmul x) hx
  · intro cyc
    let : IsAddCyclic MixedElementaryNine := cyc
    obtain ⟨x, hx⟩ := isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp cyc
    have d := addOrderOf_dvd_of_nsmul_eq_zero (mixedElementaryNineThreeSmul x)
    rw [hx, Nat.card_eq_fintype_card, cardinal] at d
    exact (by decide : ¬ (9 : ℕ) ∣ 3) d

private structure MixedHeisenbergCoordinates where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
  deriving DecidableEq

private instance : Group MixedHeisenbergCoordinates where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩
  one := ⟨0, 0, 0⟩
  mul_assoc a b c := by
    change MixedHeisenbergCoordinates.mk ((a.x + b.x) + c.x) ((a.y + b.y) + c.y)
        (a.z + b.z + a.x*b.y + c.z + (a.x+b.x)*c.y) =
      MixedHeisenbergCoordinates.mk (a.x + (b.x + c.x)) (a.y + (b.y + c.y))
        (a.z + (b.z + c.z + b.x*c.y) + a.x*(b.y+c.y))
    simp only [MixedHeisenbergCoordinates.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  one_mul := by
    rintro ⟨x,y,z⟩
    change MixedHeisenbergCoordinates.mk (0 + x) (0 + y) (0 + z + 0*y) = _
    simp
  mul_one := by
    rintro ⟨x,y,z⟩
    change MixedHeisenbergCoordinates.mk (x + 0) (y + 0) (z + 0 + x*0) = _
    simp
  inv_mul_cancel := by
    rintro ⟨x,y,z⟩
    change MixedHeisenbergCoordinates.mk (-x + x) (-y + y) ((-z + x*y) + z + (-x)*y) = ⟨0,0,0⟩
    congr 1 <;> ring

private theorem mixedHeisenbergCubeIsOne (h : MixedHeisenbergCoordinates) : h ^ 3 = 1 := by
  rcases h with ⟨x, y, z⟩
  revert x y z
  decide

private theorem mixedModTwoTriple (x : ZMod 2) : (3 : ℕ) • x = x := by
  revert x
  decide

theorem mixedNonAbelianCubeLawWitness :
    let G := MixedHeisenbergCoordinates × Multiplicative (ZMod 2)
    (∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) ∧ (∃ a : G, a ^ 3 ≠ 1) ∧
      (∃ a b : G, a * b ≠ b * a) := by
  intro G
  have cube (a : MixedHeisenbergCoordinates × Multiplicative (ZMod 2)) : a ^ 3 = (1, a.2) := by
    apply Prod.ext
    · exact mixedHeisenbergCubeIsOne a.1
    · exact congrArg Multiplicative.ofAdd (mixedModTwoTriple a.2.toAdd)
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    change (a * b) ^ (3 : ℕ) = a ^ (3 : ℕ) * b ^ (3 : ℕ)
    rw [cube (a * b), cube a, cube b]
    exact Prod.ext (one_mul 1).symm rfl
  · exact ⟨⟨1, Multiplicative.ofAdd 1⟩, by decide⟩
  · exact ⟨(⟨1, 0, 0⟩, 1), (⟨0, 1, 0⟩, 1), by decide⟩

end

section

open Finset Subgroup

private def mixedFiniteSubgroupCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S =>
    1 ∈ S ∧ ∀ x y : G, x ∈ S → y ∈ S → x * y⁻¹ ∈ S

private theorem mixedSubgroupsHaveTheseCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup G) = (mixedFiniteSubgroupCarriers G).card := by
  classical
  let carrierOf (H : Subgroup G) : {S // S ∈ mixedFiniteSubgroupCarriers G} :=
    ⟨univ.filter (fun x => x ∈ H), by
      rw [mixedFiniteSubgroupCarriers, mem_filter]
      refine ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, H.one_mem⟩
      · intro x y hx hy
        exact mem_filter.mpr ⟨mem_univ _,
          H.mul_mem (mem_filter.mp hx).2 (H.inv_mem (mem_filter.mp hy).2)⟩⟩
  let back (S : {S // S ∈ mixedFiniteSubgroupCarriers G}) : Subgroup G :=
    Subgroup.ofDiv (S.val : Set G) ⟨1, (mem_filter.mp S.property).2.1⟩
      (by
        intro x hx y hy
        change x * y⁻¹ ∈ S.val
        exact (mem_filter.mp S.property).2.2 x y hx hy)
  let carriers : Subgroup G ≃ {S // S ∈ mixedFiniteSubgroupCarriers G} :=
    ⟨carrierOf, back, fun H => by ext x; change x ∈ univ.filter (fun x => x ∈ H) ↔ x ∈ H; simp,
      fun S => by
        apply Subtype.ext
        apply Finset.ext
        intro x
        change x ∈ univ.filter (fun z => z ∈ back S) ↔ x ∈ S.val
        simp only [mem_filter, mem_univ, true_and]
        rfl⟩
  rw [Nat.card_congr carriers, Nat.card_eq_fintype_card, Fintype.card_coe]

private abbrev MixedElementaryNineGroup := Multiplicative (ZMod 3 × ZMod 3)
private abbrev MixedSymmetricThreeGroup := Equiv.Perm (Fin 3)

-- x.grp.foundations.mixed-sheet.12 (c)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem mixedEqualSubgroupCounts :
    Nat.card (Subgroup MixedElementaryNineGroup) = 6 ∧
    Nat.card (Subgroup MixedSymmetricThreeGroup) = 6 := by
  rw [mixedSubgroupsHaveTheseCarriers, mixedSubgroupsHaveTheseCarriers]
  decide

theorem mixedSymmetricThreeNotAbelian :
    let a : MixedSymmetricThreeGroup := Equiv.swap 0 1
    let b : MixedSymmetricThreeGroup := Equiv.swap 0 2
    a * b ≠ b * a := by
  decide

end

section

open Finset
open scoped BigOperators

private theorem distinctFactorsOfFactorial {a b n : ℕ} (aPos : 0 < a) (bPos : 0 < b)
    (an : a < n) (bn : b < n) (distinct : a ≠ b) : a * b ∣ (n - 1).factorial := by
  let s := Ico 1 ((n - 1).succ)
  have succEq : (n - 1).succ = n := by omega
  have as : a ∈ s := Finset.mem_Ico.mpr ⟨aPos, by rwa [succEq]⟩
  have bs : b ∈ s := Finset.mem_Ico.mpr ⟨bPos, by rwa [succEq]⟩
  have sub : ({a, b} : Finset ℕ) ⊆ s := Finset.insert_subset_iff.mpr ⟨as, Finset.singleton_subset_iff.mpr bs⟩
  have prod := Finset.prod_sdiff (f := fun x : ℕ => x) sub
  rw [Finset.prod_insert (by simpa using distinct), Finset.prod_singleton,
    Finset.prod_Ico_id_eq_factorial] at prod
  exact ⟨∏ x ∈ s \ {a, b}, x, prod.symm.trans (mul_comm _ _)⟩

-- x.grp.foundations.mixed-sheet.13
theorem compositeWilsonZeroByDistinctFactors (n : ℕ) (large : 4 < n) (notPrime : ¬n.Prime) :
    n ∣ (n - 1).factorial := by
  obtain ⟨a, ap, ad⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  obtain ⟨b, hn⟩ := ad
  have aNe : a ≠ n := fun h => notPrime (h ▸ ap)
  have bLarge : 1 < b := by
    by_contra hb
    interval_cases b
    · simp at hn; omega
    · simp at hn; exact aNe hn.symm
  have an : a < n := by
    rw [hn]
    simpa using Nat.mul_lt_mul_of_pos_left bLarge ap.pos
  have bn : b < n := by
    rw [hn]
    simpa using Nat.mul_lt_mul_of_pos_right ap.one_lt (by omega : 0 < b)
  by_cases distinct : a ≠ b
  · rw [hn]
    exact distinctFactorsOfFactorial ap.pos (by omega) (hn ▸ an) (hn ▸ bn) distinct
  · have eq : a = b := not_not.mp distinct
    have largeA : 2 < a := by
      by_contra! h
      have aTwo : a = 2 := by omega
      have bTwo := eq.symm.trans aTwo
      rw [aTwo, bTwo] at hn
      norm_num at hn
      omega
    have twice : 2 * a < n := by
      rw [hn, ← eq]
      exact Nat.mul_lt_mul_of_pos_right largeA ap.pos
    have dvd : a * (2 * a) ∣ (n - 1).factorial :=
      distinctFactorsOfFactorial ap.pos (by omega) an twice (by omega)
    have multiple : n ∣ a * (2 * a) := by
      refine ⟨2, ?_⟩
      rw [hn, ← eq]
      ring
    exact multiple.trans dvd

private def exercise14Roots {A : Type*} [Monoid A] (k : ℕ) : Set A :=
  {x | x ^ k = 1}

private def exercise14FibreEquiv {A : Type*} [CommGroup A] (k : ℕ) (a : A) :
    {x : A // x ^ k = a ^ k} ≃ exercise14Roots (A := A) k :=
  { toFun := fun x => ⟨x.val * a⁻¹, by
      change (x.val * a⁻¹) ^ k = 1
      rw [mul_pow, inv_pow, x.property, mul_inv_cancel]⟩
    invFun := fun z => ⟨a * z.val, by
      rw [mul_pow, show z.val ^ k = 1 from z.property, mul_one]⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun z => Subtype.ext (by simp) }

-- x.grp.foundations.mixed-sheet.14, general rule by equal fibres and comparison of sizes
theorem cyclicPowerEquationByCountingFibres {A : Type*} [CommGroup A] [Fintype A] [IsCyclic A]
    (k : ℕ) (a : A) :
    let n := Nat.card A
    let d := n.gcd k
    (∃ x : A, x ^ k = a) ↔ a ^ (n / d) = 1 ∧
      ({x : A | x ^ k = a} : Set A).ncard = d := by
  classical
  let n := Nat.card A
  let d := n.gcd k
  let φ : A →* A := powMonoidHom k
  let R := φ.range
  let : Fintype R := Fintype.ofFinite R
  let f (x : A) : R := ⟨x ^ k, ⟨x, rfl⟩⟩
  have rootCount (j : ℕ) : (exercise14Roots (A := A) j).ncard = n.gcd j :=
    IsCyclic.card_powMonoidHom_ker A j
  have fibre (y : R) : #((univ : Finset A).filter (fun x => f x = y)) = d := by
    obtain ⟨x₀, hx⟩ : ∃ x : A, x ^ k = y.val := y.property
    have setEq : (((univ : Finset A).filter (fun x => f x = y)) : Set A) =
        {x | x ^ k = x₀ ^ k} := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hx]
      exact Subtype.ext_iff
    rw [← Set.ncard_coe_finset, setEq, Set.ncard_congr' (exercise14FibreEquiv k x₀), rootCount]
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := (univ : Finset A)) (t := (univ : Finset R))
    (fun _ _ => Finset.mem_univ _)
  simp_rw [Finset.card_univ, fibre, Finset.sum_const, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at partition
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at partition
  have nPos : 0 < n := Nat.card_pos
  have dPos : 0 < d := Nat.gcd_pos_of_pos_left _ nPos
  have rangeCard : Nat.card R = n / d := (Nat.div_eq_of_eq_mul_left dPos partition).symm
  have sub : (R : Set A) ⊆ exercise14Roots (n / d) := by
    rintro a ⟨x, rfl⟩
    change (x ^ k) ^ (n / d) = 1
    have kEq : k / d * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
    have nEq : n / d * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
    calc
      (x ^ k) ^ (n / d) = x ^ (k * (n / d)) := (pow_mul _ _ _).symm
      _ = x ^ ((k / d) * n) := by
        congr 1
        nth_rw 1 [← kEq]
        calc
          _ = (k / d) * ((n / d) * d) := by ac_rfl
          _ = _ := by rw [nEq]
      _ = 1 := by rw [Nat.mul_comm, pow_mul, pow_card_eq_one', one_pow]
  have full : (R : Set A) = exercise14Roots (n / d) := by
    apply Set.eq_of_subset_of_ncard_le sub
    rw [rootCount, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k))]
    exact rangeCard.symm.le
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨sub ⟨x, rfl⟩, (Set.ncard_congr' (exercise14FibreEquiv k x)).trans (rootCount k)⟩
  · intro h
    have ha : a ∈ (R : Set A) := full.symm ▸ h.1
    exact ha

private def solutionsModThirtyOne (k a : ℕ) : Finset ℕ :=
  (Icc 1 30).filter (fun x => x ^ k % 31 = a)

theorem powerCongruencesModThirtyOne :
    solutionsModThirtyOne 6 1 = {1, 5, 6, 25, 26, 30} ∧
    solutionsModThirtyOne 6 2 = {2, 10, 12, 19, 21, 29} ∧
    (solutionsModThirtyOne 10 25).card = 10 ∧
    solutionsModThirtyOne 7 5 = {5} ∧
    solutionsModThirtyOne 6 3 = ∅ := by decide

section ProductMaps

variable {A : Type*} [Group A]

-- x.grp.foundations.mixed-sheet.15, Parts (a–e)
theorem zpowMapRespectsProducts (g : A) (j k : ℤ) :
    g ^ (j + k) = g ^ j * g ^ k := zpow_add _ _ _

theorem conjugationMapRespectsProducts (g x y : A) :
    g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group

theorem leftTranslationRespectsProductsExactlyAtOne (a : A) :
    (∀ x y : A, a * (x * y) = (a * x) * (a * y)) ↔ a = 1 := by
  constructor
  · intro h
    have eq := h 1 1
    simp only [mul_one] at eq
    exact mul_left_cancel (show a * a = a * 1 from eq.symm.trans (mul_one a).symm)
  · rintro rfl x y
    simp

theorem inversionRespectsProductsExactlyWhenCommutative :
    (∀ x y : A, (x * y)⁻¹ = x⁻¹ * y⁻¹) ↔ (∀ x y : A, x * y = y * x) := by
  constructor
  · intro h x y
    simpa [mul_inv_rev] using (h x⁻¹ y⁻¹).symm
  · intro h x y
    rw [mul_inv_rev, h y⁻¹ x⁻¹]

private theorem squareProductIffCommute (x y : A) :
    (x * y) ^ 2 = x ^ 2 * y ^ 2 ↔ Commute x y := by
  constructor
  · intro h
    change x * y = y * x
    simp only [pow_two] at h
    have inner : y * x * y = x * y * y := by
      apply mul_left_cancel (a := x)
      simpa only [mul_assoc] using h
    exact (mul_right_cancel inner).symm
  · exact fun h => h.mul_pow 2

theorem squaringRespectsProductsExactlyWhenCommutative :
    (∀ x y : A, (x * y) ^ 2 = x ^ 2 * y ^ 2) ↔ (∀ x y : A, x * y = y * x) :=
  ⟨fun h x y => (squareProductIffCommute x y).mp (h x y),
   fun h x y => (squareProductIffCommute x y).mpr (h x y)⟩

-- x.grp.foundations.mixed-sheet.15, Part (f), using any group with the exhibited cube law.
theorem cubeLawFromAllCubesOne (h : ∀ a : A, a ^ 3 = 1) (x y : A) :
    (x * y) ^ 3 = x ^ 3 * y ^ 3 := by rw [h, h, h, one_mul]

-- x.grp.foundations.mixed-sheet.18, conditional closure by commute in the preimage
def subgroupOfSquarePreimages (H : Subgroup A)
    (hc : ∀ x y : A, x ^ 2 ∈ H → y ^ 2 ∈ H → Commute x y) : Subgroup A where
  carrier := {x | x ^ 2 ∈ H}
  one_mem' := by change (1 : A) ^ 2 ∈ H; simp
  mul_mem' {x y} hx hy := by
    change (x * y) ^ 2 ∈ H
    exact (hc x y hx hy).mul_pow 2 ▸ H.mul_mem hx hy
  inv_mem' {x} hx := by
    change (x⁻¹) ^ 2 ∈ H
    rw [inv_pow]
    exact H.inv_mem hx

theorem squarePreimageCounterexample :
    let x := Equiv.swap (0 : Fin 3) 1
    let y := Equiv.swap (0 : Fin 3) 2
    x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ (x * y) ^ 2 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · intro h
    have e := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
    exact (by decide : (1 : Fin 3) ≠ 0) e

end ProductMaps

end

section

open Finset
open scoped BigOperators

private def exercise16Angles : List ℕ :=
  [0] ++ List.replicate 3 90 ++ List.replicate 3 270 ++ List.replicate 9 180 ++
    List.replicate 4 120 ++ List.replicate 4 240

private def exercise16Orders : List ℕ :=
  exercise16Angles.map (fun degrees => 360 / Nat.gcd 360 degrees)

-- x.grp.foundations.mixed-sheet.16, Parts (a,b)
theorem orderTableFromCubeRotationAngles :
    (([1, 2, 3, 4] : List ℕ).map fun d => exercise16Orders.count d) = [1, 9, 8, 6] ∧
    (([1, 2, 3, 4] : List ℕ).map fun d => exercise16Orders.count d / d.totient) =
      [1, 9, 4, 3] ∧
    (([1, 2, 3, 4, 6, 8, 12, 24] : List ℕ).map fun d =>
      (exercise16Orders.filter (fun k => decide (k ∣ d))).length) =
      [1, 10, 9, 16, 18, 16, 24, 24] := by decide

theorem rotationOrderByAngle (degrees : ℕ) :
    addOrderOf (degrees : ZMod 360) = 360 / Nat.gcd 360 degrees :=
  ZMod.addOrderOf_coe degrees (by decide)

-- x.grp.foundations.mixed-sheet.16, Part (c), consequences of the computed order table
theorem rotationGroupPropertiesFromOrders {A : Type*} [Group A] [Fintype A]
    (card : Nat.card A = 24)
    (orders : ∀ a : A, orderOf a ∈ ({1, 2, 3, 4} : Finset ℕ))
    (three : ∃ a : A, orderOf a = 3) (four : ∃ b : A, orderOf b = 4) :
    IsLeast {m : ℕ | 0 < m ∧ ∀ g : A, g ^ m = 1} 12 ∧
      ¬ IsCyclic A ∧ ¬ (∀ a b : A, Commute a b) := by
  obtain ⟨a, ha⟩ := three
  obtain ⟨b, hb⟩ := four
  refine ⟨⟨⟨by decide, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro x
    apply orderOf_dvd_iff_pow_eq_one.mp
    have facts : ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), d ∣ 12 := by
      decide +revert
    exact facts _ (orders x)
  · intro m hm
    have da : 3 ∣ m := ha ▸ orderOf_dvd_of_pow_eq_one (hm.2 a)
    have db : 4 ∣ m := hb ▸ orderOf_dvd_of_pow_eq_one (hm.2 b)
    have d := Nat.lcm_dvd da db
    exact Nat.le_of_dvd hm.1 d
  · intro cyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
    have full := (orderOf_eq_card_of_forall_mem_zpowers hg).trans card
    have bad := orders g
    rw [full] at bad
    exact (by decide : 24 ∉ ({1, 2, 3, 4} : Finset ℕ)) bad
  · intro comm
    have prod := (comm a b).orderOf_mul_eq_mul_orderOf_of_coprime (ha.symm ▸ hb.symm ▸ (by decide : Nat.Coprime 3 4))
    rw [ha, hb] at prod
    have bad := orders (a * b)
    rw [prod] at bad
    exact (by decide : 3 * 4 ∉ ({1, 2, 3, 4} : Finset ℕ)) bad

-- x.grp.foundations.mixed-sheet.17, Parts (b,c)
def parityPairSubgroup : AddSubgroup (ℤ × ℤ) where
  carrier := {p | Even (p.1 - p.2)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change Even (p.1 - p.2) at hp
    change Even (q.1 - q.2) at hq
    change Even ((p.1 + q.1) - (p.2 + q.2))
    have equal : (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) := by ring
    exact equal ▸ hp.add hq
  neg_mem' {p} hp := by
    change Even (p.1 - p.2) at hp
    change Even (-p.1 - -p.2)
    have equal : -p.1 - -p.2 = -(p.1 - p.2) := by ring
    exact equal ▸ hp.neg

private theorem parityPairDecomposition (q : ℤ × ℤ) (hq : q ∈ parityPairSubgroup) :
    ∃ t : ℤ, q = q.1 • ((1, 1) : ℤ × ℤ) + t • ((0, 2) : ℤ × ℤ) := by
  obtain ⟨t, h⟩ : Even (q.1 - q.2) := hq
  refine ⟨-t, Prod.ext ?_ ?_⟩
  · change q.1 = q.1 * 1 + (-t) * 0
    simp
  · change q.2 = q.1 * 1 + (-t) * 2
    omega

theorem parityPairGeneratedByTwo :
    parityPairSubgroup = AddSubgroup.closure ({(1, 1), (0, 2)} : Set (ℤ × ℤ)) := by
  let S : Set (ℤ × ℤ) := {(1, 1), (0, 2)}
  let H := AddSubgroup.closure S
  have ha : ((1, 1) : ℤ × ℤ) ∈ S := by simp [S]
  have hb : ((0, 2) : ℤ × ℤ) ∈ S := by simp [S]
  apply le_antisymm
  · intro q hq
    obtain ⟨t, ht⟩ := parityPairDecomposition q hq
    have first := H.zsmul_mem (AddSubgroup.subset_closure ha) q.1
    have second := H.zsmul_mem (AddSubgroup.subset_closure hb) t
    exact ht ▸ H.add_mem first second
  · apply (AddSubgroup.closure_le _).mpr
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · change Even ((1 : ℤ) - 1); decide
    · change Even ((0 : ℤ) - 2); decide

theorem parityPairNotCyclic : ¬ IsAddCyclic parityPairSubgroup := by
  intro cyc
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := parityPairSubgroup)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (hg (⟨(1, 1), by change Even ((1 : ℤ) - 1); decide⟩ : parityPairSubgroup))
  obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (hg (⟨(0, 2), by change Even ((0 : ℤ) - 2); decide⟩ : parityPairSubgroup))
  have hk₁ : k * g.val.1 = 1 := congrArg (fun q : parityPairSubgroup => q.val.1) hk
  have hl₁ : l * g.val.1 = 0 := congrArg (fun q : parityPairSubgroup => q.val.1) hl
  have hl₂ : l * g.val.2 = 2 := congrArg (fun q : parityPairSubgroup => q.val.2) hl
  have gn : g.val.1 ≠ 0 := fun h => by rw [h, mul_zero] at hk₁; norm_num at hk₁
  have lz := (mul_eq_zero.mp hl₁).resolve_right gn
  norm_num [lz] at hl₂

theorem parityPairNotProduct (a b : AddSubgroup ℤ) : parityPairSubgroup ≠ a.prod b := by
  intro eq
  have oneOne : ((1, 1) : ℤ × ℤ) ∈ parityPairSubgroup := by
    change Even ((1 : ℤ) - 1)
    decide
  have both : (1 : ℤ) ∈ a ∧ (1 : ℤ) ∈ b :=
    AddSubgroup.mem_prod.mp (show ((1, 1) : ℤ × ℤ) ∈ a.prod b from eq ▸ oneOne)
  have impossible : ((1, 0) : ℤ × ℤ) ∈ parityPairSubgroup := eq.symm ▸
    (show ((1, 0) : ℤ × ℤ) ∈ a.prod b from ⟨both.1, b.zero_mem⟩)
  exact (by decide : ¬ Even ((1 : ℤ) - 0)) impossible

noncomputable def parityPairIso : (ℤ × ℤ) ≃+ parityPairSubgroup := by
  let f : (ℤ × ℤ) →+ parityPairSubgroup :=
    { toFun := fun p => ⟨(p.1, p.1 + 2 * p.2), by
        change Even (p.1 - (p.1 + 2 * p.2))
        exact ⟨-p.2, by omega⟩⟩
      map_zero' := by rfl
      map_add' := by
        intro p q
        apply Subtype.ext
        exact Prod.ext rfl (by change p.1 + q.1 + 2 * (p.2 + q.2) =
          (p.1 + 2 * p.2) + (q.1 + 2 * q.2); ring) }
  apply AddEquiv.ofBijective f
  constructor
  · intro p q h
    have first : p.1 = q.1 := congrArg (fun x : parityPairSubgroup => x.val.1) h
    have second : p.1 + 2 * p.2 = q.1 + 2 * q.2 :=
      congrArg (fun x : parityPairSubgroup => x.val.2) h
    exact Prod.ext first (by omega)
  · intro p
    obtain ⟨t, ht⟩ : Even (p.val.1 - p.val.2) := p.property
    refine ⟨(p.val.1, -t), Subtype.ext (Prod.ext rfl ?_)⟩
    change p.val.1 + 2 * -t = p.val.2
    omega

private def dividePair (a b : ℤ) (d : ℕ) : ℤ × ℤ := (a / d, b / d)

private theorem scaleDividePair (a b : ℤ) {d : ℕ} (hd : d ∣ a.gcd b) :
    (d : ℤ) • dividePair a b d = (a, b) := by
  obtain ⟨ha, hb⟩ := Int.dvd_gcd_iff.mp hd
  refine Prod.ext ?_ ?_
  · change (d : ℤ) * (a / d) = a
    rw [mul_comm, Int.ediv_mul_cancel ha]
  · change (d : ℤ) * (b / d) = b
    rw [mul_comm, Int.ediv_mul_cancel hb]

-- x.grp.foundations.mixed-sheet.17, Part (a), classify the overgroups by an absolute exponent
theorem cyclicOvergroupsOfIntegerPair (a b : ℤ) (nonzero : (a, b) ≠ (0, 0))
    (H : AddSubgroup (ℤ × ℤ)) :
    ((a, b) ∈ H ∧ IsAddCyclic H) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ a.gcd b ∧ H = AddSubgroup.zmultiples (dividePair a b d) := by
  constructor
  · rintro ⟨mem, cyc⟩
    obtain ⟨p, hp⟩ := IsAddCyclic.exists_generator (α := H)
    have generated : H = AddSubgroup.zmultiples p.val := by
      refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr p.property)
      intro q hq
      obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hp ⟨q, hq⟩)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨i, congrArg Subtype.val hi⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hp ⟨(a, b), mem⟩)
    have e : k • p.val = (a, b) := congrArg Subtype.val hk
    have kn : k ≠ 0 := fun h => by rw [h, zero_zsmul] at e; exact nonzero e.symm
    let d := k.natAbs
    have hd : 0 < d := Int.natAbs_pos.mpr kn
    have dCast : (d : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hd.ne'
    have ea : k * p.val.1 = a := congrArg Prod.fst e
    have eb : k * p.val.2 = b := congrArg Prod.snd e
    have div : d ∣ a.gcd b := Int.dvd_gcd
      (Int.natAbs_dvd.mpr ⟨p.val.1, ea.symm⟩)
      (Int.natAbs_dvd.mpr ⟨p.val.2, eb.symm⟩)
    refine ⟨d, hd, div, ?_⟩
    rw [generated]
    rcases Int.natAbs_eq k with positive | negative
    · have eq : dividePair a b d = p.val := by
        refine Prod.ext ?_ ?_
        · change a / (d : ℤ) = p.val.1
          rw [← ea, positive, Int.mul_ediv_cancel_left _ dCast]
        · change b / (d : ℤ) = p.val.2
          rw [← eb, positive, Int.mul_ediv_cancel_left _ dCast]
      rw [eq]
    · have eq : dividePair a b d = -p.val := by
        refine Prod.ext ?_ ?_
        · change a / (d : ℤ) = -p.val.1
          rw [← ea, negative, neg_mul, ← mul_neg, Int.mul_ediv_cancel_left _ dCast]
        · change b / (d : ℤ) = -p.val.2
          rw [← eb, negative, neg_mul, ← mul_neg, Int.mul_ediv_cancel_left _ dCast]
      rw [eq, AddSubgroup.zmultiples_neg]
  · rintro ⟨d, _, hd, rfl⟩
    exact ⟨AddSubgroup.mem_zmultiples_iff.mpr ⟨(d : ℤ), scaleDividePair a b hd⟩, inferInstance⟩

theorem differentDivisorsGiveDifferentOvergroups (a b : ℤ) (nonzero : (a, b) ≠ (0, 0))
    {d d' : ℕ} (hd : d ∣ a.gcd b) (hd' : d' ∣ a.gcd b)
    (same : AddSubgroup.zmultiples (dividePair a b d) =
      AddSubgroup.zmultiples (dividePair a b d')) : d = d' := by
  let v := dividePair a b d
  let w := dividePair a b d'
  have hv := scaleDividePair a b hd
  have hw := scaleDividePair a b hd'
  have hnv : v ≠ 0 := by
    intro hz
    change (d : ℤ) • v = (a, b) at hv
    rw [hz, zsmul_zero] at hv
    exact nonzero hv.symm
  have hsign : v = w ∨ -v = w :=
    (AddSubgroup.zmultiples_eq_zmultiples_iff (not_isOfFinAddOrder_of_isAddTorsionFree hnv)).mp same
  have hsub :
      ∀ p : (ℤ × ℤ) → ℤ, (∀ (k : ℤ) u, p (k • u) = k * p u) →
        (∀ u, p (-u) = -p u) → p v ≠ 0 → d = d' := by
    intro p maps minus pNe
    have ep := (congrArg p hv).trans (congrArg p hw).symm
    change p ((d : ℤ) • v) = p ((d' : ℤ) • w) at ep
    rw [maps, maps] at ep
    rcases hsign with eq | eq
    · rw [← eq] at ep
      exact_mod_cast mul_right_cancel₀ pNe ep
    · rw [← eq, minus, mul_neg] at ep
      have abs := congrArg Int.natAbs ep
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at abs
      exact mul_right_cancel₀ (Int.natAbs_pos.mpr pNe).ne' abs
  by_cases first : v.1 = 0
  · have second : v.2 ≠ 0 := fun h => hnv (Prod.ext first h)
    exact hsub Prod.snd (fun _ _ => rfl) (fun _ => rfl) second
  · exact hsub Prod.fst (fun _ _ => rfl) (fun _ => rfl) first

theorem overgroupsOfTwelveAndEighteen :
    ({H : AddSubgroup (ℤ × ℤ) | ((12, 18) : ℤ × ℤ) ∈ H ∧ IsAddCyclic H} :
      Set (AddSubgroup (ℤ × ℤ))).ncard = 4 := by
  classical
  let divisors := (6 : ℕ).divisors
  let make (d : ℕ) := AddSubgroup.zmultiples (dividePair 12 18 d)
  have nonzero : ((12, 18) : ℤ × ℤ) ≠ (0, 0) := by decide
  have gcd : Int.gcd 12 18 = 6 := by decide
  have eq : ({H : AddSubgroup (ℤ × ℤ) | ((12, 18) : ℤ × ℤ) ∈ H ∧ IsAddCyclic H} :
      Set (AddSubgroup (ℤ × ℤ))) = ((divisors.image make : Finset _) : Set _) := by
    ext H
    change ((12, 18) : ℤ × ℤ) ∈ H ∧ IsAddCyclic H ↔ H ∈ divisors.image make
    rw [cyclicOvergroupsOfIntegerPair _ _ nonzero, Finset.mem_image]
    constructor
    · rintro ⟨d, _, hd, hH⟩
      exact ⟨d, Nat.mem_divisors.mpr ⟨gcd ▸ hd, by decide⟩, hH.symm⟩
    · rintro ⟨d, hd, hH⟩
      have dd := Nat.dvd_of_mem_divisors hd
      exact ⟨d, Nat.pos_of_dvd_of_pos dd (by decide), gcd.symm ▸ dd, hH.symm⟩
  rw [eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · decide
  · intro d hd e he h
    exact differentDivisorsGiveDifferentOvergroups _ _ nonzero
      (gcd.symm ▸ Nat.dvd_of_mem_divisors hd) (gcd.symm ▸ Nat.dvd_of_mem_divisors he) h

theorem overgroupGeneratorsForTwelveAndEighteen :
    (([1, 2, 3, 6] : List ℕ).map (dividePair 12 18)) =
      [(12, 18), (6, 9), (4, 6), (2, 3)] := by decide

end

section

open Finset Subgroup

-- x.grp.foundations.mixed-sheet.19
theorem halfFactorialSquareByFolding {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    let h := (p - 1) / 2
    ((h.factorial : ZMod p) ^ 2) = (-1 : ZMod p) ^ (h + 1) := by
  let h := (p - 1) / 2
  obtain ⟨k, hk⟩ := hp
  have two : p - 1 = h + h := by dsimp [h]; omega
  have split : ((p - 1).factorial : ZMod p) =
      (h.factorial : ZMod p) * ((p - 1).descFactorial h : ZMod p) := by
    conv_lhs => rw [← Nat.factorial_mul_descFactorial (show h ≤ p - 1 by omega), Nat.cast_mul]
    rw [show p - 1 - h = h by omega]
  have folded := ZMod.cast_descFactorial (show h ≤ p by omega)
  rw [folded] at split
  have twice : (-1 : ZMod p) ^ h * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  calc
    ((h.factorial : ZMod p) ^ 2) =
        (-1 : ZMod p) ^ h * ((h.factorial : ZMod p) * ((-1 : ZMod p) ^ h * h.factorial)) := by
          calc
            _ = (((-1 : ZMod p) ^ h) * (-1) ^ h) * ((h.factorial : ZMod p) ^ 2) := by
              rw [twice, one_mul]
            _ = _ := by ring
    _ = (-1 : ZMod p) ^ (h + 1) := by rw [← split, ZMod.wilsons_lemma, pow_succ]

theorem halfFactorialGivesExplicitSquareRoot {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (modFour : p % 4 = 1) : (((p - 1) / 2).factorial : ZMod p) ^ 2 = -1 := by
  have hEven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [halfFactorialSquareByFolding hp, pow_succ, hEven.neg_one_pow, one_mul]

theorem halfFactorialIsSign {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (modFour : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) = 1 ∨ (((p - 1) / 2).factorial : ZMod p) = -1 := by
  have hOdd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  apply eq_or_eq_neg_of_sq_eq_sq _ (1 : ZMod p)
  rw [halfFactorialSquareByFolding hp, pow_succ, hOdd.neg_one_pow]
  simp

theorem halfFactorialValues :
    ((2 : ℕ).factorial : ZMod 5) = 2 ∧ ((3 : ℕ).factorial : ZMod 7) = -1 ∧
      ((5 : ℕ).factorial : ZMod 11) = -1 ∧ ((6 : ℕ).factorial : ZMod 13) = 5 ∧
      (2 : ZMod 5) ^ 2 = -1 ∧ (5 : ZMod 13) ^ 2 = -1 := by decide

-- x.grp.foundations.mixed-sheet.20(a), compose the surjective square map with itself.
theorem surjectiveSquaresGiveSurjectiveFourthPowers {G : Type*} [Monoid G]
    (squares : Function.Surjective fun x : G => x ^ 2) :
    Function.Surjective fun x : G => x ^ 4 := by
  have composed := squares.comp squares
  intro x
  obtain ⟨y, hy⟩ := composed x
  exact ⟨y, by simpa only [Function.comp_apply, ← pow_mul] using hy⟩

-- x.grp.foundations.mixed-sheet.20(c)
theorem twoAndThreeButNotSixInS3 :
    (∃ x : Equiv.Perm (Fin 3), orderOf x = 2) ∧
    (∃ x : Equiv.Perm (Fin 3), orderOf x = 3) ∧
    (∀ x : Equiv.Perm (Fin 3), orderOf x ≠ 6) := by
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := t * Equiv.swap 1 2
  have tOrder : orderOf t = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have cOrder : orderOf c = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have allPow : ∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide
  refine ⟨⟨t, tOrder⟩, ⟨c, cOrder⟩, ?_⟩
  intro x eq
  rcases allPow x with h | h
  · have d := orderOf_dvd_of_pow_eq_one h
    rw [eq] at d
    exact (by decide : ¬ (6 : ℕ) ∣ 2) d
  · have d := orderOf_dvd_of_pow_eq_one h
    rw [eq] at d
    exact (by decide : ¬ (6 : ℕ) ∣ 3) d

theorem finiteTwoAndThreeOrdersAreAtLeastSix {G : Type*} [Group G] [Finite G] {a b : G}
    (ha : orderOf a = 2) (hb : orderOf b = 3) : 6 ≤ Nat.card G := by
  have aa : 2 ∣ Nat.card G := ha ▸ orderOf_dvd_natCard a
  have bb : 3 ∣ Nat.card G := hb ▸ orderOf_dvd_natCard b
  exact Nat.le_of_dvd Nat.card_pos ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd aa bb)

-- x.grp.foundations.mixed-sheet.20(d)
theorem fourAndSixOrdersGiveTwelve {G : Type*} [CommGroup G] {a b : G}
    (ha : orderOf a = 4) (hb : orderOf b = 6) : ∃ c : G, orderOf c = 12 := by
  obtain ⟨c, _, hc⟩ := (Commute.all a b).exists_orderOf_eq_lcm
  exact ⟨c, by simpa only [ha, hb, show Nat.lcm 4 6 = 12 by decide] using hc⟩

-- x.grp.foundations.mixed-sheet.20(e), compare the root count d with the exact-order count φ(d).
theorem divisorEqualsItsTotientExactlyAtOne {d : ℕ} (hd : 0 < d) :
    d = d.totient ↔ d = 1 := by
  constructor
  · intro eq
    by_contra notOne
    exact (Nat.ne_of_lt (Nat.totient_lt d (by omega))) eq.symm
  · rintro rfl
    decide

-- x.grp.foundations.mixed-sheet.20(f)
theorem coprimeSubgroupOrdersGiveTrivialIntersection {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (co : (Nat.card H).Coprime (Nat.card K)) : H ⊓ K = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have h : orderOf x ∣ Nat.card H := by
    rw [← Subgroup.orderOf_mk x hx.1]
    exact orderOf_dvd_natCard _
  have k : orderOf x ∣ Nat.card K := by
    rw [← Subgroup.orderOf_mk x hx.2]
    exact orderOf_dvd_natCard _
  change x = 1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd h k))

-- x.grp.foundations.mixed-sheet.20(i), choose the largest cyclic subgroup.
theorem comparableSubgroupsForceCyclic {G : Type*} [Group G] [Fintype G]
    (comparable : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) : IsCyclic G := by
  classical
  obtain ⟨a, _, max⟩ := Finset.exists_max_image (univ : Finset G)
    (fun x => Nat.card (zpowers x)) Finset.univ_nonempty
  refine ⟨a, fun x => ?_⟩
  rcases comparable (zpowers x) (zpowers a) with h | h
  · exact h (mem_zpowers x)
  · have eq := Subgroup.eq_of_le_of_card_ge h (max x (mem_univ _))
    have member : x ∈ zpowers x := mem_zpowers x
    rwa [← eq] at member

-- x.grp.foundations.mixed-sheet.20(j), pair each element with its inverse.
theorem productOfElementsOfFixedOrderAtLeastThree {G : Type*} [CommGroup G] [Fintype G]
    (d : ℕ) (hd : 3 ≤ d) :
    ((by classical exact ∏ x ∈ (univ : Finset G).filter (fun x => orderOf x = d), x) : G) = 1 := by
  classical
  let s := (univ : Finset G).filter (fun x => orderOf x = d)
  change ∏ x ∈ s, x = 1
  refine Finset.prod_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
  · intro x _
    exact mul_inv_cancel x
  · intro x hx _ fixed
    have order := (mem_filter.mp hx).2
    have square : x ^ 2 = 1 := by
      calc x ^ 2 = x * x⁻¹ := by rw [pow_two, fixed]
           _ = 1 := mul_inv_cancel _
    have div := orderOf_dvd_of_pow_eq_one square
    rw [order] at div
    exact (not_le_of_gt (show 2 < d by omega)) (Nat.le_of_dvd (by decide) div)
  · intro x hx
    change x⁻¹ ∈ (univ : Finset G).filter (fun y => orderOf y = d)
    exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩
  · simp

end

section

open Subgroup

private def exerciseDyadicStage (k : ℕ) : Subgroup ℂˣ := rootsOfUnity (2 ^ k) ℂ

private def exerciseDyadicRoots : Subgroup ℂˣ := ⨆ k : ℕ, exerciseDyadicStage k

private theorem exerciseDyadicMonotone : Monotone exerciseDyadicStage := by
  intro i j h
  exact rootsOfUnity_le_of_dvd (pow_dvd_pow _ h)

private theorem exerciseDyadicMembership (x : ℂˣ) :
    x ∈ exerciseDyadicRoots ↔ ∃ k, x ∈ exerciseDyadicStage k :=
  Subgroup.mem_iSup_of_directed exerciseDyadicMonotone.directed_le (x := x)

private theorem exerciseDyadicCard (k : ℕ) : Nat.card (exerciseDyadicStage k) = 2 ^ k := by
  let : NeZero ((2 : ℕ) ^ k) := ⟨by positivity⟩
  exact Complex.card_rootsOfUnity (2 ^ k)

private theorem exerciseDyadicFinite (k : ℕ) : Finite (exerciseDyadicStage k) :=
  Nat.finite_of_card_ne_zero ((exerciseDyadicCard k).symm ▸ (by positivity : (2 : ℕ) ^ k ≠ 0))

-- x.grp.foundations.mixed-sheet.20(b), the chain of stages is unbounded in size.
theorem exerciseInfiniteDyadicTorsion : Infinite exerciseDyadicRoots := by
  apply not_finite_iff_infinite.mp
  intro finite
  let : Finite exerciseDyadicRoots := finite
  let k := Nat.card exerciseDyadicRoots
  let f : exerciseDyadicStage k → exerciseDyadicRoots :=
    fun x => ⟨x.val, (exerciseDyadicMembership x.val).mpr ⟨k, x.property⟩⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : exerciseDyadicRoots => y.val) h)
  have size := Nat.card_le_card_of_injective f inj
  rw [exerciseDyadicCard k] at size
  exact (show k < 2 ^ k from Nat.lt_two_pow_self).not_ge size

-- An infinite subgroup contains a stage of arbitrarily large index.
theorem exerciseEveryProperDyadicSubgroupFinite (H : Subgroup exerciseDyadicRoots)
    (proper : H ≠ ⊤) : Finite H := by
  classical
  by_contra notFinite
  let L : Subgroup ℂˣ := H.map exerciseDyadicRoots.subtype
  have L_le : L ≤ exerciseDyadicRoots := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  have stageIncluded (k : ℕ) : exerciseDyadicStage k ≤ L := by
    have escape : ∃ x ∈ L, x ∉ exerciseDyadicStage k := by
      by_contra! h
      let : Finite (exerciseDyadicStage k) := exerciseDyadicFinite k
      let f : H → exerciseDyadicStage k :=
        fun x => ⟨x.val.val, h x.val.val ⟨x.val, x.property, rfl⟩⟩
      exact notFinite (Finite.of_injective f (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : exerciseDyadicStage k => z.val) eq))))
    obtain ⟨x, hx, notAtK⟩ := escape
    obtain ⟨j, hj⟩ := (exerciseDyadicMembership x).mp (L_le hx)
    have divides : orderOf x ∣ (2 : ℕ) ^ j :=
      orderOf_dvd_iff_pow_eq_one.mpr ((mem_rootsOfUnity _ _).mp hj)
    obtain ⟨r, _, order⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divides
    have rGreater : k < r := by
      by_contra! hr
      have atR : x ∈ exerciseDyadicStage r :=
        (mem_rootsOfUnity _ _).mpr (orderOf_dvd_iff_pow_eq_one.mp order.dvd)
      exact notAtK (exerciseDyadicMonotone hr atR)
    have cyclicAtR : zpowers x = exerciseDyadicStage r := by
      let : Finite (exerciseDyadicStage r) := exerciseDyadicFinite r
      apply Subgroup.eq_of_le_of_card_ge
      · apply zpowers_le.mpr
        exact (mem_rootsOfUnity _ _).mpr (orderOf_dvd_iff_pow_eq_one.mp order.dvd)
      · rw [Nat.card_zpowers, exerciseDyadicCard, order]
    exact (exerciseDyadicMonotone rGreater.le).trans (cyclicAtR ▸ zpowers_le.mpr hx)
  apply proper
  apply top_le_iff.mp
  intro x _
  obtain ⟨k, xk⟩ := (exerciseDyadicMembership x.val).mp x.property
  obtain ⟨y, hy, eq⟩ := stageIncluded k xk
  exact (Subtype.ext eq : y = x) ▸ hy

private def exercisePositiveRationalUnits : Subgroup ℚˣ where
  carrier := {x | 0 < (x : ℚ)}
  one_mem' := by change (0 : ℚ) < 1; decide
  mul_mem' := fun {a b} ha hb => by
    change 0 < (↑(a * b) : ℚ)
    rw [Units.val_mul]
    exact mul_pos ha hb
  inv_mem' := fun {a} ha => by
    change 0 < (↑(a⁻¹) : ℚ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

-- x.grp.foundations.mixed-sheet.20(g), 2 and 3 cannot be powers of a common rational.
theorem exercisePositiveRationalUnitsNotCyclic : ¬ IsCyclic exercisePositiveRationalUnits := by
  intro cyc
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  let u : exercisePositiveRationalUnits :=
    ⟨Units.mk0 (2 : ℚ) (by decide), by
      change 0 < ((Units.mk0 (2 : ℚ) (by decide)) : ℚ)
      rw [Units.val_mk0]
      decide⟩
  let v : exercisePositiveRationalUnits :=
    ⟨Units.mk0 (3 : ℚ) (by decide), by
      change 0 < ((Units.mk0 (3 : ℚ) (by decide)) : ℚ)
      rw [Units.val_mk0]
      decide⟩
  have hu : u ∈ zpowers g := by rw [hg]; exact mem_top _
  have hv : v ∈ zpowers g := by rw [hg]; exact mem_top _
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hu
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hv
  have heq : u ^ j = v ^ i := by rw [← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm i j]
  have vals : (2 : ℚ) ^ j = (3 : ℚ) ^ i := by
    simpa [u, v] using congrArg (fun x : exercisePositiveRationalUnits => ((x : ℚˣ) : ℚ)) heq
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have vTwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  have vThree : padicValRat 2 (3 : ℚ) = 0 := by
    change padicValRat 2 ((3 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 3), Nat.cast_zero]
  have valuations := congrArg (padicValRat 2) vals
  rw [padicValRat.zpow, padicValRat.zpow, vTwo, vThree, mul_one, mul_zero] at valuations
  have vOne : v = 1 := hj.symm.trans (by rw [valuations, zpow_zero])
  have impossible : (3 : ℚ) = 1 := congrArg (fun x : exercisePositiveRationalUnits => ((x : ℚˣ) : ℚ)) vOne
  exact (by decide : (3 : ℚ) ≠ 1) impossible

private def exercisePositiveTwo : exercisePositiveRationalUnits :=
  ⟨Units.mk0 (2 : ℚ) (by decide), by
    change 0 < ((Units.mk0 (2 : ℚ) (by decide)) : ℚ)
    rw [Units.val_mk0]
    decide⟩

theorem exercisePositiveRationalsNotIsomorphicToPowersOfTwo :
    zpowers exercisePositiveTwo ≠ ⊥ ∧
    ¬ Nonempty (exercisePositiveRationalUnits ≃* zpowers exercisePositiveTwo) := by
  constructor
  · intro eq
    have mem : exercisePositiveTwo ∈ zpowers exercisePositiveTwo := mem_zpowers _
    rw [eq, Subgroup.mem_bot] at mem
    have values := congrArg (fun x : exercisePositiveRationalUnits => ((x : ℚˣ) : ℚ)) mem
    exact (by decide : (2 : ℚ) ≠ 1) values
  · rintro ⟨e⟩
    let : IsCyclic (zpowers exercisePositiveTwo) := Subgroup.isCyclic_zpowers exercisePositiveTwo
    exact exercisePositiveRationalUnitsNotCyclic (isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)

end

section

open Finset Subgroup

private def advancedPairProduct {G : Type*} [Group G] (A B : Subgroup G) (x : A × B) : G :=
  (x.1 : G) * (x.2 : G)

private theorem pairProductDifference {G : Type*} [Group G] {a b c d : G}
    (eq : a * b = c * d) : c⁻¹ * a = d * b⁻¹ := by
  calc c⁻¹ * a = c⁻¹ * (a * b) * b⁻¹ := by simp [mul_assoc]
       _ = d * b⁻¹ := by rw [eq]; simp

private def advancedPairProductFibre {G : Type*} [Group G] (A B : Subgroup G) {g : G}
    (w : { q : A × B // advancedPairProduct A B q = g }) :
    { q : A × B // advancedPairProduct A B q = g } ≃ (A ⊓ B : Subgroup G) where
  toFun x := ⟨(w.1.1 : G)⁻¹ * (x.1.1 : G), A.mul_mem (A.inv_mem w.1.1.property) x.1.1.property, by
    have equality := pairProductDifference (x.property.trans w.property.symm)
    change (w.1.1 : G)⁻¹ * (x.1.1 : G) = (w.1.2 : G) * (x.1.2 : G)⁻¹ at equality
    rw [equality]
    exact B.mul_mem w.1.2.property (B.inv_mem x.1.2.property)⟩
  invFun x := ⟨(⟨(w.1.1 : G) * (x : G), A.mul_mem w.1.1.property x.property.1⟩,
    ⟨(x : G)⁻¹ * (w.1.2 : G), B.mul_mem (B.inv_mem x.property.2) w.1.2.property⟩), by
    unfold advancedPairProduct
    simpa [advancedPairProduct, mul_assoc] using w.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (by simp)
    · apply Subtype.ext
      change ((w.1.1 : G)⁻¹ * (x.1.1 : G))⁻¹ * (w.1.2 : G) = (x.1.2 : G)
      have equality := pairProductDifference (x.property.trans w.property.symm)
      change (w.1.1 : G)⁻¹ * (x.1.1 : G) = (w.1.2 : G) * (x.1.2 : G)⁻¹ at equality
      rw [equality, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  right_inv x := Subtype.ext (by simp)

-- x.grp.foundations.mixed-sheet.21(a), count all names of each element using the common factor.
theorem pairProductCardByCommonFactor {G : Type*} [Group G] (A B : Subgroup G)
    (surj : Function.Surjective (advancedPairProduct A B)) :
    Nat.card A * Nat.card B = Nat.card G * Nat.card (A ⊓ B : Subgroup G) := by
  let f := advancedPairProduct A B
  let names (g : G) : {q : A × B // f q = g} := ⟨(surj g).choose, (surj g).choose_spec⟩
  let equiv : A × B ≃ G × (A ⊓ B : Subgroup G) :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun g => advancedPairProductFibre A B (names g))
  simpa only [Nat.card_prod] using Nat.card_congr equiv

private theorem powersOfPairSurject {G : Type*} [Group G] (a b : G)
    (generates : ∀ g : G, ∃ i j : ℤ, a ^ i * b ^ j = g) :
    Function.Surjective (advancedPairProduct (zpowers a) (zpowers b)) := by
  intro g
  obtain ⟨i, j, hj⟩ := generates g
  exact ⟨(⟨a ^ i, zpow_mem_zpowers a i⟩, ⟨b ^ j, zpow_mem_zpowers b j⟩), hj⟩

theorem twoGeneratorOrdersFourSixGiveGroupOrder {G : Type*} [Group G] [Finite G] {a b : G}
    (ha : orderOf a = 4) (hb : orderOf b = 6)
    (generates : ∀ g : G, ∃ i j : ℤ, a ^ i * b ^ j = g) :
    Nat.card G = 12 ∨ Nat.card G = 24 := by
  let C := zpowers a ⊓ zpowers b
  have ca : Nat.card C ∣ 4 := by
    rw [← ha, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le inf_le_left
  have cb : Nat.card C ∣ 6 := by
    rw [← hb, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le inf_le_right
  have c2 : Nat.card C ∣ 2 := Nat.dvd_gcd ca cb
  have eq := pairProductCardByCommonFactor (zpowers a) (zpowers b) (powersOfPairSurject a b generates)
  rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb] at eq
  rcases (Nat.dvd_prime Nat.prime_two).mp c2 with one | two
  · right
    have eq' : 4 * 6 = Nat.card G * Nat.card C := eq
    rw [one, mul_one] at eq'
    omega
  · left
    have eq' : 4 * 6 = Nat.card G * Nat.card C := eq
    rw [two] at eq'
    omega

private def advancedCommPairProduct {G : Type*} [CommGroup G] (A B : Subgroup G) : A × B →* G where
  toFun := advancedPairProduct A B
  map_one' := by simp [advancedPairProduct]
  map_mul' := by intro x y; simp [advancedPairProduct, mul_comm, mul_left_comm]

-- x.grp.foundations.mixed-sheet.21(c), identify a group of order 24 by its distinct names.
noncomputable def twentyFourNamesEquivalence {G : Type*} [CommGroup G] [Finite G] {a b : G}
    (ha : orderOf a = 4) (hb : orderOf b = 6) (hG : Nat.card G = 24)
    (generates : ∀ g : G, ∃ i j : ℤ, a ^ i * b ^ j = g) : zpowers a × zpowers b ≃* G := by
  let f := advancedCommPairProduct (zpowers a) (zpowers b)
  have fSurj : Function.Surjective f := powersOfPairSurject a b generates
  have eq : Nat.card (zpowers a × zpowers b) = Nat.card G := by
    rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, ha, hb, hG]
  let : Fintype (zpowers a × zpowers b) := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  let e := Fintype.equivOfCardEq (show Fintype.card (zpowers a × zpowers b) = Fintype.card G from
    by simpa only [Nat.card_eq_fintype_card] using eq)
  exact MulEquiv.ofBijective f ⟨fSurj.injective_of_finite e, fSurj⟩

-- x.grp.foundations.mixed-sheet.21(b), the solution's two tables.
private def advancedNameOrder (m i : ℕ) := m / Nat.gcd m i

theorem pairedPowerOrderDistribution :
    ([1, 2, 3, 4, 6, 12] : List ℕ).map Nat.totient = [1, 1, 2, 2, 2, 4] ∧
    ([1, 2, 3, 4, 6, 12] : List ℕ).map (fun d =>
      (((List.range 4).product (List.range 6)).filter
        (fun (i, j) => Nat.lcm (advancedNameOrder 4 i) (advancedNameOrder 6 j) = d)).length) =
      [1, 3, 2, 4, 6, 8] := by
  decide

end

section

open Finset Subgroup

-- x.grp.foundations.mixed-sheet.21 (a)
theorem mixedOrdersFourSixInProduct :
    let a : ZMod 4 × ZMod 6 := (1, 0)
    let b : ZMod 4 × ZMod 6 := (0, 1)
    Nat.card (ZMod 4 × ZMod 6) = 24 ∧ addOrderOf a = 4 ∧ addOrderOf b = 6 ∧
      AddSubgroup.closure ({a, b} : Set (ZMod 4 × ZMod 6)) = ⊤ := by
  intro a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card 4, ZMod.card 6]
  · apply (addOrderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨by decide, ?_⟩
    intro m hm hp
    interval_cases m <;> decide
  · apply (addOrderOf_eq_iff (by decide : 0 < 6)).mpr
    refine ⟨by decide, ?_⟩
    intro m hm hp
    interval_cases m <;> decide
  · let H := AddSubgroup.closure ({a, b} : Set (ZMod 4 × ZMod 6))
    have ha : a ∈ H := AddSubgroup.subset_closure (by simp)
    have hb : b ∈ H := AddSubgroup.subset_closure (by simp)
    apply top_le_iff.mp
    intro x _
    have express : x.1.val • a + x.2.val • b = x := by
      apply Prod.ext
      · change x.1.val • (1 : ZMod 4) + x.2.val • 0 = x.1
        rw [nsmul_zero, add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · change x.1.val • (0 : ZMod 6) + x.2.val • 1 = x.2
        rw [nsmul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact express ▸ H.add_mem (H.nsmul_mem ha _) (H.nsmul_mem hb _)

theorem mixedOrdersFourSixInCyclicTwelve :
    Nat.card (ZMod 12) = 12 ∧ addOrderOf (3 : ZMod 12) = 4 ∧ addOrderOf (2 : ZMod 12) = 6 ∧
      AddSubgroup.closure ({3, 2} : Set (ZMod 12)) = ⊤ := by
  refine ⟨by rw [Nat.card_eq_fintype_card, ZMod.card 12], ?_, ?_, ?_⟩
  · exact ZMod.addOrderOf_coe 3 (by decide)
  · exact ZMod.addOrderOf_coe 2 (by decide)
  · let H := AddSubgroup.closure ({3, 2} : Set (ZMod 12))
    have ha : (3 : ZMod 12) ∈ H := AddSubgroup.subset_closure (by simp)
    have hb : (2 : ZMod 12) ∈ H := AddSubgroup.subset_closure (by simp)
    have h1 : (1 : ZMod 12) ∈ H :=
      (show (3 : ZMod 12) - 2 = 1 by decide) ▸ H.sub_mem ha hb
    apply top_le_iff.mp
    intro x _
    have hx := H.nsmul_mem h1 x.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at hx

-- x.grp.foundations.mixed-sheet.21 (b), (c)
theorem mixedOrderTwelveCaseCyclic {G : Type*} [CommGroup G] [Finite G] {a b : G}
    (size : Nat.card G = 12) (ha : orderOf a = 4) (hb : orderOf b = 6) : IsCyclic G := by
  have reduced : orderOf (b ^ (2 : ℕ)) = 3 := by rw [orderOf_pow, hb]; decide
  have cop : (orderOf a).Coprime (orderOf (b ^ (2 : ℕ))) := by rw [ha, reduced]; decide
  have constructed := (Commute.all a (b ^ (2 : ℕ))).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [ha, reduced] at constructed
  exact isCyclic_of_orderOf_eq_card _ (constructed.trans size.symm)

theorem mixedOrderTwelveCaseOrderCounts {G : Type*} [CommGroup G] [Fintype G] {a b : G}
    (size : Fintype.card G = 12) (ha : orderOf a = 4) (hb : orderOf b = 6) :
    (by classical exact ([1, 2, 3, 4, 6, 12] : List ℕ).map (fun d => #{x : G | orderOf x = d})) =
      [1, 1, 2, 2, 2, 4] := by
  classical
  let : IsCyclic G := mixedOrderTwelveCaseCyclic (Nat.card_eq_fintype_card.trans size) ha hb
  have count (d : ℕ) (hd : d ∣ 12) : #{x : G | orderOf x = d} = d.totient :=
    IsCyclic.card_orderOf_eq_totient (size.symm ▸ hd)
  simp only [List.map_cons, List.map_nil, count 1 (by decide), count 2 (by decide),
    count 3 (by decide), count 4 (by decide), count 6 (by decide), count 12 (by decide)]
  decide

noncomputable def mixedOrderTwelveCaseIsomorphic {G H : Type*} [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] {a b : G} {a' b' : H}
    (sizeG : Nat.card G = 12) (sizeH : Nat.card H = 12)
    (ha : orderOf a = 4) (hb : orderOf b = 6)
    (ha' : orderOf a' = 4) (hb' : orderOf b' = 6) : G ≃* H := by
  let : IsCyclic G := mixedOrderTwelveCaseCyclic sizeG ha hb
  let : IsCyclic H := mixedOrderTwelveCaseCyclic sizeH ha' hb'
  exact mulEquivOfCyclicCardEq (sizeG.trans sizeH.symm)

end

section

open Subgroup

private theorem advancedSixOrderCases {G : Type*} [Group G] [Finite G] (card : Nat.card G = 6)
    (x : G) : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 6 := by
  have div := orderOf_dvd_natCard x
  rw [card] at div
  have upper := Nat.le_of_dvd (by decide : 0 < 6) div
  have positive : 0 < orderOf x := Nat.pos_of_dvd_of_pos div (by decide)
  interval_cases h : orderOf x <;> first | decide | norm_num at div

-- x.grp.foundations.mixed-sheet.22, an element of order three by the exponent-two argument.
theorem sixContainsOrderThreeBySquares {G : Type*} [Group G] [Finite G] (card : Nat.card G = 6)
    (exponentTwoCard : (∀ x : G, x ^ 2 = 1) → ∃ k : ℕ, Nat.card G = 2 ^ k) :
    ∃ a : G, orderOf a = 3 := by
  by_contra absent
  have squares (x : G) : x ^ 2 = 1 := by
    rcases advancedSixOrderCases card x with h | h | h | h
    · simp [orderOf_eq_one_iff.mp h]
    · exact orderOf_dvd_iff_pow_eq_one.mp (h ▸ dvd_rfl)
    · exact (absent ⟨x, h⟩).elim
    · apply (absent ⟨x ^ 2, ?_⟩).elim
      have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
      rw [IsOfFinOrder.orderOf_pow _ _ finite, h]
      decide
  obtain ⟨k, hk⟩ := exponentTwoCard squares
  rw [card] at hk
  have bound : k < 3 := by
    by_contra! h
    have le : (2 : ℕ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by decide) h
    rw [← hk] at le
    exact (by decide : ¬ (2 : ℕ) ^ 3 ≤ 6) le
  interval_cases k <;> norm_num at hk

private def advancedSixName {G : Type*} [Group G] (a b : G) (ij : Fin 3 × Fin 2) : G :=
  a ^ (ij.1 : ℕ) * b ^ (ij.2 : ℕ)

-- x.grp.foundations.mixed-sheet.22, distinguish all six normal forms by cancellation.
theorem sixNormalFormInjective {G : Type*} [Group G] {a b : G} (ha : orderOf a = 3)
    (outside : b ∉ zpowers a) : Function.Injective (advancedSixName a b) := by
  have aFinite : IsOfFinOrder a := orderOf_pos_iff.mp (by omega)
  rintro ⟨i, j⟩ ⟨k, l⟩ eq
  change a ^ (i : ℕ) * b ^ (j : ℕ) = a ^ (k : ℕ) * b ^ (l : ℕ) at eq
  by_cases same : j = l
  · subst l
    have e := mul_right_cancel eq
    have idx := aFinite.pow_eq_pow_iff_modEq.mp e
    rw [ha] at idx
    have iLt := i.isLt
    have kLt := k.isLt
    have vals : i.val = k.val := by simpa [Nat.ModEq, Nat.mod_eq_of_lt iLt, Nat.mod_eq_of_lt kLt] using idx
    exact Prod.ext (Fin.ext vals) rfl
  · exfalso
    have vne : j.val ≠ l.val := fun h => same (Fin.ext h)
    have jlt := j.isLt
    have llt := l.isLt
    have split : (j.val = 0 ∧ l.val = 1) ∨ (j.val = 1 ∧ l.val = 0) := by omega
    rcases split with ⟨hj, hl⟩ | ⟨hj, hl⟩
    · simp only [hj, hl, pow_zero, pow_one, mul_one] at eq
      have e : (a ^ (k : ℕ))⁻¹ * a ^ (i : ℕ) = b := by rw [eq, ← mul_assoc, inv_mul_cancel, one_mul]
      exact outside (e ▸ (zpowers a).mul_mem
        ((zpowers a).inv_mem (npow_mem_zpowers a _)) (npow_mem_zpowers a _))
    · simp only [hj, hl, pow_zero, pow_one, mul_one] at eq
      have e : (a ^ (i : ℕ))⁻¹ * a ^ (k : ℕ) = b := by rw [← eq, ← mul_assoc, inv_mul_cancel, one_mul]
      exact outside (e ▸ (zpowers a).mul_mem
        ((zpowers a).inv_mem (npow_mem_zpowers a _)) (npow_mem_zpowers a _))

noncomputable def sixNormalFormEquivalence {G : Type*} [Group G] [Finite G] (card : Nat.card G = 6)
    {a b : G} (ha : orderOf a = 3) (outside : b ∉ zpowers a) : (Fin 3 × Fin 2) ≃ G := by
  let : Fintype G := Fintype.ofFinite G
  have gCard : Fintype.card G = 6 := by rwa [← Nat.card_eq_fintype_card]
  let ref : (Fin 3 × Fin 2) ≃ G :=
    Fintype.equivOfCardEq (by rw [gCard]; decide)
  have inj := sixNormalFormInjective ha outside
  exact Equiv.ofBijective _ ⟨inj, inj.surjective_of_finite ref⟩

-- x.grp.foundations.mixed-sheet.22, derive the two relations in the noncyclic case.
theorem sizeSixNoncyclicNormalForm {G : Type*} [Group G] [Finite G] (card : Nat.card G = 6)
    (noncyclic : ¬ IsCyclic G)
    (exponentTwoCard : (∀ x : G, x ^ 2 = 1) → ∃ k : ℕ, Nat.card G = 2 ^ k) :
    ∃ a b : G, a ^ 3 = 1 ∧ b ^ 2 = 1 ∧ b * a = a ^ 2 * b ∧
      Function.Bijective (advancedSixName a b) := by
  obtain ⟨a, ha⟩ := sixContainsOrderThreeBySquares card exponentTwoCard
  have existsOutside : ∃ b : G, b ∉ zpowers a := by
    by_contra! all
    have eq := orderOf_eq_card_of_forall_mem_zpowers all
    omega
  obtain ⟨b, outside⟩ := existsOutside
  let e := sixNormalFormEquivalence card ha outside
  have surj : Function.Surjective (advancedSixName a b) := e.surjective
  have inj := sixNormalFormInjective ha outside
  have squareMem : b ^ 2 ∈ zpowers a := by
    obtain ⟨⟨i, j⟩, eq⟩ := surj (b ^ 2)
    change a ^ (i : ℕ) * b ^ (j : ℕ) = b ^ 2 at eq
    have jlt := j.isLt
    have h : j.val = 0 ∨ j.val = 1 := by omega
    rcases h with j0 | j1
    · simp only [j0, pow_zero, mul_one] at eq
      exact eq ▸ npow_mem_zpowers a _
    · simp only [j1, pow_one, pow_two] at eq
      exact (outside (mul_right_cancel eq ▸ npow_mem_zpowers a _)).elim
  have hb : orderOf b = 2 := by
    rcases advancedSixOrderCases card b with h | h | h | h
    · exact (outside (orderOf_eq_one_iff.mp h ▸ (zpowers a).one_mem)).elim
    · exact h
    · have h3 : b ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (h ▸ dvd_rfl)
      have eq : (b ^ 2) ^ 2 = b := by
        rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_succ, h3, one_mul]
      exact (outside (eq ▸ (zpowers a).pow_mem squareMem 2)).elim
    · exact (noncyclic (isCyclic_of_orderOf_eq_card b (h.trans card.symm))).elim
  have bSq : b ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hb ▸ dvd_rfl)
  have aCube : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (ha ▸ dvd_rfl)
  refine ⟨a, b, aCube, bSq, ?_, ⟨inj, surj⟩⟩
  obtain ⟨⟨i, j⟩, eq⟩ := surj (b * a)
  change a ^ (i : ℕ) * b ^ (j : ℕ) = b * a at eq
  have jlt := j.isLt
  have jCases : j.val = 0 ∨ j.val = 1 := by omega
  rcases jCases with j0 | j1
  · simp only [j0, pow_zero, mul_one] at eq
    have ee : a ^ (i : ℕ) * a⁻¹ = b := by rw [eq, mul_assoc, mul_inv_cancel, mul_one]
    exact (outside (ee ▸ (zpowers a).mul_mem (npow_mem_zpowers a _) ((zpowers a).inv_mem (mem_zpowers a)))).elim
  · rw [j1, pow_one] at eq
    have ilt := i.isLt
    have iCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases iCases with i0 | i1 | i2
    · rw [i0, pow_zero, one_mul] at eq
      have contradiction : a = 1 := mul_left_cancel (eq.symm.trans (mul_one b).symm)
      rw [contradiction, orderOf_one] at ha
      omega
    · rw [i1, pow_one] at eq
      have h : Commute a b := eq
      have order := h.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide)
      rw [ha, hb] at order
      exact (noncyclic (isCyclic_of_orderOf_eq_card (a * b) (by rwa [card]))).elim
    · rw [i2] at eq
      exact eq.symm


private def advancedSixIndexProduct (x y : Fin 3 × Fin 2) : Fin 3 × Fin 2 :=
  (⟨(x.1.val + (if x.2.val = 0 then y.1.val else 2 * y.1.val)) % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨(x.2.val + y.2.val) % 2, Nat.mod_lt _ (by decide)⟩)

private theorem reducedPower {G : Type*} [Group G] {a : G} {n : ℕ} (period : a ^ n = 1) (k : ℕ) :
    a ^ (k % n) = a ^ k :=
  pow_eq_pow_of_modEq (show (k % n) % n = k % n from Nat.mod_mod _ _) period

-- x.grp.foundations.mixed-sheet.22, move b past powers of a and reduce both exponents.
theorem sizeSixMultiplyNames {G : Type*} [Group G] {a b : G}
    (aCube : a ^ 3 = 1) (bSquare : b ^ 2 = 1) (rel : b * a = a ^ 2 * b)
    (x y : Fin 3 × Fin 2) :
    advancedSixName a b x * advancedSixName a b y = advancedSixName a b (advancedSixIndexProduct x y) := by
  rcases x with ⟨i, j⟩
  rcases y with ⟨k, l⟩
  change (a ^ (i : ℕ) * b ^ (j : ℕ)) * (a ^ (k : ℕ) * b ^ (l : ℕ)) =
    a ^ ((i.val + (if j.val = 0 then k.val else 2 * k.val)) % 3) * b ^ ((j.val + l.val) % 2)
  rw [reducedPower aCube, reducedPower bSquare]
  have jl := j.isLt
  have jCases : j.val = 0 ∨ j.val = 1 := by omega
  rcases jCases with j0 | j1
  · rw [j0, ite_eq_left rfl, pow_zero, mul_one, zero_add, pow_add, mul_assoc]
  · have move : b * a ^ (k : ℕ) = a ^ (2 * k.val) * b := by
      have kl := k.isLt
      have kCases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases kCases with k0 | k1 | k2
      · simp [k0]
      · simpa only [k1, mul_one, pow_one] using rel
      · rw [k2, show (2 : ℕ) * 2 = 2 + 2 by decide, pow_add]
        calc b * a ^ 2 = (b * a) * a := by rw [pow_two, mul_assoc]
             _ = a ^ 2 * (b * a) := by conv_lhs => rw [rel, mul_assoc]
             _ = (a ^ 2 * a ^ 2) * b := by conv_lhs => rw [rel, ← mul_assoc]
    rw [j1, ite_eq_right (by decide : (1 : ℕ) ≠ 0), pow_one]
    calc (a ^ (i : ℕ) * b) * (a ^ (k : ℕ) * b ^ (l : ℕ)) =
        a ^ (i : ℕ) * ((b * a ^ (k : ℕ)) * b ^ (l : ℕ)) := by simp only [mul_assoc]
      _ = a ^ (i.val + 2 * k.val) * b ^ (1 + l.val) := by
        rw [move, pow_add a, pow_add b, pow_one b]
        simp only [mul_assoc]

-- x.grp.foundations.mixed-sheet.22, transport the shared multiplication table.
noncomputable def groupsWithSizeSixRelationsIso {G H : Type*} [Group G] [Group H]
    {a b : G} {c d : H}
    (aCube : a ^ 3 = 1) (bSquare : b ^ 2 = 1) (rel : b * a = a ^ 2 * b)
    (leftNames : Function.Bijective (advancedSixName a b))
    (cCube : c ^ 3 = 1) (dSquare : d ^ 2 = 1) (rel' : d * c = c ^ 2 * d)
    (rightNames : Function.Bijective (advancedSixName c d)) : G ≃* H := by
  let e := Equiv.ofBijective (advancedSixName a b) leftNames
  let f := Equiv.ofBijective (advancedSixName c d) rightNames
  refine { toEquiv := e.symm.trans f, map_mul' := ?_ }
  intro x y
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  change f (e.symm (e p * e q)) = f (e.symm (e p)) * f (e.symm (e q))
  have inG : e p * e q = e (advancedSixIndexProduct p q) :=
    sizeSixMultiplyNames aCube bSquare rel p q
  rw [inG, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
  exact (sizeSixMultiplyNames cCube dSquare rel' p q).symm

theorem sizeSixNoncyclicGroupsAreIsomorphic {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (cardG : Nat.card G = 6) (cardH : Nat.card H = 6)
    (noncyclicG : ¬ IsCyclic G) (noncyclicH : ¬ IsCyclic H)
    (exponentTwoCardG : (∀ x : G, x ^ 2 = 1) → ∃ k : ℕ, Nat.card G = 2 ^ k)
    (exponentTwoCardH : (∀ x : H, x ^ 2 = 1) → ∃ k : ℕ, Nat.card H = 2 ^ k) :
    Nonempty (G ≃* H) := by
  obtain ⟨a, b, ac, bs, rel, e⟩ := sizeSixNoncyclicNormalForm cardG noncyclicG exponentTwoCardG
  obtain ⟨c, d, cc, ds, rel', f⟩ := sizeSixNoncyclicNormalForm cardH noncyclicH exponentTwoCardH
  exact ⟨groupsWithSizeSixRelationsIso ac bs rel e cc ds rel' f⟩

end

section

-- x.grp.foundations.mixed-sheet.22, apply the shared normal form to the actual transpositions.
theorem exerciseGroupsOfOrderSix {G : Type*} [Group G] [Finite G] (size : Nat.card G = 6) :
    IsCyclic G ∨ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  classical
  by_cases cyclic : IsCyclic G
  · exact Or.inl cyclic
  · right
    have sizeS : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    have noncyclicS : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
      intro h
      let : IsCyclic (Equiv.Perm (Fin 3)) := h
      exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ≠
        Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) ((IsCyclic.commGroup (α := Equiv.Perm (Fin 3))).mul_comm _ _)
    apply sizeSixNoncyclicGroupsAreIsomorphic size sizeS cyclic noncyclicS
    · intro square
      let : Fintype G := Fintype.ofFinite G
      obtain ⟨s, hs, _⟩ := finiteSquareGroupSubsetBasis square
      exact ⟨s.card, hs⟩
    · intro square
      obtain ⟨s, hs, _⟩ := finiteSquareGroupSubsetBasis square
      exact ⟨s.card, hs⟩

end

section

open Finset

-- x.grp.foundations.mixed-sheet.23(c), image of a product is independent of enumeration.
theorem reorderedProductsHaveEqualCommutativeImages {G A : Type*} [Monoid G] [CommMonoid A]
    (f : G →* A) (l m : List G) (perm : l.Perm m) : f l.prod = f m.prod := by
  rw [map_list_prod, map_list_prod]
  exact (perm.map f).prod_eq

section SymmetricThree

private abbrev AdvancedS3 := Equiv.Perm (Fin 3)
private def advancedTwelve : AdvancedS3 := Equiv.swap 0 1
private def advancedThirteen : AdvancedS3 := Equiv.swap 0 2
private def advancedTwentyThree : AdvancedS3 := Equiv.swap 1 2
private def advancedThreeCycle : AdvancedS3 := advancedTwelve * advancedTwentyThree

private def advancedS3List : List AdvancedS3 :=
  [1, advancedThreeCycle, advancedThreeCycle ^ 2,
    advancedTwelve, advancedThirteen, advancedTwentyThree]

private def advancedS3Parity : AdvancedS3 →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd
    (if x = advancedTwelve ∨ x = advancedThirteen ∨ x = advancedTwentyThree then 1 else 0)
  map_one' := by decide
  map_mul' := by decide

-- x.grp.foundations.mixed-sheet.23(a)
theorem threeTranspositionsReachable :
    ∃ l₁ l₂ l₃ : List (Equiv.Perm (Fin 3)),
      (l₁.Nodup ∧ ∀ x, x ∈ l₁) ∧ l₂.Perm l₁ ∧ l₃.Perm l₁ ∧
      l₁.prod = Equiv.swap 0 2 ∧ l₂.prod = Equiv.swap 0 1 ∧ l₃.prod = Equiv.swap 1 2 := by
  let l₂ : List AdvancedS3 := [1, advancedThreeCycle, advancedThreeCycle ^ 2,
    advancedThirteen, advancedTwelve, advancedTwentyThree]
  let l₃ : List AdvancedS3 := [1, advancedThreeCycle, advancedThreeCycle ^ 2,
    advancedTwelve, advancedTwentyThree, advancedThirteen]
  exact ⟨advancedS3List, l₂, l₃, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem onlyTranspositionsReachable (l : List (Equiv.Perm (Fin 3)))
    (permuted : l.Perm advancedS3List) :
    l.prod = Equiv.swap 0 1 ∨ l.prod = Equiv.swap 0 2 ∨ l.prod = Equiv.swap 1 2 := by
  have invariant := reorderedProductsHaveEqualCommutativeImages advancedS3Parity _ _ permuted
  have base : advancedS3Parity advancedS3List.prod = Multiplicative.ofAdd 1 := by decide
  have classify : ∀ x : AdvancedS3, advancedS3Parity x = Multiplicative.ofAdd 1 →
      x = advancedTwelve ∨ x = advancedThirteen ∨ x = advancedTwentyThree := by decide
  exact classify l.prod (invariant.trans base)

end SymmetricThree

section DihedralFour

open DihedralGroup

private def advancedDihedralParityValue : DihedralGroup 4 → Multiplicative (ZMod 2 × ZMod 2)
  | r i => Multiplicative.ofAdd (i.cast, 0)
  | sr i => Multiplicative.ofAdd (i.cast, 1)

private def advancedDihedralParity : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun := advancedDihedralParityValue
  map_one' := by decide
  map_mul' := by decide

private def advancedDihedralList : List (DihedralGroup 4) :=
  [1, r 1, r 2, r 3, sr 0, sr 3, sr 2, sr 1]

-- x.grp.foundations.mixed-sheet.23(b)
theorem twoDihedralElementsReachable :
    ∃ l m : List (DihedralGroup 4), (l.Nodup ∧ ∀ x, x ∈ l) ∧ m.Perm l ∧
      l.prod = 1 ∧ m.prod = r 2 := by
  exact ⟨advancedDihedralList, [1, r 1, r 2, r 3, sr 0, sr 3, sr 1, sr 2],
    by decide, by decide, by decide, by decide⟩

theorem onlyTwoDihedralElementsReachable (l : List (DihedralGroup 4))
    (permuted : l.Perm advancedDihedralList) : l.prod = 1 ∨ l.prod = r 2 := by
  have invariant := reorderedProductsHaveEqualCommutativeImages advancedDihedralParity _ _ permuted
  have base : advancedDihedralParity advancedDihedralList.prod = 1 := by decide
  have classify : ∀ x : DihedralGroup 4, advancedDihedralParity x = 1 → x = 1 ∨ x = r 2 := by decide
  exact classify l.prod (invariant.trans base)

end DihedralFour

section QuaternionEight

open QuaternionGroup

private def advancedQuaternionParityValue : QuaternionGroup 2 → Multiplicative (ZMod 2 × ZMod 2)
  | a i => Multiplicative.ofAdd (i.cast, 0)
  | xa i => Multiplicative.ofAdd (i.cast, 1)

private def advancedQuaternionParity : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun := advancedQuaternionParityValue
  map_one' := by decide
  map_mul' := by decide

private def advancedQuaternionList : List (QuaternionGroup 2) :=
  [1, a 1, a 2, a 3, xa 0, xa 1, xa 2, xa 3]

-- x.grp.foundations.mixed-sheet.23(c), the homomorphism forgetting signs.
theorem quaternionForgottenSignHasTwoElementFibres :
    ∀ q : Multiplicative (ZMod 2 × ZMod 2),
      #{x : QuaternionGroup 2 | advancedQuaternionParity x = q} = 2 := by decide

theorem twoQuaternionElementsReachable :
    ∃ l m : List (QuaternionGroup 2), (l.Nodup ∧ ∀ x, x ∈ l) ∧ m.Perm l ∧
      l.prod = 1 ∧ m.prod = a 2 := by
  exact ⟨advancedQuaternionList, [1, a 1, a 2, a 3, xa 0, xa 1, xa 3, xa 2],
    by decide, by decide, by decide, by decide⟩

theorem onlyTwoQuaternionElementsReachable (l : List (QuaternionGroup 2))
    (permuted : l.Perm advancedQuaternionList) : l.prod = 1 ∨ l.prod = a 2 := by
  have invariant := reorderedProductsHaveEqualCommutativeImages advancedQuaternionParity _ _ permuted
  have base : advancedQuaternionParity advancedQuaternionList.prod = 1 := by decide
  have classify : ∀ x : QuaternionGroup 2, advancedQuaternionParity x = 1 → x = 1 ∨ x = a 2 :=
    by decide
  exact classify l.prod (invariant.trans base)

end QuaternionEight

end

section

open Finset Subgroup

-- x.grp.foundations.mixed-sheet.24(a), prime orders are settled by any nonidentity element.
theorem cyclicAtPrimeCardinality {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (card : Nat.card G = p) : IsCyclic G := by
  have some : ∃ x : G, x ≠ 1 := by
    by_contra! h
    have only : ∀ x : G, x ∈ (⊥ : Subgroup G) := fun x => mem_bot.mpr (h x)
    have le : (⊤ : Subgroup G) ≤ ⊥ := fun x _ => only x
    have eq : (⊥ : Subgroup G) = ⊤ := top_le_iff.mp le
    have c := congrArg (fun K : Subgroup G => Nat.card K) eq
    rw [Subgroup.card_bot, Subgroup.card_top, card] at c
    exact hp.ne_one c.symm
  obtain ⟨x, hx⟩ := some
  have d := orderOf_dvd_natCard x
  rw [card] at d
  rcases (Nat.dvd_prime hp).mp d with one | full
  · exact (hx (orderOf_eq_one_iff.mp one)).elim
  · exact isCyclic_of_orderOf_eq_card x (full.trans card.symm)

private theorem advancedUniqueSizeFiveSubgroup {G : Type*} [Group G] [Finite G]
    (card : Nat.card G = 15) (H K : Subgroup G) (hH : Nat.card H = 5) (hK : Nat.card K = 5) : H = K := by
  let C := H ⊓ K
  have div : Nat.card C ∣ 5 := hH ▸ Subgroup.card_dvd_of_le (show C ≤ H from inf_le_left)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp div with one | five
  · have cBot : C = ⊥ := Subgroup.eq_bot_of_card_le C one.le
    let prod (x : H × K) : G := (x.1 : G) * x.2
    have inj : Function.Injective prod := by
      intro x y he
      change ((x.1 : G) * (x.2 : G)) = ((y.1 : G) * (y.2 : G)) at he
      have e : (y.1 : G)⁻¹ * (x.1 : G) = (y.2 : G) * (x.2 : G)⁻¹ := by
        calc
          _ = (y.1 : G)⁻¹ * ((x.1 : G) * (x.2 : G)) * (x.2 : G)⁻¹ := by simp [mul_assoc]
          _ = _ := by rw [he]; simp
      have inter : (y.1 : G)⁻¹ * (x.1 : G) ∈ C := by
        refine ⟨H.mul_mem (H.inv_mem y.1.property) x.1.property, ?_⟩
        rw [e]
        exact K.mul_mem y.2.property (K.inv_mem x.2.property)
      rw [cBot, mem_bot] at inter
      exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp inter).symm)
        (Subtype.ext (mul_inv_eq_one.mp (e.symm.trans inter)).symm)
    have le := Nat.card_le_card_of_injective prod inj
    rw [Nat.card_prod, hH, hK, card] at le
    omega
  · have one : C = H := Subgroup.eq_of_le_of_card_ge inf_le_left (hH.trans five.symm).le
    have two : C = K := Subgroup.eq_of_le_of_card_ge inf_le_right (hK.trans five.symm).le
    exact one.symm.trans two

private theorem advancedOrderDivisorFifteen {G : Type*} [Group G] [Finite G] (card : Nat.card G = 15)
    (x : G) : orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 5 ∨ orderOf x = 15 := by
  have div := orderOf_dvd_natCard x
  rw [card] at div
  have upper := Nat.le_of_dvd (by decide : 0 < 15) div
  have positive : 0 < orderOf x := Nat.pos_of_dvd_of_pos div (by decide)
  interval_cases h : orderOf x <;> first | decide | norm_num at div

private theorem advancedOrderFivePowerConjugation {G : Type*} [Group G] {x y : G}
    (hx : orderOf x = 5) (yCube : y ^ 3 = 1) {u : ℕ} (uLt : u < 5)
    (hexp : MulAut.conj y x = x ^ u) : Commute x y := by
  let t := MulAut.conj y
  have iter : ∀ k : ℕ, (t ^ k) x = x ^ (u ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ t, MulAut.mul_apply, hexp, map_pow, ih, ← pow_mul, ← pow_succ]
  have t3 : t ^ 3 = 1 := by rw [← map_pow, yCube, map_one]
  have eq := iter 3
  rw [t3, MulAut.one_apply] at eq
  have heq : x ^ (u ^ 3) = x ^ 1 := by rw [pow_one, ← eq]
  have mod := (IsOfFinOrder.pow_eq_pow_iff_modEq (orderOf_pos_iff.mp (show 0 < orderOf x by omega))).mp heq
  rw [hx] at mod
  have ringCube : (u : ZMod 5) ^ 3 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact mod
  let v : (ZMod 5)ˣ := ⟨u, (u : ZMod 5) ^ 2, by rw [← pow_succ']; exact ringCube,
    by rw [← pow_succ]; exact ringCube⟩
  have vCube : v ^ 3 = 1 := Units.ext ringCube
  have card : Fintype.card (ZMod 5)ˣ = 4 := by
    rw [ZMod.card_units_eq_totient]
    decide
  have vFourth : v ^ 4 = 1 := card ▸ pow_card_eq_one
  have vOne : v = 1 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, vCube, one_mul] at vFourth
    exact vFourth
  have ueq : (u : ZMod 5) = 1 := congrArg Units.val vOne
  have uMod : u ≡ 1 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ueq)
  have uOne : u = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt uLt] using uMod
  rw [uOne, pow_one, MulAut.conj_apply] at hexp
  exact (mul_inv_eq_iff_eq_mul.mp hexp).symm

-- x.grp.foundations.mixed-sheet.24(a), the order-15 case.
theorem cyclicAtCardinalityFifteen {G : Type*} [Group G] [Finite G] (card : Nat.card G = 15) :
    IsCyclic G := by
  classical
  by_contra noncyclic
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- The library's Cauchy proof uses precisely the product-one vectors and cyclic rotation.
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 5 (show 5 ∣ Nat.card G by rw [card]; decide)
  let H := zpowers x
  have hH : Nat.card H = 5 := (Nat.card_zpowers x).trans hx
  have existsOutside : ∃ y : G, y ∉ H := by
    by_contra! all
    have ⟨le⟩ : Nonempty (⊤ ≤ H) := ⟨fun z _ => all z⟩
    have eq : H = ⊤ := le_antisymm le_top le
    have equal := congrArg (fun K : Subgroup G => Nat.card K) eq
    rw [hH, Subgroup.card_top, card] at equal
    omega
  obtain ⟨y, hy⟩ := existsOutside
  have hyOrder : orderOf y = 3 := by
    rcases advancedOrderDivisorFifteen card y with one | three | five | fifteen
    · exact (hy (orderOf_eq_one_iff.mp one ▸ H.one_mem)).elim
    · exact three
    · have eq := advancedUniqueSizeFiveSubgroup card (zpowers y) H ((Nat.card_zpowers y).trans five) hH
      exact (hy (eq ▸ mem_zpowers y)).elim
    · exact (noncyclic (isCyclic_of_orderOf_eq_card y (fifteen.trans card.symm))).elim
  let t := MulAut.conj y
  have hMap : Nat.card (H.map t.toMonoidHom) = 5 :=
    (Nat.card_congr (H.equivMapOfInjective t.toMonoidHom t.injective).toEquiv).symm.trans hH
  have eq := advancedUniqueSizeFiveSubgroup card (H.map t.toMonoidHom) H hMap hH
  have mem : (t x) ∈ H := eq ▸ (Subgroup.mem_map.mpr ⟨x, mem_zpowers x, rfl⟩)
  have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
  obtain ⟨u, hU, hEq⟩ := Finset.mem_image.mp (finite.mem_zpowers_iff_mem_range_orderOf.mp mem)
  have uLt : u < 5 := hx ▸ mem_range.mp hU
  have yCube : y ^ 3 = 1 := hyOrder ▸ pow_orderOf_eq_one y
  have comm := advancedOrderFivePowerConjugation hx yCube uLt hEq.symm
  have order := comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hyOrder]; decide)
  rw [hx, hyOrder] at order
  exact noncyclic (isCyclic_of_orderOf_eq_card (x * y) (by rwa [card]))

-- x.grp.foundations.mixed-sheet.24(b), the totient coprimality table produces the conjecture.
theorem cyclicOnlyNumbersThroughFifteenTotientTable :
    (List.range' 1 15).filter (fun n => n.Coprime n.totient) = [1, 2, 3, 5, 7, 11, 13, 15] := by
  decide

end

section

open Finset Subgroup

private def advancedPowSolutions (p : ℕ) (G : Type*) [Group G] := {x : G // x ^ p = 1}

private def advancedPowSolutionsProd (p : ℕ) (A B : Type*) [Group A] [Group B] :
    advancedPowSolutions p (A × B) ≃ advancedPowSolutions p A × advancedPowSolutions p B where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- x.grp.foundations.mixed-sheet.24(c), Case 1: the p² solutions in the direct product.
theorem squareDivisorGivesNoncyclicGroup {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (sq : p ^ 2 ∣ n) :
    ∃ (G : Type) (grp : Group G), let _ := grp; Nat.card G = n ∧ ¬ IsCyclic G := by
  let k := n / p
  have pDvd : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans sq
  have kPos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn pDvd) hp.pos
  have pDvdK : p ∣ k := (Nat.dvd_div_iff_mul_dvd pDvd).mpr (by simpa only [pow_two] using sq)
  let A := Multiplicative (ZMod p)
  let B := Multiplicative (ZMod k)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero k := ⟨kPos.ne'⟩
  have aCard : Nat.card A = p := Nat.card_zmod p
  have bCard : Nat.card B = k := Nat.card_zmod k
  have nk : Nat.card (A × B) = n := by
    rw [Nat.card_prod, aCard, bCard, Nat.mul_div_cancel' pDvd]
  have first : Nat.card (advancedPowSolutions p A) = p := by
    change Nat.card (powMonoidHom p : A →* A).ker = p
    rw [IsCyclic.card_powMonoidHom_ker, aCard, Nat.gcd_self]
  have second : Nat.card (advancedPowSolutions p B) = p := by
    change Nat.card (powMonoidHom p : B →* B).ker = p
    rw [IsCyclic.card_powMonoidHom_ker, bCard, Nat.gcd_eq_right pDvdK]
  have product := Nat.card_congr (advancedPowSolutionsProd p A B)
  rw [Nat.card_prod, first, second] at product
  refine ⟨A × B, inferInstance, nk, ?_⟩
  intro cyclic
  let : IsCyclic (A × B) := cyclic
  change Nat.card (powMonoidHom p : A × B →* A × B).ker = p * p at product
  rw [IsCyclic.card_powMonoidHom_ker, nk, Nat.gcd_eq_right pDvd] at product
  have e : 1 = p := Nat.eq_of_mul_eq_mul_left hp.pos ((Nat.mul_one p).trans product)
  exact hp.ne_one e.symm

private def advancedAffineAction {q : ℕ} (M : Subgroup (ZMod q)ˣ) :
    M →* MulAut (Multiplicative (ZMod q)) where
  toFun m := AddEquiv.toMultiplicative ((AddAut.mulLeft (m : (ZMod q)ˣ)).toAdd)
  map_one' := by
    ext x
    change Multiplicative.ofAdd ((1 : ZMod q) * x.toAdd) = Multiplicative.ofAdd x.toAdd
    exact congrArg Multiplicative.ofAdd (one_mul _)
  map_mul' := by
    intro x y
    ext z
    change Multiplicative.ofAdd (((x.val : ZMod q) * (y.val : ZMod q)) * z.toAdd) =
      Multiplicative.ofAdd ((x.val : ZMod q) * ((y.val : ZMod q) * z.toAdd))
    exact congrArg Multiplicative.ofAdd (mul_assoc _ _ _)

-- x.grp.foundations.mixed-sheet.24(c), Case 2: affine maps with multiplier in M.
theorem affinePrimeDivisorsGiveNoncyclicGroup {n p q : ℕ} (_hN : 0 < n)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpn : p ∣ n) (hqn : q ∣ n) (hpq : p ∣ q - 1)
    (cyc : IsCyclic (ZMod q)ˣ) :
    ∃ (G : Type) (grp : Group G), let _ := grp; Nat.card G = n ∧ ¬ IsCyclic G := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : IsCyclic (ZMod q)ˣ := cyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have gOrd : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  let m := g ^ ((q - 1) / p)
  have mOrd : orderOf m = p := by
    change orderOf (g ^ ((q - 1) / p)) = p
    rw [← gOrd]
    exact orderOf_pow_orderOf_div (by rw [gOrd]; have := hq.two_le; omega) (gOrd ▸ hpq)
  let M := zpowers m
  have mCard : Nat.card M = p := (Nat.card_zpowers m).trans mOrd
  let A := Multiplicative (ZMod q) ⋊[advancedAffineAction M] M
  let B := Multiplicative (ZMod (n / (p * q)))
  have distinct : p ≠ q := by
    intro eq
    have q2 := hq.two_le
    have le : p ≤ q - 1 := Nat.le_of_dvd (by omega) hpq
    omega
  have cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h =>
    distinct ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have dvd : p * q ∣ n := cop.mul_dvd_of_dvd_of_dvd hpn hqn
  have qCard : Nat.card (Multiplicative (ZMod q)) = q := Nat.card_zmod q
  have aCard : Nat.card A = q * p := by
    change Nat.card (Multiplicative (ZMod q) ⋊[advancedAffineAction M] M) = q * p
    rw [SemidirectProduct.card, qCard, mCard]
  have bCard : Nat.card B = n / (p * q) := Nat.card_zmod _
  have full : Nat.card (A × B) = n := by
    rw [Nat.card_prod, aCard, bCard, mul_comm q, Nat.mul_div_cancel' dvd]
  refine ⟨A × B, inferInstance, full, ?_⟩
  intro cyclic
  let m' : M := ⟨m, mem_zpowers m⟩
  let scaling : A := ⟨1, m'⟩
  let translation : A := ⟨Multiplicative.ofAdd (1 : ZMod q), 1⟩
  let := cyclic.commGroup
  have equal : (scaling, (1 : B)) * (translation, (1 : B)) =
      (translation, (1 : B)) * (scaling, (1 : B)) := mul_comm _ _
  have left := congrArg (fun z : A × B => z.1.left.toAdd) equal
  change (0 : ZMod q) + (m : ZMod q) * 1 = 1 + (1 : ZMod q) * 0 at left
  simp only [zero_add, mul_one, mul_zero, add_zero] at left
  have mOne : m = 1 := Units.ext left
  rw [mOne, orderOf_one] at mOrd
  exact hp.ne_one mOrd.symm

-- x.grp.foundations.mixed-sheet.24(c), totient factorization forces one of the obstructions.
theorem totientNoncoprimeForcesPrimeObstruction {n : ℕ} (hn : 0 < n) (h : ¬ n.Coprime n.totient) :
    (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n) ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ p ∣ q - 1 := by
  obtain ⟨p, hp, gd⟩ := Nat.exists_prime_and_dvd (show n.gcd n.totient ≠ 1 from h)
  obtain ⟨a, b⟩ := Nat.dvd_gcd_iff.mp gd
  rw [Nat.totient_eq_prod_factorization hn.ne'] at b
  obtain ⟨q, hqSupp, term⟩ := hp.prime.exists_mem_finset_dvd b
  have qPrime := Nat.prime_of_mem_primeFactors hqSupp
  have qDvd := Nat.dvd_of_mem_primeFactors hqSupp
  rcases hp.dvd_mul.mp term with first | second
  · have eq : p = q := (Nat.prime_dvd_prime_iff_eq hp qPrime).mp (hp.dvd_of_dvd_pow first)
    subst q
    have k : 2 ≤ n.factorization p := by
      by_contra! less
      rw [show n.factorization p - 1 = 0 by omega, pow_zero] at first
      exact hp.not_dvd_one first
    exact Or.inl ⟨p, hp, (pow_dvd_pow _ k).trans (Nat.ordProj_dvd n p)⟩
  · exact Or.inr ⟨p, q, hp, qPrime, a, qDvd, second⟩


theorem noncoprimeTotientGivesNoncyclicGroup {n : ℕ} (hn : 0 < n) (h : ¬ n.Coprime n.totient)
    (primeUnitsCyclic : ∀ q : ℕ, q.Prime → IsCyclic (ZMod q)ˣ) :
    ∃ (G : Type) (grp : Group G), let _ := grp; Nat.card G = n ∧ ¬ IsCyclic G := by
  rcases totientNoncoprimeForcesPrimeObstruction hn h with ⟨p, hp, sq⟩ | ⟨p, q, hp, hq, pd, qd, pq⟩
  · exact squareDivisorGivesNoncyclicGroup hn hp sq
  · exact affinePrimeDivisorsGiveNoncyclicGroup hn hp hq pd qd pq (primeUnitsCyclic q hq)

end

section

-- x.grp.foundations.mixed-sheet.19, a square root of −1 would have order four.
theorem noSquareRootOfNegOneAtPrimeThreeModuloFour {p : ℕ} [Fact p.Prime]
    (congruence : p % 4 = 3) (x : ZMod p) : x ^ 2 ≠ -1 := by
  intro square
  have twoLt : 2 < p := by omega
  let : Fact (2 < p) := ⟨twoLt⟩
  have notOne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  have nx : x ≠ 0 := by
    rintro rfl
    simp at square
  let u := Units.mk0 x nx
  have squareU : u ^ 2 = -1 := Units.ext square
  have fourthU : u ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, squareU]
    simp
  have order : orderOf u = 4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change orderOf u = 2 ^ (1 + 1)
    apply orderOf_eq_prime_pow
    · change u ^ 2 ≠ 1
      rw [squareU]
      exact fun he => notOne (congrArg Units.val he)
    · exact fourthU
  have divides := orderOf_dvd_card (x := u)
  rw [order, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)] at divides
  omega

private theorem advancedSmallNoncyclicFromOrderTest {G : Type*} [Group G] [Finite G]
    (noFullOrder : ∀ x : G, orderOf x ≠ Nat.card G) : ¬ IsCyclic G := by
  intro cyclic
  let : IsCyclic G := cyclic
  obtain ⟨x, powers⟩ := IsCyclic.exists_generator (α := G)
  exact noFullOrder x (orderOf_eq_card_of_forall_mem_zpowers powers)

private theorem advancedSmallNoncyclicFromExponents {G : Type*} [Group G] [Finite G]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (_card : Nat.card G ≠ 0)
    (test : ∀ x : G, x ^ m = 1 ∨ x ^ n = 1)
    (lo : m < Nat.card G) (lo' : n < Nat.card G) : ¬ IsCyclic G := by
  refine advancedSmallNoncyclicFromOrderTest fun x hOrder => ?_
  rcases test x with root | root
  · have d : Nat.card G ∣ m := hOrder ▸ orderOf_dvd_of_pow_eq_one root
    exact (not_le_of_gt lo) (Nat.le_of_dvd hm d)
  · have d : Nat.card G ∣ n := hOrder ▸ orderOf_dvd_of_pow_eq_one root
    exact (not_le_of_gt lo') (Nat.le_of_dvd hn d)

private theorem advancedArithmeticUnitSquares {n : ℕ} [NeZero n] (hn : 1 < n)
    (arithmetic : ∀ k : Fin n, k.val.Coprime n → k.val ^ 2 % n = 1)
    (u : (ZMod n)ˣ) : u ^ 2 = 1 := by
  have res := arithmetic ⟨(u : ZMod n).val, (u : ZMod n).val_lt⟩ (ZMod.val_coe_unit_coprime u)
  apply Units.ext
  change (u : ZMod n) ^ 2 = 1
  have cast : ((((u : ZMod n).val ^ 2 : ℕ)) : ZMod n) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hn]
    exact res
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using cast

-- x.grp.foundations.mixed-sheet.24(a), trivial group and concrete witnesses through fifteen.
theorem cyclicAtCardinalityOne {G : Type*} [Group G] (h : Nat.card G = 1) : IsCyclic G :=
  @isCyclic_of_subsingleton G _ (Nat.card_eq_one_iff_unique.mp h).1

theorem unitsModuloEightGiveNoncyclicOrderFour :
    Nat.card (ZMod 8)ˣ = 4 ∧ ¬ IsCyclic (ZMod 8)ˣ := by
  have card : Nat.card (ZMod 8)ˣ = 4 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  refine ⟨card, advancedSmallNoncyclicFromExponents (m := 2) (n := 2) (by decide)
    (by decide) (by rw [card]; decide) ?_ (by rw [card]; decide) (by rw [card]; decide)⟩
  exact fun u => Or.inl (advancedArithmeticUnitSquares (by decide : 1 < 8) (by decide) u)

theorem symmetricThreeGivesNoncyclicOrderSix :
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  have card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨card, advancedSmallNoncyclicFromExponents (m := 2) (n := 3) (by decide)
    (by decide) (by rw [card]; decide) ?_ (by rw [card]; decide) (by rw [card]; decide)⟩
  decide

theorem unitsModuloTwentyFourGiveNoncyclicOrderEight :
    Nat.card (ZMod 24)ˣ = 8 ∧ ¬ IsCyclic (ZMod 24)ˣ := by
  have card : Nat.card (ZMod 24)ˣ = 8 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  refine ⟨card, advancedSmallNoncyclicFromExponents (m := 2) (n := 2) (by decide)
    (by decide) (by rw [card]; decide) ?_ (by rw [card]; decide) (by rw [card]; decide)⟩
  exact fun u => Or.inl (advancedArithmeticUnitSquares (by decide : 1 < 24) (by decide) u)

theorem residuePairsGiveNoncyclicOrderNine :
    Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 ∧
      ¬ IsCyclic (Multiplicative (ZMod 3 × ZMod 3)) := by
  have card : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
    change Nat.card (ZMod 3 × ZMod 3) = 9
    simp only [Nat.card_prod, Nat.card_zmod]
  refine ⟨card, advancedSmallNoncyclicFromExponents (m := 3) (n := 3) (by decide)
    (by decide) (by rw [card]; decide) ?_ (by rw [card]; decide) (by rw [card]; decide)⟩
  decide

theorem residuePairsGiveNoncyclicOrderTwelve :
    Nat.card (Multiplicative (ZMod 2 × ZMod 6)) = 12 ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 6)) := by
  have card : Nat.card (Multiplicative (ZMod 2 × ZMod 6)) = 12 := by
    change Nat.card (ZMod 2 × ZMod 6) = 12
    simp only [Nat.card_prod, Nat.card_zmod]
  refine ⟨card, advancedSmallNoncyclicFromExponents (m := 6) (n := 6) (by decide)
    (by decide) (by rw [card]; decide) ?_ (by rw [card]; decide) (by rw [card]; decide)⟩
  decide

private theorem advancedDihedralNoncyclicFromScaleAndTranslate {q : ℕ} [NeZero q]
    (h : (DihedralGroup.sr 0 : DihedralGroup q) * DihedralGroup.r 1 ≠
      DihedralGroup.r 1 * DihedralGroup.sr 0) : ¬ IsCyclic (DihedralGroup q) := by
  intro cyclic
  let := cyclic.commGroup
  exact h (mul_comm _ _)

theorem dihedralAffineGroupsGiveNoncyclicOrdersTenAndFourteen :
    (Nat.card (DihedralGroup 5) = 10 ∧ ¬ IsCyclic (DihedralGroup 5)) ∧
      (Nat.card (DihedralGroup 7) = 14 ∧ ¬ IsCyclic (DihedralGroup 7)) := by
  refine ⟨⟨by rw [DihedralGroup.nat_card], advancedDihedralNoncyclicFromScaleAndTranslate (by decide)⟩,
    ⟨by rw [DihedralGroup.nat_card], advancedDihedralNoncyclicFromScaleAndTranslate (by decide)⟩⟩

end

section

private theorem advancedDvdOfSquareCongruence {n x : ℤ} (h : x ^ 2 ≡ 1 [ZMOD n]) :
    n ∣ (x - 1) * (x + 1) := by
  rw [show (x - 1) * (x + 1) = -(1 - x ^ 2) by ring, dvd_neg]
  exact Int.modEq_iff_dvd.mp h

private theorem advancedSquareCongruenceOfDvd {n x : ℤ} (h : n ∣ (x - 1) * (x + 1)) :
    x ^ 2 ≡ 1 [ZMOD n] := by
  apply Int.modEq_iff_dvd.mpr
  rw [show 1 - x ^ 2 = -((x - 1) * (x + 1)) by ring, dvd_neg]
  exact h

-- x.grp.foundations.mixed-sheet.25, an odd prime cannot divide both adjacent factors.
theorem squareRootsModuloOddPrimePower (p k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (x : ℤ)
    (h : x ^ 2 ≡ 1 [ZMOD (p : ℤ) ^ k]) :
    x ≡ 1 [ZMOD (p : ℤ) ^ k] ∨ x ≡ -1 [ZMOD (p : ℤ) ^ k] := by
  have primeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have both : ¬ (((p : ℤ) ∣ x - 1) ∧ ((p : ℤ) ∣ x + 1)) := by
    rintro ⟨first, second⟩
    have d := dvd_sub second first
    rw [show x + 1 - (x - 1) = (2 : ℤ) by ring] at d
    have pDvd : p ∣ 2 := Int.natCast_dvd_natCast.mp d
    exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) pDvd)
  have pediv := advancedDvdOfSquareCongruence h
  by_cases first : (p : ℤ) ∣ x - 1
  · have second : ¬(p : ℤ) ∣ x + 1 := fun hd => both ⟨first, hd⟩
    have d := primeZ.pow_dvd_of_dvd_mul_right k second pediv
    left
    apply Int.modEq_iff_dvd.mpr
    rw [show 1 - x = -(x - 1) by ring, dvd_neg]
    exact d
  · have d := primeZ.pow_dvd_of_dvd_mul_left k first pediv
    right
    apply Int.modEq_iff_dvd.mpr
    rw [show -1 - x = -(x + 1) by ring, dvd_neg]
    exact d

-- x.grp.foundations.mixed-sheet.25, the factor of 2 joins the same factor of the product.
theorem squareRootsModuloTwiceOddPrimePower (p k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (x : ℤ)
    (h : x ^ 2 ≡ 1 [ZMOD 2 * (p : ℤ) ^ k]) :
    x ≡ 1 [ZMOD 2 * (p : ℤ) ^ k] ∨ x ≡ -1 [ZMOD 2 * (p : ℤ) ^ k] := by
  have cop : Nat.Coprime 2 (p ^ k) := by
    have co : Nat.Coprime 2 p := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro hd
      exact (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd)
    exact co.pow_right k
  have copZ : (2 : ℤ).natAbs.Coprime ((p : ℤ) ^ k).natAbs := by simpa [Int.natAbs_pow] using cop
  have small := h.of_dvd (dvd_mul_right (2 : ℤ) ((p : ℤ) ^ k))
  change x ^ 2 % 2 = 1 % 2 at small
  rw [pow_two, Int.mul_emod] at small
  have positive : 0 ≤ x % 2 := Int.emod_nonneg _ (by decide)
  have bound : x % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  have odd : x % 2 = 1 := by
    interval_cases eq : x % 2 <;> simp_all
  have same : x ≡ 1 [ZMOD 2] := odd
  have also : x ≡ -1 [ZMOD 2] := same.trans (by decide)
  rcases squareRootsModuloOddPrimePower p k hp hp3 x
    (h.of_dvd (dvd_mul_left ((p : ℤ) ^ k) 2)) with left | right
  · exact Or.inl ((Int.modEq_and_modEq_iff_modEq_mul copZ).mp ⟨same, left⟩)
  · exact Or.inr ((Int.modEq_and_modEq_iff_modEq_mul copZ).mp ⟨also, right⟩)

private theorem distinctResiduesFromInterior {n t : ℤ} (hp : 0 < t) (hlt : t < n) :
    ¬ t ≡ 0 [ZMOD n] := by
  intro eq
  have lhs := eq.eq
  rw [Int.emod_eq_of_lt hp.le hlt, Int.zero_emod] at lhs
  exact hp.ne' lhs

-- x.grp.foundations.mixed-sheet.25, the additional root 1+2^(k−1) when k≥3.
theorem extraSquareRootModuloPowerOfTwo (m : ℕ) (hm : 2 ≤ m) :
    (1 + (2 : ℤ) ^ m) ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ (m + 1)] ∧
    ¬ 1 + (2 : ℤ) ^ m ≡ 1 [ZMOD (2 : ℤ) ^ (m + 1)] ∧
    ¬ 1 + (2 : ℤ) ^ m ≡ -1 [ZMOD (2 : ℤ) ^ (m + 1)] := by
  have pos : 0 < (2 : ℤ) ^ m := by positivity
  have more : 2 < (2 : ℤ) ^ m := by
    have bound : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm
    norm_num at bound
    omega
  refine ⟨?_, ?_, ?_⟩
  · apply advancedSquareCongruenceOfDvd
    have square : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ (m + m) :=
      pow_dvd_pow _ (by omega)
    have h := dvd_add square (show (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ (m + 1) from dvd_rfl)
    rw [show (1 + (2 : ℤ) ^ m - 1) * (1 + (2 : ℤ) ^ m + 1) =
      (2 : ℤ) ^ (m + m) + (2 : ℤ) ^ (m + 1) by rw [pow_add, pow_succ]; ring]
    exact h
  · intro eq
    have hlt : (2 : ℤ) ^ m < (2 : ℤ) ^ (m + 1) := by rw [pow_succ]; omega
    apply distinctResiduesFromInterior pos hlt
    simpa using eq.sub (Int.ModEq.refl 1)
  · intro eq
    have hlt : (2 : ℤ) ^ m + 2 < (2 : ℤ) ^ (m + 1) := by rw [pow_succ]; omega
    apply distinctResiduesFromInterior (show 0 < (2 : ℤ) ^ m + 2 by omega) hlt
    have e := eq.add (Int.ModEq.refl 1)
    convert e using 1 <;> ring

-- x.grp.foundations.mixed-sheet.25, choose vb−ua from the Bézout identity.
theorem extraSquareRootModuloCoprimeProduct {a b : ℕ} (co : a.Coprime b)
    (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ∃ x : ℤ, x ^ 2 ≡ 1 [ZMOD (a : ℤ) * b] ∧
      (¬ x ≡ 1 [ZMOD (a : ℤ) * b]) ∧ (¬ x ≡ -1 [ZMOD (a : ℤ) * b]) := by
  let u := Nat.gcdA a b
  let v := Nat.gcdB a b
  have bez : (a : ℤ) * u + (b : ℤ) * v = 1 := by
    simpa [u, v, co.gcd_eq_one] using (Nat.gcd_eq_gcd_ab a b).symm
  let x := (b : ℤ) * v - (a : ℤ) * u
  have ac : x ≡ 1 [ZMOD (a : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2 * u, ?_⟩
    dsimp [x]
    linear_combination -bez
  have bc : x ≡ -1 [ZMOD (b : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-2 * v, ?_⟩
    dsimp [x]
    linear_combination bez
  have cop : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs := by simpa using co
  have acSq : x ^ 2 ≡ 1 [ZMOD (a : ℤ)] := by simpa using ac.pow 2
  have bcSq : x ^ 2 ≡ 1 [ZMOD (b : ℤ)] := by simpa using bc.pow 2
  refine ⟨x, (Int.modEq_and_modEq_iff_modEq_mul cop).mp ⟨acSq, bcSq⟩, ?_, ?_⟩
  · intro eq
    have two : (2 : ℤ) ≡ 0 [ZMOD (b : ℤ)] := by
      have ex := ((eq.of_dvd (dvd_mul_left (b : ℤ) (a : ℤ))).symm.trans bc).add (Int.ModEq.refl 1)
      convert ex using 1 <;> norm_num
    exact distinctResiduesFromInterior (by decide : (0 : ℤ) < 2) (by exact_mod_cast (show 2 < b by omega)) two
  · intro eq
    have two : (2 : ℤ) ≡ 0 [ZMOD (a : ℤ)] := by
      have ex := (ac.symm.trans (eq.of_dvd (dvd_mul_right (a : ℤ) (b : ℤ)))).add (Int.ModEq.refl 1)
      convert ex using 1 <;> norm_num
    exact distinctResiduesFromInterior (by decide : (0 : ℤ) < 2) (by exact_mod_cast (show 2 < a by omega)) two

def advancedWilsonSpecialModulus (n : ℕ) : Prop :=
  n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < k ∧ (n = p ^ k ∨ n = 2 * p ^ k)

-- x.grp.foundations.mixed-sheet.25, the elementary factorization dichotomy.
theorem advancedWilsonModulusCases {n : ℕ} (hn : 3 ≤ n) :
    advancedWilsonSpecialModulus n ∨ (∃ m, 2 ≤ m ∧ n = 2 ^ (m + 1)) ∨
      ∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ a.Coprime b ∧ n = a * b := by
  by_cases oddFactor : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n
  · obtain ⟨p, hp, notTwo, pd⟩ := oddFactor
    let k := n.factorization p
    let b := ordCompl[p] n
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have positive : 0 < k := hp.factorization_pos_of_dvd (by omega) pd
    have eq : p ^ k * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have bPos : 0 < b := Nat.ordCompl_pos p (by omega)
    have cop : (p ^ k).Coprime b := (Nat.coprime_ordCompl hp (by omega)).pow_left _
    have aBig : 3 ≤ p ^ k :=
      hp3.trans (by simpa only [pow_one] using pow_le_pow_right₀ hp.one_lt.le positive)
    by_cases small : b < 3
    · left
      right
      refine ⟨p, k, hp, hp3, positive, ?_⟩
      rcases (show b = 1 ∨ b = 2 by omega) with one | two
      · exact Or.inl (by simpa [one] using eq.symm)
      · exact Or.inr (by simpa [two, mul_comm] using eq.symm)
    · exact Or.inr (Or.inr ⟨p ^ k, b, aBig, by omega, cop, eq.symm⟩)
  · have unique {p : ℕ} (prime : p.Prime) (dvd : p ∣ n) : p = 2 := by
      by_contra he
      exact oddFactor ⟨p, prime, he, dvd⟩
    have eq := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (show n ≠ 0 by omega) unique
    let k := n.primeFactorsList.length
    change n = 2 ^ k at eq
    have minTwo : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all
    by_cases two : k = 2
    · exact Or.inl (Or.inl (by simpa only [two, show (2 : ℕ) ^ 2 = 4 by decide] using eq))
    · exact Or.inr (Or.inl ⟨k - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩)

theorem squareRootsModuloSpecialModulus {n : ℕ} [NeZero n] (shape : advancedWilsonSpecialModulus n)
    (x : ZMod n) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  by_cases eqFour : n = 4
  · subst n
    let u : ℤ := x.val
    have hu : (u : ZMod 4) = x := by simp [u]
    have lo : 0 ≤ u := Int.natCast_nonneg _
    have hi : u < 4 := Int.ofNat_lt.mpr x.val_lt
    have sq : u ^ 2 ≡ 1 [ZMOD 4] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
      rwa [Int.cast_pow, hu, Int.cast_one]
    have signs : u ≡ 1 [ZMOD 4] ∨ u ≡ -1 [ZMOD 4] := by
      interval_cases h : u <;> simp_all [Int.ModEq]
    rcases signs with plus | minus
    · exact Or.inl (by simpa only [hu, Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr plus)
    · exact Or.inr (by simpa only [hu, Int.cast_neg, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ _ 4).mpr minus)
  obtain ⟨p, k, hp, hp3, _, modEq⟩ := shape.resolve_left eqFour
  let u : ℤ := x.val
  have intForm : (u : ZMod n) = x := by simp [u]
  have root : u ^ 2 ≡ 1 [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, intForm, Int.cast_one]
    exact hx
  suffices sign : (u ≡ 1 [ZMOD (n : ℤ)]) ∨ (u ≡ -1 [ZMOD (n : ℤ)]) by
    rcases sign with plus | minus
    · left
      simpa only [intForm, Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr plus
    · right
      simpa only [intForm, Int.cast_neg, Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr minus
  rcases modEq with h | h
  · have powerMod : (n : ℤ) = (p : ℤ) ^ k := by exact_mod_cast h
    rw [powerMod] at root ⊢
    exact squareRootsModuloOddPrimePower p k hp hp3 _ root
  · have powerMod : (n : ℤ) = 2 * (p : ℤ) ^ k := by exact_mod_cast h
    rw [powerMod] at root ⊢
    exact squareRootsModuloTwiceOddPrimePower p k hp hp3 _ root

theorem extraSquareRootOutsideSpecialModuli {n : ℕ} (hn : 3 ≤ n)
    (other : ¬ advancedWilsonSpecialModulus n) :
    ∃ x : ZMod n, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
  have lift {x : ℤ}
      (sq : x ^ 2 ≡ 1 [ZMOD (n : ℤ)])
      (notOne : ¬ x ≡ 1 [ZMOD (n : ℤ)])
      (notNegOne : ¬ x ≡ -1 [ZMOD (n : ℤ)]) :
      ∃ y : ZMod n, y ^ 2 = 1 ∧ y ≠ 1 ∧ y ≠ -1 := by
    refine ⟨(x : ZMod n), ?_, ?_, ?_⟩
    · simpa only [Int.cast_pow, Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr sq
    · intro he
      apply notOne
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa only [Int.cast_one] using he)
    · intro he
      apply notNegOne
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa only [Int.cast_neg, Int.cast_one] using he)
  rcases advancedWilsonModulusCases hn with special | ⟨m, hm, eq⟩ | ⟨a, b, ha, hb, co, eq⟩
  · exact (other special).elim
  · obtain ⟨sq, notOne, notNegOne⟩ := extraSquareRootModuloPowerOfTwo m hm
    exact lift (by simpa only [eq, Nat.cast_pow, Nat.cast_two] using sq)
      (by simpa only [eq, Nat.cast_pow, Nat.cast_two] using notOne)
      (by simpa only [eq, Nat.cast_pow, Nat.cast_two] using notNegOne)
  · obtain ⟨x, sq, notOne, notNegOne⟩ := extraSquareRootModuloCoprimeProduct co ha hb
    exact lift (x := x) (by simpa only [eq, Nat.cast_mul] using sq)
      (by simpa only [eq, Nat.cast_mul] using notOne)
      (by simpa only [eq, Nat.cast_mul] using notNegOne)

-- The premises are precisely the two branches of the earlier finite abelian product theorem.
theorem wilsonProductOnSpecialModuli (n : ℕ) [NeZero n] (shape : advancedWilsonSpecialModulus n)
    (uniqueRule : (∀ x : (ZMod n)ˣ, x ^ 2 = 1 → x = 1 ∨ x = -1) →
      (∏ x : (ZMod n)ˣ, x) = -1) :
    (∏ x : (ZMod n)ˣ, x) = -1 := by
  apply uniqueRule
  intro x hx
  have sq : (x : ZMod n) ^ 2 = 1 := congrArg Units.val hx
  rcases squareRootsModuloSpecialModulus shape (x : ZMod n) sq with one | negOne
  · exact Or.inl (Units.ext one)
  · exact Or.inr (Units.ext negOne)

theorem wilsonProductOutsideSpecialModuli (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (other : ¬ advancedWilsonSpecialModulus n)
    (multipleRule : (∃ x : (ZMod n)ˣ, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) →
      (∏ x : (ZMod n)ˣ, x) = 1) :
    (∏ x : (ZMod n)ˣ, x) = 1 := by
  apply multipleRule
  obtain ⟨x, sq, notOne, notNegOne⟩ := extraSquareRootOutsideSpecialModuli hn other
  let u : (ZMod n)ˣ := ⟨x, x, by simpa only [pow_two] using sq, by simpa only [pow_two] using sq⟩
  exact ⟨u, Units.ext sq, fun h => notOne (congrArg Units.val h),
    fun h => notNegOne (congrArg Units.val h)⟩

theorem unitProductsAtTenAndTwentyFour :
    (((List.range 10).filter (fun x => x.Coprime 10)).prod % 10 = 9) ∧
    (((List.range 24).filter (fun x => x.Coprime 24)).prod % 24 = 1) := by decide

end

section

private theorem exerciseNegOneNontrivial (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro eq
  have vals : (-1 : ZMod n) = 1 := congrArg Units.val eq
  have casts : ((-1 : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := by simpa using vals
  have modulo := (ZMod.intCast_eq_intCast_iff (-1) 1 n).mp casts
  have divides := Int.modEq_iff_dvd.mp modulo
  norm_num at divides
  have le := Int.le_of_dvd (by decide : (0 : ℤ) < 2) divides
  omega

-- x.grp.foundations.mixed-sheet.20(h), identify the only possible nonidentity product.
theorem exerciseUnitProductSign (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (∏ x : (ZMod n)ˣ, x) = 1 ∨ (∏ x : (ZMod n)ˣ, x) = -1 := by
  classical
  by_cases h : ∃ t : (ZMod n)ˣ, t ≠ 1 ∧ t ^ 2 = 1 ∧ (∀ x, x ^ 2 = 1 → x = 1 ∨ x = t)
  · obtain ⟨t, ne, sq, only⟩ := h
    have eq := (only (-1) (by simp)).resolve_left (exerciseNegOneNontrivial n hn)
    exact Or.inr ((productByInversesAndTranslation.1 t ne sq only).trans eq.symm)
  · exact Or.inl (productByInversesAndTranslation.2.1 h)

-- x.grp.foundations.mixed-sheet.25, combine the square-root count with the product theorem.
theorem exerciseWilsonProductClassification (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (advancedWilsonSpecialModulus n → (∏ x : (ZMod n)ˣ, x) = -1) ∧
    (¬ advancedWilsonSpecialModulus n → (∏ x : (ZMod n)ˣ, x) = 1) := by
  have negNe := exerciseNegOneNontrivial n hn
  constructor
  · intro shape
    apply wilsonProductOnSpecialModuli n shape
    exact productByInversesAndTranslation.1 (-1) negNe (by simp)
  · intro shape
    apply wilsonProductOutsideSpecialModuli n hn shape
    rintro ⟨x, xSq, notOne, notNeg⟩
    apply productByInversesAndTranslation.2.1
    rintro ⟨t, _, _, only⟩
    have negEq := (only (-1) (by simp)).resolve_left negNe
    have xEq := (only x xSq).resolve_left notOne
    exact notNeg (xEq.trans negEq.symm)

theorem exerciseUnitProductsAtOneAndTwo :
    (((List.range 1).filter (fun x => x.Coprime 1)).prod % 1 = 0) ∧
    (((List.range 2).filter (fun x => x.Coprime 2)).prod % 2 = 1) := by decide

end

end ExerciseChecks

end Arche.Lessons.Foundations.MixedSheet
