import Arche.Lessons.CertFour.AbDual.SizeOfKilledSubgroup
import Arche.Lessons.CertFour.AbDual.ProductOfAllElements

namespace Arche.Lessons.CertFour.AbDual.ProductSharp
open Shared

variable {G : Type*} [CommGroup G] [Fintype G]

omit [Fintype G] in
theorem orderOf_eq_two_iff (x : G) : orderOf x = 2 ↔ x ∈ tors G 2 ∧ x ≠ 1 := by
  rw [mem_tors]
  constructor
  · intro h
    exact ⟨h ▸ pow_orderOf_eq_one x, by rintro rfl; simp at h⟩
  · rintro ⟨h, h1⟩
    exact orderOf_eq_prime h h1

/-- The elements of order two are the elements of `G[2]` other than the identity. -/
theorem card_involutions : Nat.card {x : G // orderOf x = 2} + 1 = Nat.card (tors G 2) := by
  classical
  have e : {x : G // orderOf x = 2} ≃ {y : tors G 2 // y ≠ 1} :=
    { toFun := fun x => ⟨⟨x, ((orderOf_eq_two_iff _).1 x.2).1⟩, fun h =>
        ((orderOf_eq_two_iff _).1 x.2).2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1, (orderOf_eq_two_iff _).2 ⟨y.1.2, fun h => y.2 (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel Fintype.card_pos

theorem none_iff : (∀ x : G, orderOf x ≠ 2) ↔ Nat.card {x : G // orderOf x = 2} = 0 := by
  rw [Finite.card_eq_zero_iff]
  exact ⟨fun h => ⟨fun x => h x x.2⟩, fun h x hx => h.false ⟨x, hx⟩⟩

omit [Fintype G] in
theorem one_iff : (∃! t : G, orderOf t = 2) ↔ Nat.card {x : G // orderOf x = 2} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨fun a b => Subtype.ext ((h a a.2).trans (h b b.2).symm)⟩, ⟨⟨t, ht⟩⟩⟩
  · rintro ⟨h, ⟨t⟩⟩
    exact ⟨t, t.2, fun u hu => congrArg Subtype.val (h.elim ⟨u, hu⟩ t)⟩

theorem two_iff : (∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) ↔
    2 ≤ Nat.card {x : G // orderOf x = 2} := by
  change _ ↔ 1 < _
  rw [Finite.one_lt_card_iff_nontrivial, nontrivial_iff]
  constructor
  · rintro ⟨t, u, h, ht, hu⟩
    exact ⟨⟨t, ht⟩, ⟨u, hu⟩, fun e => h (congrArg Subtype.val e)⟩
  · rintro ⟨t, u, h⟩
    exact ⟨t, u, fun e => h (Subtype.ext e), t.2, u.2⟩

/-- In a product of cyclic groups with `k` factors of even order, `|G[2]| = 2 ^ k`. -/
theorem card_tors_two {ι : Type*} [Fintype ι] {Z : ι → Subgroup G} (hZ : IsInternalProduct Z)
    (hc : ∀ i, IsCyclic (Z i)) :
    Nat.card (tors G 2) = 2 ^ (Finset.univ.filter fun i => 2 ∣ Nat.card (Z i)).card := by
  rw [SizeOfKilledSubgroup.card_tors hZ hc (fun _ => inferInstance) 2 two_pos, Finset.card_filter,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Nat.gcd_eq_left h, pow_one]
  · rw [pow_zero]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h

/-- The three cases in terms of the number `k` of cyclic factors of even order. -/
theorem cases_by_factors {ι : Type*} [Fintype ι] {Z : ι → Subgroup G} (hZ : IsInternalProduct Z)
    (hc : ∀ i, IsCyclic (Z i)) (k : ℕ)
    (hk : k = (Finset.univ.filter fun i => 2 ∣ Nat.card (Z i)).card) :
    ((∀ x : G, orderOf x ≠ 2) ↔ k = 0) ∧
      ((∃! t : G, orderOf t = 2) ↔ k = 1) ∧
      ((∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) ↔ 2 ≤ k) ∧
      Nat.card {x : G // orderOf x = 2} = 2 ^ k - 1 := by
  have h1 := card_involutions (G := G)
  rw [card_tors_two hZ hc, ← hk] at h1
  rw [none_iff, one_iff, two_iff]
  rcases k with _ | _ | k
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have h2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have h3 : 0 < 2 ^ k := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

omit [Fintype G] in
/-- The summary sentence follows from the three cases. -/
theorem summary (P : G) (h1 : (∀ x : G, orderOf x ≠ 2) → P = 1)
    (h2 : ∀ t : G, orderOf t = 2 → (∀ u : G, orderOf u = 2 → u = t) → P = t)
    (h3 : (∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) → P = 1) :
    P ≠ 1 ↔ ∃! t : G, orderOf t = 2 := by
  constructor
  · intro hP
    by_contra hne
    have : ∃ t : G, orderOf t = 2 := by
      by_contra h
      push Not at h
      exact hP (h1 h)
    obtain ⟨t, ht⟩ := this
    refine hP (h3 ?_)
    by_contra h
    push Not at h
    exact hne ⟨t, ht, fun u hu => by
      by_contra hut
      exact h t u (Ne.symm hut) ht hu⟩
  · rintro ⟨t, ht, hu⟩
    rw [h2 t ht hu]
    exact ((orderOf_eq_two_iff t).1 ht).2

/-! ### Proof A: translate by an involution -/

/-- For every `s ≠ 1` in `E = G[2]`, the product over `E` is `s ^ m` with `|E| = 2 m`: the cosets
`{x, s x}` of `⟨s⟩` have product `s`. -/
theorem prod_tors (s : tors G 2) (hs : s ≠ 1) [Fintype (tors G 2)] :
    ∃ m : ℕ, Fintype.card (tors G 2) = 2 * m ∧ ∏ x : tors G 2, x = s ^ m := by
  classical
  have sq : ∀ x : tors G 2, x ^ 2 = 1 := fun x => Subtype.ext x.2
  have ho : orderOf s = 2 := orderOf_eq_prime (sq s) hs
  let L := Subgroup.zpowers s
  have := Fintype.ofFinite (tors G 2 ⧸ L)
  have := Fintype.ofFinite L
  have hL : Fintype.card L = 2 := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, ho]
  have pair : ∀ x : tors G 2, ∏ h : L, x * h = s := by
    intro x
    have h1 : (Finset.univ : Finset L) = {1, ⟨s, Subgroup.mem_zpowers s⟩} := by
      symm
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair, hL]
      exact fun h => hs (congrArg Subtype.val h).symm
    rw [h1, Finset.prod_pair (fun h => hs (congrArg Subtype.val h).symm)]
    calc x * (1 : tors G 2) * (x * s) = x ^ 2 * s := by rw [mul_one, ← mul_assoc, pow_two]
      _ = s := by rw [sq, one_mul]
  refine ⟨Fintype.card (tors G 2 ⧸ L), ?_, ?_⟩
  · rw [Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := L)), Fintype.card_prod,
      hL, mul_comm]
  · let e : (tors G 2 ⧸ L) × L ≃ tors G 2 :=
      { toFun := fun p => p.1.out * p.2
        invFun := fun x => (x, ⟨(x : tors G 2 ⧸ L).out⁻¹ * x, by
          rw [← QuotientGroup.eq, QuotientGroup.out_eq']⟩)
        left_inv := by
          rintro ⟨q, h⟩
          have h1 : ((q.out * (h : tors G 2) : tors G 2) : tors G 2 ⧸ L) = q := by
            rw [QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.out_eq']
          refine Prod.ext h1 (Subtype.ext ?_)
          change ((q.out * (h : tors G 2) : tors G 2) : tors G 2 ⧸ L).out⁻¹ * (q.out * h) = h
          rw [h1, inv_mul_cancel_left]
        right_inv := fun x => mul_inv_cancel_left _ _ }
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    change ∏ q : tors G 2 ⧸ L, ∏ h : L, q.out * (h : tors G 2) = _
    rw [Finset.prod_congr rfl fun q _ => pair q.out, Finset.prod_const, Finset.card_univ]

/-- Source: `grp.abelian.product-of-all-elements-sharp.proof-translate-by-an-involution`. -/
theorem byTranslation (G : Type*) [CommGroup G] [Fintype G] : SharpProductStatement G := by
  classical
  obtain ⟨hP, hnone, -, -⟩ := ProductOfAllElements.productOfAllElements G
  have two : ∀ t : G, orderOf t = 2 → (∀ u : G, orderOf u = 2 → u = t) → ∏ x : G, x = t := by
    intro t ht hu
    have h1 : Finset.univ.filter (fun x : G => orderOf x = 2) = {t} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hu x h.2, fun h => ⟨Finset.mem_univ _, h ▸ ht⟩⟩
    rw [hP]
    convert Finset.prod_singleton (fun x : G => x) t
  have three : (∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) → ∏ x : G, x = 1 := by
    rintro ⟨t, u, htu, ht, hu⟩
    have := Fintype.ofFinite (tors G 2)
    -- the product of all elements is the product over `E`
    have hE : ∏ x : G, x = ((∏ x : tors G 2, x : tors G 2) : G) := by
      have h1 : Finset.univ.filter (fun x : G => x ∈ tors G 2) =
          insert 1 (Finset.univ.filter fun x : G => orderOf x = 2) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          orderOf_eq_two_iff]
        by_cases hx : x = 1
        · simp [hx, one_mem]
        · simp [hx]
      have h2 : ∏ x ∈ Finset.univ.filter (fun x : G => x ∈ tors G 2), x = ∏ x : G, x := by
        rw [h1, Finset.prod_insert (by simp), one_mul, hP]
      rw [← h2, Subgroup.val_finsetProd]
      exact Finset.prod_subtype _ (fun x => by simp) _
    let t' : tors G 2 := ⟨t, ((orderOf_eq_two_iff t).1 ht).1⟩
    let u' : tors G 2 := ⟨u, ((orderOf_eq_two_iff u).1 hu).1⟩
    have ht' : t' ≠ 1 := fun h => ((orderOf_eq_two_iff t).1 ht).2 (congrArg Subtype.val h)
    have hu' : u' ≠ 1 := fun h => ((orderOf_eq_two_iff u).1 hu).2 (congrArg Subtype.val h)
    obtain ⟨m, hm, h1⟩ := prod_tors t' ht'
    obtain ⟨m', hm', h2⟩ := prod_tors u' hu'
    have hmm : m' = m := by omega
    subst hmm
    have sq : ∀ x : tors G 2, x ^ 2 = 1 := fun x => Subtype.ext x.2
    rcases Nat.even_or_odd' m' with ⟨c, hc | hc⟩
    · rw [hE, h1, hc, pow_mul, sq, one_pow]
      rfl
    · -- an odd `m` would make the two involutions equal
      rw [h1, hc, pow_succ, pow_mul, sq, one_pow, one_mul, pow_succ, pow_mul, sq, one_pow,
        one_mul] at h2
      exact absurd (congrArg Subtype.val h2) htu
  exact ⟨hnone, two, three, summary _ hnone two three,
    fun s Z hZ hc k hk => cases_by_factors hZ hc k hk⟩

/-! ### Proof B: coordinates in cyclic factors -/

/-- The product of all elements of a cyclic group: the exponents are `0, 1, …, n - 1`. -/
theorem prod_cyclic {C : Type*} [CommGroup C] [Fintype C] (u : C)
    (hu : ∀ x : C, x ∈ Subgroup.zpowers u) :
    ∏ x : C, x = u ^ (Fintype.card C * (Fintype.card C - 1) / 2) := by
  have hn : orderOf u = Fintype.card C := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card]
  rw [← Finset.sum_range_id, ← Finset.prod_pow_eq_pow_sum]
  symm
  refine Finset.prod_bij (fun i _ => u ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    rw [Finset.mem_range, ← hn] at hi hj
    exact pow_injOn_Iio_orderOf hi hj h
  · intro x _
    obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hu x)
    exact ⟨i % orderOf u, Finset.mem_range.2 (hn ▸ Nat.mod_lt _ (orderOf_pos u)),
      pow_mod_orderOf u i⟩

/-- The arithmetic of one coordinate. -/
theorem coordinate {C : Type*} [CommGroup C] (u : C) (M n : ℕ) (hn : 0 < n)
    (hu : orderOf u = n) :
    (Odd n → u ^ (M * (n * (n - 1) / 2)) = 1) ∧
    (Even n → Even M → u ^ (M * (n * (n - 1) / 2)) = 1) ∧
    (Even n → Odd M → u ^ (M * (n * (n - 1) / 2)) = u ^ (n / 2)) := by
  have hun : u ^ n = 1 := hu ▸ pow_orderOf_eq_one u
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, rfl⟩
    have : M * ((2 * c + 1) * (2 * c + 1 - 1) / 2) = (2 * c + 1) * (M * c) := by
      rw [Nat.add_sub_cancel, show (2 * c + 1) * (2 * c) = 2 * ((2 * c + 1) * c) by ring,
        Nat.mul_div_cancel_left _ two_pos]
      ring
    rw [this, pow_mul, hun, one_pow]
  · rintro ⟨c, rfl⟩ ⟨d, rfl⟩
    have : (d + d) * ((c + c) * (c + c - 1) / 2) = (c + c) * (d * (c + c - 1)) := by
      rw [show (c + c) * (c + c - 1) = 2 * (c * (c + c - 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
      ring
    rw [this, pow_mul, hun, one_pow]
  · rintro ⟨c, rfl⟩ ⟨d, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
    have h1 : (b + 1 + (b + 1)) * (b + 1 + (b + 1) - 1) / 2 = (b + 1) * (2 * b + 1) := by
      rw [show b + 1 + (b + 1) - 1 = 2 * b + 1 by omega,
        show (b + 1 + (b + 1)) * (2 * b + 1) = 2 * ((b + 1) * (2 * b + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    have h2 : (2 * d + 1) * ((b + 1) * (2 * b + 1)) =
        (b + 1 + (b + 1)) * (2 * d * b + d + b) + (b + 1) := by ring
    rw [h1, h2, pow_add, pow_mul, hun, one_pow, one_mul]
    congr 1
    omega

/-- The `i`-th coordinate of the product of all tuples. -/
theorem prod_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → Type*}
    [∀ i, CommGroup (C i)] [∀ i, Fintype (C i)] (i : ι) :
    (∏ a : ∀ j, C j, a) i = (∏ x : C i, x) ^ ∏ j : {j // j ≠ i}, Fintype.card (C j) := by
  rw [Finset.prod_apply, ← Equiv.prod_comp (Equiv.piSplitAt i C).symm, Fintype.prod_prod_type,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => x) fun y _ => by simp [Equiv.piSplitAt],
    Finset.prod_const, Finset.card_univ, Fintype.card_pi]

/-- Source: `grp.abelian.product-of-all-elements-sharp.proof-coordinates-in-cyclic-factors`. -/
theorem byCoordinates (G : Type*) [CommGroup G] [Fintype G] : SharpProductStatement G := by
  classical
  obtain ⟨s, Z, hZ, hc'⟩ := exists_primary G
  have hc := fun i => (hc' i).1
  choose u hu using fun i => (hc i).exists_generator
  let n : Fin s → ℕ := fun i => Fintype.card (Z i)
  have hn : ∀ i, orderOf (u i) = n i := fun i => by
    rw [orderOf_eq_card_of_forall_mem_zpowers (hu i), Nat.card_eq_fintype_card]
  let M : Fin s → ℕ := fun i => ∏ j : {j // j ≠ i}, n j
  let c : ∀ i, Z i := fun i => u i ^ (M i * (n i * (n i - 1) / 2))
  -- the product, coordinate by coordinate
  have hP : ∏ x : G, x = hZ.equiv c := by
    rw [← Equiv.prod_comp hZ.equiv.toEquiv]
    change ∏ a : ∀ i, Z i, hZ.equiv a = _
    rw [← map_prod]
    congr 1
    funext i
    rw [prod_coordinate i, prod_cyclic (u i) (hu i), ← pow_mul, mul_comm]
  have coord := fun i => coordinate (u i) (M i) (n i) Fintype.card_pos (hn i)
  have evenM : ∀ i j, j ≠ i → Even (n j) → Even (M i) := fun i j hj he =>
    (even_iff_two_dvd.1 he).trans
      (Finset.dvd_prod_of_mem (fun j : {j // j ≠ i} => n j) (Finset.mem_univ ⟨j, hj⟩))
      |> even_iff_two_dvd.2
  set k := (Finset.univ.filter fun i => 2 ∣ Nat.card (Z i)).card with hk
  obtain ⟨c0, c1, c2, -⟩ := cases_by_factors hZ hc k hk
  have hdvd : ∀ i, 2 ∣ Nat.card (Z i) ↔ Even (n i) := fun i => by
    rw [Nat.card_eq_fintype_card, even_iff_two_dvd]
  have one : (∀ x : G, orderOf x ≠ 2) → ∏ x : G, x = 1 := by
    intro h
    have h0 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (hk ▸ c0.1 h))
    have : c = 1 := funext fun i => (coord i).1
      (Nat.not_even_iff_odd.1 fun he => h0 (Finset.mem_univ i) ((hdvd i).2 he))
    rw [hP, this, map_one]
  have two : ∀ t : G, orderOf t = 2 → (∀ u : G, orderOf u = 2 → u = t) → ∏ x : G, x = t := by
    intro t ht hut
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (hk ▸ c1.1 ⟨t, ht, hut⟩)
    have mem : ∀ j, Even (n j) ↔ j = i := fun j => by
      rw [← hdvd, ← Finset.mem_singleton, ← hi, Finset.mem_filter]
      simp
    have he : Even (n i) := (mem i).2 rfl
    have hM : Odd (M i) := Finset.prod_induction _ Odd (fun _ _ h h' => h.mul h') odd_one
      fun j _ => Nat.not_even_iff_odd.1 fun h => j.2 ((mem j).1 h)
    have hci : c i = u i ^ (n i / 2) := (coord i).2.2 he hM
    have hcj : ∀ j, j ≠ i → c j = 1 := fun j hj =>
      (coord j).1 (Nat.not_even_iff_odd.1 fun h => hj ((mem j).1 h))
    apply hut
    rw [hP, MulEquiv.orderOf_eq]
    have hnpos : 0 < n i := Fintype.card_pos
    obtain ⟨b, hb⟩ := he
    refine orderOf_eq_prime ?_ fun h => ?_
    · funext j
      by_cases hj : j = i
      · subst hj
        change c j ^ 2 = 1
        rw [hci, ← pow_mul, show n j / 2 * 2 = n j by omega, ← hn, pow_orderOf_eq_one]
      · change c j ^ 2 = 1
        rw [hcj j hj, one_pow]
    · have h1 : u i ^ (n i / 2) = 1 := hci ▸ congrFun h i
      have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
      rw [hn] at h2
      omega
  have three : (∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) → ∏ x : G, x = 1 := by
    intro h
    have hk2 : 1 < k := c2.1 h
    have : c = 1 := by
      funext i
      by_cases he : Even (n i)
      · obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hk2 i
        exact (coord i).2.1 he (evenM i j hji ((hdvd j).1 (Finset.mem_filter.1 hj).2))
      · exact (coord i).1 (Nat.not_even_iff_odd.1 he)
    rw [hP, this, map_one]
  exact ⟨one, two, three, summary _ one two three,
    fun s Z hZ hc k hk => cases_by_factors hZ hc k hk⟩

end Arche.Lessons.CertFour.AbDual.ProductSharp
