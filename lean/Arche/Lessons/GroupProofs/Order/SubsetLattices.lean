import Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors
import Arche.Lessons.GroupProofs.Order.OreDistributive
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Subgroup lattices that are lattices of subsets

The subgroups of a finite group form the lattice of subsets of a set exactly when the group is
cyclic of squarefree order. Two proofs of "only if": a lattice of subsets is distributive, and the
divisors are counted; and distinct atoms are commuting subgroups of distinct prime orders.
-/

namespace Arche.Lessons.GroupProofs.Order.SubsetLattices

open Subgroup Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup

/-! ### Squarefree divisors are subsets -/

/-- The primes that divide `n`, for `n ≠ 0`. -/
abbrev PrimesOf (n : ℕ) : Type := {p : ℕ // p ∈ n.primeFactors}

/-- For squarefree `n`, sending a divisor to the set of its primes is an order isomorphism. -/
theorem divisors_as_subsets {n : ℕ} (hn : Squarefree n) :
    ∃ δ : DivisorsOf n ≃o Set (PrimesOf n), ∀ d, δ d = {p | p.1 ∣ d.val} := by
  classical
  have hle : ∀ d d' : DivisorsOf n,
      ({p | p.1 ∣ d.val} : Set (PrimesOf n)) ≤ {p | p.1 ∣ d'.val} ↔ d ≤ d' := by
    intro d d'
    rw [le_iff]
    refine ⟨fun h => ?_, fun h p hp => dvd_trans hp h⟩
    -- `d` is the product of its primes, which all divide `d'`
    have hd' : d'.val ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne_zero d'.dvd
    rw [← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd d.dvd)]
    refine (Finset.prod_dvd_prod_of_subset _ _ _ fun q hq => ?_).trans (Nat.prod_primeFactors_dvd _)
    have hq' := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hq'.1,
      h (a := ⟨q, Nat.mem_primeFactors.mpr ⟨hq'.1, hq'.2.1.trans d.dvd, hn.ne_zero⟩⟩) hq'.2.1, hd'⟩
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff _ hle) fun S => ?_, fun d => rfl⟩
  -- the inverse sends a set of primes to its product
  have hdvd : ∏ p ∈ Finset.univ.filter (· ∈ S), p.1 ∣ n := by
    calc ∏ p ∈ Finset.univ.filter (· ∈ S), p.1 ∣ ∏ p : PrimesOf n, p.1 :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      _ = ∏ p ∈ n.primeFactors, p := Finset.prod_coe_sort n.primeFactors fun p => p
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  refine ⟨⟨_, hdvd⟩, ?_⟩
  ext q
  change q.1 ∣ ∏ p ∈ Finset.univ.filter (· ∈ S), p.1 ↔ q ∈ S
  have hq := Nat.prime_of_mem_primeFactors q.2
  rw [Prime.dvd_finsetProd_iff hq.prime]
  constructor
  · rintro ⟨p, hp, hqp⟩
    have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors p.2)).mp hqp
    rw [Subtype.ext this]
    exact (Finset.mem_filter.mp hp).2
  · exact fun h => ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, dvd_rfl⟩

/-- The divisor `1` is least. -/
instance (n : ℕ) : OrderBot (DivisorsOf n) where
  bot := ⟨1, one_dvd n⟩
  bot_le d := one_dvd d.val

/-- The atoms of `D(n)` are the primes that divide `n`. -/
theorem isAtom_iff_prime {n : ℕ} (d : DivisorsOf n) : IsAtom d ↔ d.val.Prime := by
  constructor
  · rintro ⟨hne, h⟩
    refine Nat.prime_def.mpr ⟨?_, fun m hm => ?_⟩
    · by_contra hlt
      have h01 : d.val = 0 ∨ d.val = 1 := by omega
      rcases h01 with h0 | h1
      · -- `0` divides only `n = 0`, and then `2` lies strictly between
        have hn : n = 0 := by
          have := d.dvd
          rwa [h0, zero_dvd_iff] at this
        have h2 := h ⟨2, hn ▸ dvd_zero 2⟩ (lt_of_le_of_ne (h0 ▸ dvd_zero 2 : 2 ∣ d.val) fun e => by
          have : 2 = d.val := congrArg DivisorsOf.val e
          omega)
        have h3 : (2 : ℕ) = 1 := congrArg DivisorsOf.val h2
        omega
      · exact hne (DivisorsOf.ext h1)
    · by_cases hmd : m = d.val
      · exact Or.inr hmd
      · left
        have := h ⟨m, hm.trans d.dvd⟩
          (lt_of_le_of_ne hm fun e => hmd (congrArg DivisorsOf.val e))
        exact congrArg DivisorsOf.val this
  · intro hp
    refine ⟨fun h => hp.ne_one (congrArg DivisorsOf.val h), fun e he => DivisorsOf.ext ?_⟩
    refine ((Nat.dvd_prime hp).mp he.le).resolve_right fun h => he.ne (DivisorsOf.ext h)

/-- The count: `D(n) ≅ P(X)` forces `n` to be squarefree, with `|X|` prime factors. Atoms are
compared first, `|X| = ω(n)`, and then the numbers of elements, `2 ^ |X| = ∏ (aᵢ + 1)`. -/
theorem squarefree_of_iso {n : ℕ} (hn : n ≠ 0) {X : Type*} [Finite X]
    (ψ : Set X ≃o DivisorsOf n) : Squarefree n ∧ Nat.card X = n.primeFactors.card := by
  -- the atoms
  have hatoms : Nat.card X = n.primeFactors.card := by
    have e1 : X ≃ {s : Set X // IsAtom s} := Equiv.ofBijective
      (fun x => ⟨{x}, Set.isAtom_singleton x⟩)
      ⟨fun x y h => Set.singleton_injective (congrArg Subtype.val h), fun ⟨s, hs⟩ => by
        obtain ⟨x, rfl⟩ := Set.isAtom_iff.mp hs
        exact ⟨x, rfl⟩⟩
    have e2 : {s : Set X // IsAtom s} ≃ {d : DivisorsOf n // IsAtom d} :=
      ψ.toEquiv.subtypeEquiv fun s => (ψ.isAtom_iff s).symm
    have e3 : {d : DivisorsOf n // IsAtom d} ≃ PrimesOf n :=
      { toFun := fun d => ⟨d.1.val, Nat.mem_primeFactors.mpr
          ⟨(isAtom_iff_prime _).mp d.2, d.1.dvd, hn⟩⟩
        invFun := fun p => ⟨⟨p.1, Nat.dvd_of_mem_primeFactors p.2⟩,
          (isAtom_iff_prime _).mpr (Nat.prime_of_mem_primeFactors p.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr ((e1.trans e2).trans e3), Nat.card_eq_fintype_card, Fintype.card_coe]
  -- the elements
  have hcount : ∏ p ∈ n.primeFactors, (n.factorization p + 1) = 2 ^ n.primeFactors.card := by
    have e : DivisorsOf n ≃ n.divisors :=
      { toFun := fun d => ⟨d.val, Nat.mem_divisors.mpr ⟨d.dvd, hn⟩⟩
        invFun := fun d => ⟨d.1, Nat.dvd_of_mem_divisors d.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := Fintype.ofFinite X
    classical
    rw [← Nat.card_divisors hn, ← hatoms, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (ψ.toEquiv.trans e), Nat.card_eq_fintype_card, Fintype.card_set,
      Nat.card_eq_fintype_card]
  refine ⟨(Nat.squarefree_iff_factorization_le_one hn).mpr fun p => ?_, hatoms⟩
  -- each factor is at least `2`, so each is `2`
  by_contra hp
  push Not at hp
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hlt : ∏ _q ∈ n.primeFactors, 2 < ∏ q ∈ n.primeFactors, (n.factorization q + 1) := by
    refine Finset.prod_lt_prod₀ (fun _ _ => two_pos) (fun q hq => ?_) ⟨p, hmem, by omega⟩
    have := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hq)
    omega
  rw [Finset.prod_const, hcount] at hlt
  exact lt_irrefl _ hlt

/-- `H ↦ |H|` is an order isomorphism from the subgroups of a finite cyclic group onto the divisors
of its order. -/
theorem subgroups_iso_divisors (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    ∃ θ : Subgroup G ≃o DivisorsOf (Nat.card G), ∀ H, (θ H).val = Nat.card H := by
  obtain ⟨φ, hφ, -⟩ := CyclicSubgroupsAsDivisors.subgroups_as_divisors.{_, 0, 0}.1 G (Nat.card G)
    Nat.card_pos rfl
  exact ⟨φ.symm, fun H => by rw [← (hφ (φ.symm H)).1, φ.apply_symm_apply]⟩

/-- A finite group whose lattice of subgroups is that of the subsets of `X` has `X` finite. -/
theorem finite_index_set {G X : Type*} [Group G] [Finite G] (φ : Set X ≃o Subgroup G) :
    Finite X := by
  have : Finite (Set X) := Finite.of_equiv _ φ.symm.toEquiv
  exact Finite.of_injective (fun x : X => ({x} : Set X)) Set.singleton_injective

universe u v

/-- Atom `grp.order.boolean-subgroup-lattice.proof-distributive-so-cyclic-then-divisors`.
For a finite group `G`: `Sub(G)` is isomorphic to the lattice of subsets of some set exactly when
`G` is cyclic of squarefree order; the set then has `ω(n)` elements; and for `G` cyclic of
squarefree order `H ↦ {p | p divides |H|}` is an isomorphism onto the sets of primes dividing `n`.
"Only if" carries the distributive law over, applies the theorem on distributive lattices, and
counts atoms and elements of `D(n)`. -/
theorem boolean_lattice_by_counting (G : Type u) [Group G] [Finite G] :
    ((∃ X : Type v, Nonempty (Set X ≃o Subgroup G)) ↔
      IsCyclic G ∧ Squarefree (Nat.card G)) ∧
    (∀ X : Type v, Nonempty (Set X ≃o Subgroup G) →
      Finite X ∧ Nat.card X = (Nat.card G).primeFactors.card) ∧
    (IsCyclic G ∧ Squarefree (Nat.card G) →
      ∃ e : Subgroup G ≃o Set {p : ℕ // p ∈ (Nat.card G).primeFactors},
        ∀ H, e H = {p | p.1 ∣ Nat.card H}) := by
  have hif : IsCyclic G ∧ Squarefree (Nat.card G) →
      ∃ e : Subgroup G ≃o Set (PrimesOf (Nat.card G)), ∀ H, e H = {p | p.1 ∣ Nat.card H} := by
    rintro ⟨_, hn⟩
    obtain ⟨θ, hθ⟩ := subgroups_iso_divisors G
    obtain ⟨δ, hδ⟩ := divisors_as_subsets hn
    exact ⟨θ.trans δ, fun H => by rw [OrderIso.trans_apply, hδ, hθ]⟩
  have honly : ∀ X : Type v, Nonempty (Set X ≃o Subgroup G) →
      IsCyclic G ∧ Squarefree (Nat.card G) ∧ Finite X ∧
        Nat.card X = (Nat.card G).primeFactors.card := by
    rintro X ⟨φ⟩
    have hX := finite_index_set φ
    -- the distributive law holds for subsets, and `φ` carries it over
    have hdist : OreDistributive.Distributive G := by
      intro A B C
      obtain ⟨a, rfl⟩ := φ.surjective A
      obtain ⟨b, rfl⟩ := φ.surjective B
      obtain ⟨c, rfl⟩ := φ.surjective C
      rw [← OrderIso.map_sup, ← OrderIso.map_inf, ← OrderIso.map_inf, ← OrderIso.map_inf,
        ← OrderIso.map_sup]
      exact congrArg φ (Set.inter_union_distrib_left a b c)
    have hcyc : IsCyclic G := OreDistributive.finite_case_through_the_primary_parts G hdist
    obtain ⟨θ, -⟩ := subgroups_iso_divisors G
    obtain ⟨h1, h2⟩ := squarefree_of_iso Nat.card_pos.ne' (φ.trans θ)
    exact ⟨hcyc, h1, hX, h2⟩
  refine ⟨⟨fun ⟨X, hX⟩ => ⟨(honly X hX).1, (honly X hX).2.1⟩, fun h => ?_⟩,
    fun X hX => (honly X hX).2.2, hif⟩
  obtain ⟨e, -⟩ := hif h
  exact ⟨ULift.{v} (PrimesOf (Nat.card G)), ⟨(e.trans Equiv.ulift.symm.toOrderIsoSet).symm⟩⟩

/-! ### Two atoms at a time -/

section Atoms

variable {G : Type u} [Group G] {X : Type v}

/-- An atom of `Sub(G)` is generated by any of its elements but the identity, and it has prime
order: a divisor `m` of the order `n` of a generator `a` gives the subgroup generated by `a ^ m`. -/
theorem atom_prime [Finite G] {A : Subgroup G} (hA : IsAtom A) :
    ∃ a : G, zpowers a = A ∧ (orderOf a).Prime := by
  obtain ⟨a, haA, ha⟩ := A.bot_or_exists_ne_one.resolve_left hA.1
  have hgen : ∀ b ∈ A, b ≠ 1 → zpowers b = A := fun b hb hb1 =>
    (hA.le_iff.mp (zpowers_le.mpr hb)).resolve_left fun h => hb1 (zpowers_eq_bot.mp h)
  refine ⟨a, hgen a haA ha, Nat.prime_def.mpr ⟨?_, fun m hm => ?_⟩⟩
  · have h0 := orderOf_pos a
    have h1 : orderOf a ≠ 1 := fun h => ha (orderOf_eq_one_iff.mp h)
    omega
  · by_cases h : a ^ m = 1
    · exact Or.inr (Nat.dvd_antisymm hm (orderOf_dvd_of_pow_eq_one h))
    · left
      have h2 : orderOf (a ^ m) = orderOf a := by
        rw [← Nat.card_zpowers, ← Nat.card_zpowers, hgen _ (pow_mem haA m) h, hgen a haA ha]
      have hm0 : m ≠ 0 := fun h0 => h (by rw [h0, pow_zero])
      rw [orderOf_pow_of_dvd hm0 hm] at h2
      have := Nat.div_mul_cancel hm
      rw [h2] at this
      exact Nat.eq_of_mul_eq_mul_left (orderOf_pos a) (this.trans (mul_one _).symm)

/-- The join `L` of two atoms has four subgroups, and it is cyclic: otherwise each of its elements
would lie in one of the two atoms, and a group is not the union of two proper subgroups. -/
theorem join_cyclic (φ : Set X ≃o Subgroup G) {x y : X} (hxy : x ≠ y) :
    ∃ z, zpowers z = φ {x, y} := by
  by_contra hno
  push Not at hno
  have hcover : ∀ z ∈ φ {x, y}, z ∈ φ {x} ∨ z ∈ φ {y} := by
    intro z hz
    have hT : φ.symm (zpowers z) ⊆ {x, y} := φ.symm_apply_le.mpr (zpowers_le.mpr hz)
    have hback : ∀ s : Set X, φ.symm (zpowers z) ⊆ s → z ∈ φ s := fun s hs =>
      φ.symm_apply_le.mp hs (mem_zpowers z)
    by_cases hx : x ∈ φ.symm (zpowers z)
    · by_cases hy : y ∈ φ.symm (zpowers z)
      · have : φ.symm (zpowers z) = {x, y} :=
          hT.antisymm (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
        exact absurd (φ.symm_apply_eq.mp this) (hno z)
      · exact Or.inl (hback _ fun w hw => (hT hw).resolve_right fun h => hy (h ▸ hw))
    · exact Or.inr (hback _ fun w hw => (hT hw).resolve_left fun h => hx (h ▸ hw))
  have hx : φ {x} ≤ φ {x, y} := φ.monotone (by simp)
  have hy : φ {y} ≤ φ {x, y} := φ.monotone (by simp)
  -- neither atom is all of the join
  have hnx : ¬ φ {x, y} ≤ φ {x} := fun h => hxy
    (φ.le_iff_le.mp h (Set.mem_insert_of_mem x rfl) : y ∈ ({x} : Set X)).symm
  have hny : ¬ φ {x, y} ≤ φ {y} := fun h => hxy
    (φ.le_iff_le.mp h (Set.mem_insert x {y}) : x ∈ ({y} : Set X))
  obtain ⟨g, hg, hgx⟩ := not_le_iff_exists_mem_notMem.mp hnx
  obtain ⟨k, hk, hky⟩ := not_le_iff_exists_mem_notMem.mp hny
  have hgy : g ∈ φ {y} := (hcover g hg).resolve_left hgx
  have hkx : k ∈ φ {x} := (hcover k hk).resolve_right hky
  rcases hcover (g * k) (mul_mem hg hk) with h | h
  · exact hgx ((mul_mem_cancel_right hkx).mp h)
  · exact hky ((mul_mem_cancel_left hgy).mp h)

/-- Two distinct atoms commute and have distinct prime orders. -/
theorem two_atoms [Finite G] (φ : Set X ≃o Subgroup G) {x y : X} (hxy : x ≠ y) {a b : G}
    (ha : zpowers a = φ {x}) (hb : zpowers b = φ {y}) : Commute a b ∧ orderOf a ≠ orderOf b := by
  obtain ⟨z, hz⟩ := join_cyclic φ hxy
  have hax : zpowers a ≤ zpowers z := by
    rw [ha, hz]
    exact φ.monotone (by simp)
  have hby : zpowers b ≤ zpowers z := by
    rw [hb, hz]
    exact φ.monotone (by simp)
  constructor
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (hax (mem_zpowers a))
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (hby (mem_zpowers b))
    exact (Commute.refl z).zpow_zpow i j
  · -- a cyclic group has one subgroup of each order
    intro h
    have hcard : Nat.card ((zpowers a).subgroupOf (zpowers z)) =
        Nat.card ((zpowers b).subgroupOf (zpowers z)) := by
      rw [Nat.card_congr (subgroupOfEquivOfLe hax).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe hby).toEquiv, Nat.card_zpowers, Nat.card_zpowers, h]
    have heq := IsCyclic.subgroup_eq_iff_card_eq.mpr hcard
    have : zpowers a = zpowers b := by
      rw [← map_subgroupOf_eq_of_le hax, heq, map_subgroupOf_eq_of_le hby]
    rw [ha, hb] at this
    exact hxy (Set.singleton_injective (φ.injective this))

/-- In an abelian group a product of elements of pairwise coprime orders has the product of the
orders as its order, multiplying one factor at a time. -/
theorem order_of_prod {K : Type*} [CommGroup K] {ι : Type*} (a : ι → K) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (orderOf (a i)).Coprime (orderOf (a j))) :
    orderOf (∏ i ∈ s, a i) = ∏ i ∈ s, orderOf (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih' := ih fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih']
    refine (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime ?_
    rw [ih']
    exact Nat.Coprime.prod_right fun j hj => h i (Finset.mem_insert_self i s) j
      (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)

end Atoms

/-- Atom `grp.order.boolean-subgroup-lattice.proof-atoms-have-distinct-prime-orders`.
If `G` is finite and `Sub(G)` is the lattice of subsets of `X`, then `G` is cyclic of squarefree
order and `|X|` is the number of its prime divisors. The atoms are generated by elements `a x` of
prime orders `p x`; two atoms at a time, these commute and have distinct orders; the `a x` generate
`G`, so `G` is abelian with at most `∏ p x` elements, and the product of the `a x` has this order. -/
theorem boolean_lattice_by_atoms (G : Type u) [Group G] [Finite G] (X : Type v)
    (φ : Set X ≃o Subgroup G) :
    IsCyclic G ∧ Squarefree (Nat.card G) ∧ Finite X ∧
      Nat.card X = (Nat.card G).primeFactors.card := by
  classical
  have hX := finite_index_set φ
  have := Fintype.ofFinite X
  choose a ha hp using fun x => atom_prime ((φ.isAtom_iff {x}).mpr (Set.isAtom_singleton x))
  -- the `a x` generate `G`, as `X` is the join of its singletons
  have hgen : closure (Set.range a) = ⊤ := by
    have h : φ.symm (closure (Set.range a)) = ⊤ := by
      refine Set.eq_univ_of_forall fun x => ?_
      have hx : φ {x} ≤ closure (Set.range a) := by
        rw [← ha x, zpowers_le]
        exact subset_closure ⟨x, rfl⟩
      exact φ.le_symm_apply.mpr hx rfl
    rw [φ.symm_apply_eq.mp h, OrderIso.map_top]
  have hcomm : ∀ x y, a x * a y = a y * a x := by
    intro x y
    by_cases h : x = y
    · rw [h]
    · exact (two_atoms φ h (ha x) (ha y)).1
  -- each `a y` commutes with all of `G`, and then `G` is abelian
  have hcentral : ∀ y g, a y * g = g * a y := by
    intro y g
    have hle : closure (Set.range a) ≤ centralizer {a y} := by
      rw [closure_le]
      rintro _ ⟨x, rfl⟩
      exact mem_centralizer_singleton_iff.mpr (hcomm x y)
    exact (mem_centralizer_singleton_iff.mp (hle (hgen ▸ mem_top g))).symm
  have habel : ∀ g k : G, g * k = k * g := by
    intro g k
    have hle : closure (Set.range a) ≤ centralizer {k} := by
      rw [closure_le]
      rintro _ ⟨x, rfl⟩
      exact mem_centralizer_singleton_iff.mpr (hcentral x k)
    exact mem_centralizer_singleton_iff.mp (hle (hgen ▸ mem_top g))
  let _ : CommGroup G := { ‹Group G› with mul_comm := habel }
  have hinj : Function.Injective fun x => orderOf (a x) := by
    intro x y h
    by_contra hxy
    exact (two_atoms φ hxy (ha x) (ha y)).2 h
  -- every element is a product of powers of the `a x`
  have hle : Nat.card G ≤ ∏ x, orderOf (a x) := by
    let Ψ : (∀ x, zpowers (a x)) →* G :=
      ∏ x, (zpowers (a x)).subtype.comp (Pi.evalMonoidHom (fun x => zpowers (a x)) x)
    have hΨ : ∀ e, Ψ e = ∏ x, (e x : G) := fun e => by simp [Ψ]
    have htop : Ψ.range = ⊤ := by
      rw [← top_le_iff, ← hgen, closure_le]
      rintro _ ⟨x, rfl⟩
      refine ⟨Pi.mulSingle x ⟨a x, mem_zpowers _⟩, ?_⟩
      rw [hΨ, Finset.prod_eq_single x]
      · simp
      · intro y _ hy
        simp [Pi.mulSingle_eq_of_ne hy]
      · simp
    calc Nat.card G ≤ Nat.card (∀ x, zpowers (a x)) :=
          Nat.card_le_card_of_surjective Ψ (MonoidHom.range_eq_top.mp htop)
      _ = ∏ x, orderOf (a x) := by simp only [Nat.card_pi, Nat.card_zpowers]
  -- and the product of the `a x` has order `∏ p x`
  have hord : orderOf (∏ x, a x) = ∏ x, orderOf (a x) := order_of_prod a Finset.univ
    fun x _ y _ hxy => (Nat.coprime_primes (hp x) (hp y)).mpr fun h => hxy (hinj h)
  have hcard : orderOf (∏ x, a x) = Nat.card G :=
    le_antisymm (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) (hle.trans hord.ge)
  have hn : Nat.card G = ∏ p ∈ Finset.univ.image fun x => orderOf (a x), p := by
    rw [Finset.prod_image fun x _ y _ h => hinj h, ← hord, hcard]
  have hprime : ∀ p ∈ Finset.univ.image (fun x => orderOf (a x)), p.Prime := by
    intro p hp'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp'
    exact hp x
  refine ⟨isCyclic_of_orderOf_eq_card _ hcard, ?_, hX, ?_⟩
  · rw [hn]
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp' q hq' hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hprime p hp') (hprime q hq')).mpr hpq))
      fun p hp' => (hprime p hp').prime.squarefree
  · rw [hn, Nat.primeFactors_prod hprime, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Nat.card_eq_fintype_card]

end Arche.Lessons.GroupProofs.Order.SubsetLattices
