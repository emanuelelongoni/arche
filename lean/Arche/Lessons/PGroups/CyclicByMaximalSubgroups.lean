import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Arche.Lessons.PGroups.SubgroupCounts
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Tactic

/-!
# A finite `p`-group is cyclic exactly when it has at most one maximal subgroup

The maximal subgroups are the coatoms of the lattice of subgroups, and `d(G)` is `Group.rank G`, the
least number of generators.
-/

namespace Arche.Lessons.PGroups.CyclicByMaximalSubgroups

open Subgroup

/-! ### An element outside the only maximal subgroup -/

/-- A finite group with at most one maximal subgroup is cyclic. -/
theorem cyclic_of_one_maximal {G : Type*} [Group G] [Finite G]
    (h : Nat.card {M : Subgroup G // IsCoatom M} ≤ 1) : IsCyclic G := by
  have one := Finite.card_le_one_iff_subsingleton.1 h
  rcases subsingleton_or_nontrivial G with _ | _
  · infer_instance
  -- `M` is the only maximal subgroup and `x` is outside it
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra H; push Not at H; exact hM.1 (eq_top_iff.2 fun x _ => H x)
  refine isCyclic_iff_exists_zpowers_eq_top.2 ⟨x, by_contra fun hne => ?_⟩
  obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left hne
  have : N = M := congrArg Subtype.val (one.elim ⟨N, hN⟩ ⟨M, hM⟩)
  exact hx (this ▸ hle (mem_zpowers x))

/-- A finite cyclic group has at most one subgroup of each order. -/
theorem unique_of_order {G : Type*} [Group G] [Finite G] [IsCyclic G] {H K : Subgroup G}
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  -- a subgroup of order `m` is the set of solutions of `x ^ m = 1`
  have key (L : Subgroup G) : (L : Set G) = {x | x ^ Nat.card L = 1} := by
    refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_ (Set.toFinite _)
    · exact orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_natCard L hx)
    · have h1 := IsCyclic.card_pow_eq_one_le (α := G) (n := Nat.card L) Nat.card_pos
      have h2 : ({x | x ^ Nat.card L = 1} : Set G).ncard =
          (Finset.univ.filter fun x : G => x ^ Nat.card L = 1).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp
      rw [h2]
      exact h1.trans_eq rfl
  exact SetLike.coe_injective (by rw [key H, key K, h])

/-- `grp.pgroups.cyclic-iff-one-maximal.proof-element-outside-the-unique-maximal-subgroup`, which
proves `grp.pgroups.cyclic-p-group-by-maximal-subgroups`. -/
theorem element_outside {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    (IsCyclic G ↔ Nat.card {M : Subgroup G // IsCoatom M} ≤ 1) ∧
    (Nontrivial G → IsCyclic G → Nat.card {M : Subgroup G // IsCoatom M} = 1) := by
  have := Fact.mk hp
  have hn : Group.IsNilpotent G := hG.isNilpotent
  have le (h : IsCyclic G) : Nat.card {M : Subgroup G // IsCoatom M} ≤ 1 := by
    -- the maximal subgroups have index `p`, so they have the same order
    refine Finite.card_le_one_iff_subsingleton.2 ⟨fun M N => Subtype.ext (unique_of_order ?_)⟩
    have h1 := M.1.card_mul_index
    rw [← N.1.card_mul_index, hG.isCoatom_iff_index_eq_prime.1 M.2,
      hG.isCoatom_iff_index_eq_prime.1 N.2] at h1
    exact Nat.eq_of_mul_eq_mul_right hp.pos h1
  refine ⟨⟨le, cyclic_of_one_maximal⟩, fun _ h => le_antisymm (le h) ?_⟩
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  have : Nonempty {M : Subgroup G // IsCoatom M} := ⟨⟨M, hM⟩⟩
  exact Nat.card_pos

/-! ### The number of maximal subgroups -/

section Count

open Arche.Lessons.PGroups.AutOnFrattiniQuotient Arche.Lessons.PGroups.SubgroupCounts

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- There are `p ^ d` homomorphisms from `G` to the cyclic group of order `p`. -/
theorem card_forms (hG : IsPGroup p G) :
    Nat.card (G →* Multiplicative (ZMod p)) = p ^ Group.rank G := by
  classical
  obtain ⟨c⟩ := exists_basis hG
  choose x hx using fun i => QuotientGroup.mk_surjective (c.symm (.ofAdd (Pi.single i 1)))
  have gen : closure (Set.range x) = ⊤ :=
    generate x (by simp_rw [hx]; exact closure_unit_vectors c)
  -- a homomorphism is given by its values at `d` elements that lift a basis of `G/Φ(G)`
  let F (f : G →* Multiplicative (ZMod p)) : Fin (Group.rank G) → ZMod p := fun i => (f (x i)).toAdd
  have hF : Function.Bijective F := by
    constructor
    · intro f g h
      refine MonoidHom.eq_of_eqOn_dense gen ?_
      rintro _ ⟨i, rfl⟩
      exact Multiplicative.toAdd.injective (congrFun h i)
    · intro a
      let f : G →* Multiplicative (ZMod p) :=
        { toFun := fun g => .ofAdd (∑ i, a i * (c (g : G ⧸ frattini G)).toAdd i)
          map_one' := by simp
          map_mul' := fun g h => by
            rw [← ofAdd_add, ← Finset.sum_add_distrib]
            simp [mul_add] }
      refine ⟨f, funext fun j => ?_⟩
      change ∑ i, a i * (c (x j : G ⧸ frattini G)).toAdd i = a j
      rw [hx, c.apply_symm_apply]
      simp [Pi.single_apply]
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- `grp.pgroups.maximal-subgroup-count`: there are `(p ^ d - 1) / (p - 1)` maximal subgroups. -/
theorem card_maximal_subgroups (hG : IsPGroup p G) :
    (p - 1) * Nat.card {M : Subgroup G // IsCoatom M} + 1 = p ^ Group.rank G := by
  have h1 : Nat.card {M : Subgroup G // IsCoatom M} =
      Nat.card {Z : Subgroup (forms p (⊥ : Subgroup G)) // Nat.card Z = p} := by
    rw [← card_maximal hG ⊥]; simp
  have h2 : Nat.card {f : forms p (⊥ : Subgroup G) // f ^ p = 1} = p ^ Group.rank G := by
    rw [← card_forms hG]
    exact Nat.card_congr
      { toFun := fun f => f.1.1
        invFun := fun f => ⟨⟨f, mem_forms.2 bot_le⟩, Subtype.ext (pow_eq_one f)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, ← ElementsOfOrderP.card_order_p hp.out, ← ElementsOfOrderP.card_solutions hp.out, h2]

/-- (c) is equivalent to (d): the count is `0` for `d = 0`, `1` for `d = 1` and at least `p + 1` for
`d ≥ 2`. -/
theorem rank_le_one_iff (hG : IsPGroup p G) :
    Group.rank G ≤ 1 ↔ Nat.card {M : Subgroup G // IsCoatom M} ≤ 1 := by
  have h := card_maximal_subgroups hG
  have h2 := hp.out.two_le
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  constructor
  · intro hd
    have h3 : p ^ Group.rank G ≤ p := (Nat.pow_le_pow_right hp.out.pos hd).trans_eq (pow_one p)
    rw [← h] at h3
    refine Nat.le_of_mul_le_mul_left (c := p - 1) ?_ (by omega)
    omega
  · intro hc
    by_contra hd
    have h3 : p ^ 2 ≤ p ^ Group.rank G := Nat.pow_le_pow_right hp.out.pos (by omega)
    have h4 := Nat.mul_le_mul_left (p - 1) hc
    have h5 : 2 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right p h2
    omega

end Count

/-! ### Lifting one generator -/

/-- In every group (a) implies (e). -/
theorem cyclic_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (h : IsCyclic G) :
    IsCyclic (G ⧸ N) :=
  isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- In every finite group (b) implies (a): a lift of a generator of `G/Φ(G)` generates `G`. -/
theorem cyclic_of_quotient {G : Type*} [Group G] [Finite G] (h : IsCyclic (G ⧸ frattini G)) :
    IsCyclic G := by
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.1 h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  refine isCyclic_iff_exists_zpowers_eq_top.2 ⟨x, ?_⟩
  have := AutOnFrattiniQuotient.generate (fun _ : Unit => x)
    (by rw [Set.range_const, ← zpowers_eq_closure]; exact hy)
  rwa [Set.range_const, ← zpowers_eq_closure] at this

open Arche.Lessons.PGroups.AutOnFrattiniQuotient in
/-- (c) implies (a) in a finite `p`-group. -/
theorem cyclic_of_rank_le_one {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (h : Group.rank G ≤ 1) : IsCyclic G := by
  have := Fact.mk hp
  have hi := index_eq hG
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · -- the empty set generates `G`
    rw [h0, pow_zero, index_eq_card] at hi
    have := (Nat.card_eq_one_iff_unique.1 hi).1
    have e := generate (fun i : Empty => (i.elim : G)) (Subsingleton.elim _ _)
    rw [Set.range_eq_empty, Subgroup.closure_empty] at e
    have : Subsingleton G := Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top e)
    infer_instance
  · -- `π(x) ≠ 1` generates the group `G/Φ(G)` of order `p`
    rw [h1, pow_one] at hi
    obtain ⟨x, hx⟩ : ∃ x, x ∉ frattini G := by
      by_contra H; push Not at H
      rw [(eq_top_iff' _).2 H, index_top] at hi
      exact hp.one_lt.ne hi
    have hz : zpowers (x : G ⧸ frattini G) = ⊤ :=
      zpowers_eq_top_of_prime_card ((index_eq_card _).symm.trans hi)
        fun e => hx ((QuotientGroup.eq_one_iff x).1 e)
    have := generate (fun _ : Unit => x)
      (by rw [Set.range_const, ← zpowers_eq_closure]; exact hz)
    rw [Set.range_const, ← zpowers_eq_closure] at this
    exact isCyclic_iff_exists_zpowers_eq_top.2 ⟨x, this⟩

/-- The cyclic group of order `6` has more than one maximal subgroup. -/
theorem cyclic_six : IsCyclic (Multiplicative (ZMod 6)) ∧
    ¬ Nat.card {M : Subgroup (Multiplicative (ZMod 6)) // IsCoatom M} ≤ 1 := by
  refine ⟨inferInstance, fun h => ?_⟩
  have one := Finite.card_le_one_iff_subsingleton.1 h
  have c : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  have o3 : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have i3 := (zpowers (Multiplicative.ofAdd (2 : ZMod 6))).card_mul_index
  have i2 := (zpowers (Multiplicative.ofAdd (3 : ZMod 6))).card_mul_index
  rw [Nat.card_zpowers, o3, c] at i3
  rw [Nat.card_zpowers, o2, c] at i2
  have j3 : (zpowers (Multiplicative.ofAdd (2 : ZMod 6))).index = 2 := by omega
  have j2 : (zpowers (Multiplicative.ofAdd (3 : ZMod 6))).index = 3 := by omega
  have e := congrArg Subtype.val
    (one.elim ⟨_, isCoatom_of_index_prime (j3 ▸ Nat.prime_two)⟩
      ⟨_, isCoatom_of_index_prime (j2 ▸ Nat.prime_three)⟩)
  have e' := congrArg index e
  change (zpowers (Multiplicative.ofAdd (2 : ZMod 6))).index =
    (zpowers (Multiplicative.ofAdd (3 : ZMod 6))).index at e'
  omega

/-- The alternating group on five letters is perfect and not cyclic. -/
theorem alternating_five : IsCyclic (alternatingGroup (Fin 5) ⧸ commutator (alternatingGroup (Fin 5))) ∧
    ¬ IsCyclic (alternatingGroup (Fin 5)) := by
  have top : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp)
  constructor
  · have : Subsingleton (alternatingGroup (Fin 5) ⧸ commutator (alternatingGroup (Fin 5))) := by
      rw [top]; exact QuotientGroup.subsingleton_quotient_top
    infer_instance
  · intro h
    let _ := IsCyclic.commGroup (α := alternatingGroup (Fin 5))
    have bot : commutator (alternatingGroup (Fin 5)) = ⊥ := by
      rw [commutator_eq_bot_iff_center_eq_top, eq_top_iff]
      exact fun x _ => mem_center_iff.2 fun y => mul_comm y x
    have : Nontrivial (alternatingGroup (Fin 5)) :=
      Finite.one_lt_card_iff_nontrivial.1 (by
        have := two_mul_nat_card_alternatingGroup (α := Fin 5)
        rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 5 = 120 from rfl] at this
        omega)
    exact bot_ne_top (bot.symm.trans top)

universe u

/-- `grp.pgroups.cyclic-iff-one-maximal.proof-lift-one-generator`: the five equivalent conditions for
a finite `p`-group, and the remarks of the statement on groups in general. -/
theorem lift_one_generator :
    (∀ (p : ℕ) (G : Type u) [Group G] [Finite G], p.Prime → IsPGroup p G →
      [IsCyclic G, IsCyclic (G ⧸ frattini G), Group.rank G ≤ 1,
        Nat.card {M : Subgroup G // IsCoatom M} ≤ 1, IsCyclic (G ⧸ commutator G)].TFAE ∧
      (Nontrivial G → (Nat.card {M : Subgroup G // IsCoatom M} ≤ 1 ↔
        Nat.card {M : Subgroup G // IsCoatom M} = 1))) ∧
    (∀ (G : Type u) [Group G], IsCyclic G →
      IsCyclic (G ⧸ frattini G) ∧ IsCyclic (G ⧸ commutator G)) ∧
    (∀ (G : Type u) [Group G] [Finite G],
      (Nat.card {M : Subgroup G // IsCoatom M} ≤ 1 → IsCyclic G) ∧
      (IsCyclic (G ⧸ frattini G) → IsCyclic G)) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsCyclic G ∧ ¬ Nat.card {M : Subgroup G // IsCoatom M} ≤ 1) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), IsCyclic (G ⧸ commutator G) ∧ ¬ IsCyclic G) := by
  refine ⟨fun p G _ _ hp hG => ?_, fun G _ h => ⟨cyclic_quotient _ h, cyclic_quotient _ h⟩,
    fun G _ _ => ⟨cyclic_of_one_maximal, cyclic_of_quotient⟩,
    ⟨_, _, inferInstance, cyclic_six⟩, ⟨_, _, inferInstance, alternating_five⟩⟩
  have := Fact.mk hp
  constructor
  · tfae_have 1 → 5 := cyclic_quotient _
    tfae_have 5 → 2 := fun h => by
      -- `G' ≤ Φ(G)`, so `G/Φ(G)` is an image of `G/G'`
      have le : commutator G ≤ frattini G := by
        rw [commutator_eq_closure, closure_le]
        rintro _ ⟨x, y, rfl⟩
        exact AutOnFrattiniQuotient.commutator_mem_frattini hG x y
      refine isCyclic_of_surjective
        (QuotientGroup.map (commutator G) (frattini G) (MonoidHom.id G) le) fun y => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨(g : G ⧸ commutator G), rfl⟩
    tfae_have 2 → 3 := fun h => by
      -- a generator has order `1` or `p`
      obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ frattini G)
      have h1 : p ^ Group.rank G ∣ p ^ 1 := by
        rw [← AutOnFrattiniQuotient.index_eq hG, index_eq_card, ← hy, pow_one]
        exact orderOf_dvd_of_pow_eq_one (AutOnFrattiniQuotient.quotient_pow hG y)
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
    tfae_have 3 ↔ 4 := rank_le_one_iff hG
    tfae_have 3 → 1 := cyclic_of_rank_le_one hp hG
    tfae_finish
  · intro _
    obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
    have : Nonempty {M : Subgroup G // IsCoatom M} := ⟨⟨M, hM⟩⟩
    have pos : 0 < Nat.card {M : Subgroup G // IsCoatom M} := Nat.card_pos
    omega

end Arche.Lessons.PGroups.CyclicByMaximalSubgroups
