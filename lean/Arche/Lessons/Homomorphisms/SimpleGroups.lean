import Mathlib
import Arche.Lessons.Homomorphisms.CharacteristicSubgroups
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Homomorphisms.FirstIsomorphism
import Arche.Lessons.Homomorphisms.Correspondence
import Arche.Lessons.Homomorphisms.SecondIsomorphism

namespace Arche.Lessons.Homomorphisms.SimpleGroups

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

section

variable {G : Type*} [Group G]

def SimpleByNormals (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤

def MaximalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ L : Subgroup G, L.Normal → M ≤ L → L = M ∨ L = ⊤

-- homs-from-simple.proof-the-kernel-is-normal
theorem homFromSimpleByKernel {H : Type*} [Group H] (simple : SimpleByNormals G)
    (f : G →* H) : Function.Injective f ∨ ∀ g, f g = 1 := by
  rcases simple.2 f.ker inferInstance with bottom | top
  · exact Or.inl (f.ker_eq_bot_iff.mp bottom)
  · exact Or.inr fun g => MonoidHom.mem_ker.mp (top ▸ mem_top g)

theorem simpleByProjection (nontrivial : Nontrivial G)
    (dichotomy : ∀ (N : Subgroup G) [N.Normal],
      Function.Injective (QuotientGroup.mk' N) ∨ ∀ g, QuotientGroup.mk' N g = 1) :
    SimpleByNormals G := by
  refine ⟨nontrivial, fun N hN => ?_⟩
  let : N.Normal := hN
  rcases dichotomy N with injective | trivial
  · exact Or.inl (by simpa using (QuotientGroup.mk' N).ker_eq_bot_iff.mpr injective)
  · right
    apply eq_top_iff.mpr
    intro g _
    exact (QuotientGroup.eq_one_iff g).mp (trivial g)

noncomputable def simpleHomImageOfInjective {H : Type*} [Group H]
    (f : G →* H) (injective : Function.Injective f) : f.range ≃* G :=
  (firstIsoByChecking f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (f.ker_eq_bot_iff.mpr injective)).trans
      QuotientGroup.quotientBot)

theorem simpleHomImageOfTrivial {H : Type*} [Group H]
    (f : G →* H) (trivial : ∀ g, f g = 1) : f.range = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨g, rfl⟩
  exact mem_bot.mpr (trivial g)

private theorem followsFromPrimeOrder (prime : (Nat.card G).Prime) (H : Subgroup G) :
    H = ⊥ ∨ H = ⊤ := by
  let : Finite G := Nat.finite_of_card_ne_zero prime.ne_zero
  rcases (Nat.dvd_prime prime).mp H.card_subgroup_dvd_card with one | full
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H one)
  · exact Or.inr (Subgroup.eq_top_of_card_eq H full)

private theorem generatorOfTwoSubgroups (only : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤)
    (a : G) (a_ne : a ≠ 1) : zpowers a = ⊤ := by
  rcases only (zpowers a) with bot | top
  · exact (a_ne (mem_bot.mp (bot ▸ mem_zpowers a))).elim
  · exact top

private theorem oddPowerFromSquare {a b : G} (b_mem : b ∈ zpowers a)
    (square : a = b ^ 2) : ∃ k : ℤ, k ≠ 0 ∧ a ^ k = 1 := by
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp b_mem
  refine ⟨j * 2 - 1, by omega, ?_⟩
  have eq : a ^ (j * 2) = a := by
    rw [zpow_mul, zpow_ofNat]
    exact square.symm
  rw [zpow_sub, eq, zpow_one, mul_inv_cancel]

-- simple-abelian.proof-name-a-subgroup
theorem primeOrderByNamingSubgroups [Nontrivial G]
    (only : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) :
    IsCyclic G ∧ (Nat.card G).Prime := by
  obtain ⟨a, a_ne⟩ := exists_ne (1 : G)
  have gen := generatorOfTwoSubgroups only a a_ne
  have card : Nat.card G = orderOf a := by
    rw [← Nat.card_zpowers a, gen, Subgroup.card_top]
  refine ⟨⟨a, fun x => mem_zpowers_iff.mp (gen ▸ mem_top x)⟩, ?_⟩
  have finite : IsOfFinOrder a := by
    by_contra infinite
    have a2 : a ^ (2 : ℕ) ≠ 1 := fun h =>
      infinite (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩)
    have gen2 := generatorOfTwoSubgroups only (a ^ (2 : ℕ)) a2
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (gen2 ▸ mem_top a)
    apply infinite
    have eq : a ^ ((2 : ℤ) * j) = a := by
      rw [zpow_mul, zpow_ofNat]
      exact hj
    have pow1 : a ^ ((2 : ℤ) * j - 1) = 1 := by rw [zpow_sub, eq, zpow_one, mul_inv_cancel]
    exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨2 * j - 1, by omega, pow1⟩
  have two : 2 ≤ orderOf a := by
    have positive := finite.orderOf_pos
    have ne1 : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp a_ne
    omega
  rw [card]
  apply Nat.prime_def_lt.mpr
  refine ⟨two, fun r small divides => ?_⟩
  by_contra ne1
  have rpos : 0 < r := Nat.pos_of_dvd_of_pos divides finite.orderOf_pos
  have order : orderOf (a ^ r) = orderOf a / r :=
    orderOf_pow_of_dvd rpos.ne' divides
  have mul := Nat.div_mul_cancel divides
  have bounds : 1 < orderOf a / r ∧ orderOf a / r < orderOf a := by
    constructor
    · by_contra no
      have pos : 0 < orderOf a / r := Nat.div_pos (Nat.le_of_dvd finite.orderOf_pos divides) rpos
      have one : orderOf a / r = 1 := by omega
      rw [one, one_mul] at mul
      omega
    · exact Nat.div_lt_self finite.orderOf_pos (by omega)
  rcases only (zpowers (a ^ r)) with bot | top
  · have one : orderOf (a ^ r) = 1 := orderOf_eq_one_iff.mpr (mem_bot.mp
      (bot ▸ mem_zpowers (a ^ r)))
    omega
  · have full : orderOf (a ^ r) = orderOf a := by
      rw [← Nat.card_zpowers, top, Subgroup.card_top, card]
    omega

end

section

variable {G : Type*} [CommGroup G]

theorem simpleAbelianByNamingSubgroups :
    SimpleByNormals G ↔ IsCyclic G ∧ (Nat.card G).Prime := by
  constructor
  · rintro ⟨nontrivial, only⟩
    let := nontrivial
    exact primeOrderByNamingSubgroups (fun H => only H inferInstance)
  · rintro ⟨_, prime⟩
    refine ⟨?_, fun H _ => followsFromPrimeOrder prime H⟩
    by_contra hn
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hn
    have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
    exact prime.ne_one this

def integerPowerMap (n : ℤ) : G →* G where
  toFun x := x ^ n
  map_one' := one_zpow _
  map_mul' x y := (Commute.all x y).mul_zpow n

-- simple-abelian.proof-power-maps
theorem simpleAbelianByPowerMaps (simple : SimpleByNormals G) :
    IsCyclic G ∧ (Nat.card G).Prime := by
  let := simple.1
  obtain ⟨a, a_ne⟩ := exists_ne (1 : G)
  have gen := generatorOfTwoSubgroups (fun H => simple.2 H inferInstance) a a_ne
  have card : Nat.card G = orderOf a := by
    rw [← Nat.card_zpowers a, gen, Subgroup.card_top]
  refine ⟨⟨a, fun x => mem_zpowers_iff.mp (gen ▸ mem_top x)⟩, ?_⟩
  by_cases torsion : ∃ b : G, b ≠ 1 ∧ IsOfFinOrder b
  · obtain ⟨b, b_ne, finite⟩ := torsion
    have big : orderOf b ≠ 1 := mt orderOf_eq_one_iff.mp b_ne
    obtain ⟨q, prime, divides⟩ := Nat.exists_prime_and_dvd big
    have qorder : orderOf (b ^ (orderOf b / q)) = q :=
      orderOf_pow_orderOf_div finite.orderOf_pos.ne' divides
    let power : G →* G := integerPowerMap q
    have witness : b ^ (orderOf b / q) ∈ power.ker := by
      apply MonoidHom.mem_ker.mpr
      change (b ^ (orderOf b / q)) ^ (q : ℤ) = 1
      rw [zpow_natCast, ← orderOf_dvd_iff_pow_eq_one, qorder]
    have full : power.ker = ⊤ := by
      rcases simple.2 power.ker inferInstance with bot | top
      · have : orderOf (b ^ (orderOf b / q)) = 1 :=
          orderOf_eq_one_iff.mpr (mem_bot.mp (bot ▸ witness))
        exact (prime.ne_one (qorder ▸ this)).elim
      · exact top
    have apow : a ^ q = 1 := by
      have h := MonoidHom.mem_ker.mp (full ▸ mem_top a : a ∈ power.ker)
      change a ^ (q : ℤ) = 1 at h
      simpa only [zpow_natCast] using h
    rcases (Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one apow) with one | eq
    · exact (a_ne (orderOf_eq_one_iff.mp one)).elim
    · simpa only [card, eq] using prime
  · have onto (n : ℕ) (positive : 0 < n) :
        Function.Surjective (integerPowerMap (G := G) n) := by
      let p : G →* G := integerPowerMap n
      have bot : p.ker = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        apply mem_bot.mpr
        by_contra ne
        apply torsion
        refine ⟨x, ne, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, ?_⟩⟩
        have h := MonoidHom.mem_ker.mp hx
        change x ^ (n : ℤ) = 1 at h
        simpa only [zpow_natCast] using h
      have injective := p.ker_eq_bot_iff.mp bot
      rcases simple.2 p.range inferInstance with trivial | full
      · have : p a = 1 := mem_bot.mp (trivial ▸ (show p a ∈ p.range from ⟨a, rfl⟩))
        exact (a_ne (injective (this.trans p.map_one.symm))).elim
      · exact MonoidHom.range_eq_top.mp full
    obtain ⟨b, hb⟩ := onto 2 (by decide) a
    have square : a = b ^ (2 : ℕ) := by
      change b ^ ((2 : ℕ) : ℤ) = a at hb
      simpa only [zpow_natCast] using hb.symm
    obtain ⟨k, k_ne, hpow⟩ := oddPowerFromSquare (gen ▸ mem_top b) square
    exact (torsion ⟨a, a_ne, isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, k_ne, hpow⟩⟩).elim

end

section

variable {G : Type*} [Group G]

open Arche.Lessons.Homomorphisms.Correspondence

-- maximal-normal-subgroup.proof-correspondence-of-normal-subgroups
theorem maximalNormalIffSimpleQuotient (M : Subgroup G) [M.Normal] :
    MaximalNormal M ↔ SimpleByNormals (G ⧸ M) := by
  let e := quotientCorrespondenceByTransportedProjection M
  obtain ⟨bottom, top⟩ := subgroupOrderIsoCarriesEndpoints M e
  have asMap (L : SubgroupsAbove M) : e L = L.val.map (QuotientGroup.mk' M) := rfl
  constructor
  · rintro ⟨_, proper, maximal⟩
    refine ⟨QuotientGroup.nontrivial_iff.mpr proper, fun Q normal => ?_⟩
    let L := e.symm Q
    have equality : L.val.map (QuotientGroup.mk' M) = Q := (asMap L).symm.trans (e.apply_symm_apply Q)
    have preimage : Q.comap (QuotientGroup.mk' M) = L.val := by
      rw [← equality, Subgroup.comap_map_eq_self]
      rw [QuotientGroup.ker_mk']
      exact L.property
    have normalL : L.val.Normal := preimage ▸ normal.comap (QuotientGroup.mk' M)
    rcases maximal L.val normalL L.property with h | h
    · have eq : L = ⟨M, show M ≤ M from le_rfl⟩ := Subtype.ext h
      exact Or.inl (by rw [← e.apply_symm_apply Q, show e.symm Q = L from rfl, eq, bottom])
    · have eq : L = ⟨⊤, show M ≤ ⊤ from le_top⟩ := Subtype.ext h
      exact Or.inr (by rw [← e.apply_symm_apply Q, show e.symm Q = L from rfl, eq, top])
  · rintro ⟨nontrivial, only⟩
    refine ⟨inferInstance, QuotientGroup.nontrivial_iff.mp nontrivial, fun L normal above => ?_⟩
    let A : SubgroupsAbove M := ⟨L, above⟩
    have hn : (e A).Normal := by
      rw [asMap]
      exact normal.map _ (QuotientGroup.mk'_surjective M)
    rcases only (e A) hn with h | h
    · exact Or.inl (congrArg Subtype.val (e.injective (h.trans bottom.symm)))
    · exact Or.inr (congrArg Subtype.val (e.injective (h.trans top.symm)))

theorem existsMaximalNormalByLargestOrder [Finite G] (N : Subgroup G) [N.Normal]
    (proper : N ≠ ⊤) : ∃ M : Subgroup G, N ≤ M ∧ MaximalNormal M := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let candidates := Finset.univ.filter fun L : Subgroup G => N ≤ L ∧ L.Normal ∧ L ≠ ⊤
  have contains : N ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, inferInstance, proper⟩
  obtain ⟨M, hM, maximum⟩ := candidates.exists_max_image (fun L => Nat.card L) ⟨N, contains⟩
  obtain ⟨_, above, normal, properM⟩ := Finset.mem_filter.mp hM
  refine ⟨M, above, normal, properM, fun L normalL inc => ?_⟩
  by_cases eq : L = M
  · exact Or.inl eq
  · right
    by_contra properL
    have hL : L ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, above.trans inc, normalL, properL⟩
    exact (not_lt_of_ge (maximum L hL)) (Subgroup.card_lt_of_lt (lt_of_le_of_ne inc (Ne.symm eq)))

end

section

open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.SecondIsomorphism

section

variable {G : Type*} [Group G]

-- two-maximal-normal.proof-solve-for-an-element, part 1
theorem maximalNormalsFactor {M N : Subgroup G} (maxM : MaximalNormal M)
    (maxN : MaximalNormal N) (distinct : M ≠ N) :
    (M : Set G) * (N : Set G) = Set.univ := by
  let : M.Normal := maxM.1
  let : N.Normal := maxN.1
  have prodNormal : (M ⊔ N).Normal := by
    constructor
    intro x hx g
    change x ∈ ((M ⊔ N : Subgroup G) : Set G) at hx
    rw [normalProductByProjectionIsJoin M N] at hx
    obtain ⟨m, hm, n, hn, rfl⟩ := hx
    change g * (m * n) * g⁻¹ ∈ ((M ⊔ N : Subgroup G) : Set G)
    rw [normalProductByProjectionIsJoin M N]
    refine ⟨g * m * g⁻¹, maxM.1.conj_mem m hm g,
      g * n * g⁻¹, maxN.1.conj_mem n hn g, ?_⟩
    group
  have join : M ⊔ N = ⊤ := by
    rcases maxM.2.2 _ prodNormal le_sup_left with same | top
    · have h : N ≤ M := same ▸ le_sup_right
      rcases maxN.2.2 _ maxM.1 h with eq | top
      · exact (distinct eq).elim
      · exact (maxM.2.1 top).elim
    · exact top
  rw [← normalProductByProjectionIsJoin M N, join, coe_top]

theorem overlapNormalByConjugation (M N : Subgroup G) [m : M.Normal] [n : N.Normal] :
    (M ⊓ N).Normal :=
  ⟨fun x hx g => ⟨m.conj_mem x hx.1 g, n.conj_mem x hx.2 g⟩⟩

private theorem joinOfFullProduct (M N : Subgroup G) [N.Normal]
    (full : (M : Set G) * (N : Set G) = Set.univ) : M ⊔ N = ⊤ := by
  apply SetLike.coe_injective
  rw [normalProductByProjectionIsJoin M N, full, coe_top]

private noncomputable def isoFromRestrictionOfProjection (H M : Subgroup G) [M.Normal]
    (full : (H : Set G) * (M : Set G) = Set.univ) :
    H ⧸ M.subgroupOf H ≃* G ⧸ M := by
  let f := restrictedProjection H M
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
    obtain ⟨h, hh, m, hm, rfl⟩ : x ∈ (H : Set G) * (M : Set G) := by
      rw [full]
      exact Set.mem_univ _
    refine ⟨⟨h, hh⟩, ?_⟩
    have hm' := (QuotientGroup.eq_one_iff m).mpr hm
    change QuotientGroup.mk' M h = QuotientGroup.mk' M (h * m)
    rw [map_mul, show QuotientGroup.mk' M m = 1 from hm', mul_one]
  exact (QuotientGroup.quotientMulEquivOfEq (restrictedProjectionKernel H M).symm).trans
    (firstIsoOntoTarget f onto)

-- Part 2: apply the second isomorphism theorem with the factors exchanged.
noncomputable def firstFactorQuotientBySecondIso (M N : Subgroup G) [M.Normal] [N.Normal]
    (full : (M : Set G) * (N : Set G) = Set.univ) :
    G ⧸ M ≃* N ⧸ M.subgroupOf N :=
  (isoFromRestrictionOfProjection N M (by rwa [normalProductPermutesByProjection M N] at full)).symm

noncomputable def secondFactorQuotientBySecondIso (M N : Subgroup G) [N.Normal]
    (full : (M : Set G) * (N : Set G) = Set.univ) :
    G ⧸ N ≃* M ⧸ N.subgroupOf M :=
  (isoFromRestrictionOfProjection M N full).symm

theorem simpleByNormalsOfIso {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (simple : SimpleByNormals B) : SimpleByNormals A := by
  let : Nontrivial B := simple.1
  refine ⟨e.symm.injective.nontrivial, fun L normal => ?_⟩
  let map := e.mapSubgroup
  have mappedNormal : (map L).Normal := normal.map e.toMonoidHom e.surjective
  rcases simple.2 (map L) mappedNormal with h | h
  · exact Or.inl (map.injective (h.trans map.map_bot.symm))
  · exact Or.inr (map.injective (h.trans map.map_top.symm))

theorem overlapMaximalInBoth {M N : Subgroup G} (maxM : MaximalNormal M)
    (maxN : MaximalNormal N) (distinct : M ≠ N) :
    MaximalNormal (M.subgroupOf N) ∧ MaximalNormal (N.subgroupOf M) := by
  let : M.Normal := maxM.1
  let : N.Normal := maxN.1
  have full := maximalNormalsFactor maxM maxN distinct
  have simpleM := (maximalNormalIffSimpleQuotient M).mp maxM
  have simpleN := (maximalNormalIffSimpleQuotient N).mp maxN
  exact ⟨(maximalNormalIffSimpleQuotient _).mpr
    (simpleByNormalsOfIso (firstFactorQuotientBySecondIso M N full).symm simpleM),
    (maximalNormalIffSimpleQuotient _).mpr
    (simpleByNormalsOfIso (secondFactorQuotientBySecondIso M N full).symm simpleN)⟩

def pairedProjections (M N : Subgroup G) [M.Normal] [N.Normal] :
    G →* (G ⧸ M) × (G ⧸ N) :=
  (QuotientGroup.mk' M).prod (QuotientGroup.mk' N)

theorem pairedProjectionsKernel (M N : Subgroup G) [M.Normal] [N.Normal] :
    (pairedProjections M N).ker = M ⊓ N := by
  ext g
  rw [MonoidHom.mem_ker, mem_inf]
  change ((g : G ⧸ M), (g : G ⧸ N)) = (1, 1) ↔ _
  rw [Prod.mk.injEq, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]

-- Part 3, proof A: factor a⁻¹b and use am = bn⁻¹.
theorem pairedProjectionsOntoBySolving (M N : Subgroup G) [M.Normal] [N.Normal]
    (full : (M : Set G) * (N : Set G) = Set.univ) :
    Function.Surjective (pairedProjections M N) := by
  rintro ⟨u, v⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective M u
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N v
  obtain ⟨m, hm, n, hn, factor⟩ : a⁻¹ * b ∈ (M : Set G) * (N : Set G) := by
    rw [full]
    exact Set.mem_univ _
  change m * n = a⁻¹ * b at factor
  have both : a * m = b * n⁻¹ := by
    calc
      a * m = a * (m * n) * n⁻¹ := by group
      _ = b * n⁻¹ := by rw [factor]; group
  refine ⟨a * m, Prod.ext ?_ ?_⟩
  · change QuotientGroup.mk' M (a * m) = QuotientGroup.mk' M a
    rw [map_mul, show QuotientGroup.mk' M m = 1 from (QuotientGroup.eq_one_iff m).mpr hm, mul_one]
  · change QuotientGroup.mk' N (a * m) = QuotientGroup.mk' N b
    rw [both, map_mul, map_inv, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).mpr hn]
    simp

private theorem restrictionOntoByProduct (H K : Subgroup G) [K.Normal]
    (full : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Surjective (restrictedProjection H K) := by
  intro u
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K u
  obtain ⟨h, hh, k, hk, rfl⟩ : x ∈ (H : Set G) * (K : Set G) := by
    rw [full]
    exact Set.mem_univ _
  refine ⟨⟨h, hh⟩, ?_⟩
  change QuotientGroup.mk' K h = QuotientGroup.mk' K (h * k)
  rw [map_mul, show QuotientGroup.mk' K k = 1 from (QuotientGroup.eq_one_iff k).mpr hk, mul_one]

-- Part 3, proof B: multiply the two coordinate subgroups of the image.
theorem pairedProjectionsOntoByBothFactors (M N : Subgroup G) [M.Normal] [N.Normal]
    (full : (M : Set G) * (N : Set G) = Set.univ) :
    Function.Surjective (pairedProjections M N) := by
  let f := pairedProjections M N
  have swapped := full
  rw [normalProductPermutesByProjection M N] at swapped
  rintro ⟨u, v⟩
  obtain ⟨n, hn⟩ := restrictionOntoByProduct N M swapped u
  obtain ⟨m, hm⟩ := restrictionOntoByProduct M N full v
  have left : (u, 1) ∈ f.range := by
    refine ⟨n, Prod.ext hn ?_⟩
    exact (QuotientGroup.eq_one_iff n.val).mpr n.property
  have right : (1, v) ∈ f.range := by
    refine ⟨m, Prod.ext ?_ hm⟩
    exact (QuotientGroup.eq_one_iff m.val).mpr m.property
  have both := f.range.mul_mem left right
  change (u, v) ∈ f.range
  simpa only [Prod.mk_mul_mk, mul_one, one_mul] using both

noncomputable def pairedProjectionsQuotient (M N : Subgroup G) [M.Normal] [N.Normal]
    (onto : Function.Surjective (pairedProjections M N)) :
    G ⧸ (M ⊓ N) ≃* (G ⧸ M) × (G ⧸ N) :=
  (QuotientGroup.quotientMulEquivOfEq (pairedProjectionsKernel M N).symm).trans
    (firstIsoOntoTarget _ onto)

theorem pairedProjectionsQuotient_apply (M N : Subgroup G) [M.Normal] [N.Normal]
    (onto : Function.Surjective (pairedProjections M N)) (g : G) :
    pairedProjectionsQuotient M N onto g = ((g : G ⧸ M), (g : G ⧸ N)) := rfl

end

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.Correspondence

section

variable {G : Type*} [Group G]

-- unique-maximal-subgroup.proof-normal-then-correspondence, part 1
theorem uniqueMaximalFixedByAutomorphisms (M : Subgroup G) (maximal : IsCoatom M)
    (unique : ∀ L : Subgroup G, IsCoatom L → L = M) (f : MulAut G) :
    M.map f.toMonoidHom = M := by
  let e := f.mapSubgroup
  have e_top : e ⊤ = ⊤ := e.map_top
  apply unique
  refine ⟨?_, ?_⟩
  · intro eq
    exact maximal.1 (e.injective (eq.trans e_top.symm))
  · intro L strict
    change e M < L at strict
    have inverseStrict : M < e.symm L := e.lt_iff_lt.mp (by simpa only [e.apply_symm_apply] using strict)
    have inverseTop := maximal.2 (e.symm L) inverseStrict
    rw [← e.apply_symm_apply L, inverseTop, e_top]

theorem uniqueMaximalNormalByInnerAutomorphisms (M : Subgroup G) (maximal : IsCoatom M)
    (unique : ∀ L : Subgroup G, IsCoatom L → L = M) : M.Normal := by
  constructor
  intro x hx g
  have member : MulAut.conj g x ∈ M.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
  rwa [uniqueMaximalFixedByAutomorphisms M maximal unique] at member

-- Part 2: the ordinary subgroup correspondence has two points.
theorem uniqueMaximalPrimeQuotient (M : Subgroup G) [M.Normal] (maximal : IsCoatom M) :
    IsCyclic (G ⧸ M) ∧ (Nat.card (G ⧸ M)).Prime := by
  let : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr maximal.1
  let e := quotientCorrespondenceByTransportedProjection M
  obtain ⟨bottom, top⟩ := subgroupOrderIsoCarriesEndpoints M e
  apply primeOrderByNamingSubgroups
  intro Q
  let L := e.symm Q
  obtain ⟨_, maxProperty⟩ := isCoatom_iff_ge_of_le.mp maximal
  by_cases eq : L.val = ⊤
  · have eq' : L = ⟨⊤, show M ≤ ⊤ from le_top⟩ := Subtype.ext eq
    exact Or.inr ((e.apply_symm_apply Q).symm.trans ((congrArg e eq').trans top))
  · have same : L.val = M := le_antisymm (maxProperty L.val eq L.property) L.property
    have eq' : L = ⟨M, show M ≤ M from le_rfl⟩ := Subtype.ext same
    exact Or.inl ((e.apply_symm_apply Q).symm.trans ((congrArg e eq').trans bottom))

-- Finite generators all lie in one member of a chain if its union is the whole group.
private theorem chainContainsFiniteGenerators (S : Finset G) (c : Set (Subgroup G))
    (hne : c.Nonempty) (chain : IsChain (· ≤ ·) c) (full : sSup c = ⊤) :
    ∃ H ∈ c, (S : Set G) ⊆ H := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      obtain ⟨H, hH⟩ := hne
      exact ⟨H, hH, by simp⟩
  | @insert a s _ ih =>
      obtain ⟨H, hH, hs⟩ := ih
      have ha : a ∈ sSup c := full ▸ mem_top a
      obtain ⟨K, hK, hak⟩ := (mem_sSup_of_directedOn hne chain.directedOn).mp ha
      obtain ⟨L, hL, hl, kl⟩ := chain.directedOn H hH K hK
      refine ⟨L, hL, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact kl hak
      · exact hl (hs hx)

private theorem maximalSubgroupExistsForFg [Group.FG G] (H : Subgroup G)
    (proper : H ≠ ⊤) : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  let candidates : Set (Subgroup G) := {K | K ≠ ⊤}
  have start : H ∈ candidates := proper
  obtain ⟨_, generators, _, generates⟩ := (Group.fg_iff' (G := G)).mp inferInstance
  obtain ⟨M, hm, maximal⟩ := zorn_le_nonempty₀ candidates (by
    intro c candidatesC chain K hK
    refine ⟨sSup c, ?_, fun L hL => le_sSup hL⟩
    change sSup c ≠ ⊤
    intro full
    obtain ⟨L, hL, all⟩ := chainContainsFiniteGenerators generators c ⟨K, hK⟩ chain full
    have topLe : ⊤ ≤ L := by
      rw [← generates]
      exact Subgroup.closure_le _ |>.mpr all
    exact candidatesC hL (top_unique topLe)) H start
  refine ⟨M, ⟨maximal.1, ?_⟩, hm⟩
  intro K strict
  by_contra notTop
  exact strict.ne ((maximal.2 (show K ∈ candidates from notTop) strict.le).antisymm strict.le).symm

-- Part 3: choose one element outside the unique maximal subgroup.
theorem generatorOutsideUniqueMaximal [Group.FG G] (M : Subgroup G) (maximal : IsCoatom M)
    (unique : ∀ L : Subgroup G, IsCoatom L → L = M) :
    ∃ g : G, g ∉ M ∧ zpowers g = ⊤ := by
  obtain ⟨g, _, out⟩ := exists_mem_notMem_of_lt maximal.lt_top
  refine ⟨g, out, ?_⟩
  by_contra proper
  obtain ⟨L, maxL, above⟩ := maximalSubgroupExistsForFg (zpowers g) proper
  exact out (unique L maxL ▸ above (mem_zpowers g))

theorem uniqueMaximalPrimePowerByIndices [Group.FG G] (M : Subgroup G) (maximal : IsCoatom M)
    (unique : ∀ L : Subgroup G, IsCoatom L → L = M) :
    IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ Nat.card G = p ^ k ∧
      Nat.card M = p ^ (k - 1) := by
  obtain ⟨g, out, gen⟩ := generatorOutsideUniqueMaximal M maximal unique
  have card : Nat.card G = orderOf g := by rw [← Nat.card_zpowers g, gen, Subgroup.card_top]
  refine ⟨isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, gen⟩, ?_⟩
  have npos : orderOf g ≠ 0 := by
    intro infinite
    have two : (zpowers (g ^ (2 : ℤ))).index = 2 := by rw [index_zpowers_zpow gen, infinite]; decide
    have three : (zpowers (g ^ (3 : ℤ))).index = 3 := by rw [index_zpowers_zpow gen, infinite]; decide
    have h₂ := unique _ (isCoatom_of_index_prime (two.symm ▸ Nat.prime_two))
    have h₃ := unique _ (isCoatom_of_index_prime (three.symm ▸ Nat.prime_three))
    have equality := congrArg Subgroup.index (h₂.trans h₃.symm)
    omega
  have neOne : orderOf g ≠ 1 := by
    intro one
    exact out ((orderOf_eq_one_iff.mp one).symm ▸ M.one_mem)
  obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd neOne
  have idx (q : ℕ) (qdvd : q ∣ orderOf g) :
      (zpowers (g ^ (q : ℤ))).index = q := by
    rw [index_zpowers_zpow gen, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
      Int.natAbs_natCast, Nat.gcd_eq_left qdvd]
  have equalM (q : ℕ) (pq : q.Prime) (qdvd : q ∣ orderOf g) :
      zpowers (g ^ (q : ℤ)) = M :=
    unique _ (isCoatom_of_index_prime ((idx q qdvd).symm ▸ pq))
  have only {q : ℕ} (pq : q.Prime) (qdvd : q ∣ orderOf g) : q = p := by
    rw [← idx q qdvd, ← idx p divides, equalM q pq qdvd, equalM p prime divides]
  let k := (orderOf g).primeFactorsList.length
  have power : orderOf g = p ^ k := Nat.eq_prime_pow_of_unique_prime_dvd npos only
  have positive : 0 < k := by
    by_contra h
    have zero : k = 0 := by omega
    exact neOne (by simp [power, zero])
  refine ⟨p, k, prime, positive, card.trans power, ?_⟩
  rw [← equalM p prime divides, Nat.card_zpowers, zpow_natCast,
    orderOf_pow_of_dvd prime.ne_zero divides, power]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  rw [hj, Nat.succ_sub_one, pow_succ, Nat.mul_div_cancel _ prime.pos]

-- Converse: each subgroup of order p^j below the top lies in ⟨g^p⟩.
theorem cyclicPrimePowerUniqueMaximal (g : G) (gen : zpowers g = ⊤)
    (p k : ℕ) (prime : p.Prime) (positive : 0 < k) (order : orderOf g = p ^ k) :
    IsCoatom (zpowers (g ^ p)) ∧ ∀ L : Subgroup G, IsCoatom L → L = zpowers (g ^ p) := by
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, gen⟩
  have card : Nat.card G = p ^ k := by rw [← Nat.card_zpowers g, gen, Subgroup.card_top] at order; exact order
  let : Finite G := Nat.finite_of_card_ne_zero (card ▸ (pow_ne_zero _ prime.ne_zero))
  let M := zpowers (g ^ p)
  have pdvd : p ∣ orderOf g := by rw [order]; exact dvd_pow_self p positive.ne'
  have max : IsCoatom M := by
    have idx := index_zpowers_zpow gen (p : ℤ)
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
      Nat.gcd_eq_left pdvd, zpow_natCast] at idx
    exact isCoatom_of_index_prime (idx.symm ▸ prime)
  have cardM : Nat.card M = p ^ (k - 1) := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd prime.ne_zero pdvd, order]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [Nat.succ_sub_one, pow_succ, Nat.mul_div_cancel _ prime.pos]
  refine ⟨max, fun L maxL => ?_⟩
  have divides := L.card_subgroup_dvd_card
  rw [card] at divides
  obtain ⟨j, jle, lj⟩ := (Nat.dvd_prime_pow prime).mp divides
  have jlt : j < k := by
    apply lt_of_le_of_ne jle
    intro eq
    exact maxL.1 (L.eq_top_of_card_eq (by rw [lj, eq, card]))
  have inside : L ≤ M := IsCyclic.subgroup_le_iff_card_dvd.mpr (by
    rw [lj, cardM]
    exact (Nat.pow_dvd_pow_iff_le_right prime.one_lt).mpr (by omega))
  exact le_antisymm inside ((isCoatom_iff_ge_of_le.mp maxL).2 _ max.1 inside)

end

end

section

open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.SecondIsomorphism

section

universe u

variable {N G Q : Type u} [Group N] [Group G] [Group Q]

def ShortExactPair (i : N →* G) (p : G →* Q) : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧ i.range = p.ker

-- short-exact-sequence.proof-kernel-and-first-isomorphism
theorem shortExactImageNormal (i : N →* G) (p : G →* Q) (exactness : ShortExactPair i p) :
    i.range.Normal := exactness.2.2.symm ▸ p.normal_ker

noncomputable def shortExactImageIso (i : N →* G) (p : G →* Q)
    (exactness : ShortExactPair i p) : N ≃* i.range :=
  MonoidHom.ofInjective exactness.1

noncomputable def shortExactQuotientIso (i : N →* G) (p : G →* Q)
    (exactness : ShortExactPair i p) :
    letI := shortExactImageNormal i p exactness
    G ⧸ i.range ≃* Q := by
  letI := shortExactImageNormal i p exactness
  exact (QuotientGroup.quotientMulEquivOfEq exactness.2.2).trans (firstIsoOntoTarget p exactness.2.1)

theorem canonicalShortExactPair (K : Subgroup G) [K.Normal] :
    ShortExactPair K.subtype (QuotientGroup.mk' K) :=
  ⟨Subtype.val_injective, QuotientGroup.mk'_surjective K,
    K.range_subtype.trans (QuotientGroup.ker_mk' K).symm⟩

theorem shortExactPairByComposing (K : Subgroup G) [K.Normal]
    (a : N ≃* K) (b : (G ⧸ K) ≃* Q) :
    ShortExactPair (K.subtype.comp a.toMonoidHom) (b.toMonoidHom.comp (QuotientGroup.mk' K)) := by
  refine ⟨Subtype.val_injective.comp a.injective, b.surjective.comp (QuotientGroup.mk'_surjective K), ?_⟩
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change b (QuotientGroup.mk' K (a x : G)) = 1
    rw [show QuotientGroup.mk' K (a x : G) = 1 from (QuotientGroup.eq_one_iff _).mpr (a x).property,
      map_one]
  · intro hg
    have hg' := MonoidHom.mem_ker.mp hg
    have inK := (QuotientGroup.eq_one_iff g).mp (b.injective (hg'.trans b.map_one.symm))
    obtain ⟨x, hx⟩ := a.surjective ⟨g, inK⟩
    exact ⟨x, congrArg Subtype.val hx⟩

variable (X : (T : Type u) → [Group T] → Prop)

def IsomorphismClosed : Prop :=
  ∀ (A B : Type u) [Group A] [Group B], X A → (B ≃* A) → X B

def QuotientClosed : Prop :=
  ∀ (A : Type u) [Group A] (K : Subgroup A) [K.Normal], X A → X (A ⧸ K)

def ExtensionClosed : Prop :=
  ∀ (A : Type u) [Group A] (K : Subgroup A) [K.Normal], X K → X (A ⧸ K) → X A

-- extension-closed-class.proof-second-isomorphism
theorem closedClassProductBySecondIso
    (iso : IsomorphismClosed X) (quo : QuotientClosed X) (extn : ExtensionClosed X)
    (H K : Subgroup G) (normalizes : H ≤ normalizer K) (hH : X H) (hK : X K) :
    X (↥(H ⊔ K)) := by
  let P := productOfNormalizerSubgroups H K normalizes
  let : (K.subgroupOf H).Normal := normalizedOverlapNormalInLeft H K normalizes
  let : (K.subgroupOf P).Normal := normalizedSubgroupNormalInProduct H K normalizes
  have P_eq : P = H ⊔ K := productOfNormalizerSubgroupsIsJoin H K normalizes
  have Kiso : K.subgroupOf P ≃* K :=
    Subgroup.subgroupOfEquivOfLe (by rw [P_eq]; exact le_sup_right)
  have quotientH := quo H (K.subgroupOf H) hH
  let e : H ⧸ K.subgroupOf H ≃* P ⧸ K.subgroupOf P := secondIsoByHand H K normalizes
  have quotientProduct := iso _ _ quotientH e.symm
  have hP := extn P (K.subgroupOf P) (iso _ _ hK Kiso) quotientProduct
  exact P_eq ▸ hP

-- extension-closed-class.proof-quotient-of-semidirect-product
def normalizerConjugationAction (H K : Subgroup G) (normalizes : H ≤ normalizer K) :
    H →* MulAut K :=
  K.normalizerMonoidHom.comp (Subgroup.inclusion normalizes)

def semidirectProductMultiply (H K : Subgroup G) (normalizes : H ≤ normalizer K) :
    (K ⋊[normalizerConjugationAction H K normalizes] H) →* G where
  toFun x := (x.left : G) * (x.right : G)
  map_one' := one_mul 1
  map_mul' x y := by
    change ((x.left : G) * ((x.right : G) * (y.left : G) * (x.right : G)⁻¹)) *
      ((x.right : G) * (y.right : G)) =
      ((x.left : G) * (x.right : G)) * ((y.left : G) * (y.right : G))
    group

theorem semidirectMultiplyRange (H K : Subgroup G) (normalizes : H ≤ normalizer K) :
    (semidirectProductMultiply H K normalizes).range = H ⊔ K := by
  ext x
  change _ ↔ x ∈ ((H ⊔ K : Subgroup G) : Set G)
  rw [← productOfNormalizerSubgroupsIsJoin H K normalizes]
  change x ∈ (semidirectProductMultiply H K normalizes).range ↔ x ∈ (H : Set G) * (K : Set G)
  rw [normalizedProductCommutes H K normalizes]
  constructor
  · rintro ⟨⟨k, h⟩, rfl⟩
    exact ⟨k, k.property, h, h.property, rfl⟩
  · rintro ⟨k, hk, h, hh, rfl⟩
    exact ⟨⟨⟨k, hk⟩, ⟨h, hh⟩⟩, rfl⟩

theorem semidirectMultiplyKernel (H K : Subgroup G) (normalizes : H ≤ normalizer K)
    (x : K ⋊[normalizerConjugationAction H K normalizes] H) :
    x ∈ (semidirectProductMultiply H K normalizes).ker ↔
      (x.left : G) = (x.right : G)⁻¹ :=
  MonoidHom.mem_ker.trans mul_eq_one_iff_eq_inv

noncomputable def semidirectMultiplyKernelIsOverlap (H K : Subgroup G)
    (normalizes : H ≤ normalizer K) :
    (H ⊓ K : Subgroup G) ≃* (semidirectProductMultiply H K normalizes).ker := by
  let μ := semidirectProductMultiply H K normalizes
  let forward : (H ⊓ K : Subgroup G) → μ.ker := fun h =>
    ⟨⟨⟨(h : G)⁻¹, K.inv_mem h.property.2⟩, ⟨h, h.property.1⟩⟩,
      (semidirectMultiplyKernel H K normalizes _).mpr rfl⟩
  let inverse : μ.ker → (H ⊓ K : Subgroup G) := fun x =>
    ⟨x.val.right, ⟨x.val.right.property, by
      have eq := (semidirectMultiplyKernel H K normalizes x.val).mp x.property
      have mem : (x.val.right : G)⁻¹ ∈ K := eq ▸ x.val.left.property
      change (x.val.right : G) ∈ K
      simpa only [inv_inv] using K.inv_mem mem⟩⟩
  exact {
    toFun := forward
    invFun := inverse
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (SemidirectProduct.ext
      (Subtype.ext ((semidirectMultiplyKernel H K normalizes x.val).mp x.property).symm) rfl)
    map_mul' := fun x y => by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · apply Subtype.ext
        change ((x : G) * (y : G))⁻¹ =
          (x : G)⁻¹ * ((x : G) * (y : G)⁻¹ * (x : G)⁻¹)
        group
      · rfl }

theorem closedClassProductBySemidirectQuotient
    (iso : IsomorphismClosed X) (quo : QuotientClosed X) (extn : ExtensionClosed X)
    (H K : Subgroup G) (normalizes : H ≤ normalizer K) (hH : X H) (hK : X K) :
    X (↥(H ⊔ K)) := by
  let φ := normalizerConjugationAction H K normalizes
  let P := K ⋊[φ] H
  let i : K →* P := SemidirectProduct.inl
  let π : P →* H := SemidirectProduct.rightHom
  have exactness : ShortExactPair i π := ⟨SemidirectProduct.inl_injective,
    SemidirectProduct.rightHom_surjective, SemidirectProduct.range_inl_eq_ker_rightHom⟩
  let : i.range.Normal := shortExactImageNormal i π exactness
  have hImage : X i.range := iso _ _ hK (shortExactImageIso i π exactness).symm
  have hQuotient : X (P ⧸ i.range) := iso _ _ hH (shortExactQuotientIso i π exactness)
  have hP : X P := extn _ _ hImage hQuotient
  let μ := semidirectProductMultiply H K normalizes
  have finalIso : P ⧸ μ.ker ≃* (H ⊔ K : Subgroup G) :=
    (firstIsoByChecking μ).trans (MulEquiv.subgroupCongr (semidirectMultiplyRange H K normalizes))
  exact iso _ _ (quo P μ.ker hP) finalIso.symm

end

end

section

open Subgroup

section DicyclicWitness

private abbrev Dic := QuaternionGroup 3
private def dicR : Dic := QuaternionGroup.a 1
private def dicC : Dic := QuaternionGroup.a 3
private def dicB : Dic := QuaternionGroup.a 2
private def dicX : Dic := QuaternionGroup.xa 0

private def dicCode (pair : ZMod 3 × ZMod 4) : Dic :=
  dicB ^ pair.1.val * dicX ^ pair.2.val

private def dicPairProduct (x y : ZMod 3 × ZMod 4) : ZMod 3 × ZMod 4 :=
  (x.1 + (if x.2.val % 2 = 0 then y.1 else -y.1), x.2 + y.2)

-- Exercise 13: encode the stated pair multiplication into the quaternion model.
theorem dicyclicTwelvePairModel :
    Function.Bijective dicCode ∧
      ∀ x y, dicCode (dicPairProduct x y) = dicCode x * dicCode y := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ∀ x y, dicCode x = dicCode y → x = y
    decide
  · change ∀ x : Dic, ∃ y : ZMod 3 × ZMod 4, dicCode y = x
    decide
  · decide

private def dicRotations : Subgroup Dic :=
  Subgroup.ofDiv {x : Dic | ∃ i : ZMod 6, x = QuaternionGroup.a i}
    (by exact ⟨1, (0 : ZMod 6), rfl⟩)
    (by
      change ∀ x : Dic, (∃ i : ZMod 6, x = QuaternionGroup.a i) →
        ∀ y : Dic, (∃ i : ZMod 6, y = QuaternionGroup.a i) →
        ∃ i : ZMod 6, x * y⁻¹ = QuaternionGroup.a i
      decide)

private theorem dicRotationsSpec (x : Dic) :
    x ∈ dicRotations ↔ ∃ i : ZMod 6, x = QuaternionGroup.a i := Iff.rfl

theorem dicyclicTwelveEvenPairs :
    ∀ x : ZMod 3 × ZMod 4, (∃ i : ZMod 6, dicCode x = QuaternionGroup.a i) ↔ x.2.val % 2 = 0 := by
  decide

private theorem dicContainsRotationsOfGenerator {L : Subgroup Dic} (r : dicR ∈ L) :
    dicRotations ≤ L := by
  intro x hx
  obtain ⟨i, rfl⟩ := (dicRotationsSpec x).mp hx
  have pow : dicR ^ i.val = QuaternionGroup.a i := by
    change (QuaternionGroup.a 1 : Dic) ^ i.val = _
    rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
  exact pow ▸ L.pow_mem r _

private theorem dicRotationsCyclic : zpowers dicR = dicRotations :=
  le_antisymm (zpowers_le.mpr ⟨1, rfl⟩) (dicContainsRotationsOfGenerator (mem_zpowers dicR))

private theorem dicNormalIfInsideRotations (L : Subgroup Dic) (inside : L ≤ dicRotations) :
    L.Normal := by
  constructor
  intro x hx g
  obtain ⟨i, rfl⟩ := (dicRotationsSpec x).mp (inside hx)
  have cases : ∀ (i : ZMod 6) (g : Dic),
      g * QuaternionGroup.a i * g⁻¹ = QuaternionGroup.a i ∨
      g * QuaternionGroup.a i * g⁻¹ = (QuaternionGroup.a i : Dic)⁻¹ := by decide
  rcases cases i g with same | inverse
  · rwa [same]
  · rw [inverse]
    exact L.inv_mem hx

private theorem dicNormalOutsideForcesTop (L : Subgroup Dic) (normal : L.Normal)
    (outside : ¬ L ≤ dicRotations) : L = ⊤ := by
  have w : ∃ x ∈ L, x ∉ dicRotations := by
    contrapose! outside
    exact outside
  obtain ⟨x, hx, out⟩ := w
  have rotationFromSquare : ∀ x : Dic, (¬ ∃ j : ZMod 6, x = QuaternionGroup.a j) →
      x ^ 2 = dicC := by decide
  have commutator : ∀ x : Dic, (¬ ∃ j : ZMod 6, x = QuaternionGroup.a j) →
      dicR * x * dicR⁻¹ * x⁻¹ = dicB := by decide
  have outside' := (dicRotationsSpec x).not.mp out
  have c : dicC ∈ L := rotationFromSquare x outside' ▸ L.pow_mem hx 2
  have b : dicB ∈ L :=
    commutator x outside' ▸ L.mul_mem (normal.conj_mem x hx dicR) (L.inv_mem hx)
  have r : dicR ∈ L := (show dicC * dicB⁻¹ = dicR by decide) ▸ L.mul_mem c (L.inv_mem b)
  have allEven := dicContainsRotationsOfGenerator r
  have oddTimesOdd : ∀ x y : Dic, (¬ ∃ i : ZMod 6, x = QuaternionGroup.a i) →
      (¬ ∃ i : ZMod 6, y = QuaternionGroup.a i) →
      ∃ i : ZMod 6, y * x⁻¹ = QuaternionGroup.a i := by decide
  apply eq_top_iff.mpr
  intro y _
  by_cases even : y ∈ dicRotations
  · exact allEven even
  · have witness := oddTimesOdd x y outside' ((dicRotationsSpec y).not.mp even)
    have mem : y * x⁻¹ ∈ L := allEven ((dicRotationsSpec _).mpr witness)
    simpa only [inv_mul_cancel_right] using L.mul_mem mem hx

private theorem dicOrderR : orderOf dicR = 6 := QuaternionGroup.orderOf_a_one
private theorem dicOrderB : orderOf dicB = 3 := by
  change orderOf (dicR ^ (2 : ℕ)) = 3
  rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) (by rw [dicOrderR]; decide), dicOrderR]

private theorem dicOrderC : orderOf dicC = 2 := by
  change orderOf (dicR ^ (3 : ℕ)) = 2
  rw [orderOf_pow_of_dvd (by decide : (3 : ℕ) ≠ 0) (by rw [dicOrderR]; decide), dicOrderR]

private theorem dicBInRotations : zpowers dicB ≤ dicRotations :=
  zpowers_le.mpr ⟨2, rfl⟩

private theorem dicCInRotations : zpowers dicC ≤ dicRotations :=
  zpowers_le.mpr ⟨3, rfl⟩

theorem dicyclicTwelveNormalSubgroupList (L : Subgroup Dic) :
    L.Normal ↔ L = ⊥ ∨ L = zpowers dicC ∨ L = zpowers dicB ∨ L = dicRotations ∨ L = ⊤ := by
  constructor
  · intro hn
    by_cases inside : L ≤ dicRotations
    · let A := L.subgroupOf dicRotations
      let : IsCyclic dicRotations := dicRotationsCyclic ▸ (Subgroup.isCyclic_zpowers (g := dicR))
      have rsize : Nat.card dicRotations = 6 := by rw [← dicRotationsCyclic, Nat.card_zpowers, dicOrderR]
      have asize := A.card_subgroup_dvd_card
      rw [rsize] at asize
      have possible : ∀ n : ℕ, n ∣ 6 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
        intro n hd
        have le : n ≤ 6 := Nat.le_of_dvd (by decide) hd
        interval_cases n <;> first | contradiction | decide
      have eqOfOrder (B : Subgroup Dic) (hB : B ≤ dicRotations)
          (cardB : Nat.card A = Nat.card B) : L = B := by
        have Bsize : Nat.card (B.subgroupOf dicRotations) = Nat.card B :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv
        have subeq : A = B.subgroupOf dicRotations :=
          IsCyclic.subgroup_eq_iff_card_eq.mpr (cardB.trans Bsize.symm)
        have images := congrArg (Subgroup.map dicRotations.subtype) subeq
        simpa only [A, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr inside, inf_eq_left.mpr hB]
          using images
      rcases possible _ asize with one | two | three | six
      · exact Or.inl (eqOfOrder ⊥ bot_le (by simpa using one))
      · exact Or.inr (Or.inl (eqOfOrder _ dicCInRotations (by rwa [Nat.card_zpowers, dicOrderC])))
      · exact Or.inr (Or.inr (Or.inl (eqOfOrder _ dicBInRotations (by rwa [Nat.card_zpowers, dicOrderB]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eqOfOrder _ le_rfl (six.trans rsize.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (dicNormalOutsideForcesTop L hn inside))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · infer_instance
    · exact dicNormalIfInsideRotations _ dicCInRotations
    · exact dicNormalIfInsideRotations _ dicBInRotations
    · exact dicNormalIfInsideRotations _ le_rfl
    · infer_instance

theorem dicyclicTwelveUniqueMaximalNormal :
    Nat.card Dic = 12 ∧ ∀ L : Subgroup Dic, MaximalNormal L ↔ L = dicRotations := by
  refine ⟨by rw [Nat.card_eq_fintype_card, QuaternionGroup.card], ?_⟩
  have proper : dicRotations ≠ ⊤ := by
    intro eq
    have mem : dicX ∈ dicRotations := eq ▸ mem_top _
    exact (by decide : ¬ ∃ i : ZMod 6, dicX = QuaternionGroup.a i) ((dicRotationsSpec _).mp mem)
  have hR : MaximalNormal dicRotations := by
    refine ⟨dicNormalIfInsideRotations _ le_rfl, proper, fun L hn above => ?_⟩
    by_cases inside : L ≤ dicRotations
    · exact Or.inl (le_antisymm inside above)
    · exact Or.inr (dicNormalOutsideForcesTop L hn inside)
  intro L
  constructor
  · intro h
    have inside : L ≤ dicRotations := by
      by_contra outside
      exact h.2.1 (dicNormalOutsideForcesTop L h.1 outside)
    rcases h.2.2 _ hR.1 inside with eq | top
    · exact eq.symm
    · exact (proper top).elim
  · rintro rfl
    exact hR

theorem dicyclicTwelveEvenPairGenerator : zpowers (dicCode (1, 2)) = dicRotations := by
  rw [← dicRotationsCyclic, show dicCode (1, 2) = dicR⁻¹ by decide, Subgroup.zpowers_inv]

theorem dicyclicTwelveNamedSmallSubgroups :
    (∀ x : ZMod 3 × ZMod 4, dicCode x ∈ zpowers dicB ↔ x.2 = 0) ∧
    (∀ x : ZMod 3 × ZMod 4, dicCode x ∈ zpowers dicC ↔ x.1 = 0 ∧ (x.2 = 0 ∨ x.2 = 2)) := by
  have asFinitePowers (a : Dic) (n : ℕ) (order : orderOf a = n) (positive : 0 < n) (x : Dic) :
      x ∈ zpowers a ↔ ∃ k : Fin n, a ^ k.val = x := by
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hx
      have ap : a ^ n = 1 := order ▸ pow_orderOf_eq_one a
      have rem := Int.emod_nonneg k (show (n : ℤ) ≠ 0 by exact_mod_cast positive.ne')
      have remLt := Int.emod_lt_of_pos k (show 0 < (n : ℤ) by exact_mod_cast positive)
      have equality : a ^ ((k % n).toNat : ℤ) = a ^ k := by
        rw [Int.toNat_of_nonneg rem]
        calc
          a ^ (k % n) = a ^ (k % n) * (a ^ (n : ℤ)) ^ (k / n) := by
            rw [zpow_natCast, ap, one_zpow, mul_one]
          _ = a ^ k := by rw [← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
      refine ⟨⟨(k % n).toNat, by omega⟩, ?_⟩
      rw [← zpow_natCast, equality, hk]
    · rintro ⟨k, rfl⟩
      exact (zpowers a).pow_mem (mem_zpowers a) _
  constructor
  · simp_rw [asFinitePowers dicB 3 dicOrderB (by decide)]
    decide
  · simp_rw [asFinitePowers dicC 2 dicOrderC (by decide)]
    decide

theorem dicyclicTwelveRotationsHaveTwoMaximalNormals :
    let B := (zpowers dicB).subgroupOf dicRotations
    let C := (zpowers dicC).subgroupOf dicRotations
    Nat.card B = 3 ∧ Nat.card C = 2 ∧ B ≠ C ∧ MaximalNormal B ∧ MaximalNormal C := by
  dsimp only
  let B := (zpowers dicB).subgroupOf dicRotations
  let C := (zpowers dicC).subgroupOf dicRotations
  have bcard : Nat.card B = 3 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe dicBInRotations).toEquiv,
      Nat.card_zpowers, dicOrderB]
  have ccard : Nat.card C = 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe dicCInRotations).toEquiv,
      Nat.card_zpowers, dicOrderC]
  have rcard : Nat.card dicRotations = 6 := by rw [← dicRotationsCyclic, Nat.card_zpowers, dicOrderR]
  let : IsCyclic dicRotations := dicRotationsCyclic ▸ (Subgroup.isCyclic_zpowers (g := dicR))
  have maximalOfIndex (S : Subgroup dicRotations) (prime : S.index.Prime) : MaximalNormal S := by
    have max := isCoatom_iff_ge_of_le.mp (Subgroup.isCoatom_of_index_prime prime)
    refine ⟨?_, max.1, fun L _ le => ?_⟩
    · constructor
      intro x hx g
      let : CommGroup dicRotations := IsCyclic.commGroup
      have comm : g * x = x * g := mul_comm _ _
      rwa [comm, mul_inv_cancel_right]
    · by_cases eq : L = ⊤
      · exact Or.inr eq
      · exact Or.inl (le_antisymm (max.2 L eq le) le)
  refine ⟨bcard, ccard, fun e => by
    change B = C at e
    rw [e, ccard] at bcard
    omega, maximalOfIndex B ?_, maximalOfIndex C ?_⟩
  · rw [B.index_eq_card_div, rcard, bcard]
    decide
  · rw [C.index_eq_card_div, rcard, ccard]
    decide

end DicyclicWitness

end

section

open Subgroup

section PowerMapsCharacteristic

variable {G : Type*} [CommGroup G]

theorem powerMapKernelAndImageAreCharacteristic (n : ℤ) (e : MulAut G) :
    (integerPowerMap (G := G) n).ker.map e.toMonoidHom = (integerPowerMap n).ker ∧
    (integerPowerMap (G := G) n).range.map e.toMonoidHom = (integerPowerMap n).range := by
  let f : G →* G := integerPowerMap n
  have commute (x : G) : f (e x) = e (f x) := (map_zpow e x n).symm
  have inverseCommute (x : G) : f (e.symm x) = e.symm (f x) := (map_zpow e.symm x n).symm
  constructor
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change f (e y) = 1
      rw [commute, MonoidHom.mem_ker.mp hy, map_one]
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change f (e.symm x) = 1
      rw [inverseCommute, MonoidHom.mem_ker.mp hx, map_one]
  · ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨e y, commute y⟩
    · rintro ⟨y, rfl⟩
      refine ⟨f (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      change e (f (e.symm y)) = f y
      rw [← commute, e.apply_symm_apply]

end PowerMapsCharacteristic

end

section

section SmallSymmetricExamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

private def simpNamedCarrier {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1,one⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using div a ha b hb)

private theorem simpNamedCarrierCard {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    Nat.card (simpNamedCarrier S one div) = S.card := by
  change Nat.card S = S.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem simpNamedIndex {G : Type*} [Group G] (H : Subgroup G) (n m q : ℕ)
    (hc : Nat.card H = m) (gc : Nat.card G = n) (eq : m*q=n) (mp : 0 < m) : H.index=q := by
  have prod := H.card_mul_index
  rw [hc,gc,← eq] at prod
  exact Nat.eq_of_mul_eq_mul_left mp prod

private def simpMaximalNormal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H.Normal ∧ H ≠ ⊤ ∧ ∀ K : Subgroup G, K.Normal → H < K → K = ⊤

private theorem simpMaxNormalOfNormalCoatom {G : Type*} [Group G] {H : Subgroup G}
    (h : H.Normal) (co : IsCoatom H) : simpMaximalNormal H :=
  ⟨h,co.ne_top,fun _ _ lt => co.2 _ lt⟩

private abbrev SiS3 := AutomorphismsS3
private abbrev siSx := automorphismsS3t12
private abbrev siSy := automorphismsS3t13
private abbrev siSz := automorphismsS3t23
private abbrev siSc := automorphismsS3cycle
private def siSA : Finset SiS3 := {1,siSc,siSc⁻¹}
private def siSX : Finset SiS3 := {1,siSx}
private def siSY : Finset SiS3 := {1,siSy}
def simpleExamplesS3Alternating : Subgroup SiS3 := simpNamedCarrier siSA (by decide) (by decide)
def simpleExamplesS3FirstLine : Subgroup SiS3 := simpNamedCarrier siSX (by decide) (by decide)
def simpleExamplesS3SecondLine : Subgroup SiS3 := simpNamedCarrier siSY (by decide) (by decide)

private theorem siSCard : Nat.card SiS3=6 := Nat.card_eq_fintype_card.trans (by decide)
private theorem siSACard : Nat.card simpleExamplesS3Alternating=3 :=
  (simpNamedCarrierCard _ _).trans (by decide)
private theorem siSXCard : Nat.card simpleExamplesS3FirstLine=2 :=
  (simpNamedCarrierCard _ _).trans (by decide)
private theorem siSYCard : Nat.card simpleExamplesS3SecondLine=2 :=
  (simpNamedCarrierCard _ _).trans (by decide)
private theorem siSAIndex : simpleExamplesS3Alternating.index=2 :=
  simpNamedIndex _ 6 3 2 siSACard siSCard rfl (by decide)
private theorem siSXIndex : simpleExamplesS3FirstLine.index=3 :=
  simpNamedIndex _ 6 2 3 siSXCard siSCard rfl (by decide)
private theorem siSYIndex : simpleExamplesS3SecondLine.index=3 :=
  simpNamedIndex _ 6 2 3 siSYCard siSCard rfl (by decide)

local instance : simpleExamplesS3Alternating.Normal := normal_of_index_eq_two siSAIndex

theorem simpleExamplesS3NormalsAndMaximal (H : Subgroup SiS3) :
    (H.Normal ↔ H=⊥ ∨ H=simpleExamplesS3Alternating ∨ H=⊤) ∧
    (simpMaximalNormal H ↔ H=simpleExamplesS3Alternating) := by
  have types : H.Normal ↔ H=⊥ ∨ H=simpleExamplesS3Alternating ∨ H=⊤ := by
    constructor
    · intro hn
      obtain ⟨S,_,rep,n⟩ :=
        Arche.Lessons.Cosets.NormalSubgroups.exercise01NormalSymmetricThree H
      have loc := n.mp hn
      change S ∈ ({{1},siSA,Finset.univ} : Finset (Finset SiS3)) at loc
      simp only [Finset.mem_insert,Finset.mem_singleton] at loc
      rcases loc with e|e|e
      · exact .inl (SetLike.coe_injective (by rw [rep,e]; simp))
      · exact .inr (.inl (SetLike.coe_injective (by rw [rep,e]; rfl)))
      · exact .inr (.inr (SetLike.coe_injective (by rw [rep,e]; simp)))
    · rintro (rfl|rfl|rfl) <;> infer_instance
  refine ⟨types,⟨?_,?_⟩⟩
  · intro hm
    rcases types.mp hm.1 with h|h|h
    · exfalso
      have b : (⊥ : Subgroup SiS3) < simpleExamplesS3Alternating := by
        apply bot_lt_iff_ne_bot.mpr
        intro e
        have c := siSACard
        rw [e,Subgroup.card_bot] at c
        omega
      have eq := hm.2.2 simpleExamplesS3Alternating inferInstance (by rw [h]; exact b)
      have n := siSAIndex
      rw [eq,Subgroup.index_top] at n
      omega
    · exact h
    · exact (hm.2.1 h).elim
  · rintro rfl
    exact simpMaxNormalOfNormalCoatom inferInstance (isCoatom_of_index_prime (siSAIndex.symm ▸ Nat.prime_two))

theorem simpleExamplesS3MaximalLines :
    IsCoatom simpleExamplesS3FirstLine ∧ IsCoatom simpleExamplesS3SecondLine ∧
    ¬ simpleExamplesS3FirstLine.Normal ∧ simpleExamplesS3FirstLine ≠ simpleExamplesS3SecondLine ∧
    siSy*siSx*siSy⁻¹ = siSz := by
  refine ⟨isCoatom_of_index_prime (siSXIndex.symm ▸ Nat.prime_three),
    isCoatom_of_index_prime (siSYIndex.symm ▸ Nat.prime_three),?_,?_,by decide⟩
  · intro n
    exact (by decide : siSy*siSx*siSy⁻¹ ∉ siSX)
      (n.conj_mem siSx (show siSx ∈ siSX by decide) siSy)
  · intro e
    have sx : siSx ∈ simpleExamplesS3FirstLine := (show siSx ∈ siSX by decide)
    rw [e] at sx
    exact (by decide : siSx ∉ siSY) sx

theorem simpleExamplesS3ProductOfTwoMaximalLines :
    (↑simpleExamplesS3FirstLine : Set SiS3) * (↑simpleExamplesS3SecondLine : Set SiS3) =
       (↑({1,siSx,siSy,siSx*siSy} : Finset SiS3) : Set SiS3) ∧
    Nat.card ((↑simpleExamplesS3FirstLine : Set SiS3) * (↑simpleExamplesS3SecondLine : Set SiS3)) = 4 ∧
    ¬ ∃ H : Subgroup SiS3,
      (↑H : Set SiS3)= (↑simpleExamplesS3FirstLine : Set SiS3) * (↑simpleExamplesS3SecondLine : Set SiS3) := by
  have product : siSX*siSY = {1,siSx,siSy,siSx*siSy} := by decide
  have c : Nat.card ((↑simpleExamplesS3FirstLine : Set SiS3) * (↑simpleExamplesS3SecondLine : Set SiS3))=4 := by
    change Nat.card (↑siSX*↑siSY : Set SiS3) = 4
    rw [← Finset.coe_mul]
    exact Nat.card_eq_fintype_card.trans (by decide)
  have carrier : (↑siSX*↑siSY : Set SiS3) = (↑({1,siSx,siSy,siSx*siSy} : Finset SiS3) : Set SiS3) := by
    rw [← Finset.coe_mul,product]
  refine ⟨carrier,c,?_⟩
  rintro ⟨H,eq⟩
  have d := H.card_subgroup_dvd_card
  change Nat.card (↑H : Set SiS3) ∣ Nat.card SiS3 at d
  rw [eq,c,siSCard] at d
  exact (by decide : ¬ (4:ℕ) ∣ 6) d

theorem simpleExamplesS3AbelianPiecesFail :
    (∀ x y : simpleExamplesS3FirstLine, x*y=y*x) ∧
    (∀ x y : simpleExamplesS3Alternating, x*y=y*x) ∧
    (↑simpleExamplesS3FirstLine : Set SiS3) * (↑simpleExamplesS3Alternating : Set SiS3) = Set.univ ∧
    siSx*siSy=siSc⁻¹ ∧ siSy*siSx=siSc ∧
    siSx*siSy ≠ siSy*siSx := by
  refine ⟨?_,?_,?_,by decide,by decide,by decide⟩
  · intro x y
    exact Subtype.ext ((by decide : ∀ x y : SiS3, x ∈ siSX → y ∈ siSX → x*y=y*x)
      x.val y.val x.property y.property)
  · intro x y
    exact Subtype.ext ((by decide : ∀ x y : SiS3, x ∈ siSA → y ∈ siSA → x*y=y*x)
      x.val y.val x.property y.property)
  · change (↑siSX*↑siSA : Set SiS3)=Set.univ
    rw [← Finset.coe_mul,show siSX*siSA = Finset.univ by decide,Finset.coe_univ]

noncomputable def simpleExamplesS3QuotientC2 :
    (SiS3 ⧸ simpleExamplesS3Alternating) ≃* AutomorphismsCyclic 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact mulEquivOfPrimeCardEq siSAIndex (Nat.card_zmod 2)

end SmallSymmetricExamples

end

section

section SmallCyclicExamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev SiC (n : ℕ) := AutomorphismsCyclic n
private abbrev siCgen (n : ℕ) := automorphismsCyclicGenerator n
def simpleCyclicNamedSubgroup (n d : ℕ) : Subgroup (SiC n) :=
  zpowers (Multiplicative.ofAdd (d : ZMod n))

private theorem siCGroupCard (n : ℕ) [NeZero n] : Nat.card (SiC n)=n := Nat.card_zmod n

private theorem siCSubCard (n d : ℕ) [NeZero n] :
    Nat.card (simpleCyclicNamedSubgroup n d) = n / n.gcd d := by
  rw [simpleCyclicNamedSubgroup,Nat.card_zpowers,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_coe _ (NeZero.ne n)]

private theorem siCSubIndex (n d : ℕ) [NeZero n] :
    (simpleCyclicNamedSubgroup n d).index = n.gcd d := by
  rw [simpleCyclicNamedSubgroup]
  have g : zpowers (siCgen n) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective x.toAdd
    apply mem_zpowers_iff.mpr
    use i
    change i • (1 : ZMod n)=x.toAdd
    simpa using hi
  have asPower : Multiplicative.ofAdd (d : ZMod n) = (siCgen n)^(d : ℤ) := by
    change (d : ZMod n) = (d : ℤ) • (1 : ZMod n)
    simp
  have order : orderOf (siCgen n)=n := ZMod.addOrderOf_one n
  rw [asPower,Subgroup.index_zpowers_zpow g,order]
  simpa only [Int.gcd_natCast_natCast] using Nat.gcd_comm d n

theorem simpleCyclicTwelveOrdersAndNormalSubgroups (H : Subgroup (SiC 12)) :
    H.Normal ∧
    (H=⊥ ∨ H=simpleCyclicNamedSubgroup 12 6 ∨ H=simpleCyclicNamedSubgroup 12 4 ∨
      H=simpleCyclicNamedSubgroup 12 3 ∨ H=simpleCyclicNamedSubgroup 12 2 ∨ H=⊤) ∧
    Nat.card (simpleCyclicNamedSubgroup 12 2)=6 ∧ Nat.card (simpleCyclicNamedSubgroup 12 3)=4 ∧
    Nat.card (simpleCyclicNamedSubgroup 12 4)=3 ∧ Nat.card (simpleCyclicNamedSubgroup 12 6)=2 := by
  have sizes : Nat.card (simpleCyclicNamedSubgroup 12 2)=6 ∧ Nat.card (simpleCyclicNamedSubgroup 12 3)=4 ∧
      Nat.card (simpleCyclicNamedSubgroup 12 4)=3 ∧ Nat.card (simpleCyclicNamedSubgroup 12 6)=2 := by
    simp only [siCSubCard]
    decide
  refine ⟨inferInstance,?_,sizes⟩
  have d := H.card_subgroup_dvd_card
  rw [siCGroupCard] at d
  have bound := Nat.le_of_dvd (by decide : 0 < 12) d
  have cases := (by decide : ∀ i : Fin 13, i.val ∣ 12 →
    i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=6 ∨ i.val=12)
    ⟨Nat.card H,Nat.lt_succ_of_le bound⟩ d
  rcases cases with one|two|three|four|six|top
  · exact .inl ((Subgroup.eq_bot_iff_card H).mpr one)
  · exact .inr (.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (two.trans sizes.2.2.2.symm)))
  · exact .inr (.inr (.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (three.trans sizes.2.2.1.symm))))
  · exact .inr (.inr (.inr (.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (four.trans sizes.2.1.symm)))))
  · exact .inr (.inr (.inr (.inr (.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (six.trans sizes.1.symm))))))
  · exact .inr (.inr (.inr (.inr (.inr (Subgroup.eq_top_of_card_eq H (top.trans (siCGroupCard 12).symm))))))

private theorem siC12FourLeTwoStrict :
    simpleCyclicNamedSubgroup 12 4 < simpleCyclicNamedSubgroup 12 2 := by
  rw [lt_iff_le_not_ge,IsCyclic.subgroup_le_iff_index_dvd,IsCyclic.subgroup_le_iff_index_dvd,
    siCSubIndex,siCSubIndex]
  decide

theorem simpleCyclicTwelveUpperSubgroups (H : Subgroup (SiC 12)) :
    (simpleCyclicNamedSubgroup 12 2 ≤ H ↔ H=simpleCyclicNamedSubgroup 12 2 ∨ H=⊤) ∧
    (simpleCyclicNamedSubgroup 12 3 ≤ H ↔ H=simpleCyclicNamedSubgroup 12 3 ∨ H=⊤) ∧
    (simpleCyclicNamedSubgroup 12 4 ≤ H ↔
      H=simpleCyclicNamedSubgroup 12 4 ∨ H=simpleCyclicNamedSubgroup 12 2 ∨ H=⊤) ∧
    (simpleCyclicNamedSubgroup 12 2).index=2 ∧ (simpleCyclicNamedSubgroup 12 3).index=3 ∧
    (simpleCyclicNamedSubgroup 12 4).index=4 := by
  have i2 : (simpleCyclicNamedSubgroup 12 2).index=2 := (siCSubIndex _ _).trans (by decide)
  have i3 : (simpleCyclicNamedSubgroup 12 3).index=3 := (siCSubIndex _ _).trans (by decide)
  have i4 : (simpleCyclicNamedSubgroup 12 4).index=4 := (siCSubIndex _ _).trans (by decide)
  have co2 := isCoatom_of_index_prime (i2.symm ▸ Nat.prime_two)
  have co3 := isCoatom_of_index_prime (i3.symm ▸ Nat.prime_three)
  have split {N : Subgroup (SiC 12)} (co : IsCoatom N) : N ≤ H ↔ H=N ∨ H=⊤ := by
    refine ⟨fun h => ?_,?_⟩
    · rcases eq_or_lt_of_le h with e|l
      · exact .inl e.symm
      · exact .inr (co.2 _ l)
    · rintro (rfl|rfl)
      · exact le_rfl
      · exact le_top
  refine ⟨split co2,split co3,⟨?_,?_⟩,i2,i3,i4⟩
  · intro h
    have d := IsCyclic.subgroup_le_iff_index_dvd.mp h
    rw [i4] at d
    rcases (simpleCyclicTwelveOrdersAndNormalSubgroups H).2.1 with h|h|h|h|h|h
    · exfalso
      rw [h,index_bot,siCGroupCard] at d
      exact (by decide : ¬ (12:ℕ) ∣ 4) d
    · exfalso
      rw [h,siCSubIndex] at d
      exact (by decide : ¬ (6:ℕ) ∣ 4) d
    · exact .inl h
    · exfalso
      rw [h,i3] at d
      exact (by decide : ¬ (3:ℕ) ∣ 4) d
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (rfl|rfl|rfl)
    · exact le_rfl
    · exact siC12FourLeTwoStrict.le
    · exact le_top

theorem simpleCyclicTwelveMaximalNormalExactlyTwo (H : Subgroup (SiC 12)) :
    simpMaximalNormal H ↔ H=simpleCyclicNamedSubgroup 12 2 ∨ H=simpleCyclicNamedSubgroup 12 3 := by
  have a := simpleCyclicTwelveUpperSubgroups H
  have r2 : IsCoatom (simpleCyclicNamedSubgroup 12 2) :=
    isCoatom_of_index_prime (a.2.2.2.1.symm ▸ Nat.prime_two)
  have r3 : IsCoatom (simpleCyclicNamedSubgroup 12 3) :=
    isCoatom_of_index_prime (a.2.2.2.2.1.symm ▸ Nat.prime_three)
  refine ⟨fun hm => ?_,?_⟩
  rcases (simpleCyclicTwelveOrdersAndNormalSubgroups H).2.1 with h|h|h|h|h|h
  · exfalso
    have inc : H < simpleCyclicNamedSubgroup 12 2 := by
      rw [h,bot_lt_iff_ne_bot]
      intro e
      have c := (simpleCyclicTwelveOrdersAndNormalSubgroups H).2.2.1
      rw [e,Subgroup.card_bot] at c
      omega
    exact r2.ne_top (hm.2.2 _ inferInstance inc)
  · exfalso
    have inc : H < simpleCyclicNamedSubgroup 12 2 := by
      rw [h,lt_iff_le_not_ge,IsCyclic.subgroup_le_iff_index_dvd,IsCyclic.subgroup_le_iff_index_dvd,
        siCSubIndex,siCSubIndex]
      decide
    exact r2.ne_top (hm.2.2 _ inferInstance inc)
  · exact False.elim (r2.ne_top (hm.2.2 _ inferInstance (h.symm ▸ siC12FourLeTwoStrict)))
  · exact .inr h
  · exact .inl h
  · exact (hm.2.1 h).elim
  · rintro (rfl|rfl)
    · exact simpMaxNormalOfNormalCoatom inferInstance r2
    · exact simpMaxNormalOfNormalCoatom inferInstance r3

private def siC12FourCarrier : Finset (SiC 12) :=
  {Multiplicative.ofAdd (0:ZMod 12),Multiplicative.ofAdd (4:ZMod 12),Multiplicative.ofAdd (8:ZMod 12)}

private theorem siC12FourCarrierExact :
    simpleCyclicNamedSubgroup 12 4 = simpNamedCarrier siC12FourCarrier (by decide) (by decide) := by
  apply Subgroup.eq_of_le_of_card_ge
  · exact zpowers_le.mpr (show Multiplicative.ofAdd (4 : ZMod 12) ∈ siC12FourCarrier by decide)
  · rw [siCSubCard,simpNamedCarrierCard]
    decide

private def siC12Reduce4 : SiC 12 →* SiC 4 :=
  (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)).toAddMonoidHom.toMultiplicative

private theorem siC12Reduce4Ker : siC12Reduce4.ker = simpleCyclicNamedSubgroup 12 4 := by
  rw [siC12FourCarrierExact]
  ext x
  rw [MonoidHom.mem_ker]
  exact (by decide : ∀ x : SiC 12, siC12Reduce4 x=1 ↔ x ∈ siC12FourCarrier) x

noncomputable def simpleCyclicTwelveModuloFour :
    (SiC 12 ⧸ simpleCyclicNamedSubgroup 12 4) ≃* SiC 4 :=
  (QuotientGroup.quotientMulEquivOfEq siC12Reduce4Ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective siC12Reduce4 (by decide))

theorem simpleCyclicTwelveModuloFourGeneratedByOne :
    (∀ k : ℤ, (siCgen 12)^k ∈ simpleCyclicNamedSubgroup 12 4 ↔ (4 : ℤ) ∣ k) ∧
    zpowers (QuotientGroup.mk' (simpleCyclicNamedSubgroup 12 4) (siCgen 12)) = ⊤ ∧
    Nat.card ((simpleCyclicNamedSubgroup 12 2).map
      (QuotientGroup.mk' (simpleCyclicNamedSubgroup 12 4)))=2 := by
  have val4 : siC12Reduce4 (siCgen 12) = Multiplicative.ofAdd (1 : ZMod 4) := by decide
  have g : zpowers (siCgen 12) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective x.toAdd
    refine mem_zpowers_iff.mpr ⟨i,?_⟩
    change i • (1 : ZMod 12)=x.toAdd
    simpa using hi
  refine ⟨?_,?_,?_⟩
  · intro k
    rw [← siC12Reduce4Ker,MonoidHom.mem_ker,map_zpow,val4]
    change k • (1 : ZMod 4)=0 ↔ (4 : ℤ) ∣ k
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd k 4
  · rw [← MonoidHom.map_zpowers,g,Subgroup.map_top]
    exact MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  · have eq : simpleCyclicNamedSubgroup 12 2 = zpowers ((siCgen 12)^2) := by
      rfl
    rw [eq,MonoidHom.map_zpowers,Nat.card_zpowers]
    let f := simpleCyclicTwelveModuloFour
    rw [← f.orderOf_eq]
    change orderOf (siC12Reduce4 ((siCgen 12)^2))=2
    rw [map_pow,val4,orderOf_pow,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one]
    decide

theorem simpleCyclicTwelveTwoMaximalMeet :
    simpleCyclicNamedSubgroup 12 2 ⊓ simpleCyclicNamedSubgroup 12 3 = simpleCyclicNamedSubgroup 12 6 ∧
    (simpleCyclicNamedSubgroup 12 6).index = 6 := by
  have idx : (simpleCyclicNamedSubgroup 12 6).index=6 := (siCSubIndex _ _).trans (by decide)
  refine ⟨le_antisymm ?_ ?_,idx⟩
  · apply IsCyclic.subgroup_le_iff_index_dvd.mpr
    rw [idx]
    have h2 := IsCyclic.subgroup_le_iff_index_dvd.mp
      (inf_le_left : simpleCyclicNamedSubgroup 12 2 ⊓ simpleCyclicNamedSubgroup 12 3 ≤ _)
    have h3 := IsCyclic.subgroup_le_iff_index_dvd.mp
      (inf_le_right : simpleCyclicNamedSubgroup 12 2 ⊓ simpleCyclicNamedSubgroup 12 3 ≤ _)
    rw [siCSubIndex] at h2 h3
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  · apply le_inf <;> apply IsCyclic.subgroup_le_iff_index_dvd.mpr <;> rw [idx,siCSubIndex] <;> decide

end SmallCyclicExamples

end

section

section SmallSymmetricFourExamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev SiS4 := Equiv.Perm (Fin 4)
private abbrev siS4A := alternatingGroup (Fin 4)
private def siS4V : Finset SiS4 :=
  {1,Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
def simpleExamplesS4Klein : Subgroup SiS4 := simpNamedCarrier siS4V (by decide) (by decide)

theorem simpleExamplesS4NormalList (H : Subgroup SiS4) :
    H.Normal ↔ H=⊥ ∨ H=simpleExamplesS4Klein ∨ H=siS4A ∨ H=⊤ := by
  exact Arche.Lessons.Cosets.NormalSubgroups.symmetricFourNormalSubgroupsByClassSizes H

local instance : simpleExamplesS4Klein.Normal :=
  (simpleExamplesS4NormalList _).mpr (.inr (.inl rfl))

private theorem siS4Card : Nat.card SiS4=24 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem siS4KCard : Nat.card simpleExamplesS4Klein=4 :=
  (simpNamedCarrierCard _ _).trans (by decide)

private theorem siS4ACard : Nat.card siS4A=12 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem siS4AIndex : siS4A.index=2 := alternatingGroup.index_eq_two

private theorem siS4KIndex : simpleExamplesS4Klein.index=6 :=
  simpNamedIndex _ 24 4 6 siS4KCard siS4Card rfl (by decide)

private theorem siS4KLeA : simpleExamplesS4Klein ≤ siS4A := by
  intro x hx
  exact Equiv.Perm.mem_alternatingGroup.mpr
    ((by decide : ∀ a ∈ siS4V, Equiv.Perm.sign a=1) x hx)

private theorem siS4KLtA : simpleExamplesS4Klein < siS4A := by
  apply lt_of_le_of_ne siS4KLeA
  intro e
  have hc := siS4KCard
  rw [e,siS4ACard] at hc
  omega

theorem simpleExamplesS4UpperNormals (H : Subgroup SiS4) (hn : H.Normal) :
    (simpleExamplesS4Klein ≤ H ↔ H=simpleExamplesS4Klein ∨ H=siS4A ∨ H=⊤) ∧
    (siS4A ≤ H ↔ H=siS4A ∨ H=⊤) ∧
    simpMaximalNormal siS4A ∧ (simpMaximalNormal H ↔ H=siS4A) := by
  have topA : IsCoatom siS4A := isCoatom_of_index_prime (siS4AIndex.symm ▸ Nat.prime_two)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,simpMaxNormalOfNormalCoatom inferInstance topA,⟨?_,?_⟩⟩
  · intro l
    rcases (simpleExamplesS4NormalList _).mp hn with b|k|a|u
    · exfalso
      rw [b,le_bot_iff] at l
      have c := siS4KCard
      rw [l,Subgroup.card_bot] at c
      omega
    · exact .inl k
    · exact .inr (.inl a)
    · exact .inr (.inr u)
  · rintro (rfl|rfl|rfl)
    · exact le_rfl
    · exact siS4KLeA
    · exact le_top
  · intro l
    rcases eq_or_lt_of_le l with e|e
    · exact .inl e.symm
    · exact .inr (topA.2 _ e)
  · rintro (rfl|rfl)
    · exact le_rfl
    · exact le_top
  · intro hm
    rcases (simpleExamplesS4NormalList _).mp hn with b|k|a|u
    · exfalso
      have inc : H < siS4A := by
        rw [b,bot_lt_iff_ne_bot]
        intro e
        have c := siS4ACard
        change Nat.card siS4A = 12 at c
        rw [e,Subgroup.card_bot] at c
        omega
      exact topA.ne_top (hm.2.2 _ inferInstance inc)
    · exact (topA.ne_top (hm.2.2 _ inferInstance (k.symm ▸ siS4KLtA))).elim
    · exact a
    · exact (hm.2.1 u).elim
  · rintro rfl
    exact simpMaxNormalOfNormalCoatom inferInstance topA

noncomputable def simpleExamplesS4KleinQuotient :
    (SiS4 ⧸ simpleExamplesS4Klein) ≃* SiS3 :=
  Arche.Lessons.Homomorphisms.SecondIsomorphism.secondIsoS4OverKleinIsS3

noncomputable def simpleExamplesS4AlternatingQuotient :
    (SiS4 ⧸ siS4A) ≃* SiC 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact mulEquivOfPrimeCardEq siS4AIndex (Nat.card_zmod 2)

private theorem simpQuotientNormalCarriers {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (Q : Subgroup (G ⧸ N)) :
    Q.Normal ↔ ∃ K : Subgroup G, K.Normal ∧ N≤K ∧ K.map (QuotientGroup.mk' N)=Q := by
  constructor
  · intro h
    let K := Q.comap (QuotientGroup.mk' N)
    have hk : N ≤ K := by
      intro x hx
      change QuotientGroup.mk' N x ∈ Q
      have eq : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [eq]
      exact Q.one_mem
    exact ⟨K,h.comap _,hk,Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) Q⟩
  · rintro ⟨K,h,_,rfl⟩
    exact h.map _ (QuotientGroup.mk'_surjective _)

private theorem simpMapKernelToBottom {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    N.map (QuotientGroup.mk' N) = ⊥ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff y).mpr hy)
  · intro hx
    rw [Subgroup.mem_bot.mp hx]
    exact one_mem _

theorem simpleCyclicTwelveModuloFourNormalList (Q : Subgroup (SiC 12 ⧸ simpleCyclicNamedSubgroup 12 4)) :
    Q.Normal ↔ Q=⊥ ∨ Q=(simpleCyclicNamedSubgroup 12 2).map
      (QuotientGroup.mk' (simpleCyclicNamedSubgroup 12 4)) ∨ Q=⊤ := by
  constructor
  · intro h
    obtain ⟨K,_,inc,img⟩ := (simpQuotientNormalCarriers _ Q).mp h
    rcases (simpleCyclicTwelveUpperSubgroups K).2.2.1.mp inc with rfl|rfl|rfl
    · exact .inl (img.symm.trans (simpMapKernelToBottom _))
    · exact .inr (.inl img.symm)
    · exact .inr (.inr (img.symm.trans (map_top_of_surjective _ (QuotientGroup.mk'_surjective _))))
  · rintro (rfl|rfl|rfl)
    · infer_instance
    · exact (inferInstance : (simpleCyclicNamedSubgroup 12 2).Normal).map _
        (QuotientGroup.mk'_surjective _)
    · infer_instance

theorem simpleExamplesS4KleinQuotientNormalList (Q : Subgroup (SiS4 ⧸ simpleExamplesS4Klein)) :
    (Q.Normal ↔ Q=⊥ ∨ Q=siS4A.map (QuotientGroup.mk' simpleExamplesS4Klein) ∨ Q=⊤) ∧
    Nat.card (SiS4 ⧸ simpleExamplesS4Klein)=6 ∧
    Nat.card (siS4A.map (QuotientGroup.mk' simpleExamplesS4Klein))=3 := by
  refine ⟨⟨?_,?_⟩,siS4KIndex,?_⟩
  · intro h
    obtain ⟨K,hn,inc,img⟩ := (simpQuotientNormalCarriers _ Q).mp h
    rcases (simpleExamplesS4UpperNormals K hn).1.mp inc with rfl|rfl|rfl
    · exact .inl (img.symm.trans (simpMapKernelToBottom _))
    · exact .inr (.inl img.symm)
    · exact .inr (.inr (img.symm.trans (map_top_of_surjective _ (QuotientGroup.mk'_surjective _))))
  · rintro (rfl|rfl|rfl)
    · infer_instance
    · exact (inferInstance : siS4A.Normal).map _ (QuotientGroup.mk'_surjective _)
    · infer_instance
  · let Q := siS4A.map (QuotientGroup.mk' simpleExamplesS4Klein)
    let _ : Q.Normal := (inferInstance : siS4A.Normal).map _ (QuotientGroup.mk'_surjective _)
    have ind : Q.index=2 := by
      change Nat.card ((SiS4 ⧸ simpleExamplesS4Klein) ⧸ Q)=2
      exact (Nat.card_congr (QuotientGroup.quotientQuotientEquivQuotient _ _ siS4KLeA).toEquiv).trans siS4AIndex
    have eq := Q.card_mul_index
    rw [ind,show Nat.card (SiS4 ⧸ simpleExamplesS4Klein)=6 from siS4KIndex] at eq
    change Nat.card Q=3
    omega

end SmallSymmetricFourExamples

end

section

section SmallOrderEightExamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem siSmallEightMaximalFromNormalList {G : Type*} [Group G]
    (H Z : Subgroup G) (subs : Fin 3 → Subgroup G)
    (enumeration : H.Normal → H=⊥ ∨ H=Z ∨ (∃ i : Fin 3, H=subs i) ∨ H=⊤)
    (four : ∀ i, Nat.card (subs i)=4) (eight : Nat.card G=8) (properCentral : Z < subs 0) :
    simpMaximalNormal H ↔ ∃ i : Fin 3, H=subs i := by
  have two (j : Fin 3) : (subs j).index=2 :=
    simpNamedIndex _ 8 4 2 (four j) eight rfl (by decide)
  have maxi (j : Fin 3) : IsCoatom (subs j) :=
    isCoatom_of_index_prime ((two j).symm ▸ Nat.prime_two)
  refine ⟨fun h => ?_,?_⟩
  · rcases enumeration h.1 with b|z|found|t
    · exfalso
      have inc : H < subs 0 := by
        rw [b,bot_lt_iff_ne_bot]
        intro e
        have c := four 0
        rw [e,Subgroup.card_bot] at c
        omega
      exact (maxi 0).ne_top (h.2.2 _ (normal_of_index_eq_two (two 0)) inc)
    · exact ((maxi 0).ne_top (h.2.2 _ (normal_of_index_eq_two (two 0)) (z.symm ▸ properCentral))).elim
    · exact found
    · exact (h.2.1 t).elim
  · rintro ⟨j,rfl⟩
    exact simpMaxNormalOfNormalCoatom (normal_of_index_eq_two (two j)) (maxi j)

private abbrev SiD4 := AutomorphismsD4
private abbrev siDr := automorphismsD4r
private abbrev siDs := automorphismsD4s
private def siDC : Finset SiD4 := {1,siDr^2}
private def siDsets (i : Fin 3) : Finset SiD4 :=
  ![{1,siDr,siDr^2,siDr^3},{1,siDr^2,siDs,siDr^2*siDs},
    {1,siDr^2,siDr*siDs,siDr^3*siDs}] i
def simpleExamplesD4Centre : Subgroup SiD4 := simpNamedCarrier siDC (by decide) (by decide)
def simpleExamplesD4Maxim (i : Fin 3) : Subgroup SiD4 :=
  simpNamedCarrier (siDsets i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private theorem siDCard : Nat.card SiD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
private theorem siDCCard : Nat.card simpleExamplesD4Centre=2 :=
  (simpNamedCarrierCard _ _).trans (by decide)
private theorem siD4Card (i : Fin 3) : Nat.card (simpleExamplesD4Maxim i)=4 :=
  (simpNamedCarrierCard _ _).trans ((by decide : ∀ i : Fin 3, (siDsets i).card=4) i)
private theorem siD4Index (i : Fin 3) : (simpleExamplesD4Maxim i).index=2 :=
  simpNamedIndex _ 8 4 2 (siD4Card i) siDCard rfl (by decide)

private theorem siD4CentreExact : center SiD4 = simpleExamplesD4Centre :=
  SetLike.coe_injective automorphismsD4ConjugacyAndCentre.2.2.2.2.2

private theorem siD4CentreProper : simpleExamplesD4Centre < simpleExamplesD4Maxim 0 := by
  apply lt_of_le_of_ne (show simpleExamplesD4Centre ≤ simpleExamplesD4Maxim 0 from
    (by decide : ∀ x : SiD4, x ∈ siDC → x ∈ siDsets 0))
  intro e
  have c := siDCCard
  rw [e,siD4Card] at c
  omega

theorem simpleExamplesD4NormalLattice (H : Subgroup SiD4) :
    (H.Normal ↔ H=⊥ ∨ H=simpleExamplesD4Centre ∨
      (∃ i : Fin 3, H=simpleExamplesD4Maxim i) ∨ H=⊤) ∧
    (simpMaximalNormal H ↔ ∃ i : Fin 3, H=simpleExamplesD4Maxim i) := by
  have list : H.Normal ↔ H=⊥ ∨ H=simpleExamplesD4Centre ∨
      (∃ i : Fin 3, H=simpleExamplesD4Maxim i) ∨ H=⊤ := by
    constructor
    · intro hn
      obtain ⟨S,rep,nc⟩ := Arche.Lessons.Cosets.NormalSubgroups.exercise02DihedralFourNormal H
      have q := nc.mp hn
      change S ∈ ({{1},siDC,siDsets 0,siDsets 1,siDsets 2,Finset.univ} : Finset (Finset SiD4)) at q
      simp only [Finset.mem_insert,Finset.mem_singleton] at q
      rcases q with b|z|r|k₁|k₂|t
      · exact .inl (SetLike.coe_injective (by rw [rep,b]; simp))
      · exact .inr (.inl (SetLike.coe_injective (by rw [rep,z]; rfl)))
      · exact .inr (.inr (.inl ⟨0,SetLike.coe_injective (by rw [rep,r]; rfl)⟩))
      · exact .inr (.inr (.inl ⟨1,SetLike.coe_injective (by rw [rep,k₁]; rfl)⟩))
      · exact .inr (.inr (.inl ⟨2,SetLike.coe_injective (by rw [rep,k₂]; rfl)⟩))
      · exact .inr (.inr (.inr (SetLike.coe_injective (by rw [rep,t]; simp))))
    · rintro (rfl|rfl|⟨j,rfl⟩|rfl)
      · infer_instance
      · rw [← siD4CentreExact]; infer_instance
      · exact normal_of_index_eq_two (siD4Index j)
      · infer_instance
  exact ⟨list,siSmallEightMaximalFromNormalList _ _ _ list.mp siD4Card siDCard siD4CentreProper⟩

private abbrev SiQ8 := QuaternionGroup 2
private def siQz : SiQ8 := QuaternionGroup.a 2
private def siQi : SiQ8 := QuaternionGroup.a 1
private def siQj : SiQ8 := QuaternionGroup.xa 0
private def siQk := siQi*siQj
private def siQC : Finset SiQ8 := {1,siQz}
private def siQsets (i : Fin 3) : Finset SiQ8 :=
  let x := ![siQi,siQj,siQk] i
  {1,siQz,x,siQz*x}
def simpleExamplesQuaternionCentre : Subgroup SiQ8 := simpNamedCarrier siQC (by decide) (by decide)
def simpleExamplesQuaternionMaxim (i : Fin 3) : Subgroup SiQ8 :=
  simpNamedCarrier (siQsets i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
private theorem siQCard : Nat.card SiQ8 = 8 := Nat.card_eq_fintype_card.trans (by decide)
private theorem siQCCard : Nat.card simpleExamplesQuaternionCentre=2 :=
  (simpNamedCarrierCard _ _).trans (by decide)
private theorem siQ8Card (i : Fin 3) : Nat.card (simpleExamplesQuaternionMaxim i)=4 :=
  (simpNamedCarrierCard _ _).trans ((by decide : ∀ i : Fin 3, (siQsets i).card=4) i)
private theorem siQ8Index (i : Fin 3) : (simpleExamplesQuaternionMaxim i).index=2 :=
  simpNamedIndex _ 8 4 2 (siQ8Card i) siQCard rfl (by decide)

private theorem siQ8CentreProper : simpleExamplesQuaternionCentre < simpleExamplesQuaternionMaxim 0 := by
  apply lt_of_le_of_ne (show simpleExamplesQuaternionCentre ≤ simpleExamplesQuaternionMaxim 0 from
    (by decide : ∀ x : SiQ8, x ∈ siQC → x ∈ siQsets 0))
  intro e
  have c := siQCCard
  rw [e,siQ8Card] at c
  omega

open scoped Pointwise

theorem simpleExamplesQuaternionNormalLattice (H : Subgroup SiQ8) :
    H.Normal ∧ (H=⊥ ∨ H=simpleExamplesQuaternionCentre ∨
      (∃ i : Fin 3, H=simpleExamplesQuaternionMaxim i) ∨ H=⊤) ∧
    (simpMaximalNormal H ↔ ∃ i : Fin 3, H=simpleExamplesQuaternionMaxim i) := by
  have n := Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal H
  have list : H=⊥ ∨ H=simpleExamplesQuaternionCentre ∨
      (∃ i : Fin 3, H=simpleExamplesQuaternionMaxim i) ∨ H=⊤ := by
    let S := (Set.toFinite (H : Set SiQ8)).toFinset
    have rep : (H : Set SiQ8) = S := by simp [S]
    have subgrp : 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S := by
      have mem (x : SiQ8) : x ∈ S ↔ x ∈ H := by rw [← Finset.mem_coe,← rep]; rfl
      refine ⟨(mem _).mpr H.one_mem,?_,?_⟩
      · intro x hx
        obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hx
        exact (mem _).mpr (H.mul_mem ((mem _).mp ha) ((mem _).mp hb))
      · intro x hx
        obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp hx
        exact (mem _).mpr (H.inv_mem ((mem _).mp ha))
    have valid : ∀ S : (Finset.univ : Finset SiQ8).powerset,
        1 ∈ S.val → S.val*S.val ⊆ S.val → S.val⁻¹ ⊆ S.val →
        S.val = {1} ∨ S.val = siQC ∨ (∃ i : Fin 3, S.val = siQsets i) ∨ S.val = Finset.univ := by
      set_option maxRecDepth 18000 in
      decide
    have cases : S = {1} ∨ S = siQC ∨ (∃ i : Fin 3, S = siQsets i) ∨ S = Finset.univ :=
      valid ⟨S,Finset.mem_powerset.mpr (Finset.subset_univ _)⟩ subgrp.1 subgrp.2.1 subgrp.2.2
    rcases cases with b|c|⟨i,ei⟩|t
    · exact .inl (SetLike.coe_injective (by rw [rep,b]; simp))
    · exact .inr (.inl (SetLike.coe_injective (by rw [rep,c]; rfl)))
    · exact .inr (.inr (.inl ⟨i,SetLike.coe_injective (by rw [rep,ei]; rfl)⟩))
    · exact .inr (.inr (.inr (SetLike.coe_injective (by rw [rep,t]; simp))))
  exact ⟨n,list,siSmallEightMaximalFromNormalList _ _ _ (fun _ => list) siQ8Card siQCard siQ8CentreProper⟩

local instance : simpleExamplesD4Centre.Normal := by rw [← siD4CentreExact]; infer_instance
local instance (i : Fin 3) : (simpleExamplesD4Maxim i).Normal := normal_of_index_eq_two (siD4Index i)
local instance (i : Fin 3) : (simpleExamplesQuaternionMaxim i).Normal := normal_of_index_eq_two (siQ8Index i)

theorem simpleExamplesEightOrdersAndQuotients (i : Fin 3) :
    (simpleExamplesD4Maxim i).index=2 ∧ (simpleExamplesQuaternionMaxim i).index=2 ∧
    Nonempty ((SiD4 ⧸ simpleExamplesD4Maxim i) ≃* SiC 2) ∧
    Nonempty ((SiQ8 ⧸ simpleExamplesQuaternionMaxim i) ≃* SiC 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨siD4Index i,siQ8Index i,⟨mulEquivOfPrimeCardEq (siD4Index i) (siCGroupCard 2)⟩,
    ⟨mulEquivOfPrimeCardEq (siQ8Index i) (siCGroupCard 2)⟩⟩

theorem simpleExamplesD4IntersectionAndKleinQuotient :
    (∀ i j : Fin 3, i≠j → simpleExamplesD4Maxim i ⊓ simpleExamplesD4Maxim j = simpleExamplesD4Centre) ∧
    simpleExamplesD4Centre.index = 4 ∧
    (∀ x : SiD4 ⧸ simpleExamplesD4Centre, x^2=1) ∧
    Nonempty ((SiD4 ⧸ simpleExamplesD4Centre) ≃* AutomorphismsV4) := by
  have index : simpleExamplesD4Centre.index=4 :=
    simpNamedIndex _ 8 2 4 siDCCard siDCard rfl (by decide)
  have square (x : SiD4 ⧸ simpleExamplesD4Centre) : x^2=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective simpleExamplesD4Centre x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((by decide : ∀ g : SiD4, g^2 ∈ siDC) g)
  have ne : (QuotientGroup.mk' simpleExamplesD4Centre siDr) ≠ 1 :=
    fun e => (by decide : siDr ∉ siDC) ((QuotientGroup.eq_one_iff _).mp e)
  have e : Monoid.exponent (SiD4 ⧸ simpleExamplesD4Centre) = 2 := by
    have d := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr square
    rcases (Nat.dvd_prime Nat.prime_two).mp d with q|q
    · exact (ne (by simpa only [q,pow_one] using
        Monoid.pow_exponent_eq_one (QuotientGroup.mk' simpleExamplesD4Centre siDr))).elim
    · exact q
  let _ : IsKleinFour (SiD4 ⧸ simpleExamplesD4Centre) := ⟨index,e⟩
  refine ⟨?_,index,square,IsKleinFour.nonempty_mulEquiv⟩
  intro i j neq
  ext x
  exact (by decide : ∀ i j : Fin 3, i≠j → ∀ x : SiD4,
    (x ∈ siDsets i ∧ x ∈ siDsets j) ↔ x ∈ siDC) i j neq x

end SmallOrderEightExamples

end

section

section SmallSimpleAndNonsimpleExamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem siNotSimpleByProperNormal {G : Type*} [Group G] (N : Subgroup G)
    (hn : N.Normal) (bot : N ≠ ⊥) (top : N ≠ ⊤) : ¬ SimpleByNormals G := by
  intro h
  exact (h.2 N hn).elim bot top

private theorem siNotSimpleByCard {G : Type*} [Group G] (N : Subgroup G)
    (hn : N.Normal) (gt : 1 < Nat.card N) (lt : Nat.card N < Nat.card G) : ¬ SimpleByNormals G := by
  apply siNotSimpleByProperNormal N hn
  · intro eq
    rw [eq,Subgroup.card_bot] at gt
    omega
  · intro eq
    rw [eq,Subgroup.card_top] at lt
    omega

theorem simpleExamplesPrimeOrder {G : Type*} [Group G] (p : (Nat.card G).Prime) :
    SimpleByNormals G := by
  have large := p.one_lt
  let _ : Finite G := (Nat.card_pos_iff.mp p.pos).2
  refine ⟨(Finite.one_lt_card_iff_nontrivial (α := G)).mp large,?_⟩
  intro H _
  rcases (Nat.dvd_prime p).mp H.card_subgroup_dvd_card with one|top
  · exact .inl ((Subgroup.eq_bot_iff_card H).mpr one)
  · exact .inr (Subgroup.eq_top_of_card_eq H top)

theorem simpleExamplesAlternatingAtLeastFive (n : ℕ) (large : 5 ≤ n) :
    SimpleByNormals (alternatingGroup (Fin n)) := by
  let _ := alternatingGroup.isSimpleGroup (α := Fin n) (by simpa using large)
  refine ⟨inferInstance,fun H h => ?_⟩
  let _ := h
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H

private abbrev SiA5 := alternatingGroup (Fin 5)
private abbrev SiS5 := Equiv.Perm (Fin 5)
private abbrev siA5Swap (i j : Fin 5) : SiS5 := Equiv.swap i j
private def siA5Two : SiA5 := ⟨siA5Swap 0 1 * siA5Swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def siA5Three : SiA5 := ⟨siA5Swap 0 1 * siA5Swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def siA5Five : SiA5 := ⟨siA5Swap 0 1 * siA5Swap 1 2 * siA5Swap 2 3 * siA5Swap 3 4,
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def siA5Conj : SiA5 := ⟨siA5Swap 2 3 * siA5Swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def siA5Moved : SiA5 := ⟨siA5Swap 0 1 * siA5Swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def siA5ThreeCarrier : Finset SiA5 := {1,siA5Three,siA5Three⁻¹}

private theorem siA5Card : Nat.card SiA5 = 60 := Nat.card_eq_fintype_card.trans (by decide)

theorem simpleExamplesA5ExplicitOrders :
    Nat.card SiA5=60 ∧ ¬ (Nat.card SiA5).Prime ∧
    Nat.card (zpowers siA5Two)=2 ∧ Nat.card (zpowers siA5Three)=3 ∧ Nat.card (zpowers siA5Five)=5 := by
  refine ⟨siA5Card,by rw [siA5Card]; decide, ?_, ?_, ?_⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)

theorem simpleExamplesA5NonNormalThreeCycle :
    siA5Conj*siA5Three*siA5Conj⁻¹ = siA5Moved ∧ ¬ (zpowers siA5Three).Normal := by
  have carrier : zpowers siA5Three = simpNamedCarrier siA5ThreeCarrier (by decide) (by decide) := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact zpowers_le.mpr (show siA5Three ∈ siA5ThreeCarrier by decide)
    · rw [simpNamedCarrierCard,simpleExamplesA5ExplicitOrders.2.2.2.1]
      decide
  refine ⟨by decide,?_⟩
  intro h
  have x := h.conj_mem siA5Three (mem_zpowers siA5Three) siA5Conj
  rw [carrier] at x
  exact (by decide : siA5Conj*siA5Three*siA5Conj⁻¹ ∉ siA5ThreeCarrier) x

private def siA5FirstFour : Finset (Fin 5) := Finset.univ.erase 4
private theorem siA5FirstFourCard : Nat.card siA5FirstFour=4 := Nat.card_eq_fintype_card.trans (by decide)
private noncomputable def siA5FirstFourEquiv : Fin 4 ≃ siA5FirstFour := by
  let emb (i : Fin 4) : siA5FirstFour := ⟨i.castSucc,(by decide : ∀ i : Fin 4, i.castSucc ∈ siA5FirstFour) i⟩
  exact Equiv.ofBijective emb ⟨fun a b eq => Fin.castSucc_injective _ (congrArg Subtype.val eq),
    (by decide : ∀ j : siA5FirstFour, ∃ i : Fin 4, emb i=j)⟩

noncomputable def simpleExamplesA5A4Embedding : (alternatingGroup (Fin 4)) →* SiA5 :=
  (alternatingGroup.ofSubtype siA5FirstFour).comp siA5FirstFourEquiv.altCongrHom.toMonoidHom

theorem simpleExamplesA5A4EmbeddingImage :
    Function.Injective simpleExamplesA5A4Embedding ∧
    (∀ x : SiA5, x ∈ simpleExamplesA5A4Embedding.range ↔ (x : SiS5) 4=4) ∧
    Nat.card simpleExamplesA5A4Embedding.range=12 ∧
    ¬ SimpleByNormals (alternatingGroup (Fin 4)) := by
  have inject : Function.Injective simpleExamplesA5A4Embedding :=
    alternatingGroup.ofSubtype_injective.comp siA5FirstFourEquiv.altCongrHom.injective
  refine ⟨inject,?_,(Nat.card_congr (MonoidHom.ofInjective inject).symm.toEquiv).trans siS4ACard,?_⟩
  · intro x
    have range : simpleExamplesA5A4Embedding.range =
        (alternatingGroup.ofSubtype siA5FirstFour).range := by
      unfold simpleExamplesA5A4Embedding
      rw [MonoidHom.range_comp,MonoidHom.range_eq_top_of_surjective _
        siA5FirstFourEquiv.altCongrHom.surjective,Subgroup.map_top]
    rw [range,alternatingGroup.mem_range_ofSubtype_iff]
    simp only [siA5FirstFour,Finset.subset_erase,Finset.subset_univ,true_and,
      Equiv.Perm.mem_support,not_not]
  · have c4 : Nat.card (Fin 4)=4 := Nat.card_eq_fintype_card.trans (by decide)
    exact siNotSimpleByCard (alternatingGroup.kleinFour (Fin 4))
      (alternatingGroup.normal_kleinFour c4)
      (by rw [alternatingGroup.kleinFour_card_of_card_eq_four c4]; decide)
      (by rw [alternatingGroup.kleinFour_card_of_card_eq_four c4,siS4ACard]; decide)

theorem simpleExamplesA5MaximalNormalBottom (H : Subgroup SiA5) :
    (H.Normal ↔ H=⊥ ∨ H=⊤) ∧
    (simpMaximalNormal H ↔ H=⊥) ∧ Nonempty ((SiA5 ⧸ (⊥ : Subgroup SiA5)) ≃* SiA5) := by
  have hn := (simpleExamplesAlternatingAtLeastFive 5 (by decide)).2
  refine ⟨⟨hn H,by rintro (rfl|rfl) <;> infer_instance⟩,⟨?_,?_⟩,⟨QuotientGroup.quotientBot⟩⟩
  · intro h
    exact (hn H h.1).resolve_right h.2.1
  · rintro rfl
    refine ⟨inferInstance,?_,fun K hk ge => (hn K hk).resolve_left ge.ne'⟩
    intro eq
    have d : 1 = Nat.card SiA5 := (Subgroup.card_bot (G := SiA5)).symm.trans
      ((congrArg (fun J : Subgroup SiA5 => Nat.card J) eq).trans Subgroup.card_top)
    rw [siA5Card] at d
    omega

theorem simpleExamplesSymmetricNotSimple (n : ℕ) (large : 3≤n) :
    (alternatingGroup (Fin n)).index=2 ∧ 3 ≤ Nat.card (alternatingGroup (Fin n)) ∧
    ¬ SimpleByNormals (Equiv.Perm (Fin n)) := by
  have nt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let _ := nt
  have index : (alternatingGroup (Fin n)).index=2 := alternatingGroup.index_eq_two
  have order : Nat.card (alternatingGroup (Fin n))=n.factorial/2 := by rw [nat_card_alternatingGroup]; simp
  have f : 6 ≤ n.factorial := Nat.factorial_le large
  have lower : 3 ≤ Nat.card (alternatingGroup (Fin n)) := by rw [order]; omega
  have d := (alternatingGroup (Fin n)).card_mul_index
  rw [index] at d
  exact ⟨index,lower,siNotSimpleByCard (alternatingGroup (Fin n)) inferInstance (by omega) (by omega)⟩

private def siDihedralRotationMap (n : ℕ) : SiC n →* DihedralGroup n :=
  { toFun := fun x => DihedralGroup.r x.toAdd
    map_one' := rfl
    map_mul' := by intro x y; rfl }

theorem simpleExamplesDihedralNotSimple (n : ℕ) (large : 2≤n) :
    (siDihedralRotationMap n).range.index=2 ∧ Nat.card (siDihedralRotationMap n).range=n ∧
    ¬ SimpleByNormals (DihedralGroup n) := by
  let _ : NeZero n := ⟨by omega⟩
  have inj : Function.Injective (siDihedralRotationMap n) := fun _ _ h => DihedralGroup.r.inj h
  have c := (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans (siCGroupCard n)
  have size : Nat.card (DihedralGroup n) = 2*n := DihedralGroup.nat_card
  have index : (siDihedralRotationMap n).range.index=2 :=
    simpNamedIndex _ _ _ _ c size (Nat.mul_comm n 2) (by omega)
  exact ⟨index,c,siNotSimpleByCard _ (normal_of_index_eq_two index)
    (by rw [c]; omega) (by rw [c,size]; omega)⟩

theorem simpleExamplesQ8HasProperCentre :
    center SiQ8 = simpleExamplesQuaternionCentre ∧ ¬ SimpleByNormals SiQ8 := by
  have eq : center SiQ8 = simpleExamplesQuaternionCentre := by
    ext x
    rw [Subgroup.mem_center_iff]
    exact (by decide : ∀ x : SiQ8, (∀ a : SiQ8, a*x=x*a) ↔ x ∈ siQC) x
  have n : simpleExamplesQuaternionCentre.Normal := by rw [← eq]; infer_instance
  exact ⟨eq,siNotSimpleByCard _ n (by rw [siQCCard]; decide) (by rw [siQCCard,siQCard]; decide)⟩

end SmallSimpleAndNonsimpleExamples

end

section

section SmallExtensionExamplesAndCounterexamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

local instance : simpleExamplesS3Alternating.Normal := normal_of_index_eq_two siSAIndex

private theorem siQuotientPrime {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {p : ℕ}
    [Fact (Nat.Prime p)] (h : H.index=p) : Nonempty ((G ⧸ H) ≃* SiC p) := by
  let _ : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  exact ⟨mulEquivOfPrimeCardEq h (siCGroupCard p)⟩

private abbrev SiV4 := AutomorphismsV4
private abbrev siVa := automorphismsV4a
private abbrev siVb := automorphismsV4b
private def siVLine : Subgroup SiV4 := zpowers siVa

private theorem siVLineCard : Nat.card siVLine=2 := by
  have two : orderOf siVa=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  exact (Nat.card_zpowers _).trans two

theorem simpleExamplesSameEndsC4Klein :
    Nat.card (simpleCyclicNamedSubgroup 4 2)=2 ∧ Nonempty ((SiC 4 ⧸ simpleCyclicNamedSubgroup 4 2) ≃* SiC 2) ∧
    Nat.card siVLine=2 ∧ Nonempty ((SiV4 ⧸ siVLine) ≃* SiC 2) ∧
    ¬ Nonempty (SiC 4 ≃* SiV4) ∧
    (siCgen 4)^2 ≠ 1 ∧ siVb^2=1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c4 : Nat.card (simpleCyclicNamedSubgroup 4 2)=2 := (siCSubCard _ _).trans (by decide)
  have v4 : Nat.card SiV4=4 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨c4,siQuotientPrime ((siCSubIndex _ _).trans (by decide)),
    siVLineCard,siQuotientPrime (simpNamedIndex _ 4 2 2 siVLineCard v4 rfl (by decide)),?_,by decide,by decide⟩
  rintro ⟨e⟩
  have pow := (by decide : ∀ x : SiV4, x^2=1) (e (siCgen 4))
  rw [← map_pow, ← map_one e] at pow
  exact (by decide : (siCgen 4)^2 ≠ 1) (e.injective pow)

theorem simpleExamplesDifferentSimpleQuotientsOfSix :
    simpMaximalNormal (simpleCyclicNamedSubgroup 6 2) ∧
    simpMaximalNormal (simpleCyclicNamedSubgroup 6 3) ∧
    Nonempty ((SiC 6 ⧸ simpleCyclicNamedSubgroup 6 2) ≃* SiC 2) ∧
    Nonempty ((SiC 6 ⧸ simpleCyclicNamedSubgroup 6 3) ≃* SiC 3) ∧
    ¬ Nonempty ((SiC 6 ⧸ simpleCyclicNamedSubgroup 6 2) ≃* (SiC 6 ⧸ simpleCyclicNamedSubgroup 6 3)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have a : (simpleCyclicNamedSubgroup 6 2).index=2 := (siCSubIndex _ _).trans (by decide)
  have b : (simpleCyclicNamedSubgroup 6 3).index=3 := (siCSubIndex _ _).trans (by decide)
  refine ⟨simpMaxNormalOfNormalCoatom inferInstance (isCoatom_of_index_prime (a.symm ▸ Nat.prime_two)),
    simpMaxNormalOfNormalCoatom inferInstance (isCoatom_of_index_prime (b.symm ▸ Nat.prime_three)),
    siQuotientPrime a,siQuotientPrime b,?_⟩
  rintro ⟨e⟩
  exact (by decide : (2:ℕ) ≠ 3) (a.symm.trans ((Nat.card_congr e.toEquiv).trans b))

theorem simpleExamplesSameEndsC6S3 :
    Nat.card (simpleCyclicNamedSubgroup 6 2)=3 ∧ Nat.card simpleExamplesS3Alternating=3 ∧
    Nonempty ((SiC 6 ⧸ simpleCyclicNamedSubgroup 6 2) ≃* SiC 2) ∧
    Nonempty ((SiS3 ⧸ simpleExamplesS3Alternating) ≃* SiC 2) ∧
    ¬ Nonempty (SiC 6 ≃* SiS3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(siCSubCard _ _).trans (by decide),siSACard,
    siQuotientPrime ((siCSubIndex _ _).trans (by decide)),⟨simpleExamplesS3QuotientC2⟩,?_⟩
  rintro ⟨e⟩
  obtain ⟨a,ha⟩ := e.surjective siSx
  obtain ⟨b,hb⟩ := e.surjective siSy
  have eq : e (a*b)=e (b*a) := congrArg e (mul_comm a b)
  rw [map_mul,map_mul,ha,hb] at eq
  exact (by decide : siSx*siSy ≠ siSy*siSx) eq

private abbrev SiRat := Multiplicative ℚ
private abbrev SiInt := Multiplicative ℤ
private def siIntRat : SiInt →* SiRat := (Int.castAddHom ℚ).toMultiplicative

theorem simpleExamplesQNotSimple : ¬ SimpleByNormals SiRat := by
  apply siNotSimpleByProperNormal siIntRat.range inferInstance
  · intro eq
    have mem : Multiplicative.ofAdd (1:ℚ) ∈ siIntRat.range := ⟨Multiplicative.ofAdd (1:ℤ), by decide⟩
    rw [eq,Subgroup.mem_bot] at mem
    exact (by decide : Multiplicative.ofAdd (1:ℚ) ≠ (1:SiRat)) mem
  · intro eq
    have h : Multiplicative.ofAdd (1/2:ℚ) ∈ siIntRat.range := eq.symm ▸ mem_top _
    obtain ⟨z,e⟩ := h
    have d := congrArg (fun q : SiRat => q.toAdd.den) e
    change (z.toAdd : ℚ).den = (1/2 : ℚ).den at d
    norm_num at d

theorem simpleExamplesZNotSimple : ¬ SimpleByNormals SiInt := by
  let two : SiInt := Multiplicative.ofAdd (2:ℤ)
  apply siNotSimpleByProperNormal (zpowers two) inferInstance
  · intro eq
    have h := mem_zpowers two
    rw [eq,Subgroup.mem_bot] at h
    exact (by decide : two ≠ 1) h
  · intro eq
    have h : Multiplicative.ofAdd (1:ℤ) ∈ zpowers two := eq.symm ▸ mem_top _
    obtain ⟨k,e⟩ := mem_zpowers_iff.mp h
    change k • (2 : ℤ) = 1 at e
    rw [zsmul_eq_mul] at e
    omega

theorem simpleExamplesRationalsNoMaximalNormal :
    ∀ M : Subgroup SiRat, ¬ MaximalNormal M := by
  intro M h
  have simple := (maximalNormalIffSimpleQuotient M).mp h
  have prime := (simpleAbelianByNamingSubgroups.mp simple).2
  let p := Nat.card (SiRat ⧸ M)
  have pp : 0 < (p : ℚ) := by exact_mod_cast prime.pos
  have all (y : SiRat ⧸ M) : y=1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M y
    let z : SiRat := Multiplicative.ofAdd (x.toAdd/(p : ℚ))
    have pow : z^p=x := by
      change p • (x.toAdd / (p : ℚ)) = x.toAdd
      rw [nsmul_eq_mul]
      field_simp
    calc
      QuotientGroup.mk' M x = (QuotientGroup.mk' M z)^p := by rw [← map_pow,pow]
      _ = 1 := pow_card_eq_one'
  obtain ⟨a,b,ab⟩ := simple.1
  exact ab ((all a).trans (all b).symm)

theorem simpleExamplesFiniteClosure {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    (Finite G → Finite (G ⧸ H)) ∧ (Finite H → Finite (G ⧸ H) → Finite G) := by
  refine ⟨fun g => ?_,fun h q => ?_⟩
  · let _ := g
    exact Finite.of_surjective _ (QuotientGroup.mk'_surjective H)
  · let _ := q
    exact H.finite_iff_finite_and_finiteIndex.mpr ⟨h,Subgroup.finiteIndex_of_finite_quotient⟩

theorem simpleExamplesFinitePClosure {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (p : ℕ) [Fact (Nat.Prime p)] :
    (IsPGroup p G → IsPGroup p (G ⧸ H)) ∧ (IsPGroup p H → IsPGroup p (G ⧸ H) → IsPGroup p G) := by
  refine ⟨fun g => ?_,fun h q => ?_⟩
  · obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp g
    exact IsPGroup.of_card_dvd_pow (show H.index ∣ p^j by rw [← hj]; exact H.index_dvd_card)
  · obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp h
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp q
    apply IsPGroup.of_card (n := j+k)
    rw [← H.card_mul_index,pow_add,hj,show H.index = Nat.card (G ⧸ H) from rfl,hk]

theorem simpleExamplesOrderPrimeToPClosure {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (p : ℕ) :
    (Nat.Coprime p (Nat.card G) → Nat.Coprime p (Nat.card (G ⧸ H))) ∧
    (Nat.Coprime p (Nat.card H) → Nat.Coprime p (Nat.card (G ⧸ H)) → Nat.Coprime p (Nat.card G)) := by
  refine ⟨fun h => h.coprime_dvd_right H.index_dvd_card,fun h q => ?_⟩
  rw [← H.card_mul_index]
  exact h.mul_right q

private def siTorsionFree (G : Type*) [Group G] : Prop :=
  ∀ (x : G) (m : ℕ), (0 < m) → x ^ m = 1 → x = 1

theorem simpleExamplesTorsionFreeExtension {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (h : siTorsionFree H) (q : siTorsionFree (G ⧸ H)) : siTorsionFree G := by
  intro x m pos pow
  have eq : (QuotientGroup.mk' H x)^m=1 := by rw [← map_pow,pow,map_one]
  have xh : x ∈ H := (QuotientGroup.eq_one_iff x).mp (q _ m pos eq)
  have sub : (⟨x,xh⟩ : H)^m=1 := Subtype.ext pow
  exact congrArg Subtype.val (h _ m pos sub)

end SmallExtensionExamplesAndCounterexamples

end

section

section SmallTorsionFreeCounterexample

open Subgroup
open scoped Pointwise

private abbrev SiZF := Multiplicative (ℤ × ZMod 2)
private def siTFWord (b : ZMod 2) : SiZF := Multiplicative.ofAdd (1,b)
private def siTFLine (b : ZMod 2) : Subgroup SiZF := zpowers (siTFWord b)
private def siTFTorsion : SiZF := Multiplicative.ofAdd (0,1)

private theorem siTFExponentValue (b : ZMod 2) (k : ℤ) :
    (siTFWord b)^k = Multiplicative.ofAdd (k,k • b) := by
  change k • ((1 : ℤ),b) = (k,k • b)
  ext <;> simp

private theorem siTFTorsionFreeLines (b : ZMod 2) : siTorsionFree (siTFLine b) := by
  intro x m mp pow
  obtain ⟨k,eq⟩ := mem_zpowers_iff.mp x.property
  have powInt : (m : ℤ) * k = 0 := by
    have pow' := congrArg (fun z : siTFLine b => z.val.toAdd.1) pow
    change (m • x.val.toAdd).1 = 0 at pow'
    rw [← eq,siTFExponentValue] at pow'
    simpa [nsmul_eq_mul] using pow'
  have k0 : k=0 := (mul_eq_zero.mp powInt).resolve_left (by exact_mod_cast mp.ne')
  exact Subtype.ext (by rw [← eq,k0,zpow_zero]; rfl)

private theorem siTFLinesMeetExactlyEven :
    siTFLine 0 ⊓ siTFLine 1 = zpowers ((siTFWord 0)^2) := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha⟩ := mem_zpowers_iff.mp h.1
    obtain ⟨b,hb⟩ := mem_zpowers_iff.mp h.2
    rw [siTFExponentValue] at ha hb
    have e : (a,a • (0 : ZMod 2)) = (b,b • (1 : ZMod 2)) := ha.trans hb.symm
    have ab : a=b := congrArg Prod.fst e
    have bcast : (b : ZMod 2)=0 := by
      have z := (congrArg Prod.snd e).symm
      simpa using z
    have bd : (2 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp bcast
    obtain ⟨k,eq⟩ := bd
    refine mem_zpowers_iff.mpr ⟨k,?_⟩
    rw [← zpow_natCast,← zpow_mul,siTFExponentValue]
    rw [ab,eq] at ha
    exact ha
  · intro h
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp h
    rw [← zpow_natCast,← zpow_mul]
    refine ⟨zpow_mem_zpowers _ _,mem_zpowers_iff.mpr ⟨2*k,?_⟩⟩
    rw [siTFExponentValue,siTFExponentValue]
    have even : ((2*k : ℤ) : ZMod 2)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (2*k) 2).mpr ⟨k,rfl⟩
    exact congrArg Multiplicative.ofAdd (Prod.ext rfl (by simpa using even))

theorem simpleExamplesTorsionFreeProductFails :
    siTorsionFree (siTFLine 0) ∧ siTorsionFree (siTFLine 1) ∧ (siTFLine 1).Normal ∧
    siTFTorsion ∈ ((siTFLine 0 : Set SiZF) * (siTFLine 1 : Set SiZF)) ∧ siTFTorsion^2=1 ∧ siTFTorsion≠1 ∧
    ¬ siTorsionFree (siTFLine 0 ⊔ siTFLine 1 : Subgroup SiZF) ∧
    (siTFLine 0 ⊓ siTFLine 1 : Subgroup SiZF).relIndex (siTFLine 0) = 2 := by
  have e : (siTFWord 0)⁻¹*(siTFWord 1)=siTFTorsion := by decide
  have non : siTFTorsion≠1 := by decide
  have sq : siTFTorsion^2=1 := by decide
  have product : siTFTorsion ∈ ((siTFLine 0 : Set SiZF) * (siTFLine 1 : Set SiZF)) :=
    Set.mem_mul.mpr ⟨_,(siTFLine 0).inv_mem (mem_zpowers _),_,mem_zpowers _,e⟩
  have sup : siTFTorsion ∈ (siTFLine 0 ⊔ siTFLine 1 : Subgroup SiZF) :=
    e ▸ mul_mem_sup ((siTFLine 0).inv_mem (mem_zpowers _)) (mem_zpowers _)
  refine ⟨siTFTorsionFreeLines _,siTFTorsionFreeLines _,inferInstance,product,sq,non,?_,?_⟩
  · intro tf
    have t : (⟨siTFTorsion,sup⟩ : (siTFLine 0 ⊔ siTFLine 1 : Subgroup SiZF))=1 :=
      tf _ 2 (by decide) (Subtype.ext sq)
    exact non (congrArg Subtype.val t)
  · rw [siTFLinesMeetExactlyEven]
    change (zpowers ((siTFWord 0)^(2 : ℤ))).relIndex (zpowers (siTFWord 0))=2
    rw [relIndex_zpowers_zpow]
    have ord : orderOf (siTFWord 0)=0 := by
      apply orderOf_eq_zero_iff.mpr
      intro fin
      obtain ⟨m,mp,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
      have z := congrArg (fun x : SiZF => x.toAdd.1) eq
      change m • (1 : ℤ) = 0 at z
      simp only [nsmul_eq_mul,mul_one] at z
      exact mp.ne' (by exact_mod_cast z)
    rw [ord]
    decide

end SmallTorsionFreeCounterexample

end

section

private theorem sgExPrimeSubgroups {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p) (H : Subgroup G) : H = ⊥ ∨ H = ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have dvd := H.card_subgroup_dvd_card
  rw [hcard] at dvd
  rcases (Nat.dvd_prime hp).mp dvd with one | full
  · exact Or.inl (H.eq_bot_of_card_eq one)
  · exact Or.inr (H.eq_top_of_card_eq (full.trans hcard.symm))

private theorem sgExSimplePrime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p) : IsSimpleGroup G := by
  have nt : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with hs | hh
    · have h1 : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr
        ⟨hs,⟨1⟩⟩
      exact False.elim (hp.ne_one (hcard.symm.trans h1))
    · exact hh
  exact { toNontrivial := nt, eq_bot_or_eq_top_of_normal := fun H _ => sgExPrimeSubgroups hp hcard H }

private theorem sgExProperNormalNotSimple {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (nontrivial : N ≠ ⊥) (proper : N ≠ ⊤) : ¬ IsSimpleGroup G := by
  intro h
  exact (h.eq_bot_or_eq_top_of_normal N).elim nontrivial proper

private theorem sgExSubgroupProperByCard {G : Type*} [Group G] (H : Subgroup G)
    (h : Nat.card H ≠ Nat.card G) : H ≠ ⊤ := by
  rintro rfl
  exact h Subgroup.card_top

private theorem sgExSubgroupNontrivialByCard {G : Type*} [Group G] (H : Subgroup G)
    (h : Nat.card H ≠ 1) : H ≠ ⊥ := by
  rintro rfl
  exact h Subgroup.card_bot

private theorem sgExQuotientCard {G : Type*} [Group G] (H : Subgroup G)
    (k : ℕ) (size : Nat.card H * k = Nat.card G) (nonzero : 0 < Nat.card H) :
    Nat.card (G ⧸ H) = k := by
  apply Nat.eq_of_mul_eq_mul_left nonzero
  exact H.card_mul_index.trans size.symm

private noncomputable def sgExPrimeCyclicEquiv {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (card : Nat.card G = p) : G ≃* Multiplicative (ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsCyclic G := isCyclic_of_prime_card card
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : IsCyclic (Multiplicative (ZMod p)) := isCyclic_multiplicative_iff.mpr inferInstance
  exact mulEquivOfCyclicCardEq (card.trans (Nat.card_zmod p).symm)

-- Exercise 01(a,b,e): dropping nontriviality admits precisely the trivial group among these cases.
theorem simpleGroupsEx01TrivialAndPrime :
    (¬ IsSimpleGroup (Multiplicative (ZMod 1))) ∧
    (∀ H : Subgroup (Multiplicative (ZMod 1)), H = ⊥ ∧ H = ⊤) ∧
    ∀ (G : Type*) [Group G] (p : ℕ), p.Prime → Nat.card G = p →
      IsSimpleGroup G ∧ ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤ := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨x,y,hne⟩ := h.toNontrivial.exists_pair_ne
    exact hne (Subsingleton.elim _ _)
  · intro H
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro G _ p hp h
    exact ⟨sgExSimplePrime hp h, sgExPrimeSubgroups hp h⟩

private abbrev sgExS (n : ℕ) := Equiv.Perm (Fin n)
private abbrev sgExA (n : ℕ) := alternatingGroup (Fin n)

private theorem sgExSCard (n : ℕ) : Nat.card (sgExS n) = n.factorial := by
  rw [Nat.card_perm, Nat.card_fin]

private theorem sgExACard (n : ℕ) (hn : 2 ≤ n) : Nat.card (sgExA n) = n.factorial / 2 := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [nat_card_alternatingGroup, Nat.card_fin]

private theorem sgExA3Size : Nat.card (sgExA 3) = 3 :=
  (sgExACard 3 (by decide)).trans (by decide)

private theorem sgExA3Index : (sgExA 3).index = 2 := by
  have count := (sgExA 3).card_mul_index
  rw [sgExA3Size, sgExSCard] at count
  change 3 * (sgExA 3).index = 6 at count
  omega

private theorem sgExA3NormalByIndex : (sgExA 3).Normal :=
  Subgroup.normal_of_index_eq_two sgExA3Index

theorem simpleGroupsEx01SymmetricThree :
    (sgExA 3).index = 2 ∧ (sgExA 3).Normal ∧ ¬ IsSimpleGroup (sgExS 3) := by
  let : (sgExA 3).Normal := sgExA3NormalByIndex
  exact ⟨sgExA3Index, sgExA3NormalByIndex, sgExProperNormalNotSimple _
    (sgExSubgroupNontrivialByCard _ (by rw [sgExA3Size]; decide))
    (sgExSubgroupProperByCard _ (by rw [sgExA3Size, sgExSCard]; decide))⟩

theorem simpleGroupsEx01Integers :
    (2 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) ∧
      (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) ∧ ¬ IsSimpleAddGroup ℤ := by
  let H := AddSubgroup.zmultiples (2 : ℤ)
  have h2 : (2 : ℤ) ∈ H := AddSubgroup.mem_zmultiples _
  have h1 : (1 : ℤ) ∉ H := by
    rintro ⟨k,hk⟩
    change k*2 = 1 at hk
    omega
  refine ⟨h2,h1,?_⟩
  intro h
  rcases h.eq_bot_or_eq_top_of_normal H (inferInstance : H.Normal) with bot | top
  · have hm := bot ▸ h2
    exact (by decide : (2 : ℤ) ≠ 0) (AddSubgroup.mem_bot.mp hm)
  · exact h1 (top ▸ AddSubgroup.mem_top 1)

open scoped IsMulCommutative in
-- Exercise 03: a nontrivial center must be the whole simple group.
theorem simpleGroupsEx03CentralSimplePrime {G : Type*} [Group G] [IsSimpleGroup G]
    (h : Subgroup.center G ≠ ⊥) : IsCyclic G ∧ (Nat.card G).Prime := by
  have whole : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left h
  have : IsMulCommutative G := ⟨⟨fun a b =>
    Subgroup.mem_center_iff.mp (whole ▸ Subgroup.mem_top b) a⟩⟩
  have hp := Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup G)
  let : Fact (Nat.Prime (Nat.card G)) := ⟨hp⟩
  exact ⟨isCyclic_of_prime_card rfl,hp⟩

theorem simpleGroupsEx03PrimePowerNotSimple {G : Type*} [Group G] (p k : ℕ)
    (hp : p.Prime) (hk : 2 ≤ k) (h : Nat.card G = p^k) : ¬ IsSimpleGroup G := by
  intro simple
  let : IsSimpleGroup G := simple
  let : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero _ hp.ne_zero)
  let : Fact p.Prime := ⟨hp⟩
  have pgroup : IsPGroup p G := IsPGroup.of_card h
  have nontrivialCentre : Subgroup.center G ≠ ⊥ := (IsPGroup.bot_lt_center pgroup).ne'
  have prime := (simpleGroupsEx03CentralSimplePrime nontrivialCentre).2
  rw [h] at prime
  exact (Nat.Prime.not_prime_pow hk) prime

private theorem sgExSimpleMap {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (f : G →* H) : Function.Injective f ∨ f = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with bot | top
  · exact Or.inl ((MonoidHom.ker_eq_bot_iff f).mp bot)
  · exact Or.inr (MonoidHom.ker_eq_top_iff.mp top)

private theorem sgExA5Simple : IsSimpleGroup (sgExA 5) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])

-- Exercise 05(a): an injective homomorphism has a range whose order divides 24.
theorem simpleGroupsEx05OnlyTrivialToS4 (f : sgExA 5 →* sgExS 4) : f = 1 := by
  let : IsSimpleGroup (sgExA 5) := sgExA5Simple
  rcases sgExSimpleMap f with inj | trivial
  · have size : Nat.card f.range = 60 := by
      exact (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans
        ((sgExACard 5 (by decide)).trans (by decide))
    have div := f.range.card_subgroup_dvd_card
    rw [size, sgExSCard] at div
    exact False.elim ((by decide : ¬ (60 : ℕ) ∣ (4 : ℕ).factorial) div)
  · exact trivial

theorem simpleGroupsEx05HomCountToS4 : Nat.card (sgExA 5 →* sgExS 4) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun f g => (simpleGroupsEx05OnlyTrivialToS4 f).trans (simpleGroupsEx05OnlyTrivialToS4 g).symm⟩,⟨1⟩⟩

-- Exercise 05(b): the sign of a nontrivial image must be trivial for size reasons.
theorem simpleGroupsEx05ImagesInS5 (f : sgExA 5 →* sgExS 5) :
    f.range = ⊥ ∨ f.range = sgExA 5 := by
  let : IsSimpleGroup (sgExA 5) := sgExA5Simple
  have hA : Nat.card (sgExA 5) = 60 := (sgExACard 5 (by decide)).trans (by decide)
  rcases sgExSimpleMap f with inj | trivial
  · right
    let s := Equiv.Perm.sign.comp f
    have triv : s = 1 := by
      rcases sgExSimpleMap s with si | st
      · have too := Nat.card_le_card_of_injective s si
        rw [hA, Nat.card_eq_fintype_card, Fintype.card_units_int] at too
        omega
      · exact st
    have incl : f.range ≤ sgExA 5 := by
      rintro _ ⟨x,rfl⟩
      apply Equiv.Perm.mem_alternatingGroup.mpr
      exact DFunLike.congr_fun triv x
    have size := Nat.card_congr (MonoidHom.ofInjective inj).toEquiv
    exact Subgroup.eq_of_le_of_card_ge incl size.le
  · left
    rw [trivial, MonoidHom.range_one]

theorem simpleGroupsEx05BothImagesOccur :
    ∃ (f g : sgExA 5 →* sgExS 5), f.range = ⊥ ∧ g.range = sgExA 5 :=
  ⟨1,(sgExA 5).subtype,MonoidHom.range_one,Subgroup.range_subtype _⟩

-- Exercise 07: take one positive exponent in the quotient and a second in the subgroup.
theorem simpleGroupsEx07TorsionExtension {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (torsionK : ∀ x : K, IsOfFinOrder x) (torsionQ : ∀ x : G ⧸ K, IsOfFinOrder x)
    (g : G) : IsOfFinOrder g := by
  let π := QuotientGroup.mk' K
  obtain ⟨m,hm,hq⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsionQ (π g))
  have sub : g ^ m ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (g^m) = 1
    rw [map_pow]
    exact hq
  obtain ⟨k,hk,hs⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsionK ⟨g^m,sub⟩)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m*k,Nat.mul_pos hm hk,?_⟩
  rw [pow_mul]
  exact congrArg Subtype.val hs

private abbrev sgExC (n : ℕ) := Multiplicative (ZMod n)

theorem simpleGroupsEx07TorsionNeedNotBeFinite :
    Infinite (ℕ → sgExC 2) ∧ ∀ x : ℕ → sgExC 2, IsOfFinOrder x := by
  refine ⟨inferInstance,?_⟩
  intro x
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨2,by decide,?_⟩
  funext n
  exact (by decide : ∀ a : sgExC 2, a^2=1) (x n)

theorem simpleGroupsEx07QuotientOrderNeedNotBoundKernel :
    ∃ x : sgExC 3, orderOf ((QuotientGroup.mk' (⊤ : Subgroup (sgExC 3))) x) = 1 ∧
      orderOf (⟨x,Subgroup.mem_top x⟩ : (⊤ : Subgroup (sgExC 3))) = 3 := by
  let x : sgExC 3 := Multiplicative.ofAdd 1
  refine ⟨x,?_ ,?_⟩
  · have h : ((QuotientGroup.mk' (⊤ : Subgroup (sgExC 3))) x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top x)
    rw [h,orderOf_one]
  · apply orderOf_eq_prime (p := 3)
    · apply Subtype.ext
      exact (by decide : x^3 = 1)
    · intro he
      exact (by decide : x ≠ 1) (congrArg Subtype.val he)

private def sgExDivisible (A : Type*) [AddCommGroup A] : Prop :=
  ∀ (x : A) (n : ℕ), 0 < n → ∃ y : A, x = n • y

-- Exercise 08 missing step: a preimage x = n • y gives the required coset n • (y + M).
theorem simpleGroupsEx08QuotientDivisible {A : Type*} [AddCommGroup A] (M : AddSubgroup A)
    (divisible : sgExDivisible A) : sgExDivisible (A ⧸ M) := by
  intro q n hn
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y,hy⟩ := divisible x n hn
  use QuotientAddGroup.mk y
  change (QuotientAddGroup.mk' M) x = n • (QuotientAddGroup.mk' M) y
  rw [hy, map_nsmul]

theorem simpleGroupsEx08DivisibleHasNoSimpleQuotient {A : Type*} [AddCommGroup A]
    (divisible : sgExDivisible A) (M : AddSubgroup A) : ¬ IsSimpleAddGroup (A ⧸ M) := by
  intro simple
  have prime := AddCommGroup.is_simple_iff_prime_card.mp simple
  have zero (z : A ⧸ M) : z = 0 := by
    obtain ⟨y,hy⟩ := simpleGroupsEx08QuotientDivisible M divisible z _ prime.pos
    exact hy.trans (card_nsmul_eq_zero' (x := y))
  obtain ⟨u,v,ne⟩ := simple.toNontrivial.exists_pair_ne
  exact ne ((zero u).trans (zero v).symm)


private def sgExGen (n : ℕ) : sgExC n := Multiplicative.ofAdd 1
private abbrev sgExC4Middle := Subgroup.zpowers (sgExGen 4 ^ 2)
private theorem sgExC4MiddleCard : Nat.card sgExC4Middle = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by decide : (sgExGen 4 ^ 2)^2=1) (by decide)
private theorem sgExC4QuotientCard : Nat.card (sgExC 4 ⧸ sgExC4Middle) = 2 := by
  apply sgExQuotientCard sgExC4Middle
  · rw [sgExC4MiddleCard]
    exact (Nat.card_zmod 4).symm
  · rw [sgExC4MiddleCard]; decide

-- Exercise 04(a), the order-four witness and the exclusion of orders one, two, three.
theorem simpleGroupsEx04CyclicFourWitness :
    Nat.card sgExC4Middle = 2 ∧ Nat.card (sgExC 4 ⧸ sgExC4Middle) = 2 ∧
      IsSimpleGroup sgExC4Middle ∧ IsSimpleGroup (sgExC 4 ⧸ sgExC4Middle) ∧ ¬ IsSimpleGroup (sgExC 4) := by
  exact ⟨sgExC4MiddleCard,sgExC4QuotientCard,sgExSimplePrime (by decide) sgExC4MiddleCard,
    sgExSimplePrime (by decide) sgExC4QuotientCard,sgExProperNormalNotSimple sgExC4Middle
      (sgExSubgroupNontrivialByCard _ (by rw [sgExC4MiddleCard]; decide))
      (sgExSubgroupProperByCard _ (by rw [sgExC4MiddleCard]; change 2 ≠ Nat.card (ZMod 4); rw [Nat.card_zmod]; decide))⟩

theorem simpleGroupsEx04NoSmallerSimpleEnds {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G < 4) (K : Subgroup G) [K.Normal] (hk : IsSimpleGroup K) :
    IsSimpleGroup G := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have sizes : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  rcases sizes with h1 | h2 | h3
  · have hs : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨x,y,hne⟩ := hk.toNontrivial.exists_pair_ne
    exact False.elim (hne (Subtype.ext (hs.elim _ _)))
  · exact sgExSimplePrime (by decide) h2
  · exact sgExSimplePrime (by decide) h3

private abbrev sgExV4 := sgExC 2 × sgExC 2
private def sgExV4a : sgExV4 := (sgExGen 2,1)
private def sgExV4b : sgExV4 := (1,sgExGen 2)

private theorem sgExV4Card : Nat.card sgExV4 = 4 := by
  rw [Nat.card_prod]
  exact congrArg₂ Nat.mul (Nat.card_zmod 2) (Nat.card_zmod 2)

private theorem sgExV4QuotientByTwoSize (K : Subgroup sgExV4) (hk : Nat.card K = 2) :
    Nat.card (sgExV4 ⧸ K) = 2 := by
  apply sgExQuotientCard K
  · rw [hk,sgExV4Card]
  · rw [hk]; decide

theorem simpleGroupsEx04KleinWitness (K : Subgroup sgExV4) (hk : Nat.card K = 2) :
    IsSimpleGroup K ∧ IsSimpleGroup (sgExV4 ⧸ K) ∧ ¬ IsSimpleGroup sgExV4 := by
  exact ⟨sgExSimplePrime (by decide) hk,sgExSimplePrime (by decide) (sgExV4QuotientByTwoSize K hk),
    sgExProperNormalNotSimple K (sgExSubgroupNontrivialByCard _ (by rw [hk]; decide))
      (sgExSubgroupProperByCard _ (by rw [hk,sgExV4Card]; decide))⟩

private theorem sgExS3QuotientA3Card : Nat.card (sgExS 3 ⧸ sgExA 3) = 2 := sgExA3Index

theorem simpleGroupsEx04SymmetricThreeWitness :
    Nat.card (sgExS 3) = 6 ∧ IsSimpleGroup (sgExA 3) ∧
      IsSimpleGroup (sgExS 3 ⧸ sgExA 3) ∧ ¬ IsSimpleGroup (sgExS 3) ∧
      ∃ x y : sgExS 3, x*y ≠ y*x := by
  exact ⟨(sgExSCard 3).trans (by decide),sgExSimplePrime (by decide) sgExA3Size,
    sgExSimplePrime (by decide) sgExS3QuotientA3Card,simpleGroupsEx01SymmetricThree.2.2,
    ⟨Equiv.swap 0 1,Equiv.swap 0 2,by decide⟩⟩

private theorem sgExCommByPrimeCard {G : Type*} [Group G] (p : ℕ) (hp : p.Prime)
    (hcard : Nat.card G = p) : ∀ a b : G, a*b=b*a := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic G := isCyclic_of_prime_card hcard
  exact IsCyclic.isMulCommutative.is_comm.comm

-- Exercise 04(b): every smaller group is trivial, cyclic of prime order, or of order 2².
theorem simpleGroupsEx04SmallerGroupsCommute {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G < 6) : ∀ a b : G, a*b=b*a := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have sizes : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
      Nat.card G = 4 ∨ Nat.card G = 5 := by omega
  rcases sizes with h1 | h2 | h3 | h4 | h5
  · intro a b
    exact (Nat.card_eq_one_iff_unique.mp h1).1.elim _ _
  · exact sgExCommByPrimeCard 2 (by decide) h2
  · exact sgExCommByPrimeCard 3 (by decide) h3
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4).is_comm.comm
  · exact sgExCommByPrimeCard 5 (by decide) h5

-- Exercise 06(a): the Klein group has no element of order four.
theorem simpleGroupsEx06KleinExtensionNotCyclic :
    IsCyclic (Subgroup.zpowers sgExV4a) ∧ IsCyclic (sgExV4 ⧸ Subgroup.zpowers sgExV4a) ∧
      ¬ IsCyclic sgExV4 := by
  have hc : Nat.card (Subgroup.zpowers sgExV4a) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide : sgExV4a^2=1) (by decide)
  refine ⟨inferInstance,isCyclic_of_prime_card (p := 2) (sgExV4QuotientByTwoSize _ hc),?_⟩
  intro cyclic
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyclic
  have sq : x^2=1 := (by decide : ∀ x : sgExV4, x^2=1) x
  have div := orderOf_dvd_of_pow_eq_one sq
  rw [hx,sgExV4Card] at div
  exact (by decide : ¬ (4 : ℕ) ∣ 2) div

-- Exercise 06(b): add lifts of the quotient generators to the subgroup generators.
theorem simpleGroupsEx06FiniteGeneratorsByLifts {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] (hk : Group.FG K) (hq : Group.FG (G ⧸ K)) :
    Group.FG G := by
  obtain ⟨S,hs,hS⟩ := Group.fg_iff.mp hk
  obtain ⟨T,ht,hT⟩ := Group.fg_iff.mp hq
  let μ := QuotientGroup.mk' K
  let lift := Function.surjInv (QuotientGroup.mk'_surjective K)
  have liftEval : Function.RightInverse lift μ := Function.rightInverse_surjInv _
  let U := K.subtype '' S ∪ lift '' T
  let B := Subgroup.closure U
  have includesK : K ≤ B := by
    have includesGenerators : (Subgroup.closure S).map K.subtype ≤ B := by
      rw [MonoidHom.map_closure,Subgroup.closure_le]
      exact fun _ hx => Subgroup.subset_closure (Set.mem_union_left _ hx)
    intro x hx
    apply includesGenerators
    exact ⟨⟨x,hx⟩,hs ▸ Subgroup.mem_top _,rfl⟩
  have covers : Subgroup.closure T ≤ B.map μ := by
    rw [Subgroup.closure_le]
    intro x hx
    exact ⟨lift x,Subgroup.subset_closure (Set.mem_union_right _ ⟨x,hx,rfl⟩),liftEval x⟩
  refine Group.fg_iff.mpr ⟨U,top_unique ?_,(hS.image _).union (hT.image _)⟩
  intro g _
  have memQ : μ g ∈ B.map μ := covers (ht ▸ Subgroup.mem_top _)
  obtain ⟨w,hw,himage⟩ := memQ
  have memK : w⁻¹*g ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change μ (w⁻¹*g) = 1
    rw [map_mul, map_inv, himage, inv_mul_cancel]
  have result := B.mul_mem hw (includesK memK)
  simpa only [mul_inv_cancel_left] using result

private theorem sgExSquareOneOfCardTwo {G : Type*} [Group G] (h : Nat.card G = 2) :
    ∀ x : G, x^2=1 := by
  intro x
  exact h ▸ (pow_card_eq_one' (x := x))

theorem simpleGroupsEx06SquareOneExtensionFails :
    (∀ x : sgExC4Middle, x^2=1) ∧ (∀ x : sgExC 4 ⧸ sgExC4Middle, x^2=1) ∧
      sgExGen 4^2 ≠ 1 :=
  ⟨sgExSquareOneOfCardTwo sgExC4MiddleCard,sgExSquareOneOfCardTwo sgExC4QuotientCard,by decide⟩

private abbrev sgExC6Third := Subgroup.zpowers (sgExGen 6^2)

theorem simpleGroupsEx06PrimePowerUnionFails :
    Nat.card sgExC6Third = 3 ∧ Nat.card (sgExC 6 ⧸ sgExC6Third) = 2 ∧
      ¬ (∃ k : ℕ, Nat.card (sgExC 6) = 2^k) ∧ ¬ (∃ k : ℕ, Nat.card (sgExC 6) = 3^k) := by
  have k3 : Nat.card sgExC6Third = 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide : (sgExGen 6 ^ 2)^3=1) (by decide)
  have card : Nat.card (sgExC 6) = 6 := Nat.card_zmod 6
  refine ⟨k3,sgExQuotientCard _ _ (by rw [k3,card]) (by rw [k3]; decide),?_,?_⟩
  · rintro ⟨k,h⟩
    rw [card] at h
    have div : 3 ∣ 2^k := h ▸ (by decide : (3:ℕ) ∣ 6)
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) div)
  · rintro ⟨k,h⟩
    rw [card] at h
    have div : 2 ∣ 3^k := h ▸ (by decide : (2:ℕ) ∣ 6)
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) div)

theorem simpleGroupsEx06OddOrderExtension {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (hk : Odd (Nat.card K)) (hq : Odd (Nat.card (G ⧸ K))) : Finite G ∧ Odd (Nat.card G) := by
  have h := hk.mul hq
  rw [show Nat.card (G ⧸ K) = K.index by rfl, K.card_mul_index] at h
  exact ⟨Nat.finite_of_card_ne_zero h.pos.ne',h⟩


private theorem sgExSimpleBridge {G : Type*} [Group G] : IsSimpleGroup G ↔ SimpleByNormals G := by
  constructor
  · intro h
    exact ⟨h.toNontrivial, fun H normal => h.eq_bot_or_eq_top_of_normal H⟩
  · rintro ⟨h,n⟩
    exact { toNontrivial := h, eq_bot_or_eq_top_of_normal := fun H normal => n H normal }

private theorem sgExMaximalByPrimeIndex {G : Type*} [Group G] (M : Subgroup G) [M.Normal]
    (hp : M.index.Prime) : MaximalNormal M :=
  (maximalNormalIffSimpleQuotient M).mpr
    (sgExSimpleBridge.mp (sgExSimplePrime hp (show Nat.card (G ⧸ M) = M.index by rfl)))

private theorem sgExIndexDividesOrder {G : Type*} [Group G] (H : Subgroup G) :
    H.index ∣ Nat.card G :=
  ⟨Nat.card H,H.index_mul_card.symm⟩

private abbrev sgExC36Two := Subgroup.zpowers (sgExGen 36^2)
private abbrev sgExC36Three := Subgroup.zpowers (sgExGen 36^3)

private theorem sgExC36Orders :
    Nat.card sgExC36Two = 18 ∧ Nat.card sgExC36Three = 12 := by
  have genOrder : orderOf (sgExGen 36) = 36 := ZMod.addOrderOf_one 36
  rw [Nat.card_zpowers,Nat.card_zpowers,orderOf_pow,orderOf_pow,genOrder]
  decide

private theorem sgExC36CosetCounts :
    sgExC36Two.index = 2 ∧ sgExC36Three.index = 3 := by
  have two := sgExC36Two.card_mul_index
  have three := sgExC36Three.card_mul_index
  rw [sgExC36Orders.1,(show Nat.card (sgExC 36) = 36 by exact Nat.card_zmod 36)] at two
  rw [sgExC36Orders.2,(show Nat.card (sgExC 36) = 36 by exact Nat.card_zmod 36)] at three
  omega

-- Exercise 02(a): simple abelian quotients give prime index, hence index two or three.
theorem simpleGroupsEx02Cyclic36Maximal (M : Subgroup (sgExC 36)) :
    MaximalNormal M ↔ M = sgExC36Two ∨ M = sgExC36Three := by
  constructor
  · intro h
    have q := sgExSimpleBridge.mpr ((maximalNormalIffSimpleQuotient M).mp h)
    have p : M.index.Prime := CommGroup.is_simple_iff_prime_card.mp q
    have hd := sgExIndexDividesOrder M
    have card : Nat.card (sgExC 36) = 36 := Nat.card_zmod 36
    rw [card] at hd
    have bound := Nat.le_of_dvd (by decide : 0 < 36) hd
    have values : M.index = 2 ∨ M.index = 3 :=
      (by decide : ∀ p : Fin 37, p.val.Prime → p.val ∣ 36 → p.val = 2 ∨ p.val = 3)
        ⟨M.index,by omega⟩ p hd
    have count := M.card_mul_index
    rw [card] at count
    rcases values with h2 | h3
    · left
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      rw [sgExC36Orders.1]
      rw [h2] at count
      omega
    · right
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      rw [sgExC36Orders.2]
      rw [h3] at count
      omega
  · rintro (rfl | rfl)
    · apply sgExMaximalByPrimeIndex
      rw [sgExC36CosetCounts.1]
      decide
    · apply sgExMaximalByPrimeIndex
      rw [sgExC36CosetCounts.2]
      decide

noncomputable def simpleGroupsEx02Cyclic36QuotientTwo : sgExC 36 ⧸ sgExC36Two ≃* sgExC 2 :=
  sgExPrimeCyclicEquiv (by decide) sgExC36CosetCounts.1

noncomputable def simpleGroupsEx02Cyclic36QuotientThree : sgExC 36 ⧸ sgExC36Three ≃* sgExC 3 :=
  sgExPrimeCyclicEquiv (by decide) sgExC36CosetCounts.2

-- Exercise 08 adds the maximal-normal interpretation to the divisibility contradiction.
theorem simpleGroupsEx08NoMaximalNormalDivisible {A : Type*} [AddCommGroup A]
    (divisible : sgExDivisible A) (M : AddSubgroup A) : ¬ MaximalNormal M.toSubgroup := by
  intro max
  have simple := (maximalNormalIffSimpleQuotient M.toSubgroup).mp max
  have addSimple : IsSimpleAddGroup (A ⧸ M) := by
    refine { toNontrivial := simple.1, eq_bot_or_eq_top_of_normal := ?_ }
    intro H _
    rcases simple.2 H.toSubgroup (inferInstance : H.toSubgroup.Normal) with bot | top
    · left
      exact congrArg Subgroup.toAddSubgroup bot
    · right
      exact congrArg Subgroup.toAddSubgroup top
  exact simpleGroupsEx08DivisibleHasNoSimpleQuotient divisible M addSimple


private abbrev sgExA4 := sgExA 4
private abbrev sgExA4V := alternatingGroup.kleinFour (Fin 4)

private theorem sgExA4Card : Nat.card sgExA4 = 12 :=
  (sgExACard 4 (by decide)).trans (by decide)

private theorem sgExA4VCard : Nat.card sgExA4V = 4 :=
  alternatingGroup.kleinFour_card_of_card_eq_four (Nat.card_fin 4)

private instance sgExA4VNormal : sgExA4V.Normal :=
  alternatingGroup.normal_kleinFour (Nat.card_fin 4)

private def sgExA4RootTable : Finset sgExA4 := Finset.univ.filter (fun x => x^2=1)
private def sgExA4ConjTable (x : sgExA4) : Finset sgExA4 :=
  insert 1 ((Finset.univ.image (fun g : sgExA4 => g*x*g⁻¹)) ∪
    (Finset.univ.image (fun g : sgExA4 => g*x⁻¹*g⁻¹)))

private theorem sgExA4RootMembership (x : sgExA4) : x ∈ sgExA4V ↔ x^2=1 := by
  change x ∈ (sgExA4V : Set sgExA4) ↔ _
  rw [alternatingGroup.coe_kleinFour_of_card_eq_four (Nat.card_fin 4)]
  change x = 1 ∨ (x.val : Equiv.Perm (Fin 4)).cycleType = {2,2} ↔ x^2=1
  decide +revert

private theorem sgExA4ConjTableIncluded (H : Subgroup sgExA4) [H.Normal] {x : sgExA4}
    (hx : x ∈ H) : (sgExA4ConjTable x : Set sgExA4) ⊆ H := by
  intro y hy
  simp only [Finset.mem_coe,sgExA4ConjTable,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and] at hy
  rcases hy with rfl | ⟨g,rfl⟩ | ⟨g,rfl⟩
  · exact H.one_mem
  · exact Subgroup.Normal.conj_mem _ hx _
  · exact Subgroup.Normal.conj_mem _ (H.inv_mem hx) _

-- The two conjugacy classes of 3-cycles, and the conjugacy class of double transpositions.
private theorem sgExA4ConjTables (x : sgExA4) :
    (x^2 ≠ 1 → (sgExA4ConjTable x).card = 9) ∧
    (x^2 = 1 → x ≠ 1 → sgExA4RootTable ⊆ sgExA4ConjTable x) := by decide +revert

theorem simpleGroupsEx02Alternating4NormalList (H : Subgroup sgExA4) [H.Normal] :
    H = ⊥ ∨ H = sgExA4V ∨ H = ⊤ := by
  by_cases hc : ∃ x ∈ H, x^2 ≠ 1
  · obtain ⟨x,hx,hxs⟩ := hc
    let T := sgExA4ConjTable x
    have le : T.card ≤ Nat.card H := by
      have inc := sgExA4ConjTableIncluded H hx
      rw [← Fintype.card_coe T, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective (fun t : T => ⟨t.val,inc t.property⟩)
        (fun a b he => Subtype.ext (congrArg (fun z : H => z.val) he))
    have tc : T.card = 9 := (sgExA4ConjTables x).1 hxs
    rw [tc] at le
    have dvd := H.card_subgroup_dvd_card
    rw [sgExA4Card] at dvd
    have upper := Nat.le_of_dvd (by decide : 0 < 12) dvd
    have full : Nat.card H = 12 := by
      generalize Nat.card H = n at *
      interval_cases n <;> first | decide | norm_num at dvd
    exact Or.inr (Or.inr (H.eq_top_of_card_eq (full.trans sgExA4Card.symm)))
  · have le : H ≤ sgExA4V := by
      intro x hx
      exact (sgExA4RootMembership x).mpr (by_contra fun neq => hc ⟨x,hx,neq⟩)
    by_cases bot : H = ⊥
    · exact Or.inl bot
    · obtain ⟨x,ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp bot
      have nonid : x.val ≠ 1 := fun same => ne (Subtype.ext same)
      have hs := (sgExA4RootMembership x.val).mp (le x.property)
      have inc : sgExA4V ≤ H := by
        intro y hy
        have hroot : y ∈ sgExA4RootTable := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(sgExA4RootMembership y).mp hy⟩
        have htable := ((sgExA4ConjTables x.val).2 hs nonid) hroot
        exact sgExA4ConjTableIncluded H x.property htable
      exact Or.inr (Or.inl (le_antisymm le inc))

private theorem sgExA4VIndex : sgExA4V.index = 3 :=
  sgExQuotientCard _ _ (by rw [sgExA4VCard,sgExA4Card]) (by rw [sgExA4VCard]; decide)

theorem simpleGroupsEx02Alternating4Maximal (H : Subgroup sgExA4) :
    MaximalNormal H ↔ H = sgExA4V := by
  have neqTop : sgExA4V ≠ ⊤ :=
    sgExSubgroupProperByCard _ (by rw [sgExA4VCard,sgExA4Card]; decide)
  have neqBot : sgExA4V ≠ ⊥ :=
    sgExSubgroupNontrivialByCard _ (by rw [sgExA4VCard]; decide)
  constructor
  · intro hm
    let : H.Normal := hm.1
    rcases simpleGroupsEx02Alternating4NormalList H with bot | v | top
    · exact False.elim ((hm.2.2 sgExA4V sgExA4VNormal (bot ▸ bot_le)).elim
        (fun he => neqBot (he.trans bot)) neqTop)
    · exact v
    · exact False.elim (hm.2.1 top)
  · rintro rfl
    apply sgExMaximalByPrimeIndex
    rw [sgExA4VIndex]
    decide

noncomputable def simpleGroupsEx02Alternating4Quotient :
    sgExA4 ⧸ sgExA4V ≃* sgExC 3 := by
  exact sgExPrimeCyclicEquiv (by decide) sgExA4VIndex


section DihedralSixExercises

open DihedralGroup

private abbrev sgExD6 := DihedralGroup 6
private abbrev sgExR (i : ZMod 6) : sgExD6 := r i
private abbrev sgExF (i : ZMod 6) : sgExD6 := sr i

private def sgExD6TwoTable : Finset sgExD6 := {1,sgExR 3}
private def sgExD6ThreeTable : Finset sgExD6 := {1,sgExR 2,sgExR 4}
private def sgExD6RotTable : Finset sgExD6 := {1,sgExR 1,sgExR 2,sgExR 3,sgExR 4,sgExR 5}
private def sgExD6EvenTable : Finset sgExD6 := sgExD6ThreeTable ∪ {sgExF 0,sgExF 2,sgExF 4}
private def sgExD6OddTable : Finset sgExD6 := sgExD6ThreeTable ∪ {sgExF 1,sgExF 3,sgExF 5}

private def sgExD6TableGroup (S : Finset sgExD6) (one : 1 ∈ S)
    (div : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ S) : Subgroup sgExD6 :=
  Subgroup.ofDiv S ⟨1,one⟩ (fun a ha b hb => show a*b⁻¹ ∈ S from div a ha b hb)

private theorem sgExD6TableNormal (S : Finset sgExD6) (one : 1 ∈ S)
    (div : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ S)
    (conj : ∀ g a : sgExD6, a ∈ S → g*a*g⁻¹ ∈ S) : (sgExD6TableGroup S one div).Normal :=
  ⟨fun a ha g => conj g a ha⟩

private abbrev sgExD6Two := sgExD6TableGroup sgExD6TwoTable (by decide) (by decide)
private abbrev sgExD6Three := sgExD6TableGroup sgExD6ThreeTable (by decide) (by decide)
private abbrev sgExD6Rot := sgExD6TableGroup sgExD6RotTable (by decide) (by decide)
private abbrev sgExD6Even := sgExD6TableGroup sgExD6EvenTable (by decide) (by decide)
private abbrev sgExD6Odd := sgExD6TableGroup sgExD6OddTable (by decide) (by decide)

private instance sgExD6TwoNormal : sgExD6Two.Normal := sgExD6TableNormal _ _ _ (by decide)
private instance sgExD6ThreeNormal : sgExD6Three.Normal := sgExD6TableNormal _ _ _ (by decide)
private instance sgExD6RotNormal : sgExD6Rot.Normal := sgExD6TableNormal _ _ _ (by decide)
private instance sgExD6EvenNormal : sgExD6Even.Normal := sgExD6TableNormal _ _ _ (by decide)
private instance sgExD6OddNormal : sgExD6Odd.Normal := sgExD6TableNormal _ _ _ (by decide)

private theorem sgExD6TableSize (S : Finset sgExD6) (one : 1 ∈ S)
    (div : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ S) : Nat.card (sgExD6TableGroup S one div) = S.card := by
  change Nat.card {x // x ∈ S} = S.card
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem sgExD6Sizes :
    Nat.card sgExD6Two = 2 ∧ Nat.card sgExD6Three = 3 ∧ Nat.card sgExD6Rot = 6 ∧
      Nat.card sgExD6Even = 6 ∧ Nat.card sgExD6Odd = 6 :=
  ⟨(sgExD6TableSize _ _ _).trans (by decide),(sgExD6TableSize _ _ _).trans (by decide),
   (sgExD6TableSize _ _ _).trans (by decide),(sgExD6TableSize _ _ _).trans (by decide),
   (sgExD6TableSize _ _ _).trans (by decide)⟩

private theorem sgExD6Card : Nat.card sgExD6 = 12 :=
  DihedralGroup.nat_card.trans (by decide)

private theorem sgExD6TablePowers (S : Finset sgExD6)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ S)
    (a : sgExD6) (ha : a ∈ S) (cover : ∀ x ∈ S, ∃ k : ℕ, a^k=x) :
    Subgroup.zpowers a = sgExD6TableGroup S one div := by
  apply le_antisymm (Subgroup.zpowers_le.mpr ha)
  intro x hx
  obtain ⟨k,rfl⟩ := cover x hx
  exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _

private theorem sgExD6PowerTables :
    Subgroup.zpowers (sgExR 3) = sgExD6Two ∧
      Subgroup.zpowers (sgExR 2) = sgExD6Three ∧
      Subgroup.zpowers (sgExR 1) = sgExD6Rot := by
  refine ⟨?_,?_,?_⟩
  · apply sgExD6TablePowers _ _ _ _ (by decide)
    intro x hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x ∈ sgExD6TwoTable, ∃ k : Fin 2, (sgExR 3)^k.val=x) x hx
    exact ⟨k.val,hk⟩
  · apply sgExD6TablePowers _ _ _ _ (by decide)
    intro x hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x ∈ sgExD6ThreeTable, ∃ k : Fin 3, (sgExR 2)^k.val=x) x hx
    exact ⟨k.val,hk⟩
  · apply sgExD6TablePowers _ _ _ _ (by decide)
    intro x hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x ∈ sgExD6RotTable, ∃ k : Fin 6, (sgExR 1)^k.val=x) x hx
    exact ⟨k.val,hk⟩

private theorem sgExD6AllRotations (H : Subgroup sgExD6) (hr : sgExR 1 ∈ H) (i : ZMod 6) :
    sgExR i ∈ H := by
  have he : (sgExR 1)^i.val = sgExR i := by
    rw [DihedralGroup.r_one_pow,ZMod.natCast_zmod_val]
  exact he ▸ H.pow_mem hr _

private theorem sgExD6WithNoReflections (H : Subgroup sgExD6)
    (hf : ∀ j : ZMod 6, sgExF j ∉ H) :
    H = ⊥ ∨ H = sgExD6Two ∨ H = sgExD6Three ∨ H = sgExD6Rot := by
  by_cases r1 : sgExR 1 ∈ H
  · refine Or.inr (Or.inr (Or.inr (le_antisymm ?_ ?_)))
    · intro x hx
      cases x with
      | r j => exact (by decide : ∀ j : ZMod 6, sgExR j ∈ sgExD6RotTable) j
      | sr j => exact False.elim (hf j hx)
    · rw [← sgExD6PowerTables.2.2,Subgroup.zpowers_le]
      exact r1
  · by_cases r2 : sgExR 2 ∈ H
    · refine Or.inr (Or.inr (Or.inl (le_antisymm ?_ ?_)))
      · intro x hx
        cases x with
        | sr j => exact False.elim (hf j hx)
        | r j =>
          have cases := (by decide : ∀ j : ZMod 6, sgExR j ∈ sgExD6ThreeTable ∨
            sgExR j = sgExR 1 ∨ (sgExR j)⁻¹=sgExR 1 ∨ sgExR j*(sgExR 2)⁻¹=sgExR 1) j
          rcases cases with h | he | he | he
          · exact h
          · exact False.elim (r1 (he ▸ hx))
          · exact False.elim (r1 (he ▸ H.inv_mem hx))
          · exact False.elim (r1 (he ▸ H.mul_mem hx (H.inv_mem r2)))
      · rw [← sgExD6PowerTables.2.1,Subgroup.zpowers_le]
        exact r2
    · have hsmall : H ≤ (Subgroup.zpowers (sgExR 3)) := by
        intro x hx
        rw [sgExD6PowerTables.1]
        cases x with
        | sr j => exact False.elim (hf j hx)
        | r j =>
          have cases := (by decide : ∀ j : ZMod 6, sgExR j ∈ sgExD6TwoTable ∨
            sgExR j=sgExR 1 ∨ (sgExR j)⁻¹=sgExR 1 ∨ sgExR j=sgExR 2 ∨ (sgExR j)⁻¹=sgExR 2) j
          rcases cases with h | he | he | he | he
          · exact h
          · exact False.elim (r1 (he ▸ hx))
          · exact False.elim (r1 (he ▸ H.inv_mem hx))
          · exact False.elim (r2 (he ▸ hx))
          · exact False.elim (r2 (he ▸ H.inv_mem hx))
      rw [sgExD6PowerTables.1] at hsmall
      by_cases r3 : sgExR 3 ∈ H
      · exact Or.inr (Or.inl (le_antisymm hsmall
          (sgExD6PowerTables.1 ▸ Subgroup.zpowers_le.mpr r3)))
      · left
        apply le_antisymm ?_ bot_le
        intro x hx
        have hx' : x ∈ sgExD6TwoTable := hsmall hx
        simp only [sgExD6TwoTable,Finset.mem_insert,Finset.mem_singleton] at hx'
        rcases hx' with rfl | he
        · exact Subgroup.one_mem _
        · exact False.elim (r3 (he ▸ hx))

private theorem sgExD6WithReflection (H : Subgroup sgExD6) [H.Normal]
    (i : ZMod 6) (hi : sgExF i ∈ H) :
    H = sgExD6Even ∨ H = sgExD6Odd ∨ H = ⊤ := by
  have twoMem : sgExR 2 ∈ H := by
    have hc := Subgroup.Normal.conj_mem (sgExF i) hi (sgExR 1)
    have h := H.mul_mem hc hi
    have eq : ((sgExR 1)*sgExF i*(sgExR 1)⁻¹)*sgExF i=sgExR 2 :=
      (by decide : ∀ i : ZMod 6, ((sgExR 1)*sgExF i*(sgExR 1)⁻¹)*sgExF i=sgExR 2) i
    exact eq ▸ h
  by_cases oddRot : ∃ j : ZMod 6, sgExR j ∈ H ∧ j.val%2=1
  · obtain ⟨j,hj,hpar⟩ := oddRot
    have cases := (by decide : ∀ j : ZMod 6, j.val%2=1 → sgExR j=sgExR 1 ∨
      (sgExR j)⁻¹=sgExR 1 ∨ sgExR j*(sgExR 2)⁻¹=sgExR 1) j hpar
    have oneMem : sgExR 1 ∈ H := by
      rcases cases with he | he | he
      · exact he ▸ hj
      · exact he ▸ H.inv_mem hj
      · exact he ▸ H.mul_mem hj (H.inv_mem twoMem)
    exact Or.inr (Or.inr (top_unique fun x _ => by
      cases x with
      | r l => exact sgExD6AllRotations H oneMem l
      | sr l =>
        have he : sgExF i*sgExR (l-i)=sgExF l := by simp
        change sgExF l ∈ H
        rw [← he]
        exact H.mul_mem hi (sgExD6AllRotations H oneMem _)))
  · have rot (j : ZMod 6) (hj : sgExR j ∈ H) : j.val%2=0 := by
      have n : j.val%2 ≠ 1 := fun hh => oddRot ⟨j,hj,hh⟩
      omega
    have reflect (j : ZMod 6) (hj : sgExF j ∈ H) : j.val%2=i.val%2 := by
      have eq := rot (j-i) (by simpa only [sr_mul_sr] using H.mul_mem hi hj)
      exact (by decide : ∀ i j : ZMod 6, (j-i).val%2=0 → j.val%2=i.val%2) i j eq
    have gen (T : Finset sgExD6) (x : sgExD6) (hx : x∈T)
        (describe : ∀ z ∈ T, ∃ k : Fin 3, (sgExR 2)^k.val=z ∨ (sgExR 2)^k.val*sgExF i=z) :
        x ∈ H := by
      obtain ⟨k,hk|hk⟩ := describe x hx
      · exact hk ▸ H.pow_mem twoMem _
      · exact hk ▸ H.mul_mem (H.pow_mem twoMem _) hi
    by_cases iEven : i.val%2=0
    · left
      apply le_antisymm
      · intro x hx
        change x ∈ sgExD6EvenTable
        cases x with
        | r j => exact (by decide : ∀ j : ZMod 6, j.val%2=0 → sgExR j∈sgExD6EvenTable) j (rot j hx)
        | sr j => exact (by decide : ∀ j : ZMod 6, j.val%2=0 → sgExF j∈sgExD6EvenTable) j ((reflect j hx).trans iEven)
      · intro x hx
        exact gen sgExD6EvenTable x hx
          ((by decide : ∀ i : ZMod 6, i.val%2=0 → ∀ z∈sgExD6EvenTable,
            ∃ k : Fin 3, (sgExR 2)^k.val=z ∨ (sgExR 2)^k.val*sgExF i=z) i iEven)
    · right; left
      have iOdd : i.val%2=1 := by omega
      apply le_antisymm
      · intro x hx
        change x ∈ sgExD6OddTable
        cases x with
        | r j => exact (by decide : ∀ j : ZMod 6, j.val%2=0 → sgExR j∈sgExD6OddTable) j (rot j hx)
        | sr j => exact (by decide : ∀ j : ZMod 6, j.val%2=1 → sgExF j∈sgExD6OddTable) j ((reflect j hx).trans iOdd)
      · intro x hx
        exact gen sgExD6OddTable x hx
          ((by decide : ∀ i : ZMod 6, i.val%2=1 → ∀ z∈sgExD6OddTable,
            ∃ k : Fin 3, (sgExR 2)^k.val=z ∨ (sgExR 2)^k.val*sgExF i=z) i iOdd)

-- Exercise 02(b): the complete normal list follows from rotations and reflection parity.
theorem simpleGroupsEx02D6NormalList (H : Subgroup sgExD6) [H.Normal] :
    H=⊥ ∨ H=sgExD6Two ∨ H=sgExD6Three ∨ H=sgExD6Rot ∨ H=sgExD6Even ∨ H=sgExD6Odd ∨ H=⊤ := by
  by_cases hf : ∃ j : ZMod 6, sgExF j ∈ H
  · obtain ⟨j,hj⟩ := hf
    exact Or.inr (Or.inr (Or.inr (Or.inr (sgExD6WithReflection H j hj))))
  · rcases sgExD6WithNoReflections H (fun j hj => hf ⟨j,hj⟩) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

end DihedralSixExercises


section DihedralSixResults

private theorem sgExD6ReflectionGenerators (T : Subgroup sgExD6) (s : sgExD6)
    (ht : sgExR 2 ∈ T) (hs : s∈T)
    (words : ∀ x : sgExD6, x∈T → ∃ k : Fin 3, (sgExR 2)^k.val=x ∨ (sgExR 2)^k.val*s=x) :
    Subgroup.closure ({sgExR 2,s} : Set sgExD6) = T := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    rcases (show x=sgExR 2 ∨ x=s from hx) with rfl | rfl
    · exact ht
    · exact hs
  · intro x hx
    let B := Subgroup.closure ({sgExR 2,s} : Set sgExD6)
    have a : sgExR 2 ∈ B := Subgroup.subset_closure (by simp)
    have b : s ∈ B := Subgroup.subset_closure (by simp)
    obtain ⟨k,hk|hk⟩ := words x hx
    · exact hk ▸ B.pow_mem a _
    · exact hk ▸ B.mul_mem (B.pow_mem a _) b

theorem simpleGroupsEx02D6NamedGenerators :
    Subgroup.zpowers (sgExR 3) = sgExD6Two ∧
      Subgroup.zpowers (sgExR 2) = sgExD6Three ∧
      Subgroup.zpowers (sgExR 1) = sgExD6Rot ∧
      Subgroup.closure ({sgExR 2,sgExF 0} : Set sgExD6) = sgExD6Even ∧
      Subgroup.closure ({sgExR 2,(sgExR 1)*(sgExF 0)} : Set sgExD6) = sgExD6Odd := by
  refine ⟨sgExD6PowerTables.1,sgExD6PowerTables.2.1,sgExD6PowerTables.2.2,?_,?_⟩
  · refine sgExD6ReflectionGenerators _ _ (show sgExR 2∈sgExD6EvenTable by decide)
      (show sgExF 0∈sgExD6EvenTable by decide) ?_
    change ∀ x ∈ sgExD6EvenTable, ∃ k : Fin 3, (sgExR 2)^k.val=x ∨ (sgExR 2)^k.val*sgExF 0=x
    decide
  · refine sgExD6ReflectionGenerators _ _ (show sgExR 2∈sgExD6OddTable by decide)
      (show (sgExR 1)*(sgExF 0)∈sgExD6OddTable by decide) ?_
    change ∀ x ∈ sgExD6OddTable, ∃ k : Fin 3, (sgExR 2)^k.val=x ∨ (sgExR 2)^k.val*(sgExR 1*sgExF 0)=x
    decide

private theorem sgExD6IndexTwoOfSix (H : Subgroup sgExD6) (h : Nat.card H=6) : H.index=2 :=
  sgExQuotientCard _ _ (by rw [h,sgExD6Card]) (by rw [h]; decide)

private theorem sgExD6RotProper : sgExD6Rot ≠ ⊤ :=
  sgExSubgroupProperByCard _ (by rw [sgExD6Sizes.2.2.1,sgExD6Card]; decide)

theorem simpleGroupsEx02D6Maximal (H : Subgroup sgExD6) :
    MaximalNormal H ↔ H=sgExD6Rot ∨ H=sgExD6Even ∨ H=sgExD6Odd := by
  have smaller (J : Subgroup sgExD6) (incl : J ≤ sgExD6Rot) (size : Nat.card J ≠ 6) :
      ¬ MaximalNormal J := by
    intro max
    rcases max.2.2 sgExD6Rot sgExD6RotNormal incl with same | top
    · exact size ((congrArg (fun S : Subgroup sgExD6 => Nat.card S) same.symm).trans sgExD6Sizes.2.2.1)
    · exact sgExD6RotProper top
  constructor
  · intro h
    let : H.Normal := h.1
    rcases simpleGroupsEx02D6NormalList H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (smaller _ bot_le (by rw [Subgroup.card_bot]; decide) h)
    · have le : sgExD6Two ≤ sgExD6Rot := by
        change ∀ ⦃x⦄, x∈sgExD6TwoTable → x∈sgExD6RotTable
        decide
      exact False.elim (smaller _ le (by rw [sgExD6Sizes.1]; decide) h)
    · have le : sgExD6Three ≤ sgExD6Rot := by
        change ∀ ⦃x⦄, x∈sgExD6ThreeTable → x∈sgExD6RotTable
        decide
      exact False.elim (smaller _ le (by rw [sgExD6Sizes.2.1]; decide) h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (h.2.1 rfl)
  · rintro (rfl|rfl|rfl)
    · exact sgExMaximalByPrimeIndex _ ((sgExD6IndexTwoOfSix _ sgExD6Sizes.2.2.1).symm ▸ Nat.prime_two)
    · exact sgExMaximalByPrimeIndex _ ((sgExD6IndexTwoOfSix _ sgExD6Sizes.2.2.2.1).symm ▸ Nat.prime_two)
    · exact sgExMaximalByPrimeIndex _ ((sgExD6IndexTwoOfSix _ sgExD6Sizes.2.2.2.2).symm ▸ Nat.prime_two)

noncomputable def simpleGroupsEx02D6RotQuotient : sgExD6 ⧸ sgExD6Rot ≃* sgExC 2 :=
  sgExPrimeCyclicEquiv (by decide) (sgExD6IndexTwoOfSix _ sgExD6Sizes.2.2.1)

noncomputable def simpleGroupsEx02D6EvenQuotient : sgExD6 ⧸ sgExD6Even ≃* sgExC 2 :=
  sgExPrimeCyclicEquiv (by decide) (sgExD6IndexTwoOfSix _ sgExD6Sizes.2.2.2.1)

noncomputable def simpleGroupsEx02D6OddQuotient : sgExD6 ⧸ sgExD6Odd ≃* sgExC 2 :=
  sgExPrimeCyclicEquiv (by decide) (sgExD6IndexTwoOfSix _ sgExD6Sizes.2.2.2.2)

private abbrev sgExS3Rot : sgExS 3 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev sgExS3Ref : sgExS 3 := Equiv.swap 0 1

private def sgExD6toS3Value (x : sgExD6) : sgExS 3 :=
  match x with
  | .r i => sgExS3Rot^i.val
  | .sr i => sgExS3Ref*sgExS3Rot^i.val

private def sgExD6toS3 : sgExD6 →* sgExS 3 where
  toFun := sgExD6toS3Value
  map_one' := by decide
  map_mul' := by decide

private theorem sgExD6toS3Ker : sgExD6toS3.ker = sgExD6Two := by
  ext x
  rw [MonoidHom.mem_ker]
  change sgExD6toS3Value x=1 ↔ x∈sgExD6TwoTable
  decide +revert

noncomputable def simpleGroupsEx02D6InvolutionQuotient : sgExD6 ⧸ sgExD6Two ≃* sgExS 3 := by
  let e := QuotientGroup.congr sgExD6toS3.ker sgExD6Two (MulEquiv.refl sgExD6)
    (show sgExD6toS3.ker.map (MonoidHom.id _) = sgExD6Two by rw [Subgroup.map_id,sgExD6toS3Ker])
  exact e.symm.trans (QuotientGroup.quotientKerEquivOfSurjective sgExD6toS3
    (by change ∀ y : sgExS 3, ∃ x : sgExD6, sgExD6toS3Value x=y; decide))

theorem simpleGroupsEx02D6SmallerQuotientsNotSimple :
    ¬ IsSimpleGroup (sgExD6 ⧸ sgExD6Two) ∧ Nat.card (sgExD6 ⧸ sgExD6Three) = 4 ∧
      ¬ IsSimpleGroup (sgExD6 ⧸ sgExD6Three) := by
  have size : Nat.card (sgExD6 ⧸ sgExD6Three) = 4 :=
    sgExQuotientCard _ _ (by rw [sgExD6Sizes.2.1,sgExD6Card]) (by rw [sgExD6Sizes.2.1]; decide)
  exact ⟨fun h => simpleGroupsEx01SymmetricThree.2.2
    (simpleGroupsEx02D6InvolutionQuotient.isSimpleGroup_congr.mp h),
    size,simpleGroupsEx03PrimePowerNotSimple 2 2 (by decide) (by decide) size⟩

end DihedralSixResults


theorem simpleGroupsEx01AlternatingThreeElements (x : sgExS 3) :
    x ∈ sgExA 3 ↔ x=1 ∨ x=sgExS3Rot ∨ x=sgExS3Rot⁻¹ := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide +revert

theorem simpleGroupsEx08RationalsAndRationalQuotient :
    sgExDivisible ℚ ∧ sgExDivisible (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  have div : sgExDivisible ℚ := by
    intro x n hp
    refine ⟨x/(n : ℚ),?_⟩
    rw [nsmul_eq_mul]
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  exact ⟨div,simpleGroupsEx08QuotientDivisible _ div⟩

end

section

open Subgroup
open scoped Pointwise

section SimpleLateGeneral

variable {G : Type*} [Group G]

theorem simpleGroupsExercise10TwoMaximalSubgroupsCyclic [Finite G] (M N : Subgroup G)
    (hm : IsCoatom M) (hn : IsCoatom N) (ne : M ≠ N)
    (only : ∀ H : Subgroup G, IsCoatom H → H = M ∨ H = N) :
    IsCyclic G := by
  by_contra cyclic
  have covers (g : G) : g ∈ M ∨ g ∈ N := by
    rcases eq_top_or_exists_le_coatom (zpowers g) with h | ⟨H,max,le⟩
    · exact (cyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,h⟩)).elim
    · have mem := le (mem_zpowers g)
      rcases only H max with rfl | rfl
      · exact Or.inl mem
      · exact Or.inr mem
  have mn : ¬ M ≤ N := fun le => ne (by
    rcases eq_or_lt_of_le le with eq | lt
    · exact eq
    · exact (hn.ne_top (hm.2 _ lt)).elim)
  have nm : ¬ N ≤ M := fun le => ne (by
    rcases eq_or_lt_of_le le with eq | lt
    · exact eq.symm
    · exact (hm.ne_top (hn.2 _ lt)).elim)
  obtain ⟨a,ma,na⟩ := not_le_iff_exists_mem_notMem.mp mn
  obtain ⟨b,nb,mb⟩ := not_le_iff_exists_mem_notMem.mp nm
  rcases covers (a*b) with h | h
  · have m := M.mul_mem (M.inv_mem ma) h
    rw [inv_mul_cancel_left] at m
    exact mb m
  · have n := N.mul_mem h (N.inv_mem nb)
    rw [mul_inv_cancel_right] at n
    exact na n

private def sg11ConjugacySet (x : G) : Set G := Set.range (fun g : G => g*x*g⁻¹)

theorem simpleGroupsExercise11ConjugacyClosureNormal (x : G) :
    (Subgroup.closure (sg11ConjugacySet x)).Normal := by
  have same (g : G) : MulAut.conj g '' sg11ConjugacySet x = sg11ConjugacySet x := by
    ext y
    constructor
    · rintro ⟨_,⟨h,rfl⟩,rfl⟩
      exact ⟨g*h,by change (g*h)*x*(g*h)⁻¹ = g*(h*x*h⁻¹)*g⁻¹; group⟩
    · rintro ⟨h,rfl⟩
      exact ⟨(g⁻¹*h)*x*(g⁻¹*h)⁻¹,⟨g⁻¹*h,rfl⟩,by
        change g*((g⁻¹*h)*x*(g⁻¹*h)⁻¹)*g⁻¹ = h*x*h⁻¹
        group⟩
  refine ⟨fun y hy g => ?_⟩
  have mapped : (Subgroup.closure (sg11ConjugacySet x)).map (MulAut.conj g).toMonoidHom =
      Subgroup.closure (sg11ConjugacySet x) := by
    rw [MonoidHom.map_closure]
    exact congrArg Subgroup.closure (same g)
  have mem : (MulAut.conj g y) ∈ (Subgroup.closure (sg11ConjugacySet x)).map (MulAut.conj g).toMonoidHom :=
    ⟨y,hy,rfl⟩
  exact mapped ▸ mem

theorem simpleGroupsExercise11GeneratedByEveryNontrivialClass [Nontrivial G] :
    SimpleByNormals G ↔ ∀ x : G, x ≠ 1 → Subgroup.closure (sg11ConjugacySet x) = ⊤ := by
  constructor
  · intro simple x hx
    have mem : x ∈ Subgroup.closure (sg11ConjugacySet x) := subset_closure ⟨1,by simp⟩
    exact (simple.2 _ (simpleGroupsExercise11ConjugacyClosureNormal x)).resolve_left
      (fun h => hx (Subgroup.mem_bot.mp (h ▸ mem)))
  · intro gen
    refine ⟨inferInstance,fun N normal => ?_⟩
    by_cases h : N = ⊥
    · exact Or.inl h
    · obtain ⟨x,hx,non⟩ := not_le_iff_exists_mem_notMem.mp (fun h' => h (le_antisymm h' bot_le))
      have neq : x ≠ 1 := fun e => non (Subgroup.mem_bot.mpr e)
      have le : Subgroup.closure (sg11ConjugacySet x) ≤ N := by
        rw [closure_le]
        rintro _ ⟨g,rfl⟩
        exact normal.conj_mem x hx g
      exact Or.inr (top_unique ((gen x neq) ▸ le))

private theorem sg12DistinctMaximalNormalMultiply {M N : Subgroup G}
    (hm : MaximalNormal M) (hn : MaximalNormal N) (ne : M ≠ N) :
    M ⊔ N = ⊤ := by
  let : M.Normal := hm.1
  let : N.Normal := hn.1
  have mn : ¬ N ≤ M := fun le => ne ((hn.2.2 M hm.1 le).resolve_right hm.2.1)
  exact (hm.2.2 (M ⊔ N) inferInstance le_sup_left).resolve_left (fun eq => mn (eq ▸ le_sup_right))

theorem simpleGroupsExercise12OneMaximalNormalIffNoProperNormalProduct [Finite G] [Nontrivial G] :
    (∃! U : Subgroup G, MaximalNormal U) ↔
      ∀ M N : Subgroup G, M.Normal → N.Normal → M ≠ ⊤ → N ≠ ⊤ →
        (M : Set G) * (N : Set G) ≠ Set.univ := by
  constructor
  · rintro ⟨U,hu,only⟩ M N hm hn mp np full
    let := hm
    let := hn
    obtain ⟨M',incM,maxM⟩ := existsMaximalNormalByLargestOrder M mp
    obtain ⟨N',incN,maxN⟩ := existsMaximalNormalByLargestOrder N np
    have mu : M ≤ U := only _ maxM ▸ incM
    have nu : N ≤ U := only _ maxN ▸ incN
    have prod : (M : Set G) * (N : Set G) ⊆ U := by
      rintro x ⟨m,hm,n,hn,rfl⟩
      exact U.mul_mem (mu hm) (nu hn)
    apply hu.2.1
    exact top_unique (fun x _ => prod (full.symm ▸ Set.mem_univ _))
  · intro no
    obtain ⟨M,_,max⟩ := existsMaximalNormalByLargestOrder (⊥ : Subgroup G) bot_ne_top
    refine ⟨M,max,fun N nn => ?_⟩
    by_contra ne
    let : N.Normal := nn.1
    have coe : ((N ⊔ M : Subgroup G) : Set G) = (N : Set G) * (M : Set G) := by
      have n : M ≤ normalizer (N : Set G) := by rw [normalizer_eq_top]; exact le_top
      exact coe_mul_of_right_le_normalizer_left N M n
    have whole := sg12DistinctMaximalNormalMultiply nn max ne
    rw [whole,Subgroup.coe_top] at coe
    exact no N M nn.1 max.1 nn.2.1 max.2.1 coe.symm

private def sg14TripleProjection (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    G →* (G ⧸ A) × (G ⧸ B) × (G ⧸ C) :=
  (QuotientGroup.mk' A).prod ((QuotientGroup.mk' B).prod (QuotientGroup.mk' C))

theorem simpleGroupsExercise14TripleProjectionKernel (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    (sg14TripleProjection A B C).ker = A ⊓ (B ⊓ C) := by
  ext g
  change (QuotientGroup.mk g,(QuotientGroup.mk g,QuotientGroup.mk g)) =
    ((1 : G ⧸ A),(1 : G ⧸ B),(1 : G ⧸ C)) ↔ g ∈ A ⊓ (B ⊓ C)
  rw [Prod.ext_iff,Prod.ext_iff,QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff]
  rfl

noncomputable def simpleGroupsExercise14TripleProjectionEmbedding
    (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    (G ⧸ A ⊓ (B ⊓ C)) →* (G ⧸ A) × (G ⧸ B) × (G ⧸ C) :=
  QuotientGroup.lift _ (sg14TripleProjection A B C) (simpleGroupsExercise14TripleProjectionKernel A B C).symm.le

theorem simpleGroupsExercise14TripleProjectionEmbedding_injective
    (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    Function.Injective (simpleGroupsExercise14TripleProjectionEmbedding A B C) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have h : g ∈ (sg14TripleProjection A B C).ker := hq
  exact (QuotientGroup.eq_one_iff g).mpr ((simpleGroupsExercise14TripleProjectionKernel A B C) ▸ h)

theorem simpleGroupsExercise14TripleProjectionEmbedding_apply
    (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] (g : G) :
    simpleGroupsExercise14TripleProjectionEmbedding A B C (QuotientGroup.mk g) =
      (QuotientGroup.mk g,QuotientGroup.mk g,QuotientGroup.mk g) := rfl

end SimpleLateGeneral

end

section

open Subgroup

section LateConcreteExamples

private theorem sgMaximalNormalAsStrict {G : Type*} [Group G] (L : Subgroup G) :
    MaximalNormal L ↔ simpMaximalNormal L := by
  constructor
  · rintro ⟨hn, proper, max⟩
    refine ⟨hn, proper, fun K kn lt => ?_⟩
    exact (max K kn lt.le).resolve_left lt.ne.symm
  · rintro ⟨hn, proper, max⟩
    refine ⟨hn, proper, fun K kn inc => ?_⟩
    rcases eq_or_lt_of_le inc with h | h
    · exact Or.inl h.symm
    · exact Or.inr (max K kn h)

theorem simpleGroupsExercise10S3OnlyMaximalNormalButNotCyclic :
    (∀ L : Subgroup SiS3, MaximalNormal L ↔ L = simpleExamplesS3Alternating) ∧ ¬ IsCyclic SiS3 := by
  refine ⟨fun L => (sgMaximalNormalAsStrict L).trans (simpleExamplesS3NormalsAndMaximal L).2, ?_⟩
  intro cyclic
  let : IsCyclic SiS3 := cyclic
  let : CommGroup SiS3 := IsCyclic.commGroup
  exact simpleExamplesS3AbelianPiecesFail.2.2.2.2.2 (mul_comm siSx siSy)

private def sg10A5Three : SiA5 := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def sg10A5Two : SiA5 := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def sg10A5Left : SiA5 := ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def sg10A5Right : SiA5 := ⟨Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

theorem simpleGroupsExercise10A5SimpleNonabelianQuotient :
    (∀ L : Subgroup SiA5, MaximalNormal L ↔ L = ⊥) ∧
    sg10A5Three * sg10A5Two = sg10A5Left ∧ sg10A5Two * sg10A5Three = sg10A5Right ∧
    ¬ (∀ a b : SiA5 ⧸ (⊥ : Subgroup SiA5), a * b = b * a) := by
  refine ⟨fun L => (sgMaximalNormalAsStrict L).trans (simpleExamplesA5MaximalNormalBottom L).2.1,
    by decide, by decide, ?_⟩
  intro abelian
  let e : (SiA5 ⧸ (⊥ : Subgroup SiA5)) ≃* SiA5 := QuotientGroup.quotientBot
  have eq := congrArg e (abelian (e.symm sg10A5Three) (e.symm sg10A5Two))
  simp only [map_mul, e.apply_symm_apply] at eq
  exact (by decide : sg10A5Three * sg10A5Two ≠ sg10A5Two * sg10A5Three) eq

theorem simpleGroupsExercise10FiniteUniqueMaximalIsAbelian {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (maximal : IsCoatom M) (unique : ∀ L : Subgroup G, IsCoatom L → L = M) :
    ∀ a b : G, a * b = b * a := by
  let : IsCyclic G := (uniqueMaximalPrimePowerByIndices M maximal unique).1
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm

private theorem sgMaximalNormalOfPrimeIndex {G : Type*} [Group G]
    (L : Subgroup G) [L.Normal] (prime : L.index.Prime) : MaximalNormal L := by
  have co := isCoatom_iff_ge_of_le.mp (Subgroup.isCoatom_of_index_prime prime)
  refine ⟨inferInstance, co.1, fun K _ h => ?_⟩
  by_cases eq : K = ⊤
  · exact Or.inr eq
  · exact Or.inl (le_antisymm (co.2 K eq h) h)

theorem simpleGroupsExercise10C6HasExactlyTwoMaximalSubgroups (L : Subgroup (SiC 6)) :
    IsCoatom L ↔ L = simpleCyclicNamedSubgroup 6 2 ∨ L = simpleCyclicNamedSubgroup 6 3 := by
  have index₂ : (simpleCyclicNamedSubgroup 6 2).index = 2 := (siCSubIndex 6 2).trans (by decide)
  have index₃ : (simpleCyclicNamedSubgroup 6 3).index = 3 := (siCSubIndex 6 3).trans (by decide)
  constructor
  · intro co
    have d := L.index_dvd_card
    rw [siCGroupCard] at d
    have possibilities := (by decide : ∀ i : Fin 7, i.val ∣ 6 →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 6)
      ⟨L.index, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
    rcases possibilities with one | two | three | six
    · exact (co.1 (Subgroup.index_eq_one.mp one)).elim
    · exact Or.inl (IsCyclic.subgroup_eq_iff_index_eq.mpr (two.trans index₂.symm))
    · exact Or.inr (IsCyclic.subgroup_eq_iff_index_eq.mpr (three.trans index₃.symm))
    · change L.index = 6 at six
      have eq : L = ⊥ := IsCyclic.subgroup_eq_iff_index_eq.mpr (by rw [six, index_bot, siCGroupCard])
      have strict : L < simpleCyclicNamedSubgroup 6 2 := by
        rw [eq]
        apply bot_lt_iff_ne_bot.mpr
        intro bad
        rw [bad, index_bot, siCGroupCard] at index₂
        omega
      have top := co.2 _ strict
      rw [top, index_top] at index₂
      omega
  · rintro (rfl | rfl)
    · exact isCoatom_of_index_prime (index₂.symm ▸ Nat.prime_two)
    · exact isCoatom_of_index_prime (index₃.symm ▸ Nat.prime_three)

private abbrev SGKlein := Multiplicative (ZMod 2 × ZMod 2)

private def sg14First : SGKlein →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.fst _ _)
private def sg14Second : SGKlein →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.snd _ _)
private def sg14Sum : SGKlein →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _)

private theorem sgQuotientCardBySurjection {G A : Type*} [Group G] [Group A]
    (f : G →* A) (onto : Function.Surjective f) :
    Nat.card (G ⧸ f.ker) = Nat.card A :=
  Nat.card_congr (Arche.Lessons.Homomorphisms.FirstIsomorphism.firstIsoOntoTarget f onto).toEquiv

theorem simpleGroupsExercise14KleinWitness :
    MaximalNormal sg14First.ker ∧ MaximalNormal sg14Second.ker ∧ MaximalNormal sg14Sum.ker ∧
    sg14First.ker ≠ sg14Second.ker ∧ sg14First.ker ≠ sg14Sum.ker ∧
    sg14Second.ker ≠ sg14Sum.ker ∧
    sg14First.ker ⊓ sg14Second.ker = ⊥ ∧
    Nat.card (SGKlein ⧸ sg14First.ker ⊓ (sg14Second.ker ⊓ sg14Sum.ker)) = 4 ∧
    Nat.card ((SGKlein ⧸ sg14First.ker) × (SGKlein ⧸ sg14Second.ker) ×
      (SGKlein ⧸ sg14Sum.ker)) = 8 := by
  have quotientFirst := (sgQuotientCardBySurjection sg14First (fun a =>
    ⟨Multiplicative.ofAdd (a.toAdd, 0), rfl⟩)).trans (Nat.card_zmod 2)
  have quotientSecond := (sgQuotientCardBySurjection sg14Second (fun a =>
    ⟨Multiplicative.ofAdd (0, a.toAdd), rfl⟩)).trans (Nat.card_zmod 2)
  have quotientSum := (sgQuotientCardBySurjection sg14Sum (fun a =>
    ⟨Multiplicative.ofAdd (a.toAdd, 0), by change a.toAdd + 0 = a.toAdd; rw [add_zero]⟩)).trans
    (Nat.card_zmod 2)
  have max (f : SGKlein →* Multiplicative (ZMod 2)) (q : Nat.card (SGKlein ⧸ f.ker) = 2) :
      MaximalNormal f.ker := sgMaximalNormalOfPrimeIndex f.ker (by rw [Subgroup.index_eq_card, q]; exact Nat.prime_two)
  have distinct (f g : SGKlein →* Multiplicative (ZMod 2)) (x : SGKlein)
      (hx : f x = 1) (hy : g x ≠ 1) : f.ker ≠ g.ker := by
    intro eq
    exact hy (MonoidHom.mem_ker.mp (eq ▸ MonoidHom.mem_ker.mpr hx))
  have meet : sg14First.ker ⊓ sg14Second.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    change x.toAdd = (0, 0)
    exact Prod.ext (MonoidHom.mem_ker.mp h.1) (MonoidHom.mem_ker.mp h.2)
  have intersection : sg14First.ker ⊓ (sg14Second.ker ⊓ sg14Sum.ker) = ⊥ := by
    rw [← inf_assoc, meet, bot_inf_eq]
  refine ⟨max _ quotientFirst, max _ quotientSecond, max _ quotientSum,
    distinct _ _ (Multiplicative.ofAdd (0, 1)) (by decide) (by decide),
    distinct _ _ (Multiplicative.ofAdd (0, 1)) (by decide) (by decide),
    distinct _ _ (Multiplicative.ofAdd (1, 0)) (by decide) (by decide),
    meet, ?_, ?_⟩
  · rw [intersection]
    exact (Nat.card_congr (QuotientGroup.quotientBot (G := SGKlein)).toEquiv).trans (by
      change Nat.card (ZMod 2 × ZMod 2) = 4
      rw [Nat.card_prod, Nat.card_zmod])
  · rw [Nat.card_prod, Nat.card_prod, quotientFirst, quotientSecond, quotientSum]

theorem simpleGroupsExercise14CyclicThirtyWitness :
    let A := simpleCyclicNamedSubgroup 30 2
    let B := simpleCyclicNamedSubgroup 30 3
    let C := simpleCyclicNamedSubgroup 30 5
    MaximalNormal A ∧ MaximalNormal B ∧ MaximalNormal C ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      Function.Bijective (simpleGroupsExercise14TripleProjectionEmbedding A B C) := by
  dsimp only
  let A := simpleCyclicNamedSubgroup 30 2
  let B := simpleCyclicNamedSubgroup 30 3
  let C := simpleCyclicNamedSubgroup 30 5
  let D := A ⊓ (B ⊓ C)
  have a : A.index = 2 := (siCSubIndex 30 2).trans (by decide)
  have b : B.index = 3 := (siCSubIndex 30 3).trans (by decide)
  have c : C.index = 5 := (siCSubIndex 30 5).trans (by decide)
  have d₂ : 2 ∣ D.index := a ▸ Subgroup.index_dvd_of_le (show D ≤ A from inf_le_left)
  have d₃ : 3 ∣ D.index := b ▸ Subgroup.index_dvd_of_le
    (show D ≤ B from (inf_le_right : D ≤ B ⊓ C).trans inf_le_left)
  have d₅ : 5 ∣ D.index := c ▸ Subgroup.index_dvd_of_le
    (show D ≤ C from (inf_le_right : D ≤ B ⊓ C).trans inf_le_right)
  have lower : 30 ∣ D.index := Nat.lcm_dvd d₂ (Nat.lcm_dvd d₃ d₅)
  have upper : D.index ∣ 30 := by simpa only [siCGroupCard 30] using D.index_dvd_card
  have di := Nat.dvd_antisymm upper lower
  have inj := simpleGroupsExercise14TripleProjectionEmbedding_injective A B C
  have equal : Nat.card (SiC 30 ⧸ D) =
      Nat.card ((SiC 30 ⧸ A) × (SiC 30 ⧸ B) × (SiC 30 ⧸ C)) := by
    rw [Nat.card_prod, Nat.card_prod, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card,
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card, a, b, c, di]
  let : Fintype (SiC 30 ⧸ D) := Fintype.ofFinite _
  let : Fintype ((SiC 30 ⧸ A) × (SiC 30 ⧸ B) × (SiC 30 ⧸ C)) := Fintype.ofFinite _
  have onto := inj.surjective_of_finite (Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using equal))
  refine ⟨sgMaximalNormalOfPrimeIndex A (a.symm ▸ Nat.prime_two),
    sgMaximalNormalOfPrimeIndex B (b.symm ▸ Nat.prime_three),
    sgMaximalNormalOfPrimeIndex C (c.symm ▸ (by decide : (5 : ℕ).Prime)), ?_, ?_, ?_, inj, onto⟩
  · intro h
    have eq := congrArg Subgroup.index (show A = B from h)
    omega
  · intro h
    have eq := congrArg Subgroup.index (show A = C from h)
    omega
  · intro h
    have eq := congrArg Subgroup.index (show B = C from h)
    omega

end LateConcreteExamples

end

section

open Subgroup

universe u

section LargestNormalMember

variable (X : (T : Type u) → [Group T] → Prop)
variable {G : Type u} [Group G]

private theorem sg15TrivialMember (iso : IsomorphismClosed X) (quo : QuotientClosed X) (A : Type u) [Group A] (hA : X A) : X (↥(⊥ : Subgroup G)) := by
  let Q := A ⧸ (⊤ : Subgroup A)
  have q : X Q := quo A ⊤ hA
  let : Subsingleton Q := not_nontrivial_iff_subsingleton.mp
    (fun h => (QuotientGroup.nontrivial_iff.mp h) rfl)
  let e : (⊥ : Subgroup G) ≃* Q :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one _).symm }
  exact iso _ _ q e

private theorem sg15ProductOfFiniteMembers (iso : IsomorphismClosed X) (quo : QuotientClosed X)
    (extn : ExtensionClosed X) [Finite G] (base : X (↥(⊥ : Subgroup G)))
    (s : Finset (Subgroup G)) (all : ∀ H ∈ s, H.Normal ∧ X H) :
    (s.sup id).Normal ∧ X (↥(s.sup id)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨inferInstance,base⟩
  | insert H s nonmem ih =>
    obtain ⟨hn,hX⟩ := all H (Finset.mem_insert_self _ _)
    obtain ⟨sn,sX⟩ := ih (fun K hk => all K (Finset.mem_insert_of_mem hk))
    let : H.Normal := hn
    let : (s.sup id).Normal := sn
    rw [Finset.sup_insert]
    change (H ⊔ s.sup id).Normal ∧ X (↥(H ⊔ s.sup id))
    exact ⟨inferInstance,closedClassProductBySecondIso X iso quo extn H (s.sup id)
      (by rw [normalizer_eq_top]; exact le_top) hX sX⟩

theorem simpleGroupsExercise15LargestNormalMember (iso : IsomorphismClosed X) (quo : QuotientClosed X)
    (extn : ExtensionClosed X) [Finite G]
    (A : Type u) [Group A] (hA : X A) :
    ∃ O : Subgroup G, O.Normal ∧ X O ∧ ∀ H : Subgroup G, H.Normal → X H → H ≤ O := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let s := Finset.univ.filter (fun H : Subgroup G => H.Normal ∧ X H)
  have all (H : Subgroup G) (h : H∈s) : H.Normal ∧ X H := (Finset.mem_filter.mp h).2
  obtain ⟨hn,hO⟩ := sg15ProductOfFiniteMembers X iso quo extn (sg15TrivialMember X iso quo A hA) s all
  exact ⟨s.sup id,hn,hO,fun H hH hX => Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hH,hX⟩)⟩

theorem simpleGroupsExercise15LargestIsCharacteristic (iso : IsomorphismClosed X) [Finite G]
    (O : Subgroup G) [O.Normal] (hO : X O)
    (largest : ∀ H : Subgroup G, H.Normal → X H → H ≤ O)
    (f : MulAut G) : O.map f.toMonoidHom = O := by
  have hn : (O.map f.toMonoidHom).Normal := (inferInstance : O.Normal).map _ f.surjective
  let e := f.subgroupMap O
  have hX := iso _ _ hO e.symm
  exact Subgroup.eq_of_le_of_card_ge (largest _ hn hX) (Nat.card_congr e.toEquiv).le

theorem simpleGroupsExercise15QuotientHasNoNontrivialNormalMember (iso : IsomorphismClosed X)
    (extn : ExtensionClosed X)
    (O : Subgroup G) [O.Normal] (hO : X O)
    (largest : ∀ H : Subgroup G, H.Normal → X H → H ≤ O)
    (W : Subgroup (G ⧸ O)) [W.Normal] (hW : X W) : W = ⊥ := by
  let π := QuotientGroup.mk' O
  let H := W.comap π
  let : H.Normal := (inferInstance : W.Normal).comap π
  have le : O ≤ H := fun x hx => by
    change π x ∈ W
    rw [show π x=1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact W.one_mem
  let f : H →* W := (π.comp H.subtype).codRestrict W (fun x => x.property)
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective O (w : G ⧸ O)
    have mem : x ∈ H := by change π x ∈ W; exact hx.symm ▸ w.property
    exact ⟨⟨x,mem⟩,Subtype.ext hx⟩
  have ker : f.ker = O.subgroupOf H := by
    ext x
    change f x=1 ↔ (x : G) ∈ O
    constructor
    · exact fun h => (QuotientGroup.eq_one_iff x.val).mp (congrArg Subtype.val h)
    · exact fun hx => Subtype.ext ((QuotientGroup.eq_one_iff x.val).mpr hx)
  let : (O.subgroupOf H).Normal := ker ▸ MonoidHom.normal_ker f
  let e := (QuotientGroup.quotientMulEquivOfEq ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective f onto)
  have hQ : X (H ⧸ O.subgroupOf H) := iso _ _ hW e
  have hSub : X (O.subgroupOf H) := iso _ _ hO (Subgroup.subgroupOfEquivOfLe le)
  have hH : X H := extn H (O.subgroupOf H) hSub hQ
  have eq : H=O := le_antisymm (largest H inferInstance hH) le
  have mapped : H.map π = W := Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O) W
  rw [← mapped,eq]
  rw [Subgroup.eq_bot_iff_forall]
  rintro _ ⟨x,hx,rfl⟩
  exact (QuotientGroup.eq_one_iff x).mpr hx

end LargestNormalMember

end

section

open Subgroup

private def sg15TwoCard {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ e : ℕ, Nat.card H=2^e

private def sg15IsLargestTwo {G : Type*} [Group G] (O : Subgroup G) : Prop :=
  O.Normal ∧ sg15TwoCard O ∧ ∀ H : Subgroup G, H.Normal → sg15TwoCard H → H ≤ O

private theorem sg15NoTwoPowers (n : ℕ) (h : n=3 ∨ n=6 ∨ n=12 ∨ n=24 ∨ n=60) :
    ¬ ∃ e : ℕ, n=2^e := by
  rintro ⟨e,he⟩
  have nSmall : n < 64 := by omega
  have exponent : e < 6 := by
    by_contra! contra
    have := Nat.pow_le_pow_right (by decide : 0 < 2) contra
    rw [← he] at this
    norm_num at this
    omega
  have bad : ∀ i : Fin 6, ¬ ((2:ℕ)^i.val=3 ∨ 2^i.val=6 ∨ 2^i.val=12 ∨ 2^i.val=24 ∨ 2^i.val=60) := by decide
  exact bad ⟨e,exponent⟩ (he ▸ h)

private theorem sg15S3Core : sg15IsLargestTwo (⊥ : Subgroup SiS3) := by
  refine ⟨inferInstance,⟨0,Subgroup.card_bot⟩,fun H hH hCard => ?_⟩
  rcases (simpleExamplesS3NormalsAndMaximal H).1.mp hH with h | h | h
  · rw [h]
  · have card : Nat.card H = 3 := h ▸ siSACard
    exact (sg15NoTwoPowers _ (Or.inl rfl) (card ▸ hCard)).elim
  · have card : Nat.card H = 6 := by rw [h,Subgroup.card_top,siSCard]
    exact (sg15NoTwoPowers _ (Or.inr (Or.inl rfl)) (card ▸ hCard)).elim

private theorem sg15S4Core : sg15IsLargestTwo simpleExamplesS4Klein := by
  refine ⟨(simpleExamplesS4NormalList _).mpr (Or.inr (Or.inl rfl)),⟨2,siS4KCard⟩,fun H hH hCard => ?_⟩
  rcases (simpleExamplesS4NormalList H).mp hH with h | h | h | h
  · rw [h]
    exact bot_le
  · rw [h]
  · have card : Nat.card H = 12 := h ▸ siS4ACard
    exact (sg15NoTwoPowers _ (Or.inr (Or.inr (Or.inl rfl))) (card ▸ hCard)).elim
  · have card : Nat.card H = 24 := by rw [h,Subgroup.card_top,siS4Card]
    exact (sg15NoTwoPowers _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (card ▸ hCard)).elim

private theorem sg15A5Core : sg15IsLargestTwo (⊥ : Subgroup (alternatingGroup (Fin 5))) := by
  let : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have size : Nat.card (alternatingGroup (Fin 5)) = 60 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨inferInstance,⟨0,Subgroup.card_bot⟩,fun H hH hCard => ?_⟩
  let : H.Normal := hH
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h | h
  · rw [h]
  · have card : Nat.card H = 60 := by rw [h,Subgroup.card_top,size]
    exact (sg15NoTwoPowers _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (card ▸ hCard)).elim

theorem simpleGroupsExercise15FourNormalTwoCores :
    sg15IsLargestTwo (⊥ : Subgroup SiS3) ∧ sg15IsLargestTwo simpleExamplesS4Klein ∧
    sg15IsLargestTwo (⊤ : Subgroup (DihedralGroup 4)) ∧
    sg15IsLargestTwo (⊥ : Subgroup (alternatingGroup (Fin 5))) := by
  refine ⟨sg15S3Core,sg15S4Core,⟨inferInstance,⟨3,?_⟩,fun _ _ _ => le_top⟩,sg15A5Core⟩
  rw [Subgroup.card_top,DihedralGroup.nat_card]
  decide

end

section

open Subgroup DihedralGroup

section DihedralTwoQuotients

private abbrev Sg16Two := Multiplicative (ZMod 2)
private def sg16Bit : Sg16Two := Multiplicative.ofAdd 1

private def sg16RotValue (n : ℕ) (rho : ZMod 2) (h : n • rho = 0) : ZMod n →+ ZMod 2 :=
  ZMod.lift n ⟨zmultiplesHom (ZMod 2) rho,by change (n : ℤ) • rho = 0; rw [natCast_zsmul]; exact h⟩

private theorem sg16RotValueOne (n : ℕ) (rho : ZMod 2) (h : n • rho = 0) :
    sg16RotValue n rho h 1 = rho := by
  rw [← Int.cast_one]
  rw [sg16RotValue,ZMod.lift_coe]
  exact one_zsmul rho

def simpleGroupsExercise16DihedralHom (n : ℕ) (rho sigma : ZMod 2) (h : n • rho = 0) :
    DihedralGroup n →* Sg16Two where
  toFun x := Multiplicative.ofAdd (match x with
    | r i => sg16RotValue n rho h i
    | sr i => sigma + sg16RotValue n rho h i)
  map_one' := by change Multiplicative.ofAdd (sg16RotValue n rho h 0) = 1; rw [map_zero]; rfl
  map_mul' := by
    have neg (x : ZMod 2) : -x=x := (by decide : ∀ x : ZMod 2, -x=x) x
    have dbl (x : ZMod 2) : x+x=0 := (by decide : ∀ x : ZMod 2, x+x=0) x
    let a := sg16RotValue n rho h
    rintro (i | i) (j | j)
    · change Multiplicative.ofAdd (a (i+j)) = Multiplicative.ofAdd (a i+a j)
      rw [map_add]
    · change Multiplicative.ofAdd (sigma+a (j-i)) = Multiplicative.ofAdd (a i+(sigma+a j))
      rw [map_sub,sub_eq_add_neg,neg]
      congr 1
      ac_rfl
    · change Multiplicative.ofAdd (sigma+a (i+j)) = Multiplicative.ofAdd ((sigma+a i)+a j)
      have h := (congrArg (fun z : ZMod 2 => sigma+z) (map_add a i j)).trans
        (add_assoc sigma (a i) (a j)).symm
      exact congrArg Multiplicative.ofAdd h
    · change Multiplicative.ofAdd (a (j-i)) = Multiplicative.ofAdd ((sigma+a i)+(sigma+a j))
      rw [map_sub,sub_eq_add_neg,neg]
      congr 1
      calc
        _ = (sigma+sigma)+(a i+a j) := by rw [dbl,zero_add,add_comm]
        _ = _ := by ac_rfl

theorem simpleGroupsExercise16DihedralHomImages (n : ℕ) (rho sigma : ZMod 2) (h : n • rho=0) :
    simpleGroupsExercise16DihedralHom n rho sigma h (r 1) = Multiplicative.ofAdd rho ∧
    simpleGroupsExercise16DihedralHom n rho sigma h (sr 0) = Multiplicative.ofAdd sigma := by
  constructor
  · change Multiplicative.ofAdd (sg16RotValue n rho h 1) = _
    rw [sg16RotValueOne]
  · change Multiplicative.ofAdd (sigma+sg16RotValue n rho h 0) = _
    rw [map_zero,add_zero]

private theorem sg16MapsDetermined (n : ℕ) {Q : Type*} [Group Q] (f g : DihedralGroup n →* Q)
    (rEq : f (r 1)=g (r 1)) (sEq : f (sr 0)=g (sr 0)) : f=g := by
  have rots (a : ZMod n) : f (r a) = g (r a) := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
    rw [← r_one_zpow,map_zpow,map_zpow,rEq]
  apply MonoidHom.ext
  rintro (i|i)
  · exact rots i
  · have eq : sr i = sr 0 * r i := by rw [sr_mul_r,zero_add]
    rw [eq,map_mul,map_mul,sEq,rots]

private theorem sg16PairRel (n : ℕ) (f : DihedralGroup n →* Sg16Two) :
    n • (f (r 1)).toAdd = 0 := by
  have eq : (f (r 1))^n = 1 := by rw [← map_pow,r_one_pow_n,map_one]
  exact congrArg Multiplicative.toAdd eq

private lemma sg16TwoValues (x : Sg16Two) : x=1 ∨ x=sg16Bit :=
  (by decide : ∀ x : Sg16Two, x=1 ∨ x=sg16Bit) x

private theorem sg16SurjCriterion (n : ℕ) (f : DihedralGroup n →* Sg16Two) :
    Function.Surjective f ↔ ((f (r 1)).toAdd,(f (sr 0)).toAdd) ≠ (0,0) := by
  constructor
  · intro sf eq
    have oneR : f (r 1)=1 := congrArg (fun z : ZMod 2 × ZMod 2 => Multiplicative.ofAdd z.1) eq
    have oneS : f (sr 0)=1 := congrArg (fun z : ZMod 2 × ZMod 2 => Multiplicative.ofAdd z.2) eq
    have one : f=1 := sg16MapsDetermined n f 1 oneR oneS
    obtain ⟨x,hx⟩ := sf sg16Bit
    rw [one] at hx
    exact (by decide : (1 : Sg16Two) ≠ sg16Bit) hx
  · intro notBoth y
    rcases sg16TwoValues y with rfl | rfl
    · exact ⟨1,map_one f⟩
    · rcases sg16TwoValues (f (r 1)) with e | e
      · rcases sg16TwoValues (f (sr 0)) with e' | e'
        · exact (notBoth (Prod.ext (congrArg Multiplicative.toAdd e) (congrArg Multiplicative.toAdd e'))).elim
        · exact ⟨sr 0,e'⟩
      · exact ⟨r 1,e⟩

private abbrev Sg16Pairs (n : ℕ) :=
  {z : ZMod 2 × ZMod 2 // n • z.1 = 0 ∧ z ≠ (0,0)}

noncomputable def simpleGroupsExercise16HomParameters (n : ℕ) :
    Sg16Pairs n ≃ {f : DihedralGroup n →* Sg16Two // Function.Surjective f} := by
  let F : Sg16Pairs n → {f : DihedralGroup n →* Sg16Two // Function.Surjective f} := fun z =>
    ⟨simpleGroupsExercise16DihedralHom n z.val.1 z.val.2 z.property.1,by
      apply (sg16SurjCriterion n _).mpr
      rw [(simpleGroupsExercise16DihedralHomImages n _ _ _).1,(simpleGroupsExercise16DihedralHomImages n _ _ _).2]
      exact z.property.2⟩
  apply Equiv.ofBijective F
  constructor
  · intro a b eq
    have r := congrArg (fun q : {f : DihedralGroup n →* Sg16Two // Function.Surjective f} =>
      (q.val (r 1)).toAdd) eq
    have s := congrArg (fun q : {f : DihedralGroup n →* Sg16Two // Function.Surjective f} =>
      (q.val (sr 0)).toAdd) eq
    change ((F a).val (DihedralGroup.r 1)).toAdd = ((F b).val (DihedralGroup.r 1)).toAdd at r
    change ((F a).val (sr 0)).toAdd = ((F b).val (sr 0)).toAdd at s
    dsimp only [F] at r s
    rw [(simpleGroupsExercise16DihedralHomImages _ _ _ _).1,(simpleGroupsExercise16DihedralHomImages _ _ _ _).1] at r
    rw [(simpleGroupsExercise16DihedralHomImages _ _ _ _).2,(simpleGroupsExercise16DihedralHomImages _ _ _ _).2] at s
    exact Subtype.ext (Prod.ext r s)
  · rintro ⟨f,sf⟩
    let z : Sg16Pairs n := ⟨((f (r 1)).toAdd,(f (sr 0)).toAdd),sg16PairRel n f,(sg16SurjCriterion n f).mp sf⟩
    refine ⟨z,Subtype.ext (sg16MapsDetermined n _ f ?_ ?_)⟩
    · exact (simpleGroupsExercise16DihedralHomImages n _ _ _).1
    · exact (simpleGroupsExercise16DihedralHomImages n _ _ _).2

private theorem sg16PairsParity (n : ℕ) (r : ZMod 2) :
    n • r = 0 ↔ Even n ∨ r = 0 := by
  have vals : r=0 ∨ r=1 := (by decide : ∀ r : ZMod 2, r=0 ∨ r=1) r
  rcases vals with rfl | rfl
  · simp
  · rw [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]
    norm_num

theorem simpleGroupsExercise16ParametersCount (n : ℕ) : Nat.card (Sg16Pairs n) = if Even n then 3 else 1 := by
  by_cases en : Even n
  · have eq : Sg16Pairs n ≃ {z : ZMod 2 × ZMod 2 // z ≠ (0,0)} :=
      Equiv.subtypeEquivRight (fun z => by rw [sg16PairsParity]; simp [en])
    rw [Nat.card_congr eq,ite_eq_left en,Nat.card_eq_fintype_card]
    decide
  · let yes : Sg16Pairs n := ⟨(0,1),nsmul_zero _,by decide⟩
    have only (z : Sg16Pairs n) : z = yes := by
      have zero := ((sg16PairsParity n z.val.1).mp z.property.1).resolve_left en
      have vals := (by decide : ∀ r : ZMod 2, r=0 ∨ r=1) z.val.2
      have one := vals.resolve_left (fun e => z.property.2 (Prod.ext zero e))
      exact Subtype.ext (Prod.ext zero one)
    let : Unique (Sg16Pairs n) := ⟨⟨yes⟩,only⟩
    rw [ite_eq_right en,Nat.card_unique]

end DihedralTwoQuotients

end

section

open Subgroup DihedralGroup

section DihedralMaximalNormal

private abbrev sg16Rotations (n : ℕ) := zpowers (r 1 : DihedralGroup n)

private theorem sg16RotationsKer (n : ℕ) :
    (simpleGroupsExercise16DihedralHom n 0 1 (nsmul_zero n)).ker = sg16Rotations n := by
  have rotZero (i : ZMod n) : sg16RotValue n 0 (nsmul_zero n) i = 0 := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
    rw [sg16RotValue,ZMod.lift_coe]
    exact zsmul_zero _
  ext x
  cases x with
  | r i =>
    have rot : r i ∈ sg16Rotations n := by
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
      exact ⟨k,r_one_zpow k⟩
    exact iff_of_true (congrArg Multiplicative.ofAdd (rotZero i)) rot
  | sr i =>
    have rot : sr i ∉ sg16Rotations n := by
      rintro ⟨k,e⟩
      change (r 1 : DihedralGroup n)^k = sr i at e
      rw [r_one_zpow] at e
      cases e
    have no : sr i ∉ (simpleGroupsExercise16DihedralHom n 0 1 (nsmul_zero n)).ker := by
      change Multiplicative.ofAdd (1+sg16RotValue n 0 _ i) ≠ 1
      rw [rotZero,add_zero]
      decide
    exact iff_of_false no rot

private theorem sg16RotationsIndex (n : ℕ) : (sg16Rotations n).index = 2 := by
  let f := simpleGroupsExercise16DihedralHom n 0 1 (nsmul_zero n)
  have onto : Function.Surjective f :=
    (sg16SurjCriterion n f).mpr (by
      change (((simpleGroupsExercise16DihedralHom n 0 1 _ (r 1)).toAdd),((simpleGroupsExercise16DihedralHom n 0 1 _ (sr 0)).toAdd)) ≠ _
      rw [(simpleGroupsExercise16DihedralHomImages n 0 1 _).1,(simpleGroupsExercise16DihedralHomImages n 0 1 _).2]
      decide)
  rw [← sg16RotationsKer]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f onto).toEquiv).trans (Nat.card_zmod 2)

private theorem sg16MaxNormalFromTwo {G : Type*} [Group G] (M : Subgroup G) (idx : M.index = 2) :
    MaximalNormal M := by
  let : M.Normal := normal_of_index_eq_two idx
  have co : IsCoatom M := Subgroup.isCoatom_of_index_prime (idx ▸ Nat.prime_two)
  refine ⟨inferInstance,co.ne_top,fun L _ le => ?_⟩
  rcases eq_or_lt_of_le le with h | h
  · exact Or.inl h.symm
  · exact Or.inr (co.2 L h)

theorem simpleGroupsExercise16MaximalNormalsExactlyIndexTwo (n : ℕ) (M : Subgroup (DihedralGroup n)) :
    MaximalNormal M ↔ M.index = 2 := by
  constructor
  · intro hm
    let : M.Normal := hm.1
    let pi := QuotientGroup.mk' M
    let J := (sg16Rotations n).map pi
    have normalRot : (sg16Rotations n).Normal := normal_of_index_eq_two (sg16RotationsIndex n)
    have simple := (maximalNormalIffSimpleQuotient M).mp hm
    have normJ : J.Normal := normalRot.map pi (QuotientGroup.mk'_surjective M)
    rcases simple.2 J normJ with trivial | onto
    · have R : sg16Rotations n ≤ M := by
        intro x hx
        have m : pi x ∈ J := ⟨x,hx,rfl⟩
        exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp (trivial ▸ m))
      have co := Subgroup.isCoatom_of_index_prime (show (sg16Rotations n).index.Prime from
        by rw [sg16RotationsIndex]; exact Nat.prime_two)
      rcases eq_or_lt_of_le R with equal | lt
      · rw [← equal,sg16RotationsIndex]
      · exact (hm.2.1 (co.2 M lt)).elim
    · have gen : zpowers (pi (r 1)) = ⊤ := by
        rw [← MonoidHom.map_zpowers]
        exact onto
      let : IsCyclic (DihedralGroup n ⧸ M) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,gen⟩
      have comm := (IsCyclic.isMulCommutative (α := DihedralGroup n ⧸ M)).is_comm.comm
      have rel : (sr 0 : DihedralGroup n)*r 1*(sr 0)⁻¹ = (r 1)⁻¹ := by simp
      have image := congrArg pi rel
      simp only [map_mul,map_inv] at image
      rw [comm (pi (sr 0)) (pi (r 1)),mul_inv_cancel_right] at image
      have sq : (pi (r 1))^2 = 1 := by
        rw [pow_two]
        exact (congrArg (fun y => pi (r 1)*y) image).trans (mul_inv_cancel _)
      have div := orderOf_dvd_iff_pow_eq_one.mpr sq
      rw [orderOf_eq_card_of_zpowers_eq_top gen] at div
      change M.index ∣ 2 at div
      exact ((Nat.dvd_prime Nat.prime_two).mp div).resolve_left
        (fun one => hm.2.1 (Subgroup.index_eq_one.mp one))
  · exact sg16MaxNormalFromTwo M

private noncomputable def sg16IndexKernels (n : ℕ) :
    {f : DihedralGroup n →* Sg16Two // Function.Surjective f} ≃
      {M : Subgroup (DihedralGroup n) // M.index = 2} := by
  let F : {f : DihedralGroup n →* Sg16Two // Function.Surjective f} →
      {M : Subgroup (DihedralGroup n) // M.index = 2} := fun f =>
    ⟨f.val.ker,(Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.val f.property).toEquiv).trans (Nat.card_zmod 2)⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨f,sf⟩ ⟨g,sg⟩ eq
    have same : f.ker = g.ker := congrArg Subtype.val eq
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have zero : f x = 1 ↔ g x = 1 := by
      change x ∈ f.ker ↔ x ∈ g.ker
      rw [same]
    rcases sg16TwoValues (f x) with a | b
    · exact a.trans ((zero.mp a).symm)
    · rcases sg16TwoValues (g x) with c | d
      · exact ((by decide : (sg16Bit : Sg16Two) ≠ 1) (b.symm.trans (zero.mpr c))).elim
      · exact b.trans d.symm
  · rintro ⟨M,idx⟩
    let : M.Normal := normal_of_index_eq_two idx
    let e : (DihedralGroup n ⧸ M) ≃* Sg16Two := mulEquivOfPrimeCardEq idx (Nat.card_zmod 2)
    let f := e.toMonoidHom.comp (QuotientGroup.mk' M)
    refine ⟨⟨f,e.surjective.comp (QuotientGroup.mk'_surjective M)⟩,Subtype.ext ?_⟩
    ext x
    change e (QuotientGroup.mk x) = 1 ↔ x ∈ M
    rw [← e.map_one, e.injective.eq_iff,QuotientGroup.eq_one_iff]

theorem simpleGroupsExercise16CountMaximals (n : ℕ) :
    Nat.card {M : Subgroup (DihedralGroup n) // MaximalNormal M} = if Even n then 3 else 1 := by
  let e1 : {M : Subgroup (DihedralGroup n) // MaximalNormal M} ≃
      {M : Subgroup (DihedralGroup n) // M.index = 2} :=
    Equiv.subtypeEquivRight (simpleGroupsExercise16MaximalNormalsExactlyIndexTwo n)
  exact (Nat.card_congr (e1.trans ((sg16IndexKernels n).symm.trans
    (simpleGroupsExercise16HomParameters n).symm))).trans (simpleGroupsExercise16ParametersCount n)

theorem simpleGroupsExercise16AllSimpleQuotientsTwo (n : ℕ) (M : Subgroup (DihedralGroup n))
    [M.Normal] (simple : SimpleByNormals (DihedralGroup n ⧸ M)) :
    Nonempty ((DihedralGroup n ⧸ M) ≃* Sg16Two) := by
  have max := (maximalNormalIffSimpleQuotient M).mpr simple
  exact ⟨mulEquivOfPrimeCardEq ((simpleGroupsExercise16MaximalNormalsExactlyIndexTwo n M).mp max)
    (Nat.card_zmod 2)⟩

end DihedralMaximalNormal

end

section

section Exercise16ExplicitKernels
open Subgroup DihedralGroup

private theorem sg16EvensLift (n : ℕ) (even : Even n) (i : ZMod n) :
    sg16RotValue n 1 ((sg16PairsParity n 1).mpr (Or.inl even)) i = 0 →
    r i ∈ zpowers ((r 1 : DihedralGroup n)^2) := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
  rw [sg16RotValue,ZMod.lift_coe]
  change k • (1 : ZMod 2) = 0 → _
  rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ⟨j,rfl⟩
  refine ⟨j,?_⟩
  change ((r 1 : DihedralGroup n)^2)^j = _
  rw [← zpow_natCast,← zpow_mul,r_one_zpow]

private theorem sg16EvenKernel (n : ℕ) (even : Even n) (b : ZMod 2) (j : ZMod n)
    (hj : sg16RotValue n 1 ((sg16PairsParity n 1).mpr (Or.inl even)) j = b) :
    (simpleGroupsExercise16DihedralHom n 1 b ((sg16PairsParity n 1).mpr (Or.inl even))).ker =
      closure ({(r 1 : DihedralGroup n)^2,sr j} : Set (DihedralGroup n)) := by
  let h := (sg16PairsParity n 1).mpr (Or.inl even)
  let f := simpleGroupsExercise16DihedralHom n 1 b h
  let L := closure ({(r 1 : DihedralGroup n)^2,sr j} : Set (DihedralGroup n))
  have square : (r 1 : DihedralGroup n)^2 ∈ f.ker := by
    change f ((r 1 : DihedralGroup n)^2) = 1
    rw [map_pow,(simpleGroupsExercise16DihedralHomImages n 1 b h).1]
    decide
  have dbl : b+b=0 := (by decide : ∀ b : ZMod 2, b+b=0) b
  have reflected : sr j ∈ f.ker := by
    change Multiplicative.ofAdd (b+sg16RotValue n 1 h j) = 1
    rw [hj,dbl]
    rfl
  have rotations : zpowers ((r 1 : DihedralGroup n)^2) ≤ L :=
    zpowers_le.mpr (subset_closure (by simp))
  change f.ker = L
  apply le_antisymm _ (closure_le _ |>.mpr ?_)
  · rintro (i|i) ki
    · exact rotations (sg16EvensLift n even i (congrArg Multiplicative.toAdd ki))
    · have value : b+sg16RotValue n 1 h i=0 := congrArg Multiplicative.toAdd ki
      have neg : -b=b := (by decide : ∀ z : ZMod 2, -z=z) b
      have e : sg16RotValue n 1 h (i-j)=0 := by
        rw [map_sub,hj,sub_eq_add_neg,neg,add_comm]
        exact value
      have eq : (sr j : DihedralGroup n) * r (i-j) = sr i := by
        rw [sr_mul_r,add_comm,sub_add_cancel]
      exact eq ▸ L.mul_mem (subset_closure (by simp)) (rotations (sg16EvensLift n even _ e))
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact square
    · exact reflected

theorem simpleGroupsExercise16ThreeKernels (n : ℕ) (even : Even n) :
    let h := (sg16PairsParity n 1).mpr (Or.inl even)
    (simpleGroupsExercise16DihedralHom n 0 1 (nsmul_zero n)).ker = sg16Rotations n ∧
    (simpleGroupsExercise16DihedralHom n 1 0 h).ker =
      closure ({(r 1 : DihedralGroup n)^2,sr 0} : Set (DihedralGroup n)) ∧
    (simpleGroupsExercise16DihedralHom n 1 1 h).ker =
      closure ({(r 1 : DihedralGroup n)^2,r 1 * sr 0} : Set (DihedralGroup n)) := by
  intro h
  refine ⟨sg16RotationsKer n,sg16EvenKernel n even 0 0 (map_zero _),?_⟩
  rw [r_mul_sr,zero_sub]
  apply sg16EvenKernel n even 1 (-1)
  rw [map_neg,sg16RotValueOne]
  decide

theorem simpleGroupsExercise16FirstEight :
    List.ofFn (fun i : Fin 8 =>
      Nat.card {M : Subgroup (DihedralGroup (i.val+1)) // MaximalNormal M}) =
      [1,3,1,3,1,3,1,3] := by
  simp only [simpleGroupsExercise16CountMaximals]
  decide

end Exercise16ExplicitKernels

end

section

open Subgroup
open scoped Pointwise

section MinimalIteratedMaximalNormal

private theorem sg13ProductQuotientsOnto {G : Type*} [Group G] (K L : Subgroup G)
    [K.Normal] [L.Normal] (whole : K ⊔ L = ⊤) :
    Function.Surjective ((QuotientGroup.mk' K).prod (QuotientGroup.mk' L)) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  have n : L ≤ normalizer (K : Set G) := by rw [normalizer_eq_top]; exact le_top
  have sets := coe_mul_of_right_le_normalizer_left K L n
  rw [whole,Subgroup.coe_top] at sets
  have h : a⁻¹*b ∈ (K : Set G) * (L : Set G) := sets ▸ Set.mem_univ _
  obtain ⟨k,hk,l,hl,eq⟩ := Set.mem_mul.mp h
  have step : a*k = b*l⁻¹ := by
    calc
      _ = a*(k*l)*l⁻¹ := by group
      _ = _ := by rw [eq]; group
  refine ⟨a*k,Prod.ext ?_ ?_⟩
  · change (QuotientGroup.mk (a*k) : G ⧸ K) = QuotientGroup.mk a
    rw [QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff k).mpr hk,mul_one]
  · change (QuotientGroup.mk (a*k) : G ⧸ L) = QuotientGroup.mk b
    rw [step,QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff l⁻¹).mpr (L.inv_mem hl),mul_one]

private theorem sg13BigEnough {G : Type*} [Group G] [Finite G] (K L : Subgroup G)
    (hk : MaximalNormal K) (hl : MaximalNormal L) (different : K ≠ L) : 4 ≤ Nat.card G := by
  let : K.Normal := hk.1
  let : L.Normal := hl.1
  let : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hk.2.1
  let : Nontrivial (G ⧸ L) := QuotientGroup.nontrivial_iff.mpr hl.2.1
  have low := Nat.mul_le_mul (Finite.one_lt_card (α := G ⧸ K)) (Finite.one_lt_card (α := G ⧸ L))
  have card := Nat.card_le_card_of_surjective _ (sg13ProductQuotientsOnto K L
    (sg12DistinctMaximalNormalMultiply hk hl different))
  rw [Nat.card_prod] at card
  exact low.trans card

private theorem sg13SquareAllOfFourNotCyclic {G : Type*} [Group G]
    (card : Nat.card G = 4) (nocyc : ¬ IsCyclic G) (x : G) : x^2=1 := by
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have div := orderOf_dvd_natCard x
  rw [card] at div
  have test : ∀ i : Fin 5, i.val ∣ 4 → i.val ∣ 2 ∨ i.val=4 := by decide
  rcases test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ div with h | h
  · exact orderOf_dvd_iff_pow_eq_one.mp h
  · exact (nocyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,h.trans card.symm⟩)).elim

private theorem sg13CyclicFourMaximalsEqual {G : Type*} [Group G] [IsCyclic G] (card : Nat.card G = 4)
    (K L : Subgroup G) (hk : MaximalNormal K) (hl : MaximalNormal L) : K=L := by
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [card]; decide)
  let H := zpowers x
  have hH : Nat.card H=2 := (Nat.card_zpowers x).trans hx
  have hProper : H ≠ ⊤ := by intro e; rw [e,Subgroup.card_top,card] at hH; omega
  have hNormal : H.Normal := by
    let : CommGroup G := IsCyclic.commGroup
    infer_instance
  have hBot : H ≠ ⊥ := by intro e; rw [e,Subgroup.card_bot] at hH; omega
  have key (U : Subgroup G) (hu : MaximalNormal U) : Nat.card U = 2 := by
    have d := U.card_subgroup_dvd_card
    rw [card] at d
    have test : ∀ i : Fin 5, i.val ∣ 4 → i.val=1 ∨ i.val=2 ∨ i.val=4 := by decide
    rcases (show Nat.card U=1 ∨ Nat.card U=2 ∨ Nat.card U=4 from
        test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d) with sz | sz | sz
    · have bot := Subgroup.card_eq_one.mp sz
      have inc : U ≤ H := bot.symm ▸ bot_le
      exact False.elim (hBot ((hu.2.2 H hNormal inc).resolve_right hProper |>.trans bot))
    · exact sz
    · exact False.elim (hu.2.1 (U.eq_top_of_card_eq (sz.trans card.symm)))
  exact IsCyclic.subgroup_eq_iff_card_eq.mpr ((key K hk).trans (key L hl).symm)

private theorem sg13MapTwoSquares {G : Type*} [Group G] (card : Nat.card G = 2) (x : G) : x^2=1 := by
  rw [← card]
  exact pow_card_eq_one'

private theorem sg13TwoValuesWithOne {G : Type*} [Group G] (card : Nat.card G = 2)
    (a : G) (ha : a ≠ 1) (x : G) : x=1 ∨ x=a := by
  classical
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  let : Fintype G := Fintype.ofFinite G
  have cv : Fintype.card G=2 := Nat.card_eq_fintype_card.symm.trans card
  have all : ({1,a} : Finset G) = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_insert_of_notMem (by simpa using ha.symm),Finset.card_singleton,cv])
  have mem : x ∈ ({1,a} : Finset G) := all.symm ▸ Finset.mem_univ x
  simpa using mem

private theorem sg13SquareInIndexTwo {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (idx : H.index=2) (x : G) :
    x^2 ∈ H := by
  have sq := sg13MapTwoSquares idx (QuotientGroup.mk x : G ⧸ H)
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff] at sq
  exact sq

private theorem sg13CommFromSquares {G : Type*} [Group G] (sq : ∀ x : G, x^2=1) (x y : G) :
    x*y=y*x := by
  have inv (x : G) : x⁻¹=x := ((mul_eq_one_iff_eq_inv).mp (by simpa only [pow_two] using sq x)).symm
  calc
    _ = (x*y)⁻¹ := (inv (x*y)).symm
    _ = y⁻¹*x⁻¹ := mul_inv_rev _ _
    _ = _ := by rw [inv x,inv y]

private theorem sg13FixedCentralInEight {G : Type*} [Group G] [Finite G] (M : Subgroup G) [M.Normal]
    (four : Nat.card M = 4) (idx : M.index=2) (sq : ∀ x : M, x^2=1) :
    ∃ a : M, a ≠ 1 ∧ a.val ∈ center G := by
  classical
  obtain ⟨g,_,notM⟩ := not_le_iff_exists_mem_notMem.mp (fun h => (by
    intro e
    rw [e,Subgroup.index_top] at idx
    omega : M ≠ ⊤) (top_unique h))
  let conj : MulAut M := MulAut.conjNormal g
  have twice : conj * conj = 1 := by
    rw [← map_mul,← pow_two]
    let m : M := ⟨g^2,sg13SquareInIndexTwo M idx g⟩
    change MulAut.conjNormal (m : G) = 1
    rw [MulAut.conjNormal_val]
    exact MulEquiv.ext (fun x => by
      change m*x*m⁻¹=x
      rw [sg13CommFromSquares sq m x,mul_inv_cancel_right])
  let X := {x : M // x ≠ 1}
  let perm : Equiv.Perm X := conj.toEquiv.subtypeEquiv (fun x => by
    change x ≠ 1 ↔ conj x ≠ 1
    exact ⟨fun nx h => nx (conj.injective (h.trans (map_one conj).symm)),
      fun hn h => hn (h.symm ▸ map_one conj)⟩)
  have p2 : perm ^ (2 ^ 1 : ℕ) = 1 := by
    apply Equiv.ext
    intro x
    have e : conj (conj x.val) = x.val := DFunLike.congr_fun twice x.val
    exact Subtype.ext e
  let : Fintype M := Fintype.ofFinite M
  have sizeX : Fintype.card X=3 := by
    have equiv : X ≃ (Finset.univ.erase (1 : M) : Finset M) :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    rw [Fintype.card_congr equiv,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,← Nat.card_eq_fintype_card,four]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have not2 : ¬ 2 ∣ Fintype.card X := by rw [sizeX]; decide
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) not2 p2
  have ag : g*(a.val : G)*g⁻¹ = a.val := by
    exact congrArg (fun t : X => (t.val : G)) ha
  have commuteG : g*(a.val : G)=(a.val : G)*g := by
    calc
      _ = (g*(a.val : G)*g⁻¹)*g := by group
      _ = _ := by rw [ag]
  refine ⟨a.val,a.property,Subgroup.mem_center_iff.mpr (fun x => ?_)⟩
  have notGone : (QuotientGroup.mk g : G ⧸ M) ≠ 1 := fun e => notM ((QuotientGroup.eq_one_iff g).mp e)
  rcases sg13TwoValuesWithOne idx (QuotientGroup.mk g : G ⧸ M) notGone (QuotientGroup.mk x) with e | e
  · have xM : x ∈ M := (QuotientGroup.eq_one_iff x).mp e
    exact congrArg Subtype.val (sg13CommFromSquares sq (⟨x,xM⟩ : M) a.val)
  · have xm : g⁻¹*x ∈ M := QuotientGroup.eq.mp e.symm
    have comm : (g⁻¹*x)*(a.val : G) = (a.val : G)*(g⁻¹*x) :=
      congrArg Subtype.val (sg13CommFromSquares sq (⟨g⁻¹*x,xm⟩ : M) a.val)
    calc
      x*(a.val : G) = g*((g⁻¹*x)*(a.val : G)) := by group
      _ = g*((a.val : G)*(g⁻¹*x)) := by rw [comm]
      _ = (g*(a.val : G))*(g⁻¹*x) := by group
      _ = (a.val : G)*x := by rw [commuteG]; group

private theorem sg13OrderFourFromSquares {G : Type*} [Group G] (x : G)
    (sq : x^2 ≠ 1) (four : x^4=1) : orderOf x = 4 := by
  have d := orderOf_dvd_iff_pow_eq_one.mpr four
  have test : ∀ i : Fin 5, i.val ∣ 4 → i.val ∣ 2 ∨ i.val=4 := by decide
  exact (test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d).resolve_left
    (fun h => sq (orderOf_dvd_iff_pow_eq_one.mp h))

private theorem sg13EightCannotHaveUnique {G : Type*} [Group G] [Finite G] (M : Subgroup G)
    (hm : MaximalNormal M) (four : Nat.card M = 4) (idx : M.index = 2)
    (nocyc : ¬ IsCyclic M) (only : ∀ L : Subgroup G, MaximalNormal L → L=M) : False := by
  let : M.Normal := hm.1
  have sq := sg13SquareAllOfFourNotCyclic four nocyc
  obtain ⟨a,ha,central⟩ := sg13FixedCentralInEight M four idx sq
  let Z := zpowers (a : G)
  have oa : orderOf a = 2 := orderOf_eq_prime (p := 2) (sq a) ha
  have aG := (orderOf_injective M.subtype Subtype.val_injective a).trans oa
  have zcard : Nat.card Z=2 := (Nat.card_zpowers _).trans aG
  let : Z.Normal := normal_of_le_center (zpowers_le.mpr central)
  have gcard : Nat.card G=8 := by have v := M.index_mul_card; rw [idx,four] at v; exact v.symm
  have qcard : Nat.card (G ⧸ Z)=4 := by rw [← index_eq_card,index_eq_card_div,gcard,zcard]
  by_cases cyclic : IsCyclic (G ⧸ Z)
  · obtain ⟨q,hq⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyclic
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    rw [qcard] at hq
    have hsq : h^2 ≠ 1 := by
      intro one
      have image : (QuotientGroup.mk h : G ⧸ Z)^2 = 1 := by rw [← QuotientGroup.mk_pow,one]; rfl
      have div := orderOf_dvd_iff_pow_eq_one.mpr image
      rw [hq] at div
      exact (by decide : ¬4∣2) div
    have h2M := sg13SquareInIndexTwo M idx h
    have h4 : h^4=1 := by
      rw [show (4 : ℕ)=2*2 by decide,pow_mul]
      exact congrArg Subtype.val (sq ⟨h^2,h2M⟩)
    let L := zpowers h
    have lcard : Nat.card L=4 := (Nat.card_zpowers h).trans (sg13OrderFourFromSquares h hsq h4)
    have lIdx : L.index=2 := by rw [index_eq_card_div,gcard,lcard]
    have eq := only L (sg16MaxNormalFromTwo L lIdx)
    have hm' : h ∈ M := eq ▸ mem_zpowers _
    exact hsq (congrArg Subtype.val (sq ⟨h,hm'⟩))
  · let Q := G ⧸ Z
    let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card (G ⧸ Z) by omega)
    obtain ⟨x,hx⟩ := exists_ne (1 : Q)
    let X := zpowers x
    have cardX : Nat.card X=2 := (Nat.card_zpowers x).trans
      (orderOf_eq_prime (p := 2) (sg13SquareAllOfFourNotCyclic qcard cyclic x) hx)
    have Xproper : ¬ (⊤ : Subgroup Q) ≤ X := fun le => by
      rw [top_unique le,Subgroup.card_top,qcard] at cardX
      omega
    obtain ⟨y,_,ny⟩ := not_le_iff_exists_mem_notMem.mp Xproper
    have hy : y ≠ 1 := fun e => ny (e.symm ▸ one_mem _)
    let Y := zpowers y
    have cardY : Nat.card Y=2 := (Nat.card_zpowers y).trans
      (orderOf_eq_prime (p := 2) (sg13SquareAllOfFourNotCyclic qcard cyclic y) hy)
    let p := QuotientGroup.mk' Z
    have Xidx : X.index=2 := by rw [index_eq_card_div,qcard,cardX]
    have Yidx : Y.index=2 := by rw [index_eq_card_div,qcard,cardY]
    have xi : (X.comap p).index=2 := by rwa [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z)]
    have yi : (Y.comap p).index=2 := by rwa [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z)]
    have e := (only _ (sg16MaxNormalFromTwo _ xi)).trans (only _ (sg16MaxNormalFromTwo _ yi)).symm
    have image := congrArg (fun T => T.map p) e
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z),
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z)] at image
    exact ny (image.symm ▸ mem_zpowers _)

theorem simpleGroupsExercise13NoSmallerIteratedWitness {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hm : MaximalNormal M) (only : ∀ L : Subgroup G, MaximalNormal L → L=M)
    (K L : Subgroup M) (hk : MaximalNormal K) (hl : MaximalNormal L) (ne : K ≠ L) :
    12 ≤ Nat.card G := by
  by_contra! lt
  have m4 := sg13BigEnough K L hk hl ne
  have fac := M.index_mul_card
  have mi : 2 ≤ M.index := M.one_lt_index_of_ne_top hm.2.1
  have ih : M.index=2 := by
    by_contra neq
    have lower := Nat.mul_le_mul (show 3 ≤ M.index by omega) m4
    rw [fac] at lower
    omega
  have opt : Nat.card M = 4 ∨ Nat.card M = 5 := by rw [ih] at fac; omega
  rcases opt with four | five
  · have notcyc : ¬ IsCyclic M := fun c =>
      have := c
      ne (sg13CyclicFourMaximalsEqual four K L hk hl)
    exact sg13EightCannotHaveUnique M hm four ih notcyc only
  · have small (U : Subgroup M) (hu : MaximalNormal U) : U=⊥ := by
      have div := U.card_subgroup_dvd_card
      rw [five] at div
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp div with h | h
      · exact Subgroup.card_eq_one.mp h
      · exact (hu.2.1 (U.eq_top_of_card_eq (h.trans five.symm))).elim
    exact ne ((small K hk).trans (small L hl).symm)

end MinimalIteratedMaximalNormal

end

section

section Exercise13Alternating
open Subgroup
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups

private abbrev Sg13A4 := alternatingGroup (Fin 4)
private abbrev sg13A4K := characteristicA4Klein
private abbrev sg13Swap (i j : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap i j
private def sg13a : Sg13A4 := ⟨sg13Swap 0 1 * sg13Swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def sg13b : Sg13A4 := ⟨sg13Swap 0 2 * sg13Swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def sg13c : Sg13A4 := ⟨sg13Swap 0 1 * sg13Swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def sg13A4Carrier : Finset Sg13A4 := {1,sg13a,sg13b,sg13a*sg13b}

private theorem sg13KMem (x : Sg13A4) : x ∈ sg13A4K ↔ x ∈ sg13A4Carrier := by
  have product : sg13a * sg13b = (⟨sg13Swap 0 3 * sg13Swap 1 2,
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ : Sg13A4) := by decide
  unfold sg13A4Carrier
  rw [product]
  rfl

private theorem sg13KCard : Nat.card sg13A4K = 4 := by
  have e : (sg13A4K : Set Sg13A4) = sg13A4Carrier := Set.ext sg13KMem
  change Nat.card ↥(sg13A4K : Set Sg13A4) = 4
  rw [Nat.card_coe_set_eq,e,Set.ncard_coe_finset]
  decide

private theorem sg13AKIndex : sg13A4K.index = 3 := by
  have eq := sg13A4K.card_mul_index
  rw [sg13KCard, show Nat.card Sg13A4 = 12 from Nat.card_eq_fintype_card.trans (by decide)] at eq
  omega

private def sg13A : sg13A4K := ⟨sg13a,(sg13KMem _).mpr (by decide)⟩
private def sg13B : sg13A4K := ⟨sg13b,(sg13KMem _).mpr (by decide)⟩
private def sg13AB : sg13A4K := sg13A * sg13B

private theorem sg13OrderTwo {z : sg13A4K} (ne : (z : Sg13A4) ≠ 1)
    (sq : (z : Sg13A4)^2 = 1) : orderOf z = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_iff.mpr ⟨Subtype.ext sq,fun e => ne (congrArg Subtype.val e)⟩

private theorem sg13Line {z : sg13A4K} (ord : orderOf z = 2) :
    MaximalNormal (zpowers z) := by
  have card : Nat.card (zpowers z) = 2 := (Nat.card_zpowers z).trans ord
  have idx : (zpowers z).index = 2 := by
    have e := (zpowers z).card_mul_index
    rw [sg13KCard,card] at e
    omega
  have co : IsCoatom (zpowers z) := isCoatom_of_index_prime (idx ▸ Nat.prime_two)
  refine ⟨normal_of_index_eq_two idx,co.ne_top,fun L _ le => ?_⟩
  exact (eq_or_lt_of_le le).imp Eq.symm (co.2 L)

private theorem sg13LineNotNormal {z : sg13A4K} (ord : orderOf z = 2)
    (bad : sg13c * (z : Sg13A4) * sg13c⁻¹ ≠ 1 ∧ sg13c * (z : Sg13A4) * sg13c⁻¹ ≠ z) :
    ¬ ((zpowers z).map sg13A4K.subtype).Normal := by
  rw [MonoidHom.map_zpowers]
  intro hn
  obtain ⟨k,e⟩ := hn.conj_mem _ (mem_zpowers _) sg13c
  have eqord : orderOf (z : Sg13A4) = 2 :=
    (orderOf_injective sg13A4K.subtype Subtype.coe_injective z).trans ord
  have poweq := zpow_mod_orderOf (z : Sg13A4) k
  rw [eqord] at poweq
  have e0 : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg _ (by decide)
  have e2 : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos _ (by decide)
  have cases : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
  change (z : Sg13A4)^k = sg13c * (z : Sg13A4) * sg13c⁻¹ at e
  rw [← poweq] at e
  change (z : Sg13A4) ^ (k % (2 : ℤ)) = sg13c * (z : Sg13A4) * sg13c⁻¹ at e
  rcases cases with h|h
  · rw [h,zpow_zero] at e
    exact bad.1 e.symm
  · rw [h,zpow_one] at e
    exact bad.2 e.symm

theorem simpleGroupsExercise13A4Witness :
    sg13A4K.index = 3 ∧ MaximalNormal sg13A4K ∧
    (∀ M : Subgroup Sg13A4, MaximalNormal M → M = sg13A4K) ∧
    (∀ L : Subgroup sg13A4K, MaximalNormal L ↔
      L = zpowers sg13A ∨ L = zpowers sg13B ∨ L = zpowers sg13AB) ∧
    (∀ L : Subgroup sg13A4K, MaximalNormal L → ¬ (L.map sg13A4K.subtype).Normal) ∧
    sg13c*sg13a*sg13c⁻¹ = sg13a*sg13b ∧
    sg13c*(sg13a*sg13b)*sg13c⁻¹ = sg13b ∧ sg13c*sg13b*sg13c⁻¹ = sg13a := by
  have char := characteristicA4KleinAndConjugation.1
  let normal : sg13A4K.Normal := by let := char; infer_instance
  have co : IsCoatom sg13A4K := isCoatom_of_index_prime (sg13AKIndex ▸ Nat.prime_three)
  have bot : (⊥ : Subgroup Sg13A4) < sg13A4K := by
    apply bot_lt_iff_ne_bot.mpr
    intro e
    have size := sg13KCard
    rw [e, Subgroup.card_bot] at size
    omega
  have oa : orderOf sg13A = 2 := sg13OrderTwo (by decide) (by decide)
  have ob : orderOf sg13B = 2 := sg13OrderTwo (by decide) (by decide)
  have oc : orderOf sg13AB = 2 := sg13OrderTwo (by decide) (by decide)
  have classify (L : Subgroup sg13A4K) : MaximalNormal L ↔
      L = zpowers sg13A ∨ L = zpowers sg13B ∨ L = zpowers sg13AB := by
    constructor
    · intro ml
      have nbot : L ≠ ⊥ := by
        intro e
        exact (sg13Line oa).2.1 ((ml.2.2 _ (sg13Line oa).1 (e ▸ bot_le)).resolve_left
          (by
            intro eq
            have size := (Nat.card_zpowers sg13A).trans oa
            rw [eq, e, Subgroup.card_bot] at size
            omega))
      obtain ⟨⟨z,hz⟩,hz1⟩ := L.ne_bot_iff_exists_ne_one.mp nbot
      have carrier := (sg13KMem (z : Sg13A4)).mp z.property
      simp only [sg13A4Carrier,Finset.mem_insert,Finset.mem_singleton] at carrier
      have identify (u : sg13A4K) (ou : orderOf u = 2) (eu : (z : Sg13A4) = u) :
          L = zpowers u := by
        have le : zpowers u ≤ L := zpowers_le.mpr (show u ∈ L from (Subtype.ext eu : z=u) ▸ hz)
        let co' : IsCoatom (zpowers u) :=
          isCoatom_of_index_prime (show (zpowers u).index.Prime from by
            have ec := (zpowers u).card_mul_index
            rw [sg13KCard,(Nat.card_zpowers u).trans ou] at ec
            rw [show (zpowers u).index = 2 by omega]
            exact Nat.prime_two)
        exact (eq_or_lt_of_le le).elim Eq.symm (fun lt => (ml.2.1 (co'.2 L lt)).elim)
      rcases carrier with one|a|b|ab
      · exact (hz1 (Subtype.ext (Subtype.ext one))).elim
      · exact Or.inl (identify _ oa a)
      · exact Or.inr (Or.inl (identify _ ob b))
      · exact Or.inr (Or.inr (identify _ oc ab))
    · rintro (rfl|rfl|rfl)
      · exact sg13Line oa
      · exact sg13Line ob
      · exact sg13Line oc
  refine ⟨sg13AKIndex,⟨normal,co.ne_top,fun L _ le => (eq_or_lt_of_le le).imp Eq.symm
    (co.2 L)⟩,?_,classify,?_,by decide,by decide,by decide⟩
  · intro M mm
    rcases (characteristicA4Types M).1.mp mm.1 with h|h|h
    · rcases mm.2.2 sg13A4K normal (h ▸ bot_le) with e|e
      · exact (bot.ne (h.symm.trans e.symm)).elim
      · exact (co.ne_top e).elim
    · exact h
    · exact (mm.2.1 h).elim
  · intro L ml
    rcases (classify L).mp ml with rfl|rfl|rfl
    · exact sg13LineNotNormal oa (by decide)
    · exact sg13LineNotNormal ob (by decide)
    · exact sg13LineNotNormal oc (by decide)

end Exercise13Alternating

end

section

section PrimeIndexLinearAlgebra

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

private noncomputable def sg17Coefficient {ι : Type*} (b : Module.Basis ι (ZMod p) V) (i : ι) :
    V →+ ZMod p := (b.coord i).toAddMonoidHom

private theorem sg17CoefficientOnBasis {ι : Type*} (b : Module.Basis ι (ZMod p) V) (i : ι) :
    sg17Coefficient b i (b i) = 1 := by
  classical
  simp [sg17Coefficient,Module.Basis.coord_apply]

private theorem sg17CoefficientOnOtherBasis {ι : Type*} (b : Module.Basis ι (ZMod p) V)
    {i j : ι} (h : i ≠ j) : sg17Coefficient b i (b j) = 0 := by
  classical
  simp [sg17Coefficient,Module.Basis.coord_apply,h]

private theorem sg17CoefficientOnto {ι : Type*} (b : Module.Basis ι (ZMod p) V) (i : ι) :
    Function.Surjective (sg17Coefficient b i) := by
  intro t
  refine ⟨t • b i,?_⟩
  change b.coord i (t • b i) = t
  rw [map_smul]
  change t * sg17Coefficient b i (b i) = t
  rw [sg17CoefficientOnBasis,mul_one]

private theorem sg17CoefficientKernelIndex {ι : Type*} (b : Module.Basis ι (ZMod p) V) (i : ι) :
    (sg17Coefficient b i).ker.index = p :=
  (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (sg17Coefficient b i)
    (sg17CoefficientOnto b i)).toEquiv).trans (Nat.card_zmod p)

private theorem sg17CoefficientKernelsDifferent {ι : Type*} (b : Module.Basis ι (ZMod p) V)
    {i j : ι} (h : i ≠ j) : (sg17Coefficient b i).ker ≠ (sg17Coefficient b j).ker := by
  intro eq
  have bi : b j ∈ (sg17Coefficient b i).ker := sg17CoefficientOnOtherBasis b h
  have bk : b j ∈ (sg17Coefficient b j).ker := eq ▸ bi
  have bj : sg17Coefficient b j (b j) = 0 := bk
  rw [sg17CoefficientOnBasis] at bj
  exact one_ne_zero bj

private theorem sg17BasisIndexExists {ι : Type*} [Nontrivial V] (b : Module.Basis ι (ZMod p) V) : Nonempty ι := by
  by_contra! h
  let : IsEmpty ι := h
  have : Subsingleton V := ⟨fun x y => b.repr.injective (by ext i; exact isEmptyElim i)⟩
  exact (not_nontrivial_iff_subsingleton.mpr ‹Subsingleton V›) (inferInstance : Nontrivial V)

theorem simpleGroupsExercise17VectorIndexExists :
    (∃ W : AddSubgroup V, W.index = p) ↔ Nontrivial V := by
  classical
  constructor
  · rintro ⟨W,hw⟩
    by_contra h
    let : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    have wh : W = ⊤ := eq_top_iff.mpr (fun x _ => (Subsingleton.elim 0 x) ▸ W.zero_mem)
    rw [wh,AddSubgroup.index_top] at hw
    exact (Fact.out : p.Prime).ne_one hw.symm
  · intro non
    let := non
    let b := Module.Free.chooseBasis (ZMod p) V
    obtain ⟨i⟩ := sg17BasisIndexExists b
    exact ⟨(sg17Coefficient b i).ker,sg17CoefficientKernelIndex b i⟩

theorem simpleGroupsExercise17OneVectorHyperplaneIffCardPrime :
    (∃! W : AddSubgroup V, W.index = p) ↔ Nat.card V = p := by
  classical
  constructor
  · rintro ⟨W,hw,only⟩
    let : Nontrivial V := (simpleGroupsExercise17VectorIndexExists).mp ⟨W,hw⟩
    let b := Module.Free.chooseBasis (ZMod p) V
    obtain ⟨i⟩ := sg17BasisIndexExists b
    have same : Subsingleton (Module.Free.ChooseBasisIndex (ZMod p) V) := by
      refine ⟨fun j k => ?_⟩
      by_contra ne
      exact sg17CoefficientKernelsDifferent b ne
        ((only _ (sg17CoefficientKernelIndex b j)).trans (only _ (sg17CoefficientKernelIndex b k)).symm)
    let := same
    exact (Nat.card_congr (b.repr.toEquiv.trans (Finsupp.uniqueEquiv i))).trans (Nat.card_zmod p)
  · intro card
    refine ⟨⊥,by change (⊥ : AddSubgroup V).index = p; rw [AddSubgroup.index_bot,card],fun W hw => ?_⟩
    change W.index = p at hw
    have product := W.index_mul_card
    rw [hw,card] at product
    have one : Nat.card W = 1 := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
      (product.trans (Nat.mul_one p).symm)
    exact AddSubgroup.card_eq_one.mp one

end PrimeIndexLinearAlgebra

end

section

section AbelianMaximalIndex

variable {A : Type*} [AddCommGroup A]

private def sg17Multiply (p : ℕ) : A →+ A where
  toFun x := p • x
  map_zero' := nsmul_zero _
  map_add' _ _ := nsmul_add _ _ _

def simpleGroupsExercise17MultipleSubgroup (A : Type*) [AddCommGroup A] (p : ℕ) : AddSubgroup A :=
  (sg17Multiply p).range

theorem simpleGroupsExercise17MaximalExactlyPrimeIndex (M : AddSubgroup A) :
    IsCoatom M ↔ M.index.Prime := by
  constructor
  · intro hm
    let e := QuotientAddGroup.comapMk'OrderIso M
    have nontriv : Nontrivial (A ⧸ M) := QuotientAddGroup.nontrivial_iff.mpr hm.ne_top
    let : Nontrivial (Multiplicative (A ⧸ M)) := nontriv
    have eb : e ⊥ = ⟨M,show M ≤ M from le_rfl⟩ := by
      apply Subtype.ext
      change (QuotientAddGroup.mk' M).ker = M
      exact QuotientAddGroup.ker_mk' _
    have et : e ⊤ = ⟨⊤,show M ≤ ⊤ from le_top⟩ := by
      apply Subtype.ext
      exact AddSubgroup.comap_top _
    have only (K : Subgroup (Multiplicative (A ⧸ M))) : K=⊥ ∨ K=⊤ := by
      let L := e K.toAddSubgroup
      have le : M ≤ L.val := L.property
      rcases eq_or_lt_of_le le with re | lt
      · have d : e K.toAddSubgroup = e ⊥ := (Subtype.ext re.symm).trans eb.symm
        exact Or.inl (congrArg AddSubgroup.toSubgroup (e.injective d))
      · have d : e K.toAddSubgroup = e ⊤ := (Subtype.ext (hm.2 _ lt)).trans et.symm
        exact Or.inr (congrArg AddSubgroup.toSubgroup (e.injective d))
    exact (primeOrderByNamingSubgroups only).2
  · exact AddSubgroup.isCoatom_of_index_prime

private theorem sg17PLiesInIndexP (p : ℕ) (M : AddSubgroup A) (h : M.index = p) :
    simpleGroupsExercise17MultipleSubgroup A p ≤ M := by
  rintro _ ⟨x,rfl⟩
  have v : p • (QuotientAddGroup.mk x : A ⧸ M) = 0 := by
    rw [← h]
    change (Multiplicative.ofAdd (QuotientAddGroup.mk x : A ⧸ M)) ^
      Nat.card (Multiplicative (A ⧸ M)) = 1
    exact pow_card_eq_one'
  rw [← QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff] at v
  exact v

private noncomputable def sg17IndexLift (p : ℕ) :
    {M : AddSubgroup A // M.index = p} ≃
      {K : AddSubgroup (A ⧸ simpleGroupsExercise17MultipleSubgroup A p) // K.index = p} := by
  let P := simpleGroupsExercise17MultipleSubgroup A p
  let e := QuotientAddGroup.comapMk'OrderIso P
  let pi := QuotientAddGroup.mk' P
  have mapped (M : Set.Ici P) : (e.symm M).index = M.val.index := by
    have eq : (M.val.map pi).comap pi = M.val := by
      rw [AddSubgroup.comap_map_eq_self]
      rw [QuotientAddGroup.ker_mk']
      exact M.property
    have mapeq : e.symm M = M.val.map pi := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext eq.symm
    rw [mapeq,AddSubgroup.index_map_eq M.val (QuotientAddGroup.mk'_surjective P)]
    rw [QuotientAddGroup.ker_mk']
    exact M.property
  let F : {M : AddSubgroup A // M.index = p} →
      {K : AddSubgroup (A ⧸ P) // K.index = p} := fun M =>
    ⟨e.symm ⟨M.val,sg17PLiesInIndexP p M.val M.property⟩,
      (mapped ⟨M.val,sg17PLiesInIndexP p M.val M.property⟩).trans M.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro M N eq
    have h := e.symm.injective (congrArg Subtype.val eq)
    exact Subtype.ext (congrArg (fun z : Set.Ici P => z.val) h)
  · rintro ⟨K,hK⟩
    let L := e K
    have idx := mapped L
    rw [e.symm_apply_apply,hK] at idx
    refine ⟨⟨L.val,idx.symm⟩,Subtype.ext ?_⟩
    exact e.symm_apply_apply K

private theorem sg17IndexExistsIffProper (p : ℕ) (hp : p.Prime) :
    (∃ M : AddSubgroup A, M.index = p) ↔ simpleGroupsExercise17MultipleSubgroup A p ≠ ⊤ := by
  let : Fact p.Prime := ⟨hp⟩
  let P := simpleGroupsExercise17MultipleSubgroup A p
  let : Module (ZMod p) (A ⧸ P) := QuotientAddGroup.zmodModule (fun x => ⟨x,rfl⟩)
  let e := sg17IndexLift (A := A) p
  constructor
  · rintro ⟨M,hM⟩
    have ex : ∃ K : AddSubgroup (A ⧸ P), K.index = p := ⟨(e ⟨M,hM⟩).val,(e ⟨M,hM⟩).property⟩
    exact QuotientAddGroup.nontrivial_iff.mp
      ((simpleGroupsExercise17VectorIndexExists (p := p)).mp ex)
  · intro proper
    obtain ⟨K,hK⟩ := (simpleGroupsExercise17VectorIndexExists (p := p)).mpr
      (QuotientAddGroup.nontrivial_iff.mpr proper : Nontrivial (A ⧸ P))
    exact ⟨(e.symm ⟨K,hK⟩).val,(e.symm ⟨K,hK⟩).property⟩

private theorem sg17OneIndexIffPrimeCard (p : ℕ) (hp : p.Prime) :
    (∃! M : AddSubgroup A, M.index = p) ↔ Nat.card (A ⧸ simpleGroupsExercise17MultipleSubgroup A p) = p := by
  let : Fact p.Prime := ⟨hp⟩
  let P := simpleGroupsExercise17MultipleSubgroup A p
  let : Module (ZMod p) (A ⧸ P) := QuotientAddGroup.zmodModule (fun x => ⟨x,rfl⟩)
  rw [← simpleGroupsExercise17OneVectorHyperplaneIffCardPrime (p := p)]
  constructor
  · rintro ⟨M,hM,only⟩
    let e := sg17IndexLift (A := A) p
    have es (x y : {M : AddSubgroup A // M.index=p}) : x=y :=
      Subtype.ext ((only x.val x.property).trans (only y.val y.property).symm)
    refine ⟨(e ⟨M,hM⟩).val,(e ⟨M,hM⟩).property,fun K hK => ?_⟩
    have eq : e.symm ⟨K,hK⟩ = e.symm (e ⟨M,hM⟩) :=
      (es (e.symm ⟨K,hK⟩) ⟨M,hM⟩).trans (e.symm_apply_apply _).symm
    exact congrArg Subtype.val (e.symm.injective eq)
  · rintro ⟨K,hK,only⟩
    let e := sg17IndexLift (A := A) p
    have es (x y : {K : AddSubgroup (A ⧸ P) // K.index=p}) : x=y :=
      Subtype.ext ((only x.val x.property).trans (only y.val y.property).symm)
    refine ⟨(e.symm ⟨K,hK⟩).val,(e.symm ⟨K,hK⟩).property,fun M hM => ?_⟩
    have eq : e ⟨M,hM⟩ = e (e.symm ⟨K,hK⟩) :=
      (es (e ⟨M,hM⟩) ⟨K,hK⟩).trans (e.apply_symm_apply _).symm
    exact congrArg Subtype.val (e.injective eq)

theorem simpleGroupsExercise17ExactlyOneMaximalCriterion :
    (∃! M : AddSubgroup A, IsCoatom M) ↔
      ∃ p : ℕ, p.Prime ∧ simpleGroupsExercise17MultipleSubgroup A p ≠ ⊤ ∧
        Nat.card (A ⧸ simpleGroupsExercise17MultipleSubgroup A p) = p ∧
        ∀ q : ℕ, q.Prime → simpleGroupsExercise17MultipleSubgroup A q ≠ ⊤ → q=p := by
  constructor
  · rintro ⟨M,hM,only⟩
    let p := M.index
    have hp : p.Prime := (simpleGroupsExercise17MaximalExactlyPrimeIndex M).mp hM
    have proper := (sg17IndexExistsIffProper p hp).mp ⟨M,rfl⟩
    have uniqueP : ∃! J : AddSubgroup A, J.index = p :=
      ⟨M,rfl,fun J eq => only J ((simpleGroupsExercise17MaximalExactlyPrimeIndex J).mpr (eq ▸ hp))⟩
    refine ⟨p,hp,proper,(sg17OneIndexIffPrimeCard p hp).mp uniqueP,fun q hq hprop => ?_⟩
    obtain ⟨J,hJ⟩ := (sg17IndexExistsIffProper q hq).mpr hprop
    have eq := only J ((simpleGroupsExercise17MaximalExactlyPrimeIndex J).mpr (hJ ▸ hq))
    exact hJ.symm.trans (congrArg AddSubgroup.index eq)
  · rintro ⟨p,hp,_,card,onlyP⟩
    obtain ⟨M,hM,only⟩ := (sg17OneIndexIffPrimeCard p hp).mpr card
    refine ⟨M,(simpleGroupsExercise17MaximalExactlyPrimeIndex M).mpr (hM ▸ hp),fun J max => ?_⟩
    have hprime := (simpleGroupsExercise17MaximalExactlyPrimeIndex J).mp max
    have hproper := (sg17IndexExistsIffProper J.index hprime).mp ⟨J,rfl⟩
    exact only J (onlyP J.index hprime hproper)

end AbelianMaximalIndex

end

section

section AbelianCounterexamples

private abbrev SgLateQ2 := ℚ × ZMod 2
private abbrev SgLateQ4 := ℚ × ZMod 4

private def sg9RationalAxis : AddSubgroup SgLateQ2 := (⊤ : AddSubgroup ℚ).prod (⊥ : AddSubgroup (ZMod 2))
private def sg9FiniteAxis : AddSubgroup SgLateQ2 := (⊥ : AddSubgroup ℚ).prod (⊤ : AddSubgroup (ZMod 2))

private theorem sg9RationalAxisIndex : sg9RationalAxis.index = 2 := by
  let f := AddMonoidHom.snd ℚ (ZMod 2)
  have ker : f.ker = sg9RationalAxis := by
    ext x; exact ⟨fun h => ⟨trivial,AddSubgroup.mem_bot.mpr h⟩,fun h => AddSubgroup.mem_bot.mp h.2⟩
  rw [← ker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f (fun y => ⟨(0,y),rfl⟩)).toEquiv).trans
    (Nat.card_zmod 2)

private theorem sgLateRationalProductNotCyclic (m : ℕ) (hm : 1 < m) :
    ¬ IsAddCyclic (ℚ × ZMod m) := by
  intro cyc
  let : IsAddCyclic (ℚ × ZMod m) := cyc
  let : Infinite (ℚ × ZMod m) := Infinite.of_injective (fun q : ℚ => (q,0))
    (fun a b e => congrArg Prod.fst e)
  let e := (intCyclicAddEquiv (G := ℚ × ZMod m)).symm
  let x : ℚ × ZMod m := (0,1)
  have ne : x ≠ 0 := by
    let : Fact (1 < m) := ⟨hm⟩
    exact fun e => one_ne_zero (congrArg Prod.snd e)
  apply ne
  apply e.injective
  rw [map_zero]
  have killed : m • x = 0 := by
    change (m • (0 : ℚ), m • (1 : ZMod m)) = (0,0)
    rw [nsmul_zero,nsmul_eq_mul,mul_one,ZMod.natCast_self]
  have k := congrArg e killed
  rw [map_nsmul,map_zero,nsmul_eq_mul] at k
  rcases mul_eq_zero.mp k with h | h
  · have eq : m=0 := by exact_mod_cast h
    omega
  · exact h

theorem simpleGroupsExercise09RationalTimesTwo :
    (∃! H : AddSubgroup SgLateQ2, IsCoatom H) ∧ ¬ IsAddCyclic SgLateQ2 ∧
    IsCoatom sg9RationalAxis ∧ sg9FiniteAxis ≠ ⊤ ∧
    ¬ ∃ H : AddSubgroup SgLateQ2, IsCoatom H ∧ sg9FiniteAxis ≤ H := by
  have max : IsCoatom sg9RationalAxis :=
    (simpleGroupsExercise17MaximalExactlyPrimeIndex _).mpr (by rw [sg9RationalAxisIndex]; exact Nat.prime_two)
  have only (H : AddSubgroup SgLateQ2) (maxH : IsCoatom H) : H = sg9RationalAxis := by
    let p := H.index
    have hp : p.Prime := (simpleGroupsExercise17MaximalExactlyPrimeIndex H).mp maxH
    have inc : sg9RationalAxis ≤ H := by
      intro x hx
      have zero : x.2=0 := AddSubgroup.mem_bot.mp hx.2
      have repr : p • ((x.1 / (p : ℚ),0) : SgLateQ2) = x := by
        apply Prod.ext
        · change p • (x.1 / (p : ℚ)) = x.1
          rw [nsmul_eq_mul]
          field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
        · change p • (0 : ZMod 2) = x.2
          rw [nsmul_zero,zero]
      exact repr ▸ sg17PLiesInIndexP p H rfl ⟨_,rfl⟩
    rcases eq_or_lt_of_le inc with e | e
    · exact e.symm
    · exact (maxH.ne_top (max.2 _ e)).elim
  have proper : sg9FiniteAxis ≠ ⊤ := by
    intro top
    have mem : ((1,0) : SgLateQ2) ∈ sg9FiniteAxis := top.symm ▸ AddSubgroup.mem_top _
    exact (by decide : (1:ℚ) ≠ 0) (AddSubgroup.mem_bot.mp mem.1)
  refine ⟨⟨sg9RationalAxis,max,only⟩,sgLateRationalProductNotCyclic 2 (by decide),max,proper,?_⟩
  rintro ⟨H,maxH,sub⟩
  rw [only H maxH] at sub
  have mem : ((0,1) : SgLateQ2) ∈ sg9RationalAxis := sub ⟨AddSubgroup.zero_mem _,trivial⟩
  exact one_ne_zero (AddSubgroup.mem_bot.mp mem.2)

private def sg17ReductionFour : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private theorem sg17QFourAtTwoIndex :
    (simpleGroupsExercise17MultipleSubgroup SgLateQ4 2).index = 2 := by
  let f := sg17ReductionFour.comp (AddMonoidHom.snd ℚ (ZMod 4))
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) y
    exact ⟨(0,x),hx⟩
  have ker : f.ker = simpleGroupsExercise17MultipleSubgroup SgLateQ4 2 := by
    ext x
    have sq : ∀ a : ZMod 4, sg17ReductionFour a = 0 ↔ ∃ z : ZMod 4, 2 • z = a := by decide
    change sg17ReductionFour x.2=0 ↔ ∃ q : SgLateQ4, 2 • q=x
    constructor
    · intro h
      obtain ⟨z,hz⟩ := (sq _).mp h
      refine ⟨(x.1/2,z),Prod.ext ?_ hz⟩
      change 2 • (x.1/2) = x.1
      rw [nsmul_eq_mul]
      ring
    · rintro ⟨y,hy⟩
      exact (sq _).mpr ⟨y.2,congrArg Prod.snd hy⟩
  rw [← ker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f onto).toEquiv).trans (Nat.card_zmod 2)

private theorem sg17QFourAtOddTop (p : ℕ) (hp : p.Prime) (odd : Odd p) :
    simpleGroupsExercise17MultipleSubgroup SgLateQ4 p = ⊤ := by
  have cop : p.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
  let u := ZMod.unitOfCoprime p cop
  apply top_unique
  intro x _
  refine ⟨(x.1/(p:ℚ), (u⁻¹ : (ZMod 4)ˣ).val*x.2),Prod.ext ?_ ?_⟩
  · change p • (x.1/(p:ℚ)) = x.1
    rw [nsmul_eq_mul]
    field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
  · change p • ((u⁻¹ : (ZMod 4)ˣ).val*x.2) = x.2
    rw [nsmul_eq_mul,← ZMod.coe_unitOfCoprime p cop]
    change u.val * ((u⁻¹ : (ZMod 4)ˣ).val * x.2) = x.2
    rw [← mul_assoc,Units.mul_inv,one_mul]

theorem simpleGroupsExercise17QFourExactlyOne :
    (∃! H : AddSubgroup SgLateQ4, IsCoatom H) ∧ ¬ IsAddCyclic SgLateQ4 := by
  refine ⟨simpleGroupsExercise17ExactlyOneMaximalCriterion.mpr ?_,sgLateRationalProductNotCyclic 4 (by decide)⟩
  refine ⟨2,Nat.prime_two,?_,sg17QFourAtTwoIndex,?_⟩
  · intro eq
    have ix := sg17QFourAtTwoIndex
    rw [eq,AddSubgroup.index_top] at ix
    omega
  · intro q hq proper
    by_contra ne
    exact proper (sg17QFourAtOddTop q hq (hq.odd_of_ne_two ne))

theorem simpleGroupsExercise17IntegerInfinitelyManyMaximals :
    Set.Infinite {M : AddSubgroup ℤ | IsCoatom M} := by
  have proper (p : ℕ) (hp : p.Prime) : simpleGroupsExercise17MultipleSubgroup ℤ p ≠ ⊤ := by
    intro eq
    have h : (1 : ℤ) ∈ simpleGroupsExercise17MultipleSubgroup ℤ p := eq.symm ▸ AddSubgroup.mem_top _
    obtain ⟨x,hx⟩ := h
    change p • x = 1 at hx
    have e : (p : ℤ)*x = 1 := by simpa only [nsmul_eq_mul] using hx
    have div : (p : ℤ) ∣ 1 := ⟨x,e.symm⟩
    have d : p ∣ 1 := Int.natCast_dvd_natCast.mp div
    exact hp.ne_one (Nat.dvd_one.mp d)
  let Q := {p : ℕ // p.Prime}
  let : Infinite Q := Nat.infinite_setOfPred_prime.to_subtype
  let f (p : Q) : {M : AddSubgroup ℤ // IsCoatom M} :=
    let ex := (sg17IndexExistsIffProper p.val p.property).mpr (proper p.val p.property)
    ⟨ex.choose,(simpleGroupsExercise17MaximalExactlyPrimeIndex _).mpr (by rw [ex.choose_spec]; exact p.property)⟩
  have ix (p : Q) : (f p).val.index = p.val :=
    ((sg17IndexExistsIffProper p.val p.property).mpr (proper p.val p.property)).choose_spec
  apply Set.infinite_coe_iff.mp
  exact Infinite.of_injective f (fun p q h =>
    Subtype.ext ((ix p).symm.trans ((congrArg (fun M => M.val.index) h).trans (ix q))))

end AbelianCounterexamples

end

end Arche.Lessons.Homomorphisms.SimpleGroups
