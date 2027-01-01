import Arche.Drills.Items.JustBeforeEverything
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.sylow.normaliser-self-normalising.back-inside`.
`normalizer P` consists of all `y` with `yPy⁻¹ = P`; `P.map (MulAut.conj y)` is `yPy⁻¹`. The points
`1, …, n` of the drills are `0, …, n - 1` here, and `c[0, 1, 2]` is the cycle `(1 2 3)`. `⊤` is the whole
group and `⊥` the subgroup with one element. `A.relIndex B` is the index of `A ∩ B` in `B`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.BackInside

open Subgroup Equiv MulAction

/-- `P` is a Sylow `p`-subgroup of the subgroup `N`. -/
def SylowIn {G : Type*} [Group G] (p : ℕ) (N P : Subgroup G) : Prop :=
  ∃ Q : Sylow p N, Q.toSubgroup.map N.subtype = P

/-- For `n > 0` the subgroups with `n` elements. For `n = 0` these are the infinite subgroups, because `Nat.card` is zero
on infinite types. -/
def ofOrder (G : Type*) [Group G] (n : ℕ) : Set (Subgroup G) := {T | Nat.card T = n}

/-- The subgroups `sRs⁻¹`, where `s` runs through `S`. -/
def carried {G : Type*} [Group G] (S R : Subgroup G) : Set (Subgroup G) :=
  {T | ∃ s ∈ S, T = R.map (MulAut.conj s).toMonoidHom}

/-! ### General facts -/

/-- The normaliser in the words of the drills. -/
theorem mem_norm {G : Type*} [Group G] {P : Subgroup G} {y : G} :
    y ∈ normalizer (P : Set G) ↔ P.map (MulAut.conj y).toMonoidHom = P :=
  mem_normalizer_iff_map_conj_eq

/-- An element carries the powers of `a` to themselves exactly if it carries `a` to a power of `a`. -/
theorem norm_powers {G : Type*} [Group G] [Finite G] {a : G} (n : ℕ) [NeZero n] (h : a ^ n = 1) (y : G) :
    y ∈ normalizer (zpowers a : Set G) ↔ ∃ k : Fin n, y * a * y⁻¹ = a ^ k.1 := by
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 ((mem_normalizer_iff.1 hy a).1 (mem_zpowers a))
    refine ⟨⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩, hk.symm.trans ?_⟩
    exact pow_eq_pow_mod k h
  · rintro ⟨k, hk⟩
    refine mem_normalizer_fintype fun x hx => ?_
    obtain ⟨j, rfl⟩ := hx
    refine ⟨k.1 * j, ?_⟩
    change a ^ ((k.1 : ℤ) * j) = y * a ^ j * y⁻¹
    rw [← conj_zpow, hk, zpow_mul, zpow_natCast]

/-- Counting the elements of a subgroup that is given by a condition. -/
theorem card_of {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (q : G → Prop) [DecidablePred q]
    (h : ∀ y, y ∈ H ↔ q y) : Nat.card H = (Finset.univ.filter q).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- If `p` divides the order of `G` only once, the Sylow `p`-subgroups are the subgroups of order `p`. -/
theorem of_order_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : (Nat.card G).factorization p = 1) (T : Subgroup G) :
    T ∈ ofOrder G p ↔ ∃ S : Sylow p G, S.toSubgroup = T := by
  constructor
  · intro hT
    exact ⟨Sylow.ofCard T (by rw [h, pow_one]; exact hT), rfl⟩
  · rintro ⟨S, rfl⟩
    change Nat.card S = p
    rw [S.card_eq_multiplicity, h, pow_one]

/-- In this case their number is the index of the normaliser of each of them. -/
theorem count_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : (Nat.card G).factorization p = 1) (T : Subgroup G) (hT : T ∈ ofOrder G p) :
    (ofOrder G p).ncard = (normalizer (T : Set G)).index := by
  obtain ⟨S, rfl⟩ := (of_order_prime h T).1 hT
  have e : ofOrder G p = Set.range (fun S : Sylow p G => S.toSubgroup) :=
    Set.ext fun T => of_order_prime h T
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ fun A B => Sylow.ext, Set.ncard_univ]
  exact S.card_eq_index_normalizer

/-- The orbit of the Sylow subgroup `R` under `S` has as many members as the index of `S ∩ R` in `S`: the
elements of `S` that carry `R` to itself are those of `S ∩ R`. -/
theorem orbit_size {G : Type*} [Group G] {p : ℕ} (S R : Sylow p G) :
    (∀ s ∈ S, s ∈ normalizer (R : Set G) ↔ s ∈ S.toSubgroup ⊓ R) ∧
      (carried S.toSubgroup R).ncard = R.relIndex S ∧
      (carried S.toSubgroup R).ncard * Nat.card (S.toSubgroup ⊓ R : Subgroup G) = Nat.card S := by
  have a : ∀ s ∈ S, s ∈ normalizer (R : Set G) ↔ s ∈ S.toSubgroup ⊓ R := fun s hs => by
    rw [← S.isPGroup.inf_normalizer_sylow R]
    exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
  have b : (carried S.toSubgroup R).ncard = R.relIndex S := by
    have st : stabilizer S R = R.toSubgroup.subgroupOf S := by
      ext s
      rw [mem_stabilizer_iff, mem_subgroupOf]
      exact Sylow.smul_eq_iff_mem_normalizer.trans ((a s s.2).trans ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩)
    have e : carried S.toSubgroup R = (fun T : Sylow p G => T.toSubgroup) '' orbit S R := by
      ext T
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(⟨s, hs⟩ : S) • R, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, s.2, rfl⟩
    rw [e, Set.ncard_image_of_injective _ fun A B => Sylow.ext, ← index_stabilizer, st]
    rfl
  refine ⟨a, b, ?_⟩
  rw [b, inf_comm]
  exact relIndex_mul_card _ _

/-- If `S₀` is a Sylow subgroup of order `p²`, and every element that commutes with some `x ≠ e` in `S₀` lies
in `S₀`, then any two different Sylow `p`-subgroups have only `e` in common. -/
theorem trivial_meet {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (S₀ : Sylow p G)
    (c : Nat.card S₀ = p ^ 2) (h : ∀ x ∈ S₀, x ≠ 1 → ∀ y : G, y * x = x * y → y ∈ S₀) (S R : Sylow p G)
    (ne : S ≠ R) : S.toSubgroup ⊓ R = ⊥ := by
  have comm : ∀ T : Sylow p G, ∀ x ∈ T, ∀ y ∈ T, y * x = x * y := fun T x hx y hy => by
    have ct : Nat.card T = p ^ 2 := by rw [← c, T.card_eq_multiplicity, S₀.card_eq_multiplicity]
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq ct
    exact congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : T) ⟨x, hx⟩)
  obtain ⟨g, rfl⟩ := exists_smul_eq G S₀ S
  refine (eq_bot_iff_forall _).2 fun x hx => by_contra fun x1 => ne ?_
  obtain ⟨⟨z, hz, e⟩, hR⟩ := mem_inf.1 hx
  have e : g * z * g⁻¹ = x := e
  have z1 : z ≠ 1 := by rintro rfl; exact x1 (by rw [← e]; group)
  refine Sylow.ext (R.maximal_isPGroup.eq_of_ge (g • S₀).isPGroup fun y hy => ?_)
  refine ⟨g⁻¹ * y * g, h z hz z1 _ ?_, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩
  have k := comm R x hR y hy
  have zx : z = g⁻¹ * x * g := by rw [← e]; group
  rw [zx, show g⁻¹ * y * g * (g⁻¹ * x * g) = g⁻¹ * (y * x) * g by group, k]
  group

/-- If `x` and `y` have `p`-power order, and `xy ≠ e` has a power `e` with exponent prime to `p`, there are
two different Sylow `p`-subgroups. -/
theorem two_sylows {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (x y : G) (i j m : ℕ)
    (hx : x ^ p ^ i = 1) (hy : y ^ p ^ j = 1) (ne : x * y ≠ 1) (hm : (x * y) ^ m = 1) (co : p.Coprime m) :
    ∃ S R : Sylow p G, S ≠ R := by
  by_contra! h
  have pow : ∀ {a : G} {i : ℕ}, a ^ p ^ i = 1 → IsPGroup p (zpowers a) := fun {a i} ha => by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one ha)
    exact IsPGroup.of_card ((Nat.card_zpowers a).trans hk)
  obtain ⟨S, hS⟩ := (pow hx).exists_le_sylow
  obtain ⟨R, hR⟩ := (pow hy).exists_le_sylow
  obtain rfl := h S R
  have mem : x * y ∈ S := mul_mem (hS (mem_zpowers x)) (hR (mem_zpowers y))
  obtain ⟨k, hk⟩ := S.isPGroup ⟨x * y, mem⟩
  have hk : (x * y) ^ p ^ k = 1 := congrArg Subtype.val hk
  exact ne (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (co.pow_left k)
    (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one hm)))

/-- The orbit of `S` under itself has one member; every other orbit under `S` has more than one, and together
with `S` at most as many as there are Sylow subgroups. -/
theorem orbit_bounds {G : Type*} [Group G] [Finite G] {p : ℕ} (S : Sylow p G) :
    carried S.toSubgroup S = {S.toSubgroup} ∧ ∀ R : Sylow p G, S ≠ R →
      (carried S.toSubgroup R).ncard ≠ 1 ∧ (carried S.toSubgroup R).ncard + 1 ≤ Nat.card (Sylow p G) := by
  have self : ∀ s ∈ S, S.toSubgroup.map (MulAut.conj s).toMonoidHom = S := fun s hs =>
    mem_norm.1 (le_normalizer hs)
  refine ⟨Set.ext fun T => ⟨fun ⟨s, hs, e⟩ => e.trans (self s hs), fun e => ⟨1, one_mem _, ?_⟩⟩,
    fun R ne => ⟨fun h => ne ?_, ?_⟩⟩
  · rw [self 1 (one_mem _)]; exact e
  · rw [(orbit_size S R).2.1, relIndex_eq_one] at h
    exact Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup h).symm
  · have sub : insert S.toSubgroup (carried S.toSubgroup R) ⊆
        (fun T : Sylow p G => T.toSubgroup) '' Set.univ := by
      rintro T (rfl | ⟨s, -, rfl⟩)
      exacts [⟨S, trivial, rfl⟩, ⟨s • R, trivial, rfl⟩]
    have out : S.toSubgroup ∉ carried S.toSubgroup R := by
      rintro ⟨s, hs, e⟩
      have e : S = s • R := Sylow.ext e
      have k : s • S = S := Sylow.ext (self s hs)
      exact ne (MulAction.injective s (k.trans e))
    rw [← Set.ncard_insert_of_notMem out, ← Set.ncard_univ,
      ← Set.ncard_image_of_injective (f := fun T : Sylow p G => T.toSubgroup) _ fun A B => Sylow.ext]
    exact Set.ncard_le_ncard sub

/-- If a number `m` divides the size of every orbit under `S` except that of `S`, the number of Sylow
subgroups is `1` more than a multiple of `m`. -/
theorem count_mod {G : Type*} [Group G] [Finite G] {p : ℕ} (S : Sylow p G) (m : ℕ)
    (h : ∀ R : Sylow p G, S ≠ R → m ∣ (R : Subgroup G).relIndex S) : Nat.card (Sylow p G) ≡ 1 [MOD m] := by
  classical
  have size : ∀ R : Sylow p G, Nat.card (orbit S R) = (R : Subgroup G).relIndex S := fun R => by
    have st : stabilizer S R = R.toSubgroup.subgroupOf S := by
      ext s
      rw [mem_stabilizer_iff, mem_subgroupOf]
      exact Sylow.smul_eq_iff_mem_normalizer.trans
        (((orbit_size S R).1 s s.2).trans ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩)
    rw [Nat.card_coe_set_eq, ← index_stabilizer, st]
    rfl
  let Ω := Quotient (orbitRel S (Sylow p G))
  have : Fintype Ω := Fintype.ofFinite _
  rw [Nat.card_congr (selfEquivSigmaOrbits S (Sylow p G)), Nat.card_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Quotient.mk'' S : Ω))]
  have one : Nat.card (orbit S (Quotient.mk'' S : Ω).out) = 1 := by
    have e : (Quotient.mk'' S : Ω).out ∈ orbit S S := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel S _) S)
    rw [orbit_eq_iff.2 e, size, relIndex_self]
  rw [one]
  refine (Nat.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun ω hω => ?_)).add_left 1
  rw [size]
  refine h _ fun e => (Finset.mem_erase.1 hω).1 ?_
  exact (Quotient.out_eq' ω).symm.trans (congrArg _ e.symm)

/-! ### Come back with an element of `N` -/

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/onto-the-quotient`. For every normal subgroup
`N` of a finite group `G` and every Sylow subgroup `P` of `N`, each coset of `N` contains an element that
carries `P` to itself. The steps: `gPg⁻¹` is a Sylow subgroup of `N`, some `x` in `N` carries `P` to
`gPg⁻¹`, and for every such `x` the element `x⁻¹g` carries `P` to itself and lies in the coset of `g`. -/
theorem onto_the_quotient (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ)
    [Fact p.Prime] (P : Subgroup G) (hP : SylowIn p N P) :
    (∀ c : G ⧸ N, ∃ y : G, P.map (MulAut.conj y).toMonoidHom = P ∧ (y : G ⧸ N) = c) ∧
    ∀ g : G, SylowIn p N (P.map (MulAut.conj g).toMonoidHom) ∧
      (∃ x ∈ N, P.map (MulAut.conj x).toMonoidHom = P.map (MulAut.conj g).toMonoidHom) ∧
      ∀ x ∈ N, P.map (MulAut.conj x).toMonoidHom = P.map (MulAut.conj g).toMonoidHom →
        P.map (MulAut.conj (x⁻¹ * g)).toMonoidHom = P ∧ ((x⁻¹ * g : G) : G ⧸ N) = g := by
  have key : ∀ g : G, SylowIn p N (P.map (MulAut.conj g).toMonoidHom) ∧
      (∃ x ∈ N, P.map (MulAut.conj x).toMonoidHom = P.map (MulAut.conj g).toMonoidHom) ∧
      ∀ x ∈ N, P.map (MulAut.conj x).toMonoidHom = P.map (MulAut.conj g).toMonoidHom →
        P.map (MulAut.conj (x⁻¹ * g)).toMonoidHom = P ∧ ((x⁻¹ * g : G) : G ⧸ N) = g := by
    intro g
    obtain ⟨Q, rfl⟩ := hP
    have e : ((MulAut.conjNormal g : MulAut N) • Q).toSubgroup.map N.subtype =
        (Q.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom := by
      change (Q.toSubgroup.map (MulAut.conjNormal g : MulAut N).toMonoidHom).map N.subtype = _
      rw [map_map, map_map]
      rfl
    refine ⟨⟨_, e⟩, ?_, fun x hx h => ⟨?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := exists_smul_eq N Q ((MulAut.conjNormal g : MulAut N) • Q)
      refine ⟨x, x.2, ?_⟩
      rw [← e, ← hx]
      change _ = (Q.toSubgroup.map (MulAut.conj x).toMonoidHom).map N.subtype
      rw [map_map, map_map]
      rfl
    · have t : (MulAut.conj (x⁻¹ * g)).toMonoidHom =
          (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
        ext z; simp [mul_assoc]
      have u : (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj x).toMonoidHom = MonoidHom.id G := by
        ext z; simp [mul_assoc]
      rw [t, ← map_map, ← h, map_map, u, Subgroup.map_id]
    · refine QuotientGroup.eq.2 ?_
      have := ‹N.Normal›.conj_mem x hx g⁻¹
      simpa [mul_assoc] using this
  refine ⟨fun c => ?_, key⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨-, ⟨x, hx, h⟩, k⟩ := key g
  exact ⟨x⁻¹ * g, k x hx h⟩

/-- The powers of primes in the orders that occur here. -/
theorem powers : (24 : ℕ).factorization 3 = 1 ∧ (120 : ℕ).factorization 5 = 1 ∧ (120 : ℕ).factorization 3 = 1 ∧
    (60 : ℕ).factorization 3 = 1 ∧ (60 : ℕ).factorization 5 = 1 ∧ (60 : ℕ).factorization 2 = 2 ∧
    (24 : ℕ).factorization 2 = 3 ∧ (20 : ℕ).factorization 2 = 2 ∧ (360 : ℕ).factorization 3 = 2 ∧
    (171 : ℕ).factorization 3 = 2 ∧ (12 : ℕ).factorization 2 = 2 ∧ (12 : ℕ).factorization 3 = 1 := by
  have key : ∀ n p k : ℕ, p.Prime → n ≠ 0 → p ^ k ∣ n → ¬ p ^ (k + 1) ∣ n → n.factorization p = k := by
    intro n p k hp hn a b
    rw [hp.pow_dvd_iff_le_factorization hn] at a b
    omega
  refine ⟨key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_,
    key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_,
    key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- The order of a Sylow `p`-subgroup of `N` is the full power of `p` in the order of `N`; and a subgroup of
`N` of this order is a Sylow subgroup of `N`. -/
theorem sylowIn_iff {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N P : Subgroup G) :
    SylowIn p N P ↔ P ≤ N ∧ Nat.card P = p ^ (Nat.card N).factorization p := by
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨map_subtype_le _, ?_⟩
    rw [card_map_of_injective N.subtype_injective]
    exact Q.card_eq_multiplicity
  · rintro ⟨le, h⟩
    have c : Nat.card (P.subgroupOf N) = p ^ (Nat.card N).factorization p := by
      rw [← h, ← card_map_of_injective N.subtype_injective, map_subgroupOf_eq_of_le le]
    exact ⟨Sylow.ofCard _ c, map_subgroupOf_eq_of_le le⟩

/-- The subgroup `V` of the drill: `e` and the three products of two disjoint swaps of `1, 2, 3, 4`. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = c[0, 1] * c[2, 3] ∨ x = c[0, 2] * c[1, 3] ∨ x = c[0, 3] * c[1, 2]}
  one_mem' := .inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- What it means to be in `V`. -/
theorem mem_V (x : Perm (Fin 4)) :
    x ∈ V ↔ x = 1 ∨ x = c[0, 1] * c[2, 3] ∨ x = c[0, 2] * c[1, 3] ∨ x = c[0, 3] * c[1, 2] := Iff.rfl

/-- Every element of `G` is a product `ny` with `n` in `N` and `yPy⁻¹ = P`. -/
def AllProducts {G : Type*} [Group G] (N P : Subgroup G) : Prop :=
  ∀ g : G, ∃ n ∈ N, ∃ y : G, P.map (MulAut.conj y).toMonoidHom = P ∧ g = n * y

/-- The even permutations of `1, 2, 3, 4`. -/
abbrev A4 : Subgroup (Perm (Fin 4)) := alternatingGroup (Fin 4)

/-- The permutation `(1 2)(3 4)`. -/
abbrev two : Perm (Fin 4) := c[0, 1] * c[2, 3]

/-- If the group is `N` and one more coset, one element of the normaliser outside `N` is enough. -/
theorem all_of_odd (P : Subgroup (Perm (Fin 4))) (y : Perm (Fin 4)) (hy : y ∈ normalizer (P : Set (Perm (Fin 4))))
    (odd : y ∉ A4) : AllProducts A4 P := by
  intro g
  rw [Perm.mem_alternatingGroup] at odd
  by_cases h : Perm.sign g = 1
  · exact ⟨g, h, 1, mem_norm.1 (one_mem _), by simp⟩
  · refine ⟨g * y⁻¹, ?_, y, mem_norm.1 hy, by group⟩
    rw [Perm.mem_alternatingGroup, map_mul, map_inv, (Int.units_eq_one_or _).resolve_left odd,
      (Int.units_eq_one_or _).resolve_left h]
    decide

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/which-products-give-everything`. In the first,
the third and the last case every permutation is a product `ny`, and in the second not. The explanation: in the
first and the third case `P` is a Sylow subgroup of `N`, and `V` is normal in `G`, so its normaliser is `G`. The
normaliser of the group generated by `(1 2)(3 4)` has order `8`, contains `V`, and contains odd permutations.
The products with `N = V` are exactly its elements. The group generated by `(1 2)(3 4)` is for no prime number a
Sylow subgroup of the group of even permutations. In all four cases `N` is normal and contains `P`. -/
theorem which_products_give_everything :
    (AllProducts A4 (zpowers c[0, 1, 2]) ∧ ¬ AllProducts V (zpowers two) ∧ AllProducts A4 V ∧
      AllProducts A4 (zpowers two)) ∧
    (A4.Normal ∧ V.Normal ∧ zpowers c[0, 1, 2] ≤ A4 ∧ zpowers two ≤ V ∧ V ≤ A4) ∧
    (SylowIn 3 A4 (zpowers c[0, 1, 2]) ∧ SylowIn 2 A4 V ∧ normalizer (V : Set (Perm (Fin 4))) = ⊤) ∧
    (Nat.card (normalizer (zpowers two : Set (Perm (Fin 4)))) = 8 ∧
      V ≤ normalizer (zpowers two : Set (Perm (Fin 4))) ∧
      (∃ y ∈ normalizer (zpowers two : Set (Perm (Fin 4))), y ∉ A4) ∧
      ∀ g : Perm (Fin 4), (∃ n ∈ V, ∃ y : Perm (Fin 4),
        (zpowers two).map (MulAut.conj y).toMonoidHom = zpowers two ∧ g = n * y) ↔
          g ∈ normalizer (zpowers two : Set (Perm (Fin 4)))) ∧
    ∀ p : ℕ, p.Prime → ¬ SylowIn p A4 (zpowers two) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cA : Nat.card A4 = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, f2, f3⟩ := powers
  have nt : ∀ y, y ∈ normalizer (zpowers two : Set (Perm (Fin 4))) ↔ ∃ k : Fin 2, y * two * y⁻¹ = two ^ k.1 :=
    norm_powers 2 (by decide)
  have n3 : ∀ y, y ∈ normalizer (zpowers (c[0, 1, 2] : Perm (Fin 4)) : Set (Perm (Fin 4))) ↔
      ∃ k : Fin 3, y * c[0, 1, 2] * y⁻¹ = c[0, 1, 2] ^ k.1 := norm_powers 3 (by decide)
  have nV : V.Normal := ⟨fun x hx g => by
    rw [mem_V] at *; revert x g; decide +kernel⟩
  have VN : V ≤ normalizer (zpowers two : Set (Perm (Fin 4))) := fun x hx => by
    rw [nt]; rw [mem_V] at hx; revert x; decide +kernel
  have c8 : Nat.card (normalizer (zpowers two : Set (Perm (Fin 4)))) = 8 := by
    rw [card_of _ _ nt]; decide +kernel
  have cV : Nat.card V = 4 := by rw [card_of _ _ mem_V]; decide +kernel
  have odd : c[0, 1] ∈ normalizer (zpowers two : Set (Perm (Fin 4))) := (nt _).2 (by decide)
  have o1 : c[0, 1] ∉ A4 := by rw [Perm.mem_alternatingGroup]; decide
  have VA : V ≤ A4 := fun x hx => by
    rw [Perm.mem_alternatingGroup]; rw [mem_V] at hx; revert x; decide +kernel
  have prod : ∀ g : Perm (Fin 4), (∃ n ∈ V, ∃ y : Perm (Fin 4),
        (zpowers two).map (MulAut.conj y).toMonoidHom = zpowers two ∧ g = n * y) ↔
          g ∈ normalizer (zpowers two : Set (Perm (Fin 4))) := fun g =>
    ⟨fun ⟨n, hn, y, hy, e⟩ => e ▸ mul_mem (VN hn) (mem_norm.2 hy),
      fun hg => ⟨1, one_mem _, g, mem_norm.1 hg, by simp⟩⟩
  have c3 : zpowers c[0, 1, 2] ≤ A4 := by
    rw [zpowers_le, Perm.mem_alternatingGroup]; decide
  refine ⟨⟨all_of_odd _ c[0, 1] ((n3 _).2 (by decide)) o1, fun h => ?_,
      all_of_odd _ c[0, 1] (by rw [normalizer_eq_top_iff.2 nV]; trivial) o1, all_of_odd _ _ odd o1⟩,
    ⟨inferInstance, nV, c3, zpowers_le.2 (.inr (.inl rfl)), VA⟩,
    ⟨(sylowIn_iff 3 _ _).2 ⟨c3, ?_⟩, (sylowIn_iff 2 _ _).2 ⟨VA, by rw [cA, cV, f2]; rfl⟩,
      normalizer_eq_top_iff.2 nV⟩, ⟨c8, VN, ⟨_, odd, o1⟩, prod⟩, fun p hp h => ?_⟩
  · have := (nt _).1 ((prod c[0, 1, 2]).1 (h _))
    revert this; decide
  · rw [cA, f3, Nat.card_zpowers, orderOf_eq_prime (p := 3) (by decide) (by decide)]; rfl
  · have : Fact p.Prime := ⟨hp⟩
    have c := ((sylowIn_iff p _ _).1 h).2
    rw [cA, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)] at c
    obtain rfl : p = 2 := by
      refine ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 ?_).symm
      exact Nat.prime_two.dvd_of_dvd_pow (Dvd.intro_left 1 (by rw [one_mul]; exact c))
    rw [f2] at c
    omega

/-! ### Orders of normalisers -/

/-- The subgroups of order `n` of `N` are the subgroups of order `n` of `G` that lie in `N`. -/
theorem inside_count {G : Type*} [Group G] (N : Subgroup G) (n : ℕ) :
    {T : Subgroup G | T ≤ N ∧ Nat.card T = n}.ncard = (ofOrder N n).ncard := by
  have e : {T : Subgroup G | T ≤ N ∧ Nat.card T = n} = (fun T : Subgroup N => T.map N.subtype) '' ofOrder N n := by
    ext T
    constructor
    · rintro ⟨le, h⟩
      refine ⟨T.subgroupOf N, ?_, map_subgroupOf_eq_of_le le⟩
      change Nat.card (T.subgroupOf N) = n
      rw [← h, ← card_map_of_injective N.subtype_injective, map_subgroupOf_eq_of_le le]
    · rintro ⟨T, h, rfl⟩
      exact ⟨map_subtype_le _, (card_map_of_injective N.subtype_injective).trans h⟩
  rw [e, Set.ncard_image_of_injective _ (map_injective N.subtype_injective)]

/-- An element of the group `A₅`, from an even permutation. -/
abbrev ev (x : Perm (Fin 5)) (h : Perm.sign x = 1 := by decide) : alternatingGroup (Fin 5) := ⟨x, h⟩

/-- The orders of the groups of all and of all even permutations of `1, …, 5`. -/
theorem orders : Nat.card (Perm (Fin 4)) = 24 ∧ Nat.card (Perm (Fin 5)) = 120 ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl

/-- The numbers of elements in the four normalisers of the drill `normalisers-in-permutations`. -/
theorem four_normalisers :
    Nat.card (normalizer (zpowers (c[0, 1, 2] : Perm (Fin 4)) : Set (Perm (Fin 4)))) = 6 ∧
    Nat.card (normalizer (zpowers (c[0, 1, 2, 3, 4] : Perm (Fin 5)) : Set (Perm (Fin 5)))) = 20 ∧
    Nat.card (normalizer (zpowers (ev c[0, 1, 2, 3, 4]) : Set (alternatingGroup (Fin 5)))) = 10 ∧
    Nat.card (normalizer (zpowers (c[0, 1, 2] : Perm (Fin 5)) : Set (Perm (Fin 5)))) = 12 ∧
    Nat.card (normalizer (zpowers (ev c[0, 1, 2]) : Set (alternatingGroup (Fin 5)))) = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_of _ _ (norm_powers 3 (by decide))]; decide +kernel
  · rw [card_of _ _ (norm_powers 5 (by decide))]; decide +kernel
  · rw [card_of _ _ (norm_powers 5 (by decide))]; decide +kernel
  · rw [card_of _ _ (norm_powers 3 (by decide))]; decide +kernel
  · rw [card_of _ _ (norm_powers 3 (by decide))]; decide +kernel

/-- An element `a ≠ e` with `aᵖ = e` generates a subgroup of order `p`. -/
theorem order_of_powers {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {a : G} (h : a ^ p = 1) (n : a ≠ 1) :
    zpowers a ∈ ofOrder G p := (Nat.card_zpowers a).trans (orderOf_eq_prime h n)

/-- The numbers of subgroups of order `3` and `5` in these groups. -/
theorem numbers_of_subgroups :
    (ofOrder (Perm (Fin 4)) 3).ncard = 4 ∧ (ofOrder (Perm (Fin 5)) 5).ncard = 6 ∧
    (ofOrder (alternatingGroup (Fin 5)) 5).ncard = 6 ∧ (ofOrder (Perm (Fin 5)) 3).ncard = 10 ∧
    (ofOrder (alternatingGroup (Fin 5)) 3).ncard = 10 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨a, b, c, d, e⟩ := four_normalisers
  obtain ⟨o1, o2, o3⟩ := orders
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := powers
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [count_prime (by rw [o1, f1]) _ (order_of_powers (a := c[0, 1, 2]) (by decide) (by decide))]
    have := card_mul_index (normalizer (zpowers (c[0, 1, 2] : Perm (Fin 4)) : Set (Perm (Fin 4))))
    rw [a, o1] at this; omega
  · rw [count_prime (by rw [o2, f2]) _ (order_of_powers (a := c[0, 1, 2, 3, 4]) (by decide) (by decide))]
    have := card_mul_index (normalizer (zpowers (c[0, 1, 2, 3, 4] : Perm (Fin 5)) : Set (Perm (Fin 5))))
    rw [b, o2] at this; omega
  · rw [count_prime (by rw [o3, f5]) _ (order_of_powers (a := ev c[0, 1, 2, 3, 4]) (by decide) (by decide))]
    have := card_mul_index (normalizer (zpowers (ev c[0, 1, 2, 3, 4]) : Set (alternatingGroup (Fin 5))))
    rw [c, o3] at this; omega
  · rw [count_prime (by rw [o2, f3]) _ (order_of_powers (a := c[0, 1, 2]) (by decide) (by decide))]
    have := card_mul_index (normalizer (zpowers (c[0, 1, 2] : Perm (Fin 5)) : Set (Perm (Fin 5))))
    rw [d, o2] at this; omega
  · rw [count_prime (by rw [o3, f4]) _ (order_of_powers (a := ev c[0, 1, 2]) (by decide) (by decide))]
    have := card_mul_index (normalizer (zpowers (ev c[0, 1, 2]) : Set (alternatingGroup (Fin 5))))
    rw [e, o3] at this; omega

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/orders-of-normalisers`. For every group `G` of
order `120` with a normal subgroup `N` of order `60` that has exactly ten subgroups of order `3`, and for each
of these ten, `P`: the numbers are `6`, `12` and `6`. The explanation: the ten are conjugate in `N`, `G` carries
them to each other, the normaliser in `N` has index `2` in the normaliser in `G`, and this has elements outside
`N`. The group of all permutations of `1, …, 5` with the even ones is an example. -/
theorem orders_of_normalisers :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (P : Subgroup G), Nat.card G = 120 →
      Nat.card N = 60 → {T : Subgroup G | T ≤ N ∧ Nat.card T = 3}.ncard = 10 → P ≤ N → Nat.card P = 3 →
      (Nat.card (normalizer (P : Set G) ⊓ N : Subgroup G) = 6 ∧ Nat.card (normalizer (P : Set G)) = 12 ∧
        {y : G | y ∈ normalizer (P : Set G) ∧ y ∉ N}.ncard = 6) ∧
      (∀ T ≤ N, Nat.card T = 3 → ∃ x ∈ N, P.map (MulAut.conj x).toMonoidHom = T) ∧
      (∀ g : G, P.map (MulAut.conj g).toMonoidHom ≤ N ∧ Nat.card (P.map (MulAut.conj g).toMonoidHom) = 3) ∧
      N.relIndex (normalizer (P : Set G)) = 2) ∧
    (Nat.card (Perm (Fin 5)) = 120 ∧ Nat.card (alternatingGroup (Fin 5)) = 60 ∧
      {T : Subgroup (Perm (Fin 5)) | T ≤ alternatingGroup (Fin 5) ∧ Nat.card T = 3}.ncard = 10) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun G _ N _ P cG cN ten le cP => ?_, orders.2.1, orders.2.2,
    (inside_count _ 3).trans numbers_of_subgroups.2.2.2.2⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have fac : (Nat.card N).factorization 3 = 1 := by rw [cN, powers.2.2.2.1]
  have syl : ∀ T ≤ N, Nat.card T = 3 → SylowIn 3 N T := fun T le c =>
    (sylowIn_iff 3 N T).2 ⟨le, by rw [fac, c, pow_one]⟩
  have cn : Nat.card (normalizer (P : Set G) ⊓ N : Subgroup G) = 6 := by
    have a := count_prime fac (P.subgroupOf N) (by
      change Nat.card _ = 3
      rw [← cP, ← card_map_of_injective N.subtype_injective, map_subgroupOf_eq_of_le le])
    rw [← inside_count, ten, ← subgroupOf_normalizer_eq le] at a
    have b := card_mul_index ((normalizer (P : Set G)).subgroupOf N)
    rw [← a, cN, ← card_map_of_injective N.subtype_injective, subgroupOf_map_subtype] at b
    omega
  have rel : N.relIndex (normalizer (P : Set G)) = 2 := by
    have top : normalizer (P : Set G) ⊔ N = ⊤ := by
      obtain ⟨Q, rfl⟩ := syl P le cP
      exact Sylow.normalizer_sup_eq_top Q
    rw [← relIndex_sup_right, top, relIndex_top_right]
    have := card_mul_index N
    rw [cG, cN] at this
    omega
  have cM : Nat.card (normalizer (P : Set G)) = 12 := by
    have := relIndex_mul_card N (normalizer (P : Set G))
    rw [rel, inf_comm, cn] at this
    omega
  refine ⟨⟨cn, cM, ?_⟩, fun T hT cT => ?_, fun g => ⟨?_, ?_⟩, rel⟩
  · have e : {y : G | y ∈ normalizer (P : Set G) ∧ y ∉ N} =
        (normalizer (P : Set G) : Set G) \ (normalizer (P : Set G) ⊓ N : Subgroup G) := by
      ext y
      exact ⟨fun h => ⟨h.1, fun k => h.2 k.2⟩, fun h => ⟨h.1, fun k => h.2 ⟨h.1, k⟩⟩⟩
    have c1 : ((normalizer (P : Set G) : Subgroup G) : Set G).ncard = 12 := cM
    have c2 : ((normalizer (P : Set G) ⊓ N : Subgroup G) : Set G).ncard = 6 := cn
    rw [e]
    refine (Set.ncard_sdiff (fun _ (h : _ ∈ normalizer (P : Set G) ⊓ N) => h.1)).trans ?_
    rw [c2]
    exact congrArg (· - 6) c1
  · obtain ⟨Q, rfl⟩ := syl P le cP
    obtain ⟨R, rfl⟩ := syl T hT cT
    obtain ⟨x, rfl⟩ := exists_smul_eq N Q R
    refine ⟨x, x.2, ?_⟩
    change _ = (Q.toSubgroup.map (MulAut.conj x).toMonoidHom).map N.subtype
    rw [map_map, map_map]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    exact ‹N.Normal›.conj_mem x (le hx) g
  · rw [card_map_of_injective (MulAut.conj g).injective, cP]

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/normalisers-in-permutations`. The four orders
are `6`, `20`, `10` and `12`. The explanation: there are four subgroups of order `3` among the permutations of
`1, 2, 3, 4`; the group of all permutations of `1, …, 5` has `24` elements of order `5`, six subgroups of order `5`,
all six in the group of even permutations, and ten subgroups of order `3`. In every finite group whose order is
divisible by `p` but not by `p²` the number of subgroups of order `p` times the order of the normaliser of one
of them is the order of the group. -/
theorem normalisers_in_permutations :
    (Nat.card (normalizer (zpowers (c[0, 1, 2] : Perm (Fin 4)) : Set (Perm (Fin 4)))) = 6 ∧
      Nat.card (normalizer (zpowers (c[0, 1, 2, 3, 4] : Perm (Fin 5)) : Set (Perm (Fin 5)))) = 20 ∧
      Nat.card (normalizer (zpowers (ev c[0, 1, 2, 3, 4]) : Set (alternatingGroup (Fin 5)))) = 10 ∧
      Nat.card (normalizer (zpowers (c[0, 1, 2] : Perm (Fin 5)) : Set (Perm (Fin 5)))) = 12) ∧
    (Nat.card (Perm (Fin 4)) = 24 ∧ Nat.card (Perm (Fin 5)) = 120 ∧ Nat.card (alternatingGroup (Fin 5)) = 60) ∧
    ((ofOrder (Perm (Fin 4)) 3).ncard = 4 ∧ {x : Perm (Fin 5) | orderOf x = 5}.ncard = 24 ∧
      (ofOrder (Perm (Fin 5)) 5).ncard = 6 ∧ (∀ T ∈ ofOrder (Perm (Fin 5)) 5, T ≤ alternatingGroup (Fin 5)) ∧
      (ofOrder (Perm (Fin 5)) 3).ncard = 10) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G → ¬ p ^ 2 ∣ Nat.card G →
      ∀ T ∈ ofOrder G p, (ofOrder G p).ncard * Nat.card (normalizer (T : Set G)) = Nat.card G) := by
  obtain ⟨a, b, c, d, -⟩ := four_normalisers
  obtain ⟨n1, n2, -, n4, -⟩ := numbers_of_subgroups
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨⟨a, b, c, d⟩, orders, ⟨n1, ?_, n2, fun T hT x hx => ?_, n4⟩, fun G _ _ p hp h1 h2 T hT => ?_⟩
  · have e : {x : Perm (Fin 5) | orderOf x = 5} =
        (Finset.univ.filter fun x : Perm (Fin 5) => x ^ 5 = 1 ∧ x ≠ 1 : Finset _) := by
      ext x; simp [orderOf_eq_prime_iff]
    rw [e, Set.ncard_coe_finset]; decide +kernel
  · have h5 : x ^ 5 = 1 := by
      have : (⟨x, hx⟩ : T) ^ Nat.card T = 1 := pow_card_eq_one'
      rw [show Nat.card T = 5 from hT] at this
      exact congrArg Subtype.val this
    have s := congrArg Perm.sign h5
    rw [map_pow, map_one] at s
    rw [Perm.mem_alternatingGroup]
    rcases Int.units_eq_one_or (Perm.sign x) with e | e
    · exact e
    · rw [e] at s; exact absurd s (by decide)
  · have : Fact p.Prime := ⟨hp⟩
    have f : (Nat.card G).factorization p = 1 := by
      have z : Nat.card G ≠ 0 := Nat.card_pos.ne'
      rw [← pow_one p, hp.pow_dvd_iff_le_factorization z] at h1
      rw [hp.pow_dvd_iff_le_factorization z] at h2
      omega
    rw [count_prime f T hT, mul_comm, card_mul_index]

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/six-subgroups-of-order-five`. For every group `G`
of order `60` with exactly six subgroups of order `5`, for each of them, `P`, and its normaliser `M`: `M` has `10`
elements, exactly four elements of order `5` and an element of order `2`; it is not normal in `G`, and it does
not contain two of the six subgroups. The explanation: `M` has index `6`, its elements of order `5` lie in `P`,
and `M` is its own normaliser. For the last note: if `Q` of order `5` carries `P` to itself, then `Q = P`. The
group of even permutations of `1, …, 5` is an example. -/
theorem six_subgroups_of_order_five :
    (∀ (G : Type*) [Group G] (P : Subgroup G), Nat.card G = 60 → (ofOrder G 5).ncard = 6 → P ∈ ofOrder G 5 →
      (Nat.card (normalizer (P : Set G)) = 10 ∧
        {x : G | x ∈ normalizer (P : Set G) ∧ orderOf x = 5}.ncard = 4 ∧
        ¬ (normalizer (P : Set G)).Normal ∧ (∃ x ∈ normalizer (P : Set G), orderOf x = 2) ∧
        ¬ ∃ Q ∈ ofOrder G 5, ∃ R ∈ ofOrder G 5, Q ≠ R ∧ Q ≤ normalizer (P : Set G) ∧
          R ≤ normalizer (P : Set G)) ∧
      (normalizer (P : Set G)).index = 6 ∧ (∀ x ∈ normalizer (P : Set G), orderOf x = 5 → x ∈ P) ∧
      normalizer (normalizer (P : Set G) : Set G) = normalizer (P : Set G) ∧
      ∀ Q ∈ ofOrder G 5, Q ≤ normalizer (P : Set G) → Q = P) ∧
    (Nat.card (alternatingGroup (Fin 5)) = 60 ∧ (ofOrder (alternatingGroup (Fin 5)) 5).ncard = 6) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun G _ P cG six hP => ?_, orders.2.2, numbers_of_subgroups.2.2.1⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have fac : (Nat.card G).factorization 5 = 1 := by rw [cG, powers.2.2.2.2.1]
  have ix := count_prime fac P hP
  have cP : Nat.card P = 5 := hP
  obtain ⟨S, rfl⟩ := (of_order_prime fac P).1 hP
  have cM : Nat.card (normalizer (S.toSubgroup : Set G)) = 10 := by
    have := card_mul_index (normalizer (S.toSubgroup : Set G))
    rw [← ix, six, cG] at this
    omega
  have inside : ∀ T : Subgroup G, IsPGroup 5 T → T ≤ normalizer (S.toSubgroup : Set G) → T ≤ S := fun T hT le => by
    have := hT.inf_normalizer_sylow S
    exact inf_eq_left.1 (this.symm.trans (inf_eq_left.2 le))
  have mem : ∀ x ∈ normalizer (S.toSubgroup : Set G), orderOf x = 5 → x ∈ S.toSubgroup := fun x hx o =>
    inside (zpowers x) (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, o, pow_one]))
      (zpowers_le.2 hx) (mem_zpowers x)
  have only : ∀ Q ∈ ofOrder G 5, Q ≤ normalizer (S.toSubgroup : Set G) → Q = S := fun Q hQ le =>
    eq_of_le_of_card_ge (inside Q (IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hQ)) le)
      (by rw [cP, show Nat.card Q = 5 from hQ])
  have own := S.normalizer_normalizer
  refine ⟨⟨cM, ?_, fun n => ?_, ?_, ?_⟩, by rw [← ix, six], mem, own, only⟩
  · have e : {x : G | x ∈ normalizer (S.toSubgroup : Set G) ∧ orderOf x = 5} = (S.toSubgroup : Set G) \ {1} := by
      ext x
      constructor
      · rintro ⟨h, o⟩
        exact ⟨mem x h o, by rintro rfl; simp at o⟩
      · rintro ⟨h, n1⟩
        refine ⟨le_normalizer h, orderOf_eq_prime ?_ n1⟩
        have : (⟨x, h⟩ : S.toSubgroup) ^ Nat.card S.toSubgroup = 1 := pow_card_eq_one'
        rw [cP] at this
        exact congrArg Subtype.val this
    rw [e, Set.ncard_sdiff_singleton_of_mem (one_mem S.toSubgroup)]
    change Nat.card S.toSubgroup - 1 = 4
    rw [cP]
  · have t := normalizer_eq_top_iff.2 n
    have : normalizer (S.toSubgroup : Set G) = ⊤ := own.symm.trans t
    rw [this, index_top] at ix
    omega
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (S.toSubgroup : Set G)) 2
      (by rw [cM]; norm_num)
    exact ⟨x, x.2, by rw [orderOf_coe, hx]⟩
  · rintro ⟨Q, hQ, R, hR, ne, a, b⟩
    exact ne ((only Q hQ a).trans (only R hR b).symm)

/-! ### The normaliser of the normaliser -/

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/climb-twice`. In the group of the eight
symmetries of a square, `r 1` is the quarter turn and `sr 0` a reflection `s`. The normaliser `K` of `{e, s}` is
`{e, r², s, r²s}`. It has index `2`, it is normal, its normaliser is the whole group, and so it is not its own
normaliser. In every finite group the normaliser of a Sylow subgroup is its own normaliser. -/
theorem climb_twice :
    (∃ H K : Subgroup (DihedralGroup 4), (∀ x, x ∈ H ↔ x = 1 ∨ x = .sr 0) ∧
      (∀ x, x ∈ K ↔ H.map (MulAut.conj x).toMonoidHom = H) ∧
      (∀ x, x ∈ K ↔ x = 1 ∨ x = .r 1 ^ 2 ∨ x = .sr 0 ∨ x = .r 1 ^ 2 * .sr 0) ∧
      K.index = 2 ∧ K.Normal ∧ normalizer (K : Set (DihedralGroup 4)) = ⊤ ∧
      normalizer (K : Set (DihedralGroup 4)) ≠ K) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧ orderOf (.r 1 : DihedralGroup 4) = 4) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G),
      normalizer (normalizer (S : Set G) : Set G) = normalizer (S : Set G)) := by
  have c8 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have mem : ∀ x : DihedralGroup 4, x ∈ normalizer (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) ↔
      x = 1 ∨ x = .r 1 ^ 2 ∨ x = .sr 0 ∨ x = .r 1 ^ 2 * .sr 0 := fun x => by
    rw [norm_powers 2 (by decide)]; revert x; decide +kernel
  have ix : (normalizer (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4))).index = 2 := by
    have := card_mul_index (normalizer (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)))
    rw [c8, card_of _ _ mem, show (Finset.univ.filter fun x : DihedralGroup 4 =>
      x = 1 ∨ x = .r 1 ^ 2 ∨ x = .sr 0 ∨ x = .r 1 ^ 2 * .sr 0).card = 4 by decide +kernel] at this
    omega
  have nor := normal_of_index_eq_two ix
  refine ⟨⟨zpowers (.sr 0 : DihedralGroup 4), normalizer (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)),
    JustBeforeEverything.mem_powers (by decide), fun x => mem_norm, mem, ix, nor, normalizer_eq_top_iff.2 nor,
    fun e => ?_⟩, ⟨c8, DihedralGroup.orderOf_r_one⟩, fun G _ _ p _ S => S.normalizer_normalizer⟩
  rw [normalizer_eq_top_iff.2 nor] at e
  rw [← e, index_top] at ix
  omega

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/normal-normaliser`. In every finite group, a
Sylow subgroup whose normaliser is normal is itself normal. The steps: the normaliser is its own normaliser;
the normaliser of a normal subgroup is `G`; and `N_G(S) = G` says that `S` is normal. -/
theorem normal_normaliser (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G) :
    ((normalizer (S : Set G)).Normal → S.toSubgroup.Normal) ∧
    normalizer (normalizer (S : Set G) : Set G) = normalizer (S : Set G) ∧
    (∀ H : Subgroup G, H.Normal ↔ normalizer (H : Set G) = ⊤) :=
  ⟨S.normal_of_normalizer_normal, S.normalizer_normalizer, fun _ => normalizer_eq_top_iff.symm⟩

/-! ### Orbits under one Sylow subgroup -/

/-- The subgroup of `A₅` that consists of `e` and the three products of two disjoint swaps of `1, 2, 3, 4`. -/
def V5 : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {x | x.1 = 1 ∨ x.1 = c[0, 1] * c[2, 3] ∨ x.1 = c[0, 2] * c[1, 3] ∨ x.1 = c[0, 3] * c[1, 2]}
  one_mem' := .inl rfl
  mul_mem' := by
    have key : ∀ a b : Perm (Fin 5),
        (a = 1 ∨ a = c[0, 1] * c[2, 3] ∨ a = c[0, 2] * c[1, 3] ∨ a = c[0, 3] * c[1, 2]) →
        (b = 1 ∨ b = c[0, 1] * c[2, 3] ∨ b = c[0, 2] * c[1, 3] ∨ b = c[0, 3] * c[1, 2]) →
        (a * b = 1 ∨ a * b = c[0, 1] * c[2, 3] ∨ a * b = c[0, 2] * c[1, 3] ∨ a * b = c[0, 3] * c[1, 2]) := by
      rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    exact fun {a b} => key a.1 b.1
  inv_mem' := by
    have key : ∀ a : Perm (Fin 5),
        (a = 1 ∨ a = c[0, 1] * c[2, 3] ∨ a = c[0, 2] * c[1, 3] ∨ a = c[0, 3] * c[1, 2]) →
        (a⁻¹ = 1 ∨ a⁻¹ = c[0, 1] * c[2, 3] ∨ a⁻¹ = c[0, 2] * c[1, 3] ∨ a⁻¹ = c[0, 3] * c[1, 2]) := by
      rintro _ (rfl | rfl | rfl | rfl) <;> decide
    exact fun {a} => key a.1

/-- What it means to be in `V5`. -/
theorem mem_V5 (x : alternatingGroup (Fin 5)) : x ∈ V5 ↔
    x.1 = 1 ∨ x.1 = c[0, 1] * c[2, 3] ∨ x.1 = c[0, 2] * c[1, 3] ∨ x.1 = c[0, 3] * c[1, 2] := Iff.rfl

/-- The half turn of a regular polygon with ten corners lies in every Sylow `2`-subgroup. -/
theorem half_turn (S : Sylow 2 (DihedralGroup 10)) : (.r 5 : DihedralGroup 10) ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o : orderOf (.r 5 : DihedralGroup 10) = 2 := orderOf_eq_prime (by decide) (by decide)
  have le : zpowers (.r 5) ≤ normalizer (S : Set (DihedralGroup 10)) := zpowers_le.2 <|
    mem_normalizer_fintype fun x hx => by
      have : ∀ x : DihedralGroup 10, .r 5 * x * (.r 5)⁻¹ = x := by decide
      rwa [this]
  have := (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, o, pow_one])).inf_normalizer_sylow S
  exact inf_eq_left.1 (this.symm.trans (inf_eq_left.2 le)) (mem_zpowers _)

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/size-of-an-orbit`. For any two different Sylow
`p`-subgroups `S` and `R` in the four cases, the number of subgroups `sRs⁻¹` with `s` in `S` is `2`, `4`, `3`, `2`, and
the orders of `S` and `S ∩ R` are those of the explanation; in the last case `S ∩ R` consists of `e` and the half
turn. In each case there are two different ones. In every finite group the elements of `S` that carry `R` to itself are
those of `S ∩ R`, and the number of subgroups `sRs⁻¹` times the order of `S ∩ R` is the order of `S`. -/
theorem size_of_an_orbit :
    ((∀ S R : Sylow 2 (Perm (Fin 4)), S ≠ R → (carried S.toSubgroup R).ncard = 2 ∧
        Nat.card S = 8 ∧ Nat.card (S.toSubgroup ⊓ R : Subgroup _) = 4) ∧
      (∀ S R : Sylow 2 (alternatingGroup (Fin 5)), S ≠ R → (carried S.toSubgroup R).ncard = 4 ∧
        Nat.card S = 4 ∧ Nat.card (S.toSubgroup ⊓ R : Subgroup _) = 1) ∧
      (∀ S R : Sylow 3 (alternatingGroup (Fin 5)), S ≠ R → (carried S.toSubgroup R).ncard = 3 ∧
        Nat.card S = 3 ∧ Nat.card (S.toSubgroup ⊓ R : Subgroup _) = 1) ∧
      (∀ S R : Sylow 2 (DihedralGroup 10), S ≠ R → (carried S.toSubgroup R).ncard = 2 ∧
        Nat.card S = 4 ∧ ∀ x, x ∈ S.toSubgroup ⊓ R ↔ x = 1 ∨ x = .r 5)) ∧
    ((∃ S R : Sylow 2 (Perm (Fin 4)), S ≠ R) ∧ (∃ S R : Sylow 2 (alternatingGroup (Fin 5)), S ≠ R) ∧
      (∃ S R : Sylow 3 (alternatingGroup (Fin 5)), S ≠ R) ∧ ∃ S R : Sylow 2 (DihedralGroup 10), S ≠ R) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S R : Sylow p G),
      (∀ s ∈ S, R.toSubgroup.map (MulAut.conj s).toMonoidHom = R ↔ s ∈ S.toSubgroup ⊓ R) ∧
      (carried S.toSubgroup R).ncard * Nat.card (S.toSubgroup ⊓ R : Subgroup G) = Nat.card S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨-, -, -, f1, -, f2, f3, f4, -⟩ := powers
  have c20 : Nat.card (DihedralGroup 10) = 20 := by rw [DihedralGroup.nat_card]
  refine ⟨⟨fun S R ne => ?_, fun S R ne => ?_, fun S R ne => ?_, fun S R ne => ?_⟩,
    ⟨two_sylows c[0, 1] c[1, 2] 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      two_sylows (ev (c[0, 1] * c[2, 3])) (ev (c[0, 1] * c[2, 4])) 1 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide),
      two_sylows (ev c[0, 1, 2]) (ev c[0, 1, 3]) 1 1 2 (by decide) (by decide) (by decide)
        (by decide) (by decide),
      two_sylows (.sr 0) (.sr 2) 1 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    fun G _ _ p _ S R => ⟨fun s hs => mem_norm.symm.trans ((orbit_size S R).1 s hs), (orbit_size S R).2.2⟩⟩
  · have cS : Nat.card S = 8 := by rw [S.card_eq_multiplicity, orders.1, f3]; rfl
    have m := (orbit_size S R).2.2
    obtain ⟨n1, le⟩ := (orbit_bounds S).2 R ne
    have three : Nat.card (Sylow 2 (Perm (Fin 4))) ∣ 3 := by
      have := card_mul_index S.toSubgroup
      rw [orders.1, show Nat.card S.toSubgroup = 8 from cS] at this
      exact (show S.toSubgroup.index = 3 by omega) ▸ S.card_dvd_index
    have := Nat.le_of_dvd (by decide) three
    rw [cS] at m
    generalize (carried S.toSubgroup R).ncard = k at *
    have k0 : k ≠ 0 := by rintro rfl; omega
    obtain rfl : k = 2 := by omega
    exact ⟨rfl, cS, by omega⟩
  · have cV : Nat.card V5 = 2 ^ (Nat.card (alternatingGroup (Fin 5))).factorization 2 := by
      rw [orders.2.2, f2, card_of _ _ mem_V5]; decide +kernel
    have cS : Nat.card S = 4 := by rw [S.card_eq_multiplicity, orders.2.2, f2]; rfl
    have bot := trivial_meet (Sylow.ofCard V5 cV) (by rw [Sylow.card_eq_multiplicity, orders.2.2, f2]) (by
      intro x hx
      replace hx := (mem_V5 x).1 hx
      change _ → ∀ y, _ → y ∈ V5
      simp only [mem_V5]
      revert x
      decide +kernel) S R ne
    have m := (orbit_size S R).2.2
    rw [bot, card_bot, mul_one, cS] at m
    exact ⟨m, cS, by rw [bot, card_bot]⟩
  · have cS : Nat.card S = 3 := by rw [S.card_eq_multiplicity, orders.2.2, f1, pow_one]
    have m := (orbit_size S R).2.2
    have n1 := ((orbit_bounds S).2 R ne).1
    rw [cS] at m
    have := (Nat.dvd_prime Nat.prime_three).1 (Dvd.intro _ m)
    have k := this.resolve_left n1
    rw [k] at m
    exact ⟨k, cS, by omega⟩
  · have cS : Nat.card S = 4 := by rw [S.card_eq_multiplicity, c20, f4]; rfl
    have m := (orbit_size S R).2.2
    have n1 := ((orbit_bounds S).2 R ne).1
    have o : orderOf (.r 5 : DihedralGroup 10) = 2 := orderOf_eq_prime (by decide) (by decide)
    have le : zpowers (.r 5) ≤ S.toSubgroup ⊓ R := zpowers_le.2 ⟨half_turn S, half_turn R⟩
    have d := card_dvd_of_le le
    rw [Nat.card_zpowers, o] at d
    obtain ⟨j, hj⟩ := d
    rw [cS, hj] at m
    have m' : (carried S.toSubgroup R).ncard * j = 2 := by linarith
    have k := ((Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ m')).resolve_left n1
    refine ⟨k, cS, fun x => ?_⟩
    rw [k] at m'
    rw [← eq_of_le_of_card_ge le (by rw [hj, Nat.card_zpowers, o]; omega)]
    exact JustBeforeEverything.mem_powers (by decide) x

/-- The subgroup of `A₆` that is generated by `(1 2 3)` and `(4 5 6)`, as the list of its nine elements. -/
def nine : Subgroup (alternatingGroup (Fin 6)) where
  carrier := {x | ∃ i j : Fin 3, x.1 = c[0, 1, 2] ^ i.1 * c[3, 4, 5] ^ j.1}
  one_mem' := ⟨0, 0, rfl⟩
  mul_mem' := by
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    change ∃ m n : Fin 3, _ = _
    dsimp only [MulMemClass.mk_mul_mk]
    clear * -
    revert i j k l
    decide +kernel
  inv_mem' := by
    rintro ⟨a, _⟩ ⟨i, j, rfl⟩
    change ∃ m n : Fin 3, _ = _
    dsimp only [InvMemClass.coe_inv]
    clear * -
    revert i j
    decide +kernel

/-- The maps `x ↦ 4ⁱx + b` of the residues modulo `19`, written as pairs `(i, b)` with `i` modulo `9`. -/
@[ext] structure Affine where
  /-- The exponent of `4`. -/
  i : ZMod 9
  /-- The image of `0`. -/
  b : ZMod 19
  deriving DecidableEq, Fintype

/-- `(i, b)(j, c)` is first `(j, c)` and then `(i, b)`. -/
instance : Mul Affine := ⟨fun x y => ⟨x.i + y.i, x.b + 4 ^ x.i.val * y.b⟩⟩

/-- The map `x ↦ x`. -/
instance : One Affine := ⟨⟨0, 0⟩⟩

/-- The way back. -/
instance : Inv Affine := ⟨fun x => ⟨-x.i, -(4 ^ (-x.i).val * x.b)⟩⟩

/-- These maps form a group. -/
instance : Group Affine :=
  Group.ofLeftAxioms
    (fun x y z => Affine.ext (add_assoc _ _ _) (by
      have add : ∀ i j : ZMod 9, (4 : ZMod 19) ^ (i + j).val = 4 ^ i.val * 4 ^ j.val := by decide +kernel
      change x.b + 4 ^ x.i.val * y.b + 4 ^ (x.i + y.i).val * z.b =
        x.b + 4 ^ x.i.val * (y.b + 4 ^ y.i.val * z.b)
      rw [add]; ring))
    (fun x => Affine.ext (zero_add _) (by
      change 0 + 4 ^ (0 : ZMod 9).val * x.b = x.b
      rw [ZMod.val_zero]; ring))
    (fun x => Affine.ext (neg_add_cancel _) (neg_add_cancel _))

/-- The maps `x ↦ 4ⁱx`. -/
def turns : Subgroup Affine where
  carrier := {x | x.b = 0}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x.b + 4 ^ x.i.val * y.b = 0
    rw [show x.b = 0 from hx, show y.b = 0 from hy]; ring
  inv_mem' := by
    intro x hx
    change -(4 ^ (-x.i).val * x.b) = 0
    rw [show x.b = 0 from hx]; ring

/-- In a group in which the Sylow `3`-subgroups have order `9` and meet only in `e`, their number is `1` more
than a multiple of `9`. -/
theorem one_mod_nine {G : Type*} [Group G] [Finite G] (c : ∀ S : Sylow 3 G, Nat.card S = 9)
    (h : ∀ S R : Sylow 3 G, S ≠ R → S.toSubgroup ⊓ R = ⊥) : Nat.card (Sylow 3 G) % 9 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := G)
  refine count_mod S 9 fun R ne => ?_
  have := (orbit_size S R).2.2
  rw [h S R ne, card_bot, mul_one, (orbit_size S R).2.1, c] at this
  rw [this]

/-- Drill `dev.grp.sylow.normaliser-self-normalising.back-inside/numbers-excluded`. For every finite group in which
the Sylow `3`-subgroups have order `9` and any two different ones have only `e` in common, under conjugation by
one of them, `S`, the orbit of `S` has one member and every other orbit has `9`. So the number is `1` more than a
multiple of `9`, and not `4`, `7` or `13`. The numbers `10` and `19` occur: `10` in the group of even permutations of
`1, …, 6`, and `19` in the group of the maps `x ↦ 4ⁱx + b` of the residues modulo `19`. The numbers `4`, `7` and `13` are
`1` modulo `3`. -/
theorem numbers_excluded :
    (∀ (G : Type*) [Group G] [Finite G], (∀ S : Sylow 3 G, Nat.card S = 9) →
      (∀ S R : Sylow 3 G, S ≠ R → S.toSubgroup ⊓ R = ⊥) →
      (Nat.card (Sylow 3 G) ≠ 4 ∧ Nat.card (Sylow 3 G) ≠ 7 ∧ Nat.card (Sylow 3 G) ≠ 13) ∧
      Nat.card (Sylow 3 G) % 9 = 1 ∧
      ∀ S : Sylow 3 G, carried S.toSubgroup S = {S.toSubgroup} ∧
        ∀ R : Sylow 3 G, S ≠ R → (carried S.toSubgroup R).ncard = 9) ∧
    ((∀ S : Sylow 3 (alternatingGroup (Fin 6)), Nat.card S = 9) ∧
      (∀ S R : Sylow 3 (alternatingGroup (Fin 6)), S ≠ R → S.toSubgroup ⊓ R = ⊥) ∧
      Nat.card (Sylow 3 (alternatingGroup (Fin 6))) = 10) ∧
    ((∀ S : Sylow 3 Affine, Nat.card S = 9) ∧ (∀ S R : Sylow 3 Affine, S ≠ R → S.toSubgroup ⊓ R = ⊥) ∧
      Nat.card (Sylow 3 Affine) = 19) ∧
    (4 % 3 = 1 ∧ 7 % 3 = 1 ∧ 13 % 3 = 1 ∧ 9 ∣ 10 - 1 ∧ 9 ∣ 19 - 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨-, -, -, -, -, -, -, -, f1, f2, -⟩ := powers
  refine ⟨fun G _ _ c h => ?_, ?_, ?_, by decide⟩
  · have := one_mod_nine c h
    refine ⟨⟨by omega, by omega, by omega⟩, this, fun S => ⟨(orbit_bounds S).1, fun R ne => ?_⟩⟩
    have := (orbit_size S R).2.2
    rwa [h S R ne, card_bot, mul_one, c] at this
  · have o : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
    have c : ∀ S : Sylow 3 (alternatingGroup (Fin 6)), Nat.card S = 9 := fun S => by
      rw [S.card_eq_multiplicity, o, f1]; rfl
    have cn : Nat.card nine = 3 ^ (Nat.card (alternatingGroup (Fin 6))).factorization 3 := by
      rw [o, f1, card_of nine (fun x => ∃ i j : Fin 3, x.1 = c[0, 1, 2] ^ i.1 * c[3, 4, 5] ^ j.1)
        fun _ => Iff.rfl]
      decide +kernel
    have all : ∀ (i j : Fin 3) (y : Perm (Fin 6)),
        (c[0, 1, 2] ^ i.1 * c[3, 4, 5] ^ j.1 : Perm (Fin 6)) ≠ 1 → Perm.sign y = 1 →
        y * (c[0, 1, 2] ^ i.1 * c[3, 4, 5] ^ j.1) = c[0, 1, 2] ^ i.1 * c[3, 4, 5] ^ j.1 * y →
        ∃ k l : Fin 3, y = c[0, 1, 2] ^ k.1 * c[3, 4, 5] ^ l.1 := by decide +kernel
    have bot := trivial_meet (Sylow.ofCard nine cn) (by rw [Sylow.card_eq_multiplicity, o, f1]) (by
      rintro ⟨x, _⟩ ⟨i, j, rfl⟩ x1 y e
      exact all i j y (fun h => x1 (Subtype.ext h)) y.2 (congrArg Subtype.val e))
    refine ⟨c, bot, ?_⟩
    have m := one_mod_nine c bot
    obtain ⟨S, R, ne⟩ := two_sylows (p := 3) (G := alternatingGroup (Fin 6)) ⟨c[0, 1, 2], Perm.mem_alternatingGroup.2 (by decide)⟩
      ⟨c[0, 1, 3], Perm.mem_alternatingGroup.2 (by decide)⟩ 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have two := ((orbit_bounds S).2 R ne).2
    have pos : 0 < (carried S.toSubgroup R).ncard := Nat.pos_of_ne_zero fun z => by
      have := (orbit_size S R).2.2
      rw [z, c] at this; omega
    have d := S.card_dvd_index
    have ix := card_mul_index S.toSubgroup
    rw [o, show Nat.card S.toSubgroup = 9 from c S] at ix
    rw [show S.toSubgroup.index = 40 by omega] at d
    have le := Nat.le_of_dvd (by decide) d
    generalize Nat.card (Sylow 3 (alternatingGroup (Fin 6))) = n at *
    interval_cases n <;> omega
  · have o : Nat.card Affine = 171 := by rw [Nat.card_eq_fintype_card]; decide +kernel
    have c : ∀ S : Sylow 3 Affine, Nat.card S = 9 := fun S => by rw [S.card_eq_multiplicity, o, f2]; rfl
    have cn : Nat.card turns = 3 ^ (Nat.card Affine).factorization 3 := by
      rw [o, f2, card_of turns (fun x => x.b = 0) fun _ => Iff.rfl]
      decide +kernel
    have all : ∀ x : Affine, x.b = 0 → x ≠ 1 → ∀ y : Affine, y * x = x * y → y.b = 0 := by decide +kernel
    have bot := trivial_meet (Sylow.ofCard turns cn) (by rw [Sylow.card_eq_multiplicity, o, f2]) all
    refine ⟨c, bot, ?_⟩
    obtain ⟨S, R, ne⟩ := two_sylows (p := 3) (G := Affine) ⟨3, 0⟩ ⟨-3, 1⟩ 1 1 19 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    have two := ((orbit_bounds S).2 R ne).2
    have n9 : (carried S.toSubgroup R).ncard = 9 := by
      have := (orbit_size S R).2.2
      rwa [bot S R ne, card_bot, mul_one, c] at this
    have d := S.card_dvd_index
    have ix := card_mul_index S.toSubgroup
    rw [o, show Nat.card S.toSubgroup = 9 from c S] at ix
    rw [show S.toSubgroup.index = 19 by omega] at d
    exact ((Nat.dvd_prime (by norm_num)).1 d).resolve_left (by omega)

end Arche.Drills.Items.BackInside
