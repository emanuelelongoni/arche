import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Certificates for the fixed drills of `dev.grp.sylow.sylow-of-subgroup.cut-and-divide`. `Sylow p G` is
the type of the Sylow `p`-subgroups of `G`, and `Nat.card (Sylow p G)` their number `n_p(G)`. `S ⊓ N` is the
intersection, `S.subgroupOf N` the same as a subgroup of `N`, and `S.map (QuotientGroup.mk' N)` the image of
`S` in `G/N`. For a prime `p` and a finite group, `p ^ (Nat.card G).factorization p` is the full power of `p`
in the order. The things `1, 2, 3, 4` are written `0, 1, 2, 3`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.CutAndDivide

open Equiv (Perm swap)
open Subgroup (zpowers)

/-! ### Cut and divide -/

/-- The order of a subgroup is the order of its part in `N` times the order of its image in `G/N`. -/
theorem split {G : Type*} [Group G] (N S : Subgroup G) [N.Normal] :
    Nat.card (S ⊓ N : Subgroup G) * Nat.card (S.map (QuotientGroup.mk' N)) = Nat.card S := by
  have h := Subgroup.card_ker_mul_card_range ((QuotientGroup.mk' N).comp S.subtype)
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at h
  rw [← h]
  congr 1
  refine Nat.card_congr ⟨fun x => ⟨⟨x, x.2.1⟩, ?_⟩, fun x => ⟨x.1, x.1.2, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact (QuotientGroup.eq_one_iff _).2 x.2.2
  · exact (QuotientGroup.eq_one_iff _).1 x.2

/-- In a finite group the Sylow `p`-subgroups are the subgroups whose order is the full power of `p`. -/
theorem sylow_iff {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (K : Subgroup G) :
    (∃ P : Sylow p G, (P : Subgroup G) = K) ↔ Nat.card K = p ^ (Nat.card G).factorization p :=
  ⟨by rintro ⟨P, rfl⟩; exact P.card_eq_multiplicity, fun h => ⟨Sylow.ofCard K h, rfl⟩⟩

/-- The only way to write `8`, or `9`, as a divisor of `12` times a divisor of `30`. -/
theorem two_parts : (∀ a c : ℕ, a * c = 8 → a ∣ 12 → c ∣ 30 → a = 4 ∧ c = 2) ∧
    ∀ a c : ℕ, a * c = 9 → a ∣ 12 → c ∣ 30 → a = 3 ∧ c = 3 := by
  constructor <;> intro a c h ha hc
  · have h1 : a ≤ 8 := Nat.le_of_dvd (by norm_num) ⟨c, h.symm⟩
    have h2 : c ≤ 8 := Nat.le_of_dvd (by norm_num) ⟨a, by rw [mul_comm, h]⟩
    interval_cases a <;> interval_cases c <;> simp_all
  · have h1 : a ≤ 9 := Nat.le_of_dvd (by norm_num) ⟨c, h.symm⟩
    have h2 : c ≤ 9 := Nat.le_of_dvd (by norm_num) ⟨a, by rw [mul_comm, h]⟩
    interval_cases a <;> interval_cases c <;> simp_all

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/orders-of-the-parts`. In every group of order `360`
with a normal subgroup `N` of order `12`, a subgroup `S` of order `8` and one `T` of order `9`, the four
numbers are `4`, `2`, `3`, `3`. The order of a subgroup is always the product of the two parts, and the
numbers are the full powers of `2` and of `3` in `12` and in `360/12 = 30`. There is such a group. -/
theorem orders_of_the_parts :
    (∀ (G : Type*) [Group G] (N S T : Subgroup G) [N.Normal],
      Nat.card G = 360 → Nat.card N = 12 → Nat.card S = 8 → Nat.card T = 9 →
      Nat.card (S ⊓ N : Subgroup G) = 4 ∧ Nat.card (S.map (QuotientGroup.mk' N)) = 2 ∧
      Nat.card (T ⊓ N : Subgroup G) = 3 ∧ Nat.card (T.map (QuotientGroup.mk' N)) = 3 ∧
      Nat.card (G ⧸ N) = 30) ∧
    (∀ (G : Type*) [Group G] (N S : Subgroup G) [N.Normal],
      Nat.card (S ⊓ N : Subgroup G) * Nat.card (S.map (QuotientGroup.mk' N)) = Nat.card S) ∧
    (360 = 2 ^ 3 * 3 ^ 2 * 5 ∧ 12 = 2 ^ 2 * 3 ∧ 30 = 2 * 3 * 5) ∧
    (∃ N S T : Subgroup (Multiplicative (ZMod 360)), N.Normal ∧ Nat.card (Multiplicative (ZMod 360)) = 360 ∧
      Nat.card N = 12 ∧ Nat.card S = 8 ∧ Nat.card T = 9) := by
  refine ⟨fun G _ N S T _ hG hN hS hT => ?_, fun G _ N S _ => split N S, by norm_num, ?_⟩
  · have q : Nat.card (G ⧸ N) = 30 := by
      have := N.card_eq_card_quotient_mul_card_subgroup
      rw [hG, hN] at this
      omega
    have s := split N S
    have t := split N T
    have sN := Subgroup.card_dvd_of_le (inf_le_right : S ⊓ N ≤ N)
    have tN := Subgroup.card_dvd_of_le (inf_le_right : T ⊓ N ≤ N)
    have sQ := Subgroup.card_subgroup_dvd_card (S.map (QuotientGroup.mk' N))
    have tQ := Subgroup.card_subgroup_dvd_card (T.map (QuotientGroup.mk' N))
    rw [hS] at s
    rw [hT] at t
    rw [hN] at sN tN
    rw [q] at sQ tQ
    obtain ⟨h1, h2⟩ := two_parts.1 _ _ s sN sQ
    obtain ⟨h3, h4⟩ := two_parts.2 _ _ t tN tQ
    exact ⟨h1, h2, h3, h4, q⟩
  · have C : Nat.card (Multiplicative (ZMod 360)) = 360 := by simp
    have o (d : ℕ) (hd : d ∣ 360) : ∃ K : Subgroup (Multiplicative (ZMod 360)), Nat.card K = d := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod 360))
      refine ⟨zpowers (g ^ (360 / d)), ?_⟩
      rw [C] at hg
      rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
        Nat.div_div_self hd (by norm_num)]
    obtain ⟨N, hN⟩ := o 12 (by norm_num)
    obtain ⟨S, hS⟩ := o 8 (by norm_num)
    obtain ⟨T, hT⟩ := o 9 (by norm_num)
    exact ⟨N, S, T, inferInstance, C, hN, hS, hT⟩

/-- If `G` carries each element of `A` to each other one, and `f` respects this, then all fibres of `f` have
the same size, and the number of values of `f` divides the number of elements of `A`. -/
theorem equal_fibres (G : Type*) {A B : Type*} [Group G] [MulAction G A] [MulAction.IsPretransitive G A]
    [Finite A] [Nonempty A] (f : A → B) (resp : ∀ (g : G) (a b : A), f a = f b → f (g • a) = f (g • b)) :
    (∀ a b : A, Nat.card {x // f x = f a} = Nat.card {x // f x = f b}) ∧
      Nat.card (Set.range f) ∣ Nat.card A := by
  have e : ∀ a b : A, Nat.card {x // f x = f a} = Nat.card {x // f x = f b} := by
    intro a b
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
    refine Nat.card_congr ⟨fun x => ⟨g • x, resp g _ _ x.2⟩, fun x => ⟨g⁻¹ • x.1, ?_⟩, fun x => ?_, fun x => ?_⟩
    · simpa using resp g⁻¹ _ _ x.2
    · simp
    · simp
  refine ⟨e, ?_⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  have := Fintype.ofFinite (Set.range f)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Set.rangeFactorization f)), Nat.card_sigma,
    Finset.sum_congr rfl (g := fun _ => Nat.card {x // f x = f a}), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  · exact Dvd.intro _ rfl
  · rintro ⟨_, b, rfl⟩ -
    rw [e a b]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Subtype.ext_iff)

/-- The part of a Sylow subgroup in a normal subgroup `N` is a Sylow subgroup of `N`. -/
theorem sylow_cut {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (N : Subgroup G) [N.Normal]
    (R : Sylow p G) : ∃ Q : Sylow p N, (Q : Subgroup N) = (R : Subgroup G).subgroupOf N := by
  refine (sylow_iff p _).2 ?_
  have hp : p.Prime := Fact.out
  have h := split N (R : Subgroup G)
  have i := (R.mapSurjective (QuotientGroup.mk'_surjective N)).card_eq_multiplicity
  rw [Sylow.coe_mapSurjective] at i
  rw [i, R.card_eq_multiplicity, N.card_eq_card_quotient_mul_card_subgroup,
    Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply, pow_add, mul_comm] at h
  rw [← Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h, ← Subgroup.inf_subgroupOf_right]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv

/-- A Sylow subgroup of a subgroup `H` is the part in `H` of a Sylow subgroup of `G`. -/
theorem sylow_extend {G : Type*} [Group G] {p : ℕ} (H : Subgroup G) (Q : Sylow p H) :
    ∃ R : Sylow p G, (R : Subgroup G).subgroupOf H = Q := Q.exists_comap_subtype_eq

/-- The numbers for `N` and for `G/N` divide the number for `G`, because over each Sylow subgroup of `N`,
and over each one of `G/N`, there are equally many of `G`. -/
theorem numbers_divide {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal] :
    (Nat.card (Sylow p N) ∣ Nat.card (Sylow p G) ∧ Nat.card (Sylow p (G ⧸ N)) ∣ Nat.card (Sylow p G)) ∧
    (∀ R R' : Sylow p G,
      Nat.card {T : Sylow p G // (T : Subgroup G) ⊓ N = ↑R ⊓ N} =
        Nat.card {T : Sylow p G // (T : Subgroup G) ⊓ N = ↑R' ⊓ N} ∧
      Nat.card {T : Sylow p G // (T : Subgroup G).map (QuotientGroup.mk' N) = (R : Subgroup G).map (QuotientGroup.mk' N)} =
        Nat.card {T : Sylow p G // (T : Subgroup G).map (QuotientGroup.mk' N) = (R' : Subgroup G).map (QuotientGroup.mk' N)}) := by
  have A := equal_fibres G (fun T : Sylow p G => (T : Subgroup G) ⊓ N) fun g a b h => by
    ext x
    have h' := SetLike.ext_iff.1 h (g⁻¹ * x * g)
    have n : g⁻¹ * x * g ∈ N ↔ x ∈ N := by
      simpa using (Subgroup.Normal.mem_comm_iff ‹N.Normal› (a := g⁻¹ * x) (b := g))
    simpa [Subgroup.mem_inf, n, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, MulAut.inv_def, MulAut.conj_symm_apply] using h'
  have B := equal_fibres G (fun T : Sylow p G => (T : Subgroup G).map (QuotientGroup.mk' N)) fun g a b h => by
    have m : ∀ T : Sylow p G, ((g • T : Sylow p G) : Subgroup G).map (QuotientGroup.mk' N) =
        ((T : Subgroup G).map (QuotientGroup.mk' N)).map (MulAut.conj (g : G ⧸ N)).toMonoidHom := by
      intro T
      rw [Sylow.coe_subgroup_smul, Subgroup.map_map]
      change ((T : Subgroup G).map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' N) = _
      rw [Subgroup.map_map]
      rfl
    change Subgroup.map _ _ = Subgroup.map _ _
    rw [m, m]
    exact congrArg _ h
  refine ⟨⟨?_, ?_⟩, fun R R' => ⟨A.1 R R', B.1 R R'⟩⟩
  · convert A.2 using 1
    refine Nat.card_congr (Equiv.ofBijective (fun Q => ⟨(Q : Subgroup N).map N.subtype, ?_⟩) ⟨?_, ?_⟩)
    · obtain ⟨R, hR⟩ := sylow_extend N Q
      exact ⟨R, by simp only [← hR, Subgroup.subgroupOf_map_subtype]⟩
    · intro Q Q' h
      exact Sylow.ext (Subgroup.map_injective N.subtype_injective (congrArg Subtype.val h))
    · rintro ⟨_, R, rfl⟩
      obtain ⟨Q, hQ⟩ := sylow_cut N R
      exact ⟨Q, Subtype.ext (by simp only [hQ, Subgroup.subgroupOf_map_subtype])⟩
  · convert B.2 using 1
    refine Nat.card_congr (Equiv.ofBijective (fun Q => ⟨(Q : Subgroup (G ⧸ N)), ?_⟩) ⟨?_, ?_⟩)
    · obtain ⟨R, hR⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective N) p Q
      exact ⟨R, by simp only [← hR, Sylow.coe_mapSurjective]⟩
    · intro Q Q' h
      exact Sylow.ext (congrArg Subtype.val h)
    · rintro ⟨_, R, rfl⟩
      exact ⟨R.mapSurjective (QuotientGroup.mk'_surjective N), rfl⟩

/-- A normal Sylow `p`-subgroup is the only one. -/
theorem one_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (n : (P : Subgroup G).Normal) : Nat.card (Sylow p G) = 1 :=
  have := P.unique_of_normal n
  Nat.card_unique

/-- In a group of prime order there is one Sylow `p`-subgroup for each `p`. -/
theorem one_of_prime {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (h : (Nat.card G).Prime) :
    Nat.card (Sylow p G) = 1 := by
  have := Fact.mk h
  have P : Sylow p G := default
  refine one_of_normal P ?_
  rcases (P : Subgroup G).eq_bot_or_eq_top_of_prime_card with e | e <;> rw [e] <;> infer_instance

/-- If a Sylow subgroup has index `3` and is not normal, there are three. -/
theorem three_of_index {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (i : (P : Subgroup G).index = 3) (n : ¬ (P : Subgroup G).Normal) : Nat.card (Sylow p G) = 3 := by
  refine ((Nat.dvd_prime Nat.prime_three).1 (i ▸ P.card_dvd_index)).resolve_left fun h => n ?_
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact P.normal_of_subsingleton

/-- The order of a subgroup with decidable membership can be counted. -/
theorem count {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [DecidablePred (· ∈ K)] (n : ℕ)
    (h : (Finset.univ.filter (· ∈ K)).card = n) : Nat.card K = n := by
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In the permutations of three things each exchange generates a Sylow `2`-subgroup, of order `2`. -/
theorem exchange (i j : Fin 3) (h : i ≠ j) :
    (∀ x, x ∈ zpowers (swap i j) ↔ x = 1 ∨ x = swap i j) ∧ Nat.card (zpowers (swap i j)) = 2 ∧
      ∃ P : Sylow 2 (Perm (Fin 3)), (P : Subgroup (Perm (Fin 3))) = zpowers (swap i j) := by
  have o : orderOf (swap i j) = 2 := orderOf_eq_prime (by rw [pow_two, Equiv.swap_mul_self])
    (by simpa using h)
  have c : Nat.card (zpowers (swap i j)) = 2 := by rw [Nat.card_zpowers, o]
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, c, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (mem_zpowers_iff_mem_range_orderOf.1 hx : _) |> Finset.mem_image.1
    rw [o, Finset.mem_range] at hn
    interval_cases n <;> simp
  · rintro (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]
  · have C : Nat.card (Perm (Fin 3)) = 2 * 3 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    refine ⟨(IsPGroup.of_card (p := 2) (n := 1) c).toSylow ?_, rfl⟩
    have := (zpowers (swap i j)).card_mul_index
    rw [c, C] at this
    rw [Nat.eq_of_mul_eq_mul_left (by norm_num) this]
    norm_num

/-- The permutations of three things have three Sylow `2`-subgroups and one Sylow `3`-subgroup. -/
theorem numbers_three : Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧ Nat.card (Sylow 3 (Perm (Fin 3))) = 1 := by
  have C : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  constructor
  · obtain ⟨m, c, P, hP⟩ := exchange 0 1 (by decide)
    refine three_of_index P ?_ fun n => ?_
    · have := (P : Subgroup (Perm (Fin 3))).card_mul_index
      rw [hP, c, C] at this
      rw [hP]
      omega
    · have := n.conj_mem (swap 0 1) (hP ▸ Subgroup.mem_zpowers _) (swap 1 2)
      rw [hP, m] at this
      revert this
      decide
  · have c : Nat.card (alternatingGroup (Fin 3)) = 3 ^ 1 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have i : ¬ 3 ∣ (alternatingGroup (Fin 3)).index := by
      have := (alternatingGroup (Fin 3)).card_mul_index
      rw [c, C] at this
      omega
    exact one_of_normal ((IsPGroup.of_card c).toSylow i) (inferInstanceAs (alternatingGroup (Fin 3)).Normal)

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/laws-for-the-numbers`. For every finite group, prime
`p` and normal subgroup `N`: the numbers for `N` and for `G/N` divide the number for `G`, since over each Sylow
subgroup of `N`, and over each one of `G/N`, there are equally many of `G`; and every Sylow subgroup of `N` is
`R ∩ N` for a Sylow subgroup `R` of `G`, which contains it. The third option fails for the permutations of three
things, `p = 2` and the subgroup of order `3`: the numbers are `1`, `1` and `3`. -/
theorem laws_for_the_numbers :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal],
      Nat.card (Sylow p N) ∣ Nat.card (Sylow p G) ∧
      Nat.card (Sylow p (G ⧸ N)) ∣ Nat.card (Sylow p G) ∧
      (∀ Q : Sylow p N, ∃ R : Sylow p G, (Q : Subgroup N) = (R : Subgroup G).subgroupOf N ∧
        (Q : Subgroup N).map N.subtype ≤ R) ∧
      (∀ R R' : Sylow p G,
        Nat.card {T : Sylow p G // (T : Subgroup G) ⊓ N = ↑R ⊓ N} =
          Nat.card {T : Sylow p G // (T : Subgroup G) ⊓ N = ↑R' ⊓ N} ∧
        Nat.card {T : Sylow p G //
            (T : Subgroup G).map (QuotientGroup.mk' N) = (R : Subgroup G).map (QuotientGroup.mk' N)} =
          Nat.card {T : Sylow p G //
            (T : Subgroup G).map (QuotientGroup.mk' N) = (R' : Subgroup G).map (QuotientGroup.mk' N)})) ∧
    (Nat.card (alternatingGroup (Fin 3)) = 3 ∧ Nat.card (Sylow 2 (alternatingGroup (Fin 3))) = 1 ∧
      Nat.card (Sylow 2 (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = 1 ∧
      Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
      Nat.card (Sylow 2 (Perm (Fin 3))) ≠ Nat.card (Sylow 2 (alternatingGroup (Fin 3))) *
        Nat.card (Sylow 2 (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)))) := by
  have c : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have q : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    have := (alternatingGroup (Fin 3)).card_eq_card_quotient_mul_card_subgroup
    rw [c, Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 from rfl] at this
    omega
  have one : Nat.card (Sylow 2 (alternatingGroup (Fin 3))) = 1 := one_of_prime 2 (by rw [c]; norm_num)
  have two : Nat.card (Sylow 2 (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = 1 :=
    one_of_prime 2 (by rw [q]; norm_num)
  refine ⟨fun G _ _ p _ N _ => ⟨(numbers_divide p N).1.1, (numbers_divide p N).1.2, fun Q => ?_,
    (numbers_divide p N).2⟩, c, one, two, numbers_three.1, by rw [one, two, numbers_three.1]; norm_num⟩
  obtain ⟨R, hR⟩ := sylow_extend N Q
  exact ⟨R, hR.symm, by rw [← hR, Subgroup.subgroupOf_map_subtype]; exact inf_le_left⟩

/-- For a fixed prime `p` and finite `G`, `H`, the Sylow `p`-subgroups of `G × H` are the products of a Sylow `p`-subgroup
of `G` and one of `H`. -/
theorem sylow_product {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (p : ℕ) [Fact p.Prime] :
    (∀ (P : Sylow p G) (Q : Sylow p H), ∃ R : Sylow p (G × H),
      (R : Subgroup (G × H)) = (P : Subgroup G).prod Q) ∧
    (∀ R : Sylow p (G × H), ∃ (P : Sylow p G) (Q : Sylow p H),
      (R : Subgroup (G × H)) = (P : Subgroup G).prod Q) := by
  have big : ∀ (P : Sylow p G) (Q : Sylow p H), ∃ R : Sylow p (G × H),
      (R : Subgroup (G × H)) = (P : Subgroup G).prod Q := by
    intro P Q
    refine (sylow_iff p _).2 ?_
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_prod,
      Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply, pow_add]
    exact congrArg₂ _ P.card_eq_multiplicity Q.card_eq_multiplicity
  refine ⟨big, fun R => ?_⟩
  refine ⟨R.mapSurjective (f := MonoidHom.fst G H) Prod.fst_surjective,
    R.mapSurjective (f := MonoidHom.snd G H) Prod.snd_surjective, ?_⟩
  obtain ⟨T, hT⟩ := big (R.mapSurjective (f := MonoidHom.fst G H) Prod.fst_surjective)
    (R.mapSurjective (f := MonoidHom.snd G H) Prod.snd_surjective)
  rw [← hT]
  refine R.maximal_isPGroup.eq_of_le T.isPGroup ?_
  rw [hT]
  exact fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

/-- For a fixed prime `p` the numbers of Sylow `p`-subgroups of finite groups multiply in a product. -/
theorem numbers_multiply {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p (G × H)) = Nat.card (Sylow p G) * Nat.card (Sylow p H) := by
  choose f hf using (sylow_product (G := G) (H := H) p).1
  rw [← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective (fun x : Sylow p G × Sylow p H => f x.1 x.2) ⟨?_, fun R => ?_⟩)).symm
  · rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
    have e : (P : Subgroup G).prod (Q : Subgroup H) = (P' : Subgroup G).prod Q' := by
      rw [← hf, ← hf]; exact congrArg _ h
    refine Prod.ext (Sylow.ext (Subgroup.ext fun x => ?_)) (Sylow.ext (Subgroup.ext fun x => ?_))
    · simpa [Subgroup.mem_prod, one_mem] using SetLike.ext_iff.1 e (x, 1)
    · simpa [Subgroup.mem_prod, one_mem] using SetLike.ext_iff.1 e (1, x)
  · obtain ⟨P, Q, h⟩ := (sylow_product p).2 R
    exact ⟨(P, Q), Sylow.ext ((hf P Q).trans h.symm)⟩

/-- Two corners of the square with the corners `0, 1, 2, 3` in this order are neighbours. -/
def Next (i j : Fin 4) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel Next := fun i j => inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

/-- The symmetries of the square, as permutations of the four corners: neighbours go to neighbours, and only
they do. -/
def square : Subgroup (Perm (Fin 4)) where
  carrier := {g | ∀ i j, Next (g i) (g j) ↔ Next i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {g h} hg hh i j => (hg (h i) (h j)).trans (hh i j)
  inv_mem' := fun {g} hg i j => by simpa using (hg (g⁻¹ i) (g⁻¹ j)).symm

instance : DecidablePred (· ∈ square) := fun g => inferInstanceAs (Decidable (∀ i j, Next (g i) (g j) ↔ Next i j))

/-- The square has eight symmetries. -/
theorem card_square : Nat.card square = 8 := count _ _ (by decide)

/-- The permutations of four things have three subgroups of order `8` and four of order `3`; these are their
Sylow subgroups. -/
theorem numbers_four : Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧ Nat.card (Sylow 3 (Perm (Fin 4))) = 4 := by
  have C : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  constructor
  · have i : square.index = 3 := by
      have := square.card_mul_index
      rw [card_square, C] at this
      omega
    refine three_of_index ((IsPGroup.of_card (p := 2) (n := 3) card_square).toSylow (by rw [i]; norm_num)) i
      fun n => ?_
    have := n.conj_mem (swap 0 2) (show swap 0 2 ∈ square by decide) (swap 1 2)
    exact absurd (show swap 1 2 * swap 0 2 * (swap 1 2)⁻¹ ∈ square from this) (by decide)
  · let g : Perm (Fin 4) := swap 0 1 * swap 1 2
    have o : orderOf g = 3 := orderOf_eq_prime (by decide) (by decide)
    have c : Nat.card (zpowers g) = 3 ^ 1 := by rw [Nat.card_zpowers, o, pow_one]
    have i : (zpowers g).index = 8 := by
      have := (zpowers g).card_mul_index
      rw [c, C] at this
      omega
    let P := (IsPGroup.of_card c).toSylow (by rw [i]; norm_num)
    have d : Nat.card (Sylow 3 (Perm (Fin 4))) ∣ 8 := i ▸ P.card_dvd_index
    have m : Nat.card (Sylow 3 (Perm (Fin 4))) % 3 = 1 := card_sylow_modEq_one 3 _
    have ne : Nat.card (Sylow 3 (Perm (Fin 4))) ≠ 1 := fun h => by
      have := (Nat.card_eq_one_iff_unique.1 h).1
      have n : (zpowers g).Normal := P.normal_of_subsingleton
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (n.conj_mem g (Subgroup.mem_zpowers g) (swap 2 3))
      have f : ∀ k : ℤ, (g ^ k) 3 = 3 := fun k => Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) k
      exact absurd (hk ▸ f k) (by decide)
    have := Nat.le_of_dvd (by norm_num) d
    generalize Nat.card (Sylow 3 (Perm (Fin 4))) = n at *
    interval_cases n <;> simp_all

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/count-in-products`. The four numbers are `9`, `1`,
`9`, `4`. For all finite groups the Sylow subgroups of `G × H` are the products of one of `G` and one of `H`, and
the numbers multiply. The permutations of three things have three and one, those of four things three and four; the
orders of these subgroups are `2`, `3`, `8`, `3`. -/
theorem count_in_products :
    (Nat.card (Sylow 2 (Perm (Fin 3) × Perm (Fin 3))) = 9 ∧
      Nat.card (Sylow 3 (Perm (Fin 3) × Perm (Fin 3))) = 1 ∧
      Nat.card (Sylow 2 (Perm (Fin 4) × Perm (Fin 3))) = 9 ∧
      Nat.card (Sylow 3 (Perm (Fin 4) × Perm (Fin 3))) = 4) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] (p : ℕ) [Fact p.Prime],
      (∀ K : Subgroup (G × H), (∃ R : Sylow p (G × H), (R : Subgroup (G × H)) = K) ↔
        ∃ (P : Sylow p G) (Q : Sylow p H), K = (P : Subgroup G).prod Q) ∧
      Nat.card (Sylow p (G × H)) = Nat.card (Sylow p G) * Nat.card (Sylow p H)) ∧
    ({K : Subgroup (Perm (Fin 3)) | Nat.card K = 2}.ncard = 3 ∧
      {K : Subgroup (Perm (Fin 3)) | Nat.card K = 3}.ncard = 1 ∧
      {K : Subgroup (Perm (Fin 4)) | Nat.card K = 8}.ncard = 3 ∧
      {K : Subgroup (Perm (Fin 4)) | Nat.card K = 3}.ncard = 4) := by
  have orders : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (n : ℕ),
      Nat.card P = n → {K : Subgroup G | Nat.card K = n}.ncard = Nat.card (Sylow p G) := by
    intro G _ _ p _ P n h
    rw [← Nat.card_coe_set_eq]
    have all : ∀ Q : Sylow p G, Nat.card (Q : Subgroup G) = n := fun Q =>
      (Q.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans h
    refine (Nat.card_congr (Equiv.ofBijective
      (fun Q : Sylow p G => (⟨(Q : Subgroup G), all Q⟩ : {K : Subgroup G | Nat.card K = n}))
      ⟨fun Q R e => Sylow.ext (congrArg Subtype.val e), fun K => ?_⟩)).symm
    · obtain ⟨Q, hQ⟩ := (sylow_iff p K.1).2 (K.2.trans (h.symm.trans P.card_eq_multiplicity))
      exact ⟨Q, Subtype.ext hQ⟩
  obtain ⟨a, b⟩ := numbers_three
  obtain ⟨c, d⟩ := numbers_four
  have F (p : ℕ) [Fact p.Prime] (n a k : ℕ) (h : n = p ^ a * k) (hk : ¬ p ∣ k) : p ^ n.factorization p = p ^ a := by
    have hp : p.Prime := Fact.out
    rw [h, Nat.factorization_mul (pow_pos hp.pos a).ne' (by rintro rfl; exact hk (dvd_zero p)), add_apply,
      hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hk]
    simp
  have C3 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have C4 : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun G H _ _ _ _ p _ => ⟨fun K => ⟨?_, ?_⟩, numbers_multiply p⟩, ?_, ?_, ?_, ?_⟩
  · rw [numbers_multiply, a]
  · rw [numbers_multiply, b]
  · rw [numbers_multiply, a, c]
  · rw [numbers_multiply, b, d]
  · rintro ⟨R, rfl⟩
    exact (sylow_product p).2 R
  · rintro ⟨P, Q, rfl⟩
    exact (sylow_product p).1 P Q
  · exact (orders _ 2 default 2 (by rw [Sylow.card_eq_multiplicity, C3, F 2 6 1 3] <;> norm_num)).trans a
  · exact (orders _ 3 default 3 (by rw [Sylow.card_eq_multiplicity, C3, F 3 6 1 2] <;> norm_num)).trans b
  · exact (orders _ 2 default 8 (by rw [Sylow.card_eq_multiplicity, C4, F 2 24 3 3] <;> norm_num)).trans c
  · exact (orders _ 3 default 3 (by rw [Sylow.card_eq_multiplicity, C4, F 3 24 1 8] <;> norm_num)).trans d

/-! ### Too small, or just right -/

/-- `S ∩ H` is a Sylow `2`-subgroup of `H`. -/
def CutsWell {G : Type*} [Group G] (S H : Subgroup G) : Prop :=
  ∃ P : Sylow 2 H, (P : Subgroup H) = S.subgroupOf H

/-- `S ∩ H` is a Sylow `2`-subgroup of `H` exactly if its order `2 ^ a` is the full power of `2` in the order
`2 ^ b * k` of `H`, with `k` odd. -/
theorem cuts_iff {G : Type*} [Group G] [Finite G] (S H : Subgroup G) (a b k : ℕ)
    (i : Nat.card (S ⊓ H : Subgroup G) = 2 ^ a) (h : Nat.card H = 2 ^ b * k) (hk : ¬ 2 ∣ k) :
    CutsWell S H ↔ a = b := by
  have e : Nat.card (S.subgroupOf H) = 2 ^ a := by
    rw [← i, ← Subgroup.inf_subgroupOf_right]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  rw [CutsWell, sylow_iff, e, h, Nat.factorization_mul (pow_pos two_pos b).ne' (by rintro rfl; exact hk (dvd_zero 2)),
    add_apply, Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hk]
  simp

/-- The last group of the drill: `e`, `(0 1)`, `(2 3)` and `(0 1)(2 3)`. -/
def twoPairs : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 1 ∨ g = swap 2 3 ∨ g = swap 0 1 * swap 2 3}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl | rfl | rfl) <;> decide

instance : DecidablePred (· ∈ twoPairs) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = swap 0 1 ∨ g = swap 2 3 ∨ g = swap 0 1 * swap 2 3))

/-- What an exchange generates in the permutations of four things. -/
theorem mem_exchange (i j : Fin 4) (x : Perm (Fin 4)) : x ∈ zpowers (swap i j) ↔ x = 1 ∨ x = swap i j := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact Or.inl (by simp [zpow_mul, pow_two])
    · exact Or.inr (by simp [zpow_add, zpow_mul, pow_two])
  · rintro (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/cut-the-square`. The symmetries of the square are a
Sylow `2`-subgroup of order `8`. They cut the first, the third and the fourth group in a Sylow `2`-subgroup, and
the second and the last not. `(0 2)` is a symmetry and `(0 1)` is not. The orders of the intersections and of
the five groups are `2` of `2`, `1` of `2`, `2` of `6`, `4` of `12` and `2` of `4`; the third intersection
consists of `e` and `(0 2)`, the last of `e` and `(0 1)(2 3)`, and the even permutations are normal. -/
theorem cut_the_square :
    (CutsWell square (zpowers (swap 0 2)) ∧ ¬ CutsWell square (zpowers (swap 0 1)) ∧
      CutsWell square (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) ∧
      CutsWell square (alternatingGroup (Fin 4)) ∧ ¬ CutsWell square twoPairs) ∧
    (Nat.card square = 8 ∧ ∃ P : Sylow 2 (Perm (Fin 4)), (P : Subgroup (Perm (Fin 4))) = square) ∧
    (swap 0 2 ∈ square ∧ swap 0 1 ∉ square) ∧
    (Nat.card (square ⊓ zpowers (swap 0 2) : Subgroup (Perm (Fin 4))) = 2 ∧
      Nat.card (zpowers (swap 0 2 : Perm (Fin 4))) = 2 ∧
      square ⊓ zpowers (swap 0 1) = ⊥ ∧ Nat.card (zpowers (swap 0 1 : Perm (Fin 4))) = 2 ∧
      (∀ x, x ∈ square ⊓ MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) ↔ x = 1 ∨ x = swap 0 2) ∧
      Nat.card (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) = 6 ∧
      Nat.card (square ⊓ alternatingGroup (Fin 4) : Subgroup (Perm (Fin 4))) = 4 ∧
      Nat.card (alternatingGroup (Fin 4)) = 12 ∧ (alternatingGroup (Fin 4)).Normal ∧
      (∀ x, x ∈ square ⊓ twoPairs ↔ x = 1 ∨ x = swap 0 1 * swap 2 3) ∧ Nat.card twoPairs = 4) := by
  have D (i j : Fin 4) : DecidablePred (· ∈ zpowers (swap i j)) := fun x =>
    decidable_of_iff _ (mem_exchange i j x).symm
  have a1 : Nat.card (square ⊓ zpowers (swap 0 2) : Subgroup (Perm (Fin 4))) = 2 := by
    have : square ⊓ zpowers (swap 0 2) = zpowers (swap 0 2) :=
      inf_eq_right.2 (Subgroup.zpowers_le.2 (by decide))
    rw [this, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have a2 : Nat.card (zpowers (swap 0 2 : Perm (Fin 4))) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have b1 : square ⊓ zpowers (swap 0 1) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x ⟨h, k⟩ => ((mem_exchange 0 1 x).1 k).resolve_right ?_
    rintro rfl
    exact absurd h (show swap 0 1 ∉ square by decide)
  have b2 : Nat.card (zpowers (swap 0 1 : Perm (Fin 4))) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have two (u : Perm (Fin 4)) (hu : u ≠ 1) (K : Subgroup (Perm (Fin 4))) (h : ∀ x, x ∈ K ↔ x = 1 ∨ x = u) :
      Nat.card K = 2 := by
    exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (Set.ncard_pair hu.symm)
  have c1 : ∀ x, x ∈ square ⊓ MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) ↔ x = 1 ∨ x = swap 0 2 := by
    intro x
    rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
    revert x
    decide
  have c2 : Nat.card (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) = 6 := count _ _ (by decide)
  have d1 : Nat.card (square ⊓ alternatingGroup (Fin 4) : Subgroup (Perm (Fin 4))) = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x => x ∈ square ∧ Equiv.Perm.sign x = 1)
      fun x => by rw [Subgroup.mem_inf, Equiv.Perm.mem_alternatingGroup]), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide
  have d2 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)
  have e1 : ∀ x, x ∈ square ⊓ twoPairs ↔ x = 1 ∨ x = swap 0 1 * swap 2 3 := by
    intro x
    rw [Subgroup.mem_inf]
    revert x
    decide
  have e2 : Nat.card twoPairs = 4 := count _ _ (by decide)
  have C : Nat.card (Perm (Fin 4)) = 2 ^ 3 * 3 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  refine ⟨⟨(cuts_iff _ _ 1 1 1 a1 a2 (by decide)).2 rfl,
    fun h => absurd ((cuts_iff _ _ 0 1 1 (by rw [b1]; simp) b2 (by decide)).1 h) (by decide),
    (cuts_iff _ _ 1 1 3 (two _ (by decide) _ c1) c2 (by decide)).2 rfl,
    (cuts_iff _ _ 2 2 3 d1 d2 (by decide)).2 rfl,
    fun h => absurd ((cuts_iff _ _ 1 2 1 (two _ (by decide) _ e1) e2 (by decide)).1 h) (by decide)⟩,
    ⟨card_square, (IsPGroup.of_card (p := 2) (n := 3) card_square).toSylow ?_, rfl⟩, by decide,
    a1, a2, b1, b2, c1, c2, d1, d2, inferInstance, e1, e2⟩
  have := square.card_mul_index
  rw [card_square, C] at this
  omega

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/meets-in-something`. In every finite group a Sylow
`p`-subgroup `S` meets each normal subgroup `H` with `p ∣ |H|` in a Sylow `p`-subgroup of `H`, whose order is a
multiple of `p`, and so in more than `e`. In the permutations of three things `(0 1)` and `(0 2)` generate groups
of order `2`, the first a Sylow `2`-subgroup, the second not normal, that share only `e`. -/
theorem meets_in_something :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G) (H : Subgroup G) [H.Normal],
      p ∣ Nat.card H → (S : Subgroup G) ⊓ H ≠ ⊥ ∧ p ∣ Nat.card ((S : Subgroup G) ⊓ H : Subgroup G) ∧
        ∃ Q : Sylow p H, (Q : Subgroup H) = (S : Subgroup G).subgroupOf H) ∧
    (∃ S : Sylow 2 (Perm (Fin 3)), (S : Subgroup (Perm (Fin 3))) = zpowers (swap 0 1) ∧
      2 ∣ Nat.card (zpowers (swap 0 2 : Perm (Fin 3))) ∧ ¬ (zpowers (swap 0 2 : Perm (Fin 3))).Normal ∧
      (S : Subgroup (Perm (Fin 3))) ⊓ zpowers (swap 0 2) = ⊥) := by
  constructor
  · intro G _ _ p _ S H _ h
    obtain ⟨Q, hQ⟩ := sylow_cut H S
    have d : p ∣ Nat.card ((S : Subgroup G) ⊓ H : Subgroup G) := by
      have := Q.dvd_card_of_dvd_card h
      rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : (S : Subgroup G) ⊓ H ≤ H)).toEquiv,
        Subgroup.inf_subgroupOf_right, ← hQ]
      exact this
    refine ⟨fun e => ?_, d, Q, hQ⟩
    rw [e, Subgroup.card_bot] at d
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 d)
  · obtain ⟨m, -, S, hS⟩ := exchange 0 1 (by decide)
    obtain ⟨m', c', -⟩ := exchange 0 2 (by decide)
    refine ⟨S, hS, by rw [c'], fun n => ?_, ?_⟩
    · have := n.conj_mem (swap 0 2) (Subgroup.mem_zpowers _) (swap 0 1)
      rw [m'] at this
      revert this
      decide
    · rw [hS]
      refine (Subgroup.eq_bot_iff_forall _).2 fun x ⟨h, k⟩ => ((m x).1 h).resolve_right ?_
      rintro rfl
      exact absurd ((m' _).1 k) (by decide)

/-! ### Count matrices -/

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/count-matrices`. The four numbers are `168`, `8`, `48`
and `3`. With `n` rows and columns and entries modulo a prime `p` the number of invertible matrices is the
product of `p ^ n - p ^ i` for `i < n`, which gives `7 * 6 * 4` and `8 * 6`; and `8` and `3` are the full powers
of `2` in `168` and of `3` in `48`. -/
theorem count_matrices :
    (Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // IsUnit M} = 168 ∧
      Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0} = 8 ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // IsUnit M} = 48 ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0} = 3) ∧
    (∀ (p n : ℕ) [Fact p.Prime], Nat.card {M : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit M} =
      ∏ i : Fin n, (p ^ n - p ^ (i : ℕ))) ∧
    (Nat.card (Fin 3 → ZMod 2) = 8 ∧ 7 * 6 * 4 = 168 ∧ 8 * 6 = 48 ∧ 2 ^ 3 = 8 ∧
      2 ^ 3 ∣ 168 ∧ ¬ 2 ^ 4 ∣ 168 ∧ 3 ^ 1 ∣ 48 ∧ ¬ 3 ^ 2 ∣ 48) := by
  have g : ∀ (p n : ℕ) [Fact p.Prime], Nat.card {M : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit M} =
      ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
    intro p n _
    have h := Matrix.card_GL_field (𝔽 := ZMod p) n
    rw [ZMod.card] at h
    rw [← h]
    exact (Nat.card_congr (Equiv.ofBijective
      (fun u : (Matrix (Fin n) (Fin n) (ZMod p))ˣ =>
        (⟨u.1, u.isUnit⟩ : {M : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit M}))
      ⟨fun u v e => Units.ext (congrArg Subtype.val e), fun ⟨M, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩)).symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, g, by simp, by norm_num⟩
  · rw [g]; decide
  · rw [Arche.Lessons.FiniteLinear.Unipotent.count_upper, Nat.card_zmod]; norm_num
  · rw [g]; decide
  · rw [Arche.Lessons.FiniteLinear.Unipotent.count_upper, Nat.card_zmod]; norm_num

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/which-orbit`. If a finite group `H` acts on a finite
set `X` whose size the prime `p` does not divide, then some point has an orbit whose size `p` does not divide;
for each such point the size of the orbit is the index of the stabiliser, and the order of the stabiliser is
divisible by the full power of `p` in the order of `H`. -/
theorem which_orbit (H X : Type*) [Group H] [Finite H] [Finite X] [MulAction H X] (p : ℕ) [Fact p.Prime]
    (h : ¬ p ∣ Nat.card X) :
    (∃ x : X, p ^ (Nat.card H).factorization p ∣ Nat.card (MulAction.stabilizer H x)) ∧
    (∃ x : X, ¬ p ∣ Nat.card (MulAction.orbit H x)) ∧
    (∀ x : X, Nat.card (MulAction.orbit H x) = (MulAction.stabilizer H x).index) ∧
    (∀ x : X, ¬ p ∣ Nat.card (MulAction.orbit H x) →
      p ^ (Nat.card H).factorization p ∣ Nat.card (MulAction.stabilizer H x)) := by
  have hp : p.Prime := Fact.out
  have i : ∀ x : X, Nat.card (MulAction.orbit H x) = (MulAction.stabilizer H x).index := fun x =>
    (MulAction.index_stabilizer H x).symm
  have s : ∀ x : X, ¬ p ∣ Nat.card (MulAction.orbit H x) →
      p ^ (Nat.card H).factorization p ∣ Nat.card (MulAction.stabilizer H x) := by
    intro x hx
    rw [i] at hx
    refine ((hp.coprime_iff_not_dvd.2 hx).pow_left _).dvd_of_dvd_mul_right ?_
    rw [Subgroup.card_mul_index]
    exact Nat.ordProj_dvd _ _
  have o : ∃ x : X, ¬ p ∣ Nat.card (MulAction.orbit H x) := by
    by_contra hn
    push Not at hn
    refine h ?_
    have := Fintype.ofFinite (MulAction.orbitRel.Quotient H X)
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits' H X), Nat.card_sigma]
    refine Finset.dvd_sum fun q _ => ?_
    induction q using Quotient.inductionOn with
    | h x => exact hn x
  exact ⟨o.imp s, o, i, s⟩

/-! ### What they share -/

/-- `K` is the largest normal subgroup of `G` whose order is a power of `p`. -/
def Largest {G : Type*} [Group G] (p : ℕ) (K : Subgroup G) : Prop :=
  IsGreatest {N : Subgroup G | N.Normal ∧ ∃ n, Nat.card N = p ^ n} K

/-- The intersection of all Sylow `p`-subgroups is the largest normal subgroup whose order is a power of `p`. -/
theorem largest_iInf (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Largest p (⨅ P : Sylow p G, (P : Subgroup G)) := by
  refine ⟨⟨⟨fun x hx g => ?_⟩, ?_⟩, fun N ⟨n, k, hk⟩ => le_iInf fun P => (IsPGroup.of_card hk).le_sylow_of_normal P⟩
  · rw [Subgroup.mem_iInf] at hx ⊢
    intro P
    have := hx (g⁻¹ • P)
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
    simpa [MulAut.smul_def] using this
  · exact IsPGroup.iff_card.1 ((default : Sylow p G).isPGroup.to_le (iInf_le _ _))

/-- What lies in all Sylow subgroups lies in `P` and, carried back by any `g`, lies in `P` again. -/
theorem shared {G : Type*} [Group G] {p : ℕ} (P : Sylow p G) (g x : G)
    (h : x ∈ ⨅ P : Sylow p G, (P : Subgroup G)) : x ∈ (P : Subgroup G) ∧ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Subgroup.mem_iInf] at h
  have := h (g • P)
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
  exact ⟨h P, by simpa [MulAut.smul_def] using this⟩

/-- Four of the symmetries of a regular hexagon: `e`, the half turn and two reflections. -/
def quarter : Subgroup (DihedralGroup 6) where
  carrier := {g | g = 1 ∨ g = .r 3 ∨ g = .sr 0 ∨ g = .sr 3}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl | rfl | rfl) <;> decide

instance : DecidablePred (· ∈ quarter) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = .r 3 ∨ g = .sr 0 ∨ g = .sr 3))

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/largest-normal`. In every finite group the largest
normal subgroup whose order is a power of `p` is the intersection of all Sylow `p`-subgroups. In the four groups
it has `3`, `1`, `2` and `4` elements. The permutations of three things have one Sylow `3`-subgroup and three
Sylow `2`-subgroups that share only `e`; the symmetries of the hexagon have three of order `4`, which share `e`
and the half turn `r 3`; the even permutations of four things have one of order `4`. -/
theorem largest_normal :
    ((∃ K : Subgroup (Perm (Fin 3)), Largest 3 K ∧ Nat.card K = 3) ∧
      (∃ K : Subgroup (Perm (Fin 3)), Largest 2 K ∧ Nat.card K = 1) ∧
      (∃ K : Subgroup (DihedralGroup 6), Largest 2 K ∧ Nat.card K = 2) ∧
      (∃ K : Subgroup (alternatingGroup (Fin 4)), Largest 2 K ∧ Nat.card K = 4)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      Largest p (⨅ P : Sylow p G, (P : Subgroup G))) ∧
    (Nat.card (Sylow 3 (Perm (Fin 3))) = 1 ∧ Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
      (⨅ P : Sylow 2 (Perm (Fin 3)), (P : Subgroup (Perm (Fin 3)))) = ⊥) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
      (∀ P : Sylow 2 (DihedralGroup 6), Nat.card P = 4) ∧
      ∀ x, x ∈ (⨅ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6))) ↔ x = 1 ∨ x = .r 3) ∧
    (Nat.card (Sylow 2 (alternatingGroup (Fin 4))) = 1 ∧
      ∀ P : Sylow 2 (alternatingGroup (Fin 4)), Nat.card P = 4) := by
  have only : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      Nat.card (Sylow p G) = 1 → (⨅ P : Sylow p G, (P : Subgroup G)) = P := by
    intro G _ _ p _ P h
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact le_antisymm (iInf_le _ P) (le_iInf fun Q => by rw [Subsingleton.elim P Q])
  have t : (⨅ P : Sylow 2 (Perm (Fin 3)), (P : Subgroup (Perm (Fin 3)))) = ⊥ := by
    obtain ⟨m, -, P, hP⟩ := exchange 0 1 (by decide)
    refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    have := shared P (swap 1 2) x hx
    rw [hP, m, m] at this
    clear hx
    revert x
    decide
  have a3 : ∀ P : Sylow 3 (Perm (Fin 3)), Nat.card P = 3 := by
    obtain ⟨P, hP⟩ : ∃ P : Sylow 3 (Perm (Fin 3)), Nat.card P = 3 := by
      have c : Nat.card (alternatingGroup (Fin 3)) = 3 ^ 1 := by
        rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
      refine ⟨(IsPGroup.of_card c).toSylow ?_, c⟩
      have := (alternatingGroup (Fin 3)).card_mul_index
      rw [c, Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 from rfl] at this
      omega
    exact fun Q => (Q.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans hP
  have C : Nat.card (DihedralGroup 6) = 12 := DihedralGroup.nat_card
  have cq : Nat.card quarter = 2 ^ 2 := count _ _ (by decide)
  have iq : quarter.index = 3 := by
    have := quarter.card_mul_index
    rw [cq, C] at this
    omega
  let P : Sylow 2 (DihedralGroup 6) := (IsPGroup.of_card cq).toSylow (by rw [iq]; norm_num)
  have m6 : ∀ x, x ∈ (⨅ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6))) ↔
      x = 1 ∨ x = .r 3 := by
    intro x
    constructor
    · intro hx
      have h : x ∈ quarter ∧ (.r 1)⁻¹ * x * .r 1 ∈ quarter := shared P (.r 1) x hx
      clear hx
      revert x
      decide
    · have o : orderOf (.r 3 : DihedralGroup 6) = 2 := orderOf_eq_prime (by decide) (by decide)
      have n : (zpowers (.r 3 : DihedralGroup 6)).Normal := by
        refine ⟨fun y hy g => ?_⟩
        have c : ∀ g : DihedralGroup 6, g * .r 3 = .r 3 * g := by decide
        obtain ⟨k, rfl⟩ := hy
        rw [(show Commute g (.r 3) from c g).zpow_right k |>.eq, mul_inv_cancel_right]
        exact ⟨k, rfl⟩
      have := (largest_iInf (DihedralGroup 6) 2).2 ⟨n, 1, by rw [Nat.card_zpowers, o, pow_one]⟩
      rintro (rfl | rfl)
      exacts [one_mem _, this (Subgroup.mem_zpowers _)]
  have c6 : Nat.card (⨅ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) : Subgroup _) = 2 := by
    exact (Nat.card_congr (Equiv.subtypeEquivRight m6)).trans
      (Set.ncard_pair (show (1 : DihedralGroup 6) ≠ .r 3 by decide))
  have n6 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 := by
    refine three_of_index P iq fun n => ?_
    have := n.conj_mem (.sr 0) (show .sr 0 ∈ quarter by decide) (.r 1)
    exact absurd (show .r 1 * .sr 0 * (.r 1)⁻¹ ∈ quarter from this) (by decide)
  have four := Nat.card_fin 4
  have nA : Nat.card (Sylow 2 (alternatingGroup (Fin 4))) = 1 := by
    have := alternatingGroup.subsingleton_two_sylow (α := Fin 4) four
    exact Nat.card_eq_one_iff_unique.2 ⟨this, inferInstance⟩
  refine ⟨⟨⟨_, largest_iInf _ 3, ?_⟩, ⟨_, largest_iInf _ 2, by rw [t, Subgroup.card_bot]⟩,
    ⟨_, largest_iInf _ 2, c6⟩, ⟨_, largest_iInf _ 2, ?_⟩⟩, fun G _ _ p _ => largest_iInf G p,
    ⟨numbers_three.2, numbers_three.1, t⟩,
    ⟨C, n6, fun Q => (Q.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans cq, m6⟩, nA,
    fun Q => alternatingGroup.card_two_sylow_of_card_eq_four four Q⟩
  · rw [only _ 3 default numbers_three.2]; exact a3 _
  · rw [only _ 2 default nA]; exact alternatingGroup.card_two_sylow_of_card_eq_four four _

/-- Drill `dev.grp.sylow.sylow-of-subgroup.cut-and-divide/two-are-not-all`. In the pairs of permutations of
three things, let `A`, `B` and `C` be generated by `(0 1)`, `(0 2)` and `(1 2)`. Then `A × B` and `A × C` are two
different Sylow `2`-subgroups, they share `A × {e}`, and this is not normal. The intersection of all Sylow
`p`-subgroups is normal in every finite group. -/
theorem two_are_not_all :
    (∃ P Q : Sylow 2 (Perm (Fin 3) × Perm (Fin 3)), P ≠ Q ∧
      (P : Subgroup (Perm (Fin 3) × Perm (Fin 3))) = (zpowers (swap 0 1)).prod (zpowers (swap 0 2)) ∧
      (Q : Subgroup (Perm (Fin 3) × Perm (Fin 3))) = (zpowers (swap 0 1)).prod (zpowers (swap 1 2)) ∧
      (P : Subgroup (Perm (Fin 3) × Perm (Fin 3))) ⊓ Q = (zpowers (swap 0 1)).prod ⊥ ∧
      ¬ ((P : Subgroup (Perm (Fin 3) × Perm (Fin 3))) ⊓ Q).Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      (⨅ P : Sylow p G, (P : Subgroup G)).Normal) := by
  refine ⟨?_, fun G _ _ p _ => (largest_iInf G p).1.1⟩
  obtain ⟨mA, -, A, hA⟩ := exchange 0 1 (by decide)
  obtain ⟨mB, -, B, hB⟩ := exchange 0 2 (by decide)
  obtain ⟨mC, -, C, hC⟩ := exchange 1 2 (by decide)
  obtain ⟨P, hP⟩ := (sylow_product 2).1 A B
  obtain ⟨Q, hQ⟩ := (sylow_product 2).1 A C
  rw [hA, hB] at hP
  rw [hA, hC] at hQ
  have e : (P : Subgroup (Perm (Fin 3) × Perm (Fin 3))) ⊓ Q = (zpowers (swap 0 1)).prod ⊥ := by
    ext ⟨x, y⟩
    rw [hP, hQ, Subgroup.mem_inf, Subgroup.mem_prod, Subgroup.mem_prod, Subgroup.mem_prod, Subgroup.mem_bot,
      mB, mC, mA]
    revert x y
    decide
  refine ⟨P, Q, fun h => ?_, hP, hQ, e, fun n => ?_⟩
  · have : ((1, swap 0 2) : Perm (Fin 3) × Perm (Fin 3)) ∈ (Q : Subgroup (Perm (Fin 3) × Perm (Fin 3))) := by
      rw [← h, hP]; exact ⟨one_mem _, Subgroup.mem_zpowers _⟩
    rw [hQ, Subgroup.mem_prod, mC] at this
    exact absurd this.2 (by decide)
  · rw [e] at n
    have := n.conj_mem (swap 0 1, 1) ⟨Subgroup.mem_zpowers _, rfl⟩ (swap 1 2, 1)
    rw [Subgroup.mem_prod, mA] at this
    exact absurd this.1 (by decide)

end Arche.Drills.Items.CutAndDivide
