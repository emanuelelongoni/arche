import Mathlib.GroupTheory.Complement
import Arche.Lessons.Solvable.ClosureByAbelianSeries
import Arche.Lessons.Solvable.MinimalNormalElementaryAbelian
import Arche.Lessons.Solvable.SupersolvableChiefFactors

/-!
# Maximal subgroups of solvable groups

A maximal subgroup that does not contain an abelian minimal normal subgroup is a complement of it
(`grp.solvable.maximal-subgroup-complements-minimal-normal`). So the index of a maximal subgroup of a
finite solvable group is a prime power: by induction through a minimal normal subgroup, and by
passing to the quotient by the core.
-/

namespace Arche.Lessons.Solvable.MaximalSubgroupsOfSolvable

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.MinimalNormalElementaryAbelian

universe u

variable {G : Type u} [Group G]

/-- `grp.solvable.maximal-subgroup-complements-minimal-normal.proof-intersection-is-normal`, for an
arbitrary group. A maximal subgroup is a coatom of the lattice of subgroups. -/
theorem intersection_is_normal {N M : Subgroup G} (hN : MinimalNormal N)
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hM : IsCoatom M) (hNM : ¬ N ≤ M) :
    (∀ g : G, ∃ m ∈ M, ∃ n ∈ N, m * n = g) ∧ M ⊓ N = ⊥ ∧ IsComplement' M N ∧
      (Finite G → M.index = Nat.card N) := by
  obtain ⟨hn, -, hmin⟩ := hN
  -- `MN` is a subgroup larger than `M`
  have hprod : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, m * n = g := fun g => by
    have htop : M ⊔ N = ⊤ := hM.2 _ (left_lt_sup.2 hNM)
    exact mem_sup_of_normal_right.1 (htop ▸ mem_top g)
  -- `D = M ∩ N` is normalised by `M` and centralised by `N`
  have hD : (M ⊓ N).Normal := ⟨fun x hx g => by
    obtain ⟨m, hm, n, hn', rfl⟩ := hprod g
    have h1 : n * x * n⁻¹ = x := by rw [hab n hn' x hx.2, mul_inv_cancel_right]
    have h2 : m * n * x * (m * n)⁻¹ = m * (n * x * n⁻¹) * m⁻¹ := by group
    rw [h2, h1]
    exact ⟨M.mul_mem (M.mul_mem hm hx.1) (M.inv_mem hm), hn.conj_mem x hx.2 m⟩⟩
  have hbot : M ⊓ N = ⊥ :=
    (hmin _ hD inf_le_right).resolve_right fun h => hNM (inf_eq_right.1 h)
  have hc : IsComplement' M N := isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff.2 hbot) (Set.eq_univ_of_forall fun g =>
      let ⟨m, hm, n, hn', h⟩ := hprod g; ⟨m, hm, n, hn', h⟩)
  refine ⟨hprod, hbot, hc, fun _ => ?_⟩
  -- the product formula
  have h := hc.card_mul_card.trans M.card_mul_index.symm
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).symm

/-! ### Maximal subgroups of a quotient -/

/-- By the correspondence theorem `M / N` is a maximal subgroup of `G / N`, of the same index. -/
theorem quotient_maximal {N M : Subgroup G} [N.Normal] (hM : IsCoatom M) (hNM : N ≤ M) :
    IsCoatom (M.map (QuotientGroup.mk' N)) ∧ (M.map (QuotientGroup.mk' N)).index = M.index := by
  have hs := QuotientGroup.mk'_surjective N
  have hk : (QuotientGroup.mk' N).ker ≤ M := by rwa [QuotientGroup.ker_mk']
  have hc : (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M := by
    rw [comap_map_eq, sup_eq_left.2 hk]
  refine ⟨⟨fun h => hM.1 (by rw [← hc, h, comap_top]), fun L hL => ?_⟩, index_map_eq _ hs hk⟩
  have : M < L.comap (QuotientGroup.mk' N) := by
    conv_lhs => rw [← hc]
    exact (comap_lt_comap_of_surjective hs).2 hL
  rw [← map_comap_eq_self_of_surjective hs L, hM.2 _ this, map_top_of_surjective _ hs]

/-- `grp.solvable.maximal-subgroup-prime-power-index.proof-induct-through-a-minimal-normal-subgroup`,
a proof of `grp.solvable.maximal-subgroup-index-in-finite-solvable-group`. -/
theorem index_by_induction (G : Type u) [Group G] [Finite G] (hG : Group.IsSolvable G)
    (M : Subgroup G) (hM : IsCoatom M) : ∃ p k, p.Prime ∧ 1 ≤ k ∧ M.index = p ^ k := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst hn
    have : Nontrivial G := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hM.1 (Subsingleton.elim _ _)
    obtain ⟨N, hN⟩ := exists_minimalNormal G
    obtain ⟨p, hp, hab, -, -, -, d, hd, hcard⟩ := (elementary_by_derived_subgroup G).1 ‹_› hG N hN
    by_cases hNM : N ≤ M
    · have := hN.1
      obtain ⟨hmax, hindex⟩ := quotient_maximal hM hNM
      have hlt : Nat.card (G ⧸ N) < Nat.card G := by
        rw [card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.2 hN.2.1)
      rw [← hindex]
      exact ih _ hlt (G ⧸ N) inferInstance _ hmax rfl
    · exact ⟨p, d, hp, hd, ((intersection_is_normal hN hab hM hNM).2.2.2 ‹_›).trans hcard⟩

/-! ### The quotient by the core -/

/-- `M / K` contains no non-trivial normal subgroup of `G / K`, where `K` is the core of `M`. -/
theorem core_free (M : Subgroup G) {L : Subgroup (G ⧸ M.normalCore)} (hL : L.Normal)
    (hle : L ≤ M.map (QuotientGroup.mk' M.normalCore)) : L = ⊥ := by
  have hs := QuotientGroup.mk'_surjective M.normalCore
  have h1 : L.comap (QuotientGroup.mk' M.normalCore) ≤ M := by
    refine (comap_mono hle).trans_eq ?_
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 M.normalCore_le]
  have h2 : L.comap (QuotientGroup.mk' M.normalCore) ≤ M.normalCore :=
    (normal_le_normalCore (hN := hL.comap _)).2 h1
  rw [← map_comap_eq_self_of_surjective hs L, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact h2

/-- A minimal normal subgroup of `G / K` is `N / K` for a chief factor `N / K` of `G`. -/
theorem chiefFactor_of_minimalNormal {K : Subgroup G} [hK : K.Normal] {L : Subgroup (G ⧸ K)}
    (hL : MinimalNormal L) : IsChiefFactor (L.comap (QuotientGroup.mk' K)) K := by
  have hs := QuotientGroup.mk'_surjective K
  have hle : K ≤ L.comap (QuotientGroup.mk' K) := by
    conv_lhs => rw [← QuotientGroup.ker_mk' K]
    exact MonoidHom.ker_le_comap _ _
  refine ⟨hL.1.comap _, hK, lt_of_le_of_ne hle fun h => hL.2.1 ?_, fun X hX ⟨h1, h2⟩ => ?_⟩
  · rw [← map_comap_eq_self_of_surjective hs L, ← h, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  · have hc : (X.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = X := by
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 h1.le]
    rcases hL.2.2 _ (hX.map _ hs) (map_le_iff_le_comap.2 h2.le) with h | h
    · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
      exact h1.not_ge h
    · exact h2.ne (by rw [← h, hc])

/-- The normal series `G ≥ N > K ≥ 1` refines to a chief series, in which `N / K` is a factor. -/
theorem factor_of_chief_series [Finite G] {N K : Subgroup G} (h : IsChiefFactor N K) :
    ∃ S : Series G, S.IsChief ∧ ∃ i < S.length, tm S i = N ∧ tm S (i + 1) = K := by
  obtain ⟨hN, hK, hlt, hno⟩ := h
  let f : ℕ → Subgroup G := fun i => if i = 0 then ⊤ else if i = 1 then N else if i = 2 then K else ⊥
  let S : Series G := mkSeries 3 f rfl rfl fun i hi => by
    interval_cases i
    · exact le_top
    · exact hlt.le
    · exact bot_le
  have hS : S.IsNormal := fun i => by
    change (f _).Normal
    dsimp only [f]
    split_ifs <;> infer_instance
  obtain ⟨T, hT, j, _, _, _, hj⟩ := SupersolvableChiefFactors.exists_chief_refinement
    (reduced_isNormal hS) (reduced_strict S)
  have term : ∀ i ≤ 3, ∃ a, tm T a = f i := fun i hi =>
    ⟨j ⟨min (jumps S i) _, Nat.lt_succ_of_le (min_le_right _ _)⟩, by
      rw [tm_val, ← hj, ← tm_val]
      refine Eq.trans ?_ ((tm_reduced_jumps S i).trans (tm_mkSeries hi))
      exact congrArg _ (min_eq_left (jumps_le S i))⟩
  obtain ⟨a, ha⟩ : ∃ a, tm T a = N := term 1 (by omega)
  obtain ⟨b, hb⟩ : ∃ b, tm T b = K := term 2 (by omega)
  have hab : a < b := by
    by_contra hc
    have := tm_antitone T (not_lt.1 hc)
    rw [ha, hb] at this
    exact hlt.not_ge this
  have hal : a < T.length := by
    by_contra hc
    rw [tm_of_le T (not_lt.1 hc)] at ha
    exact not_lt_bot (ha ▸ hlt)
  have h1 : tm T (a + 1) < N := ha ▸ tm_lt_of_strict hT.2.1 a.lt_succ_self hal
  have h2 : K ≤ tm T (a + 1) := hb ▸ tm_antitone T hab
  exact ⟨T, hT, a, hal, ha, (h2.eq_or_lt.resolve_right fun h =>
    hno _ (isNormal_iff.1 hT.1 _) ⟨h, h1⟩).symm⟩

/-- The order of `L ≤ G / K` is the order of the factor `N / K` for its preimage `N`. -/
theorem card_factor {K : Subgroup G} [K.Normal] (L : Subgroup (G ⧸ K)) :
    FactorHas (fun Q _ => Nat.card Q = Nat.card L) (L.comap (QuotientGroup.mk' K)) K := by
  have hs := QuotientGroup.mk'_surjective K
  refine ⟨normal_of_normal inferInstance, ?_⟩
  have h := relIndex_ker (K := L.comap (QuotientGroup.mk' K)) (QuotientGroup.mk' K)
  rwa [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective hs] at h

/-- `grp.solvable.maximal-subgroup-prime-power-index.proof-pass-to-the-core`, with `K` the core of
`M`: the index is `p ^ k`; every minimal normal subgroup of `G / K` has that order; and there is a
chief factor `N / K` of `G`, a factor of some chief series, of that order. -/
theorem index_by_core (G : Type u) [Group G] [Finite G] (hG : Group.IsSolvable G)
    (M : Subgroup G) (hM : IsCoatom M) :
    (∃ p k, p.Prime ∧ 1 ≤ k ∧ M.index = p ^ k) ∧
    (∀ L : Subgroup (G ⧸ M.normalCore), MinimalNormal L → Nat.card L = M.index) ∧
    ∃ N : Subgroup G, IsChiefFactor N M.normalCore ∧
      FactorHas (fun Q _ => Nat.card Q = M.index) N M.normalCore ∧
      ∃ S : Series G, S.IsChief ∧ ∃ i < S.length, tm S i = N ∧ tm S (i + 1) = M.normalCore := by
  obtain ⟨hmax, hindex⟩ := quotient_maximal hM M.normalCore_le
  have : Nontrivial (G ⧸ M.normalCore) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hmax.1 (Subsingleton.elim _ _)
  have key : ∀ L : Subgroup (G ⧸ M.normalCore), MinimalNormal L →
      (∃ p k, p.Prime ∧ 1 ≤ k ∧ M.index = p ^ k) ∧ Nat.card L = M.index := fun L hL => by
    obtain ⟨p, hp, hab, -, -, -, d, hd, hcard⟩ :=
      (elementary_by_derived_subgroup _).1 inferInstance inferInstance L hL
    have h := (intersection_is_normal hL hab hmax fun hle => hL.2.1 (core_free M hL.1 hle)).2.2.2
      inferInstance
    rw [hindex] at h
    exact ⟨⟨p, d, hp, hd, h.trans hcard⟩, h.symm⟩
  obtain ⟨L, hL⟩ := exists_minimalNormal (G ⧸ M.normalCore)
  have hc := chiefFactor_of_minimalNormal hL
  exact ⟨(key L hL).1, fun L hL => (key L hL).2, _, hc, (key L hL).2 ▸ card_factor L,
    factor_of_chief_series hc⟩

end Arche.Lessons.Solvable.MaximalSubgroupsOfSolvable
