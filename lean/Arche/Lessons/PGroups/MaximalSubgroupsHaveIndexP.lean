import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic

/-!
# The maximal subgroups of a finite `p`-group are normal of index `p`

A maximal subgroup is a coatom of the lattice of subgroups. Two proofs: one by the normaliser of the
maximal subgroup, one by the position of the centre.
-/

namespace Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP

open Subgroup

universe u

/-! ### Steps that both proofs use -/

/-- Part 1, in every finite group. -/
theorem exists_maximal {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ M, IsCoatom M ∧ H ≤ M := by
  -- a proper subgroup above `H` that is maximal under inclusion
  obtain ⟨M, hHM, hM⟩ := (Set.toFinite {K : Subgroup G | H ≤ K ∧ K ≠ ⊤}).exists_le_maximal ⟨le_rfl, hH⟩
  refine ⟨M, ⟨hM.prop.2, fun K hK => ?_⟩, hHM⟩
  by_contra ne
  exact hK.not_ge (hM.le_of_ge ⟨hHM.trans hK.le, ne⟩ hK.le)

/-- In every group a subgroup of prime index is maximal, by the multiplicativity of the index. -/
theorem maximal_of_index {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {M : Subgroup G}
    (hM : M.index = p) : IsCoatom M := by
  refine ⟨fun h => hp.one_lt.ne (by rw [← hM, h, index_top]), fun K hK => ?_⟩
  have e := relIndex_mul_index hK.le
  rw [hM] at e
  rcases (Nat.prime_mul_iff.1 (e ▸ hp)) with ⟨-, h⟩ | ⟨-, h⟩
  · exact index_eq_one.1 h
  · exact absurd (relIndex_eq_one.1 h) hK.not_ge

/-- A suitable power of an element `x ≠ 1` of a `p`-group has order `p`. -/
theorem exists_power {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) {x : G}
    (hx : x ≠ 1) : ∃ k : ℕ, orderOf (x ^ k) = p := by
  obtain ⟨t, ht⟩ := (IsPGroup.iff_orderOf.1 hG) x
  have t0 : t ≠ 0 := fun h => hx (orderOf_eq_one_iff.1 (by rw [ht, h, pow_zero]))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero t0
  refine ⟨p ^ m, ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (ht ▸ pow_dvd_pow p (Nat.le_succ m)), ht,
    Nat.pow_div (Nat.le_succ m) hp.out.pos]
  simp

/-- If a normal subgroup `M` of a `p`-group is maximal, `G/M` has only two subgroups, so it has order
`p`. -/
theorem index_of_normal {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G)
    {M : Subgroup G} [M.Normal] (hM : IsCoatom M) : M.index = p := by
  -- the subgroups of `G/M` correspond to those between `M` and `G`
  have two (K : Subgroup (G ⧸ M)) : K = ⊥ ∨ K = ⊤ := by
    have le : M ≤ K.comap (QuotientGroup.mk' M) := by
      conv_lhs => rw [← QuotientGroup.ker_mk' M]
      exact ker_le_comap _ _
    have e := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) K
    rcases le.eq_or_lt with h | h
    · left; rw [← e, ← h, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    · right; rw [← e, hM.2 _ h]; exact map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra H; push Not at H; exact hM.1 (eq_top_iff.2 fun x _ => H x)
  obtain ⟨k, hk⟩ := exists_power (hG.to_quotient M) (x := (g : G ⧸ M))
    fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  have top : zpowers ((g : G ⧸ M) ^ k) = ⊤ := (two _).resolve_left fun h => by
    rw [zpowers_eq_bot] at h
    rw [h, orderOf_one] at hk
    exact hp.out.one_lt.ne hk
  rw [index_eq_card, ← hk, ← Nat.card_zpowers, top, card_top]

/-- The theorem follows as soon as every maximal subgroup is normal of index `p`. -/
theorem conclude {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ M : Subgroup G, IsCoatom M → M.Normal ∧ M.index = p) :
    ((∀ H : Subgroup G, H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧ ∃ M : Subgroup G, IsCoatom M) ∧
    (∀ M : Subgroup G, IsCoatom M ↔ M.index = p) ∧
    ∀ M : Subgroup G, IsCoatom M → ∃ _ : M.Normal, IsCyclic (G ⧸ M) ∧ Nat.card (G ⧸ M) = p := by
  refine ⟨⟨fun H hH => exists_maximal hH, ?_⟩,
    fun M => ⟨fun hM => (h M hM).2, maximal_of_index hp.out⟩, fun M hM => ?_⟩
  · obtain ⟨M, hM, -⟩ := exists_maximal (bot_ne_top (α := Subgroup G))
    exact ⟨M, hM⟩
  · obtain ⟨hn, hi⟩ := h M hM
    rw [index_eq_card] at hi
    exact ⟨hn, isCyclic_of_prime_card hi, hi⟩

/-! ### The two proofs -/

/-- `grp.pgroups.maximal-subgroups.proof-normaliser-of-a-maximal-subgroup`. The normaliser of a
maximal subgroup is larger than the subgroup, so it is `G`. -/
theorem normaliser_of_a_maximal_subgroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hG : IsPGroup p G) :
    ((∀ H : Subgroup G, H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧ ∃ M : Subgroup G, IsCoatom M) ∧
    (∀ M : Subgroup G, IsCoatom M ↔ M.index = p) ∧
    ∀ M : Subgroup G, IsCoatom M → ∃ _ : M.Normal, IsCyclic (G ⧸ M) ∧ Nat.card (G ⧸ M) = p := by
  refine conclude fun M hM => ?_
  have hn : Group.IsNilpotent G := hG.isNilpotent
  have grow : M < normalizer (M : Set G) :=
    Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.2 hM.1)
  have : M.Normal := normalizer_eq_top_iff.1 (hM.2 _ grow)
  exact ⟨this, index_of_normal hG hM⟩

/-- The induction on `|G|` of the second proof. -/
theorem normal_of_index_by_centre {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → Nat.card G = m →
      ∀ M : Subgroup G, IsCoatom M → M.Normal ∧ M.index = p := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro G _ _ hG hm M hM
  have : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hM.1 (Subsingleton.elim _ _)
  have hZ : Nontrivial (center G) := hG.center_nontrivial
  by_cases hc : center G ≤ M
  · -- Case 2: pass to `G/Z`
    have hs := QuotientGroup.mk'_surjective (center G)
    have hk : (QuotientGroup.mk' (center G)).ker ≤ M := by rwa [QuotientGroup.ker_mk']
    have back : (M.map (QuotientGroup.mk' (center G))).comap (QuotientGroup.mk' (center G)) = M :=
      comap_map_eq_self hk
    have hM' : IsCoatom (M.map (QuotientGroup.mk' (center G))) := by
      refine ⟨fun h => hM.1 (by rw [← back, h, comap_top]), fun K hK => ?_⟩
      have lt : M < K.comap (QuotientGroup.mk' (center G)) := by
        rw [← back]; exact (comap_lt_comap_of_surjective hs).2 hK
      rw [← map_comap_eq_self_of_surjective hs K, hM.2 _ lt, map_top_of_surjective _ hs]
    have small : Nat.card (G ⧸ center G) < m := by
      have h1 := (center G).card_eq_card_quotient_mul_card_subgroup
      have h2 := Finite.one_lt_card_iff_nontrivial.2 hZ
      have h3 : 0 < Nat.card (G ⧸ center G) := Nat.card_pos
      rw [← hm, h1]
      exact lt_mul_of_one_lt_right h3 h2
    obtain ⟨n1, n2⟩ := ih _ small (G ⧸ center G) (hG.to_quotient _) rfl _ hM'
    refine ⟨back ▸ n1.comap _, ?_⟩
    rw [← back, index_comap_of_surjective _ hs, n2]
  · -- Case 1: `M Z = G`
    have top : M ⊔ center G = ⊤ := hM.2 _ (left_lt_sup.2 hc)
    have nor : M.Normal := by
      refine ⟨fun k hk g => ?_⟩
      have hg : g ∈ ((M ⊔ center G : Subgroup G) : Set G) := by rw [top]; exact mem_top g
      rw [mul_normal] at hg
      obtain ⟨a, ha, z, hz, rfl⟩ := hg
      have e : a * z * k * (a * z)⁻¹ = a * k * a⁻¹ := by
        have := mem_center_iff.1 hz k
        calc a * z * k * (a * z)⁻¹ = a * (z * k) * z⁻¹ * a⁻¹ := by group
          _ = _ := by rw [← this]; group
      change a * z * k * (a * z)⁻¹ ∈ M
      rw [e]
      exact mul_mem (mul_mem ha hk) (inv_mem ha)
    exact ⟨nor, index_of_normal hG hM⟩

/-- `grp.pgroups.maximal-subgroups.proof-centre-inside-or-outside`. Strong induction on `|G|`: the
centre is not inside `M`, or one passes to `G/Z(G)`. -/
theorem centre_inside_or_outside {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hG : IsPGroup p G) :
    ((∀ H : Subgroup G, H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧ ∃ M : Subgroup G, IsCoatom M) ∧
    (∀ M : Subgroup G, IsCoatom M ↔ M.index = p) ∧
    ∀ M : Subgroup G, IsCoatom M → ∃ _ : M.Normal, IsCyclic (G ⧸ M) ∧ Nat.card (G ⧸ M) = p :=
  conclude (normal_of_index_by_centre _ G hG rfl)

end Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP
