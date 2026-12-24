import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

namespace Arche.Lessons.Nilpotent.ProperSubgroupsNilpotentSolvable

open Group Subgroup MulAction
open scoped Pointwise

universe u

/-- grp.nilpotent.proper-subgroups-nilpotent-implies-solvable and
grp.nilpotent.proper-subgroups-nilpotent-implies-solvable.proof-minimal-counterexample-and-intersecting-maximal-subgroups.
Strong induction implements the choice of a least counterexample. -/
theorem solvable (G : Type u) [Group G] [Finite G]
    (proper : ∀ H : Subgroup G, H ≠ ⊤ → IsNilpotent H) : Group.IsSolvable G := by
  classical
  -- least-counterexample
  induction n : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
  subst n
  by_contra bad
  -- Group.isSolvable_of_comm excludes abelian groups, hence also cyclic
  -- groups by IsCyclic.commGroup.
  have nonab : ¬ ∀ a b : G, a * b = b * a := fun h => bad (Group.isSolvable_of_comm h)
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun h =>
    nonab fun _ _ => h.elim _ _
  have noncyclic : ¬ IsCyclic G := by
    intro hc
    exact nonab (IsCyclic.commGroup (α := G)).mul_comm
  have cyclicProper (x : G) : zpowers x ≠ ⊤ :=
    fun h => noncyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, h⟩)
  have simple (N : Subgroup G) [N.Normal] (hn : N ≠ ⊤) : N = ⊥ := by
    by_contra hne
    have := proper N hn
    -- Group.IsNilpotent.to_isSolvable and Group.isSolvable_of_subgroup_quotient.
    -- Subgroup.index_eq_card and Subgroup.index_mul_card give the quotient order.
    have small : Nat.card (G ⧸ N) < Nat.card G := by
      rw [← N.index_eq_card, ← N.index_mul_card]
      exact lt_mul_of_one_lt_right (show 0 < N.index from Nat.card_pos)
        ((N.one_lt_card_iff_ne_bot).mpr hne)
    have : Group.IsSolvable (G ⧸ N) := by
      apply ih _ small (G ⧸ N) _ rfl
      intro K hk
      -- Correspondence via Subgroup.comap_injective and the surjective restriction.
      let f := QuotientGroup.mk' N
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
      have := proper (K.comap f) (fun e => hk (comap_injective hf (e.trans (comap_top f).symm)))
      -- Group.nilpotent_of_surjective applies quotient closure to that restriction.
      exact Group.nilpotent_of_surjective (f.subgroupComap K) (f.subgroupComap_surjective K hf)
    exact bad (Group.isSolvable_of_subgroup_quotient N)
  -- Subgroup.normalizer_eq_top_iff turns simplicity into a proper normalizer.
  have normProper (D : Subgroup G) (hD : D ≠ ⊤) (hne : D ≠ ⊥) : normalizer (D : Set G) ≠ ⊤ := by
    intro e
    have : D.Normal := normalizer_eq_top_iff.mp e
    exact hne (simple D hD)

  -- maximal-subgroups-meet-trivially
  have meet (A B : Subgroup G) (ha : IsCoatom A) (hb : IsCoatom B) (hab : A ≠ B) :
      A ⊓ B = ⊥ := by
    by_contra nonzero
    let pairs : Set (Subgroup G × Subgroup G) :=
      {t | IsCoatom t.1 ∧ IsCoatom t.2 ∧ t.1 ≠ t.2}
    obtain ⟨⟨I, J⟩, ⟨hi, hj, hij⟩, largest⟩ := pairs.exists_max_image
      (fun t => Nat.card ↥(t.1 ⊓ t.2)) (Set.toFinite _) ⟨(A, B), ha, hb, hab⟩
    let D := I ⊓ J
    have hd : D ≠ ⊥ := D.one_lt_card_iff_ne_bot.mp
      (lt_of_lt_of_le ((A ⊓ B).one_lt_card_iff_ne_bot.mpr nonzero)
        (largest (A, B) ⟨ha, hb, hab⟩))
    have strict (X Y : Subgroup G) (hx : IsCoatom X) (hy : IsCoatom Y) (ne : X ≠ Y) :
        X ⊓ Y < X := by
      refine lt_of_le_not_ge inf_le_left fun h => ?_
      have le : X ≤ Y := h.trans inf_le_right
      exact ne (le.antisymm ((isCoatom_iff_ge_of_le.mp hx).2 Y hy.1 le))
    have outside (X : Subgroup G) (hx : IsCoatom X) (lt : D < X) :
        ∃ x ∈ X, x ∈ normalizer (D : Set G) ∧ x ∉ D := by
      have := proper X hx.1
      -- Group.normalizerCondition_of_isNilpotent in X, transported by
      -- Subgroup.subgroupOf_normalizer_eq to the ambient normalizer.
      have grow := Group.normalizerCondition_of_isNilpotent (D.subgroupOf X)
        (lt_top_iff_ne_top.mpr (mt subgroupOf_eq_top.mp lt.not_ge))
      rw [← subgroupOf_normalizer_eq lt.le] at grow
      obtain ⟨x, hx', hnot⟩ := Set.exists_of_ssubset
        (show (D.subgroupOf X : Set X) ⊂ (normalizer (D : Set G)).subgroupOf X from grow)
      exact ⟨x, x.property, hx', hnot⟩
    have di : D < I := strict I J hi hj hij
    have dj : D < J := by simpa [D, inf_comm] using strict J I hj hi hij.symm
    have xi := outside I hi di
    have xj := outside J hj dj
    obtain ⟨M, hm, le⟩ := (eq_top_or_exists_le_coatom (normalizer (D : Set G))).resolve_left
      (normProper D (di.trans_le le_top).ne hd)
    have forced (X : Subgroup G) (hx : IsCoatom X) (dx : D ≤ X)
        (w : ∃ x ∈ X, x ∈ normalizer (D : Set G) ∧ x ∉ D) : M = X := by
      obtain ⟨x, xx, xn, xd⟩ := w
      by_contra ne
      have lt : D < M ⊓ X := lt_of_le_not_ge (le_inf (D.le_normalizer.trans le) dx)
        (fun h => xd (h (show x ∈ M ⊓ X from ⟨le xn, xx⟩)))
      have more := Set.ncard_lt_ncard (show (D : Set G) ⊂ ↑(M ⊓ X) from lt)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at more
      exact more.not_ge (largest (M, X) ⟨hm, hx, ne⟩)
    exact hij ((forced I hi di.le xi).symm.trans (forced J hj dj.le xj))

  -- self-normalising
  let family (M : Subgroup G) := orbit (ConjAct G) M
  let U (M : Subgroup G) : Set G := ⋃ K : family M, (K.val : Set G)
  have inside (M : Subgroup G) : (M : Set G) ⊆ U M :=
    Set.subset_iUnion (fun K : family M => (K.val : Set G)) ⟨M, mem_orbit_self M⟩
  have one (M : Subgroup G) : (1 : G) ∈ U M := inside M M.one_mem
  have conjugate (M : Subgroup G) (hm : IsCoatom M) (K : family M) :
      IsCoatom K.val ∧ Nat.card K.val = Nat.card M := by
    obtain ⟨g, hg⟩ := K.property
    rw [← hg]
    let e := MulAut.conj (ConjAct.ofConjAct g)
    exact ⟨(e.mapSubgroup.isCoatom_iff M).mpr hm,
      card_map_of_injective (f := e.toMonoidHom) e.injective⟩
  -- Use the equivalent additive identity to avoid truncated subtraction.
  have selfNormalising (M : Subgroup G) (hm : IsCoatom M) :
      1 < Nat.card M ∧ (U M).ncard + M.index = 1 + Nat.card G := by
    have nontriv : M ≠ ⊥ := by
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      intro e
      have le := (isCoatom_iff_ge_of_le.mp hm).2 (zpowers x) (cyclicProper x)
        (e ▸ bot_le)
      exact hx (mem_bot.mp (e ▸ (le (mem_zpowers x))))
    have self : normalizer (M : Set G) = M :=
      le_antisymm ((isCoatom_iff_ge_of_le.mp hm).2 _ (normProper M hm.1 nontriv)
        M.le_normalizer) M.le_normalizer
    -- Number of conjugates via MulAction.orbitEquivQuotientStabilizer
    -- and Subgroup.conjAct_pointwise_smul_iff.
    have num : Nat.card (family M) = M.index := by
      have stab : stabilizer (ConjAct G) M = M.comap ConjAct.ofConjAct.toMonoidHom := by
        ext g
        rw [mem_stabilizer_iff]
        change g • M = M ↔ ConjAct.ofConjAct g ∈ M
        exact (conjAct_pointwise_smul_iff (g := ConjAct.ofConjAct g) (H := M)).trans
          (by rw [self])
      rw [show family M = orbit (ConjAct G) M from rfl,
        Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) M), stab]
      rfl
    -- Remove the identity before summing, then restore it once.
    let part (K : family M) : Set G := (K.val : Set G) \ {1}
    have disj : Pairwise (Function.onFun Disjoint part) := by
      intro K L ne
      apply Set.disjoint_left.mpr
      intro x hx hy
      have h : x ∈ K.val ⊓ L.val := ⟨hx.1, hy.1⟩
      rw [meet _ _ (conjugate M hm K).1 (conjugate M hm L).1 (mt Subtype.ext ne)] at h
      exact hx.2 (mem_bot.mp h)
    have size (K : family M) : (part K).ncard = Nat.card M - 1 := by
      unfold part
      rw [Set.ncard_sdiff_singleton_of_mem K.val.one_mem, ← Nat.card_coe_set_eq]
      exact congrArg (· - 1) (conjugate M hm K).2
    have union : U M \ {1} = ⋃ K, part K := by
      exact Set.iUnion_sdiff {1} (fun K : family M => (K.val : Set G))
    have countParts : (U M \ {1}).ncard = M.index * (Nat.card M - 1) := by
      let := Fintype.ofFinite (family M)
      rw [union, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj,
        finsum_eq_sum_of_fintype]
      simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, num]
    have big := M.one_lt_card_iff_ne_bot.mpr nontriv
    rw [Set.ncard_sdiff_singleton_of_mem (one M), Nat.mul_sub, M.index_mul_card,
      mul_one] at countParts
    have pos := (Set.ncard_pos (Set.toFinite (U M))).mpr (show (U M).Nonempty from ⟨1, one M⟩)
    have bound := Nat.mul_le_mul_left M.index big.le
    rw [M.index_mul_card, mul_one] at bound
    exact ⟨big, by omega⟩

  -- count
  obtain ⟨M, hm, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  obtain ⟨m, cm⟩ := selfNormalising M hm
  have k := one_lt_index_of_ne_top hm.1
  have less : U M ≠ Set.univ := by
    intro e
    rw [e, Set.ncard_univ] at cm
    omega
  obtain ⟨x, _, out⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr less)
  obtain ⟨L, hl, sub⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left (cyclicProper x)
  have different : L ∉ family M := fun h =>
    out (Set.mem_iUnion.mpr ⟨⟨L, h⟩, sub (mem_zpowers x)⟩)
  obtain ⟨l, cl⟩ := selfNormalising L hl
  have inter : U L ∩ U M = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨one L, one M⟩)
    intro y hy
    obtain ⟨A, ha⟩ := Set.mem_iUnion.mp hy.1
    obtain ⟨B, hb⟩ := Set.mem_iUnion.mp hy.2
    have ne : A.val ≠ B.val := by
      intro e
      have eq : family L = family M :=
        (orbit_eq_iff.mpr A.property).symm.trans (orbit_eq_iff.mpr (e.symm ▸ B.property))
      exact different (eq ▸ (show L ∈ family L from mem_orbit_self L))
    have h : y ∈ A.val ⊓ B.val := ⟨ha, hb⟩
    rw [meet _ _ (conjugate L hl A).1 (conjugate M hm B).1 ne] at h
    exact mem_bot.mp h
  have half (H : Subgroup G) (big : 1 < Nat.card H) : H.index * 2 ≤ Nat.card G :=
    (Nat.mul_le_mul_left H.index big).trans_eq H.index_mul_card
  have total := Set.ncard_union_add_ncard_inter (U L) (U M)
  rw [inter, Set.ncard_singleton] at total
  have tooMany : Nat.card G + 1 ≤ (U L ∪ U M).ncard := by
    have := half L l
    have := half M m
    omega
  exact (Set.ncard_le_card _).not_gt tooMany

end Arche.Lessons.Nilpotent.ProperSubgroupsNilpotentSolvable

#print axioms Arche.Lessons.Nilpotent.ProperSubgroupsNilpotentSolvable.solvable
