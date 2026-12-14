import Mathlib

namespace Arche.Lessons.Series.JoinOfSubnormals

open Subgroup

variable {G : Type*} [Group G] {M H K : Subgroup G}

/-- grp.series.minimal-normal-subgroup, just the definition in the ambient group. -/
def MinimalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ T : Subgroup G, T.Normal → T ≤ M → T = ⊥ ∨ T = M

/-- grp.series.minimal-normal-subgroup-exists (1), by finite minimality. -/
private lemma findMinimal [Finite G] (hn : M.Normal) (hne : M ≠ ⊥) :
    ∃ L : Subgroup G, MinimalNormal L ∧ L ≤ M := by
  let S := {T : Subgroup G | T.Normal ∧ T ≠ ⊥ ∧ T ≤ M}
  obtain ⟨L, ⟨hL, hneL, hLM⟩, hmin⟩ :=
    S.toFinite.exists_minimal ⟨M, hn, hne, le_rfl⟩
  refine ⟨L, ⟨hL, hneL, ?_⟩, hLM⟩
  intro T ht htl
  exact or_iff_not_imp_left.mpr fun h =>
    le_antisymm htl (hmin (show T ∈ S from ⟨ht, h, htl.trans hLM⟩) htl)

/-- grp.series.minimal-normal-subgroup-exists (2), pulling a normal subgroup back. -/
private lemma moveMinimal (h : MinimalNormal M) (e : MulAut G) :
    MinimalNormal (M.map e.toMonoidHom) := by
  let f := e.toMonoidHom
  have hi : Function.Injective f := e.injective
  have hs : Function.Surjective f := e.surjective
  refine ⟨h.1.map f hs, mt (M.map_eq_bot_iff_of_injective hi).mp h.2.1, ?_⟩
  intro T ht hle
  have hsub : T.comap f ≤ M :=
    (comap_mono (f := f) hle).trans_eq (comap_map_eq_self_of_injective hi M)
  rcases h.2.2 _ (ht.comap f) hsub with he | he <;>
    rw [← map_comap_eq_self_of_surjective hs T, he] <;> simp [f]

/-- grp.series.minimal-normal-normalises-subnormal.proof-generate-by-minimal-normal-subgroups-of-a-proper-normal-subgroup
Step generate. The supremum is taken in G after inclusion from N. -/
private lemma generate [Finite G] (hM : MinimalNormal M) (N : Subgroup G) [N.Normal]
    (hn : (M.subgroupOf N).Normal) (hne : M.subgroupOf N ≠ ⊥) :
    ∃ C : G → Subgroup N, (∀ g, MinimalNormal (C g)) ∧
      M = ⨆ g, (C g).map N.subtype := by
  obtain ⟨L, hL, hLM⟩ := findMinimal hn hne
  -- MulAut.conjNormal restricts ambient conjugation to N.
  let c : G →* MulAut N := MulAut.conjNormal
  let C := fun g => L.map (c g).toMonoidHom
  have hC (g : G) : MinimalNormal (C g) := moveMinimal hL (c g)
  let A := fun g => (C g).map N.subtype
  have hA (g : G) : A g ≤ M := by
    rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hM.1.conj_mem z (hLM hz) g
  have shift (x g : G) : (A g).map (MulAut.conj x).toMonoidHom = A (x * g) := by
    unfold A C
    rw [map_map, map_map, map_map]
    congr 1
    ext z
    change x * ↑(c g z) * x⁻¹ = ↑(c (x * g) z)
    rw [map_mul]
    rfl
  -- Subgroup.map_iSup transports the join, then left multiplication permutes its indices.
  have hnA : (⨆ g, A g).Normal := by
    apply normal_iff_map_conj_eq.mpr
    intro x
    rw [Subgroup.map_iSup]
    exact (iSup_congr (shift x)).trans ((Equiv.mulLeft x).iSup_comp (g := A))
  have hneA : (⨆ g, A g) ≠ ⊥ := by
    intro he
    have h1 : A 1 ≤ ⊥ := he ▸ (le_iSup A 1)
    exact (hC 1).2.1 (((C 1).map_eq_bot_iff_of_injective N.subtype_injective).mp
      (eq_bot_iff.mpr h1))
  exact ⟨C, hC, ((hM.2.2 _ hnA (iSup_le hA)).resolve_left hneA).symm⟩

/-- grp.series.minimal-normal-normalises-subnormal, by
grp.series.minimal-normal-normalises-subnormal.proof-generate-by-minimal-normal-subgroups-of-a-proper-normal-subgroup -/
theorem normalises [Finite G] (hM : MinimalNormal M) (hH : H.IsSubnormal) :
    M ≤ normalizer H := by
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    -- reduce. Take the penultimate term in a shortest ascending chain.
    by_cases he : H = ⊤
    · subst H
      exact le_normalizer_iff.mpr fun _ _ _ _ => mem_top _
    classical
    have chain := IsSubnormal.isSubnormal_iff.mp hH
    obtain ⟨f, mono, normal, start, finish⟩ := Nat.find_spec chain
    have pos : 0 < Nat.find chain := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, start] at finish
      exact he finish
    let j := Nat.find chain - 1
    let N := f j
    have hlt : N < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      Nat.find_min chain (show j < Nat.find chain by unfold j; omega)
        ⟨f, mono, normal, start, h⟩
    have hHN : H ≤ N := start ▸ mono (Nat.zero_le j)
    have hN : N.Normal := by
      have hn := normal j
      rw [normal_subgroupOf_iff_le_normalizer (mono (Nat.le_succ j)),
          show j.succ = Nat.find chain by unfold j; omega,
          finish, top_le_iff, normalizer_eq_top_iff] at hn
      exact hn
    -- Restrict the same chain to N. Its jth term is now the top subgroup.
    have hsub : (H.subgroupOf N).IsSubnormal := by
      refine IsSubnormal.isSubnormal_iff.mpr ⟨j, fun i => (f i).comap N.subtype,
        fun _ _ h => comap_mono (mono h), ?_, by change (f 0).comap N.subtype = _; rw [start]; rfl, ?_⟩
      · intro i
        have hn := normal i
        have le := mono (Nat.le_succ i)
        rw [normal_subgroupOf_iff_le_normalizer le] at hn
        rw [normal_subgroupOf_iff_le_normalizer (comap_mono le)]
        exact (comap_mono hn).trans (le_normalizer_comap N.subtype)
      · exact top_le_iff.mp fun x _ => x.property
    have : M.Normal := hM.1
    -- apart. Subgroup.commute_of_normal_of_disjoint gives elementwise commutation.
    by_cases hd : M ⊓ N = ⊥
    · apply le_normalizer_iff.mpr
      intro m hm y hy
      rw [(commute_of_normal_of_disjoint M N hM.1 hN (disjoint_iff.mpr hd)
        m y hm (hHN hy)).eq, mul_inv_cancel_right]
      exact hy
    -- inside. Subgroup.normal_inf_normal and minimality give the dichotomy.
    have hi := (hM.2.2 (M ⊓ N) (normal_inf_normal M N) inf_le_left).resolve_left hd
    have hMN : M ≤ N := inf_eq_left.mp hi
    have hne : M.subgroupOf N ≠ ⊥ := fun h =>
      hd (disjoint_iff.mp (subgroupOf_eq_bot.mp h))
    -- generate. Subgroup.normal_subgroupOf restricts normality to N.
    obtain ⟨C, hc, hgen⟩ := generate hM N normal_subgroupOf hne
    -- induct. Subgroup.subgroupOf_normalizer_eq returns to the ambient normalizer.
    have hsmall : Nat.card N < n := by
      rw [← hn]
      simpa only [card_top] using card_lt_of_lt hlt
    rw [hgen]
    apply iSup_le
    intro g
    apply map_le_iff_le_comap.mpr
    change C g ≤ (normalizer H).subgroupOf N
    rw [subgroupOf_normalizer_eq hHN]
    exact ih _ hsmall (hc g) hsub rfl

/-- grp.series.join-of-subnormals-finite.proof-quotient-by-a-minimal-normal-subgroup
Step pull-back. Subgroup.map and Subgroup.comap give the image and preimage subgroups.
Subgroup.mem_sup_of_normal_right identifies the join with the product. -/
private lemma pullBack (H K M : Subgroup G) [M.Normal] :
    let p := QuotientGroup.mk' M
    (H.map p ⊔ K.map p).comap p = (H ⊔ K) ⊔ M := by
  intro p
  -- sup_le is the least-upper-bound property of the join. MonoidHom.ker_le_comap
  -- and QuotientGroup.ker_mk' give the inclusion of M.
  refine le_antisymm ?reverse ?forward
  case forward =>
    refine sup_le (sup_le (map_le_iff_le_comap.mp le_sup_left)
      (map_le_iff_le_comap.mp le_sup_right)) ?_
    exact (QuotientGroup.ker_mk' M).symm.le.trans (p.ker_le_comap _)
  case reverse =>
    have him : H.map p ⊔ K.map p ≤ (H ⊔ K).map p :=
      sup_le (map_mono le_sup_left) (map_mono le_sup_right)
    intro g hg
    obtain ⟨x, hx, he⟩ := him hg
    exact mem_sup_of_normal_right.mpr
      ⟨x, hx, x⁻¹ * g, QuotientGroup.eq.mp he, mul_inv_cancel_left x g⟩

/-- grp.series.join-of-subnormals-finite.proof-quotient-by-a-minimal-normal-subgroup
Step normalise. First include the join in its conjugate, then use the inverse. -/
private lemma normaliseJoin (hh : M ≤ normalizer H) (hk : M ≤ normalizer K) :
    M ≤ normalizer (H ⊔ K : Subgroup G) := by
  let J := H ⊔ K
  have lower (m : G) (hm : m ∈ M) : J ≤ J.map (MulAut.conj m).toMonoidHom := by
    exact sup_le ((mem_normalizer_iff_map_conj_eq.mp (hh hm)).symm.le.trans
      (map_mono le_sup_left)) ((mem_normalizer_iff_map_conj_eq.mp (hk hm)).symm.le.trans
      (map_mono le_sup_right))
  intro m hm
  apply mem_normalizer_iff_map_conj_eq.mpr
  refine le_antisymm ?_ (lower m hm)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := lower m⁻¹ (M.inv_mem hm) hx
  rw [← he]
  change m * (m⁻¹ * y * (m⁻¹)⁻¹) * m⁻¹ ∈ J
  simpa [mul_assoc] using hy

/-- grp.series.join-of-subnormals-finite, by
grp.series.join-of-subnormals-finite.proof-quotient-by-a-minimal-normal-subgroup -/
theorem join [Finite G] (hH : H.IsSubnormal) (hK : K.IsSubnormal) :
    (H ⊔ K).IsSubnormal := by
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    -- choose. Lagrange via Subgroup.card_eq_card_quotient_mul_card_subgroup.
    cases subsingleton_or_nontrivial G with
    | inl h =>
      rw [Subsingleton.elim (H ⊔ K) ⊤]
      exact IsSubnormal.top
    | inr h =>
      obtain ⟨M, hM, _⟩ := findMinimal (normal_top (G := G)) top_ne_bot
      have : M.Normal := hM.1
      have hsmall : Nat.card (G ⧸ M) < n := by
        calc
          _ < Nat.card (G ⧸ M) * Nat.card M :=
            lt_mul_of_one_lt_right Nat.card_pos (M.one_lt_card_iff_ne_bot.mpr hM.2.1)
          _ = n := M.card_eq_card_quotient_mul_card_subgroup.symm.trans hn
      -- quotient. QuotientGroup.mk'_surjective and IsSubnormal.map.
      let p := QuotientGroup.mk' M
      have hs : Function.Surjective p := QuotientGroup.mk'_surjective M
      have him : (H.map p ⊔ K.map p).IsSubnormal :=
        ih _ hsmall (hH.map hs) (hK.map hs) rfl
      -- pull-back. IsSubnormal.comap and the two inclusions in pullBack.
      have hJM : ((H ⊔ K) ⊔ M).IsSubnormal := by
        rw [← pullBack H K M]
        exact him.comap p
      -- normalise. Apply normalises twice, then the normalizer universal property.
      have hm := normaliseJoin (normalises hM hH) (normalises hM hK)
      have hJ : ((H ⊔ K).subgroupOf ((H ⊔ K) ⊔ M)).Normal :=
        (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr (sup_le le_normalizer hm)
      -- conclude. Normal.isSubnormal and IsSubnormal.trans.
      exact IsSubnormal.trans le_sup_left hJ.isSubnormal hJM

#print axioms normalises
#print axioms join

end Arche.Lessons.Series.JoinOfSubnormals
