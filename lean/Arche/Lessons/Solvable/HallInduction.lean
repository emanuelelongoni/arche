import Arche.Lessons.Solvable.HallSubgroupsInherited
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-!
# Hall's theorem by induction through a minimal normal subgroup

The two proofs `grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus`
(Proof A) and `grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument`
(Proof B). They share the induction `frame`, and differ in the hard case: a normal `p`-subgroup `M`
with `p ∉ π` whose quotient is a `π`-group. The Frattini argument for Hall subgroups,
`grp.solvable.hall-frattini-argument.proof-conjugacy-in-n`, follows from the theorem.
-/

namespace Arche.Lessons.Solvable.HallInduction

open Subgroup ClimbAChiefSeries
open HallSubgroupsInherited (card_mul_relIndex index_inf_eq index_eq)

universe u

variable {G : Type u} [Group G] {π : Set ℕ}

/-! ### The order criterion, and Hall subgroups of subgroups and quotients -/

/-- Two Hall `π`-subgroups have the same order. -/
lemma IsHall.card_eq [Finite G] {H K : Subgroup G} (hH : IsHall π H) (hK : IsHall π K) :
    Nat.card H = Nat.card K := by
  have key : ∀ {A B : Subgroup G}, IsHall π A → IsHall π B → Nat.card A ∣ Nat.card B := by
    intro A B hA hB
    have co : (Nat.card A).Coprime B.index :=
      Nat.coprime_of_dvd fun q hq h1 h2 => hB.2 q hq h2 (hA.1 q hq h1)
    refine co.dvd_of_dvd_mul_right ?_
    rw [B.card_mul_index]
    exact card_subgroup_dvd_card A
  exact Nat.dvd_antisymm (key hH hK) (key hK hH)

/-- A Hall `π`-subgroup of `L` is one of `G`, if no prime of `π` divides the index of `L`. -/
lemma IsHall.of_subgroup {L : Subgroup G} (hL : ∀ q, q.Prime → q ∣ L.index → q ∉ π)
    {H : Subgroup L} (hH : IsHall π H) : IsHall π (H.map L.subtype) := by
  refine ⟨?_, fun q hq hd => ?_⟩
  · rw [card_map_of_injective L.subtype_injective]
    exact hH.1
  · rw [index_map_subtype] at hd
    exact (hq.dvd_mul.mp hd).elim (hH.2 q hq) (hL q hq)

/-- A Hall `π`-subgroup of `G` is one of every subgroup that contains it. -/
lemma IsHall.subgroupOf {H L : Subgroup G} (hH : IsHall π H) (le : H ≤ L) :
    IsHall π (H.subgroupOf L) := by
  refine ⟨?_, fun q hq hd => hH.2 q hq (hd.trans (relIndex_dvd_index_of_le le))⟩
  rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
  exact hH.1

/-- Hall `π`-subgroups of `G` that lie in a good subgroup are conjugate. -/
lemma conj_of_good_subgroup {L H K : Subgroup G} (good : Good π L) (hH : IsHall π H)
    (hK : IsHall π K) (h1 : H ≤ L) (h2 : K ≤ L) : ∃ g : G, conj g H = K := by
  obtain ⟨l, hl⟩ := good.2 _ _ (IsHall.subgroupOf hH h1) (IsHall.subgroupOf hK h2)
  refine ⟨l, ?_⟩
  have h := congrArg (Subgroup.map L.subtype) hl
  rw [subgroupOf_map_subtype, inf_eq_left.mpr h2] at h
  refine Eq.trans ?_ h
  have h3 : H = (H.subgroupOf L).map L.subtype := by
    rw [subgroupOf_map_subtype, inf_eq_left.mpr h1]
  refine (congrArg (conj (l : G)) h3).trans ?_
  rw [conj, conj, Subgroup.map_map, Subgroup.map_map]
  rfl

/-- `[L : M] = |L / M|`, for the preimage `L` of a subgroup of the quotient. -/
lemma relIndex_preimage (M : Subgroup G) [M.Normal] (L : Subgroup (G ⧸ M)) :
    M.relIndex (L.comap (QuotientGroup.mk' M)) = Nat.card L := by
  have h := relIndex_ker (K := L.comap (QuotientGroup.mk' M)) (QuotientGroup.mk' M)
  rwa [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)]
    at h

/-- The preimage of a Hall `π`-subgroup of `G / M`, for a normal `π`-subgroup `M`. -/
lemma lift_exists {M : Subgroup G} [M.Normal] (hM : ∀ q, q.Prime → q ∣ Nat.card M → q ∈ π)
    (good : Good π (G ⧸ M)) : ∃ H : Subgroup G, IsHall π H := by
  obtain ⟨L, hL⟩ := good.1
  have hs := QuotientGroup.mk'_surjective M
  have le : M ≤ L.comap (QuotientGroup.mk' M) := by
    conv_lhs => rw [← QuotientGroup.ker_mk' M]
    exact ker_le_comap _ _
  refine ⟨L.comap (QuotientGroup.mk' M), fun q hq hd => ?_, fun q hq hd => ?_⟩
  · have e : Nat.card (L.comap (QuotientGroup.mk' M)) = Nat.card M * Nat.card L := by
      rw [← card_mul_relIndex le, relIndex_preimage]
    rw [e] at hd
    exact (hq.dvd_mul.mp hd).elim (hM q hq) (hL.1 q hq)
  · rw [index_comap_of_surjective _ hs] at hd
    exact hL.2 q hq hd

/-- Hall `π`-subgroups that contain `M` are conjugate if their images in `G / M` are, by the
correspondence theorem. -/
lemma lift_conj {M : Subgroup G} [M.Normal] (good : Good π (G ⧸ M)) {H K : Subgroup G}
    (hH : IsHall π H) (hK : IsHall π K) (h1 : M ≤ H) (h2 : M ≤ K) : ∃ g : G, conj g H = K := by
  have hs := QuotientGroup.mk'_surjective M
  obtain ⟨g₀, hg₀⟩ := good.2 _ _ (hH.image _ hs) (hK.image _ hs)
  obtain ⟨g, rfl⟩ := hs g₀
  refine ⟨g, ?_⟩
  have h3 : M ≤ conj g H := fun x hx =>
    ⟨g⁻¹ * x * g, h1 (by simpa using Normal.conj_mem x hx g⁻¹), by simp [mul_assoc]⟩
  have eq : (conj g H).map (QuotientGroup.mk' M) = K.map (QuotientGroup.mk' M) := by
    rw [← hg₀, conj, conj, Subgroup.map_map, Subgroup.map_map]
    congr 1
  have := congrArg (Subgroup.comap (QuotientGroup.mk' M)) eq
  rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr h3,
    sup_eq_left.mpr h2] at this

/-- A normal `π`-subgroup lies in every Hall `π`-subgroup: `HM` is a `π`-group that contains `H`. -/
lemma le_of_isHall [Finite G] {M H : Subgroup G} [M.Normal]
    (hM : ∀ q, q.Prime → q ∣ Nat.card M → q ∈ π) (hH : IsHall π H) : M ≤ H := by
  have h1 : IsHall π (H ⊔ M) := by
    refine ⟨fun q hq hd => ?_, fun q hq hd => hH.2 q hq (hd.trans (index_dvd_of_le le_sup_left))⟩
    rw [← card_mul_relIndex (le_sup_right : M ≤ H ⊔ M), relIndex_sup_right] at hd
    exact (hq.dvd_mul.mp hd).elim (hM q hq)
      fun h => hH.1 q hq (h.trans (M.subgroupOf H).index_dvd_card)
  exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left (IsHall.card_eq h1 hH).le).ge

/-! ### The induction -/

/-- All finite solvable groups of smaller order are good. -/
def Smaller (π : Set ℕ) (G : Type u) : Prop :=
  ∀ (L : Type u) [Group L] [Finite L] [Group.IsSolvable L], Nat.card L < Nat.card G → Good π L

lemma Smaller.subgroup [Finite G] [Group.IsSolvable G] (ih : Smaller π G) {L : Subgroup G}
    (h : L ≠ ⊤) : Good π L :=
  ih L (lt_of_le_of_ne (Nat.card_le_card_of_injective _ L.subtype_injective)
    (mt (card_eq_iff_eq_top L).mp h))

lemma Smaller.quotient [Finite G] [Group.IsSolvable G] (ih : Smaller π G) {M : Subgroup G}
    [M.Normal] (h : M ≠ ⊥) : Good π (G ⧸ M) := by
  refine ih (G ⧸ M) ?_
  rw [← M.card_mul_index]
  exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
    (M.one_lt_card_iff_ne_bot.mpr h)

lemma prime_of_dvd {p q : ℕ} (hp : p.Prime) [Finite G] {M : Subgroup G} (hM : IsPGroup p M)
    (hq : q.Prime) (hd : q ∣ Nat.card M) : q = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hM.exists_card_eq
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (ha ▸ hd))

/-- What a proof of the hard case (2b and 2d) has to supply. -/
def HardCase (π : Set ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] (M : Subgroup G) [M.Normal]
    [IsMulCommutative M] (p : ℕ), p.Prime → IsPGroup p M → p ∉ π →
    (∀ q, q.Prime → q ∣ M.index → q ∈ π) → Smaller π G → Good π G

/-- The induction common to the two proofs: a minimal normal subgroup `M`, a `p`-group, and the
cases 1 (`p ∈ π`), 2a and 2c (`p ∉ π` and a proper preimage). -/
theorem frame (hard : HardCase.{u} π) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    Good π G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  have ih : Smaller π G := fun L _ _ _ h => ih _ h L rfl
  rcases subsingleton_or_nontrivial G with hG | hG
  · -- the trivial group
    refine ⟨⟨⊤, fun p hp hd => ?_, fun p hp hd => ?_⟩, fun H K _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
    · rw [Nat.card_unique] at hd
      exact (hp.one_lt.ne' (Nat.dvd_one.mp hd)).elim
    · rw [index_top] at hd
      exact (hp.one_lt.ne' (Nat.dvd_one.mp hd)).elim
  obtain ⟨M, -, hn, hne, hmin⟩ := Nilpotent.FittingSolvable.minimalNormalBelow (⊤ : Subgroup G)
    inferInstance top_ne_bot
  obtain ⟨ab, p, a, hp, hc, -⟩ :=
    Nilpotent.FittingSolvable.minimalNormalOfSolvable M hn hne hmin
  have hM : IsPGroup p M := IsPGroup.of_card hc
  have good : Good π (G ⧸ M) := ih.quotient hne
  have hs := QuotientGroup.mk'_surjective M
  by_cases hpπ : p ∈ π
  · -- Case 1
    have hMπ : ∀ q, q.Prime → q ∣ Nat.card M → q ∈ π :=
      fun q hq hd => prime_of_dvd hp hM hq hd ▸ hpπ
    exact ⟨lift_exists hMπ good, fun H K hH hK =>
      lift_conj good hH hK (le_of_isHall hMπ hH) (le_of_isHall hMπ hK)⟩
  · -- Case 2. If a Hall subgroup of the quotient is everything, this is the hard case
    have whole : ∀ L : Subgroup (G ⧸ M), IsHall π L → L.comap (QuotientGroup.mk' M) = ⊤ →
        Good π G := by
      intro L hL e
      have e' : L = ⊤ := by
        rw [← map_comap_eq_self_of_surjective hs L, e, map_top_of_surjective _ hs]
      refine hard G M p hp hM hpπ (fun q hq hd => hL.1 q hq ?_) ih
      rwa [e', card_top]
    refine ⟨?_, fun H K hH hK => ?_⟩
    · obtain ⟨L, hL⟩ := good.1
      by_cases e : L.comap (QuotientGroup.mk' M) = ⊤
      · exact (whole L hL e).1
      · -- Case 2a
        obtain ⟨H, hH⟩ := (ih.subgroup e).1
        refine ⟨_, IsHall.of_subgroup (fun q hq hd => hL.2 q hq ?_) hH⟩
        rwa [index_comap_of_surjective _ hs] at hd
    · have hK' := hK.image _ hs
      by_cases e : (K.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) = ⊤
      · exact (whole _ hK' e).2 H K hH hK
      · -- Case 2c
        obtain ⟨g₀, hg₀⟩ := good.2 _ _ (hH.image _ hs) hK'
        obtain ⟨g, rfl⟩ := hs g₀
        have eq : (conj g H).map (QuotientGroup.mk' M) = K.map (QuotientGroup.mk' M) := by
          rw [← hg₀, conj, conj, Subgroup.map_map, Subgroup.map_map]
          congr 1
        obtain ⟨x, hx⟩ := conj_of_good_subgroup (ih.subgroup e)
          (hH.of_card_eq (card_conj g H)) hK
          ((le_comap_map _ _).trans (comap_mono eq.le)) (le_comap_map _ _)
        exact ⟨x * g, by rw [← conj_conj, hx]⟩

/-! ### Proof A -/

/-- The hard case of Proof A: the Hall `π`-subgroups are the complements of `M`, and the abelian
case of the Schur–Zassenhaus theorem supplies them and conjugates them. -/
lemma hard_schurZassenhaus : HardCase.{u} π := by
  intro G _ _ _ M _ _ p hp hM hpπ hi _
  have hq : ∀ q, q.Prime → q ∣ Nat.card M → q ∉ π :=
    fun q h hd => prime_of_dvd hp hM h hd ▸ hpπ
  have co : (Nat.card M).Coprime M.index :=
    Nat.coprime_of_dvd fun q h h1 h2 => hq q h h1 (hi q h h2)
  obtain ⟨⟨C, hC⟩, conjugate⟩ := abelianCase M co
  have hall : IsHall π C := by
    refine ⟨fun q h hd => hi q h ?_, fun q h hd => hq q h ?_⟩
    · rwa [hC.symm.index_eq_card]
    · rwa [← hC.index_eq_card]
  have compl : ∀ H : Subgroup G, IsHall π H → IsComplement' M H := by
    intro H hH
    have e : Nat.card H = M.index := by rw [IsHall.card_eq hH hall, hC.symm.index_eq_card]
    exact isComplement'_of_coprime (by rw [e, M.card_mul_index]) (by rwa [e])
  exact ⟨⟨C, hall⟩, fun H K hH hK => conjugate H K (compl H hH) (compl K hK)⟩

/-- Certificate for
`grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus`. -/
theorem hall_by_schurZassenhaus (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    (π : Set ℕ) :
    (∃ H : Subgroup G, IsHall π H) ∧
      ∀ H K : Subgroup G, IsHall π H → IsHall π K →
        ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  frame hard_schurZassenhaus G

/-! ### Proof B -/

/-- The layer above `M`: a normal subgroup `A > M` with `|A| = q ^ k |M|` and `k ≥ 1`. -/
lemma next_layer [Finite G] [Group.IsSolvable G] (M : Subgroup G) [M.Normal] (h : M ≠ ⊤) :
    ∃ (A : Subgroup G) (q k : ℕ), A.Normal ∧ M ≤ A ∧ q.Prime ∧ 0 < k ∧
      M.relIndex A = q ^ k ∧ q ∣ M.index := by
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr h
  obtain ⟨B, -, hn, hne, hmin⟩ := Nilpotent.FittingSolvable.minimalNormalBelow
    (⊤ : Subgroup (G ⧸ M)) inferInstance top_ne_bot
  obtain ⟨-, q, k, hq, hc, hk⟩ :=
    Nilpotent.FittingSolvable.minimalNormalOfSolvable B hn hne hmin
  refine ⟨B.comap (QuotientGroup.mk' M), q, k, hn.comap _, ?_, hq, hk, ?_, ?_⟩
  · conv_lhs => rw [← QuotientGroup.ker_mk' M]
    exact ker_le_comap _ _
  · rw [relIndex_preimage, hc]
  · exact (hc ▸ dvd_pow_self q hk.ne' : q ∣ Nat.card B).trans (card_subgroup_dvd_card B)

/-- The hard case of Proof B: the Frattini argument for a Sylow `q`-subgroup of the next layer.
That `M` is commutative is not used. -/
lemma hard_frattini : HardCase.{u} π := by
  intro G _ _ _ M _ _ p hp hM hpπ hi ih
  have hMπ : ∀ q, q.Prime → q ∣ Nat.card M → q ∉ π :=
    fun q h hd => prime_of_dvd hp hM h hd ▸ hpπ
  by_cases hT : M = ⊤
  · -- `G = M`, and the only Hall subgroup is trivial
    have bot : ∀ H : Subgroup G, IsHall π H → H = ⊥ := by
      intro H hH
      by_contra hne
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (H.one_lt_card_iff_ne_bot.mpr hne).ne'
      refine hMπ r hr ?_ (hH.1 r hr hd)
      rw [hT, card_top]
      exact hd.trans (card_subgroup_dvd_card H)
    refine ⟨⟨⊥, fun r hr hd => ?_, fun r hr hd => hMπ r hr ?_⟩, fun H K hH hK => ⟨1, ?_⟩⟩
    · rw [card_bot] at hd
      exact (hr.one_lt.ne' (Nat.dvd_one.mp hd)).elim
    · rwa [hT, card_top, ← index_bot]
    · rw [bot H hH, bot K hK]
      exact Subgroup.map_bot _
  obtain ⟨A, q, k, hA, hMA, hq, hk, hc, hqi⟩ := next_layer M hT
  have : Fact q.Prime := ⟨hq⟩
  have hqπ : q ∈ π := hi q hq hqi
  have hqM : ¬ q ∣ Nat.card M := fun h => hMπ q hq h hqπ
  have cardA : Nat.card A = Nat.card M * q ^ k := by
    rw [← hc, card_mul_relIndex hMA]
  refine ⟨?_, fun H K hH hK => ?_⟩
  · -- Case 2b, existence
    let S : Sylow q A := default
    let Q : Subgroup G := (S : Subgroup A).map A.subtype
    have cardQ : q ^ k ∣ Nat.card Q := by
      have h1 : (q ^ k).Coprime (S : Subgroup A).index :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr S.not_dvd_index)
      rw [card_map_of_injective A.subtype_injective]
      refine h1.dvd_of_dvd_mul_right ?_
      rw [card_mul_index, cardA]
      exact dvd_mul_left _ _
    have hQ : IsPGroup q Q := S.isPGroup.map A.subtype
    -- `A = MQ`
    have eA : A = M ⊔ Q := by
      refine (eq_of_le_of_card_ge (sup_le hMA (map_subtype_le _)) ?_).symm
      refine Nat.le_of_dvd Nat.card_pos ?_
      rw [cardA]
      exact (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqM).symm)
        |>.mul_dvd_of_dvd_of_dvd (card_dvd_of_le le_sup_left)
          (cardQ.trans (card_dvd_of_le le_sup_right))
    -- the Frattini argument: `G = M N`
    let N : Subgroup G := normalizer (Q : Set G)
    have frattini : M ⊔ N = ⊤ := by
      have h : N ⊔ A = ⊤ := S.normalizer_sup_eq_top
      rw [eA] at h
      rw [← h]
      exact le_antisymm (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
        (sup_le le_sup_right (sup_le le_sup_left (le_normalizer.trans le_sup_right)))
    by_cases hN : N = ⊤
    · -- `Q` is normal in `G`
      have : Q.Normal := normalizer_eq_top_iff.mp hN
      have hne : Q ≠ ⊥ := by
        intro e
        rw [e, card_bot] at cardQ
        exact (Nat.one_lt_pow hk.ne' hq.one_lt).ne' (Nat.dvd_one.mp cardQ)
      exact lift_exists (fun r hr hd => prime_of_dvd hq hQ hr hd ▸ hqπ) (ih.quotient hne)
    · obtain ⟨H, hH⟩ := (ih.subgroup hN).1
      refine ⟨_, IsHall.of_subgroup (fun r hr hd => hMπ r hr (hd.trans ?_)) hH⟩
      -- the index of `N` divides `|M|`
      have h1 : N.relIndex M = N.index := by
        rw [index_inf_eq, sup_comm, frattini, relIndex_top_right]
      rw [← h1]
      exact index_dvd_card _
  · -- Case 2d, conjugacy. The intersection with `A` is a Sylow `q`-subgroup of `A`
    have trace : ∀ L : Subgroup G, IsHall π L →
        IsPGroup q (L.subgroupOf A) ∧ ¬ q ∣ (L.subgroupOf A).index := by
      intro L hL
      have h1 : Nat.card (L.subgroupOf A) ∣ q ^ k := by
        have h2 : (Nat.card (L.subgroupOf A)).Coprime (Nat.card M) := by
          refine Nat.coprime_of_dvd fun r hr h3 h4 => hMπ r hr h4 (hL.1 r hr (h3.trans ?_))
          rw [← card_map_of_injective A.subtype_injective, subgroupOf_map_subtype]
          exact card_dvd_of_le inf_le_left
        refine h2.dvd_of_dvd_mul_left ?_
        rw [← cardA]
        exact card_subgroup_dvd_card _
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).mp h1
      refine ⟨IsPGroup.of_card hj, fun hd => ?_⟩
      -- `[A : L ∩ A] = [LA : L]` divides `[G : L]`
      exact hL.2 q hq (hd.trans (Dvd.intro _ (index_eq L A))) hqπ
    obtain ⟨pH, iH⟩ := trace H hH
    obtain ⟨pK, iK⟩ := trace K hK
    -- Sylow's conjugacy theorem in `A`
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A (pK.toSylow iK) (pH.toSylow iH)
    let K₁ := conj (a : G) K
    have hK₁ : IsHall π K₁ := hK.of_card_eq (card_conj _ K)
    have same : K₁ ⊓ A = H ⊓ A := by
      have h1 : (K.subgroupOf A).map (MulAut.conj a).toMonoidHom = H.subgroupOf A :=
        congrArg (fun S : Sylow q A => (S : Subgroup A)) ha
      have h2 : conj (a : G) A = A := by
        refine le_antisymm ?_ fun x hx => ⟨(a : G)⁻¹ * x * a, ?_, by simp [mul_assoc]⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact Normal.conj_mem x hx (a : G)
        · exact A.mul_mem (A.mul_mem (A.inv_mem a.2) hx) a.2
      calc K₁ ⊓ A = conj (a : G) K ⊓ conj (a : G) A := by rw [h2]
        _ = conj (a : G) (K ⊓ A) := (map_inf _ _ _ (MulAut.conj (a : G)).injective).symm
        _ = ((K.subgroupOf A).map (MulAut.conj a).toMonoidHom).map A.subtype := by
          rw [← subgroupOf_map_subtype, conj, Subgroup.map_map, Subgroup.map_map]
          rfl
        _ = H ⊓ A := by rw [h1, subgroupOf_map_subtype]
    let Q := H ⊓ A
    have hQ : Q ≠ ⊥ := by
      intro e
      have h1 : H.subgroupOf A = ⊥ := by rw [subgroupOf_eq_bot, disjoint_iff]; exact e
      rw [h1, index_bot, cardA] at iH
      exact iH ((dvd_pow_self q hk.ne').trans (dvd_mul_left _ _))
    -- both subgroups normalise the common intersection
    have norm : ∀ L : Subgroup G, L ⊓ A = Q → L ≤ normalizer (Q : Set G) := by
      intro L hL
      rw [← hL]
      intro g hg
      rw [mem_normalizer_iff]
      intro h
      refine ⟨fun hh => ⟨L.mul_mem (L.mul_mem hg hh.1) (L.inv_mem hg),
        Normal.conj_mem h hh.2 g⟩, fun hh => ⟨?_, ?_⟩⟩
      · simpa [mul_assoc] using L.mul_mem (L.mul_mem (L.inv_mem hg) hh.1) hg
      · simpa [mul_assoc] using Normal.conj_mem _ hh.2 g⁻¹
    have hH' := norm H rfl
    have hK' := norm K₁ same
    have fin : ∃ g : G, conj g H = K₁ := by
      by_cases hN : normalizer (Q : Set G) = ⊤
      · have : Q.Normal := normalizer_eq_top_iff.mp hN
        exact lift_conj (ih.quotient hQ) hH hK₁ inf_le_left (same.ge.trans inf_le_left)
      · exact conj_of_good_subgroup (ih.subgroup hN) hH hK₁ hH' hK'
    obtain ⟨g, hg⟩ := fin
    refine ⟨(a : G)⁻¹ * g, ?_⟩
    rw [← conj_conj]
    refine (congrArg (conj (a : G)⁻¹) hg).trans ?_
    rw [conj_conj, inv_mul_cancel, conj]
    ext x
    simp

/-- Certificate for
`grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument`. -/
theorem hall_by_frattini (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    (∃ H : Subgroup G, IsHall π H) ∧
      ∀ H K : Subgroup G, IsHall π H → IsHall π K →
        ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  frame hard_frattini G

/-! ### The Frattini argument for Hall subgroups -/

/-- Certificate for `grp.solvable.hall-frattini-argument.proof-conjugacy-in-n`: `G = N N_G(H)` for a
Hall `π`-subgroup `H` of a solvable normal subgroup `N`. -/
theorem hall_frattini_argument [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (π : Set ℕ) (H : Subgroup G) (le : H ≤ N) (hH : IsHall π (H.subgroupOf N)) :
    {g : G | ∃ x ∈ N, ∃ y ∈ normalizer (H : Set G), x * y = g} = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  -- `g H g⁻¹` is a Hall subgroup of `N`
  have le' : conj g H ≤ N := by
    rintro _ ⟨h, hh, rfl⟩
    exact Normal.conj_mem h (le hh) g
  have hall : IsHall π ((conj g H).subgroupOf N) := by
    refine hH.of_card_eq ?_
    rw [Nat.card_congr (subgroupOfEquivOfLe le').toEquiv, card_conj,
      Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
  obtain ⟨x, hx⟩ := (hall_by_schurZassenhaus N π).2 _ _ hH hall
  have eq : conj (x : G) H = conj g H := by
    have h := congrArg (Subgroup.map N.subtype) hx
    rw [subgroupOf_map_subtype, inf_eq_left.mpr le'] at h
    refine Eq.trans ?_ h
    have h3 : H = (H.subgroupOf N).map N.subtype := by
      rw [subgroupOf_map_subtype, inf_eq_left.mpr le]
    refine (congrArg (conj (x : G)) h3).trans ?_
    rw [conj, Subgroup.map_map, Subgroup.map_map]
    rfl
  refine ⟨x, x.2, (x : G)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  have fix : conj ((x : G)⁻¹ * g) H = H := by
    rw [← conj_conj, ← eq, conj_conj, inv_mul_cancel, conj]
    ext y
    simp
  rw [mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have := fix.le ⟨h, hh, rfl⟩
    simpa [mul_assoc] using this
  · intro hh
    obtain ⟨y, hy, e⟩ := fix.ge hh
    have : y = h := (MulAut.conj ((x : G)⁻¹ * g)).injective e
    exact this ▸ hy

end Arche.Lessons.Solvable.HallInduction
