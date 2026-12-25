import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Arche.Lessons.Nilpotent.FittingSolvable

/-!
# Climb a chief series

`grp.solvable.hall-existence.proof-climb-a-chief-series`, a proof of Hall's theorem
`grp.solvable.hall-existence`. Existence and conjugacy of Hall subgroups pass from a quotient by an
abelian normal `p`-subgroup to the group itself, and so they climb a chief series layer by layer.
-/

namespace Arche.Lessons.Solvable.ClimbAChiefSeries

open Subgroup MulAction

variable {G Q : Type*} [Group G] [Group Q]

/-- `H` is a Hall `π`-subgroup: all primes that divide its order lie in `π`, and no prime that
divides its index does. -/
def IsHall (π : Set ℕ) (H : Subgroup G) : Prop :=
  (∀ p, p.Prime → p ∣ Nat.card H → p ∈ π) ∧ ∀ p, p.Prime → p ∣ H.index → p ∉ π

/-- The subgroup `g H g⁻¹`. -/
abbrev conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

/-- A group is good if it has a Hall `π`-subgroup and any two of them are conjugate. -/
def Good (π : Set ℕ) (G : Type*) [Group G] : Prop :=
  (∃ H : Subgroup G, IsHall π H) ∧
    ∀ H K : Subgroup G, IsHall π H → IsHall π K → ∃ g : G, conj g H = K

lemma card_conj (g : G) (H : Subgroup G) : Nat.card (conj g H) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm

lemma conj_conj (a b : G) (H : Subgroup G) : conj a (conj b H) = conj (a * b) H := by
  rw [conj, conj, conj, Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

/-- In a finite group the order alone decides whether a subgroup is a Hall `π`-subgroup. -/
lemma IsHall.of_card_eq [Finite G] {π : Set ℕ} {H K : Subgroup G} (h : IsHall π H)
    (e : Nat.card K = Nat.card H) : IsHall π K := by
  have hi : K.index = H.index := by
    have h1 := H.card_mul_index.trans K.card_mul_index.symm
    rw [e] at h1
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm
  exact ⟨e ▸ h.1, hi ▸ h.2⟩

/-- A complement of `N` is a transversal, and it is the stabiliser of the class of this
transversal. -/
lemma complement_eq_stabilizer [Finite G] {N H : Subgroup G} [N.Normal] [IsMulCommutative N]
    (co : (Nat.card N).Coprime N.index) (h : IsComplement' N H) :
    ∃ α : N.QuotientDiff, H = stabilizer G α := by
  let T : N.LeftTransversal := ⟨(H : Set G), h.symm⟩
  let α : N.QuotientDiff := Quotient.mk'' T
  refine ⟨α, ?_⟩
  have le : H ≤ stabilizer G α := by
    intro x hx
    change (Quotient.mk'' (MulOpposite.op x⁻¹ • T) : N.QuotientDiff) = Quotient.mk'' T
    congr 1
    exact Subtype.ext (op_smul_coe_set (H.inv_mem hx))
  refine eq_of_le_of_card_ge le (le_of_eq ?_)
  rw [← h.symm.index_eq_card, ← (isComplement'_stabilizer_of_coprime (α := α) co).symm.index_eq_card]

/-- `grp.solvable.schur-zassenhaus-abelian-case`, by the action on classes of transversals: an
abelian normal subgroup whose order and index are coprime has a complement, and any two complements
are conjugate. -/
theorem abelianCase [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (co : (Nat.card N).Coprime N.index) :
    (∃ H, IsComplement' N H) ∧
      ∀ H K : Subgroup G, IsComplement' N H → IsComplement' N K → ∃ g : G, conj g H = K := by
  refine ⟨⟨stabilizer G (default : N.QuotientDiff), isComplement'_stabilizer_of_coprime co⟩, ?_⟩
  intro H K hH hK
  obtain ⟨α, rfl⟩ := complement_eq_stabilizer co hH
  obtain ⟨β, rfl⟩ := complement_eq_stabilizer co hK
  obtain ⟨n, rfl⟩ := exists_smul_eq co α β
  exact ⟨n, (stabilizer_smul_eq_stabilizer_map_conj (n : G) α).symm⟩

/-- Step 1. One layer: `M` is an abelian normal `p`-subgroup and `L / M` is a `π`-group. -/
lemma layer {L : Type*} [Group L] [Finite L] {π : Set ℕ} {p : ℕ} (hp : p.Prime) (M : Subgroup L)
    [M.Normal] [IsMulCommutative M] (hM : IsPGroup p M)
    (hπ : ∀ q, q.Prime → q ∣ M.index → q ∈ π) : Good π L := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : ∀ q, q.Prime → q ∣ Nat.card M → q = p := fun q hq hd => by
    obtain ⟨a, ha⟩ := hM.exists_card_eq
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (ha ▸ hd))
  by_cases hpπ : p ∈ π
  · -- `L` is a `π`-group, and its only Hall `π`-subgroup is `L`
    have all : ∀ q, q.Prime → q ∣ Nat.card L → q ∈ π := fun q h hd => by
      rw [← M.card_mul_index] at hd
      exact (h.dvd_mul.mp hd).elim (fun h1 => hq q h h1 ▸ hpπ) (hπ q h)
    have only : ∀ H : Subgroup L, IsHall π H → H = ⊤ := fun H hH => by
      by_contra hne
      obtain ⟨q, h, hd⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp hne)
      exact hH.2 q h hd (all q h (hd.trans H.index_dvd_card))
    refine ⟨⟨⊤, fun q h hd => all q h (hd.trans (card_subgroup_dvd_card _)), fun q h hd => ?_⟩, ?_⟩
    · rw [index_top] at hd
      exact (h.one_lt.ne' (Nat.dvd_one.mp hd)).elim
    · intro H K hH hK
      refine ⟨1, ?_⟩
      rw [only H hH, only K hK]
      exact Subgroup.map_top_of_surjective _ (MulAut.conj (1 : L)).surjective
  · -- the Hall `π`-subgroups are the complements of `M`
    have co : (Nat.card M).Coprime M.index := Nat.Coprime.symm <|
      Nat.coprime_of_dvd fun q h h1 h2 => hpπ (hq q h h2 ▸ hπ q h h1)
    have iff : ∀ H : Subgroup L, IsHall π H ↔ IsComplement' M H := by
      intro H
      constructor
      · intro hH
        have c1 : (Nat.card H).Coprime (Nat.card M) :=
          Nat.coprime_of_dvd fun q h h1 h2 => hpπ (hq q h h2 ▸ hH.1 q h h1)
        have c2 : M.index.Coprime H.index :=
          Nat.coprime_of_dvd fun q h h1 h2 => hH.2 q h h2 (hπ q h h1)
        have e : Nat.card H = M.index := by
          refine Nat.dvd_antisymm (c1.dvd_of_dvd_mul_left ?_) (c2.dvd_of_dvd_mul_right ?_)
          · rw [M.card_mul_index]; exact H.card_subgroup_dvd_card
          · rw [H.card_mul_index]; exact M.index_dvd_card
        exact isComplement'_of_coprime (by rw [e, M.card_mul_index]) (by rwa [e])
      · intro h
        have e : Nat.card H = M.index := h.symm.index_eq_card.symm
        have e' : H.index = Nat.card M := h.index_eq_card
        exact ⟨fun q hq' hd => hπ q hq' (e ▸ hd), fun q hq' hd => hq q hq' (e' ▸ hd) ▸ hpπ⟩
    obtain ⟨⟨H, hH⟩, conjugate⟩ := abelianCase M co
    exact ⟨⟨H, (iff H).mpr hH⟩, fun H K hH hK => conjugate H K ((iff H).mp hH) ((iff K).mp hK)⟩

/-- Step 2. The image of a Hall `π`-subgroup in a quotient is a Hall `π`-subgroup. -/
lemma IsHall.image {π : Set ℕ} {H : Subgroup G} (hH : IsHall π H) (f : G →* Q)
    (hf : Function.Surjective f) : IsHall π (H.map f) :=
  ⟨fun q h hd => hH.1 q h (hd.trans (H.card_map_dvd f)),
    fun q h hd => hH.2 q h (hd.trans (H.index_map_dvd hf))⟩

/-- Step 3. If `M` is an abelian normal `p`-subgroup of `G` and `G / M` is good, then `G` is good.
The quotient is given as a surjective homomorphism with kernel `M`. -/
lemma climb [Finite G] {π : Set ℕ} {p : ℕ} (hp : p.Prime) (f : G →* Q)
    (hf : Function.Surjective f) [IsMulCommutative f.ker] (hM : IsPGroup p f.ker)
    (good : Good π Q) : Good π G := by
  -- the first step, for the preimage `L` of a `π`-subgroup
  have good_preimage : ∀ L₀ : Subgroup Q, (∀ q, q.Prime → q ∣ Nat.card L₀ → q ∈ π) →
      Good π (L₀.comap f) := by
    intro L₀ h₀
    have : IsMulCommutative (f.ker.subgroupOf (L₀.comap f)) :=
      ⟨⟨fun a b => Subtype.ext (Subtype.ext (congrArg (Subtype.val : f.ker → G)
        (mul_comm' (⟨a, a.2⟩ : f.ker) ⟨b, b.2⟩)))⟩⟩
    refine layer hp (f.ker.subgroupOf (L₀.comap f)) (hM.comap_of_injective _ (subtype_injective _)) ?_
    intro q h hd
    refine h₀ q h ?_
    rwa [← relIndex, relIndex_ker, map_comap_eq_self_of_surjective hf] at hd
  refine ⟨?_, fun H K hH hK => ?_⟩
  · obtain ⟨L₀, h₀⟩ := good.1
    obtain ⟨H, hH⟩ := (good_preimage L₀ h₀.1).1
    refine ⟨H.map (L₀.comap f).subtype, ?_, ?_⟩
    · rw [card_map_of_injective (subtype_injective _)]
      exact hH.1
    · intro q h hd
      rw [index_map_subtype, index_comap_of_surjective _ hf] at hd
      exact (h.dvd_mul.mp hd).elim (hH.2 q h) (h₀.2 q h)
  · obtain ⟨g₀, hg₀⟩ := good.2 _ _ (hH.image f hf) (hK.image f hf)
    obtain ⟨g, rfl⟩ := hf g₀
    have hH₁ : IsHall π (conj g H) := hH.of_card_eq (card_conj g H)
    -- now `H₁ M = K M`, and this is the group `L`
    have eq : (conj g H).map f = K.map f := by
      rw [← hg₀, conj, conj, Subgroup.map_map, Subgroup.map_map]
      congr 1
      ext x
      simp
    let L := (K.map f).comap f
    have inL : ∀ {A : Subgroup G}, A ≤ L → IsHall π A → IsHall π (A.subgroupOf L) := by
      intro A hA h
      refine ⟨?_, fun q hq hd => h.2 q hq (hd.trans (relIndex_dvd_index_of_le hA))⟩
      rw [Nat.card_congr (subgroupOfEquivOfLe hA).toEquiv]
      exact h.1
    have h1 : conj g H ≤ L := (conj g H).le_comap_map f |>.trans (comap_mono eq.le)
    have h2 : K ≤ L := K.le_comap_map f
    obtain ⟨l, hl⟩ := (good_preimage _ (hK.image f hf).1).2 _ _ (inL h1 hH₁) (inL h2 hK)
    refine ⟨l * g, ?_⟩
    rw [← conj_conj]
    have := congrArg (Subgroup.map L.subtype) hl
    rw [subgroupOf_map_subtype, inf_eq_left.mpr h2] at this
    refine Eq.trans ?_ this
    have h3 : conj g H = ((conj g H).subgroupOf L).map L.subtype := by
      rw [subgroupOf_map_subtype, inf_eq_left.mpr h1]
    refine (congrArg (conj (l : G)) h3).trans ?_
    rw [conj, conj, Subgroup.map_map, Subgroup.map_map]
    rfl

/-- A chief factor `N / N'` of a finite solvable group, as a subgroup of `G / N'`, is an abelian
`p`-group (`grp.solvable.chief-factors-elementary-abelian`). -/
lemma chief_layer [Finite G] [Group.IsSolvable G] {N N' : Subgroup G} [N.Normal] [N'.Normal]
    (lt : N' < N) (chief : ∀ K : Subgroup G, K.Normal → N' ≤ K → K ≤ N → K = N' ∨ K = N) :
    IsMulCommutative (N.map (QuotientGroup.mk' N')) ∧
      ∃ p, p.Prime ∧ IsPGroup p (N.map (QuotientGroup.mk' N')) := by
  have hs := QuotientGroup.mk'_surjective N'
  have hN : (N.map (QuotientGroup.mk' N')).comap (QuotientGroup.mk' N') = N := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr lt.le]
  obtain ⟨ab, p, a, hp, hc, -⟩ := Nilpotent.FittingSolvable.minimalNormalOfSolvable
    (N.map (QuotientGroup.mk' N')) (Normal.map inferInstance _ hs)
    (fun h => by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
      exact lt.not_ge h)
    (fun K hK hle => by
      have h1 : N' ≤ K.comap (QuotientGroup.mk' N') := by
        conv_lhs => rw [← QuotientGroup.ker_mk' N']
        exact ker_le_comap _ _
      rw [← map_comap_eq_self_of_surjective hs K]
      rcases chief _ (hK.comap _) h1 (hN ▸ comap_mono hle) with h | h
      · left
        rw [h, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      · right
        rw [h])
  exact ⟨ab, p, hp, IsPGroup.of_card hc⟩

/-- Hall's theorem. Step 4, the climb: `G / G` is good, and goodness passes from `G / N` to
`G / N'` for each chief factor `N / N'`, until the trivial subgroup is reached. -/
theorem climbAChiefSeries [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    (∃ H : Subgroup G, IsHall π H) ∧
      ∀ H K : Subgroup G, IsHall π H → IsHall π K →
        ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K := by
  -- go down as far as possible from `N = G`
  let S := {N : Subgroup G | ∃ _ : N.Normal, Good π (G ⧸ N)}
  have top_mem : (⊤ : Subgroup G) ∈ S := by
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    refine ⟨inferInstance, ⟨⊤, fun p hp hd => ?_, fun p hp hd => ?_⟩,
      fun H K _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
    · rw [Nat.card_unique] at hd
      exact (hp.one_lt.ne' (Nat.dvd_one.mp hd)).elim
    · rw [index_top] at hd
      exact (hp.one_lt.ne' (Nat.dvd_one.mp hd)).elim
  obtain ⟨N, ⟨hn, good⟩, hmin⟩ := WellFoundedLT.exists_minimal inferInstance S ⟨⊤, top_mem⟩
  have hbot : N = ⊥ := by
    by_contra hne
    -- the next term of a chief series below `N`
    obtain ⟨N', ⟨hn', lt⟩, hmax⟩ := WellFoundedGT.exists_maximal inferInstance
      {K : Subgroup G | K.Normal ∧ K < N} ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hne⟩
    obtain ⟨ab, p, hp, hpg⟩ := chief_layer lt fun K hK h1 h2 =>
      h2.eq_or_lt.elim Or.inr fun h => Or.inl (le_antisymm (hmax ⟨hK, h⟩ h1) h1)
    let f : G ⧸ N' →* G ⧸ N := QuotientGroup.map N' N (MonoidHom.id G) lt.le
    have hf : Function.Surjective f := by
      rintro ⟨x⟩
      exact ⟨QuotientGroup.mk x, rfl⟩
    have hk : f.ker = N.map (QuotientGroup.mk' N') := by
      ext ⟨x⟩
      refine (QuotientGroup.eq_one_iff (N := N) x).trans ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      have h1 : y⁻¹ * x ∈ N' := (QuotientGroup.eq (s := N')).mp hyx
      simpa using N.mul_mem hy (lt.le h1)
    rw [← hk] at ab hpg
    exact lt.not_ge (hmin ⟨hn', climb hp f hf hpg good⟩ lt.le)
  subst hbot
  -- the last term of the series is the trivial subgroup
  have hk : (QuotientGroup.mk' (⊥ : Subgroup G)).ker = ⊥ := QuotientGroup.ker_mk' _
  have : IsMulCommutative (QuotientGroup.mk' (⊥ : Subgroup G)).ker := by
    rw [hk]; infer_instance
  exact climb Nat.prime_two _ (QuotientGroup.mk'_surjective _) (by rw [hk]; exact IsPGroup.of_bot)
    good

end Arche.Lessons.Solvable.ClimbAChiefSeries
