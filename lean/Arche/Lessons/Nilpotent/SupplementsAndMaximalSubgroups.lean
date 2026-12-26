import Arche.Lessons.Nilpotent.SevenCharacterisations
import Arche.Lessons.Nilpotent.UpperAndLowerSeries
import Mathlib.Tactic

/-!
# Supplements of the derived subgroup, and maximal subgroups, in nilpotent groups

`G'` is `commutator G`, and `gamma G i` is the lower central series numbered from `γ_1 = G`. No group
is assumed finite. The commutator of elements is `rcomm a b = a⁻¹ b⁻¹ a b`.
-/

namespace Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups

open Subgroup CommutatorsOfSeriesTerms CommutatorSubgroupBasics UpperAndLowerSeries
open scoped Pointwise

variable {G : Type*} [Group G]

theorem gamma_two : gamma G 2 = commutator G := rfl

theorem gamma_last [Group.IsNilpotent G] : gamma G (Group.nilpotencyClass G + 1) = ⊥ :=
  lowerCentralSeries_nilpotencyClass

/-- `H N`, as a set, is the whole group exactly if the subgroup `H ⊔ N` is, for normal `N`. -/
theorem mul_eq_univ_iff (H N : Subgroup G) [N.Normal] :
    (H : Set G) * (N : Set G) = Set.univ ↔ H ⊔ N = ⊤ := by
  rw [← mul_normal, ← coe_top, SetLike.coe_set_eq]

/-! ### Proof A on supplements -/

/-- Central factors cancel from a commutator. -/
theorem rcomm_central {Q : Type*} [Group Q] {a u b v : Q} (hu : ∀ y, Commute u y)
    (hv : ∀ y, Commute v y) : rcomm (a * u) (b * v) = rcomm a b := by
  rw [comm_mul_left, (comm_eq_one_iff _ _).2 (hu _), mul_one, comm_mul_right,
    (comm_eq_one_iff _ _).2 (hv a).symm, one_mul]
  have cancel {x w : Q} (hw : ∀ y, Commute w y) : cj x w = x := by
    rw [cj, (hw _).inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
  rw [cancel hv, cancel hu]

/-- The induction step: if `G = H γ_i` and `G = H G'`, then `G = H γ_{i+1}`. -/
theorem supplement_step {H : Subgroup G} (hH : H ⊔ commutator G = ⊤) {i : ℕ} (hi : 1 ≤ i)
    (h : H ⊔ gamma G i = ⊤) : H ⊔ gamma G (i + 1) = ⊤ := by
  let q := QuotientGroup.mk' (gamma G (i + 1))
  -- `γ_i` is central modulo `γ_{i+1}`
  have central {u : G} (hu : u ∈ gamma G i) (y : G ⧸ gamma G (i + 1)) : Commute (q u) y := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
    rw [← comm_eq_one_iff]
    refine (map_comm q u g).symm.trans ((QuotientGroup.eq_one_iff _).2 ?_)
    rw [gamma_succ hi]
    exact comm_mem hu (mem_top g)
  have derived : commutator G ≤ H ⊔ gamma G (i + 1) := by
    refine commutator_le_iff.2 fun x _ y _ => ?_
    obtain ⟨a, ha, u, hu, rfl⟩ := mem_sup_of_normal_right.1 (h ▸ mem_top x)
    obtain ⟨b, hb, v, hv, rfl⟩ := mem_sup_of_normal_right.1 (h ▸ mem_top y)
    have e : q (rcomm a b) = q (rcomm (a * u) (b * v)) := by
      rw [map_comm, map_comm, map_mul, map_mul, rcomm_central (central hu) (central hv)]
    have mem := QuotientGroup.eq.1 e
    have hab : rcomm a b ∈ H := mul_mem (mul_mem (mul_mem (inv_mem ha) (inv_mem hb)) ha) hb
    simpa using mul_mem (mem_sup_left (T := gamma G (i + 1)) hab) (mem_sup_right (S := H) mem)
  exact top_le_iff.1 (hH.ge.trans (sup_le le_sup_left derived))

/-- Certifies `grp.nilpotent.no-proper-supplement-of-derived.proof-lower-series-inside-h-gamma`. -/
theorem lower_series_inside_h_gamma (G : Type*) [Group G] [Group.IsNilpotent G] (H : Subgroup G)
    (h : (H : Set G) * (commutator G : Set G) = Set.univ) : H = ⊤ := by
  rw [mul_eq_univ_iff] at h
  have all (i : ℕ) (hi : 2 ≤ i) : H ⊔ gamma G i = ⊤ := by
    induction i, hi using Nat.le_induction with
    | base => exact h
    | succ i hi ih => exact supplement_step h (by omega) ih
  rcases Nat.eq_zero_or_pos (Group.nilpotencyClass G) with h0 | hc
  · have := Group.nilpotencyClass_zero_iff_subsingleton.1 h0
    exact Subsingleton.elim _ _
  · have := all (Group.nilpotencyClass G + 1) (by omega)
    rwa [gamma_last, sup_bot_eq] at this

/-! ### Proof B on supplements -/

/-- The last proper term of a subnormal chain from `H` to `G`. -/
theorem exists_proper_normal {H : Subgroup G} (h : H.IsSubnormal) (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧ H ≤ M := by
  obtain ⟨n, f, mono, norm, f0, fn⟩ := h.exists_chain
  have ex : ∃ j, f j = ⊤ := ⟨n, fn⟩
  classical
  obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hH ?_
    rw [← f0, ← h0, Nat.find_spec ex]
  have top : f (i + 1) = ⊤ := hi ▸ Nat.find_spec ex
  refine ⟨f i, ?_, Nat.find_min ex (by omega), f0 ▸ mono (Nat.zero_le i)⟩
  have := norm i
  rw [top] at this
  exact normal_subgroupOf_iff_le_normalizer le_top |>.1 this |> top_le_iff.1 |> normalizer_eq_top_iff.1

/-- A non-trivial nilpotent group is not its own derived subgroup: the lower series would never
leave the group. -/
theorem commutator_ne_top (Q : Type*) [Group Q] [Group.IsNilpotent Q] [Nontrivial Q] :
    commutator Q ≠ ⊤ := by
  intro h
  have all (i : ℕ) : gamma Q (i + 1) = ⊤ := by
    induction i with
    | zero => rfl
    | succ i ih => rw [gamma_succ (by omega), ih]; exact h
  exact bot_ne_top (gamma_last.symm.trans (all _))

/-- Certifies
`grp.nilpotent.no-proper-supplement-of-derived.proof-subnormal-chain-to-a-normal-subgroup`. -/
theorem subnormal_chain_to_a_normal_subgroup (G : Type*) [Group G] [Group.IsNilpotent G]
    (H : Subgroup G) (h : (H : Set G) * (commutator G : Set G) = Set.univ) : H = ⊤ := by
  rw [mul_eq_univ_iff] at h
  by_contra hH
  obtain ⟨M, hM, proper, le⟩ :=
    exists_proper_normal (SevenCharacterisations.subnormal_of_nilpotent H) hH
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 proper
  -- `(G/M)' = G' M / M`
  have image : (commutator G).map (QuotientGroup.mk' M) = commutator (G ⧸ M) := map_gamma M 2
  have full : M ⊔ commutator G = ⊤ := top_le_iff.1 (h.ge.trans (sup_le_sup_right le _))
  refine commutator_ne_top (G ⧸ M) ?_
  rw [← image, ← map_top_of_surjective _ (QuotientGroup.mk'_surjective M), ← full, Subgroup.map_sup,
    (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' M).ge, bot_sup_eq]

/-! ### Maximal subgroups -/

/-- A non-trivial group whose only subgroups are the two trivial ones is cyclic of prime order. -/
theorem prime_of_two_subgroups {Q : Type*} [Group Q] [Nontrivial Q]
    (h : ∀ K : Subgroup Q, K = ⊥ ∨ K = ⊤) : IsCyclic Q ∧ (Nat.card Q).Prime := by
  obtain ⟨x, hx⟩ := exists_ne (1 : Q)
  have gen {y : Q} (hy : y ≠ 1) : zpowers y = ⊤ := (h _).resolve_left (mt zpowers_eq_bot.1 hy)
  have card : Nat.card Q = orderOf x := by rw [← Nat.card_zpowers, gen hx, card_top]
  refine ⟨⟨x, fun y => by
    have hy : y ∈ zpowers x := by rw [gen hx]; exact mem_top y
    exact hy⟩, ?_⟩
  -- `Q` is not infinite cyclic
  have fin : orderOf x ≠ 0 := by
    intro h0
    have inf : ¬ IsOfFinOrder x := orderOf_eq_zero_iff.1 h0
    have h2 : x ^ (2 : ℤ) ≠ 1 := fun e => inf (isOfFinOrder_iff_zpow_eq_one.2 ⟨2, by norm_num, e⟩)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (gen h2 ▸ mem_top x)
    refine inf (isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * k - 1, by omega, ?_⟩)
    rw [zpow_sub, zpow_mul, hk, zpow_one, mul_inv_cancel]
  -- and its order has no proper divisor
  rw [card, Nat.prime_def]
  have ne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.1 hx
  refine ⟨by omega, fun d hd => ?_⟩
  by_contra! hne
  have hd0 : d ≠ 0 := fun e => fin (Nat.eq_zero_of_zero_dvd (e ▸ hd))
  have ord : orderOf (x ^ d) = orderOf x / d := orderOf_pow_of_dvd hd0 hd
  obtain ⟨m, hm⟩ := hd
  rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd0)] at ord
  have hxd : x ^ d ≠ 1 := fun e => by
    rw [e, orderOf_one] at ord
    rw [← ord, mul_one] at hm
    exact hne.2 hm.symm
  have := card.symm.trans (card_top.symm.trans ((congrArg (fun K : Subgroup Q => Nat.card K)
    (gen hxd)).symm.trans (Nat.card_zpowers _)))
  rw [ord, hm] at this
  have hm0 : m ≠ 0 := by rintro rfl; exact fin (by rw [hm, mul_zero])
  exact hne.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) (this.trans (one_mul m).symm))

/-- The quotient by a normal maximal subgroup is cyclic of prime order, by correspondence. -/
theorem quotient_by_maximal {M : Subgroup G} [M.Normal] (hM : IsCoatom M) :
    IsCyclic (G ⧸ M) ∧ M.index.Prime := by
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  refine prime_of_two_subgroups fun K => ?_
  have onto := QuotientGroup.mk'_surjective M
  have le : M ≤ K.comap (QuotientGroup.mk' M) :=
    (QuotientGroup.ker_mk' M).ge.trans (MonoidHom.ker_le_comap _ _)
  rcases hM.le_iff.1 le with h | h
  · right
    rw [← map_comap_eq_self_of_surjective onto K, h, map_top_of_surjective _ onto]
  · left
    rw [← map_comap_eq_self_of_surjective onto K, h, QuotientGroup.map_mk'_self]

/-- Certifies `grp.nilpotent.maximal-subgroups-normal.proof-normaliser-of-a-maximal-subgroup`.
The index is that of possibly infinite groups, `0` if infinite, so `M.index.Prime` says that it is
finite and prime. -/
theorem normaliser_of_a_maximal_subgroup (G : Type*) [Group G] [Group.IsNilpotent G]
    (M : Subgroup G) (hM : IsCoatom M) : M.Normal ∧ M.index.Prime ∧ commutator G ≤ M := by
  -- the normaliser condition
  have lt := Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.2 hM.1)
  have normal : M.Normal := normalizer_eq_top_iff.1 (hM.2 _ lt)
  obtain ⟨cyclic, prime⟩ := quotient_by_maximal hM
  refine ⟨normal, prime, ?_⟩
  -- the cyclic quotient is abelian
  refine (le_normal_iff ⊤ ⊤ M).2 fun x _ y _ => ?_
  exact IsCyclic.isMulCommutative.is_comm.comm x y

/-- Certifies `grp.nilpotent.maximal-subgroups-normal.proof-supplement-the-derived-subgroup`. -/
theorem supplement_the_derived_subgroup (G : Type*) [Group G] [Group.IsNilpotent G]
    (M : Subgroup G) (hM : IsCoatom M) : M.Normal ∧ M.index.Prime ∧ commutator G ≤ M := by
  -- `M G'` is not `G`, so it is `M`
  have le : commutator G ≤ M := by
    rcases hM.le_iff.1 (le_sup_left : M ≤ M ⊔ commutator G) with h | h
    · exact absurd (lower_series_inside_h_gamma G M ((mul_eq_univ_iff _ _).2 h)) hM.1
    · exact h ▸ le_sup_right
  -- `M` is the preimage of a subgroup of the abelian group `G/G'`
  have normal : M.Normal := by
    have : ((M.map (QuotientGroup.mk' (commutator G)))).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have c : Commute g n := (le_normal_iff ⊤ ⊤ (commutator G)).1 le_rfl g
        (by rw [map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]; exact mem_top g) n
        (by rw [map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]; exact mem_top n)
      rwa [c.eq, mul_inv_cancel_right]
    have e : M = (M.map (QuotientGroup.mk' (commutator G))).comap
        (QuotientGroup.mk' (commutator G)) := by
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left le]
    rw [e]
    exact this.comap _
  exact ⟨normal, (quotient_by_maximal hM).2, le⟩

end Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups
