import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# Finite index: several subgroups, and powers that land in a subgroup

Two proofs about the intersection of finitely many subgroups of finite index, and two proofs that a
power of each element lies in a subgroup of finite index. A nonzero `Subgroup.index` says that the
index is finite. The group may be infinite and no subgroup is assumed normal.
-/

namespace Arche.Lessons.GroupProofs.Cosets.IntersectionsAndPowers

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- `grp.cosets.poincare-several-subgroups.proof-induct-on-the-number`: induction on the number of
subgroups, with the inequality for two subgroups at each step. -/
theorem index_iInf_le_prod (r : ℕ) (hr : 1 ≤ r) (H : Fin r → Subgroup G)
    (fin : ∀ i, (H i).index ≠ 0) :
    (⨅ i, H i).index ≠ 0 ∧ (⨅ i, H i).index ≤ ∏ i, (H i).index := by
  induction r, hr using Nat.le_induction with
  | base =>
    have e : ⨅ i, H i = H 0 := by
      ext x; simp
    rw [e, Fin.prod_univ_one]
    exact ⟨fin 0, le_rfl⟩
  | succ r _ ih =>
    have split : ⨅ i, H i = (⨅ i : Fin r, H i.castSucc) ⊓ H (Fin.last r) := by
      ext x; simp [mem_iInf, mem_inf, Fin.forall_fin_succ']
    obtain ⟨finite, bound⟩ := ih (fun i => H i.castSucc) fun i => fin _
    rw [split, Fin.prod_univ_castSucc]
    exact ⟨index_inf_ne_zero finite (fin _),
      index_inf_le.trans (Nat.mul_le_mul_right _ bound)⟩

/-- `grp.cosets.poincare-several-subgroups.proof-inject-into-tuples`: `gD = g'D` exactly when
`gHᵢ = g'Hᵢ` for all `i`, so the map to tuples is well defined and injective; then counting. -/
theorem cosets_of_intersection (r : ℕ) (H : Fin r → Subgroup G) (fin : ∀ i, (H i).index ≠ 0) :
    ∃ φ : G ⧸ (⨅ i, H i) → ∀ i, G ⧸ H i,
      (∀ (g : G) (i : Fin r), φ (g : G ⧸ (⨅ i, H i)) i = (g : G ⧸ H i)) ∧
      Function.Injective φ ∧
      (⨅ i, H i).index ≠ 0 ∧
      (⨅ i, H i).index ≤ ∏ i, (H i).index ∧
      ((⨅ i, H i).index = ∏ i, (H i).index ↔ Function.Surjective φ) ∧
      (Function.Surjective φ ↔
        ∀ a : Fin r → G, ∃ x : G, ∀ i, x ∈ a i • (H i : Set G)) := by
  have key : ∀ g g' : G, (g : G ⧸ (⨅ i, H i)) = g' ↔ ∀ i, (g : G ⧸ H i) = g' := fun g g' => by
    simp only [QuotientGroup.eq, mem_iInf]
  let φ : G ⧸ (⨅ i, H i) → ∀ i, G ⧸ H i := fun q =>
    Quotient.liftOn' q (fun g i => (g : G ⧸ H i)) fun g g' h =>
      funext ((key g g').mp (Quotient.sound' h))
  have rule : ∀ (g : G) (i : Fin r), φ (g : G ⧸ (⨅ i, H i)) i = (g : G ⧸ H i) := fun _ _ => rfl
  have inj : Function.Injective φ := by
    intro p q
    induction p using QuotientGroup.induction_on with | H g =>
    induction q using QuotientGroup.induction_on with | H g' =>
    exact fun e => (key g g').mpr fun i => congrFun e i
  have finite : ∀ i, Finite (G ⧸ H i) := fun i => index_ne_zero_iff_finite.mp (fin i)
  have count : Nat.card (∀ i, G ⧸ H i) = ∏ i, (H i).index := Nat.card_pi
  have : Finite (G ⧸ (⨅ i, H i)) := Finite.of_injective φ inj
  refine ⟨φ, rule, inj, index_ne_zero_iff_finite.mpr this, ?_, ?_, ?_⟩
  · rw [← count]
    exact Nat.card_le_card_of_injective φ inj
  · rw [← count]
    exact ⟨fun e => ((Nat.bijective_iff_injective_and_card φ).mpr ⟨inj, e⟩).2,
      fun s => Nat.card_congr (Equiv.ofBijective φ ⟨inj, s⟩)⟩
  · have mem : ∀ (a x : G) (i : Fin r), x ∈ a • (H i : Set G) ↔ (x : G ⧸ H i) = a := by
      intro a x i
      rw [mem_leftCoset_iff, eq_comm, QuotientGroup.eq]
      rfl
    constructor
    · intro s a
      obtain ⟨q, hq⟩ := s fun i => (a i : G ⧸ H i)
      induction q using QuotientGroup.induction_on with | H x =>
      exact ⟨x, fun i => (mem _ _ _).mpr (congrFun hq i)⟩
    · intro h c
      choose a ha using fun i => QuotientGroup.mk_surjective (c i)
      obtain ⟨x, hx⟩ := h a
      exact ⟨x, funext fun i => ((mem _ _ _).mp (hx i)).trans (ha i)⟩

/-! ### Powers of an element -/

/-- The number of distinct cosets among `H, gH, g²H, …`. -/
noncomputable def cosetCount (H : Subgroup G) (g : G) : ℕ :=
  (Set.range fun k : ℕ => ((g ^ k : G) : G ⧸ H)).ncard

/-- The claim of `grp.cosets.power-lands-in-finite-index`, with the remark that `g ^ n` itself need
not lie in `H`, for all groups in one universe. -/
def PowerLandsClaim.{u} : Prop :=
  (∀ (G : Type u) [Group G] (H : Subgroup G) (g : G), H.index ≠ 0 →
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ H.index ∧ g ^ k ∈ H) ∧
    g ^ H.index.factorial ∈ H ∧
    {k : ℤ | g ^ k ∈ H} = {k : ℤ | ∃ m : ℤ, k = cosetCount H g * m} ∧
    1 ≤ cosetCount H g ∧ cosetCount H g ≤ H.index) ∧
  ∃ (H : Subgroup (Equiv.Perm (Fin 3))) (g : Equiv.Perm (Fin 3)), H.index ≠ 0 ∧ g ^ H.index ∉ H

/-- In `S₃`, the stabiliser of a point has index `3` and does not contain the cube of every
transposition. -/
theorem index_power_may_miss :
    ∃ (H : Subgroup (Equiv.Perm (Fin 3))) (g : Equiv.Perm (Fin 3)),
      H.index ≠ 0 ∧ g ^ H.index ∉ H := by
  have three : (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).index = 3 := by
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3), Equiv.swap 0 2, ?_, ?_⟩
  · rw [three]; decide
  · rw [three, MulAction.mem_stabilizer_iff]; decide

/-- If `gᵃH = gᵇH` exactly when `a ≡ b` modulo `d`, then `H, gH, …, gᵈ⁻¹H` are all the cosets of
powers of `g`, without repetition. -/
theorem cosetCount_eq {H : Subgroup G} {g : G} {d : ℕ} (pos : 0 < d)
    (h : ∀ a b : ℕ, ((g ^ a : G) : G ⧸ H) = (g ^ b : G) ↔ a ≡ b [MOD d]) : cosetCount H g = d := by
  have e : (Set.range fun k : ℕ => ((g ^ k : G) : G ⧸ H)) =
      (fun k : ℕ => ((g ^ k : G) : G ⧸ H)) '' (Finset.range d : Set ℕ) := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % d, by simpa using Nat.mod_lt k pos, (h _ _).mpr (Nat.mod_modEq k d)⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
  rw [cosetCount, e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro a ha b hb hab
  exact ((h a b).mp hab).eq_of_lt_of_lt (by simpa using ha) (by simpa using hb)

theorem cosetCount_le {H : Subgroup G} (g : G) (fin : H.index ≠ 0) :
    cosetCount H g ≤ H.index := by
  have : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp fin
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (Set.ncard_univ _).le

/-- The integers `k` with `gᵏ ∈ H`, a subgroup of `ℤ`. -/
def exponents (H : Subgroup G) (g : G) : AddSubgroup ℤ :=
  AddSubgroup.ofSub {k | g ^ k ∈ H} ⟨0, by simp [one_mem]⟩ fun a ha b hb => by
    change g ^ (a + -b) ∈ H
    rw [zpow_add, zpow_neg]
    exact H.mul_mem ha (H.inv_mem hb)

/-- `grp.cosets.power-lands-in-finite-index.proof-exponents-form-a-subgroup-of-z`: the good exponents
form a subgroup `E` of `ℤ`; it is not zero, since otherwise there would be infinitely many cosets; it
is `dℤ` for its least positive element `d`; and `d` counts the cosets `gᵏH`. -/
theorem power_lands_by_exponents.{u} : PowerLandsClaim.{u} := by
  refine ⟨fun G _ H g fin => ?_, index_power_may_miss⟩
  have memE : ∀ k : ℤ, k ∈ exponents H g ↔ g ^ k ∈ H := fun _ => Iff.rfl
  have star : ∀ a b : ℤ, ((g ^ a : G) : G ⧸ H) = (g ^ b : G) ↔ b - a ∈ exponents H g := by
    intro a b
    rw [QuotientGroup.eq, memE, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
  have : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp fin
  have nonzero : ∃ k ∈ exponents H g, k ≠ 0 := by
    by_contra none
    push Not at none
    refine not_injective_infinite_finite (fun a : ℤ => ((g ^ a : G) : G ⧸ H)) fun a b hab => ?_
    have := none _ ((star a b).mp hab)
    omega
  have positive : ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ exponents H g := by
    obtain ⟨k, hk, ne⟩ := nonzero
    refine ⟨k.natAbs, Int.natAbs_pos.mpr ne, ?_⟩
    rcases Int.natAbs_eq k with e | e
    · rwa [← e]
    · rw [← neg_mem_iff, ← e]; exact hk
  classical
  obtain ⟨d, ⟨pos, hd⟩, least⟩ :
      ∃ d : ℕ, (0 < d ∧ (d : ℤ) ∈ exponents H g) ∧
        ∀ m : ℕ, 0 < m → (m : ℤ) ∈ exponents H g → d ≤ m :=
    ⟨Nat.find positive, Nat.find_spec positive, fun m h h' => Nat.find_min' positive ⟨h, h'⟩⟩
  have multiples : ∀ k : ℤ, k ∈ exponents H g ↔ (d : ℤ) ∣ k := by
    intro k
    constructor
    · intro hk
      have lower := Int.emod_nonneg k (by omega : (d : ℤ) ≠ 0)
      have upper := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < d)
      have rem : k % d ∈ exponents H g := by
        rw [Int.emod_def, mul_comm, ← smul_eq_mul]
        exact sub_mem hk (zsmul_mem hd _)
      rw [← Int.toNat_of_nonneg lower] at rem
      by_contra ndvd
      have ne : k % d ≠ 0 := fun h => ndvd (Int.dvd_of_emod_eq_zero h)
      have := least _ (by omega) rem
      omega
    · rintro ⟨q, rfl⟩
      rw [mul_comm, ← smul_eq_mul]
      exact zsmul_mem hd q
  have count : cosetCount H g = d := by
    refine cosetCount_eq pos fun a b => ?_
    rw [← zpow_natCast, ← zpow_natCast, star, multiples, Nat.modEq_iff_dvd]
  have bound : d ≤ H.index := count ▸ cosetCount_le g fin
  rw [count]
  refine ⟨⟨d, pos, bound, ?_⟩, ?_, ?_, pos, bound⟩
  · simpa using (memE d).mp hd
  · have : ((H.index.factorial : ℕ) : ℤ) ∈ exponents H g :=
      (multiples _).mpr (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial pos bound))
    simpa using (memE _).mp this
  · ext k
    exact (memE k).symm.trans (multiples k)

/-- `grp.cosets.power-lands-in-finite-index.proof-pigeonhole-on-cosets`: two of the `n + 1` cosets
`H, gH, …, gⁿH` agree, which gives `k ≤ n` with `gᵏ ∈ H`, and `k` divides `n!`. The prose stops there;
the last claim is completed here by dividing natural exponents by the least good one. -/
theorem power_lands_by_pigeonhole.{u} : PowerLandsClaim.{u} := by
  refine ⟨fun G _ H g fin => ?_, index_power_may_miss⟩
  have : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp fin
  have back : ∀ i j : ℕ, i ≤ j →
      (((g ^ i : G) : G ⧸ H) = (g ^ j : G) ↔ g ^ (j - i) ∈ H) := by
    intro i j hij
    rw [QuotientGroup.eq, ← Nat.add_sub_cancel' hij, pow_add, inv_mul_cancel_left,
      Nat.add_sub_cancel_left]
  have first : ∃ k : ℕ, 1 ≤ k ∧ k ≤ H.index ∧ g ^ k ∈ H := by
    have := Fintype.ofFinite (G ⧸ H)
    obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (H.index + 1) => ((g ^ (i : ℕ) : G) : G ⧸ H))
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact Nat.lt_succ_self _)
    have ne' : (i : ℕ) ≠ j := fun h => ne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne ne' with lt | lt
    · exact ⟨j - i, by omega, by omega, (back i j lt.le).mp e⟩
    · exact ⟨i - j, by omega, by omega, (back j i lt.le).mp e.symm⟩
  have second : g ^ H.index.factorial ∈ H := by
    obtain ⟨k, one, le, mem⟩ := first
    rw [← Nat.mul_div_cancel' (Nat.dvd_factorial one le), pow_mul]
    exact H.pow_mem mem _
  refine ⟨first, second, ?_⟩
  classical
  have good : ∃ k : ℕ, 1 ≤ k ∧ g ^ k ∈ H := first.imp fun k h => ⟨h.1, h.2.2⟩
  obtain ⟨pos, mem⟩ := Nat.find_spec good
  have least : ∀ m < Nat.find good, g ^ m ∈ H → m = 0 := fun m lt hm => by
    by_contra ne
    exact Nat.find_min good lt ⟨Nat.one_le_iff_ne_zero.mpr ne, hm⟩
  generalize Nat.find good = d at pos mem least
  have natural : ∀ m : ℕ, g ^ m ∈ H ↔ d ∣ m := by
    intro m
    have whole : (g ^ d) ^ (m / d) ∈ H := H.pow_mem mem _
    have split : g ^ m = (g ^ d) ^ (m / d) * g ^ (m % d) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [split, H.mul_mem_cancel_left whole, Nat.dvd_iff_mod_eq_zero]
    exact ⟨least _ (Nat.mod_lt m pos), fun h => by rw [h, pow_zero]; exact H.one_mem⟩
  have count : cosetCount H g = d := by
    refine cosetCount_eq pos fun a b => ?_
    rcases le_total a b with le | le
    · rw [back a b le, natural, Nat.modEq_iff_dvd' le]
    · rw [eq_comm, back b a le, natural, Nat.ModEq.comm, Nat.modEq_iff_dvd' le]
  rw [count]
  refine ⟨?_, pos, count ▸ cosetCount_le g fin⟩
  ext k
  change g ^ k ∈ H ↔ (d : ℤ) ∣ k
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, natural, Int.natCast_dvd_natCast]
  · rw [zpow_neg, inv_mem_iff, zpow_natCast, natural, dvd_neg, Int.natCast_dvd_natCast]

end Arche.Lessons.GroupProofs.Cosets.IntersectionsAndPowers
