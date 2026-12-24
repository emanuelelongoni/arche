import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

namespace Arche.Lessons.LieRings.MaximalClass

open Subgroup

variable {G : Type*} [Group G]

/-- The lower central series `γ_1 = G`, `γ_{i+1} = [G, γ_i]`; Mathlib numbers it from `0`. -/
abbrev γ (G : Type*) [Group G] (i : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries (i - 1)

theorem γ_two : γ G 2 = commutator G := top_lowerCentralSeries_one

theorem γ_anti {i j : ℕ} (h : i ≤ j) : γ G j ≤ γ G i := lowerCentralSeries_antitone _ (by omega)

variable [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- A nontrivial factor has at least the order `p`. -/
theorem dvd_relIndex (hG : IsPGroup p G) {K H : Subgroup G} (h : K < H) : p ∣ K.relIndex H := by
  obtain ⟨n, hn⟩ := (hG.to_subgroup H).index (K.subgroupOf H)
  rw [relIndex, hn]
  refine dvd_pow_self p ?_
  rintro rfl
  rw [pow_zero, index_eq_one, subgroupOf_eq_top] at hn
  exact absurd hn (not_le_of_gt h)

omit [Finite G] in
/-- The terms of the lower central series descend strictly up to the class. -/
theorem γ_lt (hn : Group.IsNilpotent G) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ Group.nilpotencyClass G) :
    γ G (i + 1) < γ G i := by
  refine lt_of_le_of_ne (γ_anti (Nat.le_succ i)) fun e => ?_
  have st (k : ℕ) : γ G (i + k) = γ G i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e1 : γ G (i + (k + 1)) = ⁅γ G (i + k), (⊤ : Subgroup G)⁆ := by
        rw [γ, show i + (k + 1) - 1 = (i + k - 1) + 1 by omega]; rfl
      have e2 : γ G (i + 1) = ⁅γ G i, (⊤ : Subgroup G)⁆ := by
        rw [γ, show i + 1 - 1 = (i - 1) + 1 by omega]; rfl
      rw [e1, ih, ← e2, e]
  have := st (Group.nilpotencyClass G + 1 - i)
  rw [γ, show i + (Group.nilpotencyClass G + 1 - i) - 1 = Group.nilpotencyClass G by omega,
    lowerCentralSeries_nilpotencyClass] at this
  have := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 this.symm
  omega

theorem pow_dvd_γ (hG : IsPGroup p G) (hn : Group.IsNilpotent G) {i : ℕ} (h1 : 1 ≤ i) (k : ℕ)
    (hk : i + k ≤ Group.nilpotencyClass G + 1) : p ^ k ∣ (γ G (i + k)).relIndex (γ G i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, ← relIndex_mul_relIndex _ _ _ (γ_anti (Nat.le_succ (i + k))) (γ_anti (Nat.le_add_right i k)),
      pow_succ']
    exact mul_dvd_mul (dvd_relIndex hG (γ_lt hn (by omega) (by omega))) (ih (by omega))

omit [Finite G] in
/-- In a nilpotent group the commutator subgroup lies in every maximal subgroup. -/
theorem commutator_le_frattini (hn : Group.IsNilpotent G) : commutator G ≤ frattini G := by
  suffices H : ∀ M : Subgroup G, IsCoatom M → commutator G ≤ M from
    le_iInf₂ fun M hM => H M hM
  intro M hM
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hi := (isCoatom_iff_index_prime M).1 hM
  have : Fact M.index.Prime := ⟨hi⟩
  have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (p := M.index) rfl
  have : IsMulCommutative (G ⧸ M) := IsCyclic.isMulCommutative
  exact Normal.quotient_commutative_iff_commutator_le.1 this

/-- A nilpotent group with a cyclic largest abelian quotient is abelian. -/
theorem abelian_of_cyclic (hn : Group.IsNilpotent G) (h : IsCyclic (G ⧸ commutator G)) :
    Group.nilpotencyClass G ≤ 1 := by
  obtain ⟨g, hg⟩ := h.exists_generator
  induction g using QuotientGroup.induction_on with | H g =>
  have : zpowers g ⊔ frattini G = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨k, hk⟩ := hg x
    have : (g ^ k)⁻¹ * x ∈ commutator G := QuotientGroup.eq.1 hk
    rw [← mul_inv_cancel_left (g ^ k) x]
    exact mul_mem (mem_sup_left ⟨k, rfl⟩) (mem_sup_right (commutator_le_frattini hn this))
  have := frattini_nongenerating this
  have : IsCyclic G := ⟨g, fun x => by change x ∈ zpowers g; rw [this]; trivial⟩
  have : IsMulCommutative G := IsCyclic.isMulCommutative
  refine lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 ?_
  exact lowerCentralSeries_one_eq_bot_iff.2 this

/-- `G/γ_2` has at least the order `p²` if `G` is not abelian. -/
theorem sq_dvd_index (hG : IsPGroup p G) (hn : Group.IsNilpotent G)
    (hc : 2 ≤ Group.nilpotencyClass G) : p ^ 2 ∣ (γ G 2).index := by
  obtain ⟨n, h⟩ := hG.index (γ G 2)
  rw [h]
  refine pow_dvd_pow p ?_
  by_contra hlt
  have : IsCyclic (G ⧸ commutator G) := isCyclic_of_card_dvd_prime (p := p) (by
    change (commutator G).index ∣ p
    rw [← γ_two, h]; exact (pow_dvd_pow p (by omega : n ≤ 1)).trans (by rw [pow_one]))
  have := abelian_of_cyclic hn this
  omega

/-- Step 1. The class of a group of order `p^m` with `m ≥ 2` is at most `m - 1`. -/
theorem class_le {m : ℕ} (hm : 2 ≤ m) (hG : Nat.card G = p ^ m) : Group.nilpotencyClass G ≤ m - 1 := by
  have pG : IsPGroup p G := IsPGroup.of_card hG
  have hn := pG.isNilpotent
  rcases Nat.lt_or_ge (Group.nilpotencyClass G) 2 with h | hc
  · omega
  have h1 := pow_dvd_γ pG hn (i := 2) (by omega) (Group.nilpotencyClass G - 1) (by omega)
  have h2 := mul_dvd_mul h1 (sq_dvd_index pG hn hc)
  rw [relIndex_mul_index (γ_anti (by omega)), ← pow_add,
    show 2 + (Group.nilpotencyClass G - 1) = Group.nilpotencyClass G + 1 by omega,
    γ, Nat.add_sub_cancel, lowerCentralSeries_nilpotencyClass, index_bot, hG,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h2
  omega

section
variable {n : ℕ} (h3 : 3 ≤ n) (hG : Nat.card G = p ^ n) (hc : Group.nilpotencyClass G = n - 1)
include h3 hG hc

/-- Step 1, part (a). If the class is `n - 1`, there is equality everywhere. -/
theorem index_γ {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ n) : (γ G i).index = p ^ i := by
  have pG : IsPGroup p G := IsPGroup.of_card hG
  have hn := pG.isNilpotent
  have d1 := pow_dvd_γ pG hn (i := 2) (by omega) (i - 2) (by omega)
  have d1 := mul_dvd_mul d1 (sq_dvd_index pG hn (by omega))
  rw [relIndex_mul_index (γ_anti (by omega)), ← pow_add, show 2 + (i - 2) = i by omega,
    show i - 2 + 2 = i by omega] at d1
  have d2 := pow_dvd_γ pG hn (i := i) (by omega) (n - i) (by omega)
  have e := relIndex_mul_index (γ_anti (G := G) (show i ≤ i + (n - i) by omega))
  have bot : γ G (i + (n - i)) = ⊥ := by
    rw [γ, show i + (n - i) - 1 = Group.nilpotencyClass G by omega, lowerCentralSeries_nilpotencyClass]
  rw [bot, index_bot, hG] at e
  rw [bot] at d2
  obtain ⟨a, ha⟩ := pG.index (γ G i)
  obtain ⟨b, hb⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ e)
  rw [ha, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at d1
  rw [hb.2, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at d2
  rw [ha, hb.2, ← pow_add] at e
  have := Nat.pow_right_injective hp.out.two_le e
  rw [ha, show a = i by omega]

theorem not_cyclic : ¬ IsCyclic (G ⧸ commutator G) := fun h => by
  have := abelian_of_cyclic (IsPGroup.of_card hG).isNilpotent h
  omega

/-- Step 2. `G/γ_2` is elementary abelian: it has the order `p²` and is not cyclic. -/
theorem pow_mem (x : G) : x ^ p ∈ γ G 2 := by
  have hcard : Nat.card (G ⧸ commutator G) = p ^ 2 := by
    rw [← γ_two]; exact index_γ h3 hG hc le_rfl (by omega)
  have hd := orderOf_dvd_natCard (x : G ⧸ commutator G)
  rw [hcard] at hd
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).1 hd
  have : k ≠ 2 := by
    rintro rfl
    exact not_cyclic h3 hG hc (isCyclic_of_orderOf_eq_card (x : G ⧸ commutator G) (by rw [e, hcard]))
  have : (x : G ⧸ commutator G) ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (e ▸ (pow_dvd_pow p (by omega : k ≤ 1)).trans (by rw [pow_one]))
  rw [γ_two, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact this

/-- For `x ∉ γ_2` and `y ∉ ⟨x⟩γ_2` the group `⟨y⟩γ_2` has index `p` and does not contain `x`. -/
theorem index_sup {y : G} (hy : y ∉ γ G 2) : (zpowers y ⊔ γ G 2).index = p := by
  have pG : IsPGroup p G := IsPGroup.of_card hG
  have h2 := index_γ h3 hG hc le_rfl (by omega : 2 ≤ n)
  have lt : γ G 2 < zpowers y ⊔ γ G 2 := lt_of_le_of_ne le_sup_right fun e =>
    hy (by rw [e]; exact mem_sup_left (mem_zpowers y))
  have d := dvd_relIndex pG lt
  have e := relIndex_mul_index lt.le
  have ne : (zpowers y ⊔ γ G 2).index ≠ 1 := fun h => by
    rw [index_eq_one] at h
    refine not_cyclic h3 hG hc ⟨(y : G ⧸ commutator G), fun x => ?_⟩
    induction x using QuotientGroup.induction_on with | H x =>
    have : x ∈ zpowers y ⊔ γ G 2 := by rw [h]; trivial
    obtain ⟨_, ⟨k, rfl⟩, c, hc, rfl⟩ := mem_sup_of_normal_right.1 this
    refine ⟨k, QuotientGroup.eq.2 ?_⟩
    rw [γ_two] at hc
    simpa using hc
  obtain ⟨a, ha⟩ := pG.index (zpowers y ⊔ γ G 2)
  obtain ⟨m, hm⟩ := d
  rw [h2, ha, hm] at e
  have a0 : a ≠ 0 := by rintro rfl; exact ne (by rw [ha, pow_zero])
  have : p ^ a * m = p := Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [← sq, ← e]; ring)
  have : p ^ a ∣ p ^ 1 := by rw [pow_one]; exact Dvd.intro _ this
  rw [Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at this
  rw [ha, show a = 1 by omega, pow_one]

omit hc h3 hp in
/-- Subgroups of index `p` are the maximal subgroups. -/
theorem coatom_iff [Fact p.Prime] {M : Subgroup G} : IsCoatom M ↔ M.index = p :=
  have := (IsPGroup.of_card hG).isNilpotent
  (IsPGroup.of_card hG).isCoatom_iff_index_eq_prime

/-- An element outside `⟨x⟩γ_2`. -/
theorem exists_not_mem {x : G} (hx : x ∉ γ G 2) :
    ∃ y, y ∉ zpowers x ⊔ γ G 2 ∧ x ∉ zpowers y ⊔ γ G 2 := by
  have hx' := index_sup h3 hG hc hx
  obtain ⟨y, hy⟩ : ∃ y, y ∉ zpowers x ⊔ γ G 2 := by
    by_contra h; push Not at h
    have : zpowers x ⊔ γ G 2 = ⊤ := top_unique fun y _ => h y
    rw [this, index_top] at hx'
    exact hp.out.one_lt.ne hx'
  refine ⟨y, hy, fun h => hy ?_⟩
  have l : zpowers x ⊔ γ G 2 ≤ zpowers y ⊔ γ G 2 := sup_le (zpowers_le.2 h) le_sup_right
  have hy' := index_sup h3 hG hc fun h => hy (mem_sup_right h)
  have e : zpowers x ⊔ γ G 2 = zpowers y ⊔ γ G 2 :=
    ((coatom_iff hG).2 hx').le_iff_eq ((coatom_iff hG).2 hy').1 |>.1 l |>.symm
  rw [e]; exact mem_sup_left (mem_zpowers y)

/-- Step 2. `γ_2 = Φ(G)`. -/
theorem γ_eq_frattini : γ G 2 = frattini G := by
  refine le_antisymm ?_ fun x hx => ?_
  · rw [γ_two]; exact commutator_le_frattini (IsPGroup.of_card hG).isNilpotent
  · by_contra h
    obtain ⟨y, hy, hxy⟩ := exists_not_mem h3 hG hc h
    have hy' := index_sup h3 hG hc fun h => hy (mem_sup_right h)
    exact hxy (frattini_le_coatom ((coatom_iff hG).2 hy') hx)

/-- Step 2. Two elements generate `G`, but one element does not. -/
theorem generators : (∃ x y : G, closure {x, y} = ⊤) ∧ ¬ ∃ x : G, closure {x} = ⊤ := by
  constructor
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ γ G 2 := by
      by_contra h; push Not at h
      have h2 := index_γ h3 hG hc le_rfl (by omega : 2 ≤ n)
      have : γ G 2 = ⊤ := top_unique fun y _ => h y
      rw [this, index_top] at h2
      exact (Nat.one_lt_pow two_ne_zero hp.out.one_lt).ne h2
    obtain ⟨y, hy, -⟩ := exists_not_mem h3 hG hc hx
    refine ⟨x, y, frattini_nongenerating ?_⟩
    rw [← γ_eq_frattini h3 hG hc]
    refine ((coatom_iff hG).2 (index_sup h3 hG hc hx)).2 _ (lt_of_le_of_ne ?_ fun e => hy ?_)
    · exact sup_le_sup_right (zpowers_le.2 (subset_closure (by simp))) _
    · rw [e]; exact mem_sup_left (subset_closure (by simp))
  · rintro ⟨x, hx⟩
    refine not_cyclic h3 hG hc ⟨(x : G ⧸ commutator G), fun y => ?_⟩
    induction y using QuotientGroup.induction_on with | H y =>
    have : y ∈ closure {x} := by rw [hx]; trivial
    obtain ⟨k, rfl⟩ := mem_closure_singleton.1 this
    exact ⟨k, rfl⟩

/-- Step 3. `γ_k` is the only normal subgroup of index `p^k` for `2 ≤ k ≤ n`. -/
theorem normal_eq {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) {N : Subgroup G} (hN : N.Normal)
    (hi : N.index = p ^ k) : N = γ G k := by
  -- `G/N` has a class of at most `k - 1`, so the image of `γ_k` is trivial
  have hq : Nat.card (G ⧸ N) = p ^ k := hi
  have hnq := (IsPGroup.of_card hq).isNilpotent
  have cl := class_le h2 hq
  have := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 cl
  have l : γ G k ≤ N := by
    have m := map_lowerCentralSeries (H := (⊤ : Subgroup G)) (QuotientGroup.mk' N) (k - 1)
    rw [map_top_of_surjective _ (QuotientGroup.mk'_surjective N), this, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at m
    exact m
  refine (eq_of_le_of_card_ge l ?_).symm
  have e1 := N.card_mul_index
  have e2 := (γ G k).card_mul_index
  rw [hi] at e1; rw [index_γ h3 hG hc h2 hk, ← e1] at e2
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) e2).ge

/-- Step 3. There are `p + 1` normal subgroups of index `p`: they correspond to the subgroups of order
`p` in `G/γ_2`. Each element outside `γ_2` lies in exactly one of them. -/
theorem count : Nat.card {N : Subgroup G // N.Normal ∧ N.index = p} = p + 1 := by
  classical
  have pG : IsPGroup p G := IsPGroup.of_card hG
  have hn := pG.isNilpotent
  let T := {N : Subgroup G // N.Normal ∧ N.index = p}
  have le (N : T) : γ G 2 ≤ N.1 := by
    rw [γ_eq_frattini h3 hG hc]; exact frattini_le_coatom ((coatom_iff hG).2 N.2.2)
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype T := Fintype.ofFinite T
  let c := Nat.card (γ G 2)
  have c0 : 0 < c := Nat.card_pos
  have hcG : c * p ^ 2 = Nat.card G := by
    rw [← index_γ h3 hG hc le_rfl (by omega : 2 ≤ n)]; exact card_mul_index _
  have hcN (N : T) : Nat.card N.1 = c * p := by
    have := N.1.card_mul_index
    rw [N.2.2, ← hcG] at this
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [this]; ring)
  -- the sets `N ∖ γ_2` divide `G ∖ γ_2`
  let f : (Σ N : T, {x : G // x ∈ N.1 ∧ x ∉ γ G 2}) → {x : G // x ∉ γ G 2} := fun a => ⟨a.2, a.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨N, x, hx, hx'⟩ ⟨M, y, hy, hy'⟩ e
      obtain rfl : x = y := congrArg Subtype.val e
      have key (N : T) (hx : x ∈ N.1) : zpowers x ⊔ γ G 2 = N.1 :=
        (((coatom_iff hG).2 (index_sup h3 hG hc hx')).le_iff_eq ((coatom_iff hG).2 N.2.2).1 |>.1
          (sup_le (zpowers_le.2 hx) (le N))).symm
      obtain rfl : N = M := Subtype.ext ((key N hx).symm.trans (key M hy))
      rfl
    · rintro ⟨x, hx⟩
      have hi := index_sup h3 hG hc hx
      have hN : (zpowers x ⊔ γ G 2).Normal :=
        Group.normalizerCondition_of_isNilpotent.normal_of_coatom _ ((coatom_iff hG).2 hi)
      exact ⟨⟨⟨_, hN, hi⟩, x, mem_sup_left (mem_zpowers x), hx⟩, rfl⟩
  have diff (H : Subgroup G) (h : γ G 2 ≤ H) :
      Nat.card {x : G // x ∈ H ∧ x ∉ γ G 2} + c = Nat.card H := by
    have e1 : Nat.card {x : G // x ∈ H ∧ x ∉ γ G 2} = ((H : Set G) \ (γ G 2 : Set G)).ncard := rfl
    have e2 : c = ((γ G 2 : Subgroup G) : Set G).ncard := rfl
    have e3 : Nat.card H = (H : Set G).ncard := rfl
    rw [e1, e2, e3]; exact Set.ncard_sdiff_add_ncard_of_subset h (Set.toFinite _)
  have hs := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_sigma] at hs
  have hN (N : T) : Nat.card {x : G // x ∈ N.1 ∧ x ∉ γ G 2} = c * (p - 1) := by
    have := diff N.1 (le N)
    rw [hcN] at this
    have hp1 := hp.out.one_lt
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hT : Nat.card {x : G // x ∉ γ G 2} + c = c * p ^ 2 := by
    have := diff ⊤ le_top
    rw [card_top, ← hcG] at this
    rw [← this]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  rw [Finset.sum_congr rfl fun N _ => hN N, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hs
  have hp1 := hp.out.one_lt
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have q0 : 0 < q := by omega
  rw [← hs, hq, Nat.add_sub_cancel] at hT
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos c0 q0) ?_
  change Nat.card T * _ = _
  rw [hq]
  nlinarith

/-! ### Step 4 -/

omit h3 in
theorem Z_lt {j : ℕ} (hj : j < n - 1) : upperCentralSeries G j < upperCentralSeries G (j + 1) := by
  have hn := (IsPGroup.of_card hG).isNilpotent
  refine lt_of_le_of_ne (upperCentralSeries_mono _ (Nat.le_succ j)) fun e => ?_
  have := nilpotencyClass_le_of_upperCentralSeries_eq (Nat.lt_succ_self j) e
  omega

theorem pow_dvd_Z {j k : ℕ} (hk : j + k ≤ n - 1) :
    p ^ k ∣ (upperCentralSeries G j).relIndex (upperCentralSeries G (j + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, ← relIndex_mul_relIndex _ _ _ (upperCentralSeries_mono _ (Nat.le_add_right j k))
      (upperCentralSeries_mono _ (Nat.le_succ (j + k))), pow_succ]
    exact mul_dvd_mul (ih (by omega)) (dvd_relIndex (IsPGroup.of_card hG) (Z_lt hG hc (by omega)))

/-- The last factor `G/Z_{n-2}` is not cyclic, since `G/Z_{n-3}` is not abelian. -/
theorem sq_dvd_Z : p ^ 2 ∣ (upperCentralSeries G (n - 2)).index := by
  have pG := IsPGroup.of_card hG
  have hn := pG.isNilpotent
  obtain ⟨a, ha⟩ := pG.index (upperCentralSeries G (n - 2))
  rw [ha]
  refine pow_dvd_pow p ?_
  by_contra hlt
  have cyc : IsCyclic (G ⧸ upperCentralSeries G (n - 2)) := isCyclic_of_card_dvd_prime (p := p) (by
    change (upperCentralSeries G (n - 2)).index ∣ p
    rw [ha]; exact (pow_dvd_pow p (by omega : a ≤ 1)).trans (by rw [pow_one]))
  obtain ⟨g, hg⟩ := cyc.exists_generator
  induction g using QuotientGroup.induction_on with | H g =>
  -- modulo `Z_{n-3}` every element is a power of `g` times a central element
  let π := QuotientGroup.mk' (upperCentralSeries G (n - 3))
  have cen {z : G} (hz : z ∈ upperCentralSeries G (n - 2)) (y : G) : Commute (π z) (π y) := by
    rw [show n - 2 = n - 3 + 1 by omega, mem_upperCentralSeries_succ_iff] at hz
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (hz y)
  have rep (x : G) : ∃ (k : ℤ) (z : G), z ∈ upperCentralSeries G (n - 2) ∧ x = g ^ k * z := by
    obtain ⟨k, hk⟩ := hg x
    exact ⟨k, (g ^ k)⁻¹ * x, QuotientGroup.eq.1 hk, by group⟩
  have ab (x y : G) : Commute (π x) (π y) := by
    obtain ⟨k, z, hz, rfl⟩ := rep x
    obtain ⟨l, w, hw, rfl⟩ := rep y
    rw [map_mul]
    refine Commute.mul_left ?_ (cen hz _)
    rw [map_mul, map_zpow, map_zpow]
    refine Commute.mul_right (Commute.zpow_zpow (Commute.refl _) k l) ?_
    rw [← map_zpow]; exact (cen hw _).symm
  have : upperCentralSeries G (n - 3 + 1) = ⊤ := top_unique fun x _ =>
    mem_upperCentralSeries_succ_iff.2 fun y => (QuotientGroup.eq_one_iff _).1 (by
      have := commutatorElement_eq_one_iff_commute.2 (ab x y)
      rwa [← map_commutatorElement] at this)
  have := upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 this
  omega

/-- Step 4. The `j`-th term of the upper central series is `γ_{n-j}` for `1 ≤ j ≤ n - 2`. -/
theorem Z_eq {j : ℕ} (hj : j ≤ n - 2) :
    Nat.card (upperCentralSeries G j) = p ^ j ∧ upperCentralSeries G j = γ G (n - j) := by
  have d1 := pow_dvd_Z h3 hG hc (j := 0) (k := j) (by omega)
  have d2 := pow_dvd_Z h3 hG hc (j := j) (k := n - 2 - j) (by omega)
  have d3 := mul_dvd_mul d2 (sq_dvd_Z h3 hG hc)
  rw [zero_add, upperCentralSeries_zero, relIndex_bot_left] at d1
  rw [show j + (n - 2 - j) = n - 2 by omega, relIndex_mul_index (upperCentralSeries_mono _ hj), ← pow_add,
    show n - 2 - j + 2 = n - j by omega] at d3
  have e := (upperCentralSeries G j).card_mul_index
  obtain ⟨a, ha⟩ := (IsPGroup.of_card hG).index (upperCentralSeries G j)
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp.out).1 (hG ▸ (upperCentralSeries G j).card_subgroup_dvd_card)
  rw [hb, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at d1
  rw [ha, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at d3
  rw [ha, hb, hG, ← pow_add] at e
  have := Nat.pow_right_injective hp.out.two_le e
  refine ⟨by rw [hb, show b = j by omega], normal_eq h3 hG hc (by omega) (by omega) inferInstance ?_⟩
  rw [ha, show a = n - j by omega]

end

/-- **`grp.pgroups.maximal-class.proof`.** The lower central series is numbered from `γ_1 = G`, and
Mathlib's `upperCentralSeries G j` is the `j`-th term `Z_j` with `Z_0 = 1`. -/
theorem maximalClass (p : ℕ) [Fact p.Prime] (n : ℕ) (h3 : 3 ≤ n) (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G = p ^ n) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n - 1 ∧ (Group.nilpotencyClass G = n - 1 →
      -- (a)
      ((∀ i, 2 ≤ i → i ≤ n → (γ G i).index = p ^ i) ∧ Nat.card (G ⧸ γ G 2) = p ^ 2) ∧
      -- (b)
      (((∀ x y : G ⧸ γ G 2, x * y = y * x) ∧ ∀ x : G ⧸ γ G 2, x ^ p = 1) ∧ γ G 2 = frattini G ∧
        (∃ x y : G, closure {x, y} = ⊤) ∧ ¬ ∃ x : G, closure {x} = ⊤) ∧
      -- (c)
      ((∀ k, 2 ≤ k → k ≤ n → ∀ N : Subgroup G, (N.Normal ∧ N.index = p ^ k) ↔ N = γ G k) ∧
        Nat.card {N : Subgroup G // N.Normal ∧ N.index = p} = p + 1) ∧
      -- (d)
      (∀ j, 1 ≤ j → j ≤ n - 1 →
        upperCentralSeries G j = if j ≤ n - 2 then γ G (n - j) else ⊤) ∧
      Nat.card (center G) = p) := by
  have pG := IsPGroup.of_card hG
  have hn := pG.isNilpotent
  refine ⟨hn, class_le (by omega) hG, fun hc => ⟨⟨fun i h2 hi => index_γ h3 hG hc h2 hi,
    index_γ h3 hG hc le_rfl (by omega)⟩, ⟨⟨fun x y => ?_, fun x => ?_⟩, γ_eq_frattini h3 hG hc,
    generators h3 hG hc⟩, ⟨fun k h2 hk N => ⟨fun h => normal_eq h3 hG hc h2 hk h.1 h.2, ?_⟩,
    count h3 hG hc⟩, fun j h1 hj => ?_, ?_⟩⟩
  · have : IsMulCommutative (G ⧸ γ G 2) :=
      Normal.quotient_commutative_iff_commutator_le.2 γ_two.ge
    exact mul_comm' x y
  · induction x using QuotientGroup.induction_on with | H x =>
    exact (QuotientGroup.eq_one_iff _).2 (pow_mem h3 hG hc x)
  · rintro rfl; exact ⟨inferInstance, index_γ h3 hG hc h2 hk⟩
  · split_ifs with h
    · exact (Z_eq h3 hG hc h).2
    · exact upperCentralSeries_eq_top_iff_nilpotencyClass_le.2 (by omega)
  · have := (Z_eq h3 hG hc (j := 1) (by omega)).1
    rwa [upperCentralSeries_one, pow_one] at this

end Arche.Lessons.LieRings.MaximalClass
