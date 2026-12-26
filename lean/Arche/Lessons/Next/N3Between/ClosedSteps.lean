import Mathlib.FieldTheory.Relrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Finitely many steps above something closed

`L` is a field and `G` is a group of automorphisms of `L`, finite or not: a group with a faithful
action on `L` by automorphisms of the field. For a subgroup `H` the field `H^*` is `fix H`, and for a
subfield `M` the group `M^*` is `stab G M`. For subfields `M ≤ M'` the degree `[M' : M]` is
`M.relfinrank M'`, and for subgroups `H ≤ H'` the index `[H' : H]` is `H.relIndex H'`. Both are `0`
when the degree or the index is infinite.
-/

namespace Arche.Lessons.Next.N3Between.ClosedSteps

variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L]

/-- `H^*`, the field of the elements that `H` fixes. -/
def fix (H : Subgroup G) : Subfield L where
  carrier := {x | ∀ σ ∈ H, σ • x = x}
  mul_mem' ha hb σ hσ := by rw [smul_mul', ha σ hσ, hb σ hσ]
  one_mem' σ _ := smul_one σ
  add_mem' ha hb σ hσ := by rw [smul_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := smul_zero σ
  neg_mem' ha σ hσ := by rw [smul_neg, ha σ hσ]
  inv_mem' x hx σ hσ := by rw [smul_inv'', hx σ hσ]

variable (G) in
/-- `M^*`, the group of the elements of `G` that fix each element of `M`. -/
def stab (M : Subfield L) : Subgroup G where
  carrier := {σ | ∀ x ∈ M, σ • x = x}
  mul_mem' ha hb x hx := by rw [mul_smul, hb x hx, ha x hx]
  one_mem' x _ := one_smul G x
  inv_mem' ha x hx := by rw [inv_smul_eq_iff, ha x hx]

theorem mem_fix {H : Subgroup G} {x : L} : x ∈ fix H ↔ ∀ σ ∈ H, σ • x = x := Iff.rfl

theorem mem_stab {M : Subfield L} {σ : G} : σ ∈ stab G M ↔ ∀ x ∈ M, σ • x = x := Iff.rfl

/-! ### What the stars do for any relation -/

theorem fix_anti {H H' : Subgroup G} (h : H ≤ H') : (fix H' : Subfield L) ≤ fix H :=
  fun _ hx σ hσ => hx σ (h hσ)

theorem stab_anti {M M' : Subfield L} (h : M ≤ M') : stab G M' ≤ stab G M :=
  fun _ hσ x hx => hσ x (h hx)

theorem le_fix_stab (M : Subfield L) : M ≤ fix (stab G M) := fun x hx _ hσ => hσ x hx

theorem le_stab_fix (H : Subgroup G) : H ≤ stab G (fix H : Subfield L) := fun σ hσ _ hx => hx σ hσ

theorem fix_stab_fix (H : Subgroup G) : fix (stab G (fix H : Subfield L)) = (fix H : Subfield L) :=
  le_antisymm (fix_anti (le_stab_fix H)) (le_fix_stab _)

theorem stab_fix_stab (M : Subfield L) : stab G (fix (stab G M) : Subfield L) = stab G M :=
  le_antisymm (stab_anti (le_fix_stab M)) (le_stab_fix _)

/-! ### Step 1 -/

/-- Step 1. The cosets of `M'^*` in `M^*` give different embeddings of `M'` in `L` over `M`. -/
theorem step_one {M M' : Subfield L} (h : M ≤ M') (hn : M.relfinrank M' ≠ 0) :
    (stab G M').relIndex (stab G M) ≠ 0 ∧
      (stab G M').relIndex (stab G M) ≤ M.relfinrank M' := by
  rw [Subfield.relfinrank_eq_finrank_of_le h] at hn ⊢
  set E : IntermediateField M L := Subfield.extendScalars h
  have : FiniteDimensional M E := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero hn)
  -- an element of `M^*`, restricted to `M'`
  let r : stab G M → (E →ₐ[M] L) := fun σ =>
    { (MulSemiringAction.toRingHom G L σ.1).comp (algebraMap E L) with
      commutes' := fun m => σ.2 m.1 m.2 }
  have hr : ∀ (σ : stab G M) (x : E), r σ x = σ.1 • (x : L) := fun _ _ => rfl
  -- the same coset exactly if they agree on `M'`
  have key : ∀ σ τ : stab G M, τ⁻¹ * σ ∈ (stab G M').subgroupOf (stab G M) ↔ r σ = r τ := by
    intro σ τ
    rw [Subgroup.mem_subgroupOf, mem_stab]
    constructor
    · intro hx
      ext x
      have := hx x.1 x.2
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff] at this
      rw [hr, hr, this]
    · intro e x hx
      have := DFunLike.congr_fun e (⟨x, hx⟩ : E)
      rw [hr, hr] at this
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]
      exact this
  let f : stab G M ⧸ (stab G M').subgroupOf (stab G M) → (E →ₐ[M] L) :=
    Quotient.lift r fun σ τ hst => by
      have := QuotientGroup.leftRel_apply.1 hst
      exact ((key τ σ).1 this).symm
  have hf : Function.Injective f := by
    rintro ⟨σ⟩ ⟨τ⟩ e
    exact (QuotientGroup.eq.2 ((key σ τ).2 e)).symm
  have : Finite (stab G M ⧸ (stab G M').subgroupOf (stab G M)) := Finite.of_injective f hf
  exact ⟨Subgroup.index_ne_zero_of_finite,
    (Nat.card_le_card_of_injective f hf).trans (card_algHom_le_finrank M E L)⟩

/-! ### Step 2 -/

/-- Step 2, the equations. More elements of `H^*` than there are cosets of `H` in `H'` satisfy a
relation with coefficients in `H'^*`. -/
theorem exists_relation {H H' : Subgroup G} (hn : H.relIndex H' ≠ 0)
    {J : Type*} [Fintype J] (hJ : H.relIndex H' < Fintype.card J) (u : J → L)
    (hu : ∀ j, u j ∈ (fix H : Subfield L)) :
    ∃ x : J → L, x ≠ 0 ∧ (∀ j, x j ∈ (fix H' : Subfield L)) ∧ ∑ j, u j * x j = 0 := by
  classical
  let I := H' ⧸ H.subgroupOf H'
  have hfi : (H.subgroupOf H').FiniteIndex := ⟨hn⟩
  have : Finite I := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite I
  -- `σ u` depends only on the coset of `σ`
  let v : I → J → L := fun i j => Quotient.liftOn' i (fun σ => σ.1 • u j) fun σ τ hst => by
    have h1 : σ.1⁻¹ * τ.1 ∈ H :=
      Subgroup.mem_subgroupOf.1 ((QuotientGroup.leftRel_apply (s := H.subgroupOf H')).1 hst)
    have h2 := hu j _ h1
    rw [mul_smul, inv_smul_eq_iff] at h2
    exact h2.symm
  have hv : ∀ (σ : H') j, v (QuotientGroup.mk σ) j = σ.1 • u j := fun _ _ => rfl
  let Sol : (J → L) → Prop := fun x => x ≠ 0 ∧ ∀ i, ∑ j, v i j * x j = 0
  -- there is a solution that is not zero
  have hex : ∃ x, Sol x := by
    let T : (J → L) →ₗ[L] (I → L) := Matrix.mulVecLin (Matrix.of v)
    have hT : LinearMap.ker T ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card]
      exact hJ
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hT
    exact ⟨x, hx0, fun i => congrFun (LinearMap.mem_ker.1 hx) i⟩
  -- one with as few entries different from `0` as possible
  let c : (J → L) → ℕ := fun x => (Finset.univ.filter fun j => x j ≠ 0).card
  obtain ⟨y, hy, hmin⟩ : ∃ y, Sol y ∧ ∀ z, Sol z → c y ≤ c z := by
    have hne : ∃ m, ∃ y, Sol y ∧ c y = m := ⟨_, hex.choose, hex.choose_spec, rfl⟩
    obtain ⟨y, hy, hc⟩ := Nat.find_spec hne
    exact ⟨y, hy, fun z hz => hc.le.trans (Nat.find_min' hne ⟨z, hz, rfl⟩)⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy.1
  have hk : y k ≠ 0 := hk
  -- multiplied such that the entry at `k` is `1`
  let x : J → L := fun j => (y k)⁻¹ * y j
  have hxk : x k = 1 := inv_mul_cancel₀ hk
  have hx0 : ∀ j, x j = 0 ↔ y j = 0 := fun j => by simp [x, hk]
  have hxs : ∀ i, ∑ j, v i j * x j = 0 := fun i => by
    calc ∑ j, v i j * x j = (y k)⁻¹ * ∑ j, v i j * y j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [x]; ring
      _ = 0 := by rw [hy.2 i, mul_zero]
  -- applying `τ` permutes the equations, so `τ x` is a solution too
  have hperm : ∀ τ : H', ∀ i, ∑ j, v i j * (τ.1 • x j) = 0 := by
    intro τ i
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective i
    have h1 := congrArg (τ.1 • ·) (hxs (QuotientGroup.mk (τ⁻¹ * σ)))
    simp only [Finset.smul_sum, smul_mul', smul_zero, hv] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv, smul_smul]
    congr 2
    simp
  -- the difference has fewer entries different from `0`, so it is zero
  have hfix : ∀ j, x j ∈ (fix H' : Subfield L) := by
    intro j τ hτ
    by_contra hne
    have hz : Sol fun j => τ • x j - x j := by
      refine ⟨fun e => hne (sub_eq_zero.1 (congrFun e j)), fun i => ?_⟩
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hperm ⟨τ, hτ⟩ i, hxs i, sub_zero]
    refine absurd (hmin _ hz) (not_le.2 (Finset.card_lt_card ?_))
    refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨k, by simpa using hk, by simp [hxk]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro h0
    exact hj (by rw [(hx0 j).2 h0, smul_zero, sub_zero])
  -- the equation for the coset `H`
  refine ⟨x, fun e => one_ne_zero (hxk.symm.trans (congrFun e k)), hfix, ?_⟩
  have := hxs (QuotientGroup.mk 1)
  simpa only [hv, Subgroup.coe_one, one_smul] using this

/-- Step 2. If `[H' : H] = n` is finite, then `[H^* : H'^*] ≤ n`. -/
theorem step_two {H H' : Subgroup G} (h : H ≤ H') (hn : H.relIndex H' ≠ 0) :
    (fix H' : Subfield L).relfinrank (fix H) ≠ 0 ∧
      (fix H' : Subfield L).relfinrank (fix H) ≤ H.relIndex H' := by
  have hle : (fix H' : Subfield L) ≤ fix H := fix_anti h
  rw [Subfield.relfinrank_eq_finrank_of_le hle]
  set E : IntermediateField (fix H' : Subfield L) L := Subfield.extendScalars hle
  have hr : Module.rank (fix H' : Subfield L) E ≤ (H.relIndex H' : ℕ) := by
    refine rank_le fun s hs => ?_
    by_contra hlt
    obtain ⟨x, hx0, hx, hsum⟩ := exists_relation hn (J := s)
      (by rw [Fintype.card_coe]; omega) (fun j => ((j : E) : L)) (fun j => (j : E).2)
    refine hx0 (funext fun j => ?_)
    have := Fintype.linearIndependent_iff.1 hs (fun j => ⟨x j, hx j⟩) (by
      apply Subtype.ext
      refine Eq.trans ?_ hsum
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      exact mul_comm _ _) j
    exact congrArg Subtype.val this
  have hfin : FiniteDimensional (fix H' : Subfield L) E :=
    Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  exact ⟨Module.finrank_pos.ne', Module.finrank_le_of_rank_le hr⟩

/-! ### Step 3 -/

/-- Step 3 for fields: a finite step above a closed field is closed, and the step keeps its size. -/
theorem step_three_field {M M' : Subfield L} (h : M ≤ M') (hn : M.relfinrank M' ≠ 0)
    (hM : fix (stab G M) = M) :
    fix (stab G M') = M' ∧ (stab G M').relIndex (stab G M) = M.relfinrank M' := by
  obtain ⟨h0, h1⟩ := step_one (G := G) h hn
  obtain ⟨h2, h3⟩ := step_two (L := L) (stab_anti (G := G) h) h0
  rw [hM] at h2 h3
  have hle := le_fix_stab (G := G) M'
  have h4 := Subfield.relfinrank_mul_relfinrank h hle
  have h5 : M'.relfinrank (fix (stab G M')) = 1 := by
    have hpos : M'.relfinrank (fix (stab G M')) ≠ 0 := fun e => h2 (by rw [← h4, e, mul_zero])
    have : M.relfinrank M' * M'.relfinrank (fix (stab G M')) ≤ M.relfinrank M' * 1 := by
      rw [h4, mul_one]; exact h3.trans h1
    have := Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hn)
    omega
  rw [h5, mul_one] at h4
  exact ⟨le_antisymm (Subfield.relfinrank_eq_one_iff.1 h5) hle, le_antisymm h1 (h4.trans_le h3)⟩

/-- Step 3 for groups. -/
theorem step_three_group {H H' : Subgroup G} (h : H ≤ H') (hn : H.relIndex H' ≠ 0)
    (hH : stab G (fix H : Subfield L) = H) :
    stab G (fix H' : Subfield L) = H' ∧
      (fix H' : Subfield L).relfinrank (fix H) = H.relIndex H' := by
  obtain ⟨h0, h1⟩ := step_two (L := L) h hn
  obtain ⟨h2, h3⟩ := step_one (G := G) (fix_anti (L := L) h) h0
  rw [hH] at h2 h3
  have hle := le_stab_fix (L := L) H'
  have h4 := Subgroup.relIndex_mul_relIndex _ _ _ h hle
  have h5 : H'.relIndex (stab G (fix H' : Subfield L)) = 1 := by
    have hpos : H'.relIndex (stab G (fix H' : Subfield L)) ≠ 0 :=
      fun e => h2 (by rw [← h4, e, mul_zero])
    have : H.relIndex H' * H'.relIndex (stab G (fix H' : Subfield L)) ≤ H.relIndex H' * 1 := by
      rw [h4, mul_one]; exact h3.trans h1
    have := Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hn)
    omega
  rw [h5, mul_one] at h4
  exact ⟨le_antisymm (Subgroup.relIndex_eq_one.1 h5) hle, le_antisymm h1 (h4.trans_le h3)⟩

/-! ### Step 4 -/

theorem fix_bot : (fix (⊥ : Subgroup G) : Subfield L) = ⊤ :=
  top_unique fun x _ σ hσ => by rw [Subgroup.mem_bot.1 hσ, one_smul]

theorem stab_top [FaithfulSMul G L] : stab G (⊤ : Subfield L) = ⊥ :=
  bot_unique fun σ hσ => Subgroup.mem_bot.2 <|
    eq_of_smul_eq_smul fun x : L => by rw [hσ x trivial, one_smul]

/-- Step 4 for finite groups. -/
theorem finite_closed [FaithfulSMul G L] (H : Subgroup G) [Finite H] :
    stab G (fix H : Subfield L) = H ∧ (fix H : Subfield L).relfinrank ⊤ = Nat.card H := by
  have h := step_three_group (L := L) (bot_le : ⊥ ≤ H)
    (by rw [Subgroup.relIndex_bot_left]; exact Nat.card_pos.ne') (by rw [fix_bot, stab_top])
  rwa [fix_bot, Subgroup.relIndex_bot_left] at h

/-- Step 4 for fields of finite degree over `L^G`. -/
theorem finite_degree_closed {M : Subfield L} (h : fix (⊤ : Subgroup G) ≤ M)
    (hn : (fix (⊤ : Subgroup G)).relfinrank M ≠ 0) : fix (stab G M) = M :=
  (step_three_field h hn (fix_stab_fix ⊤)).1

/-- `fld.between.closed-steps.proof`. Let `G` be a group of automorphisms of the field `L`, finite or
not. (a) A finite step `M ≤ M'` of fields gives a finite step of groups that is at most as large, and
if `M` is closed, then `M'` is closed and the two steps have the same size. (b) The same from groups to
fields. (c) Every finite subgroup `H` is closed, with `[L : L^H] = |H|`, and every field of finite
degree over `L^G` is closed. -/
theorem closed_steps (L : Type*) [Field L] (G : Type*) [Group G] [MulSemiringAction G L]
    [FaithfulSMul G L] :
    (∀ (M M' : Subfield L) (n : ℕ), M ≤ M' → n ≠ 0 → M.relfinrank M' = n →
      ((stab G M').relIndex (stab G M) ≠ 0 ∧ (stab G M').relIndex (stab G M) ≤ n) ∧
      (fix (stab G M) = M →
        fix (stab G M') = M' ∧ (stab G M').relIndex (stab G M) = n)) ∧
    (∀ (H H' : Subgroup G) (n : ℕ), H ≤ H' → n ≠ 0 → H.relIndex H' = n →
      ((fix H' : Subfield L).relfinrank (fix H) ≠ 0 ∧
        (fix H' : Subfield L).relfinrank (fix H) ≤ n) ∧
      (stab G (fix H : Subfield L) = H →
        stab G (fix H' : Subfield L) = H' ∧ (fix H' : Subfield L).relfinrank (fix H) = n)) ∧
    (∀ H : Subgroup G, Finite H →
      stab G (fix H : Subfield L) = H ∧ Module.finrank (fix H : Subfield L) L = Nat.card H) ∧
    (∀ M : Subfield L, fix (⊤ : Subgroup G) ≤ M → (fix (⊤ : Subgroup G)).relfinrank M ≠ 0 →
      fix (stab G M) = M) := by
  refine ⟨?_, ?_, ?_, fun M h hn => finite_degree_closed h hn⟩
  · rintro M M' n h hn rfl
    exact ⟨step_one h hn, step_three_field h hn⟩
  · rintro H H' n h hn rfl
    exact ⟨step_two h hn, step_three_group h hn⟩
  · intro H _
    rw [← Subfield.relfinrank_top_right]
    exact finite_closed H

end Arche.Lessons.Next.N3Between.ClosedSteps
