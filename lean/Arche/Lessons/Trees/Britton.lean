/-
Copyright (c) 2023 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/
import Mathlib

-- Adapted from Mathlib.GroupTheory.HNNExtension (Chris Hughes, Apache 2.0).
-- We reprove the permutation laws and compute the orbit directly.
namespace Arche.Lessons.Trees.Britton
open Subgroup Function HNNExtension HNNExtension.NormalWord
variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
  {d : TransversalPair G A B}

-- Step 1. NormalWord stores the leading coefficient separately.
lemma translate (g : G) (w : NormalWord d) :
    (g • w).head = g * w.head ∧ (g • w).toList = w.toList := ⟨rfl,rfl⟩

-- Step 2. After deleting a letter the opposite operation cannot delete again.
theorem noDeletion (u : ℤˣ) (w : NormalWord d)
    (h2 : ∀ u' ∈ Option.map Prod.fst w.toList.head?,
      w.head ∈ toSubgroup A B u → u = u') :
    ¬ Cancels u w := by
  simp only [Cancels, Option.map_eq_some_iff, Prod.exists,
    exists_and_right, exists_eq_right, not_and, not_exists]
  intro hw x hx
  rw [hx] at h2
  simpa using h2 (-u) rfl hw

set_option backward.isDefEq.respectTransparency false in
theorem toggle (u : ℤˣ) (w : NormalWord d) :
    Cancels (-u) (unitsSMul φ u w) ↔ ¬ Cancels u w := by
  by_cases h : Cancels u w
  · simp only [unitsSMul, h, dite_true, not_true_eq_false, iff_false]
    induction w using consRecOn with
    | ofGroup => simp [Cancels, unitsSMulWithCancel]
    | cons g u' w h1 h2 _ =>
      intro hc
      apply noDeletion _ _ h2
      simp only [Cancels, cons_head, cons_toList, List.head?_cons,
        Option.map_some, Option.some.injEq] at h
      cases h.2
      simpa [Cancels, unitsSMulWithCancel,
        Subgroup.mul_mem_cancel_left] using hc
  · simp only [unitsSMul, dite_eq_right h]
    simpa [Cancels] using h

theorem undo (u : ℤˣ) (w : NormalWord d) :
    unitsSMul φ (-u) (unitsSMul φ u w) = w := by
  rw [unitsSMul]
  split_ifs with hcan
  · set_option backward.isDefEq.respectTransparency false in
    have hncan : ¬ Cancels u w := (toggle _ _ _).1 hcan
    unfold unitsSMul
    simp only [dite_eq_right hncan]
    simp [unitsSMulWithCancel, unitsSMulGroup, (d.compl u).equiv_snd_eq_inv_mul,
      -SetLike.coe_sort_coe]
  · have hcan2 : Cancels u w := not_not.1 (mt (toggle _ _ _).2 hcan)
    unfold unitsSMul at hcan ⊢
    simp only [dite_eq_left hcan2] at hcan ⊢
    cases w using consRecOn with
    | ofGroup => simp [Cancels] at hcan2
    | cons g u' w h1 h2 ih =>
      clear ih
      simp only [unitsSMulGroup, SetLike.coe_sort_coe, unitsSMulWithCancel, consRecOn_cons,
        group_smul_head,
        mul_inv_rev]
      cases hcan2.2
      have : ((d.compl (-u)).equiv w.head).1 = 1 :=
        (d.compl (-u)).equiv_fst_eq_one_of_mem_of_one_mem _ h1
      simpa [NormalWord.ext_iff, (d.compl (-u)).equiv_mul_left, Units.ext_iff,
        (d.compl (-u)).equiv_snd_eq_inv_mul]

/-- the equivalence given by multiplication on the left by `t` -/
@[simps]
noncomputable def tau : NormalWord d ≃ NormalWord d :=
  { toFun := unitsSMul φ 1
    invFun := unitsSMul φ (-1),
    left_inv := fun _ => by rw [undo]
    right_inv := fun w => by convert! undo _ _ w; simp }

set_option backward.isDefEq.respectTransparency false in
theorem intertwine (g : A) (w : NormalWord d) :
    unitsSMul φ 1 ((g : G) • w) = (φ g : G) • (unitsSMul φ 1 w) := by
  unfold unitsSMul
  have : Cancels 1 ((g : G) • w) ↔ Cancels 1 w := by
    simp [Cancels, Subgroup.mul_mem_cancel_left]
  by_cases hcan : Cancels 1 w
  · simp only [unitsSMulWithCancel, toSubgroup_one, id_eq, toSubgroup_neg_one, toSubgroupEquiv_one,
      group_smul_head, mul_inv_rev, dite_eq_left (this.2 hcan), dite_eq_left hcan]
    cases w using consRecOn
    · simp [Cancels] at hcan
    · simp only [smul_cons, consRecOn_cons]
      rw [← mul_smul, ← Subgroup.coe_mul, ← map_mul φ]
      rfl
  · rw [dite_eq_right (mt this.1 hcan), dite_eq_right hcan]
    simp +instances only [toSubgroup_neg_one, unitsSMulGroup, toSubgroup_one, toSubgroupEquiv_one,
      SetLike.coe_sort_coe, group_smul_head, mul_inv_rev, ← mul_smul, mul_assoc, inv_mul_cancel,
      mul_one, smul_cons]
    congr 1
    · conv_lhs => erw [IsComplement.equiv_mul_left]
      simp_rw [toSubgroup_one]
      simp only [SetLike.coe_sort_coe, map_mul, Subgroup.coe_mul]
    conv_lhs => erw [IsComplement.equiv_mul_left]
    rfl

-- Step 3. Extend the permutations by the defining relation.
noncomputable def act (d : TransversalPair G A B) :
    HNNExtension G A B φ →* Equiv.Perm (NormalWord d) :=
  HNNExtension.lift (MulAction.toPermHom _ _) (tau φ) (by
    intro a
    ext : 1
    exact intertwine φ a _)

lemma base (g : G) (w : NormalWord d) : act φ d (of g) w = g • w := by
  rw [act, lift_of]; rfl

lemma signed (u : ℤˣ) (w : NormalWord d) :
    act φ d (t ^ (u : ℤ)) w = unitsSMul φ u w := by
  rw [map_zpow, act, lift_t]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Equiv.Perm.inv_def]

/-- grp.trees.britton.proof (a), by evaluation on the empty sequence. -/
theorem embeds : Injective (of : G → HNNExtension G A B φ) := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  intro x y h
  have e := congrArg (fun z => (act φ d z empty).head) h
  simpa [base, empty] using e

-- Step 5. Strip the leading base element and track all the signs.
lemma orbit (d : TransversalPair G A B) (l : List (ℤˣ × G))
    (chain : l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)) :
    let w := act φ d ((l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod) empty
    w.toList.map Prod.fst = l.map Prod.fst ∧
      ∀ u ∈ l.head?.map Prod.fst, w.head ∈ toSubgroup A B (-u) := by
  induction l with
  | nil => simp [empty]
  | cons a l ih =>
    let w' := act φ d ((l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod) empty
    obtain ⟨hs, hc⟩ := ih (List.isChain_cons.1 chain).2
    have hn : ¬ Cancels a.1 (a.2 • w') := by
      rintro ⟨hm,he⟩
      rw [group_smul_toList, ← List.head?_map, hs, List.head?_map] at he
      have hh : w'.head ∈ toSubgroup A B a.1 := by simpa using hc _ he
      rw [group_smul_head, mul_mem_cancel_right hh] at hm
      obtain ⟨b,hb,hf⟩ := Option.map_eq_some_iff.mp he
      have eq := (List.isChain_cons.1 chain).1 b hb hm
      simp [← eq] at hf
    simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, signed, base]
    unfold w' at hn
    simp [unitsSMul, dite_eq_right hn, hs]
/-- grp.trees.britton.proof (b), in contrapositive form. -/
theorem pinch (w : ReducedWord G A B) (h : w.prod φ ∈ of.range) : w.toList = [] := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  obtain ⟨g,hg⟩ := h
  have e := congrArg (fun z => (act φ d z empty).toList.map Prod.fst) hg
  simp only [ReducedWord.prod, map_mul, Equiv.Perm.mul_apply, base, group_smul_toList, (orbit φ d w.toList w.chain).1] at e
  simpa [empty] using e.symm

/-- grp.trees.britton.proof. The base embeds and every pinch-free
word representing a base element has no stable letters. -/
theorem britton : Injective (of : G → HNNExtension G A B φ) ∧
    ∀ w : ReducedWord G A B, w.prod φ ∈ of.range → w.toList = [] :=
  ⟨embeds φ, pinch φ⟩
end Arche.Lessons.Trees.Britton
