import Mathlib

namespace Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Cosets

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

private lemma cancel (a b w v : G) (hw : w ∈ center G) (hv : v ∈ center G) :
    ⁅a * w, b * v⁆ = ⁅a,b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev,
    mul_assoc a w (b * v), ← mem_center_iff.mp hw (b * v), ← mul_assoc a (b * v) w,
    mul_assoc (a * (b * v)) w, mul_inv_cancel_left, ← mul_assoc a b v,
    mul_assoc (a * b) v, ← mem_center_iff.mp hv (a⁻¹), ← mul_assoc (a * b) a⁻¹ v,
    mul_assoc (a * b * a⁻¹) v, mul_inv_cancel_left]

theorem depends {a b c d : G} (ha : (a : G ⧸ center G) = c)
    (hb : (b : G ⧸ center G) = d) : ⁅a,b⁆ = ⁅c,d⁆ := by
  simpa using (cancel a b (a⁻¹*c) (b⁻¹*d) (QuotientGroup.eq.mp ha)
    (QuotientGroup.eq.mp hb)).symm

theorem central {a b : G} (h : a ∈ center G ∨ b ∈ center G) : ⁅a,b⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact h.elim (fun ha => (mem_center_iff.mp ha b).symm) (fun hb => mem_center_iff.mp hb a)

private noncomputable def evaluate (p : (G ⧸ center G) × (G ⧸ center G)) : commutatorSet G :=
  ⟨_, commutator_mem_commutatorSet p.1.out p.2.out⟩

private lemma computed (a b : G) :
    (evaluate (G := G) (a,b)).val = ⁅a,b⁆ :=
  depends (QuotientGroup.out_eq' _) (QuotientGroup.out_eq' _)

theorem bound (G : Type*) [Group G] [(Subgroup.center G).FiniteIndex] :
    Finite (commutatorSet G) ∧ Nat.card (commutatorSet G) ≤ (Subgroup.center G).index ^ 2 := by
  have onto : Function.Surjective (evaluate (G := G)) := by
    rintro ⟨_,a,b,rfl⟩
    exact ⟨(a,b), Subtype.ext (computed a b)⟩
  refine ⟨Finite.of_surjective _ onto, ?_⟩
  simpa only [Nat.card_prod, sq, Subgroup.index] using Nat.card_le_card_of_surjective _ onto

theorem sharper (G : Type*) [Group G] [(Subgroup.center G).FiniteIndex] :
    Nat.card (commutatorSet G) ≤ ((Subgroup.center G).index - 1)^2 + 1 := by
  classical
  let Q := G ⧸ center G
  let A := {x : Q // x ≠ 1}
  let f : Option (A × A) → commutatorSet G
    | none => ⟨1, one_mem_commutatorSet G⟩
    | some p => evaluate (p.1.val, p.2.val)
  have onto : Function.Surjective f := by
    rintro ⟨_,a,b,rfl⟩
    by_cases ha : (a : Q) = 1
    · exact ⟨none, Subtype.ext (central (Or.inl ((QuotientGroup.eq_one_iff a).mp ha))).symm⟩
    by_cases hb : (b : Q) = 1
    · exact ⟨none, Subtype.ext (central (Or.inr ((QuotientGroup.eq_one_iff b).mp hb))).symm⟩
    exact ⟨some (⟨a,ha⟩,⟨b,hb⟩), Subtype.ext (computed a b)⟩
  let : Fintype Q := Fintype.ofFinite Q
  have hA : Fintype.card A = (center G).index - 1 := by
    unfold A
    rw [Fintype.card_subtype_compl (fun x : Q => x = 1)]
    simp [Subgroup.index, Nat.card_eq_fintype_card, Q]
  apply (Nat.card_le_card_of_surjective f onto).trans_eq
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, hA, sq]


theorem certificate : (type_of% (@depends)) ∧ (type_of% (@central)) ∧
    (type_of% (@bound)) ∧ (type_of% (@sharper)) := ⟨@depends,@central,@bound,@sharper⟩
end Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Cosets
