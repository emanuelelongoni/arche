import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Twins

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Signs

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Cones Fans Parts AddPieces Twins

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable (T : Chart (n+1)) (v : Disk x (n+2))

lemma weight (i : Fin (n+2)) :
    symb T (single 0 i.succ v) = (-1:ℤ)^i.val • symb T v := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.val_zero,pow_zero,one_smul]
    exact congrArg ab (first T v 0)
  | succ a ih =>
    have w := cancellation T v a.succ (Fin.succ_ne_zero _)
    change symb T (single 0 a.castSucc.succ v) + _ = 0 at w
    rw [ih] at w
    rw [Fin.val_succ,pow_succ',mul_smul,neg_one_smul]
    exact eq_neg_of_add_eq_zero_right w

/-- Step 3, in the abelianization for dimension one. In all higher
dimensions projection to this group is injective. -/
theorem alternating (τ : C(Δ (n+3),X)) (f : Fin (n+3) → Disk x (n+2))
    (faces : ∀ i, τ.comp (face i) = (f i).1) :
    ∑ i : Fin (n+3), (-1:ℤ)^i.val • symb T (f i) = 0 := by
  have e := relation T 0 f τ faces
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_succ,add_sub_cancel_left] at e
  simp only [weight] at e
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,e]
  simp only [Fin.val_succ,pow_succ',mul_smul,neg_one_smul,Finset.sum_neg_distrib,add_neg_cancel]
