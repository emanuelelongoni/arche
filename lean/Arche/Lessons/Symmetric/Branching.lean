import Mathlib
import Arche.Lessons.Symmetric.Submodule
import Arche.Lessons.TableauxAndPaths.UpDown

namespace Arche.Lessons.Symmetric.Branching
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.TableauxAndPaths.Tableaux
open Arche.Lessons.TableauxAndPaths.UpDown Finset
noncomputable section
open Classical
variable {n : ℕ} (K : Type) [Field K]

abbrev ShortRow (z : Fin n) := {i : Fin n // i ≠ z} → ℕ
def eraseLabel (z : Fin n) (r : Row n) : ShortRow z := fun i => r i.val

def theta (z : Fin n) (i : ℕ) : V K n →ₗ[K] (ShortRow z →₀ K) :=
  Finsupp.linearCombination K fun r =>
    if r z = i then Finsupp.single (eraseLabel z r) 1 else 0

lemma onBasis (z : Fin n) (i : ℕ) (r : Row n) (c : K) :
    theta K z i (Finsupp.single r c) =
    if r z = i then Finsupp.single (eraseLabel z r) c else 0 := by
  by_cases h : r z = i <;> simp [theta,Finsupp.linearCombination_single,h]

def Bottom (t : Numbering n) (z : Fin n) :=
  ∀ x, t.col x = t.col z → t.row x ≤ t.row z

lemma up (t : Numbering n) (z : Fin n) (h : Bottom t z)
    (p : G n) (hp : p ∈ C t) : relabel p t.row z ≤ t.row z :=
  h _ (colMem.mp (invCol hp) _)

lemma stays (t : Numbering n) (z : Fin n) (p : G n) (hp : p ∈ C t) :
    relabel p t.row z = t.row z ↔ p z = z := by
  constructor
  · intro e
    have eq := t.unique (p⁻¹ z) z e (colMem.mp (invCol hp) z)
    simpa using (congrArg p eq).symm
  · intro e
    have eq : p⁻¹ z = z := p.injective (by simpa using e.symm)
    simp [relabel,eq]

-- Realize permutations on the remaining labels inside S_n as the
-- stabilizer of z. Their signs agree because the omitted point is fixed.
lemma restrictedSign (z : Fin n) (p : G n) (e : p z = z) :
    ∃ q : Equiv.Perm {x : Fin n // x ≠ z},
      (∀ x, (q x).val = p x.val) ∧ Equiv.Perm.sign q = Equiv.Perm.sign p := by
  have stable : ∀ x, p x ≠ z ↔ x ≠ z := by
    intro x
    exact not_congr (by rw [← e, p.injective.eq_iff,e])
  exact ⟨p.subtypePerm stable,fun _ => rfl,
    Equiv.Perm.sign_subtypePerm p stable (fun x hx eq => hx (eq ▸ e))⟩

def smaller (t : Numbering n) (z : Fin n) : ShortRow z →₀ K :=
  ∑ p ∈ (C t).filter (fun p => p z = z),
    Finsupp.single (eraseLabel z (relabel p t.row)) (ε K p)

/-- grp.symmetric.branching.proof, step 1. Delete the last label in
its own row, and project to zero in every lower row. -/
theorem deletion (t : Numbering n) (z : Fin n) (h : Bottom t z) :
    theta K z (t.row z) (alt K t t.row) = smaller K t z ∧
    ∀ j > t.row z, theta K z j (alt K t t.row) = 0 := by
  constructor
  · rw [alt,map_sum,smaller,sum_filter]
    apply sum_congr rfl
    intro p hp
    simp only [onBasis,stays t z p hp]
  · intro j hj
    rw [alt,map_sum]
    apply sum_eq_zero
    intro p hp
    rw [onBasis,ite_eq_right ((up t z h p hp).trans_lt hj).ne]

def W (S : Submodule K (V K n)) (z : Fin n) (rows : Finset ℕ) (i : ℕ) :=
  S ⊓ ⨅ j ∈ rows, ⨅ (_ : i ≤ j), LinearMap.ker (theta K z j)

lemma inW (S : Submodule K (V K n)) (z : Fin n) (rows : Finset ℕ) (i : ℕ) (x : V K n) :
    x ∈ W K S z rows i ↔ x ∈ S ∧ ∀ j ∈ rows, i ≤ j → theta K z j x = 0 := by
  simp [W,Submodule.mem_iInf]

/-- grp.symmetric.branching.proof, step 2. At a removable row the
additional kernel condition cuts out the preceding filtration term. -/
theorem kernelStep (S : Submodule K (V K n)) (z : Fin n) (rows : Finset ℕ)
    (i : ℕ) (hi : i ∈ rows) :
    W K S z rows (i+1) ⊓ LinearMap.ker (theta K z i) = W K S z rows i := by
  ext x
  rw [Submodule.mem_inf,inW,inW,LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hs,h⟩,e⟩
    refine ⟨hs, fun j hj le => ?_⟩
    rcases le.eq_or_lt with rfl|lt
    · exact e
    exact h j hj lt
  · rintro ⟨hs,h⟩
    exact ⟨⟨hs,fun j hj lt => h j hj (by omega)⟩,h i hi le_rfl⟩

/-- grp.symmetric.branching.proof, step 2. Sort standard chains
by the predecessor of their final diagram. -/
theorem countLast (d : Shape (n+1)) : f d = ∑ a : Preds d, f a.val := by
  let e : Short d ≃ Tab d := Equiv.ofBijective append ⟨shortInj,shortSurj⟩
  change Fintype.card (Tab d) = _
  rw [← Fintype.card_congr e]
  exact Fintype.card_sigma

def restrictRow (z : Fin n) (p : G n) (fix : p z = z) (r : ShortRow z) : ShortRow z :=
  fun i => r ⟨p⁻¹ i.val,fun e => i.property (by
    have := congrArg p e
    simpa [fix] using this)⟩

def shortAct (z : Fin n) (p : G n) (fix : p z = z) :
    (ShortRow z →₀ K) →ₗ[K] (ShortRow z →₀ K) :=
  Finsupp.linearCombination K fun r => Finsupp.single (restrictRow z p fix r) 1

/-- grp.symmetric.branching.proof. Row deletion intertwines the action
of the point stabilizer with its action on the remaining labels. -/
theorem intertwines (z : Fin n) (i : ℕ) (p : G n) (fix : p z = z) :
    (theta K z i).comp (act K p).toLinearMap =
      (shortAct K z p fix).comp (theta K z i) := by
  refine Finsupp.lhom_ext' fun r => LinearMap.ext_ring ?_
  have eq : p⁻¹ z = z := p.injective (by simpa using fix.symm)
  have val : relabel p r z = r z := congrArg r eq
  have move : act K p (Finsupp.single r 1) = Finsupp.single (relabel p r) 1 :=
    Finsupp.domLCongr_single (permute p) r (1 : K)
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearEquiv.coe_coe,
    move,onBasis,val]
  split
  · rw [shortAct,Finsupp.linearCombination_single,one_smul]
    rfl
  · exact (map_zero _).symm

end
end Arche.Lessons.Symmetric.Branching
