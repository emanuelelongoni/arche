import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The average number of vectors that a matrix fixes, or sends to zero (lane n11-invertible). -/

namespace Arche.Lessons.Next.N11Invertible.TwoVectors

open Module Matrix

/-! ### Part (a) -/

/-- The invertible `2 × 2` matrices over the field with two elements. -/
abbrev G₂ := GL (Fin 2) (ZMod 2)

/-- The number of the vectors that `g` fixes. -/
def fixed {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (g : GL (Fin n) F) : ℕ :=
  (Finset.univ.filter fun v : Fin n → F => g.1 *ᵥ v = v).card

set_option maxRecDepth 100000 in
/-- The matrices permute the three non-zero vectors in all six ways, each way once. -/
theorem all_permutations : ∀ s : Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0},
    ∃! g : G₂, ∀ v, g.1 *ᵥ v.1 = (s v).1 := by
  have ex : ∀ s : Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0},
      ∃ g : G₂, ∀ v, g.1 *ᵥ v.1 = (s v).1 := by decide
  intro s
  obtain ⟨g, hg⟩ := ex s
  refine ⟨g, hg, fun h hh => Units.ext ?_⟩
  -- Two matrices that agree on `e₁` and `e₂` are equal.
  ext i j
  have hj : (Pi.single j 1 : Fin 2 → ZMod 2) ≠ 0 := by simp
  simpa using congrFun ((hh ⟨_, hj⟩).trans (hg ⟨_, hj⟩).symm) i

set_option maxRecDepth 100000 in
/-- The identity fixes `4` vectors, the three exchanges `2` each, the two matrices of order three
only `0`. There are no other matrices. -/
theorem table : fixed (1 : G₂) = 4 ∧
    (Finset.univ.filter fun g : G₂ => g ≠ 1 ∧ g ^ 2 = 1).card = 3 ∧
    (∀ g : G₂, g ≠ 1 ∧ g ^ 2 = 1 → fixed g = 2) ∧
    (Finset.univ.filter fun g : G₂ => g ≠ 1 ∧ g ^ 3 = 1).card = 2 ∧
    (∀ g : G₂, g ≠ 1 ∧ g ^ 3 = 1 → fixed g = 1) ∧
    Fintype.card G₂ = 6 ∧ ∑ g : G₂, fixed g = 12 := by
  decide

/-! ### Part (b) -/

section General

variable {F : Type*} [Field F] {n : ℕ} [NeZero n]

/-- Every non-zero vector is the first vector of an ordered basis. -/
theorem basis_from {v : Fin n → F} (hv : v ≠ 0) :
    ∃ b : Basis (Fin n) F (Fin n → F), b 0 = v := by
  have li : LinearIndepOn F id {v} := LinearIndepOn.singleton (v := id) hv
  let c := Basis.extend li
  let i : li.extend (Set.subset_univ _) := ⟨v, li.subset_extend _ rfl⟩
  let e := c.indexEquiv (Pi.basisFun F (Fin n))
  refine ⟨c.reindex (e.trans (Equiv.swap (e i) 0)), ?_⟩
  rw [Basis.reindex_apply]
  have : (e.trans (Equiv.swap (e i) 0)).symm 0 = i := by
    rw [Equiv.symm_apply_eq]; simp
  rw [this]
  exact Basis.extend_apply_self li i

/-- An invertible matrix carries one ordered basis to the other, and so `v` to `w`. -/
theorem one_orbit {v w : Fin n → F} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : GL (Fin n) F, g.1 *ᵥ v = w := by
  obtain ⟨b, hb⟩ := basis_from hv
  obtain ⟨c, hc⟩ := basis_from hw
  let e := b.equiv c (Equiv.refl _)
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
    refine IsUnit.of_mul_eq_one (LinearMap.toMatrix' e.symm.toLinearMap) ?_
    rw [← LinearMap.toMatrix'_comp]
    simp
  refine ⟨hu.unit, ?_⟩
  change LinearMap.toMatrix' e.toLinearMap *ᵥ v = w
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix', ← hb, ← hc]
  simp [e]

/-- Two vectors lie in one orbit exactly if both are zero or neither is. -/
theorem orbit_iff (v w : Fin n → F) :
    MulAction.orbitRel (GL (Fin n) F) (Fin n → F) v w ↔ (v = 0 ↔ w = 0) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact smul_eq_zero_iff_eq g
  · intro h
    by_cases hw : w = 0
    · exact ⟨1, by rw [one_smul, h.2 hw, hw]⟩
    · exact one_orbit hw (fun hv => hw (h.1 hv))

open Classical in
/-- The two orbits are `{0}` and the set of the non-zero vectors. -/
noncomputable def orbitsEquiv :
    Quotient (MulAction.orbitRel (GL (Fin n) F) (Fin n → F)) ≃ Bool :=
  Equiv.ofBijective
    (Quotient.lift (fun v : Fin n → F => decide (v = 0)) fun v w h =>
      decide_eq_decide.2 ((orbit_iff v w).1 h)) <| by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ v
      induction y using Quotient.inductionOn with | _ w
      intro h
      exact Quotient.sound ((orbit_iff v w).2 (decide_eq_decide.1 h))
    · rintro (_ | _)
      · exact ⟨Quotient.mk _ (Pi.single 0 1), by simp⟩
      · exact ⟨Quotient.mk _ 0, by simp⟩

variable [Fintype F] [DecidableEq F]

theorem partB_sum : ∑ g : GL (Fin n) F, fixed g = 2 * Fintype.card (GL (Fin n) F) := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel (GL (Fin n) F) (Fin n → F))) :=
    Fintype.ofEquiv _ orbitsEquiv.symm
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (GL (Fin n) F) (Fin n → F)
  rw [Fintype.card_congr orbitsEquiv, Fintype.card_bool] at h
  rw [← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [fixed, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.refl _)

theorem partB : (∑ g : GL (Fin n) F, (fixed g : ℚ)) / Fintype.card (GL (Fin n) F) = 2 := by
  rw [← Nat.cast_sum, partB_sum, Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-! ### Part (c) -/

/-- The number of the vectors that `m` sends to `0`. -/
def killed (m : Matrix (Fin n) (Fin n) F) : ℕ :=
  (Finset.univ.filter fun v : Fin n → F => m *ᵥ v = 0).card

omit [Fintype F] [DecidableEq F] in
/-- For `v ≠ 0` the map `m ↦ mv` is onto. -/
theorem eval_onto {v : Fin n → F} (hv : v ≠ 0) (w : Fin n → F) :
    ∃ m : Matrix (Fin n) (Fin n) F, m *ᵥ v = w := by
  obtain ⟨b, hb⟩ := basis_from hv
  -- A linear map may take any value on the basis vector `v`.
  refine ⟨LinearMap.toMatrix' (b.constr F fun _ => w), ?_⟩
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix', ← hb, Basis.constr_basis]

/-- The map `m ↦ mv`. -/
def eval (v : Fin n → F) : Matrix (Fin n) (Fin n) F →+ (Fin n → F) where
  toFun m := m *ᵥ v
  map_zero' := zero_mulVec v
  map_add' a b := add_mulVec a b v

/-- For `v ≠ 0` each vector `w` is the value `mv` for equally many `m`. -/
theorem equally_often {v : Fin n → F} (hv : v ≠ 0) (w : Fin n → F) :
    (Finset.univ.filter fun m : Matrix (Fin n) (Fin n) F => m *ᵥ v = w).card =
      (Finset.univ.filter fun m : Matrix (Fin n) (Fin n) F => m *ᵥ v = 0).card :=
  AddMonoidHom.card_fiber_eq_of_mem_range (eval v) (eval_onto hv w) (eval_onto hv 0)

/-- For `v ≠ 0` the share of the matrices with `mv = 0` is `q⁻ⁿ`. -/
theorem share {v : Fin n → F} (hv : v ≠ 0) :
    ((Finset.univ.filter fun m : Matrix (Fin n) (Fin n) F => m *ᵥ v = 0).card : ℚ) /
      Fintype.card (Matrix (Fin n) (Fin n) F) = ((Fintype.card F : ℚ) ^ n)⁻¹ := by
  have h : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ n *
      (Finset.univ.filter fun m : Matrix (Fin n) (Fin n) F => m *ᵥ v = 0).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun m => m *ᵥ v)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.sum_congr rfl fun w _ => equally_often hv w]
    simp
  have hM : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (Fintype.card F : ℚ) ^ n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [div_eq_iff hM, h, Nat.cast_mul, Nat.cast_pow, inv_mul_cancel_left₀ hq]

theorem partC : (∑ m : Matrix (Fin n) (Fin n) F, (killed m : ℚ)) /
    Fintype.card (Matrix (Fin n) (Fin n) F) = 2 - ((Fintype.card F : ℚ) ^ n)⁻¹ := by
  -- Count the pairs `(m, v)` with `mv = 0` by the vectors.
  have swap : ∑ m : Matrix (Fin n) (Fin n) F, (killed m : ℚ) = ∑ v : Fin n → F,
      ((Finset.univ.filter fun m : Matrix (Fin n) (Fin n) F => m *ᵥ v = 0).card : ℚ) := by
    simp only [killed, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hM : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (Fintype.card F : ℚ) ^ n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have zero : ((Finset.univ.filter fun m : Matrix (Fin n) (Fin n) F =>
      m *ᵥ (0 : Fin n → F) = 0).card : ℚ) / Fintype.card (Matrix (Fin n) (Fin n) F) = 1 := by
    simp only [mulVec_zero, Finset.filter_true, Finset.card_univ]
    exact div_self hM
  rw [swap, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → F)), zero,
    Finset.sum_congr rfl fun v hv => share (Finset.ne_of_mem_erase hv), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_one]
  field_simp
  ring

end General

/-- Certifies `x.grp.invertible.two-vectors-on-average.solution`: parts (a), (b) and (c). -/
theorem solution :
    ((∀ s : Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0}, ∃! g : G₂, ∀ v, g.1 *ᵥ v.1 = (s v).1) ∧
      fixed (1 : G₂) = 4 ∧
      (Finset.univ.filter fun g : G₂ => g ≠ 1 ∧ g ^ 2 = 1).card = 3 ∧
      (∀ g : G₂, g ≠ 1 ∧ g ^ 2 = 1 → fixed g = 2) ∧
      (Finset.univ.filter fun g : G₂ => g ≠ 1 ∧ g ^ 3 = 1).card = 2 ∧
      (∀ g : G₂, g ≠ 1 ∧ g ^ 3 = 1 → fixed g = 1) ∧
      Fintype.card G₂ = 6 ∧ (∑ g : G₂, (fixed g : ℚ)) / Fintype.card G₂ = 2) ∧
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) [NeZero n],
      (∑ g : GL (Fin n) F, (fixed g : ℚ)) / Fintype.card (GL (Fin n) F) = 2 ∧
      (∑ m : Matrix (Fin n) (Fin n) F, (killed m : ℚ)) /
        Fintype.card (Matrix (Fin n) (Fin n) F) = 2 - ((Fintype.card F : ℚ) ^ n)⁻¹ := by
  refine ⟨?_, fun F _ _ _ n _ => ⟨partB, partC⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := table
  refine ⟨all_permutations, h1, h2, h3, h4, h5, h6, ?_⟩
  -- The sum is `4 + 3 · 2 + 2 · 1 = 12`.
  rw [← Nat.cast_sum, h7, h6]
  norm_num

end Arche.Lessons.Next.N11Invertible.TwoVectors
