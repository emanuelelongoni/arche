import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.Tactic

/-! Common definitions for the lessons on depth: annihilators of elements, associated prime
ideals, regular sequences with members in the maximal ideal, depth and dimension. -/

namespace Arche.Lessons.Depth.Shared

open IsLocalRing RingTheory.Sequence Pointwise

section Annihilators
variable (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The annihilator `{a : a z = 0}` of one element. -/
def ann (z : M) : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M z)

variable {R} in
@[simp] lemma mem_ann {z : M} {a : R} : a ∈ ann R z ↔ a • z = 0 := by
  simp [ann]

variable (M) in
/-- The associated prime ideals: the prime ideals of the form `ann z`. -/
def Ass : Set (Ideal R) := {P | P.IsPrime ∧ ∃ z : M, P = ann R z}

variable (M) in
/-- Over a Noetherian ring this is the set of associated primes of Mathlib. -/
lemma ass_eq [IsNoetherianRing R] : Ass R M = associatedPrimes R M := by
  ext P
  have h (z : M) : ann R z = (⊥ : Submodule R M).colon {z} := by
    ext a; simp [Submodule.mem_colon_singleton]
  simp only [Ass, Set.mem_ofPred, h]
  exact Submodule.isAssociatedPrime_iff.symm

variable {R} in
/-- A regular element kills no element other than zero. -/
lemma regular_iff {a : R} : IsSMulRegular M a ↔ ∀ z : M, a • z = 0 → z = 0 :=
  isSMulRegular_iff_right_eq_zero_of_smul

variable {R} in
lemma not_regular_iff {a : R} : ¬ IsSMulRegular M a ↔ ∃ z : M, z ≠ 0 ∧ a • z = 0 := by
  rw [regular_iff]; push Not
  exact exists_congr fun z => and_comm

end Annihilators

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The dimension of a module: the Krull dimension of `R/ann M`. -/
noncomputable def dim : WithBot ℕ∞ := ringKrullDim (R ⧸ Module.annihilator R M)

variable [IsLocalRing R]

/-- A regular sequence on `M` whose members are in the maximal ideal: each member is regular on
the quotient of `M` by the earlier ones. -/
def RegularIn (rs : List R) : Prop := IsWeaklyRegular M rs ∧ ∀ r ∈ rs, r ∈ maximalIdeal R

/-- It is maximal if no further element of the maximal ideal extends it. -/
def MaximalIn (rs : List R) : Prop :=
  RegularIn R M rs ∧ ∀ y ∈ maximalIdeal R, ¬ RegularIn R M (rs ++ [y])

/-- The common length of the maximal regular sequences. The lesson on depth proves that all of
them have the same length; the least length is used only to have a definition. -/
noncomputable def depth : ℕ := sInf {n | ∃ rs, MaximalIn R M rs ∧ rs.length = n}

/-- Cohen-Macaulay modules. -/
def CohenMacaulay : Prop := (depth R M : WithBot ℕ∞) = dim R M

variable {R M}

/-- A finitely generated module `N` with `N = xN` is zero (Nakayama). -/
lemma nakayama {x : R} (hx : x ∈ maximalIdeal R) (N : Submodule R M) (fg : N.FG)
    (h : ∀ z ∈ N, ∃ w ∈ N, z = x • w) : N = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) N fg ?_
    (ringJacobson_eq_maximalIdeal R).ge
  intro z hz
  obtain ⟨w, hw, rfl⟩ := h z hz
  exact Submodule.smul_mem_smul hx hw

lemma quotient_nontrivial [Module.Finite R M] [Nontrivial M] {x : R} (hx : x ∈ maximalIdeal R) :
    Nontrivial (QuotSMulTop x M) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  refine (bot_ne_top (α := Submodule R M)) (nakayama hx ⊤ Module.Finite.fg_top fun z _ => ?_).symm
  have : z ∈ x • (⊤ : Submodule R M) := h.ge trivial
  obtain ⟨w, hw, e⟩ := this
  exact ⟨w, hw, e.symm⟩

omit [IsLocalRing R] in
variable (M) in
lemma mk_eq_zero {x : R} {z : M} :
    (Submodule.Quotient.mk z : QuotSMulTop x M) = 0 ↔ ∃ w, z = x • w := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

lemma regularIn_cons {x : R} {rs : List R} : RegularIn R M (x :: rs) ↔
    x ∈ maximalIdeal R ∧ IsSMulRegular M x ∧ RegularIn R (QuotSMulTop x M) rs := by
  simp only [RegularIn, isWeaklyRegular_cons_iff, List.mem_cons, forall_eq_or_imp]
  tauto

lemma maximalIn_cons {x : R} {rs : List R} : MaximalIn R M (x :: rs) ↔
    x ∈ maximalIdeal R ∧ IsSMulRegular M x ∧ MaximalIn R (QuotSMulTop x M) rs := by
  simp only [MaximalIn, List.cons_append, regularIn_cons]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, c, fun y hy h => d y hy ⟨a, b, h⟩⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c⟩, fun y hy h => d y hy h.2.2⟩

lemma maximalIn_nil : MaximalIn R M [] ↔ ∀ y ∈ maximalIdeal R, ¬ IsSMulRegular M y := by
  have : RegularIn R M ([] : List R) := ⟨.nil R M, by simp⟩
  simp only [MaximalIn, this, true_and, List.nil_append, regularIn_cons]
  refine forall₂_congr fun y hy => not_congr ⟨fun h => h.2.1, fun h => ⟨hy, h, .nil R _, by simp⟩⟩

section Congruence
variable {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)

include e

omit [IsLocalRing R] in
lemma ass_congr : Ass R M = Ass R N := by
  have h (z : M) : ann R z = ann R (e z) := by
    ext a; rw [mem_ann, mem_ann, ← map_smul, e.map_eq_zero_iff]
  ext P
  refine and_congr_right fun _ => ⟨fun ⟨z, hz⟩ => ⟨e z, hz.trans (h z)⟩, fun ⟨z, hz⟩ =>
    ⟨e.symm z, by rw [h, e.apply_symm_apply, hz]⟩⟩

omit [IsLocalRing R] in
lemma dim_congr : dim R M = dim R N := by
  rw [dim, dim, e.annihilator_eq]

lemma maximalIn_congr (rs : List R) : MaximalIn R M rs ↔ MaximalIn R N rs := by
  simp only [MaximalIn, RegularIn, e.isWeaklyRegular_congr]

lemma depth_congr : depth R M = depth R N := by
  simp only [depth, maximalIn_congr e]

lemma cohenMacaulay_congr : CohenMacaulay R M ↔ CohenMacaulay R N := by
  rw [CohenMacaulay, CohenMacaulay, depth_congr e, dim_congr e]

end Congruence

end Arche.Lessons.Depth.Shared
