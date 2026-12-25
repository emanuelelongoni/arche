import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeInner
open Finset Module
open scoped ComplexConjugate ComplexOrder

variable {F V : Type*} [RCLike F] [AddCommGroup V] [Module F V]

/-- An inner product as in the text: linear in the first argument, conjugate symmetric, and `⟨v, v⟩` is a
positive real number for `v ≠ 0`. (In the order of `F` that is used here `0 < z` says that `z` is real and
positive.) -/
structure IsInner (B : V → V → F) : Prop where
  add : ∀ u u' v, B (u + u') v = B u v + B u' v
  smul : ∀ (c : F) u v, B (c • u) v = c * B u v
  symm : ∀ u v, B v u = conj (B u v)
  pos : ∀ v, v ≠ 0 → 0 < B v v

/-- The first quoted fact: declare a basis orthonormal. -/
lemma exists_inner [FiniteDimensional F V] : ∃ B : V → V → F, IsInner B := by
  let b := finBasis F V
  refine ⟨fun u v => ∑ i, b.repr u i * conj (b.repr v i), ?_, ?_, ?_, ?_⟩
  · intro u u' v
    simp [add_mul, sum_add_distrib]
  · intro c u v
    simp [mul_sum, mul_assoc]
  · intro u v
    simp [mul_comm]
  · intro v hv
    have term (i) : 0 ≤ b.repr v i * conj (b.repr v i) := by
      rw [RCLike.mul_conj]; positivity
    refine lt_of_le_of_ne (sum_nonneg fun i _ => term i) fun e => hv ?_
    refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_)
    have := (sum_eq_zero_iff_of_nonneg fun i _ => term i).mp e.symm i (mem_univ i)
    simpa using this

/-- The second quoted fact: `V = W ⊕ W^⊥` in finite dimension. It is Mathlib's, for the inner product with
the arguments exchanged. -/
lemma perp [FiniteDimensional F V] {B : V → V → F} (hB : IsInner B) (W : Submodule F V) :
    ∃ U : Submodule F V, (∀ u, u ∈ U ↔ ∀ w ∈ W, B u w = 0) ∧ IsCompl W U := by
  have zero (v : V) : B 0 v = 0 := by simpa using hB.smul 0 0 v
  let core : InnerProductSpace.Core F V :=
    { inner := fun u v => B v u
      conj_inner_symm := fun u v => (hB.symm u v).symm
      re_inner_nonneg := fun v => by
        by_cases h : v = 0
        · rw [h, zero]; simp
        · exact (RCLike.pos_iff.mp (hB.pos v h)).1.le
      add_left := fun u v w => by
        rw [hB.symm (u + v), hB.add, map_add, ← hB.symm, ← hB.symm]
      smul_left := fun u v c => by
        rw [hB.symm (c • u), hB.smul, map_mul, ← hB.symm]
      definite := fun v h => by
        by_contra ne
        exact (hB.pos v ne).ne' h }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace F V := .ofCore core.toCore
  exact ⟨Wᗮ, fun u => Submodule.mem_orthogonal W u, W.isCompl_orthogonal⟩

variable {G : Type*} [Group G] [Fintype G]

/-- Step 1: the sum of the translates of `B`. -/
def total (ρ : Representation F G V) (B : V → V → F) (u v : V) : F := ∑ g, B (ρ g u) (ρ g v)

/-- Step 2: the sum is an inner product. -/
lemma total_inner (ρ : Representation F G V) {B : V → V → F} (hB : IsInner B) : IsInner (total ρ B) where
  add u u' v := by simp [total, hB.add, sum_add_distrib]
  smul c u v := by simp [total, hB.smul, mul_sum]
  symm u v := by
    unfold total
    rw [map_sum]
    exact sum_congr rfl fun g _ => hB.symm _ _
  pos v hv := sum_pos (fun g _ => hB.pos _ fun e => hv (by
    rw [← ρ.inv_self_apply g v, e, map_zero])) univ_nonempty

/-- Step 3: the group preserves the sum, by the substitution `k = gh`. -/
lemma total_preserved (ρ : Representation F G V) (B : V → V → F) (h : G) (u v : V) :
    total ρ B (ρ h u) (ρ h v) = total ρ B u v := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.mulRight h) fun k => B (ρ k u) (ρ k v)]
  exact sum_congr rfl fun g _ => by simp

/-- Certifies `grp.extensions.maschke.proof-average-an-inner-product`. Here `F` is `ℝ` or `ℂ`. There is an
inner product preserved by the group, and for every such inner product the perpendicular of an invariant
subspace `W` is an invariant complement of `W`; so `W` has an invariant complement. -/
theorem maschke_inner {G : Type*} [Group G] [Finite G] [FiniteDimensional F V]
    (ρ : Representation F G V) :
    (∃ B : V → V → F, IsInner B ∧ ∀ g u v, B (ρ g u) (ρ g v) = B u v) ∧
    (∀ B : V → V → F, IsInner B → (∀ g u v, B (ρ g u) (ρ g v) = B u v) →
      ∀ W : Submodule F V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) →
        ∃ U : Submodule F V, (∀ u, u ∈ U ↔ ∀ w ∈ W, B u w = 0) ∧
          (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ IsCompl W U) ∧
    ∀ W : Submodule F V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) →
      ∃ U : Submodule F V, (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ IsCompl W U := by
  have := Fintype.ofFinite G
  have first : ∃ B : V → V → F, IsInner B ∧ ∀ g u v, B (ρ g u) (ρ g v) = B u v := by
    obtain ⟨B, hB⟩ := exists_inner (F := F) (V := V)
    exact ⟨total ρ B, total_inner ρ hB, total_preserved ρ B⟩
  have second (B : V → V → F) (hB : IsInner B) (pres : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
      (W : Submodule F V) (inv : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
      ∃ U : Submodule F V, (∀ u, u ∈ U ↔ ∀ w ∈ W, B u w = 0) ∧
        (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ IsCompl W U := by
    obtain ⟨U, hU, compl⟩ := perp hB W
    refine ⟨U, hU, fun h u hu => (hU _).mpr fun w hw => ?_, compl⟩
    rw [← pres h⁻¹, ρ.inv_self_apply]
    exact (hU u).mp hu _ (inv h⁻¹ w hw)
  refine ⟨first, second, fun W inv => ?_⟩
  obtain ⟨B, hB, pres⟩ := first
  obtain ⟨U, -, h⟩ := second B hB pres W inv
  exact ⟨U, h⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeInner
