import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.BigOperators

noncomputable section
namespace Arche.Lessons.TowerBasisArbitrary
open Module Finsupp
variable {F K E I J : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
  (a : Basis I K E) (b : Basis J F K)

local notation "v" => (fun p : I × J => b (Prod.snd p) • a (Prod.fst p))

/-- fld.tower.arbitrary-bases.proof step 1. Evaluate each finite row in K. -/
def row (c : I × J →₀ F) : I →₀ K :=
  c.curry.mapRange (linearCombination F b) (map_zero _)

/-- fld.tower.arbitrary-bases.proof step 1. Only first coordinates can occur. -/
lemma row_support [DecidableEq I] (c : I × J →₀ F) :
    (row b c).support ⊆ c.support.image Prod.fst := by
  rw [← support_curry]
  exact support_mapRange

/-- fld.tower.arbitrary-bases.proof step 1. Sum each row before acting on a. -/
lemma regroup (c : I × J →₀ F) :
    (c.sum fun p r => r • v p) = (row b c).sum fun i r => r • a i := by
  rw [row, sum_mapRange_index (by simp)]
  rw [← sum_curry_index c (fun i j r => r • (b j • a i))]
  simp only [linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]

/-- fld.tower.arbitrary-bases.proof step 2. Test over K, then over F. -/
theorem independent : LinearIndependent F v := by
  apply linearIndependent_iff.mpr
  intro c hc
  rw [linearCombination_apply, regroup] at hc
  have hr := linearIndependent_iff.mp a.linearIndependent (row b c) hc
  ext ⟨i,j⟩
  have hi : linearCombination F b (c.curry i) = 0 := DFunLike.congr_fun hr i
  exact DFunLike.congr_fun (linearIndependent_iff.mp b.linearIndependent _ hi) j

/-- fld.tower.arbitrary-bases.proof step 2. Subtract the two unit families. -/
theorem distinct : Function.Injective v := by
  classical
  intro p q he
  by_contra hn
  have hz := linearIndependent_iff.mp (independent a b)
    (Finsupp.single p 1 - Finsupp.single q 1) (by simp [he])
  have := DFunLike.congr_fun hz p
  simp [hn] at this

/-- fld.tower.arbitrary-bases.proof step 3. Expand each upper coefficient. -/
def coefficients (x : E) : I × J →₀ F :=
  ((a.repr x).mapRange b.repr (map_zero _)).uncurry

omit [Algebra F E] [IsScalarTower F K E] in
/-- fld.tower.arbitrary-bases.proof step 3. The exact finite union of finite rows. -/
lemma coefficient_support [DecidableEq I] [DecidableEq J] (x : E) :
    (coefficients a b x).support = (a.repr x).support.biUnion
      fun i => (b.repr (a.repr x i)).support.image (Prod.mk i) := by
  ext ⟨i,j⟩
  simp [coefficients, Finsupp.uncurry_apply, Finset.mem_biUnion]
  exact fun h => fun hz => h (by simp [hz])

/-- fld.tower.arbitrary-bases.proof step 3. Regroup the expansion and obtain span. -/
theorem spanning :
    (∀ x, ((coefficients a b x).sum fun p r => r • v p) = x) ∧
    Submodule.span F (Set.range v) = ⊤ := by
  have hx (x : E) : ((coefficients a b x).sum fun p r => r • v p) = x := by
    rw [regroup]
    have hr : row b (coefficients a b x) = a.repr x := by
      ext i
      simp only [row, coefficients, curry_uncurry, mapRange_apply]
      exact b.linearCombination_repr (a.repr x i)
    rw [hr]
    exact a.linearCombination_repr x
  refine ⟨hx, top_unique fun x _ => ?_⟩
  rw [← hx x, Finsupp.sum]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self p))

/-- fld.tower.arbitrary-bases.proof step 4. Subtract two finite representations. -/
theorem unique_coefficients (x : E) :
    ∃! c : I × J →₀ F, (c.sum fun p r => r • v p) = x := by
  refine ⟨_, (spanning a b).1 x, fun c hc => sub_eq_zero.mp ?_⟩
  apply linearIndependent_iff.mp (independent a b)
  rw [map_sub, linearCombination_apply, linearCombination_apply, hc, (spanning a b).1 x, sub_self]

/-- fld.tower.arbitrary-bases step 4. Assemble the indexed basis and its coordinates. -/
theorem arbitrary_bases :
    Function.Injective v ∧ LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤ ∧
    (∃ d : Basis (I × J) F E, ∀ p, d p = v p) ∧
    ∀ x : E, ∃! c : I × J →₀ F, (c.sum fun p r => r • v p) = x := by
  have hs := (spanning a b).2
  exact ⟨distinct a b, independent a b, hs,
    ⟨Basis.mk (independent a b) hs.ge, Basis.mk_apply _ _⟩, unique_coefficients a b⟩
end Arche.Lessons.TowerBasisArbitrary
