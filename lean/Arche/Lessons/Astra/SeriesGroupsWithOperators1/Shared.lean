import Mathlib
import Arche.Lessons.GroupSeries.Defs

namespace Arche.Lessons.Astra.SeriesGroupsWithOperators1.Shared

open Arche.Lessons.GroupSeries.Defs Multiplicative

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

def scalar (r : R) : Multiplicative M →* Multiplicative M where
  toFun x := ofAdd (r • x.toAdd)
  map_one' := congrArg ofAdd (smul_zero r)
  map_mul' x y := congrArg ofAdd (smul_add r x.toAdd y.toAdd)

variable {R M}
def groupOf (N : Submodule R M) := AddSubgroup.toSubgroup N.toAddSubgroup

lemma admissible (N : Submodule R M) : Admissible (scalar R M) (groupOf N) :=
  fun r x hx => N.smul_mem r (show x.toAdd ∈ N from hx)

def moduleOf (H : Subgroup (Multiplicative M)) (h : Admissible (scalar R M) H) :
    Submodule R M where
  __ := Subgroup.toAddSubgroup' H
  smul_mem' r x hx := h r (ofAdd x) hx

theorem modules (R M D : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup D] [Module R D] :
    (∀ H : Subgroup (Multiplicative M), Admissible (scalar R M) H ↔
      ∃ N : Submodule R M, groupOf N = H) ∧
    (∀ f : M →+ D, (∀ (r : R) (x : M), f (r • x) = r • f x) ↔
      ∃ F : M →ₗ[R] D, F.toAddMonoidHom = f) ∧
    (∀ N : Submodule R M, Function.Surjective N.mkQ ∧ LinearMap.ker N.mkQ = N ∧
      ∀ r : R, ∀ x : M, scalar R (M ⧸ N) r (ofAdd (N.mkQ x)) =
        ofAdd (N.mkQ ((scalar R M r (ofAdd x)).toAdd))) := by
  refine ⟨fun H => ⟨fun h => ⟨moduleOf H h,rfl⟩,?_⟩,fun f => ⟨fun h => ?_,?_⟩,
    fun N => ⟨N.mkQ_surjective,N.ker_mkQ,fun r x => rfl⟩⟩
  · rintro ⟨N,rfl⟩
    exact admissible N
  · exact ⟨{ f with map_smul' := h },rfl⟩
  · rintro ⟨F,rfl⟩ r x
    exact F.map_smul r x

end Arche.Lessons.Astra.SeriesGroupsWithOperators1.Shared
