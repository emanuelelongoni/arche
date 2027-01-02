import Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Torsion

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Sum
open Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Torsion
open scoped DirectSum

noncomputable def coordinates : T ≃+ ⨁ p : Nat.Primes, ZMod p.val where
  toFun x := by
    have h := (finite_support x.val).mp x.property
    exact ⟨x.val,Trunc.mk ⟨h.toFinset.val,fun p =>
      (em (x.val p = 0)).symm.imp_left fun hp => h.mem_toFinset.mpr hp⟩⟩
  invFun y := ⟨fun p => y p,(finite_support _).mpr (DFinsupp.finite_support y)⟩
  left_inv _ := rfl
  right_inv _ := DirectSum.ext fun _ => rfl
  map_add' _ _ := DirectSum.ext fun _ => rfl

theorem sum : Nonempty (T ≃+ ⨁ p : Nat.Primes, ZMod p.val) ∧
    ∀ p : Nat.Primes, IsAddCyclic (ZMod p.val) :=
  ⟨⟨coordinates⟩,fun _ => inferInstance⟩

end Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Sum
