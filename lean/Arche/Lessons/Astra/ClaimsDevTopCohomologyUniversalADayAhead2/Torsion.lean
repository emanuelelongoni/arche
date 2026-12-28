import Arche.Lessons.SimplicialCohomology.Universal

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Torsion

open Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology.Shared
open Arche.Lessons.SimplicialCohomology.SmallPieces
open Arche.Lessons.SimplicialCohomology.Universal

variable {V : Type} [Finite V] [DecidableEq V]

lemma cancel {A : Type} [AddCommGroup A] [IsAddTorsionFree A] (n : ℕ) (x : A)
    (hn : n ≠ 0) (hx : n • x = 0) : x = 0 :=
  (isOfFinAddOrder_iff_eq_zero x).mp
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hx⟩)

/-- The adjacent-degree calculation in the universal coefficient proof requires
only the two homology decompositions in question. -/
lemma shift (K : Complex V) (n : ℕ) {A B F T : Type}
    [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree A] [IsAddTorsionFree B]
    [AddCommGroup F] [AddCommGroup T] [Finite F] [Finite T]
    (e : H ℤ K false (n+1) ≃+ A × F) (e' : H ℤ K false (n+2) ≃+ B × T) :
    Nonempty ((chains ℤ K).HC (n+1) ≃+ B × F) := by
  obtain ⟨S⟩ := Arche.Lessons.SimplicialCohomology.SmallPieces.split (chains ℤ K)
  obtain ⟨u⟩ := S.homology n
  obtain ⟨v⟩ := S.homology (n+1)
  obtain ⟨w⟩ := S.cohomology (n+1)
  obtain ⟨_, ⟨f⟩⟩ := parts free_int cancel
    ((u.symm.toAddEquiv.trans (bridge ℤ K n).symm.toAddEquiv).trans e)
  obtain ⟨⟨b⟩, _⟩ := parts free_int cancel
    ((v.symm.toAddEquiv.trans (bridge ℤ K (n+1)).symm.toAddEquiv).trans e')
  exact ⟨w.toAddEquiv.trans (b.prodCongr f)⟩

lemma count {G A F : Type} [AddCommGroup G] [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup F] [Finite F] (e : G ≃+ A × F) :
    Nat.card {x : G // IsOfFinAddOrder x} = Nat.card F := by
  apply Nat.card_congr
  refine ⟨fun x => (e x.val).2, fun y => ⟨e.symm (0,y), ?_⟩, ?_, ?_⟩
  · apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨Nat.card F, Nat.card_pos, by rw [← map_nsmul, Prod.smul_mk, smul_zero,
      card_nsmul_eq_zero', ← Prod.mk_zero_zero, map_zero]⟩
  · intro x
    obtain ⟨n,h,hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.property
    have a := congrArg Prod.fst (congrArg e hx)
    rw [map_nsmul, map_zero] at a
    exact Subtype.ext ((AddEquiv.symm_apply_eq e).mpr (Prod.ext (cancel n _ h.ne' a).symm rfl))
  · intro y
    simp

theorem certificate (K : Complex V) (e₀ : H ℤ K false 1 ≃+ ℤ)
    (e₁ : H ℤ K false 2 ≃+ (ℤ × ℤ) × ZMod 6) (e₂ : H ℤ K false 3 ≃+ ℤ) :
    Nonempty ((chains ℤ K).HC 1 ≃+ ℤ × ℤ) ∧
    Nonempty ((chains ℤ K).HC 2 ≃+ ℤ × ZMod 6) ∧
    Nat.card {x : (chains ℤ K).HC 1 // IsOfFinAddOrder x} = 1 ∧
    Nat.card {x : (chains ℤ K).HC 2 // IsOfFinAddOrder x} = 6 := by
  let t : ℤ × ZMod 1 ≃+ ℤ := AddEquiv.prodUnique
  obtain ⟨a⟩ := shift K 0 (e₀.trans t.symm) e₁
  obtain ⟨b⟩ := shift K 1 e₁ (e₂.trans t.symm)
  exact ⟨⟨a.trans AddEquiv.prodUnique⟩, ⟨b⟩, by rw [count a, Nat.card_eq_fintype_card, ZMod.card],
    by rw [count b, Nat.card_eq_fintype_card, ZMod.card]⟩

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Torsion
