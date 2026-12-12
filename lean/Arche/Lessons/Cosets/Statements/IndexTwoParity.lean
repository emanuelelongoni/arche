import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexTwoParity

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem chooseOutside (H : Subgroup G) (proper : H ≠ ⊤) : ∃ a : G, a ∉ H := by
  by_contra! h
  exact proper (eq_top_iff.mpr fun x _ => h x)

private theorem indexTwoProper (H : Subgroup G) (idx : H.index = 2) : H ≠ ⊤ := by
  intro eq
  rw [eq, index_top] at idx
  omega

abbrev ParitySign := Multiplicative (ZMod 2)

def signMinus : ParitySign := Multiplicative.ofAdd 1

private theorem signsExhaust : ∀ s : ParitySign, s = 1 ∨ s = signMinus := by decide

private theorem signsDistinct : signMinus ≠ (1 : ParitySign) := by decide

private theorem signMinusSquare : signMinus * signMinus = 1 := by decide

noncomputable def indexTwoParityMap (H : Subgroup G) (idx : H.index = 2) : G →* ParitySign := by
  classical
  refine { toFun := fun x => if x ∈ H then 1 else signMinus
           map_one' := by simp
           map_mul' := ?_ }
  intro a b
  have rule := mul_mem_iff_of_index_two (a := a) (b := b) idx
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
    simp_all [signMinusSquare]

@[simp] theorem indexTwoParityMapOneIff (H : Subgroup G) (idx : H.index = 2) (x : G) :
    indexTwoParityMap H idx x = 1 ↔ x ∈ H := by
  classical
  by_cases hx : x ∈ H <;> simp [indexTwoParityMap, hx, signsDistinct]

private theorem indexTwoParityMapMinusIff (H : Subgroup G) (idx : H.index = 2) (x : G) :
    indexTwoParityMap H idx x = signMinus ↔ x ∉ H := by
  classical
  by_cases hx : x ∈ H <;> simp [indexTwoParityMap, hx, signsDistinct.symm]

private theorem indexTwoParityMapKernel (H : Subgroup G) (idx : H.index = 2) :
    (indexTwoParityMap H idx).ker = H := by
  ext x
  exact indexTwoParityMapOneIff H idx x

private theorem indexTwoParityMapSurjective (H : Subgroup G) (idx : H.index = 2) :
    Function.Surjective (indexTwoParityMap H idx) := by
  obtain ⟨a, ha⟩ := chooseOutside H (indexTwoProper H idx)
  intro x
  rcases signsExhaust x with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨a, (indexTwoParityMapMinusIff H idx a).mpr ha⟩

private theorem ontoSignKernelIndexByTwoCosets (f : G →* ParitySign) (onto : Function.Surjective f) :
    f.ker.index = 2 := by
  obtain ⟨a, ha⟩ := onto signMinus
  let K := f.ker
  let label : Bool → G ⧸ K := fun b => if b then (a : G ⧸ K) else ((1 : G) : G ⧸ K)
  have different : (a : G ⧸ K) ≠ ((1 : G) : G ⧸ K) := by
    intro eq
    have mem : a ∈ K := by simpa using QuotientGroup.eq.mp eq.symm
    exact signsDistinct (ha.symm.trans (MonoidHom.mem_ker.mp mem))
  have inj : Function.Injective label := by
    intro x y eq
    cases x <;> cases y
    · rfl
    · exact (different eq.symm).elim
    · exact (different eq).elim
    · rfl
  have surj : Function.Surjective label := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rcases signsExhaust (f x) with hx | hx
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      change f (1⁻¹ * x) = 1
      simpa using hx
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      change f (a⁻¹ * x) = 1
      rw [map_mul, map_inv, ha, hx, inv_mul_cancel]
  exact (Nat.card_congr (Equiv.ofBijective label ⟨inj, surj⟩)).symm.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

private theorem ontoSignIsKernelParity (f : G →* ParitySign) (onto : Function.Surjective f) :
    f = indexTwoParityMap f.ker (ontoSignKernelIndexByTwoCosets f onto) := by
  ext x
  rcases signsExhaust (f x) with hx | hx
  · exact hx.trans ((indexTwoParityMapOneIff f.ker (ontoSignKernelIndexByTwoCosets f onto) x).mpr hx).symm
  · refine hx.trans ((indexTwoParityMapMinusIff f.ker (ontoSignKernelIndexByTwoCosets f onto) x).mpr ?_).symm
    exact fun h => signsDistinct (hx.symm.trans (MonoidHom.mem_ker.mp h))

private theorem indexTwoParityOfList (H : Subgroup G) (idx : H.index = 2) (l : List G) :
    letI := Classical.decPred (fun g : G => g ∉ H)
    l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H)) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, mul_mem_iff_of_index_two idx, List.countP_cons]
    by_cases ha : a ∈ H
    · simp [ha, ih]
    · simp [ha, ih, Nat.even_add_one]

private noncomputable def indexTwoSubgroupsEquivOntoParityMaps :
    {H : Subgroup G // H.index = 2} ≃ {f : G →* ParitySign // Function.Surjective f} where
  toFun H := ⟨indexTwoParityMap H.val H.property, indexTwoParityMapSurjective H.val H.property⟩
  invFun f := ⟨f.val.ker, ontoSignKernelIndexByTwoCosets f.val f.property⟩
  left_inv H := Subtype.ext (indexTwoParityMapKernel H.val H.property)
  right_inv f := Subtype.ext (ontoSignIsKernelParity f.val f.property).symm

/-- Source: grp.cosets.index-two-parity. -/
theorem indexTwoParity :
    (∀ (H : Subgroup G), H.index = 2 →
      (∀ a : G, a⁻¹ ∈ H ↔ a ∈ H) ∧
      (∀ a b : G, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H)) ∧
      (∀ l : List G, letI := Classical.decPred (fun g : G => g ∉ H)
        l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H))) ∧
      (∃ f : G →* ParitySign, Function.Surjective f ∧ f.ker = H ∧
        ∀ x, (f x = 1 ↔ x ∈ H) ∧ (f x = signMinus ↔ x ∉ H))) ∧
    (∀ f : G →* ParitySign, Function.Surjective f →
      f.ker.index = 2 ∧ ∃ h : f.ker.index = 2, f = indexTwoParityMap f.ker h) ∧
    (∃ e : {H : Subgroup G // H.index = 2} ≃ {f : G →* ParitySign // Function.Surjective f},
      (∀ H, (e H).val = indexTwoParityMap H.val H.property) ∧
      (∀ f, (e.symm f).val = f.val.ker)) := by
  refine ⟨fun H idx => ?_, fun f onto => ?_, ?_⟩
  · exact ⟨fun a => H.inv_mem_iff, fun _ _ => mul_mem_iff_of_index_two idx,
      indexTwoParityOfList H idx, indexTwoParityMap H idx, indexTwoParityMapSurjective H idx,
      indexTwoParityMapKernel H idx, fun x => ⟨indexTwoParityMapOneIff H idx x,
        indexTwoParityMapMinusIff H idx x⟩⟩
  · exact ⟨ontoSignKernelIndexByTwoCosets f onto, _, ontoSignIsKernelParity f onto⟩
  · exact ⟨indexTwoSubgroupsEquivOntoParityMaps, fun _ => rfl, fun _ => rfl⟩

end Arche.Lessons.Cosets.Statements.IndexTwoParity
