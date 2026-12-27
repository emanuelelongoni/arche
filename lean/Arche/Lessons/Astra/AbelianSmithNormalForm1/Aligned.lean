import Arche.Lessons.ModulesPid.Smith

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Aligned
open Module

theorem subgroup {F : Type*} [AddCommGroup F] {n : ℕ} (b : Basis (Fin n) ℤ F)
    (H : AddSubgroup F) :
    ∃ k ≤ n, Nonempty (Basis (Fin k) ℤ H) ∧ finrank ℤ H = k := by
  let N := H.toIntSubmodule
  obtain ⟨k,h,_,c,_,_⟩ := Arche.Lessons.ModulesPid.Smith.adapted b N.subtype N.subtype_injective
  exact ⟨k,h,⟨c⟩,(finrank_eq_card_basis c).trans (Fintype.card_fin k)⟩


open Submodule

def Generated (G : Type*) [AddCommGroup G] (n : ℕ) : Prop :=
  ∃ x : Fin n → G, span ℤ (Set.range x) = ⊤

lemma pullBack {G : Type*} [AddCommGroup G] {n : ℕ} (h : Generated G n)
    (H : AddSubgroup G) : Generated H n := by
  obtain ⟨x,hx⟩ := h
  let φ := Fintype.linearCombination ℤ x
  have onto : Function.Surjective φ := LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination ℤ x).trans hx)
  let K := H.toIntSubmodule.comap φ
  let p : K →ₗ[ℤ] H.toIntSubmodule := (φ.comp K.subtype).codRestrict H.toIntSubmodule
    (fun z => z.property)
  have ps : Function.Surjective p := by
    intro y
    obtain ⟨v,hv⟩ := onto y.val
    exact ⟨⟨v, show φ v ∈ H.toIntSubmodule by rw [hv]; exact y.property⟩, Subtype.ext hv⟩
  obtain ⟨k,hk,_,b,_,_⟩ := Arche.Lessons.ModulesPid.Smith.adapted
    (Pi.basisFun ℤ (Fin n)) K.subtype K.subtype_injective
  let y (i : Fin n) : H.toIntSubmodule := if h : i.val < k then p (b ⟨i.val,h⟩) else 0
  have inc : p '' Set.range b ⊆ Set.range y := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨Fin.castLE hk i, by simp [y,i.isLt]⟩
  have full := span_mono (R := ℤ) inc
  rw [← map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top.mpr ps] at full
  exact ⟨y,top_unique full⟩

theorem generated {G : Type*} [AddCommGroup G] {n : ℕ} (h : Generated G n)
    (H : AddSubgroup G) :
    Generated H n ∧ ∃ k ≤ n, Generated H k ∧ (∀ j, Generated H j → k ≤ j) ∧ ∀ m, Generated G m → k ≤ m := by
  classical
  have ex : ∃ k, Generated H k := ⟨n,pullBack h H⟩
  exact ⟨pullBack h H, Nat.find ex, Nat.find_min' ex (pullBack h H), Nat.find_spec ex,
    fun _ hj => Nat.find_min' ex hj,
    fun _ hm => Nat.find_min' ex (pullBack hm H)⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Aligned
