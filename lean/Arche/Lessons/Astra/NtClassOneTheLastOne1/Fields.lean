import Arche.Lessons.Astra.NtClassOneTheLastOne1.Radicals
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Cubic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Fields
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open IntermediateField Polynomial Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences Arche.Lessons.Astra.NtClassOneTheLastOne1.Radicals

variable {p : ℕ} {a b c t w : ℂ} {n : ℤ}

abbrev RootField (p : ℕ) (t : ℂ) := IntermediateField.adjoin (quad p) ({t} : Set ℂ)
abbrev Values (p : ℕ) (a b c : ℂ) := IntermediateField.adjoin (quad p) ({a,b,c} : Set ℂ)

theorem quad_rank (h : PrimeData p) : Module.finrank ℚ (quad p) = 2 := by
  let f : ℚ[X] := X^2 + C (p:ℚ)
  have hd : f.natDegree = 2 := by unfold f;compute_degree!
  have hm : f.Monic := by unfold f;monicity!
  have hr : aeval (delta p) f = 0 := by simp [f,delta_sq]
  have hi : Irreducible f := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd];decide) fun q hq => ?_
    have he : q^2+(p:ℚ) = 0 := by simpa [f,IsRoot] using hq
    have hp : (0:ℚ) < p := by exact_mod_cast h.prime.pos
    nlinarith [sq_nonneg q]
  have hx : IsIntegral ℚ (delta p) := ⟨f,hm,hr⟩
  rw [quad,adjoin.finrank hx,← minpoly.eq_of_irreducible_of_monic hi hr hm,hd]

/-- A root in K would have degree three over ℚ and divide a two-dimensional
extension. This proves irreducibility over K without any disjointness
assumption. -/
theorem irr (h : PrimeData p) (hj : (n:ℝ) < -15^3) :
    Irreducible (cubic (R := ↥(quad p)) n) := by
  have hd : (cubic (R := ↥(quad p)) n).natDegree = 3 := by unfold cubic;compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd];decide) fun q hq => ?_
  have hroot : (q-16)^3 = (n:quad p)*q := by simpa [IsRoot,cubic,sub_eq_zero] using hq
  have he : aeval q (cubic (R := ℚ) n) = 0 := by
    simp [cubic, hroot, map_ofNat]
  have hm := minpoly.eq_of_irreducible_of_monic (Cubic.irreducible hj) he (Cubic.monic ℚ n)
  have hd := quad_rank h
  let _ := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank ℚ (quad p) by omega)
  have hh := minpoly.natDegree_le (A := ℚ) q
  rw [← hm,Cubic.degree,hd] at hh
  omega

lemma aeval_root (p : ℕ) (he : (t-16)^3 = (n:ℂ)*t) :
    aeval t (cubic (R := ↥(quad p)) n) = 0 := by
  simp [cubic,map_ofNat,he]

lemma minpoly_root (h : PrimeData p) (hj : (n:ℝ) < -15^3) (he : (t-16)^3 = (n:ℂ)*t) :
    minpoly (quad p) t = cubic n :=
  (minpoly.eq_of_irreducible_of_monic (irr h hj) (aeval_root p he) (Cubic.monic _ n)).symm

lemma integral_root (p : ℕ) (he : (t-16)^3 = (n:ℂ)*t) : IsIntegral (quad p) t :=
  ⟨_,Cubic.monic _ n,aeval_root p he⟩

theorem rank (h : PrimeData p) (hj : (n:ℝ) < -15^3) (he : (t-16)^3 = (n:ℂ)*t) :
    Module.finrank (quad p) (RootField p t) = 3 := by
  rw [RootField, adjoin.finrank (integral_root p he), minpoly_root h hj he]
  unfold cubic
  compute_degree!

lemma mem_fixed (h : Fixed (om p) t w) : w ∈ RootField p t := by
  have hm : om p ∈ quad p := by
    rw [om]
    exact (quad p).div_mem (add_mem (one_mem _) (mem_adjoin_simple_self ℚ (delta p))) (ofNat_mem _ 2)
  have ho : om p ∈ RootField p t := (RootField p t).algebraMap_mem ⟨_,hm⟩
  have ht : t ∈ RootField p t := mem_adjoin_simple_self _ _
  obtain ⟨x,hx⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed
    (K := ↥(RootField p t)) w).mpr (fun σ => h σ.toRingEquiv (σ.commutes ⟨_,ho⟩) (σ.commutes ⟨_,ht⟩))
  exact hx ▸ x.property

lemma fixes_adjoin {F : Type*} [Field F] [Algebra F ℂ] (σ : Sym) {S : Set ℂ}
    (base : ∀ a : F, σ (algebraMap F ℂ a) = algebraMap F ℂ a)
    (gens : ∀ z ∈ S, σ z = z) (hw : w ∈ IntermediateField.adjoin F S) : σ w = w := by
  induction hw using IntermediateField.adjoin_induction with
  | mem z hz => exact gens z hz
  | algebraMap a => exact base a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]

lemma fixed_mem (h : w ∈ RootField p t) : Fixed (om p) t w := by
  intro σ ho ht
  have hd : σ (delta p) = delta p := by
    rw [om,map_div₀,map_add,map_one,map_ofNat] at ho
    linear_combination 2*ho
  apply fixes_adjoin σ _ _ h
  · intro x
    exact fixes_adjoin (F := ℚ) σ (fun q => by simp)
      (by rintro _ (rfl : _ = delta p); exact hd) x.property
  · rintro _ (rfl : _ = t); exact ht

/-- M = K(e₁,e₂,e₃) equals the field of the marked root. -/
theorem values_eq (ht : t = mark a b c) (ha : Fixed (om p) t a)
    (hb : Fixed (om p) t b) (hc : Fixed (om p) t c) : Values p a b c = RootField p t := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_fixed ha
    · exact mem_fixed hb
    · exact mem_fixed hc
  · apply IntermediateField.adjoin_le_iff.mpr
    apply singleton_subset_iff.mpr
    let V := Values p a b c
    have ea : a ∈ V := IntermediateField.subset_adjoin _ _ (by simp)
    have eb : b ∈ V := IntermediateField.subset_adjoin _ _ (by simp)
    have ec : c ∈ V := IntermediateField.subset_adjoin _ _ (by simp)
    rw [ht,mark]
    exact V.div_mem (V.mul_mem (ofNat_mem V 16) (V.pow_mem (V.sub_mem eb ec) 2))
      (V.mul_mem (V.sub_mem ec ea) (V.sub_mem ea eb))
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Fields

