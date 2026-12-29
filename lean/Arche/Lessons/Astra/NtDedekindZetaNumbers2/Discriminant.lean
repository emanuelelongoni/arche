import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Discriminant
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField

open UniqueFactorizationMonoid

variable {f : ℤ[X]} {p : ℕ}

/-- Dropping the degree of the derivative in the residue field does not
change the resultant. Padding its degree only multiplies by powers of
the leading coefficient of the first polynomial, which is one. -/
lemma pad {F : Type*} [Field F] {g : F[X]} (h : g.Monic) :
    resultant g (derivative g) g.natDegree (g.natDegree-1) =
      resultant g (derivative g) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le g)
  rw [e,resultant_add_right_deg _ _ _ _ k le_rfl,coeff_natDegree,h.leadingCoeff,
    one_pow,one_mul]

lemma reduce {F : Type*} [Field F] (i : ℤ →+* F) (hf : f.Monic) (n : 0 < f.natDegree) :
    i f.discr ≠ 0 ↔ (f.map i).Separable := by
  have E := pad (hf.map i)
  conv_lhs at E =>
    rw [hf.natDegree_map i,derivative_map,resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp n),hf.leadingCoeff,
      map_mul,map_mul,map_pow,map_one,map_neg]
  have h : resultant (f.map i) (derivative (f.map i)) ≠ 0 ↔ (f.map i).Separable := by
    rw [Ne,resultant_eq_zero_iff,Polynomial.Separable]
    simp [(hf.map i).ne_zero]
  rw [← h,← E]
  simp

lemma discr_ne (hf : f.Monic) (n : 0 < f.natDegree) (d : distinct f) : f.discr ≠ 0 := by
  have h := (reduce (Int.castRingHom ℚ) hf n).mpr ((distinct_iff hf).mp d)
  exact fun e => h (by rw [e,map_zero])

lemma good [Fact p.Prime] (hf : f.Monic) (n : 0 < f.natDegree) :
    ¬Bad f p ↔ (reduced f p).Separable := by
  rw [← reduce (Int.castRingHom (ZMod p)) hf n,Bad,Int.coe_castRingHom,
    Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma full_iff [Fact p.Prime] (hf : f.Monic) :
    full f p ↔ (reduced f p).Separable ∧ (reduced f p).Splits := by
  let g := reduced f p
  have z : g ≠ 0 := (hf.map _).ne_zero
  have e : full f p ↔ g.roots.toFinset.card = g.natDegree := by
    have w : Nat.card {x : ZMod p // g.IsRoot x} = g.roots.toFinset.card := by
      refine Nat.subtype_card _ fun x => ?_
      rw [Multiset.mem_toFinset,mem_roots z]
    unfold full
    rw [show g.natDegree = f.natDegree from hf.natDegree_map _,← w]
  rw [e]
  constructor
  · intro h
    have c := le_antisymm (card_roots' g) (h.ge.trans (Multiset.toFinset_card_le g.roots))
    have s := splits_iff_card_roots.mpr c
    exact ⟨(nodup_roots_iff_of_splits z s).mp
      (Multiset.toFinset_card_eq_card_iff_nodup.mp (h.trans c.symm)),s⟩
  · rintro ⟨d,w⟩
    rw [Multiset.toFinset_card_of_nodup (nodup_roots d),← w.natDegree_eq_card_roots]

lemma factors {F : Type*} [Field F] {g : F[X]} (h : g.Monic) (s : g.Separable) :
    ∃ T : Finset F[X], (∀ a ∈ T, a.Monic ∧ Irreducible a) ∧ g = ∏ a ∈ T, a := by
  classical
  have u := (squarefree_iff_nodup_normalizedFactors h.ne_zero).mp s.squarefree
  refine ⟨⟨normalizedFactors g,u⟩,fun a ha => ?_,?_⟩
  · obtain ⟨w,v,_⟩ := (Polynomial.mem_normalizedFactors_iff h.ne_zero).mp ha
    exact ⟨v,w⟩
  · have v := leadingCoeff_mul_prod_normalizedFactors g
    rw [h.leadingCoeff,map_one,one_mul] at v
    change g = ((normalizedFactors g).map (fun x => x)).prod
    simpa only [Multiset.map_id'] using v.symm
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Discriminant
