import Mathlib

namespace Arche.Lessons.GroebnerBases.DicksonBasis

open MvPolynomial
variable {n : ℕ}
private abbrev E (n : ℕ) := Fin n →₀ ℕ
private abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ
private noncomputable def Xpow (a : E n) : P n := monomial a 1

-- Hilbert's theorem and extraction of the finitely many original generators.
private lemma extractFinite (M : Set (E n)) :
    ∃ F : Finset (E n), ↑F ⊆ M ∧
      Submodule.span (P n) (Xpow '' M) = Submodule.span (P n) (Xpow '' ↑F) := by
  classical
  have fg : (Submodule.span (P n) (Xpow '' M)).FG :=
    isNoetherian_def.mp (inferInstance : IsNoetherian (P n) (P n)) _
  obtain ⟨T,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  have pick (p : T) : ∃ a ∈ M, Xpow a = p.val := ht p.property
  choose a ha heq using pick
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · intro b hb
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
    exact ha p
  rw [he]
  congr 1
  ext p
  constructor
  · intro hp
    exact ⟨_, Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_univ _,rfl⟩, heq ⟨p,hp⟩⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
    rw [heq]
    exact q.property

/-- ring.groebner.dickson.proof-by-the-basis-theorem -/
theorem certify (M : Set (Fin n →₀ ℕ)) :
    ∃ F : Finset (Fin n →₀ ℕ), ↑F ⊆ M ∧ ∀ b ∈ M, ∃ a ∈ F, a ≤ b := by
  classical
  obtain ⟨F,hF,he⟩ := extractFinite M
  refine ⟨F,hF,fun b hb => ?_⟩
  have mem : Xpow b ∈ Submodule.span (P n) (Xpow '' ↑F) := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_image_of_mem _ hb)
  obtain ⟨g,hg⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (P n)).mp mem
  have hc := congrArg (fun p : P n => p.coeff b) hg
  rw [coeff_sum] at hc
  by_contra! h
  have hz (a : F) : (g a • Xpow a.val).coeff b = 0 := by
    rw [smul_eq_mul, Xpow, coeff_mul_monomial', ite_eq_right (h a a.property)]
  rw [Finset.sum_eq_zero (fun a _ => hz a), Xpow, coeff_monomial, ite_eq_left rfl] at hc
  exact zero_ne_one hc

end Arche.Lessons.GroebnerBases.DicksonBasis
