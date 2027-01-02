import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Remainders
import Arche.Lessons.Galois.Cubics
import Arche.Lessons.Astra.NtFiniteEquationsNumbers1.TwoIsACube

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cubes
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons Frobenius DedekindZeta
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian
open scoped Pointwise
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cyclotomy
open Arche.Lessons.Galois Arche.Lessons.Astra.NtFiniteEquationsNumbers1

def f : ℤ[X] := X^3-C 2
abbrev L := generated f
def divides (p : ℕ) := ∃ x : ℤ, (p:ℤ) ∣ x^3-2
def form (p : ℕ) := ∃ u v : ℤ, (p : ℤ) = u^2+27*v^2
def first (p : ℕ) := p ≡ 1 [MOD 3]

lemma monic : f.Monic := monic_X_pow_sub_C _ (by decide)
lemma degree : f.natDegree = 3 := natDegree_X_pow_sub_C _
lemma positive : 0 < f.natDegree := degree.symm ▸ (by decide : 0 < 3)
lemma rat : ratPoly f = Cubics.poly (0:ℚ) (-2) := by
  rw [ratPoly,f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_ofNat]
  simp only [Cubics.poly,map_zero,zero_mul,add_zero,map_neg,sub_eq_add_neg]
lemma different : distinct f := by
  rw [distinct_iff monic,rat]
  exact Cubics.secondIrr.separable

scoped instance gal : IsGalois ℚ L := galoisRoots monic different

/-- Identify the concrete splitting field inside ℂ with the one used
by the cubic Galois-group theorem. -/
lemma symmetric : Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin 3)) := by
  have g : Nonempty ((ratPoly f).Gal ≃* Equiv.Perm (Fin 3)) := by
    rw [rat]
    apply (Cubics.test _ _ Cubics.secondIrr).2
    rintro ⟨x,h⟩
    nlinarith [sq_nonneg x]
  obtain ⟨e⟩ := g
  exact ⟨(IsSplittingField.algEquiv L (ratPoly f)).autCongr.trans e⟩

lemma size : finrank ℚ L = 6 := by
  obtain ⟨e⟩ := symmetric
  rw [← IsGalois.card_aut_eq_finrank,Nat.card_congr e.toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

lemma noncommuting : ¬commutes L := by
  intro h
  obtain ⟨e⟩ := symmetric
  have c (a b : Equiv.Perm (Fin 3)) : a*b = b*a := by
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [← map_mul,← map_mul,h x y]
  have v := DFunLike.congr_fun (c (Equiv.swap 0 1) (Equiv.swap 1 2)) 0
  simp [Equiv.Perm.mul_apply,Equiv.swap_apply_def] at v

lemma discriminant : f.discr = -108 := by
  rw [discr_of_degree_eq_three (show f.degree = 3 from
    by rw [f,degree_X_pow_sub_C (by decide : 0 < 3)]; norm_num)]
  norm_num [f,coeff_X_pow,coeff_C]

variable {p : ℕ}

lemma bad (hp : p.Prime) : Bad f p ↔ p = 2 ∨ p = 3 := by
  rw [Bad,discriminant,← Int.natAbs_dvd_natAbs]
  change p ∣ 2^2*3^3 ↔ _
  rw [hp.dvd_mul]
  constructor
  · exact Or.imp (fun t => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow t)) (fun t => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow t))
  · rintro (rfl|rfl) <;> decide

lemma card (p : ℕ) :
    full f p ↔ Nat.card (TwoIsACube.Roots p) = 3 := by
  rw [full,degree,reduced,f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_ofNat]
  simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,TwoIsACube.Roots]

lemma hasRoot (p : ℕ) : divides p ↔ Nonempty (TwoIsACube.Roots p) := by
  simp only [divides,TwoIsACube.Roots,nonempty_subtype,ZMod.exists]
  simp_rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,
    Int.cast_ofNat,sub_eq_zero]

theorem one (hp : p.Prime) (w : first p) : divides p ↔ splitsIn L p := by
  have := Fact.mk hp
  have g : ¬Bad f p := by
    rw [bad hp]
    unfold first at w
    rintro (rfl|rfl) <;> revert w <;> decide
  rw [← Cycles.splitting monic positive different g,card]
  constructor
  · rintro ⟨x,hx⟩
    exact ((TwoIsACube.certificate p).1 w).2 x hx
  · intro h
    exact (hasRoot p).mpr (Nat.card_pos_iff.mp (by rw [h]; decide)).1

theorem two (hp : p.Prime) (w : p ≡ 2 [MOD 3]) (ne : p ≠ 2) : ¬splitsIn L p := by
  have := Fact.mk hp
  have g : ¬Bad f p := by
    rw [bad hp]
    exact not_or.mpr ⟨ne,by rintro rfl; revert w; decide⟩
  rw [← Cycles.splitting monic positive different g,card,(TwoIsACube.certificate p).2 (.inr w)]
  decide

lemma represented (hp : p.Prime) (w : first p) : divides p ↔ form p := by
  have := Fact.mk hp
  exact ((TwoIsACube.certificate p).1 w).1
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cubes
