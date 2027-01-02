import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Lists

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Remainders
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

def quad (a : ℤ) := X^2 - C a

lemma square {F : Type*} [Field F] {u : F} :
    (X^2 - C u).Splits ↔ IsSquare u := by
  constructor
  · intro h
    obtain ⟨x,e⟩ := h.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0 < 2)]; norm_num)
    simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at e
    exact ⟨x,by rw [← e,sq]⟩
  · rintro ⟨x,rfl⟩
    rw [map_mul,← sq (C x),sq_sub_sq,← sub_neg_eq_add X (C x),← map_neg]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

lemma reciprocity (a : ℤ) {p : ℕ} (hp : p.Prime) (o : p ≠ 2) (ha : ¬ (p:ℤ) ∣ a) :
    full (quad a) p ↔ jacobiSym a (p % (4*a.natAbs)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have t : (↑(2:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_prime Nat.prime_two]
    exact not_or.mpr ⟨hp.ne_one,o⟩
  have h : (a : ZMod p) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Discriminant.full_iff (show (quad a).Monic from monic_X_pow_sub_C a (by decide)),
    reduced,quad,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,Int.coe_castRingHom,
    and_iff_right (separable_X_pow_sub_C _ t h),square,
    ← jacobiSym.mod_right a (hp.odd_of_ne_two o),← jacobiSym.legendreSym.to_jacobiSym,
    legendreSym.eq_one_iff _ h]

/-- An explicit modulus and list, valid for negative a and for squares too. -/
theorem quadratic (a : ℤ) (ha : a ≠ 0) :
    1 ≤ 4*a.natAbs ∧ Decides (full (quad a)) (fun _ => True) (4*a.natAbs)
      {r | jacobiSym a r.val = 1} := by
  have h := Int.natAbs_ne_zero.mpr ha
  have t : {p : ℕ | (p:ℤ) ∣ a}.Finite :=
    (Finset.finite_toSet a.natAbs.divisors).subset fun _ d =>
      Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr d,h⟩
  refine ⟨by omega,_,t.insert 2,fun p hp _ u => ?_⟩
  simp only [Set.mem_insert_iff,Set.mem_ofPred,not_or] at u
  rw [reciprocity a hp u.1 u.2,Set.mem_ofPred,ZMod.val_natCast]

/-- nt.dedekind-zeta.lists.proof. The statement includes the class of one
for any proposed list as well as an explicit quadratic list. -/
theorem certificate :
    (∀ f : ℤ[X], f.Monic → 0 < f.natDegree → distinct f →
      (∀ p : ℕ, p.Prime →
        (Bad f p → ¬full f p) ∧ (¬Bad f p → (full f p ↔ splitsIn (generated f) p))) ∧
      (Listed (full f) ↔ commutes (generated f)) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ R : Set (ZMod m), Decides (full f) (fun _ => True) m R →
        1 ∈ R ∧ generated f ≤ cyc m)) ∧
    ∀ a : ℤ, a ≠ 0 →
      Listed (full (quad a)) ∧ (1 ≤ 4*a.natAbs ∧
        Decides (full (quad a)) (fun _ => True) (4*a.natAbs)
          {r | jacobiSym a r.val = 1}) := by
  constructor
  · intro f hf n d
    refine ⟨fun p hp => ?_,Lists.criterion hf n d,fun _ hm _ w =>
      ⟨(Lists.one_mem hf n d hm w).1,Lists.only_if hf n d hm w⟩⟩
    have := Fact.mk hp
    exact ⟨Cycles.exclude hf n,Cycles.splitting hf n d⟩
  · intro a ha
    have t := quadratic a ha
    exact ⟨⟨_,t.1,_,t.2⟩,t⟩
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Remainders
