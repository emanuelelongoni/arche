import Arche.Lessons.Astra.AbelianDivisible2.Shared

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.QuotientRank
open Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion
open Arche.Lessons.Astra.AbelianDivisible1.Prufer
open Shared
open scoped DirectSum
universe u v w
variable {D : Type u} [AddCommGroup D] {I : Nat.Primes → Type v} {J : Type v}

lemma block (p : Nat.Primes) (x : Block I p) : x ∈ T (Block I p) := by
  classical
  induction x using Finsupp.induction with
  | zero => exact AddSubgroup.zero_mem _
  | single_add i a b _ _ ih =>
    apply AddSubgroup.add_mem _ _ ih
    obtain ⟨k,hk⟩ := a.property
    exact ⟨p.val^k,pow_pos p.property.pos k,by
      rw [Finsupp.smul_single,show p.val^k • a = 0 from Subtype.ext hk,Finsupp.single_zero]⟩

lemma blocks (x : Blocks I) : x ∈ T (Blocks I) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | add a b ha hb => exact AddSubgroup.add_mem _ ha hb
  | of p x =>
    obtain ⟨k,hk,h⟩ := block p x
    exact ⟨k,hk,by rw [← map_nsmul,h,map_zero]⟩

lemma model (x : Model J I) : x ∈ T (Model J I) ↔ x.1 = 0 := by
  constructor
  · rintro ⟨k,hk,h⟩
    have z : k • x.1 = 0 := congrArg Prod.fst h
    exact (smul_eq_zero.mp z).resolve_left hk.ne'
  · intro h
    obtain ⟨k,hk,z⟩ := blocks x.2
    exact ⟨k,hk,Prod.ext (show k • x.1 = 0 by rw [h,smul_zero]) z⟩

lemma torsion (e : D ≃+ Model J I) (x : D) : x ∈ T D ↔ (e x).1 = 0 := by
  rw [← model,← ((properties D (Model J I)).2.2.2 e).1]
  exact (AddSubgroup.mem_map_iff_mem e.injective).symm

def quotient (e : D ≃+ Model J I) : (D ⧸ T D) ≃+ (J →₀ ℚ) := by
  let f := (AddMonoidHom.fst (J →₀ ℚ) (Blocks I)).comp e.toAddMonoidHom
  have h : T D = f.ker := by ext x; exact torsion e x
  have onto : Function.Surjective f := fun y =>
    ⟨e.symm (y,0),congrArg Prod.fst (e.apply_symm_apply (y,0))⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f onto)

variable [Module ℚ (D ⧸ T D)]

def basis (e : D ≃+ Model J I) : Module.Basis J ℚ (D ⧸ T D) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective (quotient e).toAddMonoidHom.toRatLinearMap
    (quotient e).bijective)

lemma repr (e : D ≃+ Model J I) (x : D) :
    (basis e).repr (QuotientAddGroup.mk x) = (e x).1 := rfl

def compare {I' : Nat.Primes → Type w} {J' : Type w} (e : D ≃+ Model J I) (e' : D ≃+ Model J' I') :
    J ≃ J' := (basis e).indexEquiv (basis e')

end Arche.Lessons.Astra.AbelianDivisible2.QuotientRank
