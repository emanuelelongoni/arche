import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Frob
import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Rational
import Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem
import Arche.Lessons.Frobenius.Cyclotomic

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cyclotomy
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons Frobenius DedekindZeta
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian
open scoped Pointwise

variable {m p q : ℕ} [NeZero m]

scoped instance cycNF : NumberField (cyc m) := (ab_cyc m).nf
scoped instance cycGal : IsGalois ℚ (cyc m) := (ab_cyc m).gal

theorem cyclo [Fact p.Prime] (h : ¬p ∣ m) : splitsIn (cyc m) p ↔ p ≡ 1 [MOD m] := by
  have := cyc_ext m
  have z := (IsCyclotomicExtension.zeta_spec m ℚ (cyc m)).toInteger_isPrimitiveRoot
  obtain ⟨Q,_,hQ⟩ := Element.exists_prime (cyc m) p
  have u := (Frobenius.Cyclotomic.partA z h Q hQ).1
  exact (Frob.split_factorization Q hQ u).trans (Frobenius.Cyclotomic.split_iff h)

variable {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]

/-- At p the action on a primitive root of unity determines the automorphism
of E. Its restriction to L tests splitting in L. -/
lemma restriction (i : L ≤ cyc m) [Fact p.Prime] (hp : ¬p ∣ m)
    {ζ : 𝓞 (cyc m)} (hζ : IsPrimitiveRoot ζ m) :
    ∃ σ : Gal(cyc m/ℚ), σ • ζ = ζ^p ∧
      (splitsIn L p ↔ ∀ x : L, σ (IntermediateField.inclusion i x) =
        IntermediateField.inclusion i x) := by
  have := cyc_ext m
  let : Algebra L (cyc m) := (IntermediateField.inclusion i).toAlgebra
  obtain ⟨Q,_,hQ⟩ := Element.exists_prime (cyc m) p
  obtain ⟨u,v⟩ := Frobenius.Cyclotomic.partA hζ hp Q hQ
  obtain ⟨σ,w,_⟩ := (Element.partA Q hQ u).1
  obtain ⟨t,r⟩ := Element.restrict (K := L) Q hQ w
  refine ⟨σ,(v σ).mp w,?_⟩
  rw [Frob.splits_iff _ t (Element.unramified_below Q hQ u) r]
  change σ.restrictNormal L = 1 ↔ ∀ x : L, σ (algebraMap L (cyc m) x) = algebraMap L (cyc m) x
  constructor
  · intro e x
    rw [← σ.restrictNormal_commutes L x,e]
    rfl
  · intro w
    apply AlgEquiv.ext
    intro x
    apply (algebraMap L (cyc m)).injective
    rw [σ.restrictNormal_commutes L x,w]
    rfl

theorem congruent (i : L ≤ cyc m) [Fact p.Prime] [Fact q.Prime]
    (hp : ¬p ∣ m) (hq : ¬q ∣ m) (e : p ≡ q [MOD m]) :
    splitsIn L p ↔ splitsIn L q := by
  have := cyc_ext m
  have z := (IsCyclotomicExtension.zeta_spec m ℚ (cyc m)).toInteger_isPrimitiveRoot
  obtain ⟨σ,u,r⟩ := restriction i hp z
  obtain ⟨τ,v,s⟩ := restriction i hq z
  have eq : σ = τ := Frobenius.Cyclotomic.ext_zeta z
    (by rw [u,v]; exact (Frobenius.Cyclotomic.pow_eq_iff z).mpr e)
  rw [r,s,eq]

def residues (L : IntermediateField ℚ ℂ) [NumberField L] (m : ℕ) : Set (ZMod m) :=
  {z | ∃ q : ℕ, q.Prime ∧ ¬q ∣ m ∧ (q : ZMod m) = z ∧ splitsIn L q}

theorem reads (i : L ≤ cyc m) (hp : p.Prime) (h : ¬p ∣ m) :
    splitsIn L p ↔ (p : ZMod m) ∈ residues L m := by
  refine ⟨fun s => ⟨p,hp,h,rfl,s⟩,?_⟩
  rintro ⟨q,hq,k,e,s⟩
  have := Fact.mk hp
  have := Fact.mk hq
  exact (congruent i k h (class_eq.mp e)).mp s

omit [NumberField L] [IsGalois ℚ L] in
/-- The restriction map gives a commutative quotient. -/
theorem smaller (i : L ≤ cyc m) : commutes L := by
  obtain ⟨r,s,_⟩ := exists_res (ab_cyc m) i
  intro a b
  obtain ⟨x,rfl⟩ := s a
  obtain ⟨y,rfl⟩ := s b
  rw [← map_mul,← map_mul,(ab_cyc m).comm]

lemma divisors (m : ℕ) [NeZero m] : {p : ℕ | p ∣ m}.Finite :=
  (Finset.finite_toSet m.divisors).subset fun _ h => Nat.mem_divisors.mpr ⟨h,NeZero.ne m⟩
/-- Split in the compositum, then restrict the identity Frobenius
separately to the two subfields. No inclusion between the two is assumed. -/
theorem joint (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (m : ℕ) [NeZero m] {T : Set ℕ} (h : T.Finite) :
    ∃ p : ℕ, p.Prime ∧ p ∉ T ∧ p ≡ 1 [MOD m] ∧ splitsIn L p := by
  let M := (L ⊔ cyc m : IntermediateField ℚ ℂ)
  have := (ab_cyc m).fin
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := by unfold M; infer_instance
  obtain ⟨p,hp,u,w⟩ := Rational.exists_off M (h.union (divisors m))
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra L M := (IntermediateField.inclusion (show L ≤ M from le_sup_left)).toAlgebra
  let : Algebra (cyc m) M := (IntermediateField.inclusion
    (show cyc m ≤ M from le_sup_right)).toAlgebra
  have v : ¬ p ∣ m := fun a => u (.inr a)
  exact ⟨p,hp,fun b => u (.inl b),(cyclo v).mp (Frob.below w),Frob.below w⟩

/-- Bauer turns an eventual implication on rational primes into an inclusion
of the two subfields of ℂ. -/
theorem contained {T : Set ℕ} (h : T.Finite)
    (w : ∀ p : ℕ, p.Prime → p ∉ T → p ≡ 1 [MOD m] → splitsIn L p) :
    L ≤ cyc m := by
  have := (ab_cyc m).fin
  apply (Split.bauer L (cyc m)).mpr
  apply (Rational.exceptional (h.union (divisors m))).subset
  rintro P ⟨a,b⟩
  by_contra v
  have prime := (Rational.number P).1
  let : Fact (Rational.norm P).Prime := ⟨prime⟩
  have t : ¬ Rational.norm P ∣ m := fun e => v (.inr e)
  exact b ((Rational.mem L P).mpr (w _ prime (fun e => v (.inl e))
    ((cyclo t).mp ((Rational.mem (cyc m) P).mp a))))

end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cyclotomy
