import Arche.Lessons.Astra.AbelianDivisible2.Primary
import Arche.Lessons.Astra.AbelianDivisible2.Socle
import Arche.Lessons.Astra.AbelianDivisible2.Rational
import Arche.Lessons.Astra.AbelianDivisible2.Decomposition
import Arche.Lessons.Astra.AbelianDivisible2.Invariants
import Arche.Lessons.Astra.AbelianDivisible2.QuotientRank
noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Structure
open Shared Killed Function Decomposition
open Arche.Lessons.Astra.AbelianDivisible1
open Arche.Lessons.Astra.AbelianDivisible1.Shared (Divisible)
open Arche.Lessons.Astra.AbelianDivisible1.Prufer
open Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion
open scoped Classical DirectSum Cardinal

universe u
variable {D : Type u} [AddCommGroup D]

lemma finiteOrder (x : T D) : IsOfFinAddOrder x := by
  obtain ⟨n,h,e⟩ := x.property
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,h,Subtype.ext e⟩

lemma components (p : Nat.Primes) :
    (torsionPart p.val (T D)).map (T D).subtype = torsionPart p.val D := by
  ext x
  constructor
  · rintro ⟨y,⟨k,hk⟩,rfl⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  rintro ⟨k,hk⟩
  exact ⟨⟨x,⟨p.val^k,pow_pos p.property.pos k,hk⟩⟩,⟨k,Subtype.ext hk⟩,rfl⟩

def pair (E : AddSubgroup D) (h : IsCompl (T D) E) : D ≃+ E × T D := by
  let f : (E × T D) →+ D := E.subtype.coprod (T D).subtype
  refine (AddEquiv.ofBijective f ⟨?_,?_⟩).symm
  · rintro ⟨x,a⟩ ⟨y,b⟩ e
    change x.val + a.val = y.val + b.val at e
    have he : x.val - y.val = b.val - a.val := by linear_combination (norm := abel) e
    have hz := AddSubgroup.disjoint_def.mp h.disjoint
      (he.symm ▸ (T D).sub_mem b.property a.property) (E.sub_mem x.property y.property)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz))
      (Subtype.ext (sub_eq_zero.mp (he.symm.trans hz)).symm)
  intro x
  obtain ⟨y,hy,a,ha,rfl⟩ := AddSubgroup.mem_sup.mp
    (show x ∈ E ⊔ T D by rw [h.symm.sup_eq_top]; trivial)
  exact ⟨(⟨y,hy⟩,⟨a,ha⟩),rfl⟩

lemma obtainModel (hd : Divisible D) (E : AddSubgroup D) (h : IsCompl (T D) E)
    (t : Rational.Free E) (d : Divisible E) :
    ∃ (J : Type u) (I : Nat.Primes → Type u), Nonempty (D ≃+ Model J I) := by
  let := Rational.module t d
  let b := Module.Free.chooseBasis ℚ E
  have a := (Primary.divisible (finiteOrder (D := D))).mp (Primary.torsionDivisible D hd)
  have aux (p : Nat.Primes) : ∃ i : Type u, Nonempty (Primary.Family (T D) p ≃+ (i →₀ ↥(P p.val))) := by
    let := Fact.mk p.property
    apply Socle.decomposition _ _ (a p)
    intro x
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,Subtype.ext hk⟩
  choose I e using aux
  let g : Primary.Parts (T D) ≃+ Blocks I :=
    DFinsupp.mapRange.addEquiv (β₁ := Primary.Family (T D)) (β₂ := Block I) fun p => (e p).some
  exact ⟨_,I,⟨(pair E h).trans (b.repr.toAddEquiv.prodCongr
    ((Primary.equiv (T D) finiteOrder).trans g))⟩⟩

/-- The index sets of every decomposition recover the group invariants. -/
def Data (D : Type u) [AddCommGroup D] [Module ℚ (D ⧸ T D)] : Prop :=
  ∀ (J : Type u) (I : Nat.Primes → Type u) (e : D ≃+ Model J I),
    (∀ x : D, x ∈ T D ↔ (e x).1 = 0) ∧
    (∃ b : Module.Basis J ℚ (D ⧸ T D), ∀ x : D, b.repr (QuotientAddGroup.mk x) = (e x).1) ∧
    #J = Module.rank ℚ (D ⧸ T D) ∧
    (Finite J → Module.finrank ℚ (D ⧸ T D) = Nat.card J) ∧
    (∀ p : Nat.Primes,
      (∃ b : Module.Basis (I p) (ZMod p.val) (S p.val D), ∀ j, e (b j).val =
        (0,DirectSum.of (Block I) p (Finsupp.single j (gen p.val p.property 1)))) ∧
      #(I p) = Module.rank (ZMod p.val) (S p.val D) ∧
      (Finite (I p) → Module.finrank (ZMod p.val) (S p.val D) = Nat.card (I p) ∧
        #(S p.val D) = (p.val : Cardinal.{u}) ^ Nat.card (I p)) ∧
      (Infinite (I p) → #(S p.val D) = #(I p))) ∧
    ∀ (D' J' : Type u) [AddCommGroup D'] (I' : Nat.Primes → Type u),
      (D' ≃+ Model J' I') →
      (Nonempty (D ≃+ D') ↔ #J = #J' ∧ ∀ p, #(I p) = #(I' p))

lemma invariants [Module ℚ (D ⧸ T D)] : Data D := by
  intro J I e
  let b := QuotientRank.basis e
  refine ⟨QuotientRank.torsion e,⟨b,QuotientRank.repr e⟩,b.mk_eq_rank'',?_,
    fun p => Invariants.certificate p e,?_⟩
  · intro h
    let := Fintype.ofFinite J
    rw [Module.finrank_eq_card_basis b,Nat.card_eq_fintype_card]
  intro D' J' _ I' e'
  constructor
  · rintro ⟨g⟩
    exact ⟨Cardinal.mk_congr (QuotientRank.compare e (g.trans e')),
      fun p => Invariants.invariant_iso p e e' g⟩
  rintro ⟨a,b'⟩
  exact ⟨e.trans ((Decomposition.assemble (Cardinal.eq.mp a).some
    (fun p => (Cardinal.eq.mp (b' p)).some)).trans e'.symm)⟩

def Internal (D J : Type u) [AddCommGroup D] (I : Nat.Primes → Type u) : Prop :=
  ∃ H : Idx J I → AddSubgroup D, Bijective (DirectSum.coeAddMonoidHom H) ∧
    (∀ j : J, Nonempty (ℚ ≃+ H ⟨none,j⟩)) ∧
    (∀ (p : Nat.Primes) (i : I p), Nonempty ((P p.val) ≃+ H ⟨some p,i⟩))

theorem certificate (hd : Divisible D) :
    Divisible (T D) ∧
    (∃ E : AddSubgroup D, IsCompl (T D) E ∧ Nonempty (E ≃+ D ⧸ T D) ∧
      Rational.Free E ∧ Divisible E) ∧
    Rational.Free (D ⧸ T D) ∧ Divisible (D ⧸ T D) ∧
    Bijective (Primary.assemble (T D)) ∧
    (∀ p : Nat.Primes, (torsionPart p.val (T D)).map (T D).subtype = torsionPart p.val D ∧
      Divisible (torsionPart p.val (T D))) ∧
    (∃ (J : Type u) (I : Nat.Primes → Type u), Internal D J I ∧ Nonempty (D ≃+ Model J I)) ∧
    (∀ (J : Type u) (I : Nat.Primes → Type u),
      (Internal D J I ↔ Nonempty (D ≃+ Model J I)) ∧ Divisible (Model J I)) ∧
    ∃ _ : Module ℚ (D ⧸ T D), Data D := by
  have a := Primary.torsionDivisible D hd
  obtain ⟨⟨E,h⟩,_,k⟩ := Extension.summand (T D) a
  obtain ⟨f⟩ := k E h
  have t : Rational.Free (D ⧸ T D) := (properties D D).2.1
  have d := Closure.quotient (T D) hd
  have te : Rational.Free E := by
    intro x n hn e
    apply f.injective
    rw [map_zero]
    apply t _ n hn
    rw [← map_nsmul,e,map_zero]
  have de := Closure.image f.symm.toAddMonoidHom f.symm.surjective d
  obtain ⟨J,I,⟨e⟩⟩ := obtainModel hd E h te de
  refine ⟨a,⟨E,h,⟨f⟩,te,de⟩,t,d,Primary.internal finiteOrder,
    fun p => ⟨components p,(Primary.divisible finiteOrder).mp a p⟩,
    ⟨J,I,realize e,⟨e⟩⟩,?_,Rational.module t d,?_⟩
  · intro J I
    refine ⟨⟨?_,fun z => realize z.some⟩,Decomposition.divisible J I⟩
    rintro ⟨H,hH,hJ,hI⟩
    exact from_internal H hH hJ hI
  let := Rational.module t d
  exact invariants

end Arche.Lessons.Astra.AbelianDivisible2.Structure
