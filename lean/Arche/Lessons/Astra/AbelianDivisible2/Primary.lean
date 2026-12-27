import Arche.Lessons.Astra.AbelianDivisible1.Prufer
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion
import Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Primary
open Arche.Lessons.Astra.AbelianDivisible1.Prufer hiding P
open Arche.Lessons.Astra.AbelianDivisible1.Shared
open Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion
open Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout (coefficients)
open Function
open scoped DirectSum

abbrev Family (A : Type*) [AddCommGroup A] (p : Nat.Primes) := ↥(torsionPart p.val A)
abbrev Parts (A : Type*) [AddCommGroup A] := ⨁ p : Nat.Primes, Family A p
variable {A : Type*} [AddCommGroup A]

def assemble (A : Type*) [AddCommGroup A] : Parts A →+ A :=
  DirectSum.toAddMonoid (fun p : Nat.Primes => (torsionPart p.val A).subtype)

lemma single (p : Nat.Primes) (x : Family A p) :
    assemble A (DirectSum.of (Family A) p x) = x.val :=
  DirectSum.toAddMonoid_of _ _ _

lemma existsParts (x : A) (hx : IsOfFinAddOrder x) :
    ∃ y : Parts A, assemble A y = x ∧ ∀ p, (y p).val ∈ AddSubgroup.zmultiples x := by
  let n := addOrderOf x
  have hn : 0 < n := hx.addOrderOf_pos
  have killed : n • x = 0 := addOrderOf_nsmul_eq_zero _
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|hl
  · rw [← he,one_smul] at killed
    refine ⟨0,(map_zero _).trans killed.symm,fun p => ?_⟩
    exact AddSubgroup.zero_mem _
  obtain ⟨c,hc⟩ := coefficients n hl
  let z (p : ℕ) : ℤ := c p * (↑(n / p ^ n.factorization p : ℕ) : ℤ)
  let pr (p : n.primeFactors) : Nat.Primes := ⟨p.val,(Nat.mem_primeFactors.mp p.property).1⟩
  have hm (p : n.primeFactors) : z p.val • x ∈ torsionPart (pr p).val A := by
    unfold z
    rw [mul_smul,natCast_zsmul]
    apply AddSubgroup.zsmul_mem
    refine ⟨n.factorization p.val,?_⟩
    rw [← mul_smul]
    exact (congrArg (fun m : ℕ => m • x) (Nat.ordProj_mul_ordCompl_eq_self n p.val)).trans killed
  let Y (p : n.primeFactors) := DirectSum.of (Family A) (pr p) ⟨z p.val • x,hm p⟩
  refine ⟨∑ p ∈ n.primeFactors.attach, Y p,?_,?_⟩
  · rw [map_sum]
    calc
      _ = ∑ p ∈ n.primeFactors.attach, z p.val • x := Finset.sum_congr rfl fun p _ => single _ _
      _ = ∑ p ∈ n.primeFactors, z p • x := Finset.sum_attach _ (fun p => z p • x)
      _ = x := by rw [← Finset.sum_smul, show ∑ p ∈ n.primeFactors, z p = 1 from hc,one_smul]
  intro q
  change (torsionPart q.val A).subtype _ ∈ _
  rw [DirectSum.sum_apply,map_sum]
  refine AddSubgroup.sum_mem _ fun p _ => ?_
  by_cases h : q = pr p
  · subst q
    unfold Y
    rw [DirectSum.of_eq_same]
    exact ⟨z p.val,rfl⟩
  unfold Y
  rw [DirectSum.of_eq_of_ne _ _ _ h]
  exact AddSubgroup.zero_mem _

lemma unique (A : Type*) [AddCommGroup A] : Injective (assemble A) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have sum : ∑ p ∈ y.support, (y p).val = 0 := by
    calc
      _ = ∑ p ∈ y.support, assemble A (DirectSum.of (Family A) p (y p)) :=
        Finset.sum_congr rfl fun p _ => (single p (y p)).symm
      _ = 0 := by rw [← map_sum,DirectSum.sum_support_of,hy]
  apply DirectSum.ext
  intro p
  by_cases hp : p ∈ y.support
  · let N := ∏ q ∈ y.support.erase p, addOrderOf (y q).val
    have power (q : Nat.Primes) : ∃ k : ℕ, addOrderOf (y q).val = q.val^k := by
      obtain ⟨k,hk⟩ := (y q).property
      obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow q.property).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
      exact ⟨m,e⟩
    have cop : Nat.Coprime N (addOrderOf (y p).val) := by
      obtain ⟨k,hk⟩ := power p
      rw [hk]
      apply Nat.Coprime.pow_right
      apply Nat.coprime_prod_left_iff.mpr
      intro q hq
      obtain ⟨l,hl⟩ := power q
      rw [hl]
      exact ((Nat.coprime_primes q.property p.property).mpr
        (fun e => (Finset.mem_erase.mp hq).1 (Subtype.ext e))).pow_left _
    have kill : N • (y p).val = 0 := by
      have eq := congrArg (fun v : A => N • v) sum
      rw [Finset.smul_sum,smul_zero,Finset.sum_eq_single_of_mem p hp] at eq
      · exact eq
      · intro q hq hne
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne,hq⟩))
    obtain ⟨a,b,e⟩ := cop.isCoprime
    apply Subtype.ext
    change (y p).val = 0
    calc
      _ = (a * (N:ℤ) + b * (addOrderOf (y p).val:ℤ)) • (y p).val := by rw [e,one_smul]
      _ = 0 := by rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,kill,
        addOrderOf_nsmul_eq_zero,smul_zero,smul_zero,zero_add]
  exact not_not.mp (fun hn => hp (DFinsupp.mem_support_iff.mpr hn))

lemma internal (h : ∀ x : A, IsOfFinAddOrder x) : Bijective (assemble A) :=
  ⟨unique A,fun x => (existsParts x (h x)).imp fun _ hx => hx.1⟩

def equiv (A : Type*) [AddCommGroup A] (h : ∀ x : A, IsOfFinAddOrder x) :
    A ≃+ ⨁ p : Nat.Primes, ↥(torsionPart p.val A) :=
  (AddEquiv.ofBijective (assemble A) (internal h)).symm

lemma multiple (h : ∀ x : A, IsOfFinAddOrder x) (x : A) (p : Nat.Primes) :
    ∃ z : ℤ, z • x = (equiv A h x p).val := by
  obtain ⟨y,hy,hz⟩ := existsParts x (h x)
  have e : equiv A h x = y := (equiv A h).eq_symm_apply.mp (by exact hy.symm)
  rw [e]
  exact hz p

lemma components (h : ∀ x : A, IsOfFinAddOrder x) (B : AddSubgroup A) :
    (∀ x ∈ B, ∀ p : Nat.Primes, (equiv A h x p).val ∈ B) ∧
    (∀ p : Nat.Primes, (torsionPart p.val B).map B.subtype = B ⊓ torsionPart p.val A) ∧
    Bijective (assemble B) := by
  refine ⟨fun x hx p => ?_,fun p => ?_,?_⟩
  · obtain ⟨z,hz⟩ := multiple h x p
    rw [← hz]
    exact B.zsmul_mem hx _
  · ext x
    constructor
    · rintro ⟨y,⟨k,hk⟩,rfl⟩
      exact ⟨y.property,k,congrArg Subtype.val hk⟩
    · rintro ⟨hx,⟨k,hk⟩⟩
      exact ⟨⟨x,hx⟩,⟨k,Subtype.ext hk⟩,rfl⟩
  · exact internal fun x => isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_,(h x.val).addOrderOf_pos,Subtype.ext (addOrderOf_nsmul_eq_zero x.val)⟩

lemma generate (h : ∀ x : A, IsOfFinAddOrder x) :
    (⨆ p : Nat.Primes, torsionPart p.val A) = ⊤ := by
  classical
  refine top_unique fun x _ => ?_
  obtain ⟨y,rfl⟩ := (internal h).2 x
  rw [← DirectSum.sum_support_of y,map_sum]
  refine AddSubgroup.sum_mem _ fun p _ => ?_
  rw [single]
  exact (le_iSup (fun p : Nat.Primes => torsionPart p.val A) p) (y p).property

open Arche.Lessons.Astra.AbelianDivisible1 in
lemma divisible (h : ∀ x : A, IsOfFinAddOrder x) :
    Divisible A ↔ ∀ p : Nat.Primes, Divisible (torsionPart p.val A) := by
  constructor
  · intro hd p
    let f : A →+ Family A p :=
      (DFinsupp.evalAddMonoidHom p).comp (equiv A h).toAddMonoidHom
    apply Closure.image f _ hd
    intro x
    obtain ⟨y,hy⟩ := (equiv A h).surjective (DirectSum.of (Family A) p x)
    exact ⟨y,by change (equiv A h y) p = x; rw [hy, DirectSum.of_eq_same]⟩
  intro hd
  have ht := Closure.generated (fun p : Nat.Primes => torsionPart p.val A) hd
  rw [generate h] at ht
  exact Closure.image (AddSubgroup.topEquiv (G := A)).toAddMonoidHom
    AddSubgroup.topEquiv.surjective ht

lemma torsionDivisible (D : Type*) [AddCommGroup D] (h : Divisible D) :
    Divisible (T D) := by
  intro n hn x
  obtain ⟨k,hk,he⟩ := x.property
  obtain ⟨y,hy⟩ := h n hn x.val
  change n • y = x.val at hy
  have ht : y ∈ T D := ⟨k*n,Nat.mul_pos hk hn,by rw [mul_smul,hy]; exact he⟩
  exact ⟨⟨y,ht⟩,Subtype.ext hy⟩

open Arche.Lessons.Astra.AbelianDivisible1 in
lemma pDivisible (A : Type*) [AddCommGroup A] (p : Nat.Primes) :
    Divisible (torsionPart p.val A) ↔ Surjective (fun x : Family A p => p.val • x) := by
  refine (Closure.primary p.property ?_).2
  intro x
  obtain ⟨k,hk⟩ := x.property
  exact ⟨k,Subtype.ext hk⟩

/-- The canonical addition map is bijective, both on the ambient group and on every
subgroup, and its inverse gives the indicated multiples. The last assertion is
independent of the torsion hypothesis on the first group. -/
theorem certificate (A D : Type*) [AddCommGroup A] [AddCommGroup D] :
    (∀ h : ∀ x : A, IsOfFinAddOrder x,
      Bijective (assemble A) ∧
      Nonempty (A ≃+ ⨁ p : Nat.Primes, ↥(torsionPart p.val A)) ∧
      (∀ x : A, ∀ p : Nat.Primes, ∃ z : ℤ, z • x = (equiv A h x p).val) ∧
      (∀ B : AddSubgroup A,
        (∀ x ∈ B, ∀ p : Nat.Primes, (equiv A h x p).val ∈ B) ∧
        (∀ p : Nat.Primes, (torsionPart p.val B).map B.subtype = B ⊓ torsionPart p.val A) ∧
        Bijective (assemble B)) ∧
      (Divisible A ↔ ∀ p : Nat.Primes, Divisible (torsionPart p.val A)) ∧
      (∀ p : Nat.Primes, Divisible (torsionPart p.val A) ↔
        Surjective (fun x : Family A p => p.val • x))) ∧
    (Divisible D → Divisible (T D)) :=
  ⟨fun h => ⟨internal h,⟨equiv A h⟩,multiple h,components h,divisible h,pDivisible A⟩,torsionDivisible D⟩

end Arche.Lessons.Astra.AbelianDivisible2.Primary
