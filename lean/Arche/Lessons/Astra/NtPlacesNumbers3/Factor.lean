import Arche.Lessons.Astra.NtPlacesNumbers3.PrimeIdeals

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Factor
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared
open Arche.Lessons.Astra.NtPlacesNumbers3.Order Arche.Lessons.Astra.NtPlacesNumbers3.Congruence
open Arche.Lessons.Astra.NtPlacesNumbers3.PrimeIdeals

variable {X Y Z r : ℤ} {n z : ℕ}

lemma linearNorm (X Y : ℤ) : N ⟨X,Y,0⟩ = X^3+6*Y^3 := by simp [N]

/-- Invert Y simultaneously at all prime powers dividing the norm.
The resulting integer r reduces to −X/Y in each residue field. -/
lemma rootOfLinear (co : IsCoprime X Y) (hn : (X^3+6*Y^3).natAbs = n) :
    ∃ r : ℤ, (n:ℤ) ∣ 6-r^3 ∧ (n:ℤ) ∣ ev ⟨X,Y,0⟩ r := by
  have inv : IsCoprime Y (n:ℤ) := by
    have d : (n:ℤ) ∣ X^3+6*Y^3 := Int.natCast_dvd.mpr (by rw [hn])
    have c := (co.symm.pow_right (n := 3)).add_mul_right_right (6*Y^2)
    rw [show 6*Y^2*Y = 6*Y^3 by ring] at c
    exact c.of_isCoprime_of_dvd_right d
  have cop : IsCoprime (n:ℤ) (Y^3) := inv.symm.pow_right
  obtain ⟨a,b,h⟩ := inv
  let r := -X*a
  have e : X+Y*r = (n:ℤ)*(X*b) := by
    unfold r
    linear_combination -X*h
  refine ⟨r,?_,by simpa only [ev,zero_mul,add_zero] using
    (show (n:ℤ) ∣ X+Y*r from ⟨_,e⟩)⟩
  apply cop.dvd_of_dvd_mul_left (y := Y^3)
  obtain ⟨q,hq⟩ : (n:ℤ) ∣ X^3+6*Y^3 := Int.natCast_dvd.mpr (by rw [hn])
  refine ⟨q-X*b*(X^2-X*(Y*r)+(Y*r)^2),?_⟩
  linear_combination hq - (X^2-X*(Y*r)+(Y*r)^2)*e

/-- Prime factorization with one prime ideal of norm p above each
rational factor, and its exact exponent as an ideal divisor. -/
structure Factors (I : Ideal E) (r : ℤ) (n : ℕ) : Prop where
  primes : ∀ Q : Ideal E, Q.IsPrime → Q ∣ I →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Q = K r p
  unique : ∀ p : ℕ, p.Prime → p ∣ n →
    ∃! Q : Ideal E, Q.IsPrime ∧ (p:E) ∈ Q ∧ Q ∣ I
  residue : ∀ p : ℕ, p.Prime → p ∣ n →
    (K r p).IsPrime ∧ Nat.card (E ⧸ K r p) = p
  powers : ∀ p : ℕ, p.Prime → p ∣ n → ∀ k : ℕ, K r p ^ k ∣ I ↔ k ≤ n.factorization p
  decomposition : I = (n.primeFactorsList.map (K r)).prod

theorem factors (co : IsCoprime X Y) (nn : n ≠ 0) (hn : (X^3+6*Y^3).natAbs = n) :
    ∃ r : ℤ, (n:ℤ) ∣ 6-r^3 ∧ Factors (principal ⟨X,Y,0⟩) r n := by
  obtain ⟨r,root,h⟩ := rootOfLinear co hn
  refine ⟨r,root,?_⟩
  rw [← generates nn root h (by rw [linearNorm,hn])]
  refine ⟨?_,fun _ hp d => PrimeIdeals.unique nn root hp d,?_,
    fun _ hp d => exponent nn root hp d,factorization nn root⟩
  · intro Q hQ a
    obtain ⟨p,hp,d,m⟩ := allFactors nn root hQ a
    exact ⟨p,hp,d,uniqueAbove hp d root hQ m a⟩
  intro p hp d
  exact ⟨(maximal (down d root) hp).isPrime,Congruence.index (down d root)⟩

lemma atTwo (root : ((2:ℕ):ℤ) ∣ 6-r^3) : K r 2 = principal (2-θ) := by
  apply generates (by decide) root
  · have h : ∀ x : ZMod 2, 6-x^3 = 0 → 2-x = 0 := by decide
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr root
    change ((2:ℕ):ℤ) ∣ ev (Shared.add ⟨2,0,0⟩ (sc (-1) θ)) r
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [ev,Shared.add,θ,sc]
    push_cast at h' ⊢
    linear_combination h r h'
  decide

lemma atFive (root : ((5:ℕ):ℤ) ∣ 6-r^3) : K r 5 = principal (θ-1) := by
  apply generates (by decide) root
  · have h : ∀ x : ZMod 5, 6-x^3 = 0 → x-1 = 0 := by decide
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr root
    change ((5:ℕ):ℤ) ∣ ev (Shared.add θ (sc (-1) ⟨1,0,0⟩)) r
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [ev,Shared.add,θ,sc]
    push_cast at h' ⊢
    linear_combination h r h'
  decide

lemma multiplicities (hz : z ≠ 0) (odd : ¬2 ∣ z) (p : ℕ) (hp : p.Prime) :
    (10*z^3).factorization p =
      if p = 2 then 1 else if p = 5 then 1+3*z.factorization p else 3*z.factorization p := by
  rw [Nat.factorization_mul (by decide : 10 ≠ 0) (pow_ne_zero _ hz),
    show (10:ℕ) = 2*5 by decide,Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_five.factorization]
  simp only [add_apply,smul_apply,Finsupp.single_apply,smul_eq_mul]
  by_cases a : p = 2
  · subst p
    simp [Nat.factorization_eq_zero_of_not_dvd odd]
  by_cases b : p = 5
  · subst p
    simp
  simp [a,b]

lemma linearAbs (eq : X^3+6*Y^3 = 10*Z^3) :
    (X^3+6*Y^3).natAbs = 10*Z.natAbs^3 := by
  rw [eq,Int.natAbs_mul,Int.natAbs_pow]
  rfl

/-- Step 2. Split the list of prime ideals into its entries over 2
and 5, and the remaining product with every multiplicity tripled. -/
theorem ideal (eq : X^3+6*Y^3 = 10*Z^3) (co : IsCoprime X Y) (odd : ¬2 ∣ Z) :
    ∃ J : Ideal E, principal ⟨X,Y,0⟩ = principal (2-θ)*principal (θ-1)*J^3 ∧
      ∃ v, J = principal v ∧ (N v).natAbs = Z.natAbs := by
  let z := Z.natAbs
  have zo : ¬2 ∣ z := fun a => odd ((Int.natCast_dvd (m := 2)).mpr a)
  have hz : z ≠ 0 := fun h => zo (h ▸ dvd_zero _)
  have d2 : 2 ∣ 10*z^3 := dvd_mul_of_dvd_left (by decide) _
  have d5 : 5 ∣ 10*z^3 := dvd_mul_of_dvd_left (by decide) _
  have dz : z^3 ∣ 10*z^3 := dvd_mul_left _ _
  have nz : 10*z^3 ≠ 0 := by positivity
  obtain ⟨r,root,analysis⟩ := factors co nz (linearAbs eq)
  have rz := down dz root
  have r1 := down (dvd_pow_self z (by decide : 3 ≠ 0)) rz
  refine ⟨K r z,?_,generator hz r1⟩
  have h := (Nat.perm_primeFactorsList_mul (by decide : 10 ≠ 0)
    (pow_ne_zero 3 hz)).map (K r)
  have ten : ((Nat.primeFactorsList 10).map (K r)).prod = K r 2*K r 5 := by
    have e := (Nat.perm_primeFactorsList_mul Nat.prime_two.ne_zero Nat.prime_five.ne_zero).map (K r)
    rw [show (10:ℕ) = 2*5 by decide,e.prod_eq,Nat.primeFactorsList_two,
      Nat.primeFactorsList_prime Nat.prime_five]
    simp
  rw [analysis.decomposition,h.prod_eq,List.map_append,List.prod_append,ten,
    ← factorization (pow_ne_zero _ hz) rz, Congruence.powers hz rz]
  rw [atTwo (down d2 root),atFive (down d5 root)]

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Factor
