import Arche.Lessons.Rings.MaximalIdeals

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Counts
open Arche.Rings.MaximalIdeals

def multiples (n p : ℕ) := Ideal.span {(p : ZMod n)}

private theorem residue (n : ℕ) (hn : 1 < n) :
    (minimalPrimes (ZMod n)).ncard = n.primeFactors.card ∧
    minimalPrimes (ZMod n) = {I : Ideal (ZMod n) | I.IsPrime} ∧
    minimalPrimes (ZMod n) = multiples n '' (n.primeFactors : Set ℕ) := by
  have : NeZero n := ⟨by omega⟩
  have e : minimalPrimes (ZMod n) = {I : Ideal (ZMod n) | I.IsPrime} := by
    rw [minimalPrimes_eq_minimals]
    ext I
    exact ⟨fun h => h.1,fun h => ⟨h,fun J hJ le => (hJ.isMaximal'.eq_of_le h.ne_top le).ge⟩⟩
  have f : minimalPrimes (ZMod n) = multiples n '' (n.primeFactors : Set ℕ) := by
    rw [e]
    ext I
    simp only [Set.mem_ofPred_eq, ← Ideal.isMaximal_iff_isPrime, residues hn, Set.mem_image,
      Finset.mem_coe, Nat.mem_primeFactors, multiples]
    have : n ≠ 0 := by omega
    grind
  have inj : Set.InjOn (multiples n) (n.primeFactors : Set ℕ) := by
    intro p hp q hq eq
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp hp
    have pq : (p : ZMod n) ∣ (q : ZMod n) := by
      rw [← Ideal.mem_span_singleton]
      change _ ∈ multiples n p
      rw [eq]; exact Ideal.mem_span_singleton_self _
    have m := map_dvd (ZMod.castHom d (ZMod p)) pq
    rw [map_natCast,map_natCast,ZMod.natCast_self,zero_dvd_iff,ZMod.natCast_eq_zero_iff] at m
    exact (Nat.prime_dvd_prime_iff_eq pp (Nat.mem_primeFactors.mp hq).1).mp m
  refine ⟨?_,e,f⟩
  rw [f, (Set.ncard_image_iff (Finset.finite_toSet _)).mpr inj, Set.ncard_coe_finset]

abbrev R := ℤ × ℤ
def X := Ideal.span {((1,0) : R)}
def Y := Ideal.span {((0,1) : R)}

private lemma coordinates :
    minimalPrimes R = {X,Y} ∧ X ≠ Y ∧ X.IsPrime ∧ Y.IsPrime ∧
    ∀ I : Ideal R, I.IsPrime → (1,0) ∈ I ∨ (0,1) ∈ I := by
  have x (a : R) : a ∈ X ↔ a.2 = 0 := by
    rw [X, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨t,rfl⟩; simp
    · rintro h
      exact ⟨a,Prod.ext (by simp) (by simp [h])⟩
  have y (a : R) : a ∈ Y ↔ a.1 = 0 := by
    rw [Y, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨t,rfl⟩; simp
    · rintro h
      exact ⟨a,Prod.ext (by simp [h]) (by simp)⟩
  have xp : X.IsPrime := by
    rw [show X = RingHom.ker (RingHom.snd ℤ ℤ) from Ideal.ext x]
    exact RingHom.ker_isPrime _
  have yp : Y.IsPrime := by
    rw [show Y = RingHom.ker (RingHom.fst ℤ ℤ) from Ideal.ext y]
    exact RingHom.ker_isPrime _
  have xy : ¬ X ≤ Y := fun h => one_ne_zero ((y (1,0)).mp (h ((x _).mpr rfl)))
  have yx : ¬ Y ≤ X := fun h => one_ne_zero ((x (0,1)).mp (h ((y _).mpr rfl)))
  have either (I : Ideal R) (h : I.IsPrime) : (1,0) ∈ I ∨ (0,1) ∈ I :=
    h.mem_or_mem (by rw [show ((1,0):R)*(0,1) = 0 by decide]; exact I.zero_mem)
  have sub (I : Ideal R) (h : I.IsPrime) : X ≤ I ∨ Y ≤ I := by
    rw [X,Y,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    exact either I h
  refine ⟨?_,fun e => xy e.le,xp,yp,either⟩
  rw [minimalPrimes_eq_minimals]
  ext I
  constructor
  · intro h
    exact (sub I h.1).imp (fun a => le_antisymm (h.2 xp a) a) (fun b => le_antisymm (h.2 yp b) b)
  rintro (rfl | rfl)
  · exact ⟨xp,fun J h l => (sub J h).resolve_right (fun e => yx (e.trans l))⟩
  · exact ⟨yp,fun J h l => (sub J h).resolve_left (fun e => xy (e.trans l))⟩

theorem count_minimal_primes :
    (minimalPrimes ℤ).ncard = 1 ∧
    (minimalPrimes (ZMod 72)).ncard = 2 ∧
    (minimalPrimes (ZMod 30)).ncard = 3 ∧
    (minimalPrimes R).ncard = 2 ∧
    minimalPrimes ℤ = {⊥} ∧
    minimalPrimes (ZMod 72) = {I : Ideal (ZMod 72) | I.IsPrime} ∧
    minimalPrimes (ZMod 72) = {multiples 72 2,multiples 72 3} ∧
    ¬ multiples 72 2 ≤ multiples 72 3 ∧ ¬ multiples 72 3 ≤ multiples 72 2 ∧
    minimalPrimes (ZMod 30) = {I : Ideal (ZMod 30) | I.IsPrime} ∧
    minimalPrimes (ZMod 30) = {multiples 30 2,multiples 30 3,multiples 30 5} ∧
    minimalPrimes R = {X,Y} ∧ X ≠ Y ∧ X.IsPrime ∧ Y.IsPrime ∧
    ∀ I : Ideal R, I.IsPrime → (1,0) ∈ I ∨ (0,1) ∈ I := by
  obtain ⟨c,p,m⟩ := residue 72 (by decide)
  obtain ⟨d,q,n⟩ := residue 30 (by decide)
  have f : Nat.primeFactors 72 = {2,3} := by
    rw [show 72 = 2^3*3^2 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
    decide
  have g : Nat.primeFactors 30 = {2,3,5} := by
    rw [show 30 = 2*3*5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors,Nat.prime_five.primeFactors]
    decide
  rw [f] at c m
  rw [g] at d n
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton] at m n
  have ne : multiples 72 2 ≠ multiples 72 3 := by
    intro e
    rw [m,e,Set.pair_eq_singleton,Set.ncard_singleton] at c
    exact (by decide : 1 ≠ ({2,3} : Finset ℕ).card) c
  have a : multiples 72 2 ∈ minimalPrimes (ZMod 72) := by rw [m]; simp
  have b : multiples 72 3 ∈ minimalPrimes (ZMod 72) := by rw [m]; simp
  rw [minimalPrimes_eq_minimals] at a b
  have z := IsDomain.minimalPrimes_eq_singleton_bot ℤ
  exact ⟨by rw [z, Set.ncard_singleton], c.trans (by decide), d.trans (by decide),
    by rw [coordinates.1, Set.ncard_pair coordinates.2.1], z,p,m,
    fun l => ne (le_antisymm l (b.2 a.1 l)), fun l => ne (le_antisymm (a.2 b.1 l) l),
    q,n,coordinates⟩

end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Counts
