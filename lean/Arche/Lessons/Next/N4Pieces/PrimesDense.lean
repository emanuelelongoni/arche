import Arche.Lessons.Next.N4Pieces.Golomb
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Where the prime numbers lie in Golomb's space

Certifies `x.top.connected.primes-dense.solution`. Of the file `Golomb` only the base of the topology
is used, not the Hausdorff property, whose proof there needs that there are infinitely many primes.
-/

namespace Arche.Lessons.Next.N4Pieces.PrimesDense

open Set Arche.Lessons.Next.N4Pieces.Golomb

/-- The first statement: every nonempty open set contains a prime number. -/
def EveryOpenSet : Prop := ∀ U : Set Space, IsOpen U → U.Nonempty → ∃ p ∈ U, p.1.Prime

/-- The second statement: if `gcd(a,b) = 1`, infinitely many of the numbers `a, a+b, a+2b, …` are
prime. -/
def EveryProgression : Prop :=
  ∀ a b : Space, Nat.gcd a.1 b.1 = 1 → {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = a.1 + k * b.1}.Infinite

/-- Step 1. The set `B(a+kb,b)` is open and contains a prime number, which is at least `a+kb`. In the
other direction a nonempty open set contains some `B(a,b)`. -/
theorem equivalent : EveryOpenSet ↔ EveryProgression := by
  constructor
  · intro first a b hab
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨N, hN⟩
    let k := N + 1
    let later : Space := ⟨a.1 + k * b.1, Nat.add_pos_left a.2 _⟩
    have hl : later ∈ B a b := ⟨k, rfl⟩
    obtain ⟨p, hp, prime⟩ := first (B later b) (isOpen_B (coprime_of_mem hab hl)) ⟨_, self_mem _ _⟩
    have bound : p.1 ≤ N := hN ⟨prime, tail_subset hl dvd_rfl hp⟩
    obtain ⟨l, hp⟩ := hp
    have : p.1 = a.1 + (N + 1) * b.1 + l * b.1 := hp
    have : N + 1 ≤ (N + 1) * b.1 := Nat.le_mul_of_pos_right _ b.2
    omega
  · rintro second U hU ⟨a, ha⟩
    obtain ⟨b, hab, hB⟩ := room hU ha
    obtain ⟨p, prime, hp⟩ := (second a b hab).nonempty
    exact ⟨⟨p, prime.pos⟩, hB hp, prime⟩

/-- The answer: by Dirichlet's theorem, which the prose cites, the second statement is true. -/
theorem dirichlet : EveryProgression := by
  intro a b hab
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, prime, congruent⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + a.1) b.2.ne' (a := a.1) hab
  have := hN ⟨prime, mem_of_modEq (x := ⟨p, prime.pos⟩) (by change a.1 ≤ p; omega) congruent.symm⟩
  omega

/-- Step 2. If `a` is not a multiple of `p`, then `B(a,p)` is open and contains no multiple of
`p`. -/
theorem multiples_closed {p : ℕ} (hp : p.Prime) : IsClosed {m : Space | p ∣ m.1} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun a ha => ?_)
  let q : Space := ⟨p, hp.pos⟩
  have hap : Nat.Coprime a.1 q.1 := ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha).symm
  refine ⟨B a q, fun x hx hpx => ?_, isOpen_B hap, self_mem a q⟩
  exact (Nat.Prime.coprime_iff_not_dvd hp).mp (coprime_of_mem hap hx).symm hpx

/-- Step 3, first part. A nonempty open set contains some `B(a,b)`, and this is infinite. -/
theorem open_infinite {U : Set Space} (hU : IsOpen U) (hn : U.Nonempty) : U.Infinite := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, _, hB⟩ := room hU ha
  let term : ℕ → Space := fun k => ⟨a.1 + k * b.1, Nat.add_pos_left a.2 _⟩
  have inj : Function.Injective term := by
    intro k l h
    have h' : a.1 + k * b.1 = a.1 + l * b.1 := congrArg Subtype.val h
    exact Nat.eq_of_mul_eq_mul_right b.2 (Nat.add_left_cancel h')
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact hB ⟨k, rfl⟩

/-- Step 3. If there were only finitely many prime numbers, the union of the closed sets of their
multiples, which is everything except `1`, would be closed. So `{1}` would be open, but it is
finite. -/
theorem infinitely_many_primes : {p : ℕ | p.Prime}.Infinite := by
  intro finite
  let one : Space := ⟨1, one_pos⟩
  have union : (⋃ p ∈ {p : ℕ | p.Prime}, {m : Space | p ∣ m.1}) = {one}ᶜ := by
    ext m
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨p, hp, hd⟩ rfl
      exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
    · intro hm
      exact Nat.exists_prime_and_dvd fun h => hm (ext_val h)
  have closed : IsClosed ({one}ᶜ : Set Space) := by
    rw [← union]
    exact finite.isClosed_biUnion fun p hp => multiples_closed hp
  exact open_infinite (isClosed_compl_iff.mp closed) (singleton_nonempty one) (finite_singleton one)

/-- Certifies `x.top.connected.primes-dense.solution`. (a) The two statements are equivalent, and by
Dirichlet's theorem both are true. (b) The set of all multiples of a prime number is closed. (c) No
nonempty open set is finite, and there are infinitely many prime numbers. -/
theorem primes_dense :
    ((EveryOpenSet ↔ EveryProgression) ∧ EveryOpenSet ∧ EveryProgression) ∧
    (∀ p : ℕ, p.Prime → IsClosed {m : Space | p ∣ m.1}) ∧
    (∀ U : Set Space, IsOpen U → U.Nonempty → ¬ U.Finite) ∧
    {p : ℕ | p.Prime}.Infinite :=
  ⟨⟨equivalent, equivalent.mpr dirichlet, dirichlet⟩, fun _ => multiples_closed,
    fun _ hU hn => open_infinite hU hn, infinitely_many_primes⟩

end Arche.Lessons.Next.N4Pieces.PrimesDense
