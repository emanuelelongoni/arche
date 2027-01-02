import Arche.Lessons.Solvable.HallFromComplements

namespace Arche.Lessons.Astra.SolvableHallTheorems1.Shared
open scoped Pointwise
open Arche.Lessons.Solvable ClimbAChiefSeries HallFromComplements
noncomputable section
variable {G : Type*} [Group G] [Finite G]

abbrev primes (G : Type*) := (Nat.card G).primeFactors

/-- Extend families uniquely by the trivial subgroup outside the indexing set. -/
def Family (H : ℕ → Subgroup G) :=
  (∀ p ∈ primes G, IsComplementAt p (H p)) ∧ ∀ p ∉ primes G, H p = ⊥

def System (S : ℕ → Subgroup G) :=
  (∀ p ∈ primes G, Nat.card (S p) = part G p) ∧
  (∀ p ∉ primes G, S p = ⊥) ∧
  ∀ i ∈ primes G, ∀ j ∈ primes G, i ≠ j →
    (S i : Set G) * (S j : Set G) = (S j : Set G) * (S i : Set G)

def meet (H : ℕ → Subgroup G) (s : Finset ℕ) := ⨅ i ∈ primes G \ s, H i
def joinOf (S : ℕ → Subgroup G) (s : Finset ℕ) := ⨆ i ∈ s, S i
def forward (H : ℕ → Subgroup G) (p : ℕ) : Subgroup G :=
  if p ∈ primes G then meet H {p} else ⊥
def backward (S : ℕ → Subgroup G) (p : ℕ) : Subgroup G :=
  if p ∈ primes G then joinOf S (primes G \ {p}) else ⊥

lemma total (G : Type*) [Group G] [Finite G] :
    ∏ p ∈ primes G, part G p = Nat.card G :=
  Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'

lemma meet_card {H : ℕ → Subgroup G} (h : Family H) {s : Finset ℕ} (hs : s ⊆ primes G) :
    Nat.card (meet H s) = ∏ p ∈ s, part G p := by
  have ind : (meet H s).index = ∏ p ∈ primes G \ s, part G p :=
    HallFromComplements.index_iInf H _ fun p hp => ⟨Nat.prime_of_mem_primeFactors
      (Finset.mem_sdiff.mp hp).1,h.1 p (Finset.mem_sdiff.mp hp).1⟩
  have pos : 0 < (meet H s).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Subgroup.index_mul_card, ind, Finset.prod_sdiff hs, total]

lemma forward_card {H : ℕ → Subgroup G} (h : Family H) {i : ℕ} (hi : i ∈ primes G) :
    Nat.card (forward H i) = part G i := by
  rw [forward, ite_eq_left hi,meet_card h (Finset.singleton_subset_iff.mpr hi), Finset.prod_singleton]

omit [Finite G] in
lemma included {H : ℕ → Subgroup G} {i : ℕ} {s : Finset ℕ}
    (hi : i ∈ primes G) (his : i ∈ s) : forward H i ≤ meet H s := by
  rw [forward,ite_eq_left hi]
  refine le_iInf fun j => le_iInf fun hj => iInf₂_le j ?_
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,fun eq =>
    (Finset.mem_sdiff.mp hj).2 ((Finset.mem_singleton.mp eq).symm ▸ his)⟩

omit [Group G] [Finite G] in
lemma cop {i j : ℕ} (hi : i ∈ primes G) (hj : j ∈ primes G) (ne : i ≠ j) :
    (part G i).Coprime (part G j) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
    (Nat.prime_of_mem_primeFactors hj)).mpr ne)

end
end Arche.Lessons.Astra.SolvableHallTheorems1.Shared

