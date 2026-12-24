import Mathlib
import Arche.Lessons.AnalyticPrimes.Dirichlet

namespace Arche.Lessons.AnalyticPrimes.LonelyPrimes

private lemma composite {n d : ℕ} (h : d.Prime) (hd : d ∣ n) (lt : d < n) :
    ¬ n.Prime := fun hn => (hn.eq_one_or_self_of_dvd d hd).elim h.ne_one lt.ne

/-- x.nt.analytic.lonely-primes.solution, CRT and exclusion of every neighbour
for all sufficiently large integers in the progression. -/
theorem progression (k : ℕ) (hk : 1 ≤ k) :
    ∃ Q a B : ℕ, 0 < Q ∧ a.Coprime Q ∧
      ∀ p > B, p ≡ a [MOD Q] → ∀ j ∈ Finset.Icc 1 k, ¬ (p+j).Prime ∧ ¬ (p-j).Prime := by
  let t := Finset.Icc 1 k ×ˢ (Finset.univ : Finset Bool)
  let index := fun i : ℕ × Bool => k - 1 + 2*i.1 + i.2.toNat
  let q := fun i => Nat.nth Nat.Prime (index i)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have prime (i) : (q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have large (i) (hi : i ∈ t) : k < q i := by
    have H := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
    exact lt_of_lt_of_le (by simp only [id, index]; omega) (mono.id_le (index i))
  have distinct : Set.Pairwise (↑t) (Function.onFun Nat.Coprime q) := by
    intro i _ j _ hij
    apply (Nat.coprime_primes (prime i) (prime j)).mpr
    intro e
    have E := mono.injective e
    rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
      simp [index] at E hij <;> omega
  let r := fun i : ℕ × Bool => if i.2 then q i - i.1 else i.1
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset r q t (fun i _ => (prime i).ne_zero) distinct
  refine ⟨∏ i ∈ t, q i, a, k + t.sup q, Finset.prod_pos (fun i _ => (prime i).pos),
    Nat.coprime_prod_right_iff.mpr ?_, ?_⟩
  · intro i hi
    have H := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
    have L := large i hi
    rw [Nat.coprime_comm, (prime i).coprime_iff_not_dvd, (ha i hi).dvd_iff dvd_rfl]
    exact Nat.not_dvd_of_pos_of_lt (by unfold r; split <;> omega)
      (by unfold r; split <;> omega)
  intro p hp h j hj
  have H := Finset.mem_Icc.mp hj
  have mem (b : Bool) : (j,b) ∈ t := Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩
  have R (b : Bool) := (h.of_dvd (Finset.dvd_prod_of_mem q (mem b))).trans (ha _ (mem b))
  have U (b : Bool) : q (j,b) ≤ t.sup q := Finset.le_sup (mem b)
  constructor
  · have L := large _ (mem true)
    have E : p ≡ q (j,true) - j [MOD q (j,true)] := R true
    have D := E.add_right j
    rw [Nat.sub_add_cancel (by omega)] at D
    exact composite (prime (j,true)) ((D.dvd_iff dvd_rfl).mpr dvd_rfl)
      (by have := U true; omega)
  · have E : p ≡ j [MOD q (j,false)] := R false
    have D := Nat.ModEq.sub_right (a := j) (by omega) le_rfl E
    rw [Nat.sub_self] at D
    exact composite (prime (j,false)) (Nat.modEq_zero_iff_dvd.mp D)
      (by have := U false; omega)

/-- x.nt.analytic.lonely-primes.solution. The preceding progression contains infinitely many
primes, and all large ones are lonely. For j ≥ p the difference p - j is zero here, not prime. -/
theorem lonely (k : ℕ) (hk : 1 ≤ k) :
    {p : ℕ | p.Prime ∧ ∀ j ∈ Finset.Icc 1 k, ¬ (p+j).Prime ∧ ¬ (p-j).Prime}.Infinite := by
  obtain ⟨Q, a, B, hQ, ha, H⟩ := progression k hk
  have : NeZero Q := ⟨hQ.ne'⟩
  have inf := (Dirichlet.dirichlet Q a (Nat.isCoprime_iff_coprime.mpr ha)).2.2
  refine (inf.sdiff (Set.finite_Iic B)).mono ?_
  rintro p ⟨⟨hp, hpa⟩, hB⟩
  exact ⟨hp, H p (not_le.mp hB) (Int.natCast_modEq_iff.mp hpa)⟩

end Arche.Lessons.AnalyticPrimes.LonelyPrimes
