import Arche.Lessons.First.W8Division.Factorisation

/-!
# Unique factorisation by the least counterexample (Zermelo)

Neither Euclid's lemma (a prime that divides a product divides a factor) nor a greatest common
divisor is used. Existence (step 1) is the same argument as in `Factorisation` and is taken from
there.
-/

namespace Arche.Lessons.First.W8Division.LeastCounterexample

open Factorisation (exists_factors eq_nil_of_prod_eq_one)

/-- Any two factorisations of `n` into primes agree up to order. -/
def UniqueAt (n : ℕ) : Prop :=
  ∀ ps qs : List ℕ, (∀ p ∈ ps, p.Prime) → (∀ q ∈ qs, q.Prime) →
    ps.prod = n → qs.prod = n → ps.Perm qs

theorem prod_pos {l : List ℕ} (hl : ∀ p ∈ l, p.Prime) : 0 < l.prod :=
  List.prod_pos fun p hp => (hl p hp).pos

/-- Step 2. If `n` is least with two different factorisations, both are non-empty and they share no
prime: a common prime could be cancelled. -/
theorem no_common_prime {n : ℕ} (hmin : ∀ m < n, UniqueAt m) {ps qs : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) (hq : ∀ q ∈ qs, q.Prime) (hpn : ps.prod = n) (hqn : qs.prod = n)
    (hne : ¬ ps.Perm qs) : ps ≠ [] ∧ qs ≠ [] ∧ ∀ p ∈ ps, p ∉ qs := by
  refine ⟨?_, ?_, fun p hpp hpq => hne ?_⟩
  · rintro rfl
    exact hne (by rw [eq_nil_of_prod_eq_one hq (by rw [hqn, ← hpn]; rfl)])
  · rintro rfl
    exact hne (by rw [eq_nil_of_prod_eq_one hp (by rw [hpn, ← hqn]; rfl)])
  · have h1 : ps.Perm (p :: ps.erase p) := List.perm_cons_erase hpp
    have h2 : qs.Perm (p :: qs.erase p) := List.perm_cons_erase hpq
    have hp' : ∀ r ∈ ps.erase p, r.Prime := fun r hr => hp r (List.mem_of_mem_erase hr)
    have hq' : ∀ r ∈ qs.erase p, r.Prime := fun r hr => hq r (List.mem_of_mem_erase hr)
    have e1 : p * (ps.erase p).prod = n := by rw [← List.prod_cons, ← h1.prod_eq, hpn]
    have e2 : p * (qs.erase p).prod = n := by rw [← List.prod_cons, ← h2.prod_eq, hqn]
    have hlt : (ps.erase p).prod < n := by
      have := prod_pos hp'
      nlinarith [(hp p hpp).two_le]
    have heq : (qs.erase p).prod = (ps.erase p).prod :=
      Nat.eq_of_mul_eq_mul_left (hp p hpp).pos (e2.trans e1.symm)
    exact h1.trans (((hmin _ hlt _ _ hp' hq' rfl heq).cons p).trans h2.symm)

/-- Step 3. For `p < q` the number `m = (q - p) * Q` satisfies `1 ≤ m < n` and `p ∣ m`, where
`n = p * P = q * Q`. -/
theorem smaller_number {n p q P Q : ℕ} (hp : 0 < p) (hpq : p < q) (hQ : 0 < Q)
    (h1 : p * P = n) (h2 : q * Q = n) :
    1 ≤ (q - p) * Q ∧ (q - p) * Q < n ∧ p ∣ (q - p) * Q := by
  have hm : (q - p) * Q = n - p * Q := by rw [Nat.sub_mul, h2]
  have hpQ : 0 < p * Q := Nat.mul_pos hp hQ
  have hn : 0 < n := h2 ▸ Nat.mul_pos (hp.trans hpq) hQ
  refine ⟨Nat.mul_pos (Nat.sub_pos_of_lt hpq) hQ, by omega, ?_⟩
  rw [hm]
  exact Nat.dvd_sub ⟨P, h1.symm⟩ ⟨Q, rfl⟩

/-- Step 4, with `p < q`: the least counterexample leads to a contradiction. -/
theorem contradiction_of_lt {n p q : ℕ} {ps qs : List ℕ} (hmin : ∀ m < n, UniqueAt m)
    (hp : ∀ r ∈ p :: ps, r.Prime) (hq : ∀ r ∈ q :: qs, r.Prime)
    (hpn : (p :: ps).prod = n) (hqn : (q :: qs).prod = n)
    (hdisj : ∀ r ∈ p :: ps, r ∉ q :: qs) (hpq : p < q) : False := by
  have hpp : p.Prime := hp p (by simp)
  have hqp : q.Prime := hq q (by simp)
  have hqs : ∀ r ∈ qs, r.Prime := fun r hr => hq r (by simp [hr])
  obtain ⟨hm1, hmn, k, hk⟩ := smaller_number hpp.pos hpq (prod_pos hqs)
    (List.prod_cons.symm.trans hpn) (List.prod_cons.symm.trans hqn)
  -- one factorisation of `m`: the prime `p` and the prime factors of `m / p`
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨ks, hks, hksp⟩ := exists_factors k hk1
  -- another one: the prime factors of `q - p` and the remaining `q`s
  obtain ⟨ds, hds, hdsp⟩ := exists_factors (q - p) (Nat.sub_pos_of_lt hpq)
  have hperm : (p :: ks).Perm (ds ++ qs) := by
    refine hmin _ hmn _ _ (by simpa using ⟨hpp, hks⟩) (fun r hr => ?_)
      (by rw [List.prod_cons, hksp, hk]) (by rw [List.prod_append, hdsp])
    rcases List.mem_append.mp hr with h | h
    exacts [hds r h, hqs r h]
  -- so `p` occurs in the second one, and not among the `q`s
  have hmem : p ∈ ds := (List.mem_append.mp (hperm.subset (by simp))).resolve_right
    fun h => hdisj p (by simp) (by simp [h])
  -- so `p` divides `q - p`, and then `q`
  have hd : p ∣ q - p := hdsp ▸ List.dvd_prod hmem
  have hdq : p ∣ q := by
    have := Nat.dvd_add hd (dvd_refl p)
    rwa [Nat.sub_add_cancel hpq.le] at this
  have : p = q := ((Nat.dvd_prime hqp).mp hdq).resolve_left hpp.ne_one
  omega

/-- Step 4. No integer has two factorisations that are not equal up to order. -/
theorem uniqueAt (n : ℕ) : UniqueAt n := by
  by_contra hn
  -- the least counterexample
  classical
  have hex : ∃ n, ¬ UniqueAt n := ⟨n, hn⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, ¬ UniqueAt n ∧ ∀ m < n, UniqueAt m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  unfold UniqueAt at hn
  push Not at hn
  obtain ⟨ps, qs, hp, hq, hpn, hqn, hne⟩ := hn
  obtain ⟨hp0, hq0, hdisj⟩ := no_common_prime hmin hp hq hpn hqn hne
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hp0
  obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hq0
  -- `p ≠ q`, and the two lists can be exchanged
  have hpq : p ≠ q := by rintro rfl; exact hdisj p (by simp) (by simp)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact contradiction_of_lt hmin hp hq hpn hqn hdisj h
  · exact contradiction_of_lt hmin hq hp hqn hpn (fun r hr hr' => hdisj r hr' hr) h

/-- `grp.series.arithmetic-from-jordan-holder.proof-by-the-least-counterexample`: every `n ≥ 1` is a
product of primes, and two such products have the same length and agree up to order. -/
theorem unique_factorisation (n : ℕ) (hn : 1 ≤ n) :
    (∃ ps : List ℕ, (∀ p ∈ ps, p.Prime) ∧ ps.prod = n) ∧
      ∀ ps qs : List ℕ, (∀ p ∈ ps, p.Prime) → (∀ q ∈ qs, q.Prime) → ps.prod = n → qs.prod = n →
        ps.length = qs.length ∧ ps.Perm qs :=
  ⟨exists_factors n hn, fun ps qs hp hq h h' =>
    have key := uniqueAt n ps qs hp hq h h'
    ⟨key.length_eq, key⟩⟩

end Arche.Lessons.First.W8Division.LeastCounterexample
