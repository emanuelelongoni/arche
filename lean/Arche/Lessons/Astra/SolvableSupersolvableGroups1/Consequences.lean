import Mathlib

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Consequences

private lemma suffix {p : ℕ} (hp : p.Prime) {l : List ℕ} (sorted : l.Pairwise (· ≤ ·))
    (bound : ∀ q ∈ l, q.Prime ∧ q ≤ p) :
    ∃ a b : List ℕ, l = a ++ b ∧ ¬p ∣ a.prod ∧ b.prod = p ^ b.length := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simpa using hp.not_dvd_one,by simp⟩
  | cons x xs ih =>
    obtain ⟨le,sorted'⟩ := List.pairwise_cons.mp sorted
    by_cases e : x = p
    · have same (y) (h : y ∈ x :: xs) : y = p := by
        apply le_antisymm (bound y h).2
        rcases List.mem_cons.mp h with rfl|h
        · exact e.ge
        · exact e.ge.trans (le y h)
      refine ⟨[], x :: xs, rfl, by simpa using hp.not_dvd_one, ?_⟩
      suffices ∀ t : List ℕ, (∀ y ∈ t, y = p) → t.prod = p ^ t.length from this _ same
      intro t
      induction t with
      | nil => simp
      | cons y ys ih =>
        intro hy
        rw [List.prod_cons, ih (fun z hz => hy z (List.mem_cons_of_mem y hz)),
          hy y (by simp), List.length_cons, pow_succ']
    · obtain ⟨a,b,h,ha,hb⟩ := ih sorted' (fun y hy => bound y (List.mem_cons_of_mem x hy))
      refine ⟨x :: a,b,by simp [h],?_,hb⟩
      rw [List.prod_cons, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (bound x (by simp)).1]
      exact not_or.mpr ⟨Ne.symm e,ha⟩

theorem consequences (G : Type*) [Group G] [Finite G]
    (h : ∀ a b : List ℕ, (Nat.card G).primeFactorsList = a ++ b →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = b.prod ∧ H.index = a.prod) :
    (∀ p : ℕ, ∀ [Fact p.Prime], p ∣ Nat.card G →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) →
      ∀ P : Sylow p G, (P : Subgroup G).Normal ∧ ∀ Q : Sylow p G, Q = P) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) →
      ∃ H : Subgroup G, H.Normal ∧ H.index = p) := by
  have sorted := (Nat.primeFactorsList_sorted (Nat.card G)).pairwise
  constructor
  · intro p hp _ bound P
    obtain ⟨a,b,e,ha,hb⟩ := suffix hp.out sorted fun q hq =>
      ⟨Nat.prime_of_mem_primeFactorsList hq,
        bound q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩
    obtain ⟨H,hn,hc,hi⟩ := h a b e
    let R := (IsPGroup.of_card (hc.trans hb)).toSylow (hi ▸ ha)
    have : Unique (Sylow p G) := R.unique_of_normal hn
    rw [Subsingleton.elim P R]
    exact ⟨hn,fun _ => Subsingleton.elim _ _⟩
  · intro p hp hd bound
    have mem := (Nat.mem_primeFactorsList Nat.card_pos.ne').mpr ⟨hp,hd⟩
    cases e : (Nat.card G).primeFactorsList with
    | nil => simp [e] at mem
    | cons q qs =>
      rw [e] at sorted mem
      have hq : q ∈ (Nat.card G).primeFactorsList := by simp [e]
      have le := bound q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
      have eq : q = p := le_antisymm ((List.mem_cons.mp mem).elim (fun he => he.ge)
        ((List.pairwise_cons.mp sorted).1 _)) le
      obtain ⟨H,hn,_,hi⟩ := h [q] qs e
      exact ⟨H,hn,by simpa [eq] using hi⟩

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Consequences
