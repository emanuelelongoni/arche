import Mathlib

namespace Arche.Lessons.Primes.Elementary

/-- nt.primes.prime-divisor.proof -/
theorem leastDivisor (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ (∀ x, 1 < x → x ∣ n → d ≤ x) ∧
      d.Prime ∧ (¬ n.Prime → d ^ 2 ≤ n) := by
  have ex : ∃ d : ℕ, 1 < d ∧ d ∣ n := ⟨n, hn, dvd_refl _⟩
  let d := Nat.find ex
  obtain ⟨hd, hdv⟩ := Nat.find_spec ex
  have least : ∀ x, 1 < x → x ∣ n → d ≤ x :=
    fun _ hx hxv => Nat.find_min' ex ⟨hx, hxv⟩
  have prime : d.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨hd, ?_⟩
    intro x hx hlt hxv
    have le := Nat.le_of_dvd (show 0 < d from lt_trans Nat.zero_lt_one hd) hxv
    have eq := le.antisymm (least x hx (dvd_trans hxv hdv))
    exact hlt.ne eq
  refine ⟨d, hd, hdv, least, prime, ?_⟩
  intro hc
  change d ∣ n at hdv
  obtain ⟨m, hm⟩ := hdv
  have big : 1 < m := by
    by_contra! h
    interval_cases m
    · simp at hm
      omega
    · simp at hm
      exact hc (hm.symm ▸ prime)
  have lower := least m big ⟨d, hm.trans (mul_comm _ _)⟩
  rw [sq, hm]
  exact Nat.mul_le_mul_left d lower

private lemma fresh (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ l.prod + 1 ∧ q ∉ l := by
  have pos := List.prod_pos (fun p hp => (hl p hp).pos)
  obtain ⟨q, _, hq, _, prime, _⟩ := leastDivisor (l.prod + 1) (by omega)
  refine ⟨q, prime, hq, fun h => prime.not_dvd_one ?_⟩
  exact (Nat.dvd_add_right (List.dvd_prod h)).mp hq

/-- nt.primes.infinite.proof-product-plus-one -/
theorem productPlusOne : Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  obtain ⟨q, prime, _, outside⟩ := fresh fin.toFinset.toList (by simp)
  exact outside (by simpa using prime)

private lemma grows (a : ℕ) (ha : 1 ≤ a) :
    a.primeFactors.card < (a * (a + 1)).primeFactors.card := by
  have nz : a * (a + 1) ≠ 0 := by positivity
  have sub : a.primeFactors ⊆ (a * (a + 1)).primeFactors := by
    intro p hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_left dv _, nz⟩
  obtain ⟨q, _, dv, _, pr, _⟩ := leastDivisor (a + 1) (by omega)
  have new : q ∈ (a * (a + 1)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_right dv _, nz⟩
  refine Finset.card_lt_card ⟨sub, fun back => pr.not_dvd_one ?_⟩
  exact (Nat.dvd_add_right (Nat.mem_primeFactors.mp (back new)).2.1).mp dv

-- Index zero represents the first term.
private def term : ℕ → ℕ
  | 0 => 2
  | r + 1 => term r * (term r + 1)

private lemma count (r : ℕ) : 1 ≤ term r ∧ r + 1 ≤ (term r).primeFactors.card := by
  induction r with
  | zero => simp [term, Nat.prime_two.primeFactors]
  | succ r ih =>
    rw [term]
    exact ⟨Nat.mul_pos ih.1 (Nat.succ_pos _), Nat.succ_le_of_lt (ih.2.trans_lt (grows _ ih.1))⟩

/-- nt.primes.infinite.proof-n-times-n-plus-one -/
theorem successiveProducts : Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  let k := fin.toFinset.card
  have sub : (term k).primeFactors ⊆ fin.toFinset :=
    fun _ hp => fin.mem_toFinset.mpr (Nat.mem_primeFactors.mp hp).1
  exact Nat.not_succ_le_self k ((count k).2.trans (Finset.card_le_card sub))

/-- nt.primes.gaps.proof -/
theorem gaps (k : ℕ) (_hk : 1 ≤ k) :
    ∃ b : ℕ, ∀ i < k, 1 < b + i ∧ ¬ (b + i).Prime := by
  let M := (k + 1).factorial
  refine ⟨M + 2, ?_⟩
  intro i hi
  have pos : 0 < M := Nat.factorial_pos _
  have dv : 2 + i ∣ M := Nat.dvd_factorial (by omega) (by omega)
  rw [add_assoc]
  exact ⟨by omega, fun pr => (Nat.prime_def_lt'.mp pr).2 (2+i)
    (by omega) (by omega) (dvd_add dv (dvd_refl _))⟩

/-- nt.primes.false-euclid-prime.witness -/
theorem euclidWitness :
    (Finset.range 14).filter Nat.Prime = {2,3,5,7,11,13} ∧
    2+1 = 3 ∧ Nat.Prime 3 ∧ 2*3+1 = 7 ∧ Nat.Prime 7 ∧
    2*3*5+1 = 31 ∧ Nat.Prime 31 ∧ 2*3*5*7+1 = 211 ∧ Nat.Prime 211 ∧
    2*3*5*7*11+1 = 2311 ∧ Nat.Prime 2311 ∧
    2*3*5*7*11*13+1 = 30031 ∧ 30031 = 59*509 ∧ ¬ Nat.Prime 30031 ∧
    Nat.Prime 59 ∧ Nat.Prime 509 ∧ 13 < 59 ∧ 13 < 509 ∧
    (∀ q : ℕ, q.Prime → q ∣ 30031 → q = 59 ∨ q = 509) ∧
    ∀ (l : List ℕ) (b q : ℕ), (∀ p : ℕ, p.Prime → p ≤ b → p ∈ l) →
      q.Prime → q ∣ l.prod + 1 → q ∉ l ∧ b < q := by
  have fac : 30031 = 59*509 := by
    symm
    calc
      59 * 509 = 59 * 500 + 59 * 9 := by decide
      _ = 29500 + 531 := by decide
      _ = 30031 := by decide
  have composite : ¬ Nat.Prime 30031 := fun pr =>
    (Nat.prime_def_lt'.mp pr).2 59 (by decide) (by decide) ⟨509, fac⟩
  have h : Nat.Prime 59 := by norm_num
  have g : Nat.Prime 509 := by norm_num
  refine ⟨by decide, rfl, by norm_num, rfl, by norm_num, rfl, by norm_num,
    rfl, by norm_num, rfl, by norm_num, rfl, fac, composite, h, g, by decide, by decide, ?_, ?_⟩
  case refine_2 =>
    intro l b q initial pr dv
    have out : q ∉ l := fun mem =>
      pr.not_dvd_one ((Nat.dvd_add_right (List.dvd_prod mem)).mp dv)
    exact ⟨out, lt_of_not_ge fun le => out (initial q pr le)⟩
  intro q pr dv
  rw [fac] at dv
  rcases pr.dvd_mul.mp dv with a | b
  · exact .inl ((h.eq_one_or_self_of_dvd q a).resolve_left pr.ne_one)
  · exact .inr ((g.eq_one_or_self_of_dvd q b).resolve_left pr.ne_one)

end Arche.Lessons.Primes.Elementary
