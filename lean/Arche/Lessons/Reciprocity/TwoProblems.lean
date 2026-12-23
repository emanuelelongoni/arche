import Mathlib

namespace Arche.Lessons.Reciprocity.TwoProblems

private lemma growth {m : ℕ} (hm : 4 ≤ m) : 2*m+2 < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- x.nt.reciprocity.mersenne.solution -/
theorem mersenne {p q : ℕ} (_hp : p.Prime) (h : p % 4 = 3)
    (e : q = 2*p+1) (hq : q.Prime) :
    q ∣ 2^p-1 ∧ (3 < p → 1 < q ∧ q < 2^p-1 ∧ ¬ Nat.Prime (2^p-1)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have sq2 : IsSquare (2 : ZMod q) :=
    (ZMod.exists_sq_eq_two_iff (by omega)).2 (.inr (by omega))
  have nz : (2 : ZMod q) ≠ 0 := by
    exact_mod_cast (show (↑(2 : ℕ) : ZMod q) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have pow : (2 : ZMod q)^p = 1 := by
    simpa [show q/2 = p by omega] using (ZMod.euler_criterion q nz).mp sq2
  have div : q ∣ 2^p-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show 1 ≤ 2^p by change 0 < _; positivity)]
    simp [pow]
  refine ⟨div, fun hp => ?_⟩
  have lt : q < 2^p-1 := by have := growth hp; omega
  exact ⟨hq.one_lt, lt, Nat.not_prime_of_dvd_of_ne div hq.ne_one lt.ne⟩

example : 2^11-1 = 2047 ∧ 2047 = 23*89 ∧ 2^3-1 = 7 ∧ Nat.Prime 7 := by decide

/-- x.nt.reciprocity.seven-mod-eight.solution, part (a). -/
theorem divisor {x p : ℕ} (hx : 1 ≤ x) (hp : p.Prime) (hd : p ∣ 2*x^2-1) :
    (2*(x : ZMod p))^2 = 2 ∧ (p%8 = 1 ∨ p%8 = 7) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have big : 1 ≤ 2*x^2 := by have : 0 < x := hx; change 0 < _; positivity
  have odd : p ≠ 2 := by
    intro he
    rw [he] at hd
    omega
  have eq : 2*(x : ZMod p)^2 = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub big] at hd
    simpa using sub_eq_zero.mp hd
  have root : (2*(x : ZMod p))^2 = 2 := calc
    _ = 2*(2*(x : ZMod p)^2) := by ring
    _ = 2 := by rw [eq, mul_one]
  exact ⟨root, (ZMod.exists_sq_eq_two_iff odd).1 ⟨2*x, by rw [← sq, root]⟩⟩

private lemma large {n p : ℕ} (hp : p.Prime) (hd : p ∣ 2*n.factorial^2-1) :
    n < p := by
  by_contra! h
  have d : p ∣ 2*n.factorial^2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_factorial hp.pos h) (by decide : 2 ≠ 0)) _
  have := Nat.factorial_pos n
  have big : 1 ≤ 2*n.factorial^2 := by change 0 < _; positivity
  have diff := Nat.dvd_sub d hd
  rw [Nat.sub_sub_self big] at diff
  exact hp.not_dvd_one diff

/-- x.nt.reciprocity.seven-mod-eight.solution, the factorial construction. -/
theorem factorialPrime (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ 2*n.factorial^2-1 ∧ p%8 = 7 := by
  let N := 2*n.factorial^2-1
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
  have pos := Nat.factorial_pos n
  have form : 2*n.factorial^2 = 8*k^2 := by rw [hk]; ring
  have kpos : 0 < k := by omega
  have : 0 < k^2 := by positivity
  have big : 7 ≤ N := by unfold N; omega
  have rem : N%8 = 7 := by unfold N; omega
  by_contra! bad
  have factors : ∀ p ∈ N.primeFactorsList, p ≡ 1 [MOD 8] := by
    intro p h
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (by omega : N ≠ 0)).mp h
    exact (divisor pos hp hd).2.resolve_right (bad p hp (large hp hd) hd)
  have prod : ∀ l : List ℕ, (∀ p ∈ l, p ≡ 1 [MOD 8]) → l.prod ≡ 1 [MOD 8] := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons a l ih =>
      intro h
      simpa using (h a (by simp)).mul (ih fun p hp => h p (by simp [hp]))
  have h := prod _ factors
  rw [Nat.prod_primeFactorsList (by omega)] at h
  change N%8 = 1 at h
  omega

/-- x.nt.reciprocity.seven-mod-eight.solution, infinitude. -/
theorem infiniteSeven : Set.Infinite {p : ℕ | p.Prime ∧ p%8 = 7} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p,hp,h,_,r⟩ := factorialPrime (max n 2) (le_max_right ..)
  exact ⟨p, ⟨hp,r⟩, by omega⟩

/-- x.nt.reciprocity.seven-mod-eight.solution, both answers. -/
theorem seven :
    (∀ x p : ℕ, 1 ≤ x → p.Prime → p ∣ 2*x^2-1 →
      (2*(x : ZMod p))^2 = 2 ∧ (p%8 = 1 ∨ p%8 = 7)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ 2*n.factorial^2-1 ∧ p%8 = 7) ∧
    Set.Infinite {p : ℕ | p.Prime ∧ p%8 = 7} :=
  ⟨fun _ _ => divisor, factorialPrime, infiniteSeven⟩

end Arche.Lessons.Reciprocity.TwoProblems
