import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.Multiplicative
open Finset ArithmeticFunction
open scoped ArithmeticFunction

variable {R : Type*} [CommSemiring R] {f g : ArithmeticFunction R}

lemma exponent {n p : ℕ} (h : p ∈ n.primeFactors) : 0 < n.factorization p := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)

lemma expand (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  have aux (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      f (∏ p ∈ s, p ^ n.factorization p) = ∏ p ∈ s, f (p ^ n.factorization p) := by
    induction s using Finset.induction_on with
    | empty => simp [hf.1]
    | @insert p s hp ih =>
      rw [prod_insert hp, prod_insert hp, hf.2, ih (subset_trans (subset_insert ..) hs)]
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs (mem_insert_self ..)))
        (Nat.prime_of_mem_primeFactors (hs (mem_insert_of_mem hq)))).mpr
          (by rintro rfl; contradiction)).pow_left _).pow_right _
  simpa only [← Nat.prod_primeFactors_pow_factorization hn] using aux _ (Subset.refl _)

lemma agree (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → f (p^k) = g (p^k)) : f = g := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [expand hf hn, expand hg hn]
  exact prod_congr rfl fun p hp => h p (Nat.prime_of_mem_primeFactors hp) _ (exponent hp)

/-- nt.functions.multiplicative.proof (a), arbitrary prescribed values. -/
theorem prescribe (a : ℕ → ℕ → R) :
    ∃! F : ArithmeticFunction R, F.IsMultiplicative ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → F (p^k) = a p k := by
  let F : ArithmeticFunction R := ⟨fun n => if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, a p (n.factorization p), by simp⟩
  have valF {n : ℕ} (hn : n ≠ 0) : F n = ∏ p ∈ n.primeFactors, a p (n.factorization p) := ite_eq_right hn
  have mult : F.IsMultiplicative := by
    refine ⟨by simp [valF], fun {m n} h => ?_⟩
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have dis : Disjoint m.primeFactors n.primeFactors := by
      exact disjoint_left.mpr fun p hp hq =>
        Nat.coprime_primeFactorsList_disjoint h (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
    rw [valF (mul_ne_zero hm hn), valF hm, valF hn, Nat.primeFactors_mul hm hn, prod_union dis]
    congr 1
    · exact prod_congr rfl fun p hp => by rw [Nat.factorization_eq_of_coprime_left h (List.mem_toFinset.mp hp)]
    · exact prod_congr rfl fun p hp => by rw [Nat.factorization_eq_of_coprime_right h (List.mem_toFinset.mp hp)]
  have pp (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) : F (p^k) = a p k := by
    rw [valF (pow_ne_zero _ hp.ne_zero), ← Nat.support_factorization, hp.factorization_pow]
    simp [Finsupp.support_single _ hk.ne']
  exact ⟨F, ⟨mult, pp⟩, fun G h => agree h.1 mult fun p hp k hk =>
    (h.2 p hp k hk).trans (pp p hp k hk).symm⟩

lemma splitSum {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) (u : ℕ → R) :
    ∑ d ∈ (m*n).divisors, u d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, u (a*b) := by
  rw [← sum_product (f := fun x : ℕ × ℕ => u (x.1*x.2))]
  symm
  have recover (x : ℕ × ℕ) (hx : x ∈ m.divisors ×ˢ n.divisors) :
      (Nat.gcd (x.1*x.2) m, Nat.gcd (x.1*x.2) n) = x := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have a := (Nat.mem_divisors.mp ha).1
    have b := (Nat.mem_divisors.mp hb).1
    exact Prod.ext (by rw [mul_comm]; exact Nat.gcd_mul_of_coprime_of_dvd (h.symm.coprime_dvd_left b) a) (Nat.gcd_mul_of_coprime_of_dvd (h.coprime_dvd_left a) b)
  refine sum_bij (fun x _ => x.1*x.2) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp a).1
      (Nat.mem_divisors.mp b).1, mul_ne_zero hm hn⟩
  · intro x hx y hy e
    exact (recover x hx).symm.trans (by rw [e, recover y hy])
  · intro d hd
    refine ⟨(d.gcd m,d.gcd n), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hm⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hn⟩⟩, ?_⟩
    exact dvd_antisymm ((h.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right
      (Nat.gcd_dvd_right d n)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
      (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.mem_divisors.mp hd).1)

lemma conv (f g : ArithmeticFunction R) (n : ℕ) :
    (f*g) n = ∑ d ∈ n.divisors, f d * g (n/d) :=
  Nat.sum_divisorsAntidiagonal fun a b => f a * g b

/-- nt.functions.multiplicative.proof (b), split the divisor sum. -/
theorem convolution (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    (f*g).IsMultiplicative := by
  refine ⟨by simp [hf.1,hg.1], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [conv, splitSum hm hn h, conv, conv, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have A := (Nat.mem_divisors.mp ha).1
  have B := (Nat.mem_divisors.mp hb).1
  rw [Nat.mul_div_mul_comm A B, hf.2 ((h.coprime_dvd_left A).coprime_dvd_right B),
    hg.2 ((h.coprime_dvd_left (Nat.div_dvd_of_dvd A)).coprime_dvd_right (Nat.div_dvd_of_dvd B))]
  ring

section
variable {A : Type*} [CommRing A] {F G : ArithmeticFunction A}

/-- nt.functions.multiplicative.proof (c), interpolate the inverse and compare convolutions. -/
theorem inverse (hf : F.IsMultiplicative) : ∃ G, F * G = 1 ∧ G.IsMultiplicative := by
  obtain ⟨u, rfl⟩ := isUnit_iff_isUnit_apply_one.mpr (show IsUnit (F 1) by rw [hf.1]; exact isUnit_one)
  let g : ArithmeticFunction A := ↑u⁻¹
  have inv : (u : ArithmeticFunction A) * g = 1 := u.mul_inv
  have g1 : g 1 = 1 := by
    have e := congrArg (fun t : ArithmeticFunction A => t 1) inv
    simpa [hf.1] using e
  obtain ⟨H, ⟨hH,pp⟩, _⟩ := prescribe (fun p k => g (p^k))
  have eq : (u : ArithmeticFunction A) * H = 1 := by
    apply agree (convolution hf hH) isMultiplicative_one
    intro p hp k _
    conv_rhs => rw [← inv]
    rw [conv, conv, Nat.divisors_prime_pow hp, sum_map, sum_map]
    refine sum_congr rfl fun j hj => ?_
    change u.val (p^j) * H (p^k / p^j) = u.val (p^j) * g (p^k / p^j)
    have div : p^k / p^j = p^(k-j) := by
      apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos j)
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [div]
    rcases Nat.eq_zero_or_pos (k-j) with e|e
    · simp [e,hH.1,g1]
    rw [pp p hp _ e]
  have same : H = g := u.mul_right_inj.mp (eq.trans inv.symm)
  exact ⟨g, inv, same ▸ hH⟩

def Complete (F : ArithmeticFunction A) := F 1 = 1 ∧ ∀ m n, F (m*n) = F m * F n

/-- nt.functions.false-completely-multiplicative.witness, the general obstruction. -/
theorem obstruction (hf : Complete F) (hg : Complete G) (p : ℕ) (hp : p.Prime) :
    (F*G) p ^ 2 - (F*G) (p^2) = F p * G p ∧
    (F p * G p ≠ 0 → ¬ Complete (F*G)) ∧ (F*G).IsMultiplicative := by
  have e : (F*G) p ^ 2 - (F*G) (p^2) = F p * G p := by
    rw [conv, conv, hp.divisors, Nat.divisors_prime_pow hp, sum_map]
    simp [sum_range_succ, hp.ne_one.symm, Nat.div_self hp.pos,
      Nat.pow_two, Nat.mul_div_cancel _ hp.pos, Nat.div_self (Nat.mul_pos hp.pos hp.pos),
      hf.1,hg.1,hf.2,hg.2]
    ring
  refine ⟨e, fun h c => h ?_, convolution ⟨hf.1,fun {_ _} _ => hf.2 ..⟩ ⟨hg.1,fun {_ _} _ => hg.2 ..⟩⟩
  rw [← e, sq, sq, c.2, sub_self]
end

/-- nt.functions.false-completely-multiplicative.witness, two constant functions. -/
theorem four : (∀ n : ℕ, (zeta * zeta) n = n.divisors.card) ∧ Complete (↑zeta : ArithmeticFunction ℤ) ∧
    (zeta * zeta) 2 * (zeta * zeta) 2 = 4 ∧ (zeta * zeta) 4 = 3 := by
  refine ⟨fun n => ?_, ⟨by simp, fun m n => ?_⟩, ?_⟩
  · rw [zeta_mul_apply]
    calc
      _ = ∑ _ ∈ n.divisors, (1 : ℕ) := sum_congr rfl fun d hd =>
        zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
      _ = _ := by simp
  · by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [zeta_apply, hm, hn]
  · rw [zeta_mul_apply, zeta_mul_apply]
    decide

/-- nt.functions.multiplicative.proof, all three assertions in a commutative ring. -/
theorem rules {A : Type*} [CommRing A] :
    (∀ a : ℕ → ℕ → A, ∃! F : ArithmeticFunction A, F.IsMultiplicative ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → F (p^k) = a p k) ∧
    (∀ F G : ArithmeticFunction A, F.IsMultiplicative → G.IsMultiplicative →
      (F*G).IsMultiplicative) ∧
    (∀ F : ArithmeticFunction A, F.IsMultiplicative → ∃ G, F*G = 1 ∧ G.IsMultiplicative) :=
  ⟨prescribe, fun _ _ => convolution, fun _ => inverse⟩

/-- nt.functions.false-completely-multiplicative.witness, numerical and general failures. -/
theorem witness {A : Type*} [CommRing A] :
    Complete (↑zeta : ArithmeticFunction ℤ) ∧
    (∀ n : ℕ, (zeta*zeta) n = n.divisors.card) ∧
    (zeta*zeta) 2 * (zeta*zeta) 2 = 4 ∧ (zeta*zeta) 4 = 3 ∧
    ¬ Complete ((↑zeta : ArithmeticFunction ℤ) * (↑zeta : ArithmeticFunction ℤ)) ∧
    ∀ F G : ArithmeticFunction A, Complete F → Complete G → ∀ p : ℕ, p.Prime →
      (F*G) p ^ 2 - (F*G) (p^2) = F p * G p ∧
      (F p * G p ≠ 0 → ¬ Complete (F*G)) ∧ (F*G).IsMultiplicative := by
  refine ⟨four.2.1,four.1,four.2.2.1,four.2.2.2,?_,fun _ _ hf hg => obstruction hf hg⟩
  exact (obstruction four.2.1 four.2.1 2 Nat.prime_two).2.1 (by simp [zeta_apply])

end Arche.Lessons.ArithmeticFunctions.Multiplicative
