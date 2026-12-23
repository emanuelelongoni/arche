import Mathlib

namespace Arche.Lessons.Primes.EulerProduct
open Finset
noncomputable section

def H (N : ℕ) := ∑ n ∈ Ioc 0 N, 1 / (n : ℝ)
def factor (p : ℕ) : ℝ := 1 / (1 - 1 / (p : ℝ))

private lemma geo {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ i ∈ range (e+1), (1 / (p : ℝ))^i ≤ factor p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let x := 1 / (p : ℝ)
  have hx : x < 1 := (div_lt_one (by linarith : (0:ℝ) < p)).mpr h
  apply (le_div_iff₀ (sub_pos.mpr hx)).2
  have t := geom_sum_mul x (e+1)
  have u : 0 ≤ x^(e+1) := by unfold x; positivity
  change (∑ i ∈ range (e+1), x^i) * (1-x) ≤ 1
  linarith

private lemma powers (P : Finset ℕ) {N e n : ℕ}
    (cover : ∀ p : ℕ, p.Prime → p ≤ N → p ∈ P)
    (he : N < 2^e) (hn : n ∈ Ioc 0 N) :
    (∀ p ∈ P, n.factorization p ∈ range (e+1)) ∧
    n = ∏ p ∈ P, p ^ n.factorization p := by
  obtain ⟨pos, le⟩ := mem_Ioc.mp hn
  have sub : n.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact cover p pr ((Nat.le_of_dvd pos d).trans le)
  constructor
  · intro p _
    apply mem_range.mpr
    by_cases h : p.Prime
    · have b := calc
        2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left h.two_le _
        _ ≤ n := Nat.le_of_dvd pos (Nat.ordProj_dvd n p)
        _ < 2^e := le.trans_lt he
      by_contra! hle
      exact b.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
    · simp [Nat.factorization_eq_zero_of_not_prime n h]
  · exact (Nat.prod_primeFactors_pow_factorization pos.ne').trans
      (prod_subset sub (by
        intro p _ hp
        have z : n.factorization p = 0 := by
          exact Finsupp.notMem_support_iff.mp hp
        simp [z]))

private lemma expansion (P : Finset ℕ) {N e : ℕ}
    (cover : ∀ p : ℕ, p.Prime → p ≤ N → p ∈ P)
    (he : N < 2^e) :
    H N ≤ ∏ p ∈ P, ∑ i ∈ range (e+1), (1 / (p : ℝ))^i := by
  let a := fun (n p : ℕ) (_ : p ∈ P) => n.factorization p
  let w := fun (b : ∀ p ∈ P, ℕ) => ∏ p ∈ P.attach, (1 / (p.val : ℝ)) ^ b p.val p.property
  have inj : Set.InjOn a ↑(Ioc 0 N) := by
    intro m hm n hn eq
    refine (powers P cover he hm).2.trans (Eq.trans ?_ (powers P cover he hn).2.symm)
    exact prod_congr rfl fun p hp => congrArg (p ^ ·) (congrFun (congrFun eq p) hp)
  rw [prod_sum P (fun _ => range (e+1)) (fun p i => (1 / (p : ℝ))^i)]
  calc
    H N = ∑ b ∈ (Ioc 0 N).image a, w b := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro n hn
      change 1 / (n : ℝ) = ∏ p ∈ P.attach, (1 / (p.val : ℝ)) ^ n.factorization p.val
      rw [prod_attach P (fun p => (1 / (p : ℝ)) ^ n.factorization p)]
      simp only [div_pow, one_pow, prod_div_distrib, prod_const_one]
      exact congrArg (fun x : ℕ => 1 / (x : ℝ)) (powers P cover he hn).2 |>.trans (by push_cast; rfl)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
        exact mem_pi.mpr (powers P cover he hn).1
      · intros
        exact prod_nonneg fun _ _ => by positivity

private lemma upper (N : ℕ) (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p)
    (cover : ∀ p : ℕ, p.Prime → p ≤ N → p ∈ P) :
    H N ≤ ∏ p ∈ P, factor p := by
  apply (expansion P cover (Nat.lt_two_pow_self (n := N))).trans
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
    (fun p hp => geo (pr p hp) _)

private lemma blocks (k : ℕ) : 1 + (k : ℝ)/2 ≤ H (2^k) := by
  induction k with
  | zero => norm_num [H, show Ioc 0 (1:ℕ) = {1} by decide]
  | succ k ih =>
    have le : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
    have block : (1:ℝ)/2 ≤ ∑ n ∈ Ioc ((2:ℕ)^k) (2^(k+1)), 1 / (n : ℝ) := by
      calc
        _ = ∑ _n ∈ Ioc ((2:ℕ)^k) (2^(k+1)), 1 / (2:ℝ)^(k+1) := by
          rw [sum_const, Nat.card_Ioc, show (2:ℕ)^(k+1)-2^k = 2^k by rw [pow_succ]; omega,
            nsmul_eq_mul]
          push_cast
          rw [pow_succ]
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro n hn
          obtain ⟨l,r⟩ := mem_Ioc.mp hn
          exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.zero_le _).trans_lt l)
            (by exact_mod_cast r)
    unfold H at *
    rw [← sum_Ioc_consecutive (fun n => 1 / (n:ℝ)) (Nat.zero_le _) le]
    push_cast
    linarith

/-- nt.primes.euler-product.proof, finite expansion and dyadic blocks. -/
theorem eulerProduct :
    (∀ N : ℕ, 1 ≤ N → ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      (∀ p : ℕ, p.Prime → p ≤ N → p ∈ P) → H N ≤ ∏ p ∈ P, factor p) ∧
    (∀ k : ℕ, 1 + (k : ℝ)/2 ≤ H (2^k)) :=
  ⟨fun N _ => upper N, blocks⟩

/-- nt.primes.infinite.proof-harmonic-series -/
theorem infiniteHarmonic : Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  let P := fin.toFinset
  let C := ∏ p ∈ P, factor p
  have bound : ∀ N, H N ≤ C := fun N => upper N P
    (fun _ h => fin.mem_toFinset.mp h) (fun _ h _ => fin.mem_toFinset.mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C)
  linarith [blocks k, bound (2^k)]

private lemma exponential {p : ℕ} (hp : p.Prime) :
    factor p ≤ Real.exp (2 / (p : ℝ)) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have a : (0 : ℝ) < p - 1 := by linarith
  have b : (0 : ℝ) < p := by linarith
  calc
    factor p = 1 / ((p : ℝ)-1) + 1 := by
      unfold factor
      rw [show 1 - 1 / (p : ℝ) = (p - 1 : ℝ) / p by field_simp]
      field_simp
      ring
    _ ≤ _ := Real.add_one_le_exp _
    _ ≤ _ := Real.exp_le_exp.mpr ((div_le_div_iff₀ a b).mpr (by linarith))

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

lemma logarithmic (k : ℕ) :
    Real.log (1 + (k : ℝ)/2) / 2 ≤ ∑ p ∈ primes (2^k), 1 / (p : ℝ) := by
  let P := primes (2^k)
  have pr : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have cover : ∀ p : ℕ, p.Prime → p ≤ 2^k → p ∈ P :=
    fun _ h l => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr l),h⟩
  have chain := calc
    1 + (k : ℝ)/2 ≤ H (2^k) := blocks k
    _ ≤ ∏ p ∈ P, factor p := upper _ P pr cover
    _ ≤ ∏ p ∈ P, Real.exp (2 / (p : ℝ)) := by
      apply prod_le_prod₀ _ (fun p hp => exponential (pr p hp))
      intro p hp
      have h : (1 : ℝ) < p := by exact_mod_cast (pr p hp).one_lt
      exact div_nonneg zero_le_one (sub_nonneg.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr h).le)
    _ = Real.exp (2 * ∑ p ∈ P, 1 / (p : ℝ)) := by
      rw [mul_sum, Real.exp_sum]
      simp only [← mul_div_assoc, mul_one]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr chain

/-- nt.primes.reciprocals.proof-euler-product -/
theorem reciprocals (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ C < ∑ p ∈ S, 1 / (p : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * Real.exp (2*C))
  refine ⟨primes (2^k), fun _ h => (mem_filter.mp h).2, lt_of_lt_of_le ?_ (logarithmic k)⟩
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm, Real.lt_log_iff_exp_lt (by positivity)]
  linarith

end
end Arche.Lessons.Primes.EulerProduct
