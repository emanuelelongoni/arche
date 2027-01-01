import Mathlib

/-!
Certificates for the worked solutions of exercises on generators and the totient function
(16, 17) and on the group axioms (1-8, 10, 11).
-/

open scoped ArithmeticFunction.Moebius Pointwise

namespace Arche.Lessons.Sol.L1.B21

/-- The Moebius rule for Euler's function. -/
theorem totient_moebius_rule (n : ℕ) (hn : 0 < n) :
    (Nat.totient n : ℤ) = ∑ e ∈ n.divisors, μ e * ((n / e : ℕ) : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).1
    (fun m _ => by exact_mod_cast Nat.sum_totient m) n hn
  rw [← h, ← Nat.sum_divisorsAntidiagonal (fun a b => μ a * ((b : ℕ) : ℤ))]
  simp

/-- `x.grp.foundations.generators-and-totient.16.solution` -/
theorem ex_totient16 :
    (∀ f : ℕ → ℕ, (∀ n, 0 < n → ∑ d ∈ n.divisors, f d = n) →
        ∀ n, 0 < n → f n = Nat.totient n) ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map Nat.totient
      = [1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4] ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      (Nat.totient p : ℤ) = (p : ℤ) / 1 - (p : ℤ) / p ∧
      (Nat.totient (p ^ 2) : ℤ) = ((p : ℤ) ^ 2) / 1 - ((p : ℤ) ^ 2) / p ∧
      (Nat.totient (p * q) : ℤ) =
        ((p : ℤ) * q) / 1 - ((p : ℤ) * q) / p - ((p : ℤ) * q) / q + ((p : ℤ) * q) / (p * q) ∧
      (Nat.totient (p ^ 2 * q) : ℤ) =
        ((p : ℤ) ^ 2 * q) / 1 - ((p : ℤ) ^ 2 * q) / p - ((p : ℤ) ^ 2 * q) / q
          + ((p : ℤ) ^ 2 * q) / (p * q)) ∧
    (∀ e : ℕ, (μ e ≠ 0 ↔ Squarefree e) ∧
      (Squarefree e → μ e = (-1) ^ e.primeFactorsList.length)) ∧
    (∀ n : ℕ, 0 < n → (Nat.totient n : ℤ) = ∑ e ∈ n.divisors, μ e * ((n / e : ℕ) : ℤ)) ∧
    (12 - 6 - 4 + 2 = 4 ∧ Nat.totient 12 = 4) ∧
    ((30 : ℤ) - 15 - 10 - 6 + 5 + 3 + 2 - 1 = 8 ∧ Nat.totient 30 = 8) := by
  refine ⟨?_, by decide, ?_, ?_, totient_moebius_rule, by decide, by decide⟩
  · intro f hf n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h1 := hf n hn
      have h2 := Nat.sum_totient n
      rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at h1 h2
      have h3 : ∑ d ∈ n.properDivisors, f d = ∑ d ∈ n.properDivisors, Nat.totient d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Nat.mem_properDivisors] at hd
        exact ih d hd.2 (Nat.pos_of_dvd_of_pos hd.1 hn)
      omega
  · intro p q hp hq hpq
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hq1 : 1 ≤ q := hq.one_lt.le
    have e2 : Nat.totient (p ^ 2) = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp two_pos]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.totient_prime hp, Int.ediv_one, Int.ediv_self hp0]
      push_cast [hp1]; ring
    · rw [e2, Int.ediv_one, pow_two, Int.mul_ediv_cancel _ hp0]
      push_cast [hp1]; ring
    · rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq, Int.ediv_one,
        Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel _ hq0,
        Int.ediv_self (mul_ne_zero hp0 hq0)]
      push_cast [hp1, hq1]; ring
    · have h1 : ((p : ℤ) ^ 2 * q) / p = p * q := by
        rw [show (p : ℤ) ^ 2 * q = p * (p * q) by ring, Int.mul_ediv_cancel_left _ hp0]
      have h2 : ((p : ℤ) ^ 2 * q) / q = (p : ℤ) ^ 2 := Int.mul_ediv_cancel _ hq0
      have h3 : ((p : ℤ) ^ 2 * q) / (p * q) = p := by
        rw [show (p : ℤ) ^ 2 * q = p * (p * q) by ring,
          Int.mul_ediv_cancel _ (mul_ne_zero hp0 hq0)]
      rw [Nat.totient_mul (hcop.pow_left 2), e2, Nat.totient_prime hq, Int.ediv_one, h1, h2, h3]
      push_cast [hp1, hq1]; ring
  · intro e
    exact ⟨ArithmeticFunction.moebius_ne_zero_iff_squarefree, fun h => by
      rw [ArithmeticFunction.moebius_apply_of_squarefree h,
        ArithmeticFunction.cardFactors_apply]⟩

/-- The sum of the primitive `n`-th roots of unity. -/
noncomputable def S (n : ℕ) : ℂ := ∑ z ∈ primitiveRoots n ℂ, z

theorem sum_S_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, S d = if n = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  set w := Complex.exp (2 * Real.pi * Complex.I / n)
  have hT : ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z = ∑ j ∈ Finset.range n, w ^ j := by
    have himg : Polynomial.nthRootsFinset n (1 : ℂ) = (Finset.range n).image (w ^ ·) := by
      ext z
      rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
      constructor
      · intro hz
        have : NeZero n := ⟨hn.ne'⟩
        obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact ⟨i, Finset.mem_range.2 hi, h⟩
      · rintro ⟨i, _, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [himg, Finset.sum_image]
    intro i hi j hj h
    exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have hdisj : Set.PairwiseDisjoint (↑n.divisors : Set ℕ) (fun i => primitiveRoots i ℂ) :=
    fun a _ b _ hab => IsPrimitiveRoot.disjoint hab
  unfold S
  rw [← Finset.sum_biUnion hdisj, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, hT]
  split_ifs with h
  · subst h; simp
  · exact hζ.geom_sum_eq_zero (by omega)

theorem S_eq_moebius (n : ℕ) (hn : 0 < n) : S n = (μ n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := sum_S_divisors n hn
    have h2 : ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      have h' := congrArg (Int.cast : ℤ → ℂ) h
      push_cast at h'
      exact h'
    rw [← h2, ← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, Finset.sum_cons] at h1
    have h3 : ∑ d ∈ n.properDivisors, S d = ∑ d ∈ n.properDivisors, (μ d : ℂ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.mem_properDivisors] at hd
      exact ih d hd.2 (Nat.pos_of_dvd_of_pos hd.1 hn)
    rw [h3] at h1
    exact add_right_cancel h1

/-- `x.grp.foundations.generators-and-totient.17.solution` -/
theorem ex_totient17 :
    (∀ n, S n = ∑ z ∈ primitiveRoots n ℂ, z) ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map S = [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0] ∧
    (∀ n, 0 < n → ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z = if n = 1 then 1 else 0) ∧
    (∀ n, 0 < n → ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z = ∑ d ∈ n.divisors, S d) ∧
    (∀ n, 0 < n → S n = (μ n : ℂ)) := by
  have hdec : ∀ n, 0 < n → ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z
      = ∑ d ∈ n.divisors, S d := by
    intro n hn
    have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
    have hdisj : Set.PairwiseDisjoint (↑n.divisors : Set ℕ) (fun i => primitiveRoots i ℂ) :=
      fun a _ b _ hab => IsPrimitiveRoot.disjoint hab
    unfold S
    rw [← Finset.sum_biUnion hdisj, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  refine ⟨fun _ => rfl, ?_, fun n hn => (hdec n hn).trans (sum_S_divisors n hn), hdec,
    S_eq_moebius⟩
  have hm : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n => μ n)
      = [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0] := by
    have p : ∀ p : ℕ, p.Prime → μ p = -1 := fun p hp => ArithmeticFunction.moebius_apply_prime hp
    have sq : ∀ n : ℕ, ¬ Squarefree n → μ n = 0 := fun n h =>
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree h
    have nsq : ∀ n d : ℕ, d ≠ 1 → d * d ∣ n → μ n = 0 := fun n d hd h =>
      sq n fun hs => hd (Nat.isUnit_iff.1 (hs d h))
    have two : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → μ (a * b) = 1 := fun a b ha hb h => by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        ((Nat.coprime_primes ha hb).2 h), p a ha, p b hb]; norm_num
    have h6 : μ 6 = 1 := two 2 3 Nat.prime_two Nat.prime_three (by omega)
    have h10 : μ 10 = 1 := two 2 5 Nat.prime_two Nat.prime_five (by omega)
    simp only [List.map_cons, List.map_nil, ArithmeticFunction.moebius_apply_one,
      p 2 Nat.prime_two, p 3 Nat.prime_three, p 5 Nat.prime_five, p 7 (by norm_num),
      p 11 (by norm_num), nsq 4 2 (by omega) (by norm_num), nsq 8 2 (by omega) (by norm_num),
      nsq 9 3 (by omega) (by norm_num), nsq 12 2 (by omega) (by norm_num), h6, h10]
  have h := congrArg (List.map (Int.cast : ℤ → ℂ)) hm
  simp only [List.map_cons, List.map_nil, Int.cast_one, Int.cast_neg, Int.cast_zero] at h
  rw [← h]
  simp only [List.map_cons, List.map_nil]
  rw [S_eq_moebius 1 (by omega), S_eq_moebius 2 (by omega), S_eq_moebius 3 (by omega),
    S_eq_moebius 4 (by omega), S_eq_moebius 5 (by omega), S_eq_moebius 6 (by omega),
    S_eq_moebius 7 (by omega), S_eq_moebius 8 (by omega), S_eq_moebius 9 (by omega),
    S_eq_moebius 10 (by omega), S_eq_moebius 11 (by omega), S_eq_moebius 12 (by omega)]

/-- `x.grp.foundations.group-axioms.01.solution` -/
theorem ex_axioms01 :
    -- (a)
    (¬ ∃ b : ℕ, 1 + b = 0) ∧
    -- (b)
    (((1 : ℤ) - 2) - 3 = -4 ∧ (1 : ℤ) - (2 - 3) = 2) ∧
    -- (c)
    ((∀ a b : ℚ, 0 < a → 0 < b → 0 < a * b) ∧ (∀ a b c : ℚ, a * b * c = a * (b * c)) ∧
      (0 : ℚ) < 1 ∧ (∀ a : ℚ, 1 * a = a ∧ a * 1 = a) ∧
      (∀ a : ℚ, 0 < a → 0 < 1 / a ∧ a * (1 / a) = 1 ∧ (1 / a) * a = 1)) ∧
    -- (d)
    ((∀ a b : ℤ, Even a → Even b → Even (a + b)) ∧ (∀ a b c : ℤ, a + b + c = a + (b + c)) ∧
      Even (0 : ℤ) ∧ (∀ a : ℤ, 0 + a = a ∧ a + 0 = a) ∧
      (∀ a : ℤ, Even a → Even (-a) ∧ a + -a = 0 ∧ -a + a = 0)) ∧
    -- (e)
    (Odd (1 : ℤ) ∧ ¬ Odd ((1 : ℤ) + 1) ∧
      ¬ ∃ e : ℤ, Odd e ∧ ∀ a : ℤ, Odd a → e + a = a ∧ a + e = a) ∧
    -- (f)
    (let op : ℝ → ℝ → ℝ := fun a b => a + b - 1;
      (∀ a b c, op (op a b) c = a + b + c - 2 ∧ op a (op b c) = a + b + c - 2) ∧
      (∀ a, op 1 a = a ∧ op a 1 = a) ∧ (∀ a, op a (2 - a) = 1 ∧ op (2 - a) a = 1)) ∧
    -- (g)
    (let T : Set ℂ := {1, -1, Complex.I, -Complex.I};
      (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∧ (∀ a b c : ℂ, a * b * c = a * (b * c)) ∧
      (1 : ℂ) ∈ T ∧ (∀ a ∈ T, ∃ b ∈ T, a * b = 1 ∧ b * a = 1)) ∧
    -- (h)
    (((1 : ℝ) / 1) / 2 = 1 / 2 ∧ (1 : ℝ) / (1 / 2) = 2 ∧ (∀ a : ℝ, a / 1 = a) ∧
      (1 : ℝ) / 2 ≠ 2 ∧ (∀ e : ℝ, e ≠ 0 → (∀ a : ℝ, a ≠ 0 → a / e = a) → e = 1)) := by
  refine ⟨by omega, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a b => mul_pos, mul_assoc, one_pos, fun a => ⟨one_mul a, mul_one a⟩,
      fun a ha => ⟨by positivity, by field_simp, by field_simp⟩⟩
  · exact ⟨fun a b => Even.add, add_assoc, ⟨0, rfl⟩, fun a => ⟨zero_add a, add_zero a⟩,
      fun a ha => ⟨ha.neg, add_neg_cancel a, neg_add_cancel a⟩⟩
  · refine ⟨odd_one, by decide, ?_⟩
    rintro ⟨e, he, h⟩
    have := (h 1 odd_one).1
    have e0 : e = 0 := by omega
    rw [e0] at he
    exact absurd he (by decide)
  · refine ⟨fun a b c => ⟨by ring, by ring⟩, fun a => ⟨by ring, by ring⟩,
      fun a => ⟨by ring, by ring⟩⟩
  · refine ⟨?_, mul_assoc, by simp, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨1, by simp, by simp, by simp⟩
      · exact ⟨-1, by simp, by simp, by simp⟩
      · exact ⟨-Complex.I, by simp, by simp, by simp⟩
      · exact ⟨Complex.I, by simp, by simp, by simp⟩
  · refine ⟨by norm_num, by norm_num, div_one, by norm_num, ?_⟩
    intro e he h
    have := h 1 one_ne_zero
    field_simp at this
    exact this.symm

/-- `x.grp.foundations.group-axioms.02.solution` -/
theorem ex_axioms02 :
    (∀ x : ZMod 12, IsUnit x ↔ x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11) ∧
    ((1 : ZMod 12) * 1 = 1 ∧ (1 : ZMod 12) * 5 = 5 ∧ (1 : ZMod 12) * 7 = 7 ∧
      (1 : ZMod 12) * 11 = 11 ∧
      (5 : ZMod 12) * 1 = 5 ∧ (5 : ZMod 12) * 5 = 1 ∧ (5 : ZMod 12) * 7 = 11 ∧
      (5 : ZMod 12) * 11 = 7 ∧
      (7 : ZMod 12) * 1 = 7 ∧ (7 : ZMod 12) * 5 = 11 ∧ (7 : ZMod 12) * 7 = 1 ∧
      (7 : ZMod 12) * 11 = 5 ∧
      (11 : ZMod 12) * 1 = 11 ∧ (11 : ZMod 12) * 5 = 7 ∧ (11 : ZMod 12) * 7 = 5 ∧
      (11 : ZMod 12) * 11 = 1) ∧
    Nat.card (ZMod 12)ˣ = 4 ∧
    (∀ u : (ZMod 12)ˣ, u * u = 1 ∧ u⁻¹ = u) ∧
    IsEmpty ((ZMod 12)ˣ ≃* Multiplicative (ZMod 4)) := by
  have hsq : ∀ u : (ZMod 12)ˣ, u * u = 1 := by decide
  refine ⟨?_, by decide, ?_, fun u => ⟨hsq u, inv_eq_of_mul_eq_one_right (hsq u)⟩, ⟨fun e => ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨u, rfl⟩
      revert u; decide
    · rintro (rfl | rfl | rfl | rfl)
      · exact isUnit_one
      · exact .of_mul_eq_one (5 : ZMod 12) (by decide)
      · exact .of_mul_eq_one (7 : ZMod 12) (by decide)
      · exact .of_mul_eq_one (11 : ZMod 12) (by decide)
  · rw [Nat.card_eq_fintype_card]; decide
  · have h := hsq (e.symm (Multiplicative.ofAdd 1))
    rw [← map_mul] at h
    have h' := congrArg e h
    rw [e.apply_symm_apply, e.map_one] at h'
    exact absurd h' (by decide)

theorem const_group_iff (S : Type*) (u : S) :
    (∃ g : Group S, ∀ a b : S, g.mul a b = u) ↔ Subsingleton S := by
  constructor
  · rintro ⟨g, hg⟩
    have h : ∀ a : S, a = u := fun a => by
      letI := g
      have : (1 : S) * a = u := hg 1 a
      rwa [one_mul] at this
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  · intro h
    let g : Group S :=
      { mul := fun _ _ => u
        one := u
        inv := fun _ => u
        mul_assoc := fun _ _ _ => rfl
        one_mul := fun _ => Subsingleton.elim _ _
        mul_one := fun _ => Subsingleton.elim _ _
        inv_mul_cancel := fun _ => rfl }
    exact ⟨g, fun _ _ => rfl⟩

/-- `x.grp.foundations.group-axioms.03.solution` -/
theorem ex_axioms03 :
    (∀ (S : Type*) (u : S),
      let op : S → S → S := fun _ _ => u;
      (∀ a b c, op (op a b) c = u ∧ op a (op b c) = u) ∧ (∀ a b, op a b = op b a) ∧
      ((∃ ε : S, ∀ a, op ε a = a ∧ op a ε = a) → ∀ a : S, a = u) ∧
      (Nontrivial S → ¬ ∃ ε : S, ∀ a, op ε a = a ∧ op a ε = a) ∧
      ((∃ g : Group S, ∀ a b : S, g.mul a b = u) ↔ Subsingleton S)) ∧
    ¬ (∀ (S : Type) (u : S), ∃ g : Group S, ∀ a b : S, g.mul a b = u) := by
  constructor
  · intro S u op
    have hid : (∃ ε : S, ∀ a, op ε a = a ∧ op a ε = a) → ∀ a : S, a = u :=
      fun ⟨_, h⟩ a => (h a).1.symm
    refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, hid, fun hS h => ?_, const_group_iff S u⟩
    obtain ⟨a, b, hab⟩ := hS
    exact hab ((hid h a).trans (hid h b).symm)
  · intro h
    have := (const_group_iff Bool true).1 (h Bool true)
    exact Bool.false_ne_true (Subsingleton.elim _ _)

theorem group_cancel {M : Type*} (g : Group M) {a b c : M} (h : g.mul a b = g.mul a c) :
    b = c := by
  letI := g
  exact mul_left_cancel (a := a) h

theorem group_with_one (X : Type*) [Finite X] (x0 : X) : ∃ g : Group X, g.one = x0 := by
  classical
  have : Nonempty X := ⟨x0⟩
  have hn : Nat.card X ≠ 0 := Nat.card_pos.ne'
  have : NeZero (Nat.card X) := ⟨hn⟩
  have e : Multiplicative (ZMod (Nat.card X)) ≃ X :=
    Multiplicative.toAdd.trans
      ((Finite.equivFinOfCardEq (Nat.card_zmod (Nat.card X))).trans (Finite.equivFin X).symm)
  let f := e.trans (Equiv.swap (e 1) x0)
  refine ⟨f.symm.group, ?_⟩
  change f.symm.symm 1 = x0
  simp [f]

theorem small_comm (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hc : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4
      ∨ Nat.card G = 5 := by omega
  have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hG
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card hG
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  rcases hc with h1 | h2 | h3 | h4 | h5
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact prime 2 Nat.prime_two h2
  · exact prime 3 Nat.prime_three h3
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h4]; norm_num)
    exact this.is_comm.comm a b
  · exact prime 5 Nat.prime_five h5

/-- `x.grp.foundations.group-axioms.04.solution` -/
theorem ex_axioms04 :
    -- (a)
    (¬ ∀ (M : Type) [s : Semigroup M] [Finite M] [Nonempty M],
        ∃ g : Group M, ∀ a b : M, g.mul a b = s.mul a b) ∧
    ((∀ a : ZMod 2, 1 * a = a ∧ a * 1 = a) ∧ ∀ b : ZMod 2, 0 * b ≠ 1) ∧
    -- (b)
    (∀ (X : Type*) [Finite X] [Nonempty X], Nonempty (Group X)) ∧
    -- (c)
    (∀ (X : Type*) [Finite X] (x0 : X), ∃ g : Group X, g.one = x0) ∧
    -- (d)
    (¬ ∀ (X : Type) [Finite X] [Nonempty X], ∃ g : Group X, ∃ a b : X, g.mul a b ≠ g.mul b a) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ a b : G, a * b = b * a) ∧
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) := by
  refine ⟨?_, by decide, ?_, fun X _ x0 => group_with_one X x0, ?_,
    fun G _ _ h a b => small_comm G h a b, ?_, by decide⟩
  · intro h
    obtain ⟨g, hg⟩ := h (ZMod 2)
    letI := g
    have hg' : ∀ a b : ZMod 2, g.mul a b = a * b := fun a b => hg a b
    have key : ∀ a b c : ZMod 2, g.mul a b = g.mul a c → b = c :=
      fun a b c h => group_cancel g h
    have h01 := key 0 0 1 (by rw [hg', hg']; decide)
    exact absurd h01 (by decide)
  · intro X _ _
    obtain ⟨g, _⟩ := group_with_one X (Classical.arbitrary X)
    exact ⟨g⟩
  · intro h
    obtain ⟨g, a, b, hab⟩ := h Unit
    exact hab (Subsingleton.elim _ _)
  · rw [Nat.card_eq_fintype_card]; decide

/-- `x.grp.foundations.group-axioms.05.solution` -/
theorem ex_axioms05 :
    (∀ a b n q d : ℤ, a * b - 1 = q * n → 0 < d → d ∣ a → d ∣ n →
      d ∣ a * b - q * n ∧ a * b - q * n = 1 ∧ d = 1) ∧
    (∀ (n : ℕ) (a b : ℤ), (a : ZMod n) * (b : ZMod n) = 1 → Int.gcd a n = 1) := by
  have main : ∀ a b n q d : ℤ, a * b - 1 = q * n → 0 < d → d ∣ a → d ∣ n →
      d ∣ a * b - q * n ∧ a * b - q * n = 1 ∧ d = 1 := by
    intro a b n q d h hd ha hn
    have h1 : d ∣ a * b - q * n := dvd_sub (ha.mul_right b) (hn.mul_left q)
    have h2 : a * b - q * n = 1 := by omega
    exact ⟨h1, h2, Int.eq_one_of_dvd_one hd.le (h2 ▸ h1)⟩
  refine ⟨main, fun n a b h => ?_⟩
  have h' : ((a * b - 1 : ℤ) : ZMod n) = 0 := by push_cast; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  obtain ⟨q, hq⟩ := h'
  rcases Nat.eq_zero_or_pos (Int.gcd a n) with h0 | h0
  · rw [Int.gcd_eq_zero_iff] at h0
    obtain ⟨ha, hn⟩ := h0
    rw [ha, hn] at hq
    simp at hq
  · have := (main a b n q (Int.gcd a n) (by rw [hq]; ring) (by exact_mod_cast h0)
      (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)).2.2
    exact_mod_cast this

/-- The bijection from the integers to the natural numbers used in part (b). -/
def h (k : ℤ) : ℕ := if 0 ≤ k then (2 * k).toNat else (-2 * k - 1).toNat

/-- Its inverse. -/
def hinv (m : ℕ) : ℤ := if m % 2 = 0 then (m : ℤ) / 2 else -(((m : ℤ) + 1) / 2)

theorem hinv_h (k : ℤ) : hinv (h k) = k := by
  unfold h hinv; split_ifs <;> omega

theorem h_hinv (m : ℕ) : h (hinv m) = m := by
  unfold h hinv; split_ifs <;> omega

/-- `x.grp.foundations.group-axioms.06.solution` -/
theorem ex_axioms06 :
    -- (a)
    (let op : ℤ → ℤ → ℤ := fun a b => a + b - 5;
      (∀ a b c, op (op a b) c = a + b + c - 10 ∧ op a (op b c) = a + b + c - 10) ∧
      (∀ b, op 5 b = b ∧ op b 5 = b) ∧ (∀ a, op a (10 - a) = 5 ∧ op (10 - a) a = 5)) ∧
    -- (b)
    (Function.Bijective h ∧ (∀ m, h (hinv m) = m) ∧ (∀ k, hinv (h k) = k) ∧
      (let op : ℕ → ℕ → ℕ := fun m m' => h (hinv m + hinv m');
        (∀ a b c, op (op a b) c = op a (op b c)) ∧ (∀ a, op 0 a = a ∧ op a 0 = a) ∧
        (∀ a, ∃ b, op a b = 0 ∧ op b a = 0) ∧ op 1 2 = 0 ∧ op 3 3 = 7)) ∧
    -- (c)
    (let op : ℝ → ℝ → ℝ := fun x y => x * y / (1 - x - y + 2 * x * y);
      let I : Set ℝ := Set.Ioo 0 1;
      (∀ x ∈ I, ∀ y ∈ I, 0 < 1 - x - y + 2 * x * y ∧ op x y ∈ I) ∧
      (∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, op (op x y) z = op x (op y z)) ∧
      (1 / 2 : ℝ) ∈ I ∧ (∀ y ∈ I, op (1 / 2) y = y ∧ op y (1 / 2) = y) ∧
      (∀ x ∈ I, 1 - x ∈ I ∧ op x (1 - x) = 1 / 2 ∧ op (1 - x) x = 1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro op
    refine ⟨fun a b c => ⟨?_, ?_⟩, fun b => ⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩ <;>
      simp only [op] <;> ring
  · refine ⟨⟨Function.LeftInverse.injective hinv_h, Function.RightInverse.surjective h_hinv⟩,
      h_hinv, hinv_h, ?_⟩
    intro op
    have h0 : hinv 0 = 0 := by decide
    have z : h 0 = 0 := by decide
    refine ⟨fun a b c => ?_, fun a => ?_, fun a => ⟨h (-hinv a), ?_, ?_⟩, by decide, by decide⟩
    · simp only [op, hinv_h, add_assoc]
    · simp only [op, h0, zero_add, add_zero, h_hinv, and_self]
    · simp only [op, hinv_h, add_neg_cancel, z]
    · simp only [op, hinv_h, neg_add_cancel, z]
  · intro op I
    have pos : ∀ x y : ℝ, x ∈ I → y ∈ I → 0 < 1 - x - y + 2 * x * y := by
      rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
      nlinarith [mul_pos hx0 hy0, mul_pos (sub_pos.2 hx1) (sub_pos.2 hy1)]
    have mem : ∀ x y : ℝ, x ∈ I → y ∈ I → op x y ∈ I := by
      intro x y hx hy
      have d := pos x y hx hy
      obtain ⟨hx0, hx1⟩ := hx
      obtain ⟨hy0, hy1⟩ := hy
      refine ⟨div_pos (mul_pos hx0 hy0) d, ?_⟩
      simp only [op]
      rw [div_lt_one d]
      nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hy1)]
    have half : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    refine ⟨fun x hx y hy => ⟨pos x y hx hy, mem x y hx hy⟩, ?_, half, ?_, ?_⟩
    · intro x hx y hy z hz
      have d1 := (pos x y hx hy).ne'
      have d2 := (pos y z hy hz).ne'
      have d3 := (pos _ z (mem x y hx hy) hz).ne'
      have d4 := (pos x _ hx (mem y z hy hz)).ne'
      simp only [op] at d3 d4 ⊢
      have l : 1 - x * y / (1 - x - y + 2 * x * y) - z + 2 * (x * y / (1 - x - y + 2 * x * y)) * z
          = ((1 - x - y + 2 * x * y) * (1 - z) - x * y * (1 - 2 * z))
              / (1 - x - y + 2 * x * y) := by
        rw [eq_div_iff d1]
        generalize 1 - x - y + 2 * x * y = d at d1 ⊢
        field_simp; ring
      have r : 1 - x - y * z / (1 - y - z + 2 * y * z) + 2 * x * (y * z / (1 - y - z + 2 * y * z))
          = ((1 - y - z + 2 * y * z) * (1 - x) - y * z * (1 - 2 * x))
              / (1 - y - z + 2 * y * z) := by
        rw [eq_div_iff d2]
        generalize 1 - y - z + 2 * y * z = d at d2 ⊢
        field_simp; ring
      rw [l, r, div_mul_eq_mul_div, ← mul_div_assoc, div_div_div_cancel_right₀ d1,
        div_div_div_cancel_right₀ d2]
      congr 1 <;> ring
    · intro y hy
      have e1 : (1 : ℝ) - 1 / 2 - y + 2 * (1 / 2) * y = 1 / 2 := by ring
      have e2 : (1 : ℝ) - y - 1 / 2 + 2 * y * (1 / 2) = 1 / 2 := by ring
      constructor <;> simp only [op]
      · rw [e1]; ring
      · rw [e2]; ring
    · intro x hx
      have hx' : 1 - x ∈ I := ⟨sub_pos.2 hx.2, by linarith [hx.1]⟩
      have d1 := (pos x _ hx hx').ne'
      have d2 := (pos _ x hx' hx).ne'
      refine ⟨hx', ?_, ?_⟩ <;> simp only [op]
      · rw [div_eq_iff d1]; ring
      · rw [div_eq_iff d2]; ring

/-- `x.grp.foundations.group-axioms.07.solution` -/
theorem ex_axioms07 :
    (∀ (G : Type*) [Group G] [Finite G] (a b c : G), Nat.card G = 4 →
      a ≠ 1 → b ≠ 1 → c ≠ 1 → a ≠ b → a ≠ c → b ≠ c → a * a = b →
      (1 * 1 = (1 : G) ∧ 1 * a = a ∧ 1 * b = b ∧ 1 * c = c) ∧
      (a * 1 = a ∧ a * a = b ∧ a * b = c ∧ a * c = 1) ∧
      (b * 1 = b ∧ b * a = c ∧ b * b = 1 ∧ b * c = a) ∧
      (c * 1 = c ∧ c * a = 1 ∧ c * b = a ∧ c * c = b) ∧
      (∀ i j : ZMod 4, (![1, a, b, c] : Fin 4 → G) i * (![1, a, b, c] : Fin 4 → G) j
        = (![1, a, b, c] : Fin 4 → G) (i + j : ZMod 4))) ∧
    (let R : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0];
      Function.Injective (fun i : ZMod 4 => R ^ i.val) ∧ R ^ 4 = 1 ∧
      (∀ i j : ZMod 4, R ^ i.val * R ^ j.val = R ^ (i + j).val) ∧
      (∀ i : ZMod 4, R ^ i.val * R ^ (-i).val = 1 ∧ R ^ (-i).val * R ^ i.val = 1)) ∧
    (∃ a b c : Multiplicative (ZMod 4), Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a * a = b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ a b c hG ha hb hc hab hac hbc haa
    classical
    have := Fintype.ofFinite G
    have huniv : ({1, a, b, c} : Finset G) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← Nat.card_eq_fintype_card, hG]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hbc
      · simp [hab, hac]
      · simp [ha.symm, hb.symm, hc.symm]
    have all : ∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c := fun x => by
      have := Finset.mem_univ x
      rw [← huniv] at this
      simpa using this
    have hacm : a * c = 1 := by
      rcases all (a * c) with h | h | h | h
      · exact h
      · exact absurd (mul_left_cancel (h.trans (mul_one a).symm)) hc
      · exact absurd (mul_left_cancel (h.trans haa.symm)) hac.symm
      · exact absurd (mul_right_cancel (h.trans (one_mul c).symm)) ha
    have habm : a * b = c := by
      rcases all (a * b) with h | h | h | h
      · exact absurd (mul_left_cancel (h.trans hacm.symm)) hbc
      · exact absurd (mul_left_cancel (h.trans (mul_one a).symm)) hb
      · exact absurd (mul_right_cancel (h.trans (one_mul b).symm)) ha
      · exact h
    have hca : c * a = 1 := by
      rw [eq_inv_of_mul_eq_one_right hacm, inv_mul_cancel]
    have hba : b * a = c := by rw [← haa, mul_assoc, haa, habm]
    have hbb : b * b = 1 := by
      calc b * b = a * (a * b) := by rw [← mul_assoc, haa]
        _ = 1 := by rw [habm, hacm]
    have hcb : c * b = a := by
      rw [← haa, ← mul_assoc, hca, one_mul]
    have hbcm : b * c = a := by
      rw [← habm, ← mul_assoc, hba, hcb]
    have hcc : c * c = b := by
      calc c * c = c * (a * b) := by rw [habm]
        _ = b := by rw [← mul_assoc, hca, one_mul]
    refine ⟨⟨one_mul _, one_mul _, one_mul _, one_mul _⟩, ⟨mul_one _, haa, habm, hacm⟩,
      ⟨mul_one _, hba, hbb, hbcm⟩, ⟨mul_one _, hca, hcb, hcc⟩, fun i j => ?_⟩
    change Fin 4 at i j
    change _ = (![1, a, b, c] : Fin 4 → G) (i + j)
    fin_cases i <;> fin_cases j <;>
      simp [haa, habm, hacm, hba, hbb, hbcm, hca, hcb, hcc]
  · intro R
    refine ⟨?_, by decide, by decide, by decide⟩
    unfold Function.Injective; decide
  · refine ⟨.ofAdd 1, .ofAdd 2, .ofAdd 3, ?_, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
    rw [Nat.card_eq_fintype_card]; rfl

theorem univ_mul_nonempty (G : Type*) [Group G] (B : Set G) (hB : B.Nonempty) :
    Set.univ * B = Set.univ := by
  obtain ⟨b, hb⟩ := hB
  exact Set.eq_univ_of_forall fun g =>
    ⟨g * b⁻¹, Set.mem_univ _, b, hb, inv_mul_cancel_right g b⟩

theorem nonempty_subsets_group_iff (G : Type*) [Group G] :
    (∃ g : Group {s : Set G // s.Nonempty},
        ∀ A B : {s : Set G // s.Nonempty}, (g.mul A B).1 = A.1 * B.1) ↔ Subsingleton G := by
  constructor
  · rintro ⟨g, hg⟩
    letI := g
    have hg' : ∀ A B : {s : Set G // s.Nonempty}, (A * B).1 = A.1 * B.1 := hg
    let U : {s : Set G // s.Nonempty} := ⟨Set.univ, Set.univ_nonempty⟩
    let E : {s : Set G // s.Nonempty} := ⟨{1}, Set.singleton_nonempty _⟩
    have hUU : U * U = U := Subtype.ext (by rw [hg']; exact univ_mul_nonempty G _ Set.univ_nonempty)
    have hU : U = 1 := mul_left_cancel (a := U) (hUU.trans (mul_one U).symm)
    have hEE : E * E = E := Subtype.ext (by rw [hg']; simp [E])
    have hE : E = 1 := mul_left_cancel (a := E) (hEE.trans (mul_one E).symm)
    have h := congrArg Subtype.val (hU.trans hE.symm)
    have h' : (Set.univ : Set G) = {1} := h
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ ({1} : Set G) := h' ▸ Set.mem_univ x
    have hy : y ∈ ({1} : Set G) := h' ▸ Set.mem_univ y
    exact (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm
  · intro hG
    have : Subsingleton {s : Set G // s.Nonempty} := by
      refine ⟨fun A B => Subtype.ext ?_⟩
      rw [Subsingleton.eq_univ_of_nonempty A.2, Subsingleton.eq_univ_of_nonempty B.2]
    let E : {s : Set G // s.Nonempty} := ⟨{1}, Set.singleton_nonempty _⟩
    let g : Group {s : Set G // s.Nonempty} :=
      { mul := fun A B => ⟨A.1 * B.1, A.2.mul B.2⟩
        one := E
        inv := fun A => A
        mul_assoc := fun _ _ _ => Subsingleton.elim _ _
        one_mul := fun _ => Subsingleton.elim _ _
        mul_one := fun _ => Subsingleton.elim _ _
        inv_mul_cancel := fun _ => Subsingleton.elim _ _ }
    exact ⟨g, fun _ _ => rfl⟩

/-- `x.grp.foundations.group-axioms.08.solution` -/
theorem ex_axioms08 :
    -- (a)
    (∀ (G : Type*) [Group G],
      (∀ B : Set G, ∅ * B = ∅ ∧ ∅ * B ≠ 1) ∧
      ¬ ∃ g : Group (Set G), ∀ A B : Set G, g.mul A B = Set.image2 (· * ·) A B) ∧
    -- (b)
    (∀ (G : Type*) [Group G],
      (∀ A B : Set G, A.Nonempty → B.Nonempty → (A * B).Nonempty) ∧
      (∀ B : Set G, B.Nonempty → Set.univ * B = Set.univ) ∧
      ((∃ g : Group {s : Set G // s.Nonempty},
          ∀ A B : {s : Set G // s.Nonempty}, (g.mul A B).1 = A.1 * B.1) ↔ Subsingleton G)) ∧
    (¬ ∃ g : Group {s : Set (Multiplicative (ZMod 2)) // s.Nonempty},
        ∀ A B : {s : Set (Multiplicative (ZMod 2)) // s.Nonempty}, (g.mul A B).1 = A.1 * B.1) ∧
    -- (c)
    (∀ (G : Type*) [Group G],
      (∀ A : Set G, IsUnit A ↔ ∃ g : G, A = {g}) ∧
      (∀ g h : G, ({g} : Set G) * {h} = {g * h}) ∧
      (∀ g : G, ({g} : Set G) * {g⁻¹} = 1 ∧ ({g⁻¹} : Set G) * {g} = 1) ∧
      Function.Injective (fun g : G => ({g} : Set G))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    refine ⟨fun B => ⟨Set.empty_mul, ?_⟩, ?_⟩
    · rw [Set.empty_mul]
      exact (Set.singleton_nonempty (1 : G)).ne_empty.symm
    · rintro ⟨g, hg⟩
      letI := g
      have key : ∀ x y z : Set G, g.mul x y = g.mul x z → y = z :=
        fun x y z h => group_cancel g h
      have h := key ∅ ∅ Set.univ (by rw [hg, hg, Set.image2_empty_left, Set.image2_empty_left])
      exact Set.empty_ne_univ h
  · intro G _
    exact ⟨fun A B hA hB => hA.mul hB, univ_mul_nonempty G, nonempty_subsets_group_iff G⟩
  · intro h
    have := (nonempty_subsets_group_iff (Multiplicative (ZMod 2))).1 h
    exact absurd (Subsingleton.elim (Multiplicative.ofAdd (0 : ZMod 2)) (.ofAdd 1)) (by decide)
  · intro G _
    refine ⟨fun A => ?_, fun g h => Set.singleton_mul_singleton, fun g => ?_,
      Set.singleton_injective⟩
    · rw [Set.isUnit_iff]
      exact ⟨fun ⟨g, h, _⟩ => ⟨g, h⟩, fun ⟨g, h⟩ => ⟨g, h, Group.isUnit g⟩⟩
    · simp [Set.singleton_one]

/-- `x.grp.foundations.group-axioms.10.solution` -/
theorem ex_axioms10 :
    -- lines B, C, D, E, A, F
    (∀ (G : Type*) [Group G] (X : Type*) (f : G ≃ X) (x y z : X),
      let op : X → X → X := fun x y => f (f.symm x * f.symm y);
      let a := f.symm x; let b := f.symm y; let c := f.symm z;
      (op x y = f (a * b) ∧ f.symm (op x y) = a * b) ∧
      op (op x y) z = f ((a * b) * c) ∧
      (f.symm (op y z) = b * c ∧ op x (op y z) = f (a * (b * c))) ∧
      (a * b) * c = a * (b * c) ∧
      op (op x y) z = op x (op y z)) ∧
    -- line G
    (∀ (G : Type*) [Group G] (X : Type*) (f : G ≃ X),
      let op : X → X → X := fun x y => f (f.symm x * f.symm y);
      (∀ x y, op x y = op y x) ↔ ∀ a b : G, a * b = b * a) ∧
    (∃ x y z : Equiv.Perm (Fin 3), x * y * z ≠ z * (x * y)) ∧
    -- line H
    (∃ op : Fin 2 → Fin 2 → Fin 2,
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z → op (op x y) z = op x (op y z)) ∧
      ¬ ∀ x y z, op (op x y) z = op x (op y z)) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro G _ X f x y z op a b c
    have h1 : f.symm (op x y) = a * b := f.symm_apply_apply _
    have h2 : f.symm (op y z) = b * c := f.symm_apply_apply _
    have h3 : op (op x y) z = f ((a * b) * c) := by
      show f (f.symm (op x y) * c) = _
      rw [h1]
    have h4 : op x (op y z) = f (a * (b * c)) := by
      show f (a * f.symm (op y z)) = _
      rw [h2]
    exact ⟨⟨rfl, h1⟩, h3, ⟨h2, h4⟩, mul_assoc a b c,
      by rw [h3, h4, mul_assoc]⟩
  · intro G _ X f op
    constructor
    · intro h a b
      have := h (f a) (f b)
      simp only [op, Equiv.symm_apply_apply] at this
      exact f.injective this
    · intro h x y
      simp only [op, h (f.symm x)]
  · refine ⟨fun x _ => x + 1, by decide, by decide⟩

/-- `x.grp.foundations.group-axioms.11.solution` -/
theorem ex_axioms11 :
    Nat.card (ZMod 2250)ˣ = 600 ∧
    2250 = 2 * 3 ^ 2 * 5 ^ 3 ∧
    Nat.totient 2250 = 600 ∧
    (∀ d ∈ Nat.divisors 2250,
      ((Finset.Ioc 0 2250).filter (fun a => d ∣ a)).card = 2250 / d) ∧
    ((Finset.Ioc 0 2250).filter (fun a => 2 ∣ a ∨ 3 ∣ a ∨ 5 ∣ a)).card = 1650 ∧
    (1125 + 750 + 450) - (375 + 225 + 150) + 75 = 1650 ∧
    2250 - 1650 = 600 ∧
    (2250 : ℚ) * (1 - 1 / 2) * (1 - 1 / 3) * (1 - 1 / 5) = 600 ∧
    Nat.totient 2 = 1 ∧ Nat.totient 9 = 6 ∧ Nat.totient 125 = 100 ∧
    Nat.totient 2250 = Nat.totient 2 * Nat.totient 9 * Nat.totient 125 := by
  have h9 : Nat.totient 9 = 6 := by decide
  have h125 : Nat.totient 125 = 100 := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num, Nat.totient_prime_pow Nat.prime_five (by norm_num)]
    norm_num
  have hprod : Nat.totient 2250 = Nat.totient 2 * Nat.totient 9 * Nat.totient 125 := by
    rw [show (2250 : ℕ) = 2 * 9 * 125 by norm_num,
      Nat.totient_mul (show Nat.Coprime (2 * 9) 125 by norm_num),
      Nat.totient_mul (show Nat.Coprime 2 9 by norm_num)]
  have ht : Nat.totient 2250 = 600 := by rw [hprod, h9, h125, Nat.totient_two]
  refine ⟨?_, by norm_num, ht, fun d _ => Nat.Ioc_filter_dvd_card_eq_div _ _, by decide +kernel,
    by norm_num, by norm_num, by norm_num, Nat.totient_two, h9, h125, hprod⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ht]

end Arche.Lessons.Sol.L1.B21
