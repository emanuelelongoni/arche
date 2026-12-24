import Arche.Lessons.Statistics.SharedB
import Arche.Lessons.LimitTheorems.Helly
import Arche.Lessons.LimitTheorems.Weak
import Mathlib.Topology.ContinuousMap.Weierstrass

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Statistics.DeFinetti
open SharedB

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Fin 2}

/-- The number of ones among the first `N` results. -/
def total (X : ℕ → Ω → Fin 2) (N : ℕ) (ω : Ω) : ℕ := ones fun i : Fin N => X i ω

/-- The chance of a sample without replacement: `(m)ₖ (N-m)ₙ₋ₖ / (N)ₙ`. -/
def draw (n k N m : ℕ) : ℝ :=
  ((m.descFactorial k * (N - m).descFactorial (n - k) : ℕ) : ℝ) / (N.descFactorial n : ℝ)

/-! ### Step 1: a sample without replacement -/

/-- Lists with the same sum differ by a permutation. -/
lemma arrange {N : ℕ} {x y : Fin N → Fin 2} (h : ones x = ones y) :
    ∃ π : Equiv.Perm (Fin N), y = x ∘ π := by
  classical
  rw [ones_eq_card, ones_eq_card] at h
  let E : {i // y i = 1} ≃ {i // x i = 1} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, h])
  refine ⟨E.extendSubtype, funext fun i => ?_⟩
  have two : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
  by_cases hi : y i = 1
  · exact hi.trans (E.extendSubtype_mem i hi).symm
  · exact (two _ hi).trans (two _ (E.extendSubtype_not_mem i hi)).symm

/-- The probability of an event that depends on the first `N` results. -/
lemma event (m : ∀ i, Measurable (X i)) {N : ℕ} (q : (Fin N → Fin 2) → Prop) [DecidablePred q] :
    P.real {ω | q fun i => X i ω} = ∑ x ∈ Finset.univ.filter q, P.real (word X x) := by
  have mm : Measurable fun ω (i : Fin N) => X i ω := Measurable.of_eval fun i => m i
  have s : MeasurableSet {ω | q fun i => X i ω} := mm (Set.toFinite {x | q x}).measurableSet
  have e := expand (P := P) m (n := N) fun x => if q x then 1 else 0
  rw [Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at e
  rw [← e, ← mul_one (P.real _), ← smul_eq_mul, ← integral_indicator_const _ s]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp [Set.indicator_apply])

/-- The number of lists of length `n + r` with `m` ones that begin with `e`. -/
lemma beginnings {n r m : ℕ} (e : Fin n → Fin 2) :
    (Finset.univ.filter fun x : Fin (n + r) → Fin 2 =>
      (fun i => x (Fin.castAdd r i)) = e ∧ ones x = m).card =
      if ones e ≤ m then r.choose (m - ones e) else 0 := by
  have sum (y : Fin r → Fin 2) : ones (Fin.append e y) = ones e + ones y := by
    simp [ones, Fin.sum_univ_add]
  have c : (Finset.univ.filter fun x : Fin (n + r) → Fin 2 =>
      (fun i => x (Fin.castAdd r i)) = e ∧ ones x = m).card =
      (Finset.univ.filter fun y : Fin r → Fin 2 => ones e + ones y = m).card := by
    refine Finset.card_nbij' (fun x i => x (Fin.natAdd n i)) (fun y => Fin.append e y) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, b⟩ : (fun i => x (Fin.castAdd r i)) = e ∧ ones x = m := by simpa using hx
      have : ones e + ones (fun i => x (Fin.natAdd n i)) = m := by
        rw [← b, ← a]; simp only [ones, Fin.sum_univ_add]
      simpa using this
    · intro y hy
      have hy : ones e + ones y = m := by simpa using hy
      simpa [sum] using hy
    · intro x hx
      obtain ⟨a, b⟩ : (fun i => x (Fin.castAdd r i)) = e ∧ ones x = m := by simpa using hx
      simp only [← a]
      exact Fin.append_castAdd_natAdd
    · intro y _
      funext i
      simp
  rw [c]
  split_ifs with h
  · rw [← card_ones]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _
    omega

/-- The quotient of the two binomial numbers, cleared of denominators. -/
lemma quotient {n r m k : ℕ} (hk : k ≤ n) (hm : m ≤ n + r) :
    (if k ≤ m then r.choose (m - k) else 0) * (n + r).descFactorial n =
      (n + r).choose m * (m.descFactorial k * (n + r - m).descFactorial (n - k)) := by
  split_ifs with h
  · by_cases h' : n - k ≤ n + r - m
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h'
      have r' : r = a + b := by omega
      have f1 := Nat.factorial_mul_descFactorial (show k ≤ k + a by omega)
      have f2 := Nat.factorial_mul_descFactorial h'
      have f3 := Nat.factorial_mul_descFactorial (show n ≤ n + r by omega)
      have f4 := Nat.choose_mul_factorial_mul_factorial hm
      have f5 := Nat.choose_mul_factorial_mul_factorial (show a ≤ r by omega)
      rw [show k + a - k = a by omega] at f1 ⊢
      rw [show n + r - (k + a) - (n - k) = b by omega] at f2
      rw [show n + r - n = r by omega] at f3
      rw [show r - a = b by omega] at f5
      have pa := Nat.factorial_pos a
      have pb := Nat.factorial_pos b
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pa pb)
      calc _ = (r.choose a * a.factorial * b.factorial) * (n + r).descFactorial n := by ring
        _ = (n + r).choose (k + a) * (k + a).factorial * (n + r - (k + a)).factorial := by
            rw [f5, f3, f4]
        _ = _ := by rw [← f1, ← f2]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.descFactorial_of_lt (by omega :
        n + r - m < n - k)]
      simp
  · rw [Nat.descFactorial_of_lt (by omega : m < k)]
    simp

/-- The chance is a proportion, so it lies between zero and one. -/
lemma draw_eq {n r m : ℕ} (e : Fin n → Fin 2) (hm : m ≤ n + r) :
    draw n (ones e) (n + r) m = ((Finset.univ.filter fun x : Fin (n + r) → Fin 2 =>
      (fun i => x (Fin.castAdd r i)) = e ∧ ones x = m).card : ℝ) / ((n + r).choose m : ℝ) := by
  have a : (0 : ℝ) < (n + r).descFactorial n := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have b : (0 : ℝ) < (n + r).choose m := by exact_mod_cast Nat.choose_pos hm
  rw [draw, div_eq_div_iff a.ne' b.ne', beginnings]
  have := quotient (ones_le e) hm
  rw [mul_comm]
  exact_mod_cast this.symm

lemma draw_mem {n r m : ℕ} (e : Fin n → Fin 2) (hm : m ≤ n + r) :
    0 ≤ draw n (ones e) (n + r) m ∧ draw n (ones e) (n + r) m ≤ 1 := by
  constructor
  · unfold draw; positivity
  · rw [draw_eq e hm]
    apply div_le_one_of_le₀ _ (by positivity)
    rw [← card_ones]
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2

/-- Step 1, as a product formula for every `m`. -/
lemma joint (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {n r l : ℕ} (hn : 1 ≤ n)
    (e : Fin n → Fin 2) (hl : l ≤ n + r) :
    P.real (word X e ∩ {ω | total X (n + r) ω = l}) =
      draw n (ones e) (n + r) l * P.real {ω | total X (n + r) ω = l} := by
  classical
  obtain ⟨x₀, h₀⟩ : ∃ x₀ : Fin (n + r) → Fin 2, ones x₀ = l := by
    have : 0 < (Finset.univ.filter fun x : Fin (n + r) → Fin 2 => ones x = l).card := by
      rw [card_ones]; exact Nat.choose_pos hl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp this
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  -- All lists with `l` ones have the same probability.
  have all (x : Fin (n + r) → Fin 2) (hx : ones x = l) : P.real (word X x) = P.real (word X x₀) := by
    obtain ⟨π, rfl⟩ := arrange (h₀.trans hx.symm)
    exact (h (n + r) (by omega) x₀ π).symm
  have A : word X e ∩ {ω | total X (n + r) ω = l} = {ω |
      (fun x : Fin (n + r) → Fin 2 => (fun i => x (Fin.castAdd r i)) = e ∧ ones x = l)
        fun i => X i ω} := by
    ext ω
    simp [word, total, funext_iff]
  have B := event (P := P) m fun x : Fin (n + r) → Fin 2 => ones x = l
  change P.real {ω | total X (n + r) ω = l} = _ at B
  have C := event (P := P) m fun x : Fin (n + r) → Fin 2 =>
    (fun i => x (Fin.castAdd r i)) = e ∧ ones x = l
  rw [A, C, B, Finset.sum_congr rfl fun x hx => all x (Finset.mem_filter.mp hx).2.2,
    Finset.sum_congr rfl fun x hx => all x (Finset.mem_filter.mp hx).2, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_ones, draw_eq e hl]
  have : ((n + r).choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl).ne'
  field_simp

lemma total_measurable (m : ∀ i, Measurable (X i)) (N : ℕ) : Measurable (total X N) :=
  (Measurable.of_discrete (f := fun x : Fin N → Fin 2 => ones x)).comp
    (Measurable.of_eval fun i => m i)

/-- Step 1. The conditional chance of the first results, given the number of ones. -/
lemma conditional (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {n N l : ℕ} (hn : 1 ≤ n)
    (nN : n ≤ N) (e : Fin n → Fin 2) (pos : 0 < P.real {ω | total X N ω = l}) :
    P[|{ω | total X N ω = l}].real (word X e) = draw n (ones e) N l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le nN
  have hl : l ≤ n + r := by
    by_contra c
    have : {ω | total X (n + r) ω = l} = ∅ := by
      ext ω
      have := ones_le fun i : Fin (n + r) => X i ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, total]
      omega
    rw [this] at pos
    simp at pos
  have ms : MeasurableSet {ω | total X (n + r) ω = l} :=
    total_measurable m _ (measurableSet_singleton l)
  rw [measureReal_def, cond_apply ms, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, joint m h hn e hl]
  field_simp

/-! ### Step 2: almost the same as with replacement -/

/-- Change one factor after the other. -/
lemma swap (n : ℕ) (a b : ℕ → ℝ) (d : ℝ) (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1) (h : ∀ i < n, |a i - b i| ≤ d) :
    |∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i| ≤ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)) fun i hi => h i (by omega)
    have pa : 0 ≤ ∏ i ∈ Finset.range n, b i ∧ ∏ i ∈ Finset.range n, b i ≤ 1 :=
      ⟨Finset.prod_nonneg fun i hi => (hb i (by have := Finset.mem_range.mp hi; omega)).1,
        Finset.prod_le_one₀ (fun i hi => (hb i (by have := Finset.mem_range.mp hi; omega)).1)
          fun i hi => (hb i (by have := Finset.mem_range.mp hi; omega)).2⟩
    have an := ha n (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show (∏ i ∈ Finset.range n, a i) * a n - (∏ i ∈ Finset.range n, b i) * b n =
        (∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i) * a n +
          (∏ i ∈ Finset.range n, b i) * (a n - b n) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg an.1, abs_of_nonneg pa.1]
    push_cast
    have u := mul_le_of_le_one_right (abs_nonneg
      (∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i)) an.2
    have v := mul_le_of_le_one_left (abs_nonneg (a n - b n)) pa.2
    linarith [h n (by omega)]

/-- The falling product, divided by `N` in each factor, is close to a power. -/
lemma falling {n k N l : ℕ} (kn : k ≤ n) (nN : n ≤ N) (hn : 1 ≤ n) (hl : l ≤ N) :
    |(l.descFactorial k : ℝ) / N ^ k - ((l : ℝ) / N) ^ k| ≤ k * ((n : ℝ) / N) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hn.trans nN
  have e : (l.descFactorial k : ℝ) / N ^ k =
      ∏ i ∈ Finset.range k, (((l - i : ℕ) : ℝ) / N) := by
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_div_distrib]
    simp
  have e' : ((l : ℝ) / N) ^ k = ∏ _i ∈ Finset.range k, ((l : ℝ) / N) := by
    rw [Finset.prod_const, Finset.card_range]
  have unit (j : ℕ) (hj : j ≤ N) : 0 ≤ (j : ℝ) / N ∧ (j : ℝ) / N ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) N0.le⟩
  rw [e, e']
  apply swap k _ _ _ (fun i _ => unit _ (by omega)) (fun i _ => unit _ hl)
  intro i hi
  rw [← sub_div, abs_div, abs_of_pos N0]
  gcongr
  have a : ((l - i : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le _ _
  have b : (l : ℝ) ≤ (l - i : ℕ) + n := by exact_mod_cast (by omega : l ≤ l - i + n)
  exact abs_le.mpr ⟨by linarith, by have : (0 : ℝ) ≤ n := by positivity
                                    linarith⟩

/-- Step 2. Drawing with and without replacement differ by at most `2n²/N`. -/
lemma compare {n N l : ℕ} (hn : 1 ≤ n) (nN : n ≤ N) (hl : l ≤ N) (e : Fin n → Fin 2) :
    |draw n (ones e) N l - ((l : ℝ) / N) ^ ones e * (1 - (l : ℝ) / N) ^ (n - ones e)| ≤
      2 * (n : ℝ) ^ 2 / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hn.trans nN
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set k := ones e with hk
  have kn : k ≤ n := ones_le e
  set Q := (N.descFactorial n : ℝ) / N ^ n with hQ
  have D0 : (0 : ℝ) < N.descFactorial n := by exact_mod_cast Nat.descFactorial_pos.mpr nN
  -- The product `w'` of `n` factors.
  have w' : draw n k N l * Q = (l.descFactorial k : ℝ) / N ^ k *
      (((N - l).descFactorial (n - k) : ℝ) / N ^ (n - k)) := by
    have : (N : ℝ) ^ n = N ^ k * N ^ (n - k) := by rw [← pow_add]; congr 1; omega
    rw [draw, hQ, this]
    push_cast
    field_simp
  have q1 : 1 - (l : ℝ) / N = ((N - l : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hl, sub_div, div_self N0.ne']
  have A := falling kn nN hn hl
  have B := falling (Nat.sub_le n k) nN hn (Nat.sub_le N l)
  have unit {a : ℝ} (j : ℕ) (hj : j ≤ N) (i : ℕ) (ha : a = (j.descFactorial i : ℝ) / N ^ i) :
      0 ≤ a ∧ a ≤ 1 := by
    rw [ha]
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast (Nat.descFactorial_le_pow j i).trans (Nat.pow_le_pow_left hj i)
  have first : |draw n k N l * Q - ((l : ℝ) / N) ^ k * (1 - (l : ℝ) / N) ^ (n - k)| ≤
      (n : ℝ) ^ 2 / N := by
    rw [w', q1]
    set a := (l.descFactorial k : ℝ) / N ^ k with ha
    set b := ((N - l).descFactorial (n - k) : ℝ) / N ^ (n - k) with hb
    set c := ((l : ℝ) / N) ^ k with hc
    set d := (((N - l : ℕ) : ℝ) / N) ^ (n - k) with hd
    have b1 := unit (N - l) (Nat.sub_le _ _) (n - k) hb
    have c1 : 0 ≤ c ∧ c ≤ 1 :=
      ⟨by positivity, pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hl) N0.le)⟩
    rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg b1.1, abs_of_nonneg c1.1]
    have u := mul_le_of_le_one_right (abs_nonneg (a - c)) b1.2
    have v := mul_le_of_le_one_left (abs_nonneg (b - d)) c1.2
    have t : (k : ℝ) * ((n : ℝ) / N) + ((n - k : ℕ) : ℝ) * ((n : ℝ) / N) = (n : ℝ) ^ 2 / N := by
      rw [Nat.cast_sub kn]; ring
    linarith
  -- The quotient `(N)ₙ / Nⁿ` is close to one.
  have Q1 : Q ≤ 1 := (unit N le_rfl n hQ).2
  have Q2 : 1 - (n : ℝ) ^ 2 / N ≤ Q := by
    have ber := one_add_mul_le_pow (a := -((n : ℝ) / N)) (by
      have : (n : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast nN) N0.le
      linarith) n
    have low : (1 + -((n : ℝ) / N)) ^ n ≤ Q := by
      have pr : Q = ∏ i ∈ Finset.range n, (((N - i : ℕ) : ℝ) / N) := by
        rw [hQ, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib,
          Finset.prod_const, Finset.card_range]
      have pl : (1 + -((n : ℝ) / N)) ^ n = ∏ _i ∈ Finset.range n, (1 + -((n : ℝ) / N)) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [pr, pl]
      have : (n : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast nN) N0.le
      refine Finset.prod_le_prod₀ (fun i _ => by linarith) fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega), sub_div, div_self N0.ne', ← sub_eq_add_neg]
      gcongr
    calc 1 - (n : ℝ) ^ 2 / N = 1 + n * -((n : ℝ) / N) := by ring
      _ ≤ _ := ber.trans low
  have w1 : 0 ≤ draw n k N l ∧ draw n k N l ≤ 1 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le nN
    exact draw_mem e hl
  have second : |draw n k N l - draw n k N l * Q| ≤ (n : ℝ) ^ 2 / N := by
    rw [← mul_one_sub, abs_mul, abs_of_nonneg w1.1, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (by linarith) w1.2).trans (by linarith)
  calc _ ≤ _ := abs_sub_le _ (draw n k N l * Q) _
    _ ≤ (n : ℝ) ^ 2 / N + (n : ℝ) ^ 2 / N := add_le_add second first
    _ = _ := by ring

/-! ### Step 3: existence -/

/-- The proportion of ones among the first `N` results. -/
def share (X : ℕ → Ω → Fin 2) (N : ℕ) (ω : Ω) : ℝ := (total X N ω : ℝ) / N

omit [MeasurableSpace Ω] in
lemma share_mem (N : ℕ) (ω : Ω) : share X N ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold share; positivity,
    div_le_one_of_le₀ (by exact_mod_cast ones_le _) (Nat.cast_nonneg _)⟩

lemma share_measurable (m : ∀ i, Measurable (X i)) (N : ℕ) : Measurable (share X N) :=
  ((Measurable.of_discrete (f := fun x : ℕ => (x : ℝ))).comp (total_measurable m N)).div_const _

/-- The error after summing over the number of ones. -/
lemma summed (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) {n N : ℕ} (hn : 1 ≤ n)
    (nN : n ≤ N) (e : Fin n → Fin 2) :
    |P.real (word X e) - ∫ ω, share X N ω ^ ones e * (1 - share X N ω) ^ (n - ones e) ∂P| ≤
      2 * (n : ℝ) ^ 2 / N := by
  classical
  have ms (l : ℕ) : MeasurableSet {ω | total X N ω = l} :=
    total_measurable m _ (measurableSet_singleton l)
  have dis : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
      fun l => {ω | total X N ω = l} := by
    intro a _ b _ ab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    exact ab ((show total X N ω = a from ha).symm.trans hb)
  have cover (ω : Ω) : ∃ l ∈ Finset.range (N + 1), total X N ω = l :=
    ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (ones_le _)), rfl⟩
  have split (A : Set Ω) (hA : MeasurableSet A) :
      P.real A = ∑ l ∈ Finset.range (N + 1), P.real (A ∩ {ω | total X N ω = l}) := by
    rw [← measureReal_biUnion_finset (fun a ha b hb ab =>
      (dis ha hb ab).mono Set.inter_subset_right Set.inter_subset_right)
      fun l _ => hA.inter (ms l)]
    congr 1
    ext ω
    obtain ⟨l, hl, q⟩ := cover ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun a => ⟨l, hl, a, q⟩, fun ⟨_, _, a, _⟩ => a⟩
  let g (x : ℝ) : ℝ := x ^ ones e * (1 - x) ^ (n - ones e)
  have first : P.real (word X e) =
      ∑ l ∈ Finset.range (N + 1), draw n (ones e) N l * P.real {ω | total X N ω = l} := by
    rw [split _ (word_measurable m e)]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le nN
    exact joint m h hn e (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have second : ∫ ω, g (share X N ω) ∂P =
      ∑ l ∈ Finset.range (N + 1), g ((l : ℝ) / N) * P.real {ω | total X N ω = l} := by
    have p (ω : Ω) : g (share X N ω) = ∑ l ∈ Finset.range (N + 1),
        {ω | total X N ω = l}.indicator (fun _ => g ((l : ℝ) / N)) ω := by
      obtain ⟨l, hl, q⟩ := cover ω
      rw [Finset.sum_eq_single l]
      · rw [Set.indicator_of_mem (show ω ∈ {ω | total X N ω = l} from q), share, q]
      · intro b _ bl
        exact Set.indicator_of_notMem (fun c => bl ((show total X N ω = b from c).symm.trans q)) _
      · exact fun c => (c hl).elim
    simp only [p]
    rw [integral_finsetSum _ fun l _ => (integrable_const _).indicator (ms l)]
    exact Finset.sum_congr rfl fun l _ => by
      rw [integral_indicator_const _ (ms l), smul_eq_mul, mul_comm]
  have mass : ∑ l ∈ Finset.range (N + 1), P.real {ω | total X N ω = l} = 1 := by
    have := split Set.univ MeasurableSet.univ
    simpa using this.symm
  change |_ - ∫ ω, g (share X N ω) ∂P| ≤ _
  rw [first, second, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ l ∈ Finset.range (N + 1),
        2 * (n : ℝ) ^ 2 / N * P.real {ω | total X N ω = l} := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_right
          (compare hn nN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) e) measureReal_nonneg
    _ = _ := by rw [← Finset.mul_sum, mass, mul_one]

/-- The point of `[0,1]` nearest to `x`. -/
def near (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

lemma near_continuous : Continuous near :=
  continuous_projIcc (h := zero_le_one)

/-- Step 3. Helly's theorem gives a limit law, which lies on `[0,1]` and satisfies the formula. -/
lemma existence (m : ∀ i, Measurable (X i)) (h : Exchangeable P X) :
    ∃ ν : Measure unitInterval, IsProbabilityMeasure ν ∧ Mixture P X ν := by
  let μ (N : ℕ) : Measure ℝ := P.map (share X N)
  have pm (N : ℕ) : IsProbabilityMeasure (μ N) :=
    (Measure.isProbabilityMeasure_map_iff (share_measurable m N).aemeasurable).mpr inferInstance
  obtain ⟨φ, hφ, Z, mZ, conv⟩ := LimitTheorems.Helly.selection μ fun ε hε => ⟨1, fun N => by
    have : {ω | 1 < |share X N ω|} = ∅ := by
      ext ω
      have := share_mem (X := X) N ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [abs_of_nonneg this.1]; exact this.2
    rw [map_measureReal_apply (share_measurable m N) (measurableSet_lt measurable_const
      continuous_abs.measurable)]
    change P.real {ω | 1 < |share X N ω|} ≤ ε
    rw [this]; simpa using hε.le⟩
  let σ := LimitTheorems.Helly.uniform.map Z
  have pσ : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).mpr inferInstance
  have tests := (LimitTheorems.Weak.weak (fun k => μ (φ k)) σ).1 conv
  -- The limit lies in `[0,1]`.
  have inside : ∀ᵐ x ∂σ, (near x : ℝ) = x := by
    let g (x : ℝ) : ℝ := min 1 |x - near x|
    have cg : Continuous g :=
      continuous_const.min ((continuous_id.sub (continuous_subtypeVal.comp near_continuous)).abs)
    have g0 (x : ℝ) : 0 ≤ g x := le_min zero_le_one (abs_nonneg _)
    have bg (x : ℝ) : ‖g x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (g0 x)]; exact min_le_left _ _
    have t := tests g cg ⟨1, bg⟩
    have z (k : ℕ) : ∫ x, g x ∂μ (φ k) = 0 := by
      rw [integral_map (share_measurable m _).aemeasurable cg.aestronglyMeasurable]
      have : ∀ ω, g (share X (φ k) ω) = 0 := fun ω => by
        simp only [g, near]
        rw [Set.projIcc_of_mem zero_le_one (share_mem _ ω)]
        simp
      simp [this]
    simp only [z] at t
    have i : Integrable g σ := Integrable.of_bound cg.aestronglyMeasurable 1
      (Eventually.of_forall bg)
    filter_upwards [(integral_eq_zero_iff_of_nonneg g0 i).mp
      (tendsto_nhds_unique tendsto_const_nhds t).symm] with x hx
    have hx : min 1 |x - near x| = 0 := hx
    rcases min_choice 1 |x - near x| with c | c
    · rw [c] at hx; norm_num at hx
    · rw [c, abs_eq_zero, sub_eq_zero] at hx; exact hx.symm
  -- The formula for the limit law.
  have formula (n : ℕ) (hn : 1 ≤ n) (e : Fin n → Fin 2) :
      P.real (word X e) = ∫ x, x ^ ones e * (1 - x) ^ (n - ones e) ∂σ := by
    let g (x : ℝ) : ℝ := (near x : ℝ) ^ ones e * (1 - (near x : ℝ)) ^ (n - ones e)
    have cn : Continuous fun x => (near x : ℝ) := continuous_subtypeVal.comp near_continuous
    have cg : Continuous g := (cn.pow _).mul ((continuous_const.sub cn).pow _)
    have bg (x : ℝ) : ‖g x‖ ≤ 1 := by
      have a := (near x).2.1
      have b := (near x).2.2
      have c : 0 ≤ 1 - (near x : ℝ) := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ c (by linarith))).trans
        (pow_le_one₀ a b)
    have t := tests g cg ⟨1, bg⟩
    have s (k : ℕ) : ∫ x, g x ∂μ (φ k) =
        ∫ ω, share X (φ k) ω ^ ones e * (1 - share X (φ k) ω) ^ (n - ones e) ∂P := by
      rw [integral_map (share_measurable m _).aemeasurable cg.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [g, near]
      rw [Set.projIcc_of_mem zero_le_one (share_mem _ ω)]
    simp only [s] at t
    have u : Tendsto (fun k => ∫ ω, share X (φ k) ω ^ ones e *
        (1 - share X (φ k) ω) ^ (n - ones e) ∂P) atTop (𝓝 (P.real (word X e))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have z : Tendsto (fun k => 2 * (n : ℝ) ^ 2 / (φ k : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n] with k hk
      rw [dist_comm]
      exact summed m h hn hk e
    rw [tendsto_nhds_unique u t]
    exact integral_congr_ae (inside.mono fun x hx => by simp only [g, hx])
  -- Consider the limit law on `[0,1]`.
  refine ⟨σ.map near, (Measure.isProbabilityMeasure_map_iff
    near_continuous.measurable.aemeasurable).mpr inferInstance, fun n hn e => ?_⟩
  rw [formula n hn e, integral_map near_continuous.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (inside.mono fun x hx => by simp only [hx])

/-! ### Step 4: uniqueness -/

lemma continuous_integrable (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {f : unitInterval → ℝ} (c : Continuous f) : Integrable f ν :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsProbabilityMeasure P] in
/-- Lists of ones give the moments. -/
lemma moments {ν : Measure unitInterval} [IsProbabilityMeasure ν] (mix : Mixture P X ν) {n : ℕ}
    (hn : 1 ≤ n) : ∫ p : unitInterval, (p : ℝ) ^ n ∂ν = P.real (word X fun _ : Fin n => 1) := by
  have o : ones (fun _ : Fin n => 1) = n := by simp [ones]
  rw [mix n hn, o]
  simp

omit [IsProbabilityMeasure P] in
/-- Step 4. Equal moments give equal integrals of polynomials, then of continuous functions. -/
lemma uniqueness {ν ν' : Measure unitInterval} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (mix : Mixture P X ν) (mix' : Mixture P X ν') : ν = ν' := by
  have mono (n : ℕ) : ∫ p : unitInterval, (p : ℝ) ^ n ∂ν = ∫ p : unitInterval, (p : ℝ) ^ n ∂ν' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [moments mix hn, moments mix' hn]
  have poly (q : Polynomial ℝ) :
      ∫ p : unitInterval, q.eval (p : ℝ) ∂ν = ∫ p : unitInterval, q.eval (p : ℝ) ∂ν' := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => continuous_integrable ν (by fun_prop),
      integral_finsetSum _ fun i _ => continuous_integrable ν' (by fun_prop)]
    simp only [integral_const_mul, mono]
  apply law_of_tests
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 2) (by positivity)
  have close (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
      |∫ p, f p ∂ρ - ∫ p : unitInterval, q.eval (p : ℝ) ∂ρ| ≤ ε / 2 := by
    rw [← integral_sub (continuous_integrable ρ f.continuous)
      (continuous_integrable ρ (by fun_prop))]
    have b (p : unitInterval) : ‖f p - q.eval (p : ℝ)‖ ≤ ε / 2 := by
      rw [norm_sub_rev]
      exact ((q.toContinuousMapOn _ - f).norm_coe_le_norm p).trans hq.le
    simpa using norm_integral_le_of_norm_le_const (Eventually.of_forall b) (μ := ρ)
  have a := abs_le.mp (close ν)
  have b := abs_le.mp (close ν')
  rw [poly q] at a
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- prob.statistics.de-finetti.proof. Sampling from a long urn, Helly's theorem and the moments
give exactly one mixing law. The converse is the remark of the statement. -/
theorem deFinetti (m : ∀ i, Measurable (X i)) :
    (Exchangeable P X → ∃! ν : Measure unitInterval, IsProbabilityMeasure ν ∧ Mixture P X ν) ∧
    (∀ ν : Measure unitInterval, Mixture P X ν → Exchangeable P X) := by
  refine ⟨fun h => ?_, fun ν mix => mix.exchangeable⟩
  obtain ⟨ν, p, mix⟩ := existence m h
  exact ⟨ν, ⟨p, mix⟩, fun ν' ⟨_, mix'⟩ => uniqueness mix' mix⟩

end Arche.Lessons.Statistics.DeFinetti
