import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Arche.Lessons.SieveMethods.Legendre

namespace Arche.Lessons.SieveMethods.Pure
open Finset
open scoped ArithmeticFunction.Moebius Nat
open Arche.Lessons.SieveMethods.Legendre

/-- The alternating sum over the divisors of `P` with at most `r` prime divisors, for arbitrary
values `a d` in the place of `A_d`. -/
noncomputable def T (P r : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P.divisors with d.primeFactors.card ≤ r, (μ d : ℝ) * a d

/-- The layer of the divisors of `P` with exactly `k` prime divisors. -/
def layer (P k : ℕ) : Finset ℕ := P.divisors.filter fun d => d.primeFactors.card = k

/-- The idea: partial sums of alternating binomial coefficients, by induction and Pascal's rule. -/
lemma alternating (m r : ℕ) :
    (∑ j ∈ range (r+1), (-1:ℝ)^j * (m+1).choose j) = (-1:ℝ)^r * m.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The coefficient of `w n` when `n` has exactly `m` prime divisors among those of `P`. -/
lemma coefficient {P : ℕ} (hP : Squarefree P) (r n : ℕ) :
    ∑ d ∈ P.divisors with (d.primeFactors.card ≤ r ∧ d ∣ n), (μ d : ℝ) =
      ∑ j ∈ range (r+1), (-1:ℝ)^j * (n.gcd P).primeFactors.card.choose j := by
  set c := n.gcd P with hc
  have hcP : c ∣ P := Nat.gcd_dvd_right _ _
  have hcs : Squarefree c := hP.squarefree_of_dvd hcP
  have h : (P.divisors.filter fun d => d.primeFactors.card ≤ r ∧ d ∣ n) =
      c.divisors.filter fun d => d.primeFactors.card ≤ r := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, hc, Nat.dvd_gcd_iff]
    have := hP.ne_zero
    have := hcs.ne_zero
    tauto
  rw [h, sum_filter]
  have e : ∀ d ∈ c.divisors, (if d.primeFactors.card ≤ r then (μ d : ℝ) else 0) =
      (fun t : Finset ℕ => if t.card ≤ r then (-1:ℝ)^t.card else 0) d.primeFactors := by
    intro d hd
    rw [mu_card (hcs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
  rw [sum_congr rfl e, sum_divisors hcs (fun t => if t.card ≤ r then (-1:ℝ)^t.card else 0),
    ← sum_filter, ← sum_fiberwise_of_maps_to (g := card) (t := range (r+1))
      (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2))]
  refine sum_congr rfl fun j hj => ?_
  have hf : (c.primeFactors.powerset.filter fun t => t.card ≤ r).filter (fun t => t.card = j) =
      c.primeFactors.powersetCard j := by
    ext t
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range.mp hj
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
  rw [hf, sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2], sum_const,
    card_powersetCard, nsmul_eq_mul, mul_comm]

lemma coprime_iff {P n : ℕ} (hP : P ≠ 0) : n.Coprime P ↔ (n.gcd P).primeFactors.card = 0 := by
  rw [card_eq_zero, Nat.primeFactors_eq_empty, Nat.coprime_iff_gcd_eq_one]
  have : n.gcd P ≠ 0 := fun h => hP (Nat.eq_zero_of_gcd_eq_zero_right h)
  tauto

/-- nt.sieves.pure.proof, step 1: part (a). -/
theorem partA (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) {P : ℕ} (hP : Squarefree P)
    (r : ℕ) :
    (Even r → S s w P ≤ T P r (A s w)) ∧ (Odd r → T P r (A s w) ≤ S s w P) := by
  have h : T P r (A s w) = ∑ n ∈ s, w n *
      ∑ j ∈ range (r+1), (-1:ℝ)^j * (n.gcd P).primeFactors.card.choose j := by
    rw [T, exchange]
    refine sum_congr rfl fun n _ => ?_
    rw [filter_filter, coefficient hP]
  have key : ∀ n ∈ s, ((Even r → (if n.Coprime P then w n else 0) ≤ w n *
        ∑ j ∈ range (r+1), (-1:ℝ)^j * (n.gcd P).primeFactors.card.choose j) ∧
      (Odd r → w n * ∑ j ∈ range (r+1), (-1:ℝ)^j * (n.gcd P).primeFactors.card.choose j ≤
        if n.Coprime P then w n else 0)) := by
    intro n hn
    rw [ite_congr (propext (coprime_iff hP.ne_zero)) (fun _ => rfl) (fun _ => rfl)]
    cases hm : (n.gcd P).primeFactors.card with
    | zero =>
      have : ∑ j ∈ range (r+1), (-1:ℝ)^j * Nat.choose 0 j = 1 := by
        rw [sum_range_succ', sum_eq_zero fun j _ => by simp]; simp
      simp [this]
    | succ m =>
      rw [alternating, ite_eq_right (Nat.succ_ne_zero m)]
      have h0 := hw n hn
      constructor
      · intro hr; rw [hr.neg_one_pow]; positivity
      · intro hr; rw [hr.neg_one_pow]
        have : 0 ≤ w n * m.choose r := by positivity
        linarith
  rw [h, S, sum_filter]
  exact ⟨fun hr => sum_le_sum fun n hn => (key n hn).1 hr,
    fun hr => sum_le_sum fun n hn => (key n hn).2 hr⟩

lemma T_succ {P : ℕ} (hP : Squarefree P) (r : ℕ) (a : ℕ → ℝ) :
    T P (r+1) a = T P r a + (-1)^(r+1) * ∑ d ∈ layer P (r+1), a d := by
  have h : (P.divisors.filter fun d => d.primeFactors.card ≤ r+1) =
      (P.divisors.filter fun d => d.primeFactors.card ≤ r) ∪ layer P (r+1) := by
    ext d; simp only [layer, mem_filter, mem_union]
    constructor
    · rintro ⟨a, b⟩; rcases Nat.le_succ_iff.mp b with b | b
      exacts [Or.inl ⟨a, b⟩, Or.inr ⟨a, b⟩]
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      exacts [⟨a, by omega⟩, ⟨a, by omega⟩]
  have hd : Disjoint (P.divisors.filter fun d => d.primeFactors.card ≤ r) (layer P (r+1)) :=
    disjoint_left.mpr fun d h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [T, h, sum_union hd, T, mul_sum]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hd
  rw [mu_card (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors h1)), h2]

/-- Step 2: the sifted sum lies between two consecutive partial sums. -/
lemma between (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) {P : ℕ} (hP : Squarefree P)
    (r : ℕ) : |S s w P - T P r (A s w)| ≤ ∑ d ∈ layer P (r+1), A s w d := by
  have h1 := partA s w hw hP r
  have h2 := partA s w hw hP (r+1)
  rw [T_succ hP] at h2
  have h0 : 0 ≤ ∑ d ∈ layer P (r+1), A s w d := sum_nonneg fun d _ =>
    sum_nonneg fun n hn => hw n (mem_filter.mp hn).1
  rw [abs_le]
  rcases Nat.even_or_odd r with hr | hr
  · have a := h1.1 hr
    have b := h2.2 hr.add_one
    rw [hr.add_one.neg_one_pow] at b
    constructor <;> linarith
  · have a := h1.2 hr
    have b := h2.1 hr.add_one
    rw [hr.add_one.neg_one_pow] at b
    constructor <;> linarith

/-- The probability that among independent events with the probabilities `g p`, `p ∣ P`,
exactly those with `p ∣ e` occur. -/
noncomputable def prob (P : ℕ) (g : ℕ → ℝ) (e : ℕ) : ℝ :=
  (∏ p ∈ e.primeFactors, g p) * ∏ p ∈ P.primeFactors \ e.primeFactors, (1 - g p)

lemma prob_nonneg {P : ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) :
    ∀ e ∈ P.divisors, 0 ≤ prob P g e := by
  intro e he
  obtain ⟨h1, h2⟩ := Nat.mem_divisors.mp he
  exact mul_nonneg (prod_nonneg fun p hp => (hg p (Nat.primeFactors_mono h1 h2 hp)).1)
    (prod_nonneg fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2)

/-- All events with `p ∣ d` occur with the probability `g d`. -/
lemma prob_A {P : ℕ} (hP : Squarefree P) (g : ℕ → ℝ) {d : ℕ} (hd : d ∣ P) :
    A P.divisors (prob P g) d = G g d := by
  have hds := hP.squarefree_of_dvd hd
  have hD : d.primeFactors ⊆ P.primeFactors := Nat.primeFactors_mono hd hP.ne_zero
  have e : ∀ e ∈ P.divisors, (if d ∣ e then prob P g e else 0) =
      (fun t : Finset ℕ => (∏ p ∈ t, g p) *
        ∏ p ∈ P.primeFactors \ t, if p ∈ d.primeFactors then 0 else 1 - g p) e.primeFactors := by
    intro e he
    have hes := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have hiff : d ∣ e ↔ d.primeFactors ⊆ e.primeFactors := by
      refine ⟨fun h => Nat.primeFactors_mono h hes.ne_zero, fun h => ?_⟩
      rw [← Nat.prod_primeFactors_of_squarefree hds, ← Nat.prod_primeFactors_of_squarefree hes]
      exact prod_dvd_prod_of_subset _ _ _ h
    by_cases h : d ∣ e
    · rw [ite_eq_left h]
      refine congrArg _ (prod_congr rfl fun p hp => ?_)
      rw [ite_eq_right fun hpd => (mem_sdiff.mp hp).2 (hiff.mp h hpd)]
    · rw [ite_eq_right h]
      obtain ⟨p, hp, hpe⟩ := not_subset.mp fun h' => h (hiff.mpr h')
      have : ∏ p ∈ P.primeFactors \ e.primeFactors,
          (if p ∈ d.primeFactors then (0:ℝ) else 1 - g p) = 0 :=
        prod_eq_zero (mem_sdiff.mpr ⟨hD hp, hpe⟩) (ite_eq_left hp)
      simp only
      rw [this, mul_zero]
  rw [A, sum_filter, sum_congr rfl e, sum_divisors hP (fun t => (∏ p ∈ t, g p) *
        ∏ p ∈ P.primeFactors \ t, if p ∈ d.primeFactors then 0 else 1 - g p), ← prod_add, G,
    ← prod_sdiff hD]
  rw [prod_eq_one fun p hp => by rw [ite_eq_right (mem_sdiff.mp hp).2]; ring, one_mul]
  exact prod_congr rfl fun p hp => by rw [ite_eq_left hp, add_zero]

/-- No event occurs with the probability `∏ (1 - g p)`. -/
lemma prob_S {P : ℕ} (hP : P ≠ 0) (g : ℕ → ℝ) :
    S P.divisors (prob P g) P = ∏ p ∈ P.primeFactors, (1 - g p) := by
  have : P.divisors.filter (·.Coprime P) = {1} := by
    ext e
    rw [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨h, _⟩, hc⟩; exact Nat.Coprime.eq_one_of_dvd hc h
    · rintro rfl; exact ⟨⟨one_dvd _, hP⟩, Nat.coprime_one_left _⟩
  rw [S, this, sum_singleton, prob]
  simp

/-- In the expansion of `G ^ k` each product of `k` different `g p` occurs `k!` times. -/
lemma layer_le {P : ℕ} (hP : Squarefree P) (g : ℕ → ℝ) (hg : ∀ p ∈ P.primeFactors, 0 ≤ g p)
    (k : ℕ) : ∑ d ∈ layer P k, G g d ≤ (∑ p ∈ P.primeFactors, g p) ^ k / k ! := by
  classical
  set U := P.primeFactors
  have e : ∑ d ∈ layer P k, G g d = ∑ t ∈ U.powersetCard k, ∏ p ∈ t, g p := by
    rw [layer, sum_filter]
    simp only [G]
    rw [sum_divisors hP (fun t => if t.card = k then ∏ p ∈ t, g p else 0), ← sum_filter, powersetCard_eq_filter]
  rw [e, le_div_iff₀ (by positivity), sum_pow_eq_sum_piAntidiag, sum_mul]
  let ind : Finset ℕ → ℕ → ℕ := fun t i => if i ∈ t then 1 else 0
  have hinj : Set.InjOn ind (U.powersetCard k) := by
    intro a _ b _ h
    ext i
    have := congrFun h i
    simp only [ind] at this
    split_ifs at this <;> simp_all
  have hsum : ∀ t ∈ U.powersetCard k, ∑ i ∈ U, ind t i = k := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp ht
    simp only [ind, sum_ite_mem, inter_eq_right.mpr h1, sum_const, smul_eq_mul, mul_one, h2]
  have hsub : (U.powersetCard k).image ind ⊆ U.piAntidiag k := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    rw [mem_piAntidiag]
    refine ⟨hsum t ht, fun i hi => (mem_powersetCard.mp ht).1 ?_⟩
    by_contra h; exact hi (ite_eq_right h)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => mul_nonneg
    (Nat.cast_nonneg _) (prod_nonneg fun p hp => pow_nonneg (hg p hp) _))
  rw [sum_image hinj]
  refine sum_congr rfl fun t ht => ?_
  have hm : Nat.multinomial U (ind t) = k ! := by
    rw [Nat.multinomial, hsum t ht, prod_eq_one, Nat.div_one]
    intro i _; simp only [ind]; split_ifs <;> rfl
  rw [hm, mul_comm]
  congr 1
  simp only [ind, pow_ite, pow_one, pow_zero, prod_ite_mem,
    inter_eq_right.mpr (mem_powersetCard.mp ht).1]

/-- nt.sieves.pure.proof, step 2: part (b). -/
theorem partB (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) {P : ℕ} (hP : Squarefree P)
    (X : ℝ) (hX : 0 ≤ X) (g r : ℕ → ℝ) (hg : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1)
    (hA : ∀ d, d ∣ P → A s w d = X * G g d + r d) (k : ℕ) :
    |S s w P - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
      2 * X * (∑ p ∈ P.primeFactors, g p) ^ (k+1) / (k+1)! +
        ∑ d ∈ P.divisors with d.primeFactors.card ≤ k+1, |r d| := by
  have hdiv : ∀ {j d}, d ∈ layer P j → d ∣ P := fun h =>
    Nat.dvd_of_mem_divisors (mem_filter.mp h).1
  have h1 := between s w hw hP k
  rw [sum_congr rfl fun d hd => hA d (hdiv hd), sum_add_distrib, ← mul_sum] at h1
  -- the same for independent events
  have h2 := between P.divisors (prob P g) (prob_nonneg hg) hP k
  rw [prob_S hP.ne_zero, sum_congr rfl fun d hd => prob_A hP g (hdiv hd)] at h2
  -- the two partial sums
  have h3 : T P k (A s w) - X * T P k (A P.divisors (prob P g)) =
      ∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * r d := by
    rw [T, T, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    rw [hA d this, prob_A hP g this]; ring
  have h4 : |∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * r d| ≤
      ∑ d ∈ P.divisors with d.primeFactors.card ≤ k, |r d| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h5 : ∑ d ∈ P.divisors with d.primeFactors.card ≤ k+1, |r d| =
      ∑ d ∈ P.divisors with d.primeFactors.card ≤ k, |r d| + ∑ d ∈ layer P (k+1), |r d| := by
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext d; simp only [layer, mem_filter, mem_union, Nat.le_succ_iff]; tauto
    · exact disjoint_left.mpr fun d h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have h6 : ∑ d ∈ layer P (k+1), r d ≤ ∑ d ∈ layer P (k+1), |r d| :=
    sum_le_sum fun _ _ => le_abs_self _
  have h7 := mul_le_mul_of_nonneg_left (layer_le hP g (fun p hp => (hg p hp).1) (k+1)) hX
  have h8 : X * |T P k (A P.divisors (prob P g)) - ∏ p ∈ P.primeFactors, (1 - g p)| ≤
      X * ∑ d ∈ layer P (k+1), G g d :=
    mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) hX
  have h9 : S s w P - X * ∏ p ∈ P.primeFactors, (1 - g p) =
      (S s w P - T P k (A s w)) +
      (∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * r d +
      X * (T P k (A P.divisors (prob P g)) - ∏ p ∈ P.primeFactors, (1 - g p))) := by
    rw [← h3]; ring
  rw [h9, h5]
  have t1 := abs_add_le (S s w P - T P k (A s w))
    (∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * r d +
      X * (T P k (A P.divisors (prob P g)) - ∏ p ∈ P.primeFactors, (1 - g p)))
  have t2 := abs_add_le (∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * r d)
    (X * (T P k (A P.divisors (prob P g)) - ∏ p ∈ P.primeFactors, (1 - g p)))
  rw [abs_mul, abs_of_nonneg hX] at t2
  have e : 2 * X * (∑ p ∈ P.primeFactors, g p) ^ (k+1) / (k+1)! =
    2 * (X * ((∑ p ∈ P.primeFactors, g p) ^ (k+1) / (k+1)!)) := by ring
  rw [e]
  linarith

/-- nt.sieves.pure.proof: both parts together. -/
theorem pure (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) (P : ℕ) (hP : Squarefree P)
    (k : ℕ) :
    ((Even k → S s w P ≤ ∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * A s w d) ∧
      (Odd k → ∑ d ∈ P.divisors with d.primeFactors.card ≤ k, (μ d : ℝ) * A s w d ≤ S s w P)) ∧
    ∀ (X : ℝ) (g r : ℕ → ℝ), 0 ≤ X → (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 1) →
      (∀ d, d ∣ P → A s w d = X * G g d + r d) →
      |S s w P - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
        2 * X * (∑ p ∈ P.primeFactors, g p) ^ (k+1) / (k+1)! +
          ∑ d ∈ P.divisors with d.primeFactors.card ≤ k+1, |r d| :=
  ⟨partA s w hw hP k, fun X g r hX hg hA => partB s w hw hP X hX g r hg hA k⟩

end Arche.Lessons.SieveMethods.Pure
