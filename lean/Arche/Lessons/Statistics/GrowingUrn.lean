import Arche.Lessons.Statistics.DeFinetti
import Arche.Lessons.GammaFunction.Beta

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Statistics.GrowingUrn
open SharedB

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Fin 2}

/-- The draws from the growing urn, `1` for white. After `n` draws with `k` white balls the urn
has `n + 2` balls, and `k + 1` of them are white. -/
structure Urn (P : Measure Ω) (X : ℕ → Ω → Fin 2) : Prop where
  meas : ∀ i, Measurable (X i)
  chance : ∀ (n : ℕ) (e : Fin n → Fin 2), 0 < P.real (word X e) →
    P[|word X e].real {ω | X n ω = 1} = (ones e + 1) / (n + 2)

/-- The value `k! (n-k)! / (n+1)!`. -/
def value (n k : ℕ) : ℝ := (k.factorial * (n - k).factorial : ℕ) / ((n + 1).factorial : ℕ)

omit [MeasurableSpace Ω] in
lemma word_snoc (n : ℕ) (e : Fin (n + 1) → Fin 2) :
    word X e = word X (fun i : Fin n => e i.castSucc) ∩ {ω | X n ω = e (Fin.last n)} := by
  ext ω
  simp [word, Fin.forall_fin_succ']

/-- The next draw is white. -/
lemma white (h : Urn P X) (n : ℕ) (e : Fin n → Fin 2) :
    P.real (word X e ∩ {ω | X n ω = 1}) = P.real (word X e) * ((ones e + 1) / (n + 2)) := by
  rcases (measureReal_nonneg (μ := P) (s := word X e)).eq_or_lt with z | pos
  · rw [← z, zero_mul]
    exact le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq z.symm) measureReal_nonneg
  · rw [← h.chance n e pos, measureReal_def (μ := P[|word X e]),
      cond_apply (word_measurable h.meas e), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
    field_simp

/-- The next draw is black. -/
lemma black (h : Urn P X) (n : ℕ) (e : Fin n → Fin 2) :
    P.real (word X e ∩ {ω | X n ω = 0}) =
      P.real (word X e) * (((n - ones e : ℕ) + 1) / (n + 2)) := by
  have two : ∀ a : Fin 2, a ≠ 1 ↔ a = 0 := by decide
  have s : word X e ∩ {ω | X n ω = 0} = word X e \ {ω | X n ω = 1} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, ← two]
  have c : P.real (word X e ∩ {ω | X n ω = 1}) + P.real (word X e \ {ω | X n ω = 1}) =
      P.real (word X e) :=
    measureReal_inter_add_sdiff (μ := P) (s := word X e) (h.meas n (measurableSet_singleton 1))
  rw [white h n e] at c
  rw [s, Nat.cast_sub (ones_le e)]
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [← eq_sub_iff_add_eq'] at c
  rw [c]
  field_simp
  ring

/-- Step 1. The chance of a sequence of colours, one draw after the other. -/
lemma chance (h : Urn P X) (n : ℕ) (e : Fin n → Fin 2) :
    P.real (word X e) = value n (ones e) := by
  induction n with
  | zero =>
    have : word X e = Set.univ := by ext ω; simp [word]
    simp [this, value, ones]
  | succ n ih =>
    have f : (((n + 1 + 1).factorial : ℕ) : ℝ) = (n + 2) * ((n + 1).factorial : ℕ) := by
      rw [Nat.factorial_succ (n + 1)]; push_cast; ring
    have F : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have N : (n : ℝ) + 2 ≠ 0 := by positivity
    set e' : Fin n → Fin 2 := fun i => e i.castSucc with he'
    have s : ones e = ones e' + (e (Fin.last n) : ℕ) := by
      simp [ones, he', Fin.sum_univ_castSucc]
    have le := ones_le e'
    rw [word_snoc]
    have two : ∀ a : Fin 2, a = 1 ∨ a = 0 := by decide
    rcases two (e (Fin.last n)) with q | q
    · rw [q, white h n e', ih e', s, q, value, value, f]
      rw [show n + 1 - (ones e' + ((1 : Fin 2) : ℕ)) = n - ones e' by simp,
        show ones e' + ((1 : Fin 2) : ℕ) = ones e' + 1 by simp, Nat.factorial_succ (ones e')]
      push_cast
      field_simp
    · rw [q, black h n e', ih e', s, q, value, value, f]
      rw [show n + 1 - (ones e' + ((0 : Fin 2) : ℕ)) = (n - ones e') + 1 by simp; omega,
        show ones e' + ((0 : Fin 2) : ℕ) = ones e' by simp, Nat.factorial_succ (n - ones e')]
      push_cast
      field_simp

/-- Step 2. The Beta integral. -/
lemma beta {n k : ℕ} (hk : k ≤ n) :
    ∫ p : unitInterval, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) = value n k := by
  have b := GammaFunction.Beta.doubleIntegral (x := (k : ℝ) + 1) (y := ((n - k : ℕ) : ℝ) + 1)
    (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show (k : ℝ) + 1 + (((n - k : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub hk]; push_cast; ring, Real.Gamma_nat_eq_factorial] at b
  simp only [add_sub_cancel_right, Real.rpow_natCast] at b
  rw [value, Nat.cast_mul, ← b, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc fun p : ℝ => p ^ k * (1 - p) ^ (n - k)

/-- Step 2. The uniform law satisfies the formula. -/
lemma mixture (h : Urn P X) : Mixture P X volume := fun n _ e => by
  rw [chance h n e, beta (ones_le e)]

/-! ### The coin with a random chance -/

/-- A chance `p`, chosen uniformly, and independent uniform numbers `u 0, u 1, …`. -/
def coinLaw : Measure (unitInterval × (ℕ → unitInterval)) :=
  (volume : Measure unitInterval).prod (Measure.infinitePi fun _ => volume)

instance : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance

/-- The `i`th toss is heads if `u i ≤ p`. This has the chance `p` for given `p`. -/
def toss (i : ℕ) (z : unitInterval × (ℕ → unitInterval)) : Fin 2 := if z.2 i ≤ z.1 then 1 else 0

lemma toss_measurable (i : ℕ) : Measurable (toss i) :=
  Measurable.ite (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
    measurable_const measurable_const

/-- The results of the coin are the mixture with the uniform law. -/
lemma coin_mixture : Mixture coinLaw toss volume := by
  classical
  intro n _ e
  have sec (p : unitInterval) : (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))
      (Prod.mk p ⁻¹' word toss e) =
        ENNReal.ofReal ((p : ℝ) ^ ones e * (1 - (p : ℝ)) ^ (n - ones e)) := by
    let t (i : ℕ) : Set unitInterval :=
      if h : i < n then (if e ⟨i, h⟩ = 1 then Set.Iic p else Set.Ioi p) else Set.univ
    have s : Prod.mk p ⁻¹' word toss e = Set.pi (Finset.range n : Set ℕ) t := by
      ext u
      simp only [Set.mem_preimage, word, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range,
        Set.mem_Iio]
      have one (i : ℕ) (h : i < n) : toss i (p, u) = e ⟨i, h⟩ ↔ u i ∈ t i := by
        have two : ∀ a : Fin 2, a = 1 ∨ a = 0 := by decide
        simp only [toss, t, h, dite_true]
        rcases two (e ⟨i, h⟩) with q | q <;> by_cases c : u i ≤ p <;>
          simp [q, c, lt_of_not_ge]
      exact ⟨fun a i h => (one i h).mp (a ⟨i, h⟩), fun a i => (one i i.2).mpr (a i i.2)⟩
    have mt (i : ℕ) : MeasurableSet (t i) := by
      simp only [t]; split_ifs <;> measurability
    have p0 := p.2.1
    have p1 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
    rw [s, Measure.infinitePi_pi _ fun i _ => mt i, ← Fin.prod_univ_eq_prod_range fun i => volume (t i)]
    have each (i : Fin n) : volume (t i) =
        if e i = 1 then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
      simp only [t, i.2, dite_true]
      split_ifs <;> simp
    simp only [each]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ones_eq_card, Finset.filter_not,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow p0, ENNReal.ofReal_pow p1]
  rw [measureReal_def, coinLaw, Measure.prod_apply (word_measurable toss_measurable e)]
  simp only [sec]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · refine Eventually.of_forall fun p => ?_
    have p0 := p.2.1
    have p1 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
    change (0 : ℝ) ≤ _
    positivity
  · fun_prop

/-- For the uniform mixture the next result is a one with the chance `(k+1)/(n+2)`. -/
lemma coin_urn : Urn coinLaw toss := by
  refine ⟨toss_measurable, fun n e pos => ?_⟩
  have w : coinLaw.real (word toss e) = value n (ones e) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : word toss e = Set.univ := by ext ω; simp [word]
      simp [this, value, ones]
    · rw [coin_mixture n hn e, beta (ones_le e)]
  have u : word toss e ∩ {z | toss n z = 1} = word toss (Fin.snoc e 1 : Fin (n + 1) → Fin 2) := by
    rw [word_snoc]; simp
  have o : ones (Fin.snoc e 1 : Fin (n + 1) → Fin 2) = ones e + 1 := by
    simp [ones, Fin.sum_univ_castSucc]
  have w' : coinLaw.real (word toss e ∩ {z | toss n z = 1}) = value (n + 1) (ones e + 1) := by
    rw [u, coin_mixture (n + 1) (by omega), beta (ones_le _), o]
  rw [measureReal_def, cond_apply (word_measurable toss_measurable e), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, w, w', value, value,
    Nat.add_sub_add_right, Nat.factorial_succ (ones e), Nat.factorial_succ (n + 1)]
  have a : ((ones e).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have b : ((n - ones e).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have c : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  have d : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  have d' : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Step 3. After `n` white balls the next one is white with the chance `(n+1)/(n+2)`. -/
lemma next (h : Urn P X) (n : ℕ) :
    P[|word X fun _ : Fin n => 1].real {ω | X n ω = 1} = (n + 1) / (n + 2) := by
  have o : ones (fun _ : Fin n => 1) = n := by simp [ones]
  have pos : 0 < P.real (word X fun _ : Fin n => 1) := by
    rw [chance h]; unfold value; positivity
  rw [h.chance n _ pos, o]

/-- x.prob.statistics.growing-urn.solution. For every sequence of draws with the stated
conditional chances: the chance of a sequence of colours, exchangeability, the uniform law as
the only mixing law, and the chance of the next white ball. The coin with a uniformly chosen
chance is constructed. It has the same laws and the same answer, so such a sequence exists. -/
theorem growingUrn (h : Urn P X) :
    (∀ (n : ℕ) (e : Fin n → Fin 2), P.real (word X e) =
      (ones e).factorial * (n - ones e).factorial / (n + 1).factorial) ∧
    Exchangeable P X ∧
    (∀ ν : Measure unitInterval, IsProbabilityMeasure ν ∧ Mixture P X ν ↔ ν = volume) ∧
    (∀ n, P[|word X fun _ : Fin n => 1].real {ω | X n ω = 1} = (n + 1) / (n + 2)) ∧
    (Mixture coinLaw toss volume ∧ Urn coinLaw toss ∧
      ∀ n, coinLaw[|word toss fun _ : Fin n => 1].real {z | toss n z = 1} = (n + 1) / (n + 2)) ∧
    ∀ n : ℕ, (∫ p : unitInterval, (p : ℝ) * (p : ℝ) ^ n) / ∫ p : unitInterval, (p : ℝ) ^ n =
      (n + 1) / (n + 2) := by
  have ex := (mixture h).exchangeable
  refine ⟨fun n e => by rw [chance h, value]; push_cast; rfl, ex, fun ν => ⟨fun k => ?_, ?_⟩,
    next h, ⟨coin_mixture, coin_urn, next coin_urn⟩, fun n => ?_⟩
  · exact ((DeFinetti.deFinetti h.meas).1 ex).unique k ⟨inferInstance, mixture h⟩
  · rintro rfl
    exact ⟨inferInstance, mixture h⟩
  · have a (j : ℕ) : ∫ p : unitInterval, (p : ℝ) ^ j = 1 / (j + 1) := by
      have := beta (le_refl j)
      simp only [Nat.sub_self, pow_zero, mul_one, value, Nat.factorial_zero] at this
      rw [this, Nat.factorial_succ]
      have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      push_cast
      field_simp
    simp only [← pow_succ', a]
    push_cast
    field_simp
    ring

end Arche.Lessons.Statistics.GrowingUrn
