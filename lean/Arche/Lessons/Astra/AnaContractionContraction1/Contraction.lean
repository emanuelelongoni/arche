import Mathlib

namespace Arche.Lessons.Astra.AnaContractionContraction1.Contraction

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*}

lemma fixed_iterate {T : X → X} {p : X} (hp : T p = p) (n : ℕ) :
    T^[n] p = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hp]

noncomputable def spikeDist (φ : X → ℝ) (x y : X) : ℝ := by
  classical
  exact if x = y then 0 else φ x + φ y

lemma spike_self (φ : X → ℝ) (x : X) : spikeDist φ x x = 0 := by
  classical
  simp [spikeDist]

lemma spike_ne {φ : X → ℝ} {x y : X} (h : x ≠ y) :
    spikeDist φ x y = φ x + φ y := by
  classical
  simp [spikeDist, h]

lemma spike_nonneg {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) (x y : X) :
    0 ≤ spikeDist φ x y := by
  rcases eq_or_ne x y with rfl | h
  · rw [spike_self]
  · rw [spike_ne h]; exact add_nonneg (hφ _) (hφ _)

@[instance_reducible]
noncomputable def spikeMetric (φ : X → ℝ) {p : X} (hφ : ∀ x, 0 ≤ φ x)
    (hz : ∀ x, φ x = 0 ↔ x = p) : MetricSpace X where
  dist := spikeDist φ
  dist_self := spike_self φ
  dist_comm x y := by
    rcases eq_or_ne x y with rfl | h
    · rfl
    · rw [spike_ne h, spike_ne h.symm, add_comm]
  dist_triangle x y z := by
    rcases eq_or_ne x z with rfl | hxz
    · rw [spike_self]
      exact add_nonneg (spike_nonneg hφ _ _) (spike_nonneg hφ _ _)
    · rcases eq_or_ne x y with rfl | hxy
      · rw [spike_self, zero_add]
      · rcases eq_or_ne y z with rfl | hyz
        · rw [spike_self, add_zero]
        · rw [spike_ne hxz, spike_ne hxy, spike_ne hyz]; linarith [hφ y]
  eq_of_dist_eq_zero := by
    intro x y he
    by_contra h
    rw [spike_ne h] at he
    have hx : φ x = 0 := by linarith [hφ x, hφ y]
    have hy : φ y = 0 := by linarith [hφ x, hφ y]
    exact h (((hz x).mp hx).trans ((hz y).mp hy).symm)

lemma spike_complete {φ : X → ℝ} {p : X} (hφ : ∀ x, 0 ≤ φ x)
    (hz : ∀ x, φ x = 0 ↔ x = p) :
    @CompleteSpace X (spikeMetric φ hφ hz).toUniformSpace := by
  let : MetricSpace X := spikeMetric φ hφ hz
  change CompleteSpace X
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hc
  by_cases h : ∃ a : X, ∀ N, ∃ n ≥ N, u n = a
  · obtain ⟨a, ha⟩ := h
    refine ⟨a, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε he
    obtain ⟨n, hn, rfl⟩ := ha N
    exact ⟨N, fun k hk => hN k hk n hn⟩
  · refine ⟨p, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε he
    refine ⟨N, fun n hn => ?_⟩
    rcases eq_or_ne (u n) p with e | e
    · rw [e, dist_self]; exact he
    · obtain ⟨M, hM⟩ : ∃ M, ∀ m ≥ M, u m ≠ u n := by
        simpa only [not_exists, not_forall, not_and, Classical.not_imp] using
          (show ¬ ∀ N, ∃ m ≥ N, u m = u n from fun hf => h ⟨u n, hf⟩)
      have hd := hN n hn (max M N) (le_max_right _ _)
      change spikeDist φ (u n) (u (max M N)) < ε at hd
      rw [spike_ne (hM _ (le_max_left _ _)).symm] at hd
      change spikeDist φ (u n) p < ε
      rw [spike_ne e, (hz p).mpr rfl, add_zero]
      linarith [hφ (u (max M N))]

lemma spike_contract {T : X → X} {φ : X → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hφ : ∀ x, 0 ≤ φ x) (step : ∀ x, φ (T x) ≤ q * φ x) (x y : X) :
    spikeDist φ (T x) (T y) ≤ q * spikeDist φ x y := by
  rcases eq_or_ne (T x) (T y) with h | h
  · rw [h, spike_self]
    exact mul_nonneg hq (spike_nonneg hφ _ _)
  · rw [spike_ne h, spike_ne (ne_of_apply_ne T h), mul_add]
    exact add_le_add (step x) (step y)

def Hits (T : X → X) (p x : X) : Prop := ∃ n : ℕ, T^[n] x = p

noncomputable def steps {T : X → X} {p x : X} (h : Hits T p x) : ℕ := by
  classical
  exact Nat.find h

lemma steps_hit {T : X → X} {p x : X} (h : Hits T p x) : T^[steps h] x = p := by
  classical
  exact Nat.find_spec h

lemma steps_le {T : X → X} {p x : X} (h : Hits T p x) {n : ℕ}
    (hn : T^[n] x = p) : steps h ≤ n := by
  classical
  exact Nat.find_min' h hn

lemma step_hits {T : X → X} {p x : X} (hp : T p = p) :
    Hits T p x → Hits T p (T x) := by
  rintro ⟨n, hn⟩
  exact ⟨n, by rw [← iterate_succ_apply, iterate_succ_apply', hn, hp]⟩

noncomputable def arrivalHeight {T : X → X} {p x : X} (q : ℝ) (h : Hits T p x) : ℝ := by
  classical
  exact if x = p then 0 else q ^ (-(steps h : ℤ))

lemma arrivalHeight_eq {T : X → X} {p x : X} {q : ℝ} (h : Hits T p x) (hx : x ≠ p) :
    arrivalHeight q h = q ^ (-(steps h : ℤ)) := by
  classical
  simp [arrivalHeight, hx]

lemma arrivalHeight_pos {T : X → X} {p x : X} {q : ℝ} (hq : 0 < q)
    (h : Hits T p x) (hx : x ≠ p) : 0 < arrivalHeight q h := by
  rw [arrivalHeight_eq h hx]; positivity

lemma arrivalHeight_step {T : X → X} {p x : X} {q : ℝ} (hq : 0 < q)
    (hp : T p = p) (h : Hits T p x) :
    arrivalHeight q (step_hits hp h) ≤ q * arrivalHeight q h := by
  classical
  rcases eq_or_ne x p with rfl | hx
  · simp [arrivalHeight, hp]
  rcases eq_or_ne (T x) p with hTx | hTx
  · simpa [arrivalHeight, hTx] using mul_nonneg hq.le (arrivalHeight_pos hq h hx).le
  let k := step_hits hp h
  have one : steps h ≤ steps k + 1 := steps_le h (by
    rw [iterate_succ_apply]; exact steps_hit k)
  have hp0 : 0 < steps h := by
    by_contra! h0
    have hhit := steps_hit h
    rw [Nat.eq_zero_of_le_zero h0] at hhit
    exact hx hhit
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
  have two : steps k ≤ n := steps_le k (by
    have hh := steps_hit h
    rwa [hn, iterate_succ_apply] at hh)
  have he : steps h = steps k + 1 := by omega
  change arrivalHeight q k ≤ _
  rw [arrivalHeight_eq h hx, arrivalHeight_eq k hTx, he, Nat.cast_add, Nat.cast_one, zpow_neg,
    zpow_neg, zpow_add₀ hq.ne', zpow_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]

def Meets (T : X → X) (x y : X) : Prop := ∃ m n, T^[m] x = T^[n] y

lemma meet_equiv (T : X → X) : Equivalence (Meets T) where
  refl x := ⟨0, 0, rfl⟩
  symm := by rintro x y ⟨m, n, h⟩; exact ⟨n, m, h.symm⟩
  trans := by
    rintro x y z ⟨m, n, h⟩ ⟨r, s, k⟩
    refine ⟨r + m, n + s, ?_⟩
    calc
      T^[r + m] x = T^[r] (T^[m] x) := iterate_add_apply _ _ _ _
      _ = T^[r] (T^[n] y) := congrArg _ h
      _ = T^[n] (T^[r] y) := by rw [← iterate_add_apply, add_comm r n, iterate_add_apply]
      _ = T^[n + s] z := by rw [k, ← iterate_add_apply]

def pieces (T : X → X) : Setoid X := ⟨Meets T, meet_equiv T⟩

lemma step_meets (T : X → X) (x : X) : Meets T (T x) x := ⟨0, 1, rfl⟩

lemma hits_of_meets {T : X → X} {p x : X} (hp : T p = p) (h : Meets T x p) :
    ∃ n, T^[n] x = p := by
  obtain ⟨m, n, hn⟩ := h
  exact ⟨m, hn.trans (fixed_iterate hp n)⟩

lemma iterate_inj_of_not_hits {T : X → X} {p a : X}
    (h : ∀ n : ℕ, 0 < n → ∀ x, T^[n] x = x ↔ x = p)
    (ha : ¬ ∃ n, T^[n] a = p) : Injective fun n : ℕ => T^[n] a := by
  have ordered (m n : ℕ) (hmn : m < n) (e : T^[m] a = T^[n] a) : False := by
    have hh : T^[n - m] (T^[m] a) = T^[m] a := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hmn.le, ← e]
    exact ha ⟨m, (h _ (Nat.sub_pos_of_lt hmn) _).mp hh⟩
  intro m n e
  rcases lt_trichotomy m n with k | k | k
  · exact (ordered m n k e).elim
  · exact k
  · exact (ordered n m k e.symm).elim

lemma equal_offsets {T : X → X} {a x : X} (ha : Injective fun n : ℕ => T^[n] a)
    {m n r s : ℕ} (h : T^[m] x = T^[n] a) (k : T^[r] x = T^[s] a) :
    (n : ℤ) - m = (s : ℤ) - r := by
  have e : r + n = m + s := ha (by
    change T^[r + n] a = T^[m + s] a
    calc
      T^[r + n] a = T^[r] (T^[m] x) := by rw [iterate_add_apply, h]
      _ = T^[m] (T^[r] x) := by rw [← iterate_add_apply, add_comm r m, iterate_add_apply]
      _ = T^[m + s] a := by rw [k, ← iterate_add_apply])
  omega

noncomputable def representative (T : X → X) (x : X) : X :=
  (Quotient.mk (pieces T) x).out

lemma meets_representative (T : X → X) (x : X) : Meets T x (representative T x) := by
  change (pieces T).r x (representative T x)
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (pieces T) x)).symm

lemma representative_step (T : X → X) (x : X) : representative T (T x) = representative T x :=
  congrArg Quotient.out (Quotient.sound (step_meets T x) :
    Quotient.mk (pieces T) (T x) = Quotient.mk (pieces T) x)

noncomputable def offset (T : X → X) (x : X) : ℤ :=
  let m := (meets_representative T x).choose
  let n := (meets_representative T x).choose_spec.choose
  (n : ℤ) - m

lemma offset_eq {T : X → X} {x : X} (ha : Injective fun n : ℕ => T^[n] (representative T x))
    {m n : ℕ} (e : T^[m] x = T^[n] (representative T x)) : offset T x = (n : ℤ) - m :=
  equal_offsets ha (meets_representative T x).choose_spec.choose_spec e

lemma offset_step {T : X → X} {x : X} (ha : Injective fun n : ℕ => T^[n] (representative T x)) :
    offset T (T x) = offset T x + 1 := by
  obtain ⟨m, n, e⟩ := meets_representative T x
  have ha' : Injective fun n : ℕ => T^[n] (representative T (T x)) := by
    rwa [representative_step]
  have en : T^[m] (T x) = T^[n + 1] (representative T (T x)) := by
    rw [representative_step, iterate_succ_apply', ← e]
    exact (iterate_succ_apply T m x).symm.trans (iterate_succ_apply' T m x)
  rw [offset_eq ha e, offset_eq ha' en]
  push_cast
  ring

noncomputable def height (T : X → X) (p : X) (q : ℝ) (x : X) : ℝ := by
  classical
  exact if h : Hits T p x then arrivalHeight q h else q ^ offset T x

lemma height_on {T : X → X} {p x : X} {q : ℝ} (h : Hits T p x) :
    height T p q x = arrivalHeight q h := by
  unfold height
  rw [dite_eq_left h]

lemma height_off {T : X → X} {p x : X} {q : ℝ} (h : ¬ Hits T p x) :
    height T p q x = q ^ offset T x := by
  unfold height
  rw [dite_eq_right h]

lemma height_nonneg_zero {T : X → X} {p : X} {q : ℝ} (hq : 0 < q) (x : X) :
    0 ≤ height T p q x ∧ (height T p q x = 0 ↔ x = p) := by
  classical
  by_cases h : Hits T p x
  · rw [height_on h]
    rcases eq_or_ne x p with rfl | hx
    · simp [arrivalHeight]
    · have hpos := arrivalHeight_pos hq h hx
      simp [hx, hpos.ne', hpos.le]
  · have hx : x ≠ p := fun e => h ⟨0, e⟩
    rw [height_off h]
    simp [hx, (zpow_pos hq _).ne', (zpow_pos hq _).le]

lemma height_step {T : X → X} {p : X} {q : ℝ} (hq : 0 < q) (hp : T p = p)
    (aper : ∀ n : ℕ, 0 < n → ∀ x, T^[n] x = x ↔ x = p) (x : X) :
    height T p q (T x) ≤ q * height T p q x := by
  classical
  by_cases h : Hits T p x
  · rw [height_on h, height_on (step_hits hp h)]
    exact arrivalHeight_step hq hp h
  · have hn : ¬ Hits T p (T x) := by
      rintro ⟨n, hn⟩
      exact h ⟨n + 1, (iterate_succ_apply T n x).trans hn⟩
    have ha : ¬ ∃ n, T^[n] (representative T x) = p := by
      rintro ⟨n, hn⟩
      exact h (hits_of_meets hp ((meet_equiv T).trans (meets_representative T x) ⟨n, 0, hn⟩))
    rw [height_off h, height_off hn, offset_step (iterate_inj_of_not_hits aper ha),
      zpow_add₀ hq.ne', zpow_one, mul_comm]

lemma contracting {T : X → X} [MetricSpace X] {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) :
    ContractingWith ⟨q, hq.le⟩ T := by
  exact ⟨hq₁, LipschitzWith.of_dist_le_mul h⟩

/-- ana.contract.bessaga.proof. No topology is assumed at the outset. -/
theorem bessaga (T : X → X) (p : X) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    (∀ n : ℕ, 0 < n → ∀ x, T^[n] x = x ↔ x = p) ↔
      ∃ d : MetricSpace X, @CompleteSpace X d.toUniformSpace ∧
        (∀ x y, @dist X d.toDist (T x) (T y) ≤ q * @dist X d.toDist x y) ∧
        (∀ x, T x = x ↔ x = p) := by
  constructor
  · intro h
    have fix : ∀ x, T x = x ↔ x = p := by
      intro x; simpa using h 1 one_pos x
    have hp : T p = p := (fix p).mpr rfl
    let φ := height T p q
    have nonneg (x : X) : 0 ≤ φ x := (height_nonneg_zero (T := T) (p := p) hq x).1
    have zeros (x : X) : φ x = 0 ↔ x = p := (height_nonneg_zero (T := T) (p := p) hq x).2
    exact ⟨spikeMetric φ nonneg zeros, spike_complete nonneg zeros,
      spike_contract hq.le nonneg (height_step hq hp h), fix⟩
  · rintro ⟨d, _, h, fix⟩ n hn x
    have hp : T p = p := (fix p).mpr rfl
    let : MetricSpace X := d
    let k : ℝ≥0 := ⟨q, hq.le⟩
    have ht : ContractingWith k T := contracting hq hq₁ h
    have hi : ContractingWith (k ^ n) (T^[n]) :=
      ⟨pow_lt_one₀ (zero_le : 0 ≤ k) ht.1 hn.ne', ht.2.iterate n⟩
    exact ⟨fun hx => hi.fixedPoint_unique' hx (fixed_iterate hp n),
      fun e => e.symm ▸ fixed_iterate hp n⟩

/-- ana.contract.arrival.proof. Every orbit arrives in finitely many steps iff the fixed point
can be isolated in a complete contraction metric. -/
theorem arrival (T : X → X) (p : X) (hp : T p = p) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    (∀ x, ∃ n : ℕ, T^[n] x = p) ↔
      ∃ d : MetricSpace X, @CompleteSpace X d.toUniformSpace ∧
        (∀ x y, @dist X d.toDist (T x) (T y) ≤ q * @dist X d.toDist x y) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ x, @dist X d.toDist x p < r → x = p := by
  constructor
  · intro h
    let φ := fun x => arrivalHeight q (h x)
    have zero : φ p = 0 := by simp [φ, arrivalHeight]
    have nonneg (x : X) : 0 ≤ φ x := by
      rcases eq_or_ne x p with rfl | hx
      · rw [zero]
      · exact (arrivalHeight_pos hq (h x) hx).le
    have zeros (x : X) : φ x = 0 ↔ x = p := by
      rcases eq_or_ne x p with rfl | hx
      · simp [zero]
      · simp [φ, hx, (arrivalHeight_pos hq (h x) hx).ne']
    refine ⟨spikeMetric φ nonneg zeros, spike_complete nonneg zeros,
      spike_contract hq.le nonneg (fun x => arrivalHeight_step hq hp (h x)), 1, one_pos, fun x hr => ?_⟩
    by_contra hx
    change spikeDist φ x p < 1 at hr
    rw [spike_ne hx, zero, add_zero] at hr
    change arrivalHeight q (h x) < 1 at hr
    rw [arrivalHeight_eq (h x) hx, zpow_neg, zpow_natCast] at hr
    have hpow : q ^ steps (h x) ≤ 1 := pow_le_one₀ hq.le hq₁.le
    exact (not_lt_of_ge ((one_le_inv₀ (pow_pos hq _)).mpr hpow)) hr
  · rintro ⟨d, hc, h, r, hr, iso⟩ x
    let : MetricSpace X := d
    let : CompleteSpace X := hc
    let : Nonempty X := ⟨p⟩
    have ht := contracting hq hq₁ h
    have hlim := ht.tendsto_iterate_fixedPoint x
    have he := ht.fixedPoint_unique' ht.fixedPoint_isFixedPt hp
    rw [he] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim r hr
    exact ⟨N, iso _ (hN N le_rfl)⟩

end Arche.Lessons.Astra.AnaContractionContraction1.Contraction
