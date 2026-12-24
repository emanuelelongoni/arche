import Mathlib
open Real Filter Finset
open scoped Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.PoissonCoupling

def q (p : ℝ) (k : ℕ) := exp (-p) * p^k / k.factorial

lemma normQ (p : ℝ) : HasSum (q p) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp p).mul_left (exp (-p)) using 1
  · funext n; unfold q; ring
  · simp [← exp_eq_exp_ℝ, ← exp_add]

lemma nn {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : 0 ≤ q p k := by unfold q; positivity

def Pois (p : ℝ) (f : ℕ → ℝ) := ∑' k, q p k * f k
def Test (f : ℕ → ℝ) := ∀ j, f j ∈ Set.Icc (0:ℝ) 1

lemma summ {p : ℝ} (hp : 0 ≤ p) {f : ℕ → ℝ} (hf : Test f) :
    Summable fun i => q p i * f i :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (nn hp i) (hf i).1)
    (fun i => mul_le_of_le_one_right (nn hp i) (hf i).2) (normQ p).summable

lemma bounded {p : ℝ} (hp : 0 ≤ p) {f : ℕ → ℝ} (hf : Test f) :
    Pois p f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg fun i => mul_nonneg (nn hp i) (hf i).1,
   ((summ hp hf).tsum_le_tsum (fun i => mul_le_of_le_one_right (nn hp i) (hf i).2)
     (normQ p).summable).trans_eq (normQ p).tsum_eq⟩

-- Integration against the joint law, written by rows of its support.
def pair (p : ℝ) (F : ℕ → ℕ → ℝ) :=
  (1-p)*F 0 0 + (exp (-p)-(1-p))*F 1 0 +
    ∑' i, q p (i+1) * F 1 (i+1)

lemma marginals {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) {f : ℕ → ℝ} (hf : Test f) :
    0 ≤ 1-p ∧ 0 ≤ exp (-p)-(1-p) ∧
    pair p (fun x _ => f x) = (1-p)*f 0 + p*f 1 ∧
    pair p (fun _ y => f y) = Pois p f ∧
    pair p (fun x y => if x = y then 1 else 0) = 1-p+p*exp (-p) := by
  have ht := (normQ p).summable.sum_add_tsum_nat_add 1
  have hz : q p 0 = exp (-p) := by simp [q]
  rw [sum_range_one, hz, (normQ p).tsum_eq] at ht
  refine ⟨sub_nonneg.mpr hu, by linarith [add_one_le_exp (-p)], ?_, ?_, ?_⟩
  · rw [pair, tsum_mul_right]
    linear_combination f 1 * ht
  · unfold Pois pair
    rw [← (summ hp hf).sum_add_tsum_nat_add 1, sum_range_one, hz]
    ring
  · unfold pair
    rw [tsum_eq_single 0]
    · simp [q]; ring
    · intro i hi
      simp [hi]

-- The two unequal cells are (1,0) and the tail (1,k), k ≥ 2.
lemma trial {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {f : ℕ → ℝ} (hf : Test f) :
    |(1-p)*f 0 + p*f 1 - Pois p f| ≤ p^2 := by
  have h0 := (marginals hp hp' hf).2.1
  have h1 : q p 1 = exp (-p)*p := by simp [q]
  have hz : q p 0 = exp (-p) := by simp [q]
  have tail : (∑' i, q p (i+2)) = 1 - exp (-p) - exp (-p)*p := by
    have e := (normQ p).summable.sum_add_tsum_nat_add 2
    rw [(normQ p).tsum_eq, sum_range_succ, sum_range_one, hz, h1] at e
    linarith
  have lb : 0 ≤ ∑' i, q p (i+2) * f (i+2) :=
    tsum_nonneg fun i => mul_nonneg (nn hp _) (hf _).1
  have ub := ((summable_nat_add_iff 2).mpr (summ hp hf)).tsum_le_tsum
    (fun i => mul_le_of_le_one_right (nn hp (i+2)) (hf _).2)
    ((summable_nat_add_iff 2).mpr (normQ p).summable)
  rw [tail] at ub
  unfold Pois
  rw [← (summ hp hf).sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one, hz, h1]
  have err : p*(1-exp (-p)) ≤ p^2 := by nlinarith
  have d := mul_le_of_le_one_right h0 (hf 0).2
  have e := mul_nonneg h0 (hf 0).1
  have w := mul_nonneg hp (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith : -p ≤ 0)))
  have u := mul_le_of_le_one_right w (hf 1).2
  have l := mul_nonneg w (hf 1).1
  rw [abs_le]
  constructor <;> linarith

lemma binomial (p r : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), q p j * q r (n-j) = q (p+r) n := by
  unfold q
  rw [add_pow, neg_add, exp_add, mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have h : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hj))
  field_simp
  linear_combination p^j * r^(n-j) * h.symm


lemma convolution {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) {f : ℕ → ℝ} (hf : Test f) :
    Pois p (fun i => Pois r (fun j => f (i+j))) = Pois (p+r) f := by
  let g := fun x : ℕ × ℕ => q p x.1 * q r x.2 * f (x.1+x.2)
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun x => mul_nonneg (mul_nonneg (nn hp _) (nn hr _)) (hf _).1)
    (fun x => mul_le_of_le_one_right (mul_nonneg (nn hp _) (nn hr _)) (hf _).2)
    (summable_mul_of_summable_norm (normQ p).summable.norm (normQ r).summable.norm)
  have eq : Pois p (fun i => Pois r (fun j => f (i+j))) = ∑' x, g x := by
    rw [hg.tsum_prod]
    simp only [Pois, g, mul_assoc, tsum_mul_left]
  rw [eq, ← (hg.hasSum.tsum_fiberwise (fun x => x.1+x.2)).tsum_eq]
  apply tsum_congr
  intro n
  have he : (fun x : ℕ × ℕ => x.1+x.2) ⁻¹' {n} =
      (↑(antidiagonal n) : Set (ℕ × ℕ)) := by ext; simp
  rw [he]
  erw [Finset.tsum_subtype (antidiagonal n) g]
  rw [← binomial, sum_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g (i,j))]
  apply sum_congr rfl
  intro i hi
  simp [g, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

def B : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => (1-p)*B ps f + p*B ps (fun j => f (1+j))

lemma bound (ps : List ℝ) (hp : ∀ p ∈ ps, p ∈ Set.Icc (0:ℝ) 1)
    (f : ℕ → ℝ) (hf : Test f) :
    |B ps f - Pois ps.sum f| ≤ (ps.map (fun p => p^2)).sum := by
  induction ps generalizing f with
  | nil =>
    simp only [B, List.sum_nil, List.map_nil, Pois]
    rw [tsum_eq_single 0]
    · simp [q]
    · intro k hk
      simp [q, zero_pow hk]
  | cons p ps ih =>
    obtain ⟨hl,hu⟩ := hp p (by simp)
    have hps : ∀ r ∈ ps, r ∈ Set.Icc (0:ℝ) 1 := fun r h => hp r (by simp [h])
    have hr := List.sum_nonneg (fun r h => (hps r h).1)
    let g := fun i => Pois ps.sum (fun j => f (i+j))
    have hg : Test g := fun i => bounded hr (fun j => hf (i+j))
    have h := trial hl hu hg
    unfold g at h
    rw [convolution hl hr hf] at h
    simp only [zero_add] at h
    have l := abs_le.mp (ih hps f hf)
    have r := abs_le.mp (ih hps (fun j => f (1+j)) (fun j => hf _))
    simp only [B, List.sum_cons, List.map_cons]
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left l.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left l.2 (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left r.1 hl,
      mul_le_mul_of_nonneg_left r.2 hl, (abs_le.mp h).1, (abs_le.mp h).2]

def peak : List ℝ → ℝ
  | [] => 0
  | x :: xs => max x (peak xs)

lemma small (ps : List ℝ) (hp : ∀ p ∈ ps, p ∈ Set.Icc (0:ℝ) 1) :
    (ps.map (fun p => p^2)).sum ≤ peak ps * ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hl := (hp p (by simp)).1
    have hr : ∀ r ∈ ps, r ∈ Set.Icc (0:ℝ) 1 := fun r h => hp r (by simp [h])
    have h := List.sum_nonneg (fun r h => (hr r h).1)
    simp only [List.sum_cons, List.map_cons, peak, mul_add, pow_two p]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
      ((ih hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h))

/-- prob.limits.poisson.proof-by-coupling. Integrate the independent pair law one trial at a time. -/
theorem poisson (rows : ℕ → List ℝ) (hp : ∀ n, ∀ p ∈ rows n, p ∈ Set.Icc (0:ℝ) 1)
    (hm : Tendsto (fun n => peak (rows n)) atTop (𝓝 0)) {r : ℝ}
    (hs : Tendsto (fun n => (rows n).sum) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => B (rows n) (fun j => if j = k then 1 else 0)) atTop (𝓝 (q r k)) := by
  have hq : Tendsto (fun n => q (rows n).sum k) atTop (𝓝 (q r k)) :=
    (show Continuous (fun x => q x k) by unfold q; fun_prop).continuousAt.tendsto.comp hs
  have hz : Tendsto (fun n => peak (rows n) * (rows n).sum) atTop (𝓝 0) := by
    simpa using hm.mul hs
  have he (n : ℕ) :
      |B (rows n) (fun j => if j = k then 1 else 0) - q (rows n).sum k| ≤
        peak (rows n) * (rows n).sum := by
    have h := (bound _ (hp n) (fun j => if j = k then 1 else 0)
      (by intro j; by_cases h : j = k <;> simp [h])).trans (small _ (hp n))
    simpa [Pois] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hq.sub hz : Tendsto (fun n => q (rows n).sum k -
      peak (rows n) * (rows n).sum) atTop (𝓝 (q r k)))
    (by simpa using hq.add hz : Tendsto (fun n => q (rows n).sum k +
      peak (rows n) * (rows n).sum) atTop (𝓝 (q r k)))
    (fun n => by linarith [(abs_le.mp (he n)).1]) (fun n => by linarith [(abs_le.mp (he n)).2])


open MeasureTheory ProbabilityTheory MeasurableSpace
variable {Ω ι : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def countOn (E : ι → Set Ω) (l : List ι) (ω : Ω) :=
  (l.map (fun i => (E i).indicator (fun _ => (1:ℕ)) ω)).sum

lemma countMeas {E : ι → Set Ω} (l : List ι) (h : ∀ i ∈ l, MeasurableSet (E i)) :
    Measurable (countOn E l) := by
  induction l with
  | nil => exact measurable_const (a := (0:ℕ))
  | cons i l ih =>
    exact (measurable_const.indicator (h i (by simp))).add (ih (fun j hj => h j (by simp [hj])))

lemma countLaw {E : ι → Set Ω} (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ)
    (l : List ι) (hl : l.Nodup) (A : Set ℕ) :
    μ.real (countOn E l ⁻¹' A) =
      B (l.map (fun i => μ.real (E i))) (A.indicator (fun _ => 1)) := by
  classical
  induction l generalizing A with
  | nil =>
    by_cases h : 0 ∈ A <;> simp [countOn,B,Set.indicator,h,Set.preimage]
  | cons i l ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hl
    let T := fun S : Set ℕ => countOn E l ⁻¹' S
    have ind (S : Set ℕ) : μ.real (T S ∩ E i) = μ.real (T S) * μ.real (E i) := by
      have dis : Disjoint {j | j ∈ l} ({i} : Set ι) := by
        simpa [Set.disjoint_singleton_right] using hne
      have he := hi.indep_generateFrom_of_disjoint hm _ _ dis
      have ht : Measurable[generateFrom {t | ∃ j ∈ {j | j ∈ l}, E j = t}] (countOn E l) :=
        countMeas (M := generateFrom {t | ∃ j ∈ {j | j ∈ l}, E j = t}) l (fun j hj => measurableSet_generateFrom ⟨j,hj,rfl⟩)
      have hh := he.indepSet_of_measurableSet (ht (Set.to_countable S).measurableSet)
        (measurableSet_generateFrom ⟨i,Set.mem_singleton i,rfl⟩)
      exact (congrArg ENNReal.toReal hh.measure_inter_eq_mul).trans ENNReal.toReal_mul
    let A' := (fun j : ℕ => 1+j) ⁻¹' A
    have eq : countOn E (i::l) ⁻¹' A = (T A \ E i) ∪ (T A' ∩ E i) := by
      ext ω
      by_cases hw : ω ∈ E i <;> simp [countOn,T,A',hw]
    have dis : Disjoint (T A \ E i) (T A' ∩ E i) :=
      Set.disjoint_left.mpr fun _ h h' => h.2 h'.2
    have meas : MeasurableSet (T A') :=
      (countMeas l (fun j _ => hm j)) (Set.to_countable A').measurableSet
    have he : (fun j => A.indicator (fun _ => (1:ℝ)) (1+j)) =
        A'.indicator (fun _ => 1) := by ext; simp [Set.indicator,A']
    rw [eq,measureReal_union dis (meas.inter (hm i)),ind, List.map_cons,B,he,
      ← ih hn A, ← ih hn A']
    have rem := measureReal_inter_add_sdiff (μ := μ) (s := T A) (hm i)
    rw [ind] at rem
    change _ = (1-μ.real (E i))*μ.real (T A) + μ.real (E i)*μ.real (T A')
    linarith

/-- prob.limits.poisson.proof-by-coupling. Independent trials represented by their success events. -/
theorem trials (sizes : ℕ → ℕ) (E : (n : ℕ) → Fin (sizes n) → Set Ω)
    (hm : ∀ n i, MeasurableSet (E n i)) (hi : ∀ n, iIndepSet (E n) μ)
    (hmx : Tendsto (fun n => peak ((List.finRange (sizes n)).map
      (fun i => μ.real (E n i)))) atTop (𝓝 0)) {r : ℝ}
    (hs : Tendsto (fun n => ∑ i, μ.real (E n i)) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => μ.real {ω | countOn (E n) (List.finRange (sizes n)) ω = k})
      atTop (𝓝 (q r k)) := by
  let rows := fun n => (List.finRange (sizes n)).map (fun i => μ.real (E n i))
  have hp (n) : ∀ p ∈ rows n, p ∈ Set.Icc (0:ℝ) 1 := by
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have ht : Tendsto (fun n => (rows n).sum) atTop (𝓝 r) := by
    simpa only [rows,← List.ofFn_eq_map,List.sum_ofFn] using hs
  apply (poisson rows hp hmx ht k).congr
  intro n
  have e := countLaw (hm n) (hi n) _ (List.nodup_finRange (sizes n)) {k}
  have he : ({k} : Set ℕ).indicator (fun _ => (1:ℝ)) = fun j => if j = k then 1 else 0 := by
    funext j
    by_cases h : j = k <;> simp [h]
  rw [he] at e
  exact e.symm


end Arche.Lessons.LimitTheorems.PoissonCoupling
