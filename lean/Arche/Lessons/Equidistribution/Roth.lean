import Mathlib
open MeasureTheory Set
noncomputable section
namespace Arche.Lessons.Equidistribution.Roth

/-- The number of points of `P` in `[0,x) × [0,y)` minus the expected number. -/
def D (P : Finset (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  ((P.filter fun p => p.1 < x ∧ p.2 < y).card : ℝ) - P.card*x*y

/-- The dyadic interval `[i/2^r, (i+1)/2^r)`. -/
def I (r i : ℕ) : Set ℝ := Ico ((i:ℝ)/2^r) (((i:ℝ)+1)/2^r)
def left (r i : ℕ) : Set ℝ := Ico ((i:ℝ)/2^r) (((i:ℝ)+1/2)/2^r)
def right (r i : ℕ) : Set ℝ := Ico (((i:ℝ)+1/2)/2^r) (((i:ℝ)+1)/2^r)

/-- `1` on the left half, `-1` on the right half, `0` elsewhere. -/
def h (r i : ℕ) (x : ℝ) : ℝ := (left r i).indicator 1 x - (right r i).indicator 1 x

/-- The unit interval with the length. -/
abbrev μ : Measure ℝ := volume.restrict (Ico 0 1)
abbrev ν : Measure (ℝ × ℝ) := μ.prod μ
instance : IsProbabilityMeasure μ := ⟨by simp⟩

lemma ends (r i : ℕ) : (i:ℝ)/2^r ≤ ((i:ℝ)+1/2)/2^r ∧ ((i:ℝ)+1/2)/2^r ≤ ((i:ℝ)+1)/2^r := by
  constructor <;> gcongr <;> linarith

lemma h_left {r i : ℕ} {x : ℝ} (hx : x ∈ left r i) : h r i x = 1 := by
  have : x ∉ right r i := fun h' => absurd hx.2 (not_lt.mpr h'.1)
  simp [h, hx, this]

lemma h_right {r i : ℕ} {x : ℝ} (hx : x ∈ right r i) : h r i x = -1 := by
  have : x ∉ left r i := fun h' => absurd h'.2 (not_lt.mpr hx.1)
  simp [h, hx, this]

lemma halves (r i : ℕ) (x : ℝ) : x ∈ I r i ↔ x ∈ left r i ∨ x ∈ right r i := by
  have := ends r i
  simp only [I, left, right, mem_Ico]
  constructor
  · rintro ⟨a,b⟩
    rcases lt_or_ge x (((i:ℝ)+1/2)/2^r) with c | c
    · exact .inl ⟨a,c⟩
    · exact .inr ⟨c,b⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨a,b.trans_le this.2⟩
    · exact ⟨this.1.trans a,b⟩

lemma h_out {r i : ℕ} {x : ℝ} (hx : x ∉ I r i) : h r i x = 0 := by
  rw [halves, not_or] at hx
  simp [h, hx.1, hx.2]

lemma h_abs (r i : ℕ) (x : ℝ) : |h r i x| ≤ 1 := by
  by_cases hx : x ∈ I r i
  · rcases (halves r i x).mp hx with a | a
    · simp [h_left a]
    · simp [h_right a]
  · simp [h_out hx]

lemma h_meas (r i : ℕ) : Measurable (h r i) :=
  (measurable_one.indicator measurableSet_Ico).sub (measurable_one.indicator measurableSet_Ico)

/-- The dyadic interval of a point is found by rounding. -/
lemma cell {r i : ℕ} {x : ℝ} (hx : 0 ≤ x) : x ∈ I r i ↔ ⌊2^r*x⌋₊ = i := by
  rw [Nat.floor_eq_iff (by positivity), I, mem_Ico, div_le_iff₀ (by positivity),
    lt_div_iff₀ (by positivity), mul_comm x]

lemma sub_unit {r i : ℕ} (hi : i < 2^r) : I r i ⊆ Ico 0 1 := by
  intro x hx
  have hi' : (i:ℝ)+1 ≤ 2^r := by exact_mod_cast hi
  exact ⟨le_trans (by positivity) hx.1, hx.2.trans_le ((div_le_one (by positivity)).mpr hi')⟩

lemma bdd {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}
    (hf : Measurable f) (C : ℝ) (hb : ∀ᵐ x ∂m, |f x| ≤ C) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C hb

lemma absMul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma bddMul {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (C : ℝ) (hb : ∀ᵐ x ∂m, |f x| ≤ C)
    (hc : ∀ᵐ x ∂m, |g x| ≤ 1) : Integrable (fun x => f x * g x) m := by
  refine bdd (hf.mul hg) C ?_
  filter_upwards [hb,hc] with x a b
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) b).trans a

/-- Integration against `h` compares the two halves. -/
lemma against {r i : ℕ} (hi : i < 2^r) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, h r i x * g x ∂μ = (∫ x in ((i:ℝ)/2^r)..(((i:ℝ)+1/2)/2^r), g x) -
      ∫ x in (((i:ℝ)+1/2)/2^r)..(((i:ℝ)+1)/2^r), g x := by
  have e : (fun x => h r i x * g x) = fun x => (left r i).indicator g x - (right r i).indicator g x := by
    funext x
    simp only [h, indicator, Pi.one_apply]
    split_ifs <;> ring
  have sl : left r i ⊆ Ico 0 1 := fun x hx => sub_unit hi ((halves r i x).mpr (.inl hx))
  have sr : right r i ⊆ Ico 0 1 := fun x hx => sub_unit hi ((halves r i x).mpr (.inr hx))
  have ig : Integrable g μ := (hg.integrableOn_Icc (a := 0) (b := 1)).mono_set Ico_subset_Icc_self
  have ml : MeasurableSet (left r i) := measurableSet_Ico
  have mr : MeasurableSet (right r i) := measurableSet_Ico
  rw [e, integral_sub (ig.indicator ml) (ig.indicator mr),
    setIntegral_indicator ml, setIntegral_indicator mr,
    inter_eq_self_of_subset_right sl, inter_eq_self_of_subset_right sr,
    intervalIntegral.integral_of_le (ends r i).1, intervalIntegral.integral_of_le (ends r i).2,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  rfl

lemma mean {r i : ℕ} (hi : i < 2^r) : ∫ x, h r i x ∂μ = 0 := by
  have := against hi (g := fun _ => 1) continuous_const
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at this
  rw [this]
  ring

lemma moment {r i : ℕ} (hi : i < 2^r) : ∫ x, h r i x * x ∂μ = -(1/2^r)^2/4 := by
  rw [against hi (g := fun x => x) continuous_id, integral_id, integral_id]
  ring

/-- If `g` is constant on `I`, then `∫ h_I g = 0`. -/
lemma constant {r i : ℕ} (hi : i < 2^r) {g : ℝ → ℝ} (c : ℝ) (hg : ∀ x ∈ I r i, g x = c) :
    ∫ x, h r i x * g x ∂μ = 0 := by
  have e : (fun x => h r i x * g x) = fun x => h r i x * c := by
    funext x
    by_cases hx : x ∈ I r i
    · rw [hg x hx]
    · rw [h_out hx, zero_mul, zero_mul]
  rw [e, integral_mul_const, mean hi, zero_mul]

/-- On a smaller dyadic interval `h_I` is constant. -/
lemma nested {r s i k : ℕ} (hrs : r < s) (hk : k < 2^s) :
    ∫ x, h r i x * h s k x ∂μ = 0 := by
  have c (x : ℝ) (hx : x ∈ I s k) : h r i x =
      if k/2^(s-(r+1)) = 2*i then 1 else if k/2^(s-(r+1)) = 2*i+1 then -1 else 0 := by
    have x0 := (sub_unit hk hx).1
    have f : ⌊2^(r+1)*x⌋₊ = k/2^(s-(r+1)) := by
      rw [← (cell x0).mp hx, ← Nat.floor_div_natCast]
      congr 1
      push_cast
      rw [eq_div_iff (by positivity)]
      calc _ = 2^(r+1)*2^(s-(r+1))*x := by ring
        _ = _ := by rw [← pow_add, show r+1+(s-(r+1)) = s by omega]
    have l : x ∈ left r i ↔ k/2^(s-(r+1)) = 2*i := by
      rw [← f, ← cell x0]
      simp only [left, I, mem_Ico]
      have e1 : ((2*i:ℕ):ℝ)/2^(r+1) = (i:ℝ)/2^r := by push_cast; rw [pow_succ]; field_simp
      have e2 : (((2*i:ℕ):ℝ)+1)/2^(r+1) = ((i:ℝ)+1/2)/2^r := by
        push_cast; rw [pow_succ]; field_simp
      rw [e1,e2]
    have r' : x ∈ right r i ↔ k/2^(s-(r+1)) = 2*i+1 := by
      rw [← f, ← cell x0]
      simp only [right, I, mem_Ico]
      have e1 : ((2*i+1:ℕ):ℝ)/2^(r+1) = ((i:ℝ)+1/2)/2^r := by push_cast; rw [pow_succ]; field_simp
      have e2 : (((2*i+1:ℕ):ℝ)+1)/2^(r+1) = ((i:ℝ)+1)/2^r := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [e1,e2]
    split_ifs with a b
    · exact h_left (l.mpr a)
    · exact h_right (r'.mpr b)
    · exact h_out (by rw [halves, l, r']; tauto)
  simp_rw [mul_comm (h r i _)]
  exact constant hk _ c

variable (P : Finset (ℝ × ℝ))

open scoped Classical in
/-- The boxes `I × I'` of the shape `2^(-r) × 2^(r-n)` that contain no point of `P`. -/
def empty (n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2^r) ×ˢ Finset.range (2^(n-r))).filter
    fun b => ∀ p ∈ P, ¬ (p.1 ∈ I r b.1 ∧ p.2 ∈ I (n-r) b.2)

/-- The test function `f_r`. -/
def f (n r : ℕ) (z : ℝ × ℝ) : ℝ := -∑ b ∈ empty P n r, h r b.1 z.1 * h (n-r) b.2 z.2

variable {P}

lemma empty_mem {n r : ℕ} {b : ℕ × ℕ} (hb : b ∈ empty P n r) :
    b.1 < 2^r ∧ b.2 < 2^(n-r) ∧ ∀ p ∈ P, ¬ (p.1 ∈ I r b.1 ∧ p.2 ∈ I (n-r) b.2) := by
  simp only [empty, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
  exact ⟨hb.1.1,hb.1.2,hb.2⟩

/-- nt.equidistribution.roth.proof, step 1: at least `2^n - N` boxes are empty. -/
lemma manyEmpty (hP : ∀ p ∈ P, p.1 ∈ Ico (0:ℝ) 1 ∧ p.2 ∈ Ico (0:ℝ) 1) {n r : ℕ} (hr : r ≤ n) :
    2^n ≤ (empty P n r).card + P.card := by
  classical
  have t := Finset.card_filter_add_card_filter_not (s := Finset.range (2^r) ×ˢ Finset.range (2^(n-r)))
    (fun b => ∀ p ∈ P, ¬ (p.1 ∈ I r b.1 ∧ p.2 ∈ I (n-r) b.2))
  rw [Finset.card_product, Finset.card_range, Finset.card_range, ← pow_add,
    show r+(n-r) = n by omega] at t
  have c : ((Finset.range (2^r) ×ˢ Finset.range (2^(n-r))).filter
      fun b => ¬ ∀ p ∈ P, ¬ (p.1 ∈ I r b.1 ∧ p.2 ∈ I (n-r) b.2)).card ≤ P.card := by
    refine (Finset.card_le_card (t := P.image fun p => (⌊2^r*p.1⌋₊, ⌊2^(n-r)*p.2⌋₊)) ?_).trans
      Finset.card_image_le
    intro b hb
    have := (Finset.mem_filter.mp hb).2
    push Not at this
    obtain ⟨p,hp,h1,h2⟩ := this
    exact Finset.mem_image.mpr ⟨p,hp,Prod.ext ((cell (hP p hp).1.1).mp h1) ((cell (hP p hp).2.1).mp h2)⟩
  unfold empty
  rw [← t]
  convert Nat.add_le_add_left c _

/-- Step 1: the test functions take only the values `0, 1, -1`. -/
lemma f_values (n r : ℕ) {z : ℝ × ℝ} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) :
    f P n r z = 0 ∨ f P n r z = 1 ∨ f P n r z = -1 := by
  let b : ℕ × ℕ := (⌊2^r*z.1⌋₊, ⌊2^(n-r)*z.2⌋₊)
  have off (c : ℕ × ℕ) (hc : c ≠ b) : h r c.1 z.1 * h (n-r) c.2 z.2 = 0 := by
    by_contra hne
    apply hc
    refine Prod.ext ?_ ?_
    · by_contra e
      exact hne (by rw [h_out (fun hx => e ((cell h1).mp hx).symm), zero_mul])
    · by_contra e
      exact hne (by rw [h_out (r := n-r) (fun hx => e ((cell h2).mp hx).symm), mul_zero])
  have v (r i : ℕ) (x : ℝ) : h r i x = 0 ∨ h r i x = 1 ∨ h r i x = -1 := by
    by_cases hx : x ∈ I r i
    · rcases (halves r i x).mp hx with a | a
      · exact .inr (.inl (h_left a))
      · exact .inr (.inr (h_right a))
    · exact .inl (h_out hx)
  unfold f
  by_cases hb : b ∈ empty P n r
  · rw [Finset.sum_eq_single_of_mem b hb (fun c _ hc => off c hc)]
    rcases v r b.1 z.1 with a | a | a <;> rcases v (n-r) b.2 z.2 with c | c | c <;>
      rw [a,c] <;> norm_num
  · rw [Finset.sum_eq_zero (fun c hc => off c (fun e => hb (e ▸ hc)))]
    simp

lemma square : ∀ᵐ z ∂ν, z.1 ∈ Ico (0:ℝ) 1 ∧ z.2 ∈ Ico (0:ℝ) 1 := by
  rw [ν, μ, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with z hz using hz

lemma f_meas (n r : ℕ) : Measurable (f P n r) := by
  unfold f
  exact (Finset.measurable_sum _ fun b _ => ((h_meas _ _).comp measurable_fst).mul
    ((h_meas _ _).comp measurable_snd)).neg

lemma f_abs (n r : ℕ) : ∀ᵐ z ∂ν, |f P n r z| ≤ 1 := by
  filter_upwards [square] with z hz
  rcases f_values (P := P) n r hz.1.1 hz.2.1 with e | e | e <;> rw [e] <;> norm_num

lemma D_meas : Measurable (fun z : ℝ × ℝ => D P z.1 z.2) := by
  classical
  unfold D
  simp_rw [← Finset.sum_boole]
  refine (Finset.measurable_sum _ fun p _ => Measurable.ite ?_ measurable_const measurable_const).sub
    ((measurable_const.mul measurable_fst).mul measurable_snd)
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

lemma D_abs : ∀ᵐ z ∂ν, |D P z.1 z.2| ≤ P.card := by
  filter_upwards [square] with z hz
  have a : ((P.filter fun p => p.1 < z.1 ∧ p.2 < z.2).card : ℝ) ≤ P.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have b : (0:ℝ) ≤ P.card*z.1*z.2 := by have := hz.1.1; have := hz.2.1; positivity
  have c : (P.card:ℝ)*z.1*z.2 ≤ P.card := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul hz.1.2.le hz.2.2.le hz.2.1 zero_le_one).trans_eq (one_mul _))
  have d : (0:ℝ) ≤ (P.filter fun p => p.1 < z.1 ∧ p.2 < z.2).card := by positivity
  unfold D
  rw [abs_le]
  constructor <;> linarith

/-- nt.equidistribution.roth.proof, step 2: different shapes give orthogonal functions. -/
theorem orthogonal (n : ℕ) {r s : ℕ} (hrs : r < s) : ∫ z, f P n r z * f P n s z ∂ν = 0 := by
  have e : (fun z => f P n r z * f P n s z) = fun z : ℝ × ℝ => ∑ b ∈ empty P n r, ∑ c ∈ empty P n s,
      (h r b.1 z.1 * h s c.1 z.1) * (h (n-r) b.2 z.2 * h (n-s) c.2 z.2) := by
    funext z
    simp only [f, neg_mul_neg, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have i (b c : ℕ × ℕ) : Integrable (fun z : ℝ × ℝ =>
      (h r b.1 z.1 * h s c.1 z.1) * (h (n-r) b.2 z.2 * h (n-s) c.2 z.2)) ν := by
    have m (r i s k : ℕ) : Integrable (fun x => h r i x * h s k x) μ :=
      bddMul (h_meas _ _) (h_meas _ _) 1 (.of_forall fun x => h_abs _ _ _)
        (.of_forall fun x => h_abs _ _ _)
    exact (m r b.1 s c.1).mul_prod (m (n-r) b.2 (n-s) c.2)
  rw [e, integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => i b c)]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_finsetSum _ (fun c _ => i b c)]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [integral_prod_mul (fun x => h r b.1 x * h s c.1 x) (fun y => h (n-r) b.2 y * h (n-s) c.2 y),
    nested hrs (empty_mem hc).1, zero_mul]

/-- In an empty box the counting function is not felt. -/
lemma boxIntegral {r r' i j : ℕ} (hi : i < 2^r) (hj : j < 2^r')
    (he : ∀ p ∈ P, ¬ (p.1 ∈ I r i ∧ p.2 ∈ I r' j)) :
    ∫ z, D P z.1 z.2 * (h r i z.1 * h r' j z.2) ∂ν = -(P.card*((1/2^r)^2/4)*((1/2^r')^2/4)) := by
  classical
  let q (t x : ℝ) : ℝ := if t < x then 1 else 0
  have qm (t : ℝ) : Measurable (q t) := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have iq (r i : ℕ) (t : ℝ) : Integrable (fun x => h r i x * q t x) μ :=
    bddMul (h_meas _ _) (qm t) 1 (.of_forall fun x => h_abs _ _ _) (.of_forall fun x => by
      simp only [q]; split_ifs <;> simp)
  have ix (r i : ℕ) : Integrable (fun x => h r i x * x) μ :=
    bddMul (h_meas _ _) measurable_id 1 (.of_forall fun x => h_abs _ _ _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [abs_of_nonneg hx.1]; exact hx.2.le)
  have e : (fun z : ℝ × ℝ => D P z.1 z.2 * (h r i z.1 * h r' j z.2)) = fun z : ℝ × ℝ =>
      (∑ p ∈ P, (h r i z.1 * q p.1 z.1) * (h r' j z.2 * q p.2 z.2)) -
        P.card*((h r i z.1 * z.1)*(h r' j z.2 * z.2)) := by
    funext z
    rw [D, ← Finset.sum_boole, sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [q]
      split_ifs <;> first | tauto | ring
    · ring
  have const (r i : ℕ) (hi : i < 2^r) (t : ℝ) (ht : t ∉ I r i) : ∫ x, h r i x * q t x ∂μ = 0 := by
    rcases lt_or_ge t ((i:ℝ)/2^r) with a | a
    · exact constant hi 1 fun x hx => ite_eq_left (a.trans_le hx.1)
    · have b : ((i:ℝ)+1)/2^r ≤ t := by
        by_contra! c
        exact ht ⟨a,c⟩
      exact constant hi 0 fun x hx => ite_eq_right (not_lt.mpr (hx.2.le.trans b))
  rw [e, integral_sub (integrable_finsetSum _ fun p _ => (iq r i p.1).mul_prod (iq r' j p.2))
    (((ix r i).mul_prod (ix r' j)).const_mul _), integral_const_mul,
    integral_prod_mul (fun x => h r i x * x) (fun y => h r' j y * y), moment hi, moment hj,
    integral_finsetSum _ (fun p _ => (iq r i p.1).mul_prod (iq r' j p.2)), Finset.sum_eq_zero]
  · ring
  · intro p hp
    rw [integral_prod_mul (fun x => h r i x * q p.1 x) (fun y => h r' j y * q p.2 y)]
    by_cases c : p.1 ∈ I r i
    · rw [const r' j hj p.2 (fun d => he p hp ⟨c,d⟩), mul_zero]
    · rw [const r i hi p.1 c, zero_mul]

/-- nt.equidistribution.roth.proof, step 3. -/
theorem product (hP : ∀ p ∈ P, p.1 ∈ Ico (0:ℝ) 1 ∧ p.2 ∈ Ico (0:ℝ) 1) {n r : ℕ} (hr : r ≤ n)
    (h1 : 2*P.card ≤ 2^n) (h2 : 2^n < 4*P.card) :
    1/128 ≤ ∫ z, D P z.1 z.2 * f P n r z ∂ν := by
  have e : (fun z : ℝ × ℝ => D P z.1 z.2 * f P n r z) = fun z : ℝ × ℝ =>
      -∑ b ∈ empty P n r, D P z.1 z.2 * (h r b.1 z.1 * h (n-r) b.2 z.2) := by
    funext z
    rw [f, mul_neg, Finset.mul_sum]
  have i (b : ℕ × ℕ) : Integrable (fun z : ℝ × ℝ =>
      D P z.1 z.2 * (h r b.1 z.1 * h (n-r) b.2 z.2)) ν :=
    bddMul D_meas (((h_meas _ _).comp measurable_fst).mul ((h_meas _ _).comp measurable_snd))
      P.card D_abs (.of_forall fun z => absMul (h_abs _ _ _) (h_abs _ _ _))
  rw [e, integral_neg, integral_finsetSum _ (fun b _ => i b),
    Finset.sum_congr rfl (fun b hb => boxIntegral (empty_mem hb).1 (empty_mem hb).2.1 (empty_mem hb).2.2),
    Finset.sum_const, nsmul_eq_mul, mul_neg, neg_neg]
  have m := manyEmpty hP hr
  have m' : (2:ℝ)^n ≤ (empty P n r).card + P.card := by exact_mod_cast m
  have h1' : 2*(P.card:ℝ) ≤ 2^n := by exact_mod_cast h1
  have h2' : (2:ℝ)^n < 4*P.card := by exact_mod_cast h2
  have q : (1/2^r:ℝ)^2/4*((1/2^(n-r))^2/4) = 1/(16*(2^n)^2) := by
    rw [show (2:ℝ)^n = 2^r*2^(n-r) by rw [← pow_add]; congr 1; omega]
    field_simp; norm_num
  rw [mul_assoc (P.card:ℝ), q]
  have p : (0:ℝ) < 2^n := by positivity
  rw [mul_one_div, mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ)^n/2 ≤ (empty P n r).card by linarith)
    (show (0:ℝ) ≤ P.card by positivity)]

/-- nt.equidistribution.roth.proof, step 4, on the unit square with its area. -/
theorem bound (hP : ∀ p ∈ P, p.1 ∈ Ico (0:ℝ) 1 ∧ p.2 ∈ Ico (0:ℝ) 1) (hN : 0 < P.card) :
    Real.logb 2 P.card/128^2 ≤ ∫ z, D P z.1 z.2^2 ∂ν := by
  obtain ⟨n,h1,h2⟩ : ∃ n : ℕ, 2*P.card ≤ 2^n ∧ 2^n < 4*P.card := by
    refine ⟨Nat.clog 2 (2*P.card), Nat.le_pow_clog (by decide) _, ?_⟩
    have a := Nat.pow_pred_clog_lt_self 2 (x := 2*P.card) (by omega)
    have b : 0 < Nat.clog 2 (2*P.card) := Nat.clog_pos (by decide) (by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    rw [hk] at a ⊢
    rw [Nat.pred_succ] at a
    rw [pow_succ]; omega
  let F (z : ℝ × ℝ) : ℝ := ∑ r ∈ Finset.range (n+1), f P n r z
  have iff' (r s : ℕ) : Integrable (fun z => f P n r z * f P n s z) ν :=
    bddMul (f_meas _ _) (f_meas _ _) 1 (f_abs _ _) (f_abs _ _)
  have iDf (r : ℕ) : Integrable (fun z => D P z.1 z.2 * f P n r z) ν :=
    bddMul D_meas (f_meas _ _) P.card D_abs (f_abs _ _)
  have iD : Integrable (fun z : ℝ × ℝ => D P z.1 z.2^2) ν := by
    apply bdd (D_meas.pow_const 2) ((P.card:ℝ)^2)
    filter_upwards [D_abs (P := P)] with z b
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
  have eF : (fun z => F z^2) = fun z => ∑ r ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
      f P n r z * f P n s z := by
    funext z; rw [sq, Finset.sum_mul_sum]
  have iF : Integrable (fun z => F z^2) ν := by
    rw [eF]; exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => iff' r s
  have eDF : (fun z : ℝ × ℝ => D P z.1 z.2 * F z) = fun z : ℝ × ℝ =>
      ∑ r ∈ Finset.range (n+1), D P z.1 z.2 * f P n r z := by
    funext z; rw [Finset.mul_sum]
  have iDF : Integrable (fun z : ℝ × ℝ => D P z.1 z.2 * F z) ν := by
    rw [eDF]; exact integrable_finsetSum _ fun r _ => iDf r
  -- the square of F, by orthogonality
  have sF : ∫ z, F z^2 ∂ν ≤ n+1 := by
    rw [eF, integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => iff' r s)]
    have one (r : ℕ) (hr : r ∈ Finset.range (n+1)) :
        ∫ z, ∑ s ∈ Finset.range (n+1), f P n r z * f P n s z ∂ν ≤ 1 := by
      rw [integral_finsetSum _ (fun s _ => iff' r s), Finset.sum_eq_single_of_mem r hr]
      · refine (integral_mono_ae (iff' r r) (integrable_const (1:ℝ)) ?_).trans (by simp)
        filter_upwards [f_abs (P := P) n r] with z a
        rw [← sq, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) a
      · intro s _ hs
        rcases hs.lt_or_gt with a | a
        · simp_rw [mul_comm (f P n r _)]
          exact orthogonal n a
        · exact orthogonal n a
    refine (Finset.sum_le_sum one).trans ?_
    simp
  have sDF : ((n:ℝ)+1)/128 ≤ ∫ z, D P z.1 z.2 * F z ∂ν := by
    rw [eDF, integral_finsetSum _ (fun r _ => iDf r)]
    refine le_trans ?_ (Finset.sum_le_sum fun r hr =>
      product hP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h1 h2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  -- the inequality of Cauchy and Schwarz, from the integral of a square
  have cs : 0 ≤ ∫ z, (D P z.1 z.2 - 1/128*F z)^2 ∂ν := integral_nonneg fun z => sq_nonneg _
  have ex : ∫ z, (D P z.1 z.2 - 1/128*F z)^2 ∂ν = (∫ z, D P z.1 z.2^2 ∂ν) -
      1/64 * (∫ z, D P z.1 z.2 * F z ∂ν) + 1/128^2 * ∫ z, F z^2 ∂ν := by
    have i1 := iDF.const_mul (1/64)
    have i2 := iF.const_mul (1/128^2)
    have i3 : Integrable (fun z : ℝ × ℝ => D P z.1 z.2^2 - 1/64*(D P z.1 z.2 * F z)) ν := iD.sub i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub iD i1, ← integral_add i3 i2]
    congr 1
    funext z
    ring
  have lg : Real.logb 2 P.card ≤ n+1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hN)]
    have : (P.card:ℝ) ≤ 2^(n+1) := by
      rw [pow_succ]; exact_mod_cast (show P.card ≤ 2^n*2 by omega)
    exact_mod_cast this
  rw [ex] at cs
  linarith

/-- On an interval the points `n/N` have an error below `1`. -/
theorem interval {N : ℕ} (hN : 0 < N) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |(((Finset.range N).filter fun n : ℕ => (n:ℝ)/N < x).card : ℝ) - N*x| < 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e : (Finset.range N).filter (fun n : ℕ => (n:ℝ)/N < x) = Finset.range ⌈N*x⌉₊ := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Nat.lt_ceil, div_lt_iff₀ hN', mul_comm x]
    refine ⟨fun a => a.2, fun a => ⟨?_,a⟩⟩
    have : (n:ℝ) < N := a.trans_le (mul_le_of_le_one_right hN'.le h1)
    exact_mod_cast this
  rw [e, Finset.card_range, abs_lt]
  constructor
  · linarith [Nat.le_ceil ((N:ℝ)*x)]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)*x by positivity)]

/-- nt.equidistribution.roth.proof. The lower bound for the mean square of the counting error, the
box with a large error, and the points `n/N` on an interval. -/
theorem roth :
    (∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 ∈ Ico (0:ℝ) 1 ∧ p.2 ∈ Ico (0:ℝ) 1) → 0 < P.card →
      Real.logb 2 P.card/128^2 ≤ ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, D P x y^2 ∧
      ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, √(Real.logb 2 P.card)/128 ≤ |D P x y|) ∧
    ∀ N : ℕ, 0 < N → ∀ x ∈ Icc (0:ℝ) 1,
      |(((Finset.range N).filter fun n : ℕ => (n:ℝ)/N < x).card : ℝ) - N*x| < 1 := by
  refine ⟨fun P hP hN => ?_, fun N hN x hx => interval hN hx.1 hx.2⟩
  have b := bound hP hN
  have iD : Integrable (fun z : ℝ × ℝ => D P z.1 z.2^2) ν := by
    apply bdd (D_meas.pow_const 2) ((P.card:ℝ)^2)
    filter_upwards [D_abs (P := P)] with z b
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
  constructor
  · rw [integral_prod _ iD] at b
    convert b using 1
    simp only [intervalIntegral.integral_of_le zero_le_one, μ, integral_Ico_eq_integral_Ioc]
  · obtain ⟨z,hz,hle⟩ := exists_notMem_null_integral_le iD (ae_iff.mp square)
    simp only [mem_ofPred_eq, not_not] at hz
    refine ⟨z.1,Ico_subset_Icc_self hz.1,z.2,Ico_subset_Icc_self hz.2,?_⟩
    have l0 : 0 ≤ Real.logb 2 P.card := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [div_pow, Real.sq_sqrt l0, sq_abs]
    exact b.trans hle

end Arche.Lessons.Equidistribution.Roth
